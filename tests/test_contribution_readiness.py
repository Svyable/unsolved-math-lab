import copy
import unittest
from unittest.mock import patch

from tools.contribution_readiness import collect, evaluate, validate_target

BASE = "a" * 40
HEAD = "b" * 40
TARGET = {"repo": "Svyable/example", "pr": 5, "required_checks": ["CI/verify", "audit"]}
RUN = {"__typename": "CheckRun", "workflowName": "CI", "name": "verify",
       "status": "COMPLETED", "conclusion": "SUCCESS"}
CONTEXT = {"__typename": "StatusContext", "context": "audit", "state": "SUCCESS"}


def snapshot():
    return {
        "number": 5, "url": "https://github.com/Svyable/example/pull/5",
        "state": "OPEN", "isDraft": False, "mergeable": "MERGEABLE",
        "mergeStateStatus": "CLEAN", "headRefOid": HEAD, "baseRefOid": BASE,
        "baseRefName": "main", "statusCheckRollup": copy.deepcopy([RUN, CONTEXT]),
    }


class ReadinessTests(unittest.TestCase):
    def setUp(self):
        self.before = snapshot()
        self.after = snapshot()
        self.comparison = {"behind_by": 0, "ahead_by": 1,
                           "merge_base_commit": {"sha": BASE}}

    def result(self):
        return evaluate(TARGET, self.before, self.comparison, self.after)

    def blocked(self, reason):
        result = self.result()
        self.assertEqual(result["status"], "BLOCKED")
        self.assertIn(reason, result["blockers"])

    def test_green_exact_refs(self):
        self.assertEqual(self.result()["status"], "PREFLIGHT_PASS")

    def test_pending(self):
        self.after["statusCheckRollup"][0]["status"] = "IN_PROGRESS"
        self.blocked("nonpassing_check:CI/verify")

    def test_failed(self):
        self.after["statusCheckRollup"][0]["conclusion"] = "FAILURE"
        self.blocked("nonpassing_check:CI/verify")

    def test_empty(self):
        self.after["statusCheckRollup"] = []
        self.blocked("no_check_evidence")

    def test_missing_explicit_check(self):
        self.after["statusCheckRollup"].pop()
        self.blocked("missing_required_check:audit")

    def test_stale(self):
        self.comparison["behind_by"] = 1
        self.blocked("base_not_current_or_comparison_unknown")

    def test_ref_changed(self):
        self.after["headRefOid"] = "c" * 40
        self.blocked("refs_changed_during_observation")

    def test_conflict(self):
        self.after["mergeable"] = "CONFLICTING"
        self.blocked("not_mergeable_or_unknown")

    def test_draft(self):
        self.after["isDraft"] = True
        self.blocked("draft_or_unknown")

    def test_merge_policy_block(self):
        self.after["mergeStateStatus"] = "BLOCKED"
        self.blocked("merge_state_not_clean")

    def test_duplicate_check(self):
        self.after["statusCheckRollup"].append(copy.deepcopy(RUN))
        self.blocked("ambiguous_check:CI/verify")

    def test_unknown_check(self):
        self.after["statusCheckRollup"].append({"__typename": "Other"})
        self.blocked("unnamed_or_unknown_check")

    def test_no_changes(self):
        self.comparison["ahead_by"] = 0
        self.blocked("base_not_current_or_comparison_unknown")

    def test_manifest_rejects_missing_policy(self):
        with self.assertRaises(ValueError):
            validate_target({"repo": "Svyable/example", "pr": 5})

    def test_read_only_exact_ref_collection(self):
        with patch("tools.contribution_readiness.gh_json",
                   side_effect=[self.before, self.comparison, self.after]) as call:
            self.assertEqual(collect(TARGET)["status"], "PREFLIGHT_PASS")
            self.assertEqual(call.call_count, 3)
            self.assertEqual(call.call_args_list[1].args,
                             ("api", "--method", "GET",
                              f"repos/Svyable/example/compare/{BASE}...{HEAD}"))


if __name__ == "__main__":
    unittest.main()
