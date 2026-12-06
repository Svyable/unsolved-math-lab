"""Read-only, fail-closed GitHub PR integration preflight.

This is not a merge authorization, proof checker, or branch-protection audit.
"""
import argparse
import json
import re
import subprocess
import sys

FIELDS = (
    "number,url,state,isDraft,headRefOid,baseRefOid,baseRefName,"
    "mergeable,mergeStateStatus,statusCheckRollup"
)
SLUG = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
OID = re.compile(r"(?:[a-f0-9]{40}|[a-f0-9]{64})")


def check_name(check):
    if check.get("__typename") == "CheckRun":
        workflow, name = check.get("workflowName"), check.get("name")
        return f"{workflow}/{name}" if workflow and name else name
    if check.get("__typename") == "StatusContext":
        return check.get("context")
    return None


def green(check):
    if check.get("__typename") == "CheckRun":
        return check.get("status") == "COMPLETED" and check.get("conclusion") == "SUCCESS"
    if check.get("__typename") == "StatusContext":
        return check.get("state") == "SUCCESS"
    return False


def validate_target(target):
    if not isinstance(target, dict):
        raise ValueError("target must be an object")
    repo, pr, required = (
        target.get("repo"), target.get("pr"), target.get("required_checks")
    )
    if not isinstance(repo, str) or not SLUG.fullmatch(repo):
        raise ValueError("invalid repository slug")
    if any(part in (".", "..") for part in repo.split("/")):
        raise ValueError("invalid repository slug")
    if type(pr) is not int or pr <= 0:
        raise ValueError("invalid PR number")
    if not isinstance(required, list) or not required or not all(
        isinstance(name, str) and name.strip() for name in required
    ):
        raise ValueError("explicit nonempty required_checks list needed")
    if len(set(required)) != len(required):
        raise ValueError("duplicate required check name")
    return repo, pr, required


def evaluate(target, before, comparison, after):
    """Evaluate exact-ref observations; never infer coverage from green checks."""
    repo, pr, required = validate_target(target)
    blockers = []
    if any(before.get(k) != after.get(k) for k in (
        "headRefOid", "baseRefOid", "baseRefName", "number"
    )):
        blockers.append("refs_changed_during_observation")
    head, base = after.get("headRefOid"), after.get("baseRefOid")
    if not all(isinstance(s, str) and OID.fullmatch(s) for s in (head, base)):
        blockers.append("missing_exact_refs")
    if after.get("number") != pr:
        blockers.append("wrong_pr")
    if after.get("state") != "OPEN":
        blockers.append("not_open")
    if after.get("isDraft") is not False:
        blockers.append("draft_or_unknown")
    if after.get("mergeable") != "MERGEABLE":
        blockers.append("not_mergeable_or_unknown")
    if after.get("mergeStateStatus") != "CLEAN":
        blockers.append("merge_state_not_clean")
    if (
        comparison.get("behind_by") != 0
        or type(comparison.get("ahead_by")) is not int
        or comparison["ahead_by"] <= 0
        or (comparison.get("merge_base_commit") or {}).get("sha") != base
    ):
        blockers.append("base_not_current_or_comparison_unknown")
    checks = after.get("statusCheckRollup")
    observed = {}
    if not isinstance(checks, list) or not checks:
        blockers.append("no_check_evidence")
        checks = []
    for check in checks:
        if not isinstance(check, dict):
            blockers.append("malformed_check")
            continue
        name = check_name(check)
        if not isinstance(name, str) or not name:
            blockers.append("unnamed_or_unknown_check")
            continue
        if name in observed:
            blockers.append("ambiguous_check:" + name)
        observed[name] = green(check)
        if not green(check):
            blockers.append("nonpassing_check:" + name)
    for name in required:
        if name not in observed:
            blockers.append("missing_required_check:" + name)
    return {
        "repo": repo, "pr": pr, "url": after.get("url"),
        "head_sha": head, "base_sha": base,
        "observed_checks": observed, "required_checks": required,
        "status": "BLOCKED" if blockers else "PREFLIGHT_PASS",
        "blockers": blockers,
    }


def gh_json(*args):
    result = subprocess.run(
        ["gh", *args], check=True, capture_output=True, text=True, timeout=30
    )
    return json.loads(result.stdout)


def collect(target):
    repo, pr, _ = validate_target(target)

    def view():
        return gh_json("pr", "view", str(pr), "--repo", repo, "--json", FIELDS)

    before = view()
    base, head = before.get("baseRefOid"), before.get("headRefOid")
    if not all(isinstance(s, str) and OID.fullmatch(s) for s in (base, head)):
        raise ValueError("missing exact refs")
    comparison = gh_json("api", "--method", "GET", f"repos/{repo}/compare/{base}...{head}")
    return evaluate(target, before, comparison, view())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", help="JSON array of targets with explicit check names")
    args = parser.parse_args()
    try:
        with open(args.manifest, encoding="utf-8") as handle:
            targets = json.load(handle)
        if not isinstance(targets, list) or not 1 <= len(targets) <= 100:
            raise ValueError("manifest must contain 1–100 targets")
        keys = [validate_target(t)[:2] for t in targets]
        if len(set(keys)) != len(keys):
            raise ValueError("duplicate target")
    except (OSError, ValueError) as exc:
        print(f"invalid manifest: {exc}", file=sys.stderr)
        return 2
    results = []
    for target in targets:
        try:
            results.append(collect(target))
        except (OSError, ValueError, TypeError, KeyError, AttributeError, subprocess.SubprocessError):
            # No raw subprocess output: it may contain sensitive environment details.
            results.append({
                "repo": target["repo"], "pr": target["pr"], "status": "BLOCKED",
                "blockers": ["observation_failed"],
            })
    print(json.dumps(results, indent=2))
    return 0 if all(r["status"] == "PREFLIGHT_PASS" for r in results) else 1


if __name__ == "__main__":
    sys.exit(main())
