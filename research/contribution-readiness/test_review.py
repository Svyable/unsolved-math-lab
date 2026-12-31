import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import hashlib

from review import inspect, main


HERE = Path(__file__).resolve().parent


class TestGate(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "cert").write_bytes(b"observed\n")
        self.case = json.loads((HERE / "candidates.json").read_text())["cases"][0]
        self.case["artifacts"] = {"cert": hashlib.sha256(b"observed\n").hexdigest()}

    def inspect(self):
        return inspect(self.case, self.root)

    def test_materiality_can_block_a_passing_replay(self):
        r = self.inspect()
        self.assertEqual(r["status"], "hold")
        self.assertIn("material_delta", [h["gate"] for h in r["holds"]])

    def test_fully_green_only_enters_manual_review(self):
        for v in self.case["evidence"].values():
            v["state"] = "pass"
        self.assertEqual(self.inspect()["status"], "manual review required")

    def test_a_conditional_note_cannot_be_promoted_by_green_flags(self):
        for v in self.case["evidence"].values():
            v["state"] = "pass"
        self.case["kind"] = "conditional_note"
        r = self.inspect()
        self.assertEqual(r["status"], "hold")
        self.assertEqual(r["holds"][0]["gate"], "claim_kind")

    def test_mismatch_fails_closed(self):
        (self.root / "cert").write_text("changed")
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            self.inspect()

    def test_mutable_ref_rejected(self):
        self.case["baseline"]["revision"] = "main"
        with self.assertRaisesRegex(ValueError, "full commit"):
            self.inspect()

    def test_omitted_review_gate_rejected(self):
        self.case["evidence"].pop("independent_review")
        with self.assertRaisesRegex(ValueError, "independent_review"):
            self.inspect()

    def test_scope_escape_rejected(self):
        self.case["artifacts"]["../elsewhere"] = self.case["artifacts"]["cert"]
        with self.assertRaisesRegex(ValueError, "invalid artifact"):
            self.inspect()

    def test_symlink_escape_rejected(self):
        with tempfile.TemporaryDirectory() as other:
            p = Path(other) / "cert"
            p.write_bytes(b"observed\n")
            (self.root / "cert").unlink()
            (self.root / "cert").symlink_to(p)
            with self.assertRaisesRegex(ValueError, "within the replay checkout"):
                self.inspect()

    def test_duplicate_candidate_ids_rejected(self):
        f = self.root / "cases.json"
        f.write_text(json.dumps({"schema": 1, "cases": [self.case, copy.deepcopy(self.case)]}))
        with patch("sys.argv", ["review", str(f), "--root", str(self.root)]):
            with patch("sys.stderr"):
                self.assertEqual(main(), 2)


if __name__ == "__main__":
    unittest.main()
