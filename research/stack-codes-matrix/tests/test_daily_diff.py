#!/usr/bin/env python3
"""Offline tests for daily_diff.py — fixtures only, no network.
Run: python3 -m unittest discover -s research/stack-codes-matrix/tests -v
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FIX = HERE / "fixtures"
sys.path.insert(0, str(ROOT))
import daily_diff as dd  # noqa: E402


def fixture_report(prev_state=None):
    return dd.build_report(
        target_date="2026-12-11", window_days=1,
        feed_items=dd.parse_feed((FIX / "feed.xml").read_text()),
        tao_entries=dd.parse_tao_recent((FIX / "tao.html").read_text()),
        matrix=dd.load_matrix(FIX / "matrix.csv"),
        prizes=dd.load_prizes(FIX / "prizes.csv"),
        fc=dd.scan_fc(FIX / "fc"),
        prev_state=prev_state, errors=[])


class TestParsers(unittest.TestCase):
    def test_feed_ids_dates_versions(self):
        items = dd.parse_feed((FIX / "feed.xml").read_text())
        self.assertEqual([i["id"] for i in items], [
            "PALOMAR-2026-12-11-000099", "PALOMAR-2026-12-11-000062",
            "PALOMAR-2026-12-11-000100", "PALOMAR-2026-12-10-000001"])
        self.assertEqual(items[0]["date"], "2026-12-11")
        self.assertEqual(items[2]["version"], 2)

    def test_tao_recent(self):
        entries = dd.parse_tao_recent((FIX / "tao.html").read_text())
        self.assertEqual([(e["constant"], e["date"]) for e in entries],
                         [("C5a", "2026-12-11"), ("C4c", "2026-12-10")])
        self.assertEqual(entries[0]["palomar_ids"], ["PALOMAR-2026-12-11-000099"])

    def test_tao_missing_section(self):
        self.assertEqual(dd.parse_tao_recent("<html>nope</html>"), [])

    def test_fc_scan(self):
        fc = dd.scan_fc(FIX / "fc")
        self.assertEqual(fc["30"]["palomar_ids"], ["PALOMAR-2026-12-11-000099"])
        self.assertEqual(fc["36"]["formal_proof_count"], 0)


class TestDiff(unittest.TestCase):
    def test_summary_and_matches(self):
        r = fixture_report()
        self.assertEqual(r["summary"]["locks_in_window"], 3)
        self.assertEqual(r["summary"]["new_locks_not_in_matrix"], 2)
        self.assertEqual(r["summary"]["matched_to_tao"], 2)
        self.assertEqual(r["summary"]["unmatched"], 1)
        by_id = {e["id"]: e for e in r["matched_locks"]}
        # known ID in matrix -> exact; new Erdos-30 title -> potential via number
        self.assertEqual(by_id["PALOMAR-2026-12-11-000062"]["match"]["type"],
                         "exact-id-in-matrix")
        self.assertEqual(by_id["PALOMAR-2026-12-11-000099"]["match"]["type"],
                         "potential-via-erdos-number")
        self.assertEqual(r["code_stacks"]["C5a"]["codes"],
                         ["11B34", "11B83", "math.NT"])
        self.assertEqual(r["code_stacks"]["C5a"]["prize_erdos"], "$1000")

    def test_fc_and_prize_baseline(self):
        r = fixture_report()
        self.assertEqual(r["fc"]["ids_not_in_matrix"], ["PALOMAR-2026-12-11-000099"])
        self.assertIn("baseline", r["prizes"]["status"])
        self.assertEqual(r["prizes"]["matrix_prize_rows"]["C4c"], "$10000")

    def test_state_diff_prize_and_tao(self):
        prev = {"tao_recent_hashes": [], "prize_snapshot": {"C5a": "$500"}}
        r = fixture_report(prev_state=prev)
        self.assertEqual(r["prizes"]["changed"]["C5a"], {"was": "$500", "now": "$1000"})
        self.assertEqual(r["summary"]["tao_recent_new_vs_state"], 2)

    def test_markdown_sections(self):
        md = dd.render_markdown(fixture_report())
        for needle in ["New locks", "Matched locks", "Unmatched locks",
                       "Tao recent progress", "formal_proof", "Prizes",
                       "Code stacks touched", "C5a"]:
            self.assertIn(needle, md)

    def test_fc_not_configured_is_not_an_error(self):
        r = dd.build_report(target_date="2026-12-11", window_days=1, feed_items=[],
                            tao_entries=[], matrix=[], prizes=[], fc=None,
                            prev_state=None, errors=[])
        self.assertEqual(r["fc"]["status"], "not_configured")
        self.assertEqual(r["errors"], [])


class TestCliOffline(unittest.TestCase):
    def test_cli_fixtures_end_to_end(self):
        with tempfile.TemporaryDirectory() as td:
            out_md, out_json, state = (Path(td) / n for n in ("d.md", "d.json", "s.json"))
            proc = subprocess.run(
                [sys.executable, str(ROOT / "daily_diff.py"), "2026-12-11",
                 "--feed-file", str(FIX / "feed.xml"),
                 "--tao-file", str(FIX / "tao.html"),
                 "--matrix", str(FIX / "matrix.csv"),
                 "--prizes", str(FIX / "prizes.csv"),
                 "--fc-dir", str(FIX / "fc"),
                 "--out-md", str(out_md), "--out-json", str(out_json),
                 "--write-state", str(state)],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("locks in window: **3**", out_md.read_text())
            report = json.loads(out_json.read_text())
            self.assertEqual(report["summary"]["matched_to_tao"], 2)
            self.assertEqual(json.loads(state.read_text())["prize_snapshot"]["C5a"], "$1000")

    def test_cli_strict_missing_feed_file_fails(self):
        proc = subprocess.run(
            [sys.executable, str(ROOT / "daily_diff.py"), "--date", "2026-12-11",
             "--feed-file", "/nonexistent/feed.xml",
             "--tao-file", str(FIX / "tao.html"), "--strict"],
            capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 2)
        self.assertIn("Source errors", proc.stdout)


if __name__ == "__main__":
    unittest.main()
