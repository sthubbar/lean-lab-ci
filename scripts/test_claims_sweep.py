#!/usr/bin/env python3
"""Tests for scripts/claims_sweep.py hold path. Run: python3 scripts/test_claims_sweep.py"""
import datetime, os, sys, tempfile, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claims_sweep as cs

NOW = datetime.datetime(2026, 12, 25, 21, 0)
OLD = "CLOUD s1 2026-12-20T00:00Z\n"

def mk(root, unit, text=OLD):
    d = os.path.join(root, "CLAIMS", *unit.split("/")); os.makedirs(d)
    open(os.path.join(d, "CLAIM"), "w").write(text)

class Hold(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        for u in ("A/held", "A/free", "B/x"): mk(self.root, u)
    def test_no_hold_releases_all(self):
        stale, _ = cs.plan(self.root, NOW); self.assertEqual(len(stale), 3)
    def test_hold_skips_unit(self):
        stale, _ = cs.plan(self.root, NOW, {"A/held"})
        self.assertEqual(sorted(s[1] for s in stale), ["A/free", "B/x"])
    def test_load_hold_file(self):
        p = os.path.join(self.root, "CLAIMS", "HOLD.tsv")
        open(p, "w").write("# note\nA/held\treason\t2026-12-25\n\nB/x\tr\t2026-12-25\n")
        self.assertEqual(cs.load_hold(p), {"A/held", "B/x"})
    def test_missing_default_is_empty_missing_required_stops(self):
        p = os.path.join(self.root, "nope.tsv")
        self.assertEqual(cs.load_hold(p), set())
        with self.assertRaises(SystemExit): cs.load_hold(p, True)
    def test_held_claim_file_unchanged_end_to_end(self):
        open(os.path.join(self.root, "CLAIMS", "HOLD.tsv"), "w").write("A/held\tr\t2026-12-25\n")
        sys.argv = ["x", "--root", self.root]
        cs.main()
        rd = lambda u: open(os.path.join(self.root, "CLAIMS", *u.split("/"), "CLAIM")).read()
        self.assertEqual(rd("A/held"), OLD)
        self.assertTrue(rd("A/free").rstrip().splitlines()[-1].startswith("RELEASED"))

if __name__ == "__main__": unittest.main()
