#!/usr/bin/env python3
"""Tests for research/w10000/CONS/scripts/decide_apply.py. AI wrote this.
Every test builds its own fixture tree in a temp dir. The real repo is never the target. No network, no Lean.
python3 -m unittest scripts/test_cx09_decide_apply.py"""
import os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(os.path.dirname(HERE), "research", "w10000", "CONS", "scripts", "decide_apply.py")
CON = "research/w10000/CONS"
TAG = " [superseded 2026-12-24: old copy, see the 2026-12-22 row for this name]"
S = "LeanLab/LeanLab/T/STATEMENTS.md"
C = "LeanLab/LeanLab/ChenExplicit/STATEMENTS.md"
J = "LeanLab/LeanLab/ChenExplicit/DecompJ201.lean"
SKIP = CON + "/DECIDE-skipped.tsv"
OLD_SENT = "The abstract claims GRH is now proved; the lab has not checked that claim."
OLD_ROW = "| `leaf_a` | OPEN sorry |"
NEW_ROW = "| `leaf_a` | PROVED 2026-12-22 |"


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8", newline="") as f: f.write(text)


def read(root, path):
    with open(os.path.join(root, path), encoding="utf-8", newline="") as f: return f.read()


def tsv(*rows):
    return "".join("\t".join(r) + "\n" for r in (("head",),) + rows)


def lean():
    lines = ["-- pad"] * 80
    for k, ln in ((2, 65), (3, 68), (4, 71), (5, 74)):
        lines[ln - 1:ln + 2] = [f"theorem thm51_leaf{k} :", "    True := by", "  trivial"]
    return "\n".join(lines) + "\n"


def chen():
    return "".join(f"| `thm51_leaf{k}` | LEAF. Theorem 5.1 part {k} |\n" for k in (2, 3, 4, 5))


class Base(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory(); self.addCleanup(t.cleanup)
        self.cwd = os.path.join(t.name, "lab"); self.co = os.path.join(t.name, "checkout")
        write(self.cwd, "RUNS/retired_steps.tsv", tsv())
        write(self.cwd, "RUNS/warp/flagged_units.tsv", tsv())
        write(self.cwd, CON + "/parts/h6.tsv", tsv())
        write(self.co, C, chen()); write(self.co, J, lean())
        write(self.co, "PAPERS.md", f"| P1 | arXiv 2612.07562 | {OLD_SENT} |\n")

    def forstm(self, *rows):
        write(self.cwd, CON + "/FOR-STM.tsv", tsv(*rows))

    def case(self, old_line=OLD_ROW, new_line=NEW_ROW, old_words="OPEN sorry", name="leaf_a", path=S,
             new_words="stale duplicate", ev=None):
        write(self.co, path, old_line + "\n" + new_line + "\n")
        self.forstm((path, name, old_words, new_words, ev or "x.md:1 is the old line, x.md:2 holds the new"))

    def run_script(self, *args, ok=True):
        p = subprocess.run([sys.executable, "-B", SCRIPT, self.co, *args], cwd=self.cwd, capture_output=True, text=True)
        if ok: self.assertEqual(p.returncode, 0, p.stderr)
        return p

    def skips(self):
        return [l.split("\t") for l in read(self.cwd, SKIP).splitlines()[1:]]

    def assert_skipped(self, why, path=S, line="1"):
        before = read(self.co, path) if os.path.exists(os.path.join(self.co, path)) else None
        self.run_script()
        self.assertEqual(self.skips(), [[path, line, why]])
        if before is not None: self.assertEqual(read(self.co, path), before)


class Tagging(Base):
    def test_table_row_is_tagged_after_old_words_only(self):
        self.case()
        out = self.run_script().stdout
        self.assertEqual(read(self.co, S), f"| `leaf_a` | OPEN sorry{TAG} |\n{NEW_ROW}\n")
        self.assertIn("files 3 tagged 1 skipped {}", out)
        self.assertEqual(self.skips(), [])

    def test_tag_goes_after_last_occurrence(self):
        self.case("| `leaf_a` | OPEN sorry, OPEN sorry |", "| `leaf_a` | PROVED 2026-12-22 |")
        self.run_script()
        self.assertIn(f"| `leaf_a` | OPEN sorry, OPEN sorry{TAG} |\n", read(self.co, S))

    def test_prose_with_equal_names_is_tagged(self):
        self.case("leaf_a is OPEN sorry.", "leaf_a is PROVED 2026-12-22.")
        self.run_script()
        self.assertTrue(read(self.co, S).startswith(f"leaf_a is OPEN sorry{TAG}.\n"))

    def test_crlf_line_endings_are_kept(self):
        self.case(OLD_ROW + "\r", NEW_ROW + "\r")
        self.run_script()
        self.assertEqual(read(self.co, S), f"| `leaf_a` | OPEN sorry{TAG} |\r\n{NEW_ROW}\r\n")

    def test_rows_without_stale_duplicate_are_ignored(self):
        self.case(new_words="other change")
        self.run_script()
        self.assertEqual(read(self.co, S), OLD_ROW + "\n" + NEW_ROW + "\n")
        self.assertEqual(self.skips(), [])

    def test_second_run_fails_and_does_not_tag_twice(self):
        self.case()
        self.run_script(); self.run_script(ok=False)
        self.assertEqual(read(self.co, S).count("[superseded"), 1)


class Skips(Base):
    def test_evidence_not_parsed(self):
        self.case(ev="see line 1"); self.assert_skipped("evidence not parsed", line="0")

    def test_skip_folder(self):
        for folder in ("DtRS1998", "Char1122"):
            with self.subTest(folder):
                path = f"LeanLab/LeanLab/{folder}/STATEMENTS.md"
                self.case(path=path)
                write(self.co, C, chen()); write(self.co, "PAPERS.md", f"| arXiv 2612.07562 | {OLD_SENT} |\n")
                self.assert_skipped("skip folder", path=path)

    def test_line_beyond_end(self):
        self.case(ev="x:9 is the old line, x:2 holds")
        self.assert_skipped("line moved or changed", line="9")

    def test_old_words_changed(self):
        self.case(old_words="not there"); self.assert_skipped("line moved or changed")

    def test_already_tagged(self):
        self.case(OLD_ROW + " [superseded earlier]"); self.assert_skipped("already tagged")

    def test_twin_without_date(self):
        self.case(new_line="| `leaf_a` | PROVED 2026-12-21 |"); self.assert_skipped("twin has no 12-22 date")

    def test_twin_first_cell_differs(self):
        self.case(new_line="| `leaf_b` | PROVED 2026-12-22 |"); self.assert_skipped("twin first cell differs")

    def test_twin_two_cells_differ(self):
        self.case("| `leaf_a` | OPEN sorry | u | 2026-12-20 |", "| `leaf_a` | PROVED | v | 2026-12-22 |")
        self.assert_skipped("twin differs in more than one cell")

    def test_prose_names_not_equal(self):
        self.case("leaf_a OPEN sorry", "leaf_b PROVED 2026-12-22"); self.assert_skipped("prose names not equal")

    def test_line_targeted_twice(self):
        self.case()
        row = (S, "leaf_a", "OPEN sorry", "stale duplicate", "x:1 is the old line, x:2 holds")
        self.forstm(row, row)
        self.run_script()
        self.assertEqual(self.skips(), [[S, "1", "line targeted twice"]])
        self.assertEqual(read(self.co, S).count(TAG), 1)


class Doubt(Base):
    def test_recently_retired_step_is_not_tagged(self):
        self.case()
        write(self.cwd, "RUNS/retired_steps.tsv", tsv(("f", "f", "leaf_a", "FALSE", "e", "", "2026-12-23", "b")))
        self.assert_skipped("status in doubt")

    def test_older_retired_step_does_not_block(self):
        self.case()
        write(self.cwd, "RUNS/retired_steps.tsv", tsv(("f", "f", "leaf_a", "FALSE", "e", "", "2026-12-22", "b")))
        self.run_script()
        self.assertIn(TAG, read(self.co, S))

    def test_flagged_unit_is_not_tagged(self):
        self.case()
        write(self.cwd, "RUNS/warp/flagged_units.tsv", tsv(("s1", "T/U", "leaf_a")))
        self.assert_skipped("status in doubt")

    def test_sent_w6000_record_blocks_its_names(self):
        for lane in ("w6000-M1", "w6000-M2"):
            with self.subTest(lane):
                self.case()
                write(self.co, C, chen()); write(self.co, "PAPERS.md", f"| arXiv 2612.07562 | {OLD_SENT} |\n")
                write(self.cwd, CON + "/parts/h6.tsv", tsv(("i", lane, "c", "k", "f", "about leaf_a", "p", "SENT")))
                self.assert_skipped("status in doubt")

    def test_unsent_or_other_lane_record_does_not_block(self):
        self.case()
        write(self.cwd, CON + "/parts/h6.tsv", tsv(("i", "w6000-M1", "c", "k", "f", "leaf_a", "p", "LANDED"),
                                                   ("i", "w6000-M3", "c", "k", "f", "leaf_a", "p", "SENT")))
        self.run_script()
        self.assertIn(TAG, read(self.co, S))

    @unittest.expectedFailure  # live: a flagged name written with its namespace is still tagged
    def test_qualified_spelling_of_flagged_name_is_not_tagged(self):
        self.case("| `T.leaf_a` | OPEN sorry |", "| `T.leaf_a` | PROVED 2026-12-22 |", name="T.leaf_a")
        write(self.cwd, "RUNS/warp/flagged_units.tsv", tsv(("s1", "T/U", "leaf_a")))
        self.run_script()
        self.assertNotIn(TAG, read(self.co, S))


class FixedEdits(Base):
    def setUp(self):
        super().setUp(); self.forstm()

    def test_chen_rows_and_papers_sentence(self):
        out = self.run_script().stdout
        rows = read(self.co, C).splitlines()
        for row, k, ln in zip(rows, (2, 3, 4, 5), (65, 68, 71, 74)):
            self.assertTrue(row.startswith(f"| `thm51_leaf{k}` | LEAF. Theorem 5.1 part {k}. Note 2026-12-24:"), row)
            self.assertIn(f"DecompJ201.lean:{ln}.", row)
        papers = read(self.co, "PAPERS.md")
        self.assertNotIn(OLD_SENT, papers); self.assertIn("CONDITIONAL on GRH", papers)
        self.assertIn("files 2 tagged 0 skipped {}", out)

    def test_lean_leaf_that_is_not_trivial_stops_before_any_write(self):
        write(self.co, J, lean().replace("  trivial", "  sorry", 1))
        before = read(self.co, C), read(self.co, "PAPERS.md")
        self.assertNotEqual(self.run_script(ok=False).returncode, 0)
        self.assertEqual((read(self.co, C), read(self.co, "PAPERS.md")), before)

    def test_missing_papers_sentence_stops_before_any_write(self):
        write(self.co, "PAPERS.md", "nothing\n")
        before = read(self.co, C)
        self.assertNotEqual(self.run_script(ok=False).returncode, 0)
        self.assertEqual(read(self.co, C), before)


class Dry(Base):
    def test_dry_leaves_checkout_alone_but_reports_skips(self):
        self.case()
        self.forstm((S, "leaf_a", "OPEN sorry", "stale duplicate", "x:1 is the old line, x:2 holds"),
                    (S, "leaf_a", "OPEN sorry", "stale duplicate", "unparsed"))
        before = [read(self.co, p) for p in (S, C, J, "PAPERS.md")]
        out = self.run_script("--dry").stdout
        self.assertEqual([read(self.co, p) for p in (S, C, J, "PAPERS.md")], before)
        self.assertIn("tagged 1", out)
        self.assertEqual(self.skips(), [[S, "0", "evidence not parsed"]])


if __name__ == "__main__":
    unittest.main()
