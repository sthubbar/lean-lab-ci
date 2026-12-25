#!/usr/bin/env python3
"""Tests for research/w10000/CONS/scripts/apply_records.py. AI wrote this.
No network, no Lean: every run is a subprocess on a fixture checkout in a tempfile dir, never the real repo.
python3 -m unittest scripts/test_cx09_apply_records.py"""
import os, subprocess, sys, tempfile, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "research", "w10000", "CONS", "scripts", "apply_records.py")
HEADER = "id\tverdict\tpath\tstatements\told\tnew\twhere\tnote"


def row(path, old, new, where, iid="R1", verdict="CONFIRMED", stm="no"):
    return "\t".join([iid, verdict, path, stm, old, new, where, "n"])


class Apply(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.root = os.path.join(self.tmp.name, "checkout"); os.makedirs(self.root)

    def put(self, path, text):
        p = os.path.join(self.root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f: f.write(text.encode("utf-8"))

    def get(self, path):
        with open(os.path.join(self.root, path), "rb") as f: return f.read().decode("utf-8")

    def run_rows(self, *rows):
        src = os.path.join(self.tmp.name, "recheck.tsv")
        with open(src, "w", encoding="utf-8", newline="") as f: f.write("\n".join([HEADER, *rows]) + "\n")
        return subprocess.run([sys.executable, SCRIPT, self.root, src], cwd=self.tmp.name, capture_output=True,
                              text=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))

    def ok(self, *rows):
        r = self.run_rows(*rows)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout

    def refused(self, *rows):
        r = self.run_rows(*rows)
        self.assertNotEqual(r.returncode, 0, r.stdout)
        self.assertIn("AssertionError", r.stderr)


class Gate(Apply):
    def test_confirmed_and_fixed_are_applied(self):
        self.put("d/A.md", "one\ntwo\n")
        out = self.ok(row("d/A.md", "one", "ONE", "replace:1"),
                      row("d/A.md", "two", "TWO", "replace:2", iid="R2", verdict="FIXED"))
        self.assertEqual(self.get("d/A.md"), "ONE\nTWO\n")
        self.assertIn("edit R2 d/A.md 2", out)

    def test_other_verdicts_are_skipped(self):
        self.put("d/A.md", "one\n")
        for v in ("REJECTED", "", "confirmed", "CONFIRMED ", "UNSURE"):
            self.assertEqual(self.ok(row("d/A.md", "one", "ONE", "replace:1", verdict=v)), "", v)
        self.assertEqual(self.get("d/A.md"), "one\n")

    def test_only_statements_flag_no_is_applied(self):
        self.put("d/A.md", "one\n")
        for s in ("yes", "", "No"):
            self.assertEqual(self.ok(row("d/A.md", "one", "ONE", "replace:1", stm=s)), "", s)
        self.assertEqual(self.get("d/A.md"), "one\n")

    def test_empty_new_is_skipped(self):
        self.put("d/A.md", "one\n")
        self.assertEqual(self.ok(row("d/A.md", "one", "", "replace:1")), "")
        self.assertEqual(self.get("d/A.md"), "one\n")

    def test_short_row_and_blank_lines_are_skipped(self):
        self.assertEqual(self.ok("R1\tCONFIRMED\td/A.md\tno", "", ""), "")

    def test_header_line_is_never_applied(self):
        self.put("d/A.md", "one\n")
        src = os.path.join(self.tmp.name, "h.tsv")
        with open(src, "w", encoding="utf-8") as f: f.write(row("d/A.md", "one", "ONE", "replace:1") + "\n")
        r = subprocess.run([sys.executable, SCRIPT, self.root, src], cwd=self.tmp.name, capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout, self.get("d/A.md")), (0, "", "one\n"))

    def test_statements_file_marked_no_aborts_before_any_write(self):
        self.put("d/A.md", "one\n"); self.put("d/STATEMENTS.md", "twin\n")
        self.refused(row("d/A.md", "one", "ONE", "replace:1"),
                     row("d/STATEMENTS.md", "twin", "x", "replace:1", iid="R2"))
        self.assertEqual((self.get("d/A.md"), self.get("d/STATEMENTS.md")), ("one\n", "twin\n"))


class NewFile(Apply):
    def test_creates_parents_and_one_final_newline(self):
        out = self.ok(row("x/y/N.md", "", r"a\nb\n\n", "new_file"))
        self.assertEqual(self.get("x/y/N.md"), "a\nb\n")
        self.assertIn("new x/y/N.md", out)

    def test_existing_file_is_not_overwritten(self):
        self.put("d/A.md", "keep\n")
        self.refused(row("d/A.md", "", "gone", "new_file"))
        self.assertEqual(self.get("d/A.md"), "keep\n")


class Edits(Apply):
    def test_replace_without_number_needs_one_hit(self):
        self.put("d/A.md", "aa\nbb\n")
        self.ok(row("d/A.md", "bb", "cc", "replace"))
        self.assertEqual(self.get("d/A.md"), "aa\ncc\n")

    def test_replace_without_number_refuses_zero_or_two_hits(self):
        self.put("d/A.md", "aa\naa\n")
        self.refused(row("d/A.md", "aa", "cc", "replace"))
        self.refused(row("d/A.md", "zz", "cc", "replace"))
        self.assertEqual(self.get("d/A.md"), "aa\naa\n")

    def test_papers_md_picks_the_pinned_line(self):
        self.put("PAPERS.md", "row STATED\n" * 90)
        self.ok(row("PAPERS.md", "STATED", "PROVED", "replace", iid="M6-155"))
        lines = self.get("PAPERS.md").split("\n")
        self.assertEqual(lines[79], "row PROVED")
        self.assertEqual(lines.count("row STATED"), 89)

    def test_wrong_line_number_is_refused(self):
        self.put("d/A.md", "one\ntwo\n")
        self.refused(row("d/A.md", "two", "TWO", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "one\ntwo\n")

    def test_only_first_occurrence_replaced(self):
        self.put("d/A.md", "x x\n")
        self.ok(row("d/A.md", "x", "y", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "y x\n")

    def test_abs_a_f_replaces_every_occurrence(self):
        self.put("d/A.md", "|A_F| and |A_F|\n")
        self.ok(row("d/A.md", "|A_F|", "#A_F", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "#A_F and #A_F\n")

    def test_second_run_does_not_double_apply(self):
        self.put("d/A.md", "n\n")
        r = row("d/A.md", "n", "n checked", "replace:1")
        self.ok(r); self.ok(r)
        self.assertEqual(self.get("d/A.md"), "n checked\n")

    def test_append_to_line(self):
        self.put("d/A.md", "one   \ntwo\n")
        self.ok(row("d/A.md", "", " more  ", "append_to_line:1"))
        self.assertEqual(self.get("d/A.md"), "one more\ntwo\n")

    def test_empty_old_with_other_kind_is_refused(self):
        self.put("d/A.md", "one\n")
        self.refused(row("d/A.md", "", "x", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "one\n")

    def test_after_line_numbers_refer_to_the_original_file(self):
        self.put("d/A.md", "1\n2\n3\n")
        self.ok(row("d/A.md", "", r"1a\n1b", "after_line:1"),
                row("d/A.md", "", "2a", "after_line:2", iid="R2"),
                row("d/A.md", "3", "three", "replace:3", iid="R3"))
        self.assertEqual(self.get("d/A.md"), "1\n1a\n1b\n2\n2a\nthree\n")

    def test_end_of_file(self):
        self.put("d/A.md", "one\n\n\n")
        self.ok(row("d/A.md", "", r"two\nthree\n", "end_of_file"))
        self.assertEqual(self.get("d/A.md"), "one\ntwo\nthree\n")

    def test_crlf_is_kept_for_inserts_and_tail(self):
        self.put("d/A.md", "one\r\ntwo\r\n")
        self.ok(row("d/A.md", "", r"a\nb", "after_line:1"),
                row("d/A.md", "", r"c\nd", "end_of_file", iid="R2"))
        self.assertEqual(self.get("d/A.md"), "one\r\na\r\nb\r\ntwo\r\nc\r\nd\r\n")

    @unittest.expectedFailure  # BUG 1, see research/cx/CX09/reports/apply_records.md
    def test_shortening_replacement_is_applied(self):
        self.put("d/A.md", "status PROVED CONDITIONAL\n")
        self.ok(row("d/A.md", "PROVED CONDITIONAL", "PROVED", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "status PROVED\n")

    @unittest.expectedFailure  # BUG 2, see research/cx/CX09/reports/apply_records.md
    def test_crlf_is_kept_for_multiline_replacement(self):
        self.put("d/A.md", "one\r\ntwo\r\n")
        self.ok(row("d/A.md", "one", r"a\nb", "replace:1"))
        self.assertEqual(self.get("d/A.md"), "a\r\nb\r\ntwo\r\n")


if __name__ == "__main__":
    unittest.main()
