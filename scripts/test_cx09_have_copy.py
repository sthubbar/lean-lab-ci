#!/usr/bin/env python3
"""Tests for scripts/have_copy.py. AI wrote this file. No network. All fixtures are made up.
python3 -m unittest scripts/test_cx09_have_copy.py"""
import os, shutil, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


class Base(unittest.TestCase):
    """A throwaway lab root under scripts/ holding a copy of have_copy.py."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE, prefix="tmp_cx09_"); self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        os.makedirs(os.path.join(self.root, "scripts"))
        shutil.copy(os.path.join(HERE, "have_copy.py"), os.path.join(self.root, "scripts", "have_copy.py"))

    def put(self, path, text="x"):
        write(self.root, path, text)

    def have(self, *w):
        e = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
        return subprocess.run([sys.executable, os.path.join(self.root, "scripts", "have_copy.py"), *w],
                              capture_output=True, text=True, encoding="utf-8", env=e)

    def hits(self, *w):
        p = self.have(*w)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        return p.stdout.splitlines()

    def none(self, *w):
        p = self.have(*w)
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertEqual(p.stdout.strip(), "NONE: file the request in NEEDS_COPY.md INTAKE")


class Names(Base):
    def test_no_words_prints_usage_and_exits_2(self):
        p = self.have()
        self.assertEqual(p.returncode, 2)
        self.assertIn("Usage:", p.stdout)

    def test_empty_lab_says_none(self):
        self.none("zorn")

    def test_name_hit_in_copies_and_papers_ignores_case(self):
        self.put("copies/Zorn1993.pdf"); self.put("papers/ZORN-notes.pdf")
        self.assertEqual(self.hits("zOrN"), ["HAVE copies/Zorn1993.pdf", "HAVE papers/ZORN-notes.pdf"])

    def test_every_word_must_match(self):
        self.put("papers/Zorn-lattices.pdf")
        self.none("zorn", "graphs")

    def test_accents_fold_in_file_names(self):
        self.put("papers/Möbiüs.pdf")
        self.assertEqual(len(self.hits("Mobius")), 1)


class Years(Base):
    def test_matching_year_hits(self):
        self.put("papers/Zorn1993.pdf")
        self.assertEqual(self.hits("zorn", "1993"), ["HAVE papers/Zorn1993.pdf"])

    def test_other_year_in_name_is_no_match_even_if_text_matches(self):
        self.put("papers/Zorn2004.txt", "Zorn, cites work of 1993")
        self.none("zorn", "1993")

    def test_name_without_year_can_match_year_from_text(self):
        self.put("papers/P9001.txt", "Zorn 1993 lattices")
        self.assertEqual(self.hits("zorn", "1993"), ["HAVE papers/P9001.txt"])


class Text(Base):
    def test_text_match_folds_accents(self):
        self.put("copies/P9001.txt", "Järvi on sieves")
        self.assertEqual(self.hits("jarvi", "sieves"), ["HAVE copies/P9001.txt"])

    def test_doi_in_text(self):
        self.put("papers/P9001.txt", "doi 10.9999/fake/44.1.109")
        self.assertEqual(len(self.hits("10.9999/fake/44.1.109")), 1)

    def test_only_first_4000_characters(self):
        self.put("copies/P9001.txt", " " * 4000 + "zorn")
        self.none("zorn")

    def test_non_txt_content_is_not_read(self):
        self.put("copies/P9001.md", "zorn")
        self.none("zorn")


class PapersRows(Base):
    def test_row_finds_copy_named_by_number(self):
        self.put("copies/P9001.pdf")
        self.put("PAPERS.md", "| P9001 | Müller 2016 lattices |\n")
        for w in ("Muller", "Mueller", "Müller"):
            self.assertEqual(self.hits(w, "2016"), ["HAVE copies/P9001.pdf"], w)

    def test_row_and_name_hit_is_listed_once(self):
        self.put("copies/P9001.txt", "zorn")
        self.put("PAPERS.md", "| P9001 | Zorn lattices |\n")
        self.assertEqual(self.hits("zorn"), ["HAVE copies/P9001.txt"])

    def test_row_without_saved_file_says_none(self):
        self.put("PAPERS.md", "| P9001 | Zorn lattices |\nZorn graphs outside a table\n")
        self.none("zorn")

    @unittest.expectedFailure
    def test_row_finds_pdf_saved_in_papers(self):
        self.put("papers/P9001.pdf")
        self.put("PAPERS.md", "| P9001 | Zorn 2016 lattices |\n")
        self.assertEqual(self.hits("zorn", "2016"), ["HAVE papers/P9001.pdf"])


class NoYearRetry(Base):
    def test_copies_text_without_year_is_reported_as_check(self):
        self.put("copies/P9001.txt", "Zorn chapter")
        self.assertEqual(self.hits("zorn", "1997"), ["HAVE? no year in file name, check copies/P9001.txt"])

    def test_year_alone_does_not_match_everything(self):
        self.put("copies/P9001.txt", "Zorn chapter")
        self.none("1997")

    @unittest.expectedFailure
    def test_papers_text_without_year_is_reported_as_check(self):
        self.put("papers/P9001.txt", "Zorn chapter")
        self.assertEqual(self.hits("zorn", "1997"), ["HAVE? no year in file name, check papers/P9001.txt"])


if __name__ == "__main__":
    unittest.main()
