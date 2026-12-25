#!/usr/bin/env python3
"""Tests for lab_state.sh, which rebuilds STATE.md. AI wrote this file.
Each test copies the script into a throwaway folder with fixture ledgers, so the real STATE.md is never touched.
python3 -m unittest scripts/test_cx09_lab_state.py"""
import os, shutil, subprocess, tempfile, time, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def write(root, path, text):
    p = os.path.join(root, path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)


def row(pid, status, avenue="GOLDBACH"):
    return f"| {pid} | {avenue} | A. Author | 2020 | A title | https://example.invalid/{pid} | 5 | 3 | {status} |\n"


HEAD = "# PAPERS, the catalogue\n\n| id | avenue | authors | year | title | link | significance 1-5 | feasibility 1-5 | status |\n|---|---|---|---|---|---|---|---|---|\n"


class LabState(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.lab = os.path.join(self.tmp.name, "lab"); os.makedirs(os.path.join(self.lab, "CLAIMS"))
        shutil.copy(os.path.join(ROOT, "lab_state.sh"), self.lab)
        for n in ("PAPERS.md", "QUEUE.md", "LOG.md", "FINDINGS.md", "IDEAS.md"): write(self.lab, n, "")

    def build(self):
        p = subprocess.run(["bash", os.path.join(self.lab, "lab_state.sh")], cwd=self.tmp.name,
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        with open(os.path.join(self.lab, "STATE.md"), encoding="utf-8") as f: return f.read()

    def section(self, title):
        out = self.build().split("## " + title, 1)[1].split("\n## ", 1)[0]
        return [l for l in out.splitlines()[1:] if l.strip()]


class Papers(LabState):
    def test_one_status_per_row_is_counted(self):
        write(self.lab, "PAPERS.md", HEAD + row("P0001", "PARTIAL 2 of 3") + row("P0002", "STATED; copy saved")
              + row("P0003", "VERIFIED") + row("P0004", "ERROR FOUND F-0001") + row("P0005", "BLOCKED")
              + row("P0006", "CATALOGUED") + row("P0007", "STATED; main result CONDITIONAL ON x", "CHECK"))
        self.assertEqual(self.section("Papers by status"), [
            "- CATALOGUED: 1", "- STATED: 2", "- PARTIAL: 1", "- VERIFIED: 1", "- ERROR FOUND: 1", "- BLOCKED: 1",
            "- of these, main result CONDITIONAL on a cited input: 1", "- GOLDBACH rows: 6"])

    def test_status_word_outside_the_status_column_is_ignored(self):
        write(self.lab, "PAPERS.md", "Status: CATALOGUED, STATED, VERIFIED, BLOCKED.\n" + HEAD
              + row("P0001", "STATED").replace("A title", "VERIFIED computation"))
        self.assertIn("- VERIFIED: 0", self.section("Papers by status"))

    @unittest.expectedFailure
    def test_a_stated_row_whose_note_says_verified_is_not_a_verified_paper(self):
        write(self.lab, "PAPERS.md", HEAD + row("P0005", "STATED; statement wording VERIFIED against the pdf"))
        self.assertIn("- VERIFIED: 0", self.section("Papers by status"))


class Runs(LabState):
    def test_heartbeat_age_and_text(self):
        write(self.lab, "RUNS/run7.heartbeat", "building\nPNTPort\n")
        old = time.time() - 600; os.utime(os.path.join(self.lab, "RUNS/run7.heartbeat"), (old, old))
        lines = self.section("Active runs")
        self.assertEqual(len(lines), 1)
        self.assertRegex(lines[0], r"^- run7, 1[01] min since heartbeat, building PNTPort")

    def test_no_heartbeats_gives_an_empty_section(self):
        self.assertEqual(self.section("Active runs"), [])

    def test_last_ten_dated_log_lines(self):
        write(self.lab, "LOG.md", "# LOG\n" + "".join(f"20261016T{h:02d}00Z-1 | U-{h:04d} | 0\n" for h in range(12)))
        lines = self.section("Last 10 runs")
        self.assertEqual(len(lines), 10)
        self.assertTrue(lines[0].startswith("- 20261016T0200Z"), lines)
        self.assertTrue(lines[-1].startswith("- 20261016T1100Z"), lines)

    @unittest.expectedFailure
    def test_cloud_and_pc_log_lines_are_runs(self):
        write(self.lab, "LOG.md", "20261016T1607Z-22762 | U-0001 | 0\nCLOUD long-task 2026-12-22 T1 batches 1 to 4\n"
              "PC 20261225T1124Z-10041 | 4 units T1\n")
        out = "\n".join(self.section("Last 10 runs"))
        self.assertIn("CLOUD long-task", out)
        self.assertIn("PC 20261225T1124Z-10041", out)


class Claims(LabState):
    def test_live_claim_listed_and_old_folder_hidden(self):
        write(self.lab, "CLAIMS/BHP1997/CLAIM", "CLOUD s1 2026-12-25T10:00Z\n")
        write(self.lab, "CLAIMS/old/X/CLAIM", "CLOUD s0 2026-10-01T10:00Z\n")
        self.assertEqual(self.section("Claimed units"), ["- BHP1997"])

    @unittest.expectedFailure
    def test_released_claim_is_not_listed_as_claimed(self):
        write(self.lab, "CLAIMS/Akeno2026/CLAIM",
              "CODEX task14 2026-10-21T19:02Z pre-claimed\nRELEASED lmerge-20261025T2015Z\n")
        self.assertEqual(self.section("Claimed units"), [])


class OpenUnits(LabState):
    def test_newest_line_wins_and_done_and_dropped_are_hidden(self):
        write(self.lab, "QUEUE.md", "# QUEUE, append only, newest line for an id wins\n\n"
              "U-0001 | SETUP | none | make project | OPEN\nU-0002 | CATALOGUE | GOLDBACH | rows | OPEN\n"
              "U-0003 | CATALOGUE | CHECK | listings | OPEN\nU-0004 | DISCOVER | Kai | claims | OPEN\n"
              "U-0001 | SETUP | none | made | DONE\nU-0003 | CATALOGUE | CHECK | removed | DROPPED\n"
              "U-0004 | DISCOVER | Kai | claims | CLAIMED by 20261016T1703Z-1358\n")
        self.assertEqual(self.section("Open units, newest status per id"), [
            "- U-0002 | CATALOGUE | GOLDBACH | rows | OPEN",
            "- U-0004 | DISCOVER | Kai | claims | CLAIMED by 20261016T1703Z-1358"])

    @unittest.expectedFailure
    def test_done_with_who_or_when_is_not_open(self):
        write(self.lab, "QUEUE.md", "U-1080 | PROVE | P0012 | proved | DONE by PC 20261019T1603Z-20267\n"
              "U-5150 to U-5157 | RENUMBER | P0069 | renumbered | DONE 2026-10-19T04:43Z\n")
        self.assertEqual(self.section("Open units, newest status per id"), [])


class Tail(LabState):
    def test_audit_counts_findings_and_ideas(self):
        write(self.lab, "AUDIT.md", "# AUDIT\nCOUNTS: theorems 10 | PROVED 8\n")
        write(self.lab, "FINDINGS.md", "## F-0001 a\ntext\n## F-0002 b\n")
        write(self.lab, "IDEAS.md", "## I-0001 a\n### not counted\n")
        self.assertEqual(self.section("Audit, build evidence"), ["- COUNTS: theorems 10 | PROVED 8"])
        self.assertIn("## Findings: 2. Ideas: 1.", self.build())

    def test_missing_audit_and_other_cwd_still_build(self):
        out = self.build()
        self.assertRegex(out, r"^# Lean Lab STATE, rebuilt \d{4}-\d\d-\d\dT\d\d:\d\dZ\n")
        self.assertEqual(self.section("Audit, build evidence"), [])
        self.assertFalse(os.path.exists(os.path.join(self.tmp.name, "STATE.md")))


if __name__ == "__main__":
    unittest.main()
