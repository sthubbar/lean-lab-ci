#!/usr/bin/env python3
"""Tests for .claude/hooks. No network, no Lean. python3 scripts/test_hooks.py"""
import json, os, subprocess, tempfile, time, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GUARD = os.path.join(ROOT, ".claude", "hooks", "stop-guard.sh")
START = os.path.join(ROOT, ".claude", "hooks", "session-start.sh")


def git(cwd, *a):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", *a],
                   cwd=cwd, check=True, capture_output=True)


# An inherited GIT_DIR or GIT_INDEX_FILE would point these commits and pushes at the real repository.
for _k in [k for k in os.environ if k.startswith("GIT_")]: del os.environ[_k]


class StopGuard(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        t = self.tmp.name
        self.state = os.path.join(t, "state"); os.mkdir(self.state)
        remote = os.path.join(t, "remote.git"); self.repo = os.path.join(t, "repo")
        git(t, "init", "-q", "--bare", remote)
        git(t, "clone", "-q", remote, self.repo)
        self.write("a.txt", "a"); git(self.repo, "add", "."); git(self.repo, "commit", "-qm", "a")
        git(self.repo, "push", "-q", "origin", "HEAD")

    def write(self, name, text, where=None):
        with open(os.path.join(where or self.repo, name), "w") as f: f.write(text)

    def run_guard(self, payload=None, **env):
        e = dict(os.environ, LEANLAB_STATE_DIR=self.state, CLAUDE_PROJECT_DIR=self.repo)
        e.pop("LEANLAB_MIN_MINUTES", None); e.update(env)
        p = subprocess.run(["bash", GUARD], input=json.dumps(payload or {}), capture_output=True, text=True, env=e)
        self.assertEqual(p.returncode, 0, p.stderr)
        return json.loads(p.stdout) if p.stdout.strip() else None

    def assertBlocked(self, out, word):
        self.assertIsNotNone(out, "expected a block"); self.assertEqual(out["decision"], "block"); self.assertIn(word, out["reason"])

    def test_finished_work_stops_at_once(self):
        self.assertIsNone(self.run_guard())

    def test_uncommitted_change_blocks(self):
        self.write("a.txt", "b")
        self.assertBlocked(self.run_guard(), "uncommitted")

    def test_untracked_file_blocks(self):
        self.write("new.txt", "n")
        self.assertBlocked(self.run_guard(), "uncommitted")

    def test_unpushed_commit_blocks(self):
        self.write("a.txt", "b"); git(self.repo, "commit", "-qam", "b")
        self.assertBlocked(self.run_guard(), "not pushed")

    def test_final_report_stops_with_unfinished_work(self):
        self.write("a.txt", "b")
        self.assertIsNone(self.run_guard({"last_assistant_message": "FINAL REPORT\nDone."}))

    def transcript(self, content):
        p = os.path.join(self.tmp.name, "t.jsonl")
        self.write("t.jsonl", json.dumps({"type": "assistant", "message": {"content": content}}) + "\n", self.tmp.name)
        return p

    def test_final_report_in_transcript_text(self):
        self.write("a.txt", "b")
        self.assertIsNone(self.run_guard({"transcript_path": self.transcript([{"type": "text", "text": "FINAL REPORT"}])}))

    def test_final_report_in_a_tool_call_does_not_count(self):
        self.write("a.txt", "b")
        t = self.transcript([{"type": "tool_use", "name": "Write", "input": {"content": "FINAL REPORT"}}])
        self.assertBlocked(self.run_guard({"transcript_path": t}), "uncommitted")

    def test_second_stop_right_after_a_block_passes(self):
        self.write("a.txt", "b")
        self.assertBlocked(self.run_guard(), "uncommitted")
        self.assertIsNone(self.run_guard({"stop_hook_active": True}))

    def test_optional_minimum(self):
        self.assertBlocked(self.run_guard(LEANLAB_MIN_MINUTES="60"), "minimum")
        self.write("leanlab_start", str(int(time.time()) - 61 * 60), self.state)
        self.assertIsNone(self.run_guard(LEANLAB_MIN_MINUTES="60"))

    def test_bad_minimum_is_ignored(self):
        self.assertIsNone(self.run_guard(LEANLAB_MIN_MINUTES="soon"))

    def test_limits(self):
        self.write("a.txt", "b")
        self.write("leanlab_blocks", "40", self.state)
        self.assertIsNone(self.run_guard())
        self.write("leanlab_blocks", "0", self.state)
        self.write("leanlab_start", str(int(time.time()) - 181 * 60), self.state)
        self.assertIsNone(self.run_guard())


class SessionStart(unittest.TestCase):
    def test_does_nothing_outside_the_cloud(self):
        with tempfile.TemporaryDirectory() as t:
            e = dict(os.environ, LEANLAB_STATE_DIR=t, CLAUDE_CODE_REMOTE="false")
            p = subprocess.run(["bash", START], capture_output=True, text=True, env=e)
            self.assertEqual((p.returncode, p.stdout, os.listdir(t)), (0, "", []))

    def test_cloud_start_with_stub_tools(self):
        with tempfile.TemporaryDirectory() as t:
            proj, home, bin_, state = (os.path.join(t, n) for n in ("proj", "home", "bin", "state"))
            os.makedirs(os.path.join(proj, "LeanLab")); os.makedirs(bin_); os.makedirs(state)
            os.makedirs(os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v1.0.0"))
            with open(os.path.join(proj, "LeanLab", "lean-toolchain"), "w") as f: f.write("leanprover/lean4:v1.0.0\n")
            for name in ("elan", "lake", "curl"):
                p = os.path.join(bin_, name)
                with open(p, "w") as f: f.write(f"#!/bin/sh\necho {name} \"$@\" >> {t}/calls\n")
                os.chmod(p, 0o755)
            envfile = os.path.join(t, "envfile")
            e = dict(os.environ, HOME=home, PATH=bin_ + ":/usr/bin:/bin", CLAUDE_CODE_REMOTE="true",
                     CLAUDE_PROJECT_DIR=proj, CLAUDE_ENV_FILE=envfile, LEANLAB_STATE_DIR=state)
            p = subprocess.run(["bash", START], capture_output=True, text=True, env=e)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn("Mathlib cache: ok", p.stdout)
            self.assertTrue(os.path.getsize(os.path.join(state, "leanlab_start")))
            with open(os.path.join(t, "calls")) as f: calls = f.read()
            self.assertIn("lake exe cache get", calls); self.assertNotIn("curl", calls)


if __name__ == "__main__":
    unittest.main()
