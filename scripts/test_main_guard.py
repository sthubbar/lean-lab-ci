#!/usr/bin/env python3
"""Tests for scripts/main_guard.py and .githooks/pre-push, on throwaway repositories. No network. python3 scripts/test_main_guard.py"""
import os, shutil, subprocess, tempfile, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# An inherited GIT_DIR would point these commits and pushes at the real repository.
for _k in [k for k in os.environ if k.startswith("GIT_")]: del os.environ[_k]


class Guard(unittest.TestCase):
    REMOTE = "Lean-Lab.git"

    def setUp(self):
        t = tempfile.TemporaryDirectory(); self.addCleanup(t.cleanup); self.t = t.name
        self.remote = os.path.join(self.t, self.REMOTE); self.repo = os.path.join(self.t, "repo")
        self.git("init", "-q", "--bare", "-b", "main", self.remote, cwd=self.t)
        self.git("clone", "-q", self.remote, self.repo, cwd=self.t); self.git("checkout", "-q", "-B", "main")
        for i in range(60): self.write(f"d/{i}.txt", f"d{i}\n")
        self.commit(); self.git("push", "-q", "origin", "main")

    def run_git(self, *a, cwd=None, **env):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false",
                               "-c", "core.hooksPath=" + os.path.join(ROOT, ".githooks"), *a],
                              cwd=cwd or self.repo, capture_output=True, text=True, env=dict(os.environ, **env))

    def git(self, *a, **k):
        p = self.run_git(*a, **k); self.assertEqual(p.returncode, 0, p.stderr); return p.stdout

    def write(self, path, text="x\n"):
        p = os.path.join(self.repo, path); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f: f.write(text)

    def commit(self): self.git("add", "-A"); self.git("commit", "-qm", "c")

    def refused(self, why, *a, **k):
        before = self.git("rev-parse", "main", cwd=self.remote)
        p = self.run_git("push", *(a or ("origin", "main")), **k)
        self.assertNotEqual(p.returncode, 0); self.assertIn(why, p.stderr)
        self.assertEqual(self.git("rev-parse", "main", cwd=self.remote), before)

    def test_ordinary_commit_passes(self):
        self.write("new.txt"); self.commit(); self.git("push", "-q", "origin", "main")

    def test_empty_index_in_a_scratch_clone(self):
        s = os.path.join(self.t, "scratch"); self.git("clone", "-q", "--no-checkout", self.remote, s, cwd=self.t)
        self.git("read-tree", "--empty", cwd=s)
        with open(os.path.join(s, "one.txt"), "w") as f: f.write("x\n")
        self.git("add", "one.txt", cwd=s); self.git("commit", "-qm", "c", cwd=s)
        self.refused("deletes 60 files", cwd=s)

    def test_nested_copy_even_with_bulk_ok(self):
        self.write("lean-lab/LeanLab/a.txt"); self.commit()
        self.refused("copied inside itself", LEANLAB_BULK_OK="1")

    def test_force_push_and_deletion(self):
        old = self.git("rev-parse", "HEAD").strip(); self.write("a.txt"); self.commit(); self.git("push", "-q", "origin", "main")
        self.git("reset", "-q", "--hard", old); self.write("b.txt"); self.commit()
        self.refused("not a fast forward", "--force", "origin", "main")
        self.refused("deletes main", "origin", ":main")

    def test_bulk_change_needs_the_flag(self):
        for i in range(401): self.write(f"e/{i}.txt")
        self.commit(); self.refused("adds or edits 401 files")
        self.git("push", "-q", "origin", "main", LEANLAB_BULK_OK="1")

    def test_retiring_to_old_is_no_loss(self):
        os.makedirs(os.path.join(self.repo, "d", "old"))
        for i in range(40): self.git("mv", f"d/{i}.txt", f"d/old/20261225-{i}.txt")
        self.commit(); self.git("push", "-q", "origin", "main")

    def test_moving_500_files_is_free(self):
        for i in range(500): self.write(f"LeanLab/LeanLab/m/{i}.log", f"{i}\n")
        self.commit(); self.git("push", "-q", "origin", "main", LEANLAB_BULK_OK="1")
        os.makedirs(os.path.join(self.repo, "LeanLab/LeanLab/old")); self.git("mv", "LeanLab/LeanLab/m", "LeanLab/LeanLab/old/m"); self.commit(); self.git("push", "-q", "origin", "main")

    def test_a_stray_copy_can_be_moved_out(self):
        for i in range(40): self.write(f"lean-lab/LeanLab/LeanLab/T/{i}.lean", f"{i}\n")
        self.commit(); self.git("push", "-q", "--no-verify", "origin", "main")
        os.makedirs(os.path.join(self.repo, "lean-lab/old")); os.makedirs(os.path.join(self.repo, "LeanLab/LeanLab"))
        self.git("mv", "lean-lab/LeanLab/LeanLab/T/0.lean", "lean-lab/old/20261225-0.lean"); self.git("mv", "lean-lab/LeanLab/LeanLab/T", "LeanLab/LeanLab/T")
        self.commit(); self.git("push", "-q", "origin", "main")

    def test_a_clone_added_as_a_link(self):
        self.git("clone", "-q", self.remote, os.path.join(self.repo, "tmpclone")); self.commit(); self.refused("adds a clone inside")

    def test_one_old_file_does_not_hide_many_losses(self):
        for i in range(60): self.write(f"C/{i}/CLAIM", f"{i}\n")
        self.commit(); self.git("push", "-q", "origin", "main"); self.git("rm", "-rq", "C"); self.write("old/C/CLAIM", "0\n"); self.commit()
        self.refused("deletes 59 files")

    def test_reverting_a_wipe_passes(self):
        for i in range(450): self.write(f"w/{i}.txt", f"{i}\n")
        self.commit(); self.git("push", "-q", "origin", "main", LEANLAB_BULK_OK="1")
        self.git("rm", "-rq", "w"); self.git("commit", "-qm", "wipe"); self.git("push", "-q", "--no-verify", "origin", "main")
        self.git("revert", "--no-edit", "HEAD"); self.git("push", "-q", "origin", "main")

    def test_a_ref_with_spaces_is_still_judged(self):
        self.git("rm", "-rq", "d"); self.write("k.txt"); self.git("add", "-A"); self.git("commit", "-qm", "wipe it all")
        self.refused("deletes 60 files", "origin", ":/wipe it:refs/heads/main")

    def test_other_branches_are_free(self):
        self.git("rm", "-rq", "d"); self.write("z.txt"); self.commit(); self.git("push", "-q", "origin", "HEAD:work")

    def test_the_clones_own_hook_still_runs(self):
        h = os.path.join(self.repo, ".git", "hooks", "pre-push"); os.makedirs(os.path.dirname(h), exist_ok=True)
        with open(h, "w") as f: f.write("#!/bin/sh\necho own hook says no >&2\nexit 1\n")
        os.chmod(h, 0o755); self.write("n.txt"); self.commit(); self.refused("own hook says no")


class SessionStart(Guard):
    def start(self, remote="true", hooks=None):
        home = os.path.join(self.t, "home"); b = os.path.join(self.t, "bin"); proj = os.path.join(self.t, "proj")
        for d in (home, b, os.path.join(proj, "LeanLab"), os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v1.0.0")): os.makedirs(d, exist_ok=True)
        with open(os.path.join(proj, "LeanLab", "lean-toolchain"), "w") as f: f.write("leanprover/lean4:v1.0.0\n")
        for d in (".githooks", "scripts"): shutil.copytree(os.path.join(ROOT, d), os.path.join(proj, d), dirs_exist_ok=True)
        for n in ("elan", "lake", "curl"):
            with open(os.path.join(b, n), "w") as f: f.write("#!/bin/sh\n")
            os.chmod(os.path.join(b, n), 0o755)
        e = dict(os.environ, HOME=home, PATH=b + os.pathsep + os.environ["PATH"], CLAUDE_CODE_REMOTE=remote, CLAUDE_PROJECT_DIR=proj,
                 CLAUDE_ENV_FILE=os.path.join(self.t, "env"), LEANLAB_STATE_DIR=self.t)
        e.pop("XDG_CONFIG_HOME", None)
        if hooks: subprocess.run(["git", "config", "--global", "core.hooksPath", hooks], env=e, check=True)
        p = subprocess.run(["bash", os.path.join(ROOT, ".claude", "hooks", "session-start.sh")], env=e, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.e = e
        return subprocess.run(["git", "config", "--global", "core.hooksPath"], env=e, capture_output=True, text=True).stdout.strip()

    def test_cloud_session_gets_the_guard(self):
        for _ in range(2): self.assertTrue(self.start().endswith(".lean-lab-guard/.githooks"))
        self.git("rm", "-rq", "d"); self.write("z.txt"); self.commit()
        p = subprocess.run(["git", "push", "origin", "main"], cwd=self.repo, env=self.e, capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0); self.assertIn("MAIN GUARD", p.stderr)
        h = os.path.join(self.repo, ".git", "hooks", "pre-commit"); os.makedirs(os.path.dirname(h), exist_ok=True)
        with open(h, "w") as f: f.write("#!/bin/sh\nexit 1\n")
        os.chmod(h, 0o755)
        c = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "--allow-empty", "-qm", "c"]
        self.assertNotEqual(subprocess.run(c, cwd=self.repo, env=self.e, capture_output=True).returncode, 0, "the clone's own pre-commit must still run")

    def test_a_pc_session_gets_nothing(self): self.assertEqual(self.start(remote="false"), "")
    def test_another_hooks_path_stays(self): self.assertEqual(self.start(hooks="/elsewhere"), "/elsewhere")


class OtherRepository(Guard):
    """The hook is global in a container, so it must leave every other repository alone."""
    REMOTE = "thesis.git"
    def refused(self, why, *a, **k):
        if why.startswith("own hook"): return super().refused(why, *a, **k)
        self.git("push", *(a or ("origin", "main")), **k)
    def test_force_push_and_deletion(self): pass  # the bare test remote refuses to delete its current branch
    def test_bulk_change_needs_the_flag(self):
        for i in range(401): self.write(f"e/{i}.txt")
        self.commit(); self.git("push", "-q", "origin", "main")


if __name__ == "__main__": unittest.main()
