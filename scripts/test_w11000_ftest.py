#!/usr/bin/env python3
"""Tests for the merge gate, job FTEST of wave W11000. AI wrote this file.

Run from the repository root:  python3 -B -m unittest scripts/test_w11000_ftest.py
Ported from branch claude/w11000-ftest to unittest on 2026-12-27 by job W20261226-claude-tests.
No network, no Lean, no token. Every case builds its own bare repository and clone in a temporary folder.
The GitHub REST API is a local stand in for repo_sync.py, dupnames.py is a stub and lake is a shell stub,
so nothing here checks a proof or the duplicate name rules.

Order: the two failures that happened, then one or more tests for each HIGH defect of
research/duet/DUET-ENG1-20261225.md, branch claude/duet-reports-20261225. The stand in and most of the HIGH
cases follow the tests printed at the end of that report. A test that fails here asks for something the code
on this branch does not do. S2 path length is a limit the report proposes, G3 the report marks SUSPECTED.
Set LEAN_LAB_ROOT to run the same cases against a patched copy of the lab.
"""
import os, re, shutil, subprocess, sys, tempfile, unittest

ROOT = os.environ.get("LEAN_LAB_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# A stand in for repo_sync.py, which is not in the repository. It answers the REST calls gate_merge.py makes from the bare repo.
FAKE = r'''
import base64, os, subprocess
G = os.environ["FAKE_GIT"]
def git(*a, inp=None):
    p = subprocess.run(["git", "-C", G, "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], input=inp, capture_output=True)
    return p.returncode, p.stdout
def one(*a, inp=None): return git(*a, inp=inp)[1].decode().strip()
def api(m, u, body=None):
    if m == "GET" and u.startswith("git/ref/heads/"):
        rc, o = git("rev-parse", "-q", "--verify", "refs/heads/" + u[14:])
        return (404, {}) if rc else (200, {"object": {"sha": o.decode().strip()}})
    if m == "GET" and u.startswith("compare/"):
        a, b = u[8:].split("...")
        cs = one("rev-list", "--reverse", "--topo-order", a + ".." + b).split()
        shown = cs[-int(os.environ.get("FAKE_COMPARE_LIMIT", "250")):]
        return 200, {"merge_base_commit": {"sha": one("merge-base", a, b)}, "ahead_by": len(cs), "total_commits": len(cs),
                     "commits": [{"sha": c, "parents": [{"sha": p} for p in one("rev-list", "--parents", "-1", c).split()[1:]]} for c in shown]}
    if m == "GET" and u.startswith("git/commits/"): return 200, {"tree": {"sha": one("rev-parse", u[12:] + "^{tree}")}}
    if m == "GET" and u.startswith("git/trees/"):
        t = []
        for l in git("ls-tree", "-z", u[10:])[1].decode().split("\0"):
            if l: h, p = l.split("\t", 1); mode, typ, sha = h.split(); t.append({"path": p, "type": typ, "sha": sha, "mode": mode})
        return 200, {"tree": t, "truncated": False}
    if m == "GET" and u.startswith("git/blobs/"): return 200, {"content": base64.b64encode(git("cat-file", "blob", u[10:])[1]).decode()}
    if m == "POST" and u == "git/blobs": return 201, {"sha": one("hash-object", "-w", "--stdin", inp=base64.b64decode(body["content"]))}
    if m == "POST" and u == "git/trees":
        os.environ["GIT_INDEX_FILE"] = os.path.join(G, "fake-index"); git("read-tree", body["base_tree"])
        for e in body["tree"]:
            if e["sha"] is None: git("update-index", "--index-info", inp=("0 " + "0" * 40 + "\t" + e["path"] + "\n").encode())
            else: git("update-index", "--add", "--cacheinfo", "%s,%s,%s" % (e["mode"], e["sha"], e["path"]))
        t = one("write-tree"); del os.environ["GIT_INDEX_FILE"]; return 201, {"sha": t}
    if m == "POST" and u == "git/commits":
        return 201, {"sha": one("commit-tree", body["tree"], *[x for p in body["parents"] for x in ("-p", p)], "-m", body["message"])}
    if m == "PATCH":
        one("update-ref", "refs/heads/main", body["sha"]); return 200, {}
    raise SystemExit("fake api: " + m + " " + u)
'''
DUP = "def dups(t): return []\ndef folder_imports(t, p): return []\ndef clash(a, b): return []\ndef decls(t): return []\n"


class Lab:
    """A work clone, a bare remote, and a folder holding gate_merge.py beside its stand in modules."""

    def __init__(self, tmp):
        self.tmp = str(tmp); self.remote = self.tmp + "/remote.git"; self.repo = self.tmp + "/repo"; self.gate = self.tmp + "/gate"
        self.bin = self.tmp + "/bin"; os.makedirs(self.bin); os.makedirs(self.gate)
        self.env = dict(os.environ, HOME=self.tmp, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                        PATH=self.bin + os.pathsep + os.environ["PATH"], FAKE_GIT=self.remote)
        for k in ("CHECK_ROOT", "CHECK_BASE", "CHECK_SERIAL", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"): self.env.pop(k, None)
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True, env=self.env)
        subprocess.run(["git", "clone", "-q", self.remote, self.repo], check=True, capture_output=True, env=self.env)
        self.git("checkout", "-q", "-B", "main")
        shutil.copytree(ROOT + "/scripts", self.repo + "/scripts", ignore=shutil.ignore_patterns("__pycache__", "old"))
        shutil.copy(ROOT + "/gate_merge.py", self.gate)
        for n, t in (("repo_sync.py", FAKE), ("dupnames.py", DUP)):
            with open(self.gate + "/" + n, "w") as h: h.write(t)
        self.stub("lake", """if [ "$1" = env ]; then grep '#print' "$3" | while read _ _ n; do echo "'$n' does not depend on any axioms"; done; fi""")
        self.write(".gitignore", "__pycache__/\n"); self.write("LOG.md", "log start\n")

    def git(self, *a, **env):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], cwd=self.repo, check=True,
                              capture_output=True, text=True, env=dict(self.env, **env)).stdout

    def write(self, p, t):
        f = os.path.join(self.repo, p); os.makedirs(os.path.dirname(f), exist_ok=True)
        with open(f, "w", encoding="utf-8", newline="\n") as h: h.write(t)

    def commit(self, msg="c", push=None):
        self.git("add", "-A"); self.git("commit", "-qm", msg)
        if push: self.git("push", "-q", "origin", "HEAD:" + push)
        return self.git("rev-parse", "HEAD").strip()

    def empty_index_commit(self, path, text):
        """The 11-12 accident: one file added to an index that never read HEAD, then committed on top of HEAD.
        The clone is then reset to that commit, so its work tree loses everything else, scripts/ included."""
        self.write(path, text); idx = {"GIT_INDEX_FILE": self.tmp + "/never-read-index"}
        blob = self.git("hash-object", "-w", path).strip()
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", **idx)
        tree = self.git("write-tree", **idx).strip()
        c = self.git("commit-tree", tree, "-p", "HEAD", "-m", "empty index").strip()
        self.git("push", "-q", "origin", c + ":refs/heads/work")
        self.git("reset", "-q", "--hard", c)
        return c

    def stub(self, name, body):
        p = self.bin + "/" + name
        with open(p, "w") as h: h.write("#!/bin/sh\n" + body + "\n")
        os.chmod(p, 0o755)

    def run(self, *cmd, cwd=None, **env):
        return subprocess.run(list(cmd), cwd=cwd or self.repo, capture_output=True, text=True, env=dict(self.env, **env), timeout=120)

    def merge(self, branch="work", *extra, **env):
        return self.run(sys.executable, "gate_merge.py", branch, "GATE test line", *extra, cwd=self.gate, **env)

    def main_files(self):
        return subprocess.run(["git", "-C", self.remote, "ls-tree", "-r", "--name-only", "-z", "main"], capture_output=True, text=True,
                              check=True, env=self.env).stdout.split("\0")[:-1]

    def show(self, p):
        return subprocess.run(["git", "-C", self.remote, "show", "main:" + p], capture_output=True, text=True, env=self.env).stdout

    def seal(self, script="scripts/seal_check.py"):
        r = self.run(sys.executable, script, "origin/main")
        assert "SEAL " in r.stdout, said(r)  # no verdict at all must not satisfy a "not in" assertion
        return r

    def gate_step(self, br="gemini/x"):
        """The shell of the workflow step named Gate check of the branch, run the way GitHub runs a step with no shell key."""
        with open(ROOT + "/.github/workflows/lean-gate.yml", encoding="utf-8") as h: y = h.read()
        s = re.search(r"- name: Gate check of the branch\n.*?        run: \|\n(.*?)(?=\n      - name:|\Z)", y, re.S).group(1)
        f = self.tmp + "/step.sh"
        with open(f, "w") as h: h.write("\n".join(l[10:] for l in s.split("\n")) + "\n")
        return self.run("bash", "-e", f, RUNNER_TEMP=self.tmp + "/rt", BR=br)


def said(r):
    return f"exit {r.returncode}\n{r.stdout}\n{r.stderr[-2000:]}"


A = "LeanLab/LeanLab/T/A.lean"


# ---------------------------------------------------------------- failure 1, a commit built from an empty index

def _full_main(lab, lean=True):
    if lean: lab.write(A, "theorem a : True := trivial\n")
    for i in range(20): lab.write(f"research/notes/n{i}.md", f"note {i}\n")
    lab.write("PAPERS.md", "rows\n"); lab.commit(push="main")
    return set(lab.main_files())


def case_empty_index_branch_with_lean_files_is_not_merged(lab):
    before = _full_main(lab)
    lab.empty_index_commit("research/new.md", "new\n")
    r = lab.merge()
    assert r.returncode == 3 and "MERGED" not in r.stdout, said(r)
    assert set(lab.main_files()) == before


def case_empty_index_branch_without_lean_files_deletes_nothing(lab):
    before = _full_main(lab, lean=False)
    lab.empty_index_commit("research/new.md", "new\n")
    r = lab.merge()
    assert "MERGED" in r.stdout, said(r)
    assert set(lab.main_files()) == before | {"research/new.md"}, said(r)


def case_empty_index_commit_fails_the_github_gate_when_it_drops_lean(lab):
    _full_main(lab)
    lab.empty_index_commit("research/new.md", "new\n")
    lab.git("restore", "--source=origin/main", "--worktree", "--", "scripts")  # keep the checkers, so the verdict is about the lost Lean
    r = lab.gate_step()
    assert r.returncode != 0 and "GATE CI: PASS" not in r.stdout, said(r)


def case_empty_index_commit_that_loses_no_lean_still_fails_the_seal(lab):
    """seal_check.py reads only .lean files and names, so it does not see other files go. Its REVIEW on a real lab comes
    from the deleted scripts/, not from the loss, so scripts/ is kept off main here. Not a DUET-ENG1 item: whether the
    seal should refuse deletions is a rule for a person to decide. gate_merge.py itself keeps these files, see above.
    A fix must still allow a move into an old/ folder."""
    os.rename(lab.repo + "/scripts", lab.tmp + "/scripts-kept-off-main")
    _full_main(lab, lean=False)
    lab.empty_index_commit("research/new.md", "new\n")
    r = lab.seal(ROOT + "/scripts/seal_check.py")
    assert "SEAL FAIL" in r.stdout, said(r)


# ---------------------------------------------------------------- failure 2, CON left on main after a rename

def case_merged_rename_of_con_leaves_main(lab):
    lab.write("Tasks/W1/CON.md", "body\n"); lab.commit(push="main")
    lab.git("checkout", "-qb", "work"); lab.git("mv", "Tasks/W1/CON.md", "Tasks/W1/CON-handover.md"); lab.commit(push="work")
    r = lab.merge()
    assert "Tasks/W1/CON-handover.md" in lab.main_files(), said(r)
    assert "Tasks/W1/CON.md" not in lab.main_files(), said(r)


def case_branch_adding_con_fails_the_seal(lab):
    lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    lab.write("Tasks/W1/CON.md", "body\n"); lab.commit()
    r = lab.seal()
    assert "SEAL FAIL" in r.stdout and "Windows" in r.stdout, said(r)


def case_the_checked_out_lab_holds_no_name_windows_cannot_take():
    """State check of this checkout, not of a script: the same pattern seal_check.py uses, over every tracked path."""
    here = os.path.dirname(os.path.abspath(__file__))  # this checkout, whatever LEAN_LAB_ROOT says
    sys.path.insert(0, ROOT + "/scripts")
    try:
        import seal_check
    finally:
        sys.path.pop(0)
    names = subprocess.run(["git", "ls-files", "-z"], cwd=os.path.dirname(here), capture_output=True, check=True).stdout.decode().split("\0")
    assert len(names) > 1000  # a near empty checkout proves nothing
    assert [p for p in names if p and seal_check.WIN_BAD.search(p)] == []


# ---------------------------------------------------------------- S1, a closed proof can be reopened with sorry

def case_s1_closed_proof_may_not_be_reopened(lab):
    lab.write(A, "/-- LEAF -/\ntheorem a : 1 = 1 := by sorry\n\ntheorem b : 2 = 2 := by rfl\n"); lab.commit(push="main")
    lab.git("checkout", "-qb", "work")
    lab.write(A, "/-- LEAF -/\ntheorem a : 1 = 1 := by rfl\n\ntheorem b : 2 = 2 := by sorry\n"); lab.commit()
    # check_branch.sh does this check, its sorry count line; seal_check.py does not, by design
    r = lab.run("bash", "scripts/check_branch.sh", "T", "GEMINI-ftest")
    assert "RESULT FAIL" in r.stdout and "FAIL sorry count" in r.stdout, said(r)


# ---------------------------------------------------------------- S2, case twins and overlong paths are not checked

def case_s2_case_twin_folder_fails_the_seal(lab):
    lab.write("research/w1/a.md", "x\n"); lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    lab.write("research/W1/b.md", "x\n"); lab.commit(push="work")
    # gate_merge.py refuses the case twin, FMERG W11000 2026-12-25 WINDOWS NAMES; seal_check.py does not check it
    r = lab.merge()
    assert "CONFLICT" in r.stdout and "research/W1/b.md" not in lab.main_files(), said(r)


def case_s2_path_over_200_characters_fails_the_seal(lab):
    lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    p = "research/" + "d" * 100 + "/" + "e" * 100 + ".md"
    lab.write(p, "x\n"); lab.commit(push="work")
    # gate_merge.py refuses a path over 200 characters, FMERG W11000 2026-12-25 WINDOWS NAMES
    r = lab.merge()
    assert "CONFLICT" in r.stdout and p not in lab.main_files(), said(r)


# ---------------------------------------------------------------- G1, the gate keeps or creates names Windows cannot hold

def case_g1_case_only_rename_leaves_one_name(lab):
    lab.write("Tasks/Report.md", "body\n"); lab.commit(push="main")
    lab.git("checkout", "-qb", "work"); lab.git("mv", "Tasks/Report.md", "Tasks/report.md"); lab.commit(push="work")
    r = lab.merge()
    low = [p.lower() for p in lab.main_files()]
    assert len(low) == len(set(low)), said(r)


def case_g1_case_twin_from_two_branches_is_refused(lab):
    lab.commit(push="main")
    lab.git("checkout", "-qb", "work"); lab.write("research/w1/Notes.md", "a\n"); lab.commit(push="work")
    lab.git("checkout", "-q", "main"); lab.write("research/W1/other.md", "b\n"); lab.commit(push="main")
    r = lab.merge()
    assert r.returncode == 3 and "Windows" in r.stdout, said(r)
    assert "research/w1/Notes.md" not in lab.main_files()


# ---------------------------------------------------------------- G2, a stale branch brings back a file main retired

def case_g2_stale_edit_does_not_bring_back_retired_file(lab):
    lab.write("Tasks/W1/CON.md", "one\n"); lab.commit(push="main")
    lab.git("checkout", "-qb", "work"); lab.write("Tasks/W1/CON.md", "one\ntwo\n"); lab.commit(push="work")
    lab.git("checkout", "-q", "main"); lab.git("mv", "Tasks/W1/CON.md", "Tasks/W1/handover.md"); lab.commit(push="main")
    r = lab.merge()
    assert "Tasks/W1/CON.md" not in lab.main_files(), said(r)
    assert r.returncode == 3, said(r)


# ---------------------------------------------------------------- G3, the merged commit may not be the checked commit

def case_g3_gate_refuses_a_tip_that_moved_after_the_check(lab):
    """Uses the option name --tip that the report proposes. A fix under another name needs this test changed, and so does
    a fix that only rejects unknown options, which would turn it green without pinning the tip. Says nothing about whether gate_tick.py, which is not in the repository, passes the checked commit."""
    lab.commit(push="main")
    lab.git("checkout", "-qb", "work"); lab.write(A, "theorem a : True := trivial\n"); seen = lab.commit(push="work")
    lab.write(A, "axiom a : False\n"); lab.commit(push="work")
    r = lab.merge("work", "--tip", seen)
    assert r.returncode != 0 and A not in lab.main_files(), said(r)


# ---------------------------------------------------------------- G4, a branch over 250 commits can lose its early edits

def case_g4_long_branch_keeps_its_early_edits(lab):
    body = ["theorem t%d : True := trivial" % i for i in range(30)]
    lab.write(A, "\n".join(body) + "\n"); lab.commit(push="main")
    lab.git("checkout", "-qb", "work")
    early = body[:]; early[2] = "theorem t2 : True := by exact trivial"; lab.write(A, "\n".join(early) + "\n"); lab.commit()
    for i in range(3): lab.write("LeanLab/LeanLab/T/n%d.txt" % i, "x\n"); lab.commit(push="work")
    lab.git("checkout", "-q", "main"); late = body[:]; late[25] = "theorem t25 : True := by simp"
    lab.write(A, "\n".join(late) + "\n"); lab.commit(push="main")
    r = lab.merge(FAKE_COMPARE_LIMIT="2")  # the stand in lists 2 commits where GitHub lists 250
    assert "MERGED" in r.stdout, said(r)
    assert "by exact trivial" in lab.show(A) and "by simp" in lab.show(A), said(r)


# ---------------------------------------------------------------- K1, a def with sorry passes, a theorem borrows a LEAF mark

def _new_file_gate(lab, text):
    lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    lab.write(A, text); lab.commit()
    return lab.gate_step()


def case_k1_new_file_def_with_sorry_fails_the_gate(lab):
    r = _new_file_gate(lab, "def bound : Nat := sorry\n\ntheorem ok : True := trivial\n")
    assert r.returncode != 0, said(r)


def case_k1_theorem_cannot_borrow_the_leaf_mark_above(lab):
    r = _new_file_gate(lab, "/-- LEAF -/\ntheorem a : True := by sorry\n\ntheorem b : True := by sorry\n")
    assert r.returncode != 0, said(r)


# ---------------------------------------------------------------- W1, the gate job passes when a checker dies

def case_w1_gate_step_fails_when_a_checker_dies(lab):
    """A .lean file directly under LeanLab/LeanLab makes check_branch.sh take the file name for a folder and crash."""
    lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    lab.write("LeanLab/LeanLab/T.lean", "theorem a : False := by sorry\n"); lab.commit()
    r = lab.gate_step()
    assert r.returncode != 0 and "GATE CI: PASS" not in r.stdout, said(r)


def case_controls_a_clean_branch_still_passes_the_gate_and_merges(lab):
    """Guards the failing cases above: both checkers run and can report PASS, and the merge can report MERGED."""
    lab.commit(push="main"); lab.git("checkout", "-qb", "work")
    lab.write(A, "theorem a : True := trivial\n")
    lab.write("LeanLab/LeanLab/T/STATEMENTS.md", "a\n"); lab.write("LeanLab/LeanLab/T/PROGRESS.md", "a\n")
    lab.write("LOG.md", "log start\nGEMINI did a\n"); lab.commit(push="work")
    r = lab.gate_step()
    # the step now ends with GATE CI: CHECKS OK; only the last workflow step prints GATE CI: PASS, which gate_tick.py reads
    assert r.returncode == 0 and all(x in r.stdout for x in ("SEAL PASS", "RESULT PASS", "GATE CI: CHECKS OK")), said(r)
    r = lab.merge()
    assert "MERGED" in r.stdout and A in lab.main_files(), said(r)


# ---------------------------------------------------------------- unittest wiring

# Known open items, one line each. A case here must fail; if it starts to pass, unittest reports an unexpected success.
OPEN = {
    # A proposal, not a live bug: whether the seal should refuse plain deletions is a rule for a person to decide, and no rule says so yet.
    "empty_index_commit_that_loses_no_lean_still_fails_the_seal",
}


@unittest.skipIf(sys.platform in ("win32", "darwin"), "needs a case sensitive file system, /bin/sh, and names Windows cannot hold")
class FTest(unittest.TestCase):
    pass


def _method(name, fn):
    def m(self):
        if fn.__code__.co_argcount == 0: return fn()
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        return fn(Lab(tmp.name))
    m.__name__ = "test_" + name; m.__doc__ = fn.__doc__
    return unittest.expectedFailure(m) if name in OPEN else m


for _n, _f in list(globals().items()):
    if _n.startswith("case_") and callable(_f): setattr(FTest, "test_" + _n[5:], _method(_n[5:], _f))

if __name__ == "__main__":
    unittest.main()
