#!/usr/bin/env python3
"""Lean Lab SEAL CHECK, the Statement Seal gate. Written 2026-10-25 by lean-refresh with Steve live, after a /vet.
Usage, from the repo root, on the branch to judge:  python3 scripts/seal_check.py [BASE]
BASE defaults to git merge-base HEAD origin/main.

What it checks, in every .lean file the branch changed:
  1. SEALED: every theorem, lemma, def, abbrev, structure, class, instance or axiom that exists at BASE keeps the
     exact same statement text, the part before ':=' or 'where', whitespace normalised. A changed or removed
     statement is a FAIL: provers may fill proofs, never edit statements.
  2. NEW TRUST SURFACE: a new axiom, opaque, def or abbrev of type Prop, structure, class or instance is a
     REVIEW item: it can make later theorems vacuous, so a Claude reviewer must read it against the paper.
     New theorems and lemmas are fine: the kernel checks them, and check_branch.sh checks their axioms.
  3. BODIES, lrefresh 2026-10-28 after lean PC NOTE 0803Z: rule 1 cuts at ':=', so an edit inside a def, abbrev,
     instance, structure, class or inductive body was invisible, the Thm5J Thm6J Thm7J Prop edit gave SEAL PASS.
     For every such declaration that exists at BASE, the whole body is compared too; a changed body with the same
     statement is a REVIEW item, never a mechanical merge. Theorem and lemma proofs stay free to change.
     PROP BODIES ARE STATEMENTS, lean architect 2026-10-28 with Steve live: for a def or abbrev whose type ends in
     Prop, the body is the statement itself, so a changed body is a FAIL, exactly as rule 1. Only an ARCHITECT
     statement unit with a DECISION line may pass it, through the reviewer path of the gate table.
  4. A WARN line when the work tree has uncommitted .lean changes: only committed work is checked.
  5. BANNED TOKENS, lproof 2026-11-01 from the public SAIR judge list judge/verify.py and the lab audit, ADDED LINES ONLY:
     code the branch added, comments and strings removed, may not hold an axiom, admit, native_decide, sorryAx, unsafe,
     implemented_by, extern, csimp, metaprogram commands, environment edits or kernel-skip options: see BAN below. FAIL.
     Before this rule check_branch.sh only WARNed on a foreign axiom, so admit passed CI as a closed proof.
  6. MEANING SHIFTS, lproof 2026-11-01: notation, local instance, variable and the like added above a sealed statement
     in the same scope change what that statement means while its text stays equal. REVIEW, see SHIFT below.
     New local notation in a new file is REVIEW too, since macro-class text hides meaning from the reader.
  7. TRUST FILES, lproof 2026-11-01: a branch that changes scripts/, .github/, a lakefile, lean-toolchain or
     lake-manifest.json changes the checker itself, and CI runs the branch's copy. REVIEW.
Prints one line per finding and a last line:
  SEAL PASS            no sealed statement changed and no new trust surface: mechanical merge allowed
  SEAL REVIEW n        no sealed statement changed, n new trust-surface items: Claude review before merge
  SEAL FAIL n          n sealed statements changed or removed: reject, or a Claude reviewer must justify each
"""
import os, re, subprocess, sys, shlex
NOWIN = 0x08000000 if os.name == "nt" else 0  # no console window for git or lake on Windows, Steve live 20261226

def sh(c):
    # 2026-12-22, Claude Code for Steve: no shell and always utf-8. Through cmd.exe the single quotes reached git, every git show failed, the
    # files were skipped and a native Windows run always said SEAL PASS. Every command here is one plain git call, so no shell is needed.
    try: p = subprocess.run(shlex.split(c), capture_output=True, encoding="utf-8", errors="replace", timeout=300, creationflags=NOWIN)
    except subprocess.TimeoutExpired: return 124, ""
    return p.returncode, p.stdout

KW = r"(?:theorem|lemma|def|abbrev|structure|class|instance|axiom|opaque|inductive)"
# lproof 2026-11-01: was column 0 with at most one attribute and no local or scoped, so an indented axiom, a local instance
# and open X in theorem were all invisible to the seal.
DECL = re.compile(r"^[ \t]*(?:(?:open|omit|set_option|include)\b[^\n]*?\bin[ \t]+)?(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|local|scoped|public)\s+)*(" + KW + r")\b\s*([^\s:({\[]*)", re.M)

def strip_comments(t, blank_strings=False):
    """Remove Lean comments. Block comments nest in Lean, so a non-greedy regex is wrong: a
    commented-out body holding docstrings left declarations visible. Architect 2026-10-28.
    String aware, lproof 2026-11-01: a string holding /- used to hide the rest of the file from every check.
    blank_strings=True also empties every string literal, for the token scan."""
    out, i, depth, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and t.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if t[i] == "\n": out.append("\n"); i += 1; continue
            m = _INNER.search(t, i + 1); i = m.start() if m else n; continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j == -1 else j; continue
        if t.startswith("'\\\"'", i):  # the escaped quote character opened a string that hid the code after it, DUET-ENG1 S7
            out.append("' '" if blank_strings else "'\\\"'"); i += 4; continue
        if t.startswith("'\"'", i):
            out.append("' '" if blank_strings else "'\"'"); i += 3; continue
        m = _RAW.match(t, i) if t[i] == "r" and (i == 0 or not (t[i - 1].isalnum() or t[i - 1] in "_'.")) else None
        if m or t[i] == '"':
            if m:
                close = '"' + m.group(1); j = t.find(close, m.end()); j = n if j == -1 else j + len(close)
            else:
                j = i + 1
                while j < n and t[j] != '"': j += 2 if t[j] == "\\" else 1
                j = min(j + 1, n)
            s = t[i:j]
            out.append('""' + "\n" * s.count("\n") if blank_strings else s); i = j; continue
        m = _OUTER.search(t, i + 1); j = m.start() if m else n; out.append(t[i:j]); i = j
    return "".join(out)
_RAW = re.compile(r'r(#*)"')
# lmerge 2026-11-02: jump to the next character that matters. The char loop took 1.4 s on a 2 MB certificate, about 20 minutes on
# codex/task227, 337 Lean files, and each timeout wedged the gate queue. Output is byte-identical, tested on those 337 files.
_OUTER = re.compile(r"""/-|--|'\\?"'|"|r#*\"""")
_INNER = re.compile(r"/-|-/|\n")

TOPLVL = re.compile(r"^(?:end|namespace|section|open|variable|universe|attribute|set_option|noncomputable\s+section|#)\b", re.M)

def bodies(text, path=""):
    """Map key to normalised full text of non-theorem declarations, trimmed at the next top-level command."""
    text = strip_comments(text)
    out = {}
    full = decls(text, keep_full=True, path=path)
    return full

def assign_at(b):
    """Offset of the := that ends a statement: bracket depth 0, skipping let and have inside the statement.
    lproof 2026-11-01: the first := used to win, so a named argument (x := 1) sealed only the text before it."""
    d = 0; lets = 0
    for m in re.finditer(r"[(\[{⦃⟨]|[)\]}⦄⟩]|:=|(?<![\w.'])(?:let|have)(?![\w'])", b):
        x = m.group()
        if x in ("let", "have"): lets += d == 0
        elif x == ":=":
            if d == 0 and lets: lets -= 1
            elif d == 0: return m.start()
        elif x in "([{⦃⟨": d += 1
        else: d -= 1
    return len(b)

def decls(text, keep_full=False, path=""):
    """Map (namespace-qualified name, kind) to normalised statement text."""
    text = strip_comments(text)
    out = {}
    ms = list(DECL.finditer(text))
    for i, m in enumerate(ms):
        kind, name = m.group(1), m.group(2)
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        body = text[m.start():end]
        cut = len(body)
        for tok in (" where", "\n  |"):
            j = body.find(tok)
            if tok == "\n  |" and kind in ("theorem", "lemma"):  # an arm has a space after its bar; "|(s.filter (fun a => p a)).card|" does not
                arm = re.search(r"\n  \|(?=\s)", body); j = arm.start() if arm else -1
            # ABSOLUTE VALUE LINE, W5000 L5 job 121, lrefresh 20261222T1745Z: "  |x| <= 1" cut the sealed text; in a theorem a bar is a match arm only with => before the :=
            if j != -1 and tok == "\n  |" and kind in ("theorem", "lemma") and "=>" not in body[j:j + assign_at(body[j:])]: j = -1
            if j != -1: cut = min(cut, j)
        cut = min(cut, assign_at(body))
        stack = []
        for line in text[:m.start()].splitlines():
            a = re.match(r"\s*namespace\s+(\S+)", line)
            if a: stack.append(a.group(1)); continue
            b = re.match(r"\s*end\s+(\S+)\s*$", line)
            if b and stack and stack[-1] == b.group(1): stack.pop()
        if not name:
            # an anonymous instance is named by its file and statement, plus a count for equal ones; an offset moved with every proof edit above it
            base = f"<anon {path} {' '.join(body[:cut].split())}"; name, n = base + ">", 1
            while (".".join(stack + [name]), kind) in out: n += 1; name = f"{base} #{n}>"
        key = (".".join(stack + [name]), kind)
        if keep_full:
            if kind in ("theorem", "lemma"): continue
            mt = TOPLVL.search(body, 1)
            out[key] = " ".join((body[:mt.start()] if mt else body).split())
        else:
            out[key] = " ".join(body[:cut].split())
    return out

def W(*ws):
    """Whole Lean word, so admit never hits admits or Foo.admit_x; a dotted Lean.ofReduceBool still hits by its last part."""
    return r"(?<![\w'])(?:" + "|".join(ws) + r")(?![\w'])"
# BAN: added code may never hold these. Sources: SAIR judge/verify.py BANNED_PROOF_TOKENS, plus the lab rule, no axiom, admit or
# native_decide, plus kernel and environment hacks the judge does not need to name because it has no such surface.
# Not banned on purpose: @[simp], unif_hint, simproc, local instance of a proved fact: all pass through the kernel.
BAN = {
    "hole": W("sorryAx", "mkSorry") + r"|(?<![\w'.])admit(?![\w'])|(?:^|\bby|[;·])\s*stop(?=\s|$)",
    "axiom": r"(?<![\w'.«])axiom(?![\w'»])",
    "native": W("native_decide", "ofReduceBool", "ofReduceNat", "reduceBool", "reduceNat", "trustCompiler") + r"|\bdecide\s*\+native|native\s*:=\s*true",
    "kernel_skip": r"\b(?:debug|bootstrap)\.\w+|" + W("skipKernelTC", "addDeclWithoutChecking"),
    "unsafe": W("unsafe", "unsafeCast", "unsafeIO", "unsafeBaseIO", "unsafeEIO", "unsafePerformIO", "implemented_by", "extern", "csimp", "ptrAddrUnsafe", "lcProof", "lcUnreachable"),
    "metaprogram": r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|scoped)\s+)*(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|initialize|builtin_initialize|meta)\b"
                   + r"|" + W("run_cmd", "run_elab", "run_meta", "run_tac") + r"|#(?:eval|exit|reduce|check_eval|synth)\b",
    "metaattr": r"@\[[^\]]*\b(?:init|builtin_init|tactic|command_elab|term_elab|macro|builtin_\w+|app_unexpander|delab|command_parser|term_parser)\b",
    "environment": W("addDecl", "addAndCompile", "modifyEnv", "setEnv", "importModules", "withImportModules", "evalDecl", "evalConst", "evalConstCheck", "evalTerm", "evalExpr"),
}
# SHIFT: harmless in a new lemma's own file, but above a sealed statement in the same scope it changes that statement.
# A plain open is left out on purpose: 22 of 700 real merges added one above a sealed statement, all harmless, and a REVIEW auto-rejects digger lanes.
NOTATION = r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|local|scoped)\s+)*(?:notation\d?|notation3|infix[lr]?|prefix|postfix)\b"
SHIFT = {
    "notation": NOTATION,
    "instance": r"^\s*(?:@\[[^\]]*\]\s*)*(?:local|scoped)\s+instance\b|^\s*attribute\s*\[[^\]]*\binstance\b(?![^\]]*\]\s*Classical\.)|^\s*deriving\s+instance\b",
    "variable": r"^\s*(?:variable|include|universe|export)\b",
}
TRUST = re.compile(r"^(?:\.github/|\.claude/|scripts/|(?:gate_merge|claim_unit|triad|p2m_pull)\.py$|lab_state\.sh$|(?:CLAUDE|AGENTS|GEMINI)\.md$|(?:LeanLab/)?(?:lakefile\.\w+|lean-toolchain|lake-manifest\.json)$)")

def added_lines(old, new):
    """(index in new, text) of code lines the branch added: comments and strings removed, a line counts as added
    once its stripped text occurs more often than at BASE. Line based, so a move inside a file adds nothing."""
    from collections import Counter
    have = Counter(l.strip() for l in old.splitlines() if l.strip())
    out = []
    for i, l in enumerate(new.splitlines()):
        k = l.strip()
        if not k: continue
        if have[k] > 0: have[k] -= 1
        else: out.append((i, l))
    return out

def scope_hits_sealed(lines, i, sealed):
    """A sealed declaration below line i and before the section or namespace holding line i closes."""
    d = 0
    for l in lines[i + 1:]:
        if re.match(r"\s*(?:noncomputable\s+)?(?:section|namespace)\b", l): d += 1
        elif re.match(r"\s*end\b", l):
            d -= 1
            if d < 0: return None
        m = DECL.match(l)
        if m and m.group(2) and m.group(2).split(".")[-1] in sealed: return m.group(2)
    return None

def token_scan(f, old, new, sealed):
    """Rules 5 and 6 on one file. old is empty for a new file. Returns (fails, reviews) as printable lines."""
    fails, reviews = [], []
    o = strip_comments(old, True); n = strip_comments(new, True); nl = n.splitlines()
    for i, l in added_lines(o, n):
        for why, rx in BAN.items():
            if re.search(rx, l):
                fails.append(f"FAIL banned {why} in {f}: {l.strip()[:160]}"); break
        for why, rx in SHIFT.items():
            if not re.search(rx, l): continue
            hit = scope_hits_sealed(nl, i, sealed) if old else None
            if hit: reviews.append(f"REVIEW {why} added above sealed {hit} in {f}: {l.strip()[:160]}")
            elif why == "notation" and not old: reviews.append(f"REVIEW new notation in new file {f}: {l.strip()[:160]}")
            elif why == "instance": reviews.append(f"REVIEW new {why} in {f}: {l.strip()[:160]}")
            break
    return fails, reviews

# 8. LEAF REPAIR, 2026-11-04 local Claude Code session for Steve: a FALSE internal leaf could only be fixed by the architect, since
#    any statement change is rule 1 FAIL. A changed statement passes as REPAIR, not FAIL, only when ALL hold:
#    a. the file path and short name are a line of REPAIR_ALLOW.tsv read from MAIN, never from the branch, so no branch authorizes itself;
#    b. it is a theorem or lemma, OPEN at BASE (its body held sorry) and marked /-- LEAF at BASE: never a proved or top sealed statement;
#    c. every file that names the leaf is changed by the branch, so check_branch.sh rebuilds each parent that uses it.
#    Every other declaration stays sealed, so the parent and the top statement cannot change. The kernel build of the parent is the proof
#    that the repair is sound; the new leaf's faithfulness to the paper is a STATEMENTS.md note, not a trust question.
def repair_allow():
    for ref in ("origin/main", "main"):
        rc, t = sh(f"git show {ref}:REPAIR_ALLOW.tsv")
        if rc == 0:
            return {tuple(l.split("\t")[:2]) for l in t.splitlines() if l.strip() and not l.startswith("#") and l.count("\t") >= 1}
    return set()
def repair_ok(base, f, short, changed):
    rc, old = sh(f"git show {base}:'{f}'")
    if rc: return False, "the file is new on the branch"
    m = re.search(r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+(?:\S+\.)?" + re.escape(short) + r"(?![\w'.])", old, re.M)
    if not m: return False, "no theorem of that name at BASE"
    doc = old[max(0, m.start() - 800):m.start()]; d = doc.rfind("/--")
    if d == -1 or not re.match(r"/--\s*LEAF", doc[d:]): return False, "it is not marked /-- LEAF at BASE"
    # the LEAF docstring must sit on this theorem: only whitespace between its closing -/ and the declaration line, 2026-11-04
    e = doc.find("-/", d)
    if e == -1 or doc[e + 2:].strip(): return False, "its nearest /-- LEAF docstring belongs to another declaration"
    t = strip_comments(old); ms = [x for x in DECL.finditer(t) if (x.group(2) or "").split(".")[-1] == short]
    if not ms: return False, "no declaration of that name at BASE"
    nxt = DECL.search(t, ms[0].end()); body = t[ms[0].start():nxt.start() if nxt else len(t)]
    if not re.search(r"\bsorry\b", body): return False, "it was already proved at BASE"
    rc, users = sh(f"git grep -l -w -e '{short}' HEAD -- 'LeanLab/LeanLab/*.lean'")
    users = [u.split(":", 1)[-1] for u in users.split() if u]
    # old/ copies are never built, and a mention in a comment or string uses nothing: count code mentions in built files only
    users = [u for u in users if "/old/" not in u and re.search(r"(?<![\w'.])(?:\S+\.)?" + re.escape(short) + r"(?![\w'])", strip_comments(sh(f"git show HEAD:'{u}'")[1], True))]
    stale = [u for u in users if u not in changed]
    if stale: return False, "it is named in files the branch leaves unchanged, so their parents would not be rebuilt: " + ", ".join(stale[:4])
    return True, f"OPEN LEAF at BASE, users {len(users)} all rebuilt by check_branch"

# 9. DUPLICATE REMOVAL, lmerge 20261106T1323Z, FOR lmerge from lcodex 1158Z: a theorem added to an imported file by putfile left the same
#    full name in the importing file, which breaks the build, and rule 1 failed the deletion that fixes it, codex/task441 euExc_le in EulerDensity.
#    A removal goes to SEAL REVIEW, never PASS, only when a file the old file directly imports holds the same kind, full name and statement at HEAD.
def imported_copy(old, k, s):
    for m in re.finditer(r"^\s*(?:public\s+)?import\s+(LeanLab\.\S+)", old, re.M):
        p = "LeanLab/" + m.group(1).replace(".", "/") + ".lean"
        rc, t = sh(f"git show HEAD:'{p}'")
        if rc == 0 and decls(t).get(k) == s: return p
    return None

# 10. DUPLICATE RENAME, lpurr 20261215: two sibling files declared LeanLab.Teravainen2016.restricted_divisor_moment and broke the main build;
#     renaming one copy failed rule 1 and rule 9 misses siblings. A removal goes to SEAL REVIEW, never PASS, only when the same kind and full
#     name stays declared in another file at HEAD and the removed statement stays in its own file under a new name, word for word.
def renamed_dup(k, s, f, B, where):
    short = k[0].split(".")[-1]
    hit = None
    rc, hits = sh(f"git grep -l -w -e '{short}' HEAD -- '*.lean'")
    for h in hits.split():
        p = h.split(":", 1)[-1]
        if p == f: continue
        rc2, t = sh(f"git show HEAD:'{p}'")
        if rc2 == 0 and k in decls(t): hit = p; break
    if not hit: return None
    for k2, s2 in B.items():
        if k2[1] == k[1] and k2 != k and where.get(k2) == f and s2 == s.replace(short, k2[0].split(".")[-1], 1):
            return hit, k2[0]
    return None

# 11. WINDOWS NAMES, 2026-12-24: Tasks/W10000/CON.md and research/w10000/CON/ reached main and every merge on Windows failed with
#    "invalid path". Any path the branch adds, of any file type, must be a name Windows can check out.
WIN_BAD = re.compile(r'(?i)(?:^|/)(?:(?:con|prn|aux|nul|com[0-9]|lpt[0-9]) *(?:\.[^/]*)?(?=/|$)|[^/]*[. ](?=/|$))|[<>:"\\|?*\x00-\x1f]')

# 12. CITED LEAVES, job D4 20261225: scripts/mountain.py takes a sorry off the open list as soon as its text looks cited, so an own claim with
#     the word cited is never proved by anyone. A new sorry it would class as CITED is REVIEW with a locator, FAIL without one.
CITED = re.compile(r"\bcited\b|not proved in the lab|\bquoted\b|taken from the paper|\bpublished\b|paper\W+cited", re.I)
LOCATOR = re.compile(r"(?:\b(?:theorems?|thms?|lemmas?|props?|propositions?|corollar(?:y|ies)|cors?|sections?|secs?|chapters?|equations?|eqn?s?|displays?|formulas?|pages?|pp?|tables?|remarks?|conditions?|items?)|§)\.?\s*[\[(]?[A-Z]?\.?\d", re.I)
def cited_leaves(f, old, new):
    out = []; t = re.sub(r"--[^\n]*|/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group()), new, flags=re.S); ms = list(DECL.finditer(t))
    was = {k[0].split(".")[-1] for k in decls(old)}
    for i, m in enumerate(ms):
        body = t[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(t)]; short = m.group(2).split(".")[-1]
        if m.group(1) not in ("theorem", "lemma") or short in was or not re.search(r"\bsorry\b", body): continue
        h = new[:m.start()].rstrip(); doc = h[h.rfind("/--"):] if h.endswith("-/") and "/--" in h else ""
        k = new.rfind("/-!", 0, m.start()); section = new[k:k + 300] if k != -1 else ""
        bare = re.match(r"(?:theorem|lemma)\s+\S+\s*:\s*[A-Z][\w.]*\s*:=\s*by\s+sorry", body.strip())
        if CITED.search(doc) or CITED.search(section) or f.endswith("/Statements.lean") or re.search(r"\bP\d{4}\b", doc) or bare:
            out.append((m.group(2), bool(LOCATOR.search(doc)), " ".join(doc.split())[:200]))
    return out

def main():
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8", errors="replace")  # a Windows pipe is cp1252, a printed ∀ ended the run with no verdict, DUET-ENG1 S6
    base = sys.argv[1] if len(sys.argv) > 1 else sh("git merge-base HEAD origin/main")[1].strip()
    if not base:
        print("SEAL FAIL 1  no merge base; git fetch origin main first"); return 2
    rc_d, files = sh(f"git -c core.quotepath=off diff --name-only --no-renames {base} HEAD -- '*.lean'")  # job D4 20261225: with rename detection the old path was never listed, so its statements were never compared
    rc_s, stat = sh(f"git -c core.quotepath=off diff --name-status --no-renames {base} HEAD -- '*.lean'")
    if rc_d or rc_s:
        print("SEAL FAIL 1  git diff failed, nothing was checked"); return 2
    status = {l.split("\t", 1)[1]: l[0] for l in stat.splitlines() if "\t" in l}
    fails = reviews = 0
    rc_w, added = sh(f"git diff -z --name-only --diff-filter=A --no-renames {base} HEAD")
    if rc_w:
        print("SEAL FAIL 1  git diff failed, nothing was checked"); return 2
    for p in added.split("\0"):
        # the Duet bridge keeps its queue and raw answers on branch duet; a chosen result goes to its paper folder, coordinator 20261226
        if p.startswith(("research/duet/out/", "research/duet/queue/", "research/duet/held/")): print(f"FAIL Duet bridge file, it stays on branch duet: {p}"); fails += 1
        if WIN_BAD.search(p): print(f"FAIL name Windows cannot check out: {p!r}"); fails += 1
        # job D4 20261225: the gate builds and lists axioms only under LeanLab/LeanLab, so a proof
        # committed as lean-lab/LeanLab/LeanLab/X.lean reached main unbuilt, 113 files by 20261225. research, prove2me and old hold no lab record
        if p.endswith(".lean") and not p.startswith(("LeanLab/LeanLab/", "research/", "prove2me/", "old/")): print(f"FAIL new Lean file outside LeanLab/LeanLab, nothing would build it: {p}"); fails += 1
    A, B, where = {}, {}, {}
    FA, FB, src = {}, {}, {}
    srcf = {}
    fresh = []
    per = {}  # job D4 20261225: per file, since one name in two changed files, private lemmas mostly, kept only the last copy
    rc_e, every = sh(f"git diff --name-only --no-renames {base} HEAD")
    if rc_e: print("FAIL cannot list the changed files, trust files not checked"); fails += 1
    for t in [x for x in every.split() if TRUST.match(x)]:
        print(f"REVIEW trust file changed: {t}"); reviews += 1
    rc_st, dirty = sh("git status --porcelain -- '*.lean'")
    if dirty.strip(): print("WARN uncommitted .lean changes are not checked; commit them first")
    for f in [x for x in files.split() if x]:
        rc_old, old = sh(f"git show {base}:'{f}'")
        rc_new, new = sh(f"git show HEAD:'{f}'")
        # never skip in silence: a file must be readable on each side where git says it exists
        st = status.get(f, "?")
        if (rc_old and st != "A") or (rc_new and st != "D"):
            print(f"FAIL cannot read {f} at {'BASE' if rc_old and st != 'A' else 'HEAD'}, not checked"); fails += 1
        if rc_old == 0:
            d0 = decls(old, path=f); A.update(d0); FA.update(bodies(old, f)); src.update({k: old for k in d0}); srcf.update({k: f for k in d0})
        if rc_new == 0:
            d = decls(new, path=f); B.update(d); where.update({k: f for k in d}); FB.update(bodies(new, f))
            sealed = {k[0].split(".")[-1] for k in decls(old)} if rc_old == 0 else set()
            if rc_old == 0: per[f] = (d0, d, bodies(old, f), bodies(new, f))
            fl, rv = token_scan(f, old if rc_old == 0 else "", new, sealed)
            for l in fl + rv: print(l)
            fails += len(fl); reviews += len(rv)
            for n, ok, doc in cited_leaves(f, old if rc_old == 0 else "", new):
                print(f"{'REVIEW' if ok else 'FAIL'} new cited leaf {n} in {f}{'' if ok else ', no theorem, equation or page number in its doc comment'}: {doc}")
                reviews += ok; fails += not ok
            olds = {n for _, n in DECL.findall(strip_comments(old))} if rc_old == 0 else set()
            fresh += [(f, m.group(2)) for m in DECL.finditer(strip_comments(new)) if m.group(1) not in ("theorem", "lemma", "axiom") and m.group(2) and m.group(2) not in olds]
    # a declaration moved between changed files keeps its name: compare across all changed files together
    allow = repair_allow(); repairs = 0
    for k, s in A.items():
        if k not in B:
            p = imported_copy(src[k], k, s) if k[1] in ("theorem", "lemma") else None
            r = None if p or k[1] not in ("theorem", "lemma") else renamed_dup(k, s, srcf.get(k), B, where)
            if p: print(f"REVIEW removed duplicate {k[1]} {k[0]}, the same statement stays in imported {p}: {s[:300]}"); reviews += 1
            elif r: print(f"REVIEW renamed duplicate {k[1]} {k[0]} to {r[1]}, the name stays declared in {r[0]}: {s[:300]}"); reviews += 1
            else: print(f"FAIL removed {k[1]} {k[0]}"); fails += 1
        elif B[k] != s and allow and k[1] in ("theorem", "lemma") and (where[k], k[0].split(".")[-1]) in allow:
            ok, why = repair_ok(base, where[k], k[0].split(".")[-1], [x for x in files.split() if x])
            if ok: print(f"REPAIR changed leaf {k[1]} {k[0]} in {where[k]}, listed in REPAIR_ALLOW.tsv on main; {why}\n  was: {s[:300]}\n  now: {B[k][:300]}"); repairs += 1
            else: print(f"FAIL changed {k[1]} {k[0]} in {where[k]}, listed in REPAIR_ALLOW.tsv but {why}\n  was: {s[:300]}\n  now: {B[k][:300]}"); fails += 1
        elif B[k] != s:
            print(f"FAIL changed {k[1]} {k[0]} in {where[k]}\n  was: {s[:300]}\n  now: {B[k][:300]}"); fails += 1
    # 13. SHADOWS, job D4 20261225: a new def in the namespace captures a name a sealed statement already uses, and its text stays equal.
    #     At BASE the name meant something else, or the sealed statement would not have compiled. Bound variables of that name are left out.
    base_names = {k[0] for k in A}
    for f, n in fresh:
        if any(x == n or x.endswith("." + n) for x in base_names): continue
        use = re.compile(r"(?<![\w'.])" + re.escape(n) + r"(?![\w'])"); bound = re.compile(r"(?:[({\[⦃⟨]|[∀∃∃!λ∑∏∫⋃⋂]|\bfun\b)[^:()]*?(?<![\w'.])" + re.escape(n) + r"(?![\w'.])[^:()]*?(?::|,|=>|↦|∈|<|≤|>|≥)")
        for k, s in A.items():
            x = FA.get(k, s)
            head = x.split(None, 2)[2] if len(x.split(None, 2)) > 2 else ""
            if B.get(k) == s and use.search(head) and not bound.search(head):
                print(f"REVIEW new declaration {n} in {f} takes over a name used in sealed {k[0]}: {s[:200]}"); reviews += 1; break
    here = {}
    for _, d, _, _ in per.values():
        for k, s in d.items(): here.setdefault(k, set()).add(s)
    for f, (d0, d, b0, b1) in per.items():
        for k, s in d0.items():
            if sum(k in v[0] or k in v[1] for v in per.values()) < 2 or k not in B: continue
            now = d.get(k)
            if (now is None and s not in here.get(k, ())) or (now is not None and now != s and not (where[k] == f and B[k] != A[k])):
                print(f"FAIL changed {k[1]} {k[0]} in {f}, a name other changed files declare too\n  was: {s[:300]}\n  now: {(now or 'removed')[:300]}"); fails += 1
            elif now == s and k in b0 and b1.get(k) != b0[k] and where[k] != f:
                print(f"REVIEW changed body {k[1]} {k[0]} in {f}, a name other changed files declare too"); reviews += 1
    for k, s in FA.items():
        if k in FB and k in B and B[k] == A.get(k) and FB[k] != s:
            if k[1] in ("def", "abbrev") and re.search(r":\s*(?:[^:=]*→\s*)?Prop\s*$", A[k]):
                # the body of a Prop-valued def IS the statement, so a change is a sealed-statement change
                print(f"FAIL changed Prop body {k[1]} {k[0]} in {where[k]}\n  was: {s[:300]}\n  now: {FB[k][:300]}"); fails += 1
            else:
                print(f"REVIEW changed body {k[1]} {k[0]} in {where[k]}\n  was: {s[:300]}\n  now: {FB[k][:300]}"); reviews += 1
    for k, s in B.items():
        if k in A: continue
        kind = k[1]
        prop_def = kind in ("def", "abbrev") and re.search(r":\s*Prop\b|→\s*Prop\s*$", s)
        if kind in ("axiom", "opaque", "structure", "class", "instance", "inductive") or prop_def:
            print(f"REVIEW new {kind} {k[0]} in {where[k]}: {s[:300]}"); reviews += 1
    if fails: print(f"SEAL FAIL {fails}"); return 1
    if reviews: print(f"SEAL REVIEW {reviews}"); return 0
    print(f"SEAL PASS REPAIR {repairs}" if repairs else "SEAL PASS"); return 0

if __name__ == "__main__":
    sys.exit(main())
