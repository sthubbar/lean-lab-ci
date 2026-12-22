import subprocess, json, re
P = json.load(open("scripts/twin_probe.json"))
for u, names in sorted(P.items()):
    mod = "LeanLab." + u.replace("/", ".")
    r = subprocess.run(["lake", "build", mod], cwd="LeanLab", capture_output=True, text=True)
    if r.returncode:
        err = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith(("error", "- "))]
        print("BUILDFAIL", u, flush=True); print("\n".join(err[:25]), flush=True); continue
    open("LeanLab/TwinAx.lean", "w").write("import %s\n" % mod + "".join("#print axioms %s\n" % n for n in names))
    a = subprocess.run(["lake", "env", "lean", "TwinAx.lean"], cwd="LeanLab", capture_output=True, text=True)
    print("BUILDOK", u, "names", len(names), "rc", a.returncode, flush=True)
    for m in re.finditer(r"'[^\n]*?' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)|error[^\n]*", a.stdout + a.stderr):
        print("AX", u, " ".join(m.group(0).split()), flush=True)
