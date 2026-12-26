#!/usr/bin/env python3
"""W11000 SVAC: theorem names with a prime character must keep their name in the axiom report match."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vacuity_check as v
out = "'foo'__vacF' depends on axioms: [propext]\n'bar__vacF' does not depend on any axioms\n'A.baz''__vacS' depends on axioms: [sorryAx]\n"
ax = {m.group(1).split(".")[-1]: m.group(2) or "" for m in v.AX.finditer(out)}
assert ax == {"foo'__vacF": "propext", "bar__vacF": "", "baz''__vacS": "sorryAx"}, ax
ts, _ = v.theorems("theorem foo' (h : 1 = 1) : True := trivial\n")
assert ts[0].name == "foo'" and ts[0].bad is None
print("OK")
