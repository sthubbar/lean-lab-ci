# Transplant the proved proofs of the three LEAFs of Split118WuPP.lean from
# Split118WuPPParts.lean and Split118WuPPSmallCount.lean into Split118WuPP.lean,
# renaming every copied theorem with the prefix wppc_ so no name clashes with the
# downstream files that import Split118WuPP.lean.
import re, sys

ROOT = r"C:\Users\sthub\git-repos\lean-lab-free-nv-8-home\LeanLab\LeanLab\Cai2002"
PARTS = ROOT + r"\Split118WuPPParts.lean"
SMALL = ROOT + r"\Split118WuPPSmallCount.lean"
TARGET = ROOT + r"\Split118WuPP.lean"

def load(path):
    with open(path, encoding="utf-8") as f:
        return f.read().splitlines()

def decl_anchors(lines):
    out = []
    for i, ln in enumerate(lines):
        m = re.match(r"^(theorem|def) (\w+)", ln)
        if m:
            out.append((i, m.group(2)))
    return out

def block(lines, anchors, idx):
    """Lines of the declaration named anchors[idx][1], including its doc comment."""
    i, _ = anchors[idx]
    start = i
    # walk up over a doc comment block
    j = i - 1
    while j >= 0 and lines[j].strip() == "":
        j -= 1
    if j >= 0 and lines[j].rstrip().endswith("-/"):
        k = j
        while k >= 0 and not lines[k].startswith("/--"):
            k -= 1
        if k >= 0 and lines[k].startswith("/--"):
            start = k
    end = anchors[idx + 1][0] if idx + 1 < len(anchors) else len(lines)
    while end > start and lines[end - 1].strip() == "":
        end -= 1
    return lines[start:end]

def extract(path, names):
    lines = load(path)
    anchors = decl_anchors(lines)
    amap = {n: k for k, (i, n) in enumerate(anchors)}
    res = {}
    for n in names:
        if n not in amap:
            print("MISSING in", path, ":", n); sys.exit(1)
        res[n] = block(lines, anchors, amap[n])
    return res

PARTS_NAMES = [
    "wuPP_card_divisors_div_eq", "wuPP_sum_card_divisors_div_le", "wuPP_harmonic_le",
    "wuPP_log_pow_le_rpow", "leaf_wu_pp_square_small_l_qsum",
    "wuPP_card_le_of_modEq", "wuPP_wuWDiff_eq_sdiff", "wuPP_mem_sdiff",
    "leaf_wu_pp_square_large_l_count", "wuLQ_sum_le_tsum", "wuLQ_harmonic",
    "wuLQ_inv_sq", "leaf_wu_pp_square_large_l_qsum",
    "wuPP_class_count_le", "wuWDiff_eq_sum_ite", "wuPPw3_nonneg", "wuPPw3_ne_zero",
    "leaf_wu_pp_higher_count", "wuS1_inv_pow", "wuS1_card", "wuS1_log_le",
    "wuS1_perk", "leaf_wu_pp_higher_qsum",
]
SMALL_NAMES = [
    "wuWSum_window_subset", "leaf_wu_pp2_diff_le_count", "wuS1_key", "wuS1_mod",
    "leaf_wu_sq_class_count", "wu_sqrt_window_le", "wuPP_square_small_l_count_of_parts",
]

parts = extract(PARTS, PARTS_NAMES)
small = extract(SMALL, SMALL_NAMES)

ORDER = [
    # qsum tools
    "wuPP_card_divisors_div_eq", "wuPP_sum_card_divisors_div_le", "wuPP_harmonic_le",
    "wuPP_log_pow_le_rpow", "leaf_wu_pp_square_small_l_qsum",
    # counting tools
    "wuPP_card_le_of_modEq", "wuWSum_window_subset", "leaf_wu_pp2_diff_le_count",
    "wuS1_key", "wuS1_mod", "leaf_wu_sq_class_count", "wu_sqrt_window_le",
    "wuPP_square_small_l_count_of_parts",
    # large l
    "wuPP_wuWDiff_eq_sdiff", "wuPP_mem_sdiff", "wuLQ_sum_le_tsum", "wuLQ_harmonic",
    "wuLQ_inv_sq", "leaf_wu_pp_square_large_l_count", "leaf_wu_pp_square_large_l_qsum",
    # higher powers
    "wuPP_class_count_le", "wuWDiff_eq_sum_ite", "wuPPw3_nonneg", "wuPPw3_ne_zero",
    "leaf_wu_pp_higher_count", "wuS1_inv_pow", "wuS1_card", "wuS1_log_le",
    "wuS1_perk", "leaf_wu_pp_higher_qsum",
]

src = {}
src.update(parts); src.update(small)

renames = {n: "wppc_" + n for n in ORDER}
def rename_text(t):
    for old, new in renames.items():
        t = re.sub(r"\b" + old + r"\b", new, t)
    return t

helper_lines = []
for n in ORDER:
    bl = src[n]
    # skip the doc comment of blocks whose text no longer matches after rename? keep it.
    helper_lines.extend(rename_text(bl))
    helper_lines.append("")

body_small = rename_text("""
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := wppc_leaf_wu_pp_square_small_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact wppc_wuPP_square_small_l_count_of_parts θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q)
    (h q) (z q) (hh q).1 (hh q).2 (hz q).1 (hz q).2
""").strip("\n")

body_large = rename_text("""
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := wppc_leaf_wu_pp_square_large_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact wppc_leaf_wu_pp_square_large_l_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q)
    (h q) (z q) (hh q).1 (hh q).2 (hz q).1 (hz q).2
""").strip("\n")

body_higher = rename_text("""
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := wppc_leaf_wu_pp_higher_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact wppc_leaf_wu_pp_higher_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q)
    (h q) (z q) (hh q).1 (hh q).2 (hz q).1 (hz q).2
""").strip("\n")

tgt = load(TARGET)
tgt_text = "\n".join(tgt)

# 1. insert helper block before the doc comment of the first LEAF theorem
marker = "/-- LEAF: the prime squares in the prime power part of display 1.5 against display 1.7, Wu 1993"
idx = tgt_text.find(marker)
if idx < 0:
    print("marker not found"); sys.exit(1)
helpers = "\n".join(helper_lines)
new_text = tgt_text[:idx] + helpers + "\n\n" + tgt_text[idx:]

# 2. replace the three sorry bodies
for name, body in [
    ("leaf_split118_wu_pp_square_small_l", body_small),
    ("leaf_split118_wu_pp_square_large_l", body_large),
    ("leaf_split118_wu_pp_higher", body_higher),
]:
    key = "theorem " + name + " :"
    ki = new_text.find(key)
    if ki < 0:
        print("theorem not found:", name); sys.exit(1)
    si = new_text.find("\n  sorry", ki)
    if si < 0 or si - ki > 4000:
        print("sorry not found near", name, si); sys.exit(1)
    new_text = new_text[:si] + "\n" + body + new_text[si + len("\n  sorry"):]

if "sorry" in new_text:
    print("WARNING: sorry still present")
with open(TARGET, "w", encoding="utf-8", newline="\n") as f:
    f.write(new_text)
print("OK, wrote", TARGET)
