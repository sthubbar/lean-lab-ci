/-
Definitions of the sums S_j of Wu page 120.
Split of the HARD LEAF `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 120 and 121. ROUTE BURST burst-20261212,
session S2, unit S2-01, target Cai2002, branch claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212.md.

Three definitions, each a display of page 120: `wuHBCoeff` the coefficients, `wuHBSum` the sum
S_j over a dyadic box, `wuBoxN` the box. The factor mu(n_k) carries the cut n_k at most X of M(s),
so the box sum is exactly the term of the identity 3.10 and not Wu's sum over the full dyadic
box; the cut only removes terms. QUESTION on the printed text, recorded in the notes.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2HBCoeff

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- DEFINITION, Wu 1993 page 120, the coefficient a_k of the k-th variable of S_j, k counted from
0: k = 0 carries log n_1; 1 at most k < j carries 1, the factors zeta of the identity 3.10;
j at most k < 2j carries mu(n_k) cut at n_k at most X, the factors M(s) of 3.10; the last variable
n_{2j+1} = l carries the coefficient g_m(l) of the display "g_m(l) = g(l) if (l, m) = 1,
0 if (l, m) > 1" of page 120. -/
def wuHBCoeff (X : ℝ) (j : ℕ) (g : ℕ → ℝ) (k : ℕ) (n : ℕ) : ℂ :=
  if k = 0 then (Real.log n : ℂ) else if k < j then 1
  else if k < 2 * j then (if (n : ℝ) ≤ X then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0)
  else (g n : ℂ)

open Classical in
/-- DEFINITION, Wu 1993 page 120, the sum S_j: over the tuples n = (n_1, ..., n_{2j+1}) with
n_k in I_k = [N_k, 2 N_k) and z < n_1 ... n_{2j+1} at most z + h, of the product over k of
chi(n_k) a_k(n_k) with a_k the coefficients `wuHBCoeff`; in the display of page 120
S_j = the sum of chi(n_1) log n_1 chi(n_2) ... chi(n_j) chi(n_{j+1}) mu(n_{j+1}) ...
chi(n_{2j}) mu(n_{2j}) chi(n_{2j+1}) g_m(n_{2j+1}). -/
def wuHBSum (X : ℝ) (j : ℕ) (g : ℕ → ℝ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ)
    (N : Fin (2 * j + 1) → ℝ) : ℂ :=
  ∑ n ∈ (Fintype.piFinset (fun k : Fin (2 * j + 1) =>
      (Icc 1 ⌊2 * N k⌋₊).filter (fun t : ℕ => N k ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N k))).filter
      (fun n => z < ((∏ k, n k : ℕ) : ℝ) ∧ ((∏ k, n k : ℕ) : ℝ) ≤ z + h),
    ∏ k, (χ ((n k : ℕ) : ZMod f) * wuHBCoeff X j g k.val (n k))

/-- DEFINITION, Wu 1993 page 120, the dyadic box of S_j: N_k = 2^(i_k) for k = 1 to 2j, and
N_{2j+1} = L' = 2^(jl) for the variable l, "N_{2j+1} = L'". -/
def wuBoxN (j jl : ℕ) (i : Fin (2 * j) → ℕ) : Fin (2 * j + 1) → ℝ :=
  fun k => if hk : k.val < 2 * j then (2 : ℝ) ^ (i ⟨k.val, hk⟩) else (2 : ℝ) ^ jl

end LeanLab.Cai2002
