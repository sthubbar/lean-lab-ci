/-
Split of the MEDIUM LEAF `leaf_wuHuxS_asymptotic`, Split118WuHuxleySum.lean: the asymptotic step
of Huxley 1972, Invent. Math. 15, page 164, the three terms left by Ingham's partial summation.
ROUTE BURST burst-20261211, session S3, KEEP GOING on target Cai2002, part p3 of
claude/Cai2002-S3-b1211.

Each term is bounded by (1/3) / log^C X for X large, uniformly in 2 <= T <= X^(5/12 - eta):

* LEAF `leaf_wuHuxA_count_term`, class EASY: X^(-1/2) K0 T log T, the zeros with beta below 1/2,
  is O(X^(-1/12 - eta) log X) since T <= X^(5/12 - eta) and log T <= log X.
* LEAF `leaf_wuHuxA_half_term`, class EASY: X^(-1/2) K2 T^(6/5) log^B T, the density at
  sigma = 1/2, is O(X^(-6 eta / 5) log^|B| X) since T^(6/5) <= X^(1/2 - 6 eta / 5).
* LEAF `leaf_wuHuxA_region_term`, class MEDIUM: log X K2 log^B T X^(-12 eta delta(T)/5), with
  delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)): since T + 3 <= 2 X the exponent
  12 eta delta(T) log X / 5 is at least c' (log X)^(1/3) (log log 2X)^(-1/3), and
  exp(-c' (log X)^(1/3) (log log 2X)^(-1/3)) is smaller than any power of log X.
* PROVED `wuHuxS_asymptotic_of_terms`: the exact statement of `leaf_wuHuxS_asymptotic` from
  the three LEAFs, adding the three thirds.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuHuxleySum

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Huxley 1972 page 164, the zeros with beta < 1/2 in Ingham's argument: for X large,
uniformly in 2 <= T <= X^(5/12 - eta), X^(-1/2) K0 T log T <= (1/3) / log^C X, since
T <= X^(5/12 - eta) makes it at most K0 X^(-1/12 - eta) log X. Class EASY. -/
theorem leaf_wuHuxA_count_term :
    ∀ η C K0 : ℝ, 0 < η → 0 < C → 0 < K0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤ 1 / 3 * (1 / Real.log X ^ C) := by
  sorry

/-- LEAF: Huxley 1972 page 164, the density term at sigma = 1/2 in Ingham's argument: for X large,
uniformly in 2 <= T <= X^(5/12 - eta), X^(-1/2) K2 T^(6/5) log^B T <= (1/3) / log^C X, since
T^(6/5) <= X^(1/2 - 6 eta/5) and log T lies between log 2 and log X. Class EASY. -/
theorem leaf_wuHuxA_half_term :
    ∀ η C K2 B : ℝ, 0 < η → 0 < C → 0 < K2 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  sorry

/-- LEAF: Huxley 1972 page 164, the integral term in Ingham's argument, where the Vinogradov
Korobov region is used: for X large, uniformly in 2 <= T <= X^(5/12 - eta),
log X K2 log^B T X^(-12 eta delta(T)/5) <= (1/3) / log^C X with
delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)); T + 3 <= 2 X bounds delta(T) below by
delta at 2 X, and X^(-12 eta delta(2X)/5) = exp(-12 eta c log X / (5 log^(2/3) (2X) (log log 2X)^(1/3)))
decays faster than any power of log X. Class MEDIUM. -/
theorem leaf_wuHuxA_region_term :
    ∀ η C K2 B c : ℝ, 0 < η → 0 < C → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
          (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  sorry

/-- The exact statement of `leaf_wuHuxS_asymptotic`, Huxley 1972 page 164, from the three term
LEAFs of this file, each at most a third of 1 / log^C X. CONDITIONAL ON those LEAFs. -/
theorem wuHuxS_asymptotic_of_terms : type_of% leaf_wuHuxS_asymptotic := by
  intro η C K0 K2 B c hη hC hK0 hK2 hc
  obtain ⟨X1, H1⟩ := leaf_wuHuxA_count_term η C K0 hη hC hK0
  obtain ⟨X2, H2⟩ := leaf_wuHuxA_half_term η C K2 B hη hC hK2
  obtain ⟨X3, H3⟩ := leaf_wuHuxA_region_term η C K2 B c hη hC hK2 hc
  refine ⟨max (max X1 X2) X3, fun X hX T hT hTX => ?_⟩
  have e1 := H1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e2 := H2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e3 := H3 X ((le_max_right _ _).trans hX) T hT hTX
  linarith

#print axioms wuHuxS_asymptotic_of_terms

end LeanLab.Cai2002
