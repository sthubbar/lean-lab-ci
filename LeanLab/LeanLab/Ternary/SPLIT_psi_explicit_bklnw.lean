/-
Regime split of LeanLab.Ternary.Feed1122Decomp580b.psi_explicit_bklnw.
BKLNW 2021 arXiv 2002.11068v2: (A.26) from Buthe 2018 eq 1.5, Corollary 15.1 and page 25,
and Table 8 rows b >= 50 with Platt and Trudgian page 3.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.NumberTheory.Chebyshev

namespace LeanLab.Ternary.SplitPsiExplicitBklnw

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 eq (A.26) from Buthe 2018 eq 1.5, explicit Chebyshev
psi bound for 100 < t <= 1e19 with constant 0.94 * sqrt t. -/
theorem psi_bklnw_small (t : ℝ) (ht : 100 < t) (hle : t ≤ (1e19 : ℝ)) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  -- Attempt 1 (2026-12-20): the only Mathlib |ψ - θ| bound is
  -- `abs_psi_sub_theta_le_sqrt_mul_log : |ψ x - θ x| ≤ 2 * √x * log x` (x ≥ 1),
  -- whose factor 2 * log t ≥ 2 * log 100 = 9.21 already exceeds 0.94, and Mathlib has
  -- no explicit verification bound |θ t - t| ≤ c * √t (Rosser-Schoenfeld / Büthe).
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h1
  -- 2 * log t ≥ 2 * log 100 ≈ 9.21 > 0.94 for t ≥ 100 (checked numerically outside Lean),
  -- so the ψ↔θ gap alone exceeds the whole budget; no |θ t - t| ≤ c √t bound exists to
  -- continue with (searched Mathlib, LeanSearch, Loogle — see BLOCKED note).
  sorry

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 Corollary 15.1 and page 25, explicit Chebyshev psi
bound for 1e19 < t <= exp 50 with constant eps(19 log 10) = 1.93378e-8. -/
theorem psi_bklnw_mid (t : ℝ) (hgt : (1e19 : ℝ) < t) (hle : t ≤ Real.exp 50) :
    |Chebyshev.psi t - t| ≤ 1.93378e-8 * t := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h2 : Chebyshev.psi t ≤ (Real.log 4 + 4) * t :=
    Chebyshev.psi_le_const_mul_self (x := t) (by linarith)
  have h3 : (t - 1) * Real.log 2 - Real.log (t + 2) ≤ Chebyshev.psi t :=
    Chebyshev.psi_ge' (x := t) (by linarith)
  -- Attempt 1 (2026-12-21): h2 gives ψ t − t ≤ (log 4 + 3) * t ≈ 4.3863 * t, about
  -- 2.3e8 times the allowed 1.93378e-8 * t; h3 gives ψ t − t ≥ (log 2 − 1) * t −
  -- log (t + 2) ≈ −0.307 * t − log (t + 2), nowhere near −1.93378e-8 * t.
  -- The ψ ↔ θ gap |ψ t − θ t| ≤ 2 * √t * log t alone already exceeds the whole
  -- budget at t = 1e19: 2 * √t * log t ≈ 2.77e11 > 1.93378e-8 * t ≈ 1.93e11.
  -- Missing result: an explicit epsilon(t) bound for |ψ t − t| from verified zeros
  -- of zeta(s) (BKLNW 2021 arXiv 2002.11068v2, Corollary 15.1 / Table 8, with
  -- Platt-Trudgian's verified RH height). Not in Mathlib: searched the Mathlib
  -- Chebyshev namespace (psi_le, psi_le_const_mul_self, psi_ge',
  -- abs_psi_sub_theta_le_sqrt_mul_log, theta_le_psi plus the asymptotic PNT),
  -- LeanSearch and Loogle (34 Chebyshev.psi hits, none an abs(psi - x) error bound).
  -- Not false as stated: these are the published BKLNW constants. OUT OF REACH.
  sorry

/-- LEAF: BKLNW 2021 arXiv 2002.11068v2 Table 8 rows b >= 50 and Platt and Trudgian page 3,
explicit Chebyshev psi bound for exp 50 < t with constant 1.1199e-9. -/
theorem psi_bklnw_large (t : ℝ) (hgt : Real.exp 50 < t) :
    |Chebyshev.psi t - t| ≤ 1.1199e-9 * t := by
  -- Attempt 1 (2026-12-20): same gap as the mid regime; the BKLNW Table 8 constant
  -- 1.1199e-9 for t > e^50 needs the Platt-Trudgian zero computations and the
  -- Korobov-Vinogradov region; nothing in Mathlib or the lab gives |ψ t - t| ≤ c * t
  -- with c < 4.386.
  have hub := Chebyshev.psi_le_const_mul_self (x := t)
    (le_of_lt (lt_trans (Real.exp_pos 50) hgt))
  sorry

end LeanLab.Ternary.SplitPsiExplicitBklnw
