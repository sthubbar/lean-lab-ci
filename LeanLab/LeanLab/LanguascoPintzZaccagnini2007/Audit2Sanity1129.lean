import LeanLab.LanguascoPintzZaccagnini2007.ElazThm10Bridge1762

/-!
S18 audit2, 2026-11-29. Degenerate witness checks for the sealed statements on the closure of
`repaired_mainJ131`: `ElazTheorem10Statement1762`, `Lemma41Statement481`, `Cor42OnWindow131`.
Each result below turns one prose claim of the statement audits into a checked fact.

* `audit2_gammaPair_pole1129`: the pole pair of ELAZ display 15.18 has Gamma factor times power n.
* `audit2_K0_sum1129`: with the trivial witness K = 0 the double sum of 15.18 is `Sg 0 0 n * n`,
  so K = 0 does not trivialize the remainder clause: it asks for the classical asymptotic.
* `audit2_cnd_inert1129`: the witness `cnd = 0` satisfies the third condition of 15.21 for every
  positive eps, so the Lean clause is exactly the two divisibility form. A weakening, recorded.
* `audit2_eps_one_coeff1129`: the witness eps_1 = 1 for the existential exponent of 15.4 gives
  the full prime sum, so that existential has no degenerate value that empties the sum.
* `audit2_two_evens1129`: one modulus r that is exceptional in display 9 of P0045 for two
  consecutive even n divides 2 C*, so a modulus with odd radical above 2 C* cannot remove all n.
* `audit2_sing_ge_one1129`, `audit2_eps_relative1129`, `audit2_remainder_relative1129`: sigma(n) is
  at least 1 at even n, so the survey's absolute eps clause 15.20 and absolute remainder 15.18
  imply the forms relative to sigma(n) that the proof paper, Pintz, arXiv 1804.05561 version 1,
  displays 1.21, 2.10 and 10.27, establishes. That paper is not in papers/; it was read from
  arXiv in this session only. See the audit2 notes, QUESTION Q1.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- ELAZ page 245, display 15.18 at the pole pair rho_i = rho_j = 1: the Gamma quotient is 1 and
the power is n to the 1, so the pair contributes sigma(n) n. -/
theorem audit2_gammaPair_pole1129 (n : ℕ) : gammaPair481 1 1 n = (n : ℂ) := by
  unfold gammaPair481
  have h2 : Complex.Gamma (1 + 1) = 1 := by
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
  have h1 : ((1 : ℂ) + 1 - 1) = 1 := by ring
  rw [h2, h1, Complex.cpow_one, Complex.Gamma_one]
  ring

/-- ELAZ page 245, display 15.18 with the trivial zero family K = 0: the double sum is the single
classical term `Sg 0 0 n * n`. Hence the witness K = 0 in `ElazTheorem10Statement1762` is
admissible only when the major arc integral is within the printed remainder of sigma(n) n. -/
theorem audit2_K0_sum1129 (z : Fin (0 + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (Sg : Fin (0 + 1) → Fin (0 + 1) → ℕ → ℂ) (n : ℕ) (hz : (z 0).2.2 = 1) :
    (∑ i, ∑ j, Sg i j n * elazSign1762 i * elazSign1762 j *
      gammaPair481 (z i).2.2 (z j).2.2 n) = Sg 0 0 n * n := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, hz, audit2_gammaPair_pole1129]
  have hs : elazSign1762 (0 : Fin (0 + 1)) = -1 := if_pos rfl
  rw [hs]
  ring

/-- ELAZ page 245, display 15.21, third condition cond < eps^(-3): with the conductor witness 0
the condition holds for every positive eps, so the three condition clause of
`ElazTheorem10Statement1762` is the two divisibility clause of `Lemma41Statement481`. -/
theorem audit2_cnd_inert1129 (A B : Prop) (ε : ℝ) (hε : 0 < ε) :
    ¬ (A ∧ B ∧ ((0 : ℕ) : ℝ) < ε ^ (-3 : ℤ)) ↔ (¬ A ∨ ¬ B) := by
  have h : ((0 : ℕ) : ℝ) < ε ^ (-3 : ℤ) := by
    rw [Nat.cast_zero]
    exact zpow_pos hε _
  constructor
  · intro hn
    by_contra hc
    push_neg at hc
    exact hn ⟨hc.1, hc.2, h⟩
  · rintro (ha | hb) ⟨a, b, _⟩
    · exact ha a
    · exact hb b

/-- ELAZ page 243, display 15.4, at the exponent witness eps_1 = 1: the cut X^(1 - eps_1) is 1, so
the coefficient is log p at every prime, the full prime sum. -/
theorem audit2_eps_one_coeff1129 (X m : ℕ) :
    elazCoeff1762 X 1 m = if m.Prime then Real.log m else 0 := by
  unfold elazCoeff1762
  by_cases h : m.Prime
  · have h1 : ((X : ℝ) ^ ((1 : ℝ) - 1)) < m := by
      rw [sub_self, Real.rpow_zero]
      exact_mod_cast h.one_lt
    rw [if_pos ⟨h, h1⟩, if_pos h]
  · rw [if_neg (fun hc => h hc.1), if_neg h]

/-- P0045 page 6, display 9: if one modulus r divides C* n and C* (n + 2) then r divides 2 C*.
So a modulus whose odd radical exceeds 2 C*, as display 10 gives for large X, is exceptional for
at most every other even n, and the first clause of `Cor42OnWindow131` is not empty. -/
theorem audit2_two_evens1129 {Cstar r n : ℕ} (h1 : r ∣ Cstar * n) (h2 : r ∣ Cstar * (n + 2)) :
    r ∣ 2 * Cstar := by
  have e : Cstar * (n + 2) = Cstar * n + 2 * Cstar := by ring
  rw [e] at h2
  exact (Nat.dvd_add_right h1).mp h2

/-- P0045 journal page 772, display 2: at a positive even n the singular series is at least
2 c0, which is at least 1.3, so it is at least 1. This is the fact that makes a remainder or an
eps bound WITHOUT the factor sigma(n) stronger than the same bound WITH it. -/
theorem audit2_sing_ge_one1129 {n : ℕ} (hn : Even n) (h0 : n ≠ 0) : 1 ≤ Sing n := by
  have h : 2 * LeanLab.ChenExplicit.twinC ≤ Sing n := by
    rw [singular_factorization383 hn h0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_H n)
      (mul_nonneg (by norm_num) LeanLab.ChenExplicit.twinC_pos.le)
  have h2 := LeanLab.ChenExplicit.twinC_ge_065
  linarith

/-- ELAZ page 245, display 15.20, against Pintz, arXiv 1804.05561 version 1, display 1.21: the survey
prints the bound eps, the proof paper gives a bound relative to sigma(m). At even n the printed
absolute clause implies the relative one, so the relative clause is the weaker cited input. -/
theorem audit2_eps_relative1129 {n : ℕ} (hn : Even n) (h0 : n ≠ 0) {x ε : ℝ} (hε : 0 ≤ ε)
    (h : x ≤ ε) : x ≤ ε * Sing n :=
  calc x ≤ ε := h
    _ = ε * 1 := (mul_one ε).symm
    _ ≤ ε * Sing n := mul_le_mul_of_nonneg_left (audit2_sing_ge_one1129 hn h0) hε

/-- ELAZ page 245, display 15.18, against Pintz, arXiv 1804.05561 version 1, displays 2.10 and 10.27:
the survey prints the remainder O(X e^(-cH)) + O(X / sqrt T), the proof paper carries the factor
sigma(m) on it. At even n the printed remainder bound implies the one with the factor. -/
theorem audit2_remainder_relative1129 {n : ℕ} (hn : Even n) (h0 : n ≠ 0) {x B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (h : x ≤ B * E) : x ≤ B * Sing n * E :=
  calc x ≤ B * E := h
    _ = B * 1 * E := by ring
    _ ≤ B * Sing n * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (audit2_sing_ge_one1129 hn h0) hB) hE

end

end LeanLab.LPZ2007
