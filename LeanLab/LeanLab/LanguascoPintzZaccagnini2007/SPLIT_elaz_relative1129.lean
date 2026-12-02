import LeanLab.LanguascoPintzZaccagnini2007.ElazRelative1129

/-!
S18 elaz_split, 2026-11-29. First split of `ElazTheorem10Relative1129` along the printed proof.

Source: J. Pintz, A new explicit formula in the additive theory of primes with applications I,
arXiv 1804.05561 version 1, 49 pages. Read on page images of PDF pages 5, 7, 8, 9, 18, 19, 36, 37
and on the text layer of sections 1, 2, 7, 9, 10.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers.

Cut, two levels of the paper:
* the generalized singular series of displays 2.1 to 2.3, with its three facts: the value at the
  pole pair, display 1.20 which is the first part of display 7.7, and display 1.21 with 1.22;
* the explicit formula, display 2.10 of Pintz's Theorem-1, in the truncated form of display
  10.27, at P_0 = X^(41/100), for even m at most X.
Four LEAFs carry these. The assembly `elazTheorem10Relative_split1129` is proved: choice of the
constants, choice of P inside `AdmissibleP131`, the witness Sg with the cut [r_i, r_j] <= P, the
exception clause from display 1.22, and the absorption of the power saving term.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-! ### The paper's objects -/

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.1: c_chi(m), the sum over h from 1 to q
of chi(h) e(h m / q). The Gauss sum tau(chi) is the value at m = 1. -/
def pintzCsum1129 {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) : ℂ :=
  ∑ h ∈ Icc 1 q, χ ((h : ℕ) : ZMod q) * phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ))

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.2: for chi_i mod r_i and r_i dividing q,
c(chi_1, chi_2, q, m) = phi(q)^(-2) c_{chi_1 chi_2 chi_{0,q}}(-m) tau(conj chi_1 chi_{0,q})
tau(conj chi_2 chi_{0,q}). The product with the principal character mod q is the change of
level to q. The value is 0 when r_1 or r_2 does not divide q, which is the summation condition
[r_1, r_2] | q of display 2.3. -/
def pintzCterm1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (q : ℕ) (m : ℤ) : ℂ :=
  if h : r₁ ∣ q ∧ r₂ ∣ q then
    ((Nat.totient q : ℂ) ^ 2)⁻¹ *
      pintzCsum1129 (DirichletCharacter.changeLevel h.1 χ₁ *
        DirichletCharacter.changeLevel h.2 χ₂) (-m) *
      pintzCsum1129 (DirichletCharacter.changeLevel h.1 χ₁⁻¹) 1 *
      pintzCsum1129 (DirichletCharacter.changeLevel h.2 χ₂⁻¹) 1
  else 0

/-- Pintz, arXiv 1804.05561 version 1, page 8, display 2.3: the generalized singular series
S(chi_1, chi_2, m), the sum over q >= 1 with [r_1, r_2] | q of c(chi_1, chi_2, q, m). The term
q = 0 of the Lean sum is 0. -/
def pintzSing1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (m : ℕ) : ℂ :=
  ∑' q : ℕ, pintzCterm1129 χ₁ χ₂ q (m : ℤ)

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.22: U(chi_1, chi_2, m), the maximum of
r_1^2 / (r_1, r_2)^2, r_2^2 / (r_1, r_2)^2, r_1 / (|m|, r_1), r_2 / (|m|, r_2) and the conductor
of chi_1 chi_2. The product chi_1 chi_2 is taken at level [r_1, r_2]. -/
def pintzU1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (m : ℕ) : ℝ :=
  max ((r₁ : ℝ) ^ 2 / (Nat.gcd r₁ r₂ : ℝ) ^ 2) (max ((r₂ : ℝ) ^ 2 / (Nat.gcd r₁ r₂ : ℝ) ^ 2)
    (max ((r₁ : ℝ) / (Nat.gcd m r₁ : ℝ)) (max ((r₂ : ℝ) / (Nat.gcd m r₂ : ℝ))
      (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor : ℕ) : ℝ))))

/-- Pintz, arXiv 1804.05561 version 1, page 36 display 10.24 and page 37 display 10.27: the
coefficient of a pair of singularities in the truncated formula, S(chi_nu, chi_mu, m) under the
printed summation condition [r_nu, r_mu] <= P and 0 for the pairs the print does not sum. -/
def pintzSgCut1129 (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  if ((Nat.lcm w₁.1 w₂.1 : ℕ) : ℝ) ≤ P then pintzSing1129 w₁.2.1 w₂.2.1 n else 0

/-! ### The four leaves -/

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to
Main-Lemma-1, and page 38, the line S(chi_0, chi_0, m) = S(m) before display 11.10: at
r_1 = r_2 = 1 the generalized singular series of display 2.3 is the classical singular series of
display 1.13. Stated for even m >= 1, the range of display 1.10.
Class MEDIUM. Classical: the terms are mu(q)^2 c_q(m) / phi(q)^2 and the Euler product is the
one in `Sing`.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_pole1129 (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = (Sing n : ℂ) := by
  sorry

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 5 display 1.20, proved there as the first
inequality of display 7.7 of Main-Lemma-1, page 19: |S(chi_1, chi_2, m)| <= S(m) for primitive
chi_1 mod r_1 and chi_2 mod r_2. Stated for even m >= 1.
Class HARD. It needs the evaluation 7.3 to 7.6 of the series.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_bound1129 (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n := by
  sorry

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 5 display 1.21 with display 1.22, the Corollary
to Main-Lemma-1 on page 19: |S(chi_1, chi_2, m)| <= S(m) (log_2 U)^2 / sqrt U.
The print has no constant and no threshold. Read literally it fails at the pole pair, where
U = 1 and log 1 = 0 while S(chi_0, chi_0, m) = S(m) > 0; so the leaf carries a constant C and a
threshold U_1, the usual meaning of such a bound. The symbol log_2 is not defined in the paper;
the leaf has the natural logarithm of U, which is at least the iterated logarithm and a constant
times the logarithm to base 2, so the leaf follows from either reading.
Class HARD. From display 7.5 and 7.6.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_decay1129 :
    ∃ C U₁ : ℝ, 0 ≤ C ∧
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
  refine ⟨1, Real.exp 4, zero_le_one, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn hU
  have hbound := pintz_sing_bound1129 r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn
  have hS : 0 ≤ Sing n := Sing_nonneg131 n
  have hUpos : 0 < pintzU1129 χ₁ χ₂ n :=
    lt_of_lt_of_le (Real.exp_pos 4) hU
  have hfactor : Sing n ≤
      Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
        Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
    sorry
  simpa only [one_mul] using hbound.trans hfactor

/-! Reading notes for the LEAF `pintz_explicit_formula_truncated1129` below. The printed formula:
R_1(m) = sum over nu, mu in [0, K] with |gamma| <= T_0 and [r_nu, r_mu] <= P of
S(chi_nu, chi_mu, m) A(rho_nu) A(rho_mu) Gamma(rho_nu) Gamma(rho_mu) / Gamma(rho_nu + rho_mu)
m^(rho_nu + rho_mu - 1) + O(S(m) X e^(-c H)) + O(S(m) X / sqrt T_0) + O(X^(1 - eps_0 / 2)).
* R_1 is `elazMajor1762`, displays 1.7 to 1.11, with X_1 = X^(1 - eps_0); eps_0 is `ε₁`, chosen
  after H as in display 10.6, where it depends on the number of zeros.
* P lies in [P_0 X^(-eps'), P_0] for every small eps', display 10.5.
* The zeros are those of display 10.2 of height at most T_0, listed by multiplicity as on
  page 32; that is membership in `zeroBox481` and the multiplicity clause. The pole is index 0.
* The products A A agree with `elazSign1762` by `elazSign_mul1762`.
* Range: even m with 1 <= m <= X. Display 2.10 says all m <= X and display 10.27 has no further
  restriction; the window [X/4, X/2] of page 9 belongs to display 2.12 only.
* The constant of the power saving term may depend on H and T; c and B may not. -/

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 9, Pintz's Theorem-1, display 2.10, in the
truncated form that the proof ends with: page 32 display 9.16, page 36 display 10.24 and page 37
display 10.27, with the choice of P of page 33 displays 10.5 and 10.6, at P_0 = X^(41/100), for
even m with 1 <= m <= X. Reading notes are in the comment block above.
Class HARD. This is sections 6, 8, 9 and 10 of the paper.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_explicit_formula_truncated1129 :
    ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
          ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
            z 0 = ⟨1, 1, 1⟩ ∧
            (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
            (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
              analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ -
                ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                  gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2) := by
  sorry

/-! ### Elementary steps of the assembly, proved -/

/-- eps^(-3) as a cube. -/
theorem pintz_zpow_neg_three1129 (ε : ℝ) : ε ^ (-3 : ℤ) = (ε⁻¹) ^ 3 := by
  rw [zpow_neg, inv_pow]
  norm_cast

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.21, the size of the factor: for U large
and U >= eps^(-3), C (log U)^2 / sqrt U <= eps. This is how display 15.21 of the survey, the
bound eps unless the conductor is below eps^(-3), follows from display 1.21. -/
theorem pintz_log_decay1129 (C : ℝ) (hC : 0 ≤ C) :
    ∃ U₂ : ℝ, 1 ≤ U₂ ∧ ∀ U : ℝ, U₂ ≤ U → ∀ ε : ℝ, 0 < ε → ε ^ (-3 : ℤ) ≤ U →
      C * Real.log U ^ 2 / Real.sqrt U ≤ ε := by
  have hc : (0 : ℝ) < 1 / (C + 1) := by positivity
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound hc
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp h
  refine ⟨max b 1, le_max_right _ _, fun U hU ε hε hεU => ?_⟩
  have hU1 : (1 : ℝ) ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hbU := hb U (le_trans (le_max_left _ _) hU)
  set t : ℝ := U ^ ((1 : ℝ) / 6) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hU0 _
  have ht6 : t ^ 6 = U := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    norm_num
  have ht12 : (U ^ ((1 : ℝ) / 12)) ^ 2 = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    norm_num
  have hsqrt : Real.sqrt U = t ^ 3 := by
    rw [← ht6, show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog : Real.log U ^ 2 ≤ (1 / (C + 1)) ^ 2 * t := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hU0 _)] at hbU
    calc Real.log U ^ 2 = |Real.log U| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (C + 1) * U ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbU 2
      _ = (1 / (C + 1)) ^ 2 * t := by rw [mul_pow, ht12]
  have hCt : C * Real.log U ^ 2 ≤ t := by
    have h2 : C * (1 / (C + 1)) ^ 2 ≤ 1 := by
      have h3 : C * (1 / (C + 1)) ^ 2 = C / (C + 1) ^ 2 := by
        field_simp
      rw [h3, div_le_one (by positivity)]
      nlinarith
    calc C * Real.log U ^ 2 ≤ C * ((1 / (C + 1)) ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hlog hC
      _ = (C * (1 / (C + 1)) ^ 2) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2 ht0.le
      _ = t := one_mul t
  have hεt : 1 ≤ ε * t ^ 2 := by
    have h3 : (ε⁻¹) ^ 3 ≤ (t ^ 2) ^ 3 := by
      rw [← pintz_zpow_neg_three1129, show (t ^ 2) ^ 3 = t ^ 6 by ring, ht6]
      exact hεU
    have h4 : ε⁻¹ ≤ t ^ 2 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h5 := mul_le_mul_of_nonneg_left h4 hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h5
  rw [hsqrt, div_le_iff₀ (by positivity)]
  calc C * Real.log U ^ 2 ≤ t := hCt
    _ = 1 * t := (one_mul t).symm
    _ ≤ (ε * t ^ 2) * t := mul_le_mul_of_nonneg_right hεt ht0.le
    _ = ε * t ^ 3 := by ring

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.22, third and fourth entries: if
r / (m, r) is below V then r divides V! m. This turns a small U into the divisibility of the
exception clause, display 15.21 of the survey. -/
theorem pintz_ratio_dvd1129 {r n : ℕ} (hr : 1 ≤ r) {V : ℝ}
    (h : (r : ℝ) / (Nat.gcd n r : ℝ) < V) : r ∣ (⌈V⌉₊).factorial * n := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right n r
  have hgpos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, mul_zero] at hd
      omega
    · exact h0
  have hrd : (r : ℝ) / (Nat.gcd n r : ℝ) = d := by
    have hg0 : ((Nat.gcd n r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hcast : (r : ℝ) = (Nat.gcd n r : ℝ) * d := by exact_mod_cast hd
    rw [div_eq_iff hg0, mul_comm]
    exact hcast
  have hdle : d ≤ ⌈V⌉₊ := by
    have h1 : (d : ℝ) ≤ (⌈V⌉₊ : ℝ) := by
      rw [← hrd]
      exact le_trans h.le (Nat.le_ceil V)
    exact_mod_cast h1
  have h1 : d ∣ (⌈V⌉₊).factorial := Nat.dvd_factorial hdpos hdle
  have h2 : Nat.gcd n r ∣ n := Nat.gcd_dvd_left n r
  have h3 : r = d * Nat.gcd n r := by rw [mul_comm]; exact hd
  exact (dvd_of_eq h3).trans (mul_dvd_mul h1 h2)

/-- Display 1.22: the third entry is at most U. -/
theorem pintzU_ge_left1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (r₁ : ℝ) / (Nat.gcd m r₁ : ℝ) ≤ pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Display 1.22: the fourth entry is at most U. -/
theorem pintzU_ge_right1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (r₂ : ℝ) / (Nat.gcd m r₂ : ℝ) ≤ pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Display 1.22: the conductor of chi_1 chi_2 is at most U. -/
theorem pintzU_ge_cond1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor : ℕ) : ℝ) ≤
      pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Display 1.20 for the cut coefficient of display 10.27. -/
theorem pintzSgCut_bound1129 (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (h₁ : 1 ≤ w₁.1 ∧ w₁.2.1.IsPrimitive) (h₂ : 1 ≤ w₂.1 ∧ w₂.2.1.IsPrimitive)
    (n : ℕ) (hev : Even n) (hn : 1 ≤ n) : ‖pintzSgCut1129 P w₁ w₂ n‖ ≤ Sing n := by
  unfold pintzSgCut1129
  split_ifs
  · exact pintz_sing_bound1129 _ _ _ _ h₁.1 h₂.1 h₁.2 h₂.2 n hev hn
  · rw [norm_zero]
    exact Sing_nonneg131 n

/-- The pole pair of display 10.27: [1, 1] = 1 <= P, and the coefficient is S(m). -/
theorem pintzSgCut_pole1129 (P : ℝ) (hP : 1 ≤ P) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSgCut1129 P ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ n = (Sing n : ℂ) := by
  unfold pintzSgCut1129
  have h1 : ((Nat.lcm 1 1 : ℕ) : ℝ) ≤ P := by
    norm_num
    exact hP
  exact (if_pos h1).trans (pintz_sing_pole1129 n hev hn)

/-- Pintz, arXiv 1804.05561 version 1, displays 1.21 and 1.22 in the shape of the survey display
15.21: with C and U_1 from display 1.21 and V = max(U_1, U_2, eps^(-3)), the cut coefficient is
at most eps S(m) unless r_1 | V! m, r_2 | V! m and the conductor of chi_1 chi_2 is below V. -/
theorem pintzSgCut_small1129 {C U₁ U₂ : ℝ}
    (hdec : ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n))
    (hdecay : ∀ U : ℝ, U₂ ≤ U → ∀ ε : ℝ, 0 < ε → ε ^ (-3 : ℤ) ≤ U →
      C * Real.log U ^ 2 / Real.sqrt U ≤ ε)
    (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (h₁ : 1 ≤ w₁.1 ∧ w₁.2.1.IsPrimitive) (h₂ : 1 ≤ w₂.1 ∧ w₂.2.1.IsPrimitive)
    (n : ℕ) (hev : Even n) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ))
    (hnot : ¬ (w₁.1 ∣ (⌈ε ^ (-3 : ℤ)⌉₊).factorial * n ∧ w₂.1 ∣ (⌈ε ^ (-3 : ℤ)⌉₊).factorial * n ∧
      (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left w₁.1 w₂.1) w₁.2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right w₁.1 w₂.1) w₂.2.1).conductor : ℕ) : ℝ)
        < ε ^ (-3 : ℤ))) :
    ‖pintzSgCut1129 P w₁ w₂ n‖ ≤ ε * Sing n := by
  have hS0 := Sing_nonneg131 n
  unfold pintzSgCut1129
  split_ifs with hl
  · have hUge : ε ^ (-3 : ℤ) ≤ pintzU1129 w₁.2.1 w₂.2.1 n := by
      by_contra hlt
      rw [not_le] at hlt
      exact hnot ⟨pintz_ratio_dvd1129 h₁.1 (lt_of_le_of_lt (pintzU_ge_left1129 _ _ n) hlt),
        pintz_ratio_dvd1129 h₂.1 (lt_of_le_of_lt (pintzU_ge_right1129 _ _ n) hlt),
        lt_of_le_of_lt (pintzU_ge_cond1129 _ _ n) hlt⟩
    have h3 := hdec _ _ w₁.2.1 w₂.2.1 h₁.1 h₂.1 h₁.2 h₂.2 n hev hn
      (le_trans (le_max_left _ _) (hεU.trans hUge))
    have h4 := hdecay _ (le_trans (le_max_right _ _) (hεU.trans hUge)) ε hε hUge
    calc ‖pintzSing1129 w₁.2.1 w₂.2.1 n‖
        ≤ C * Sing n * Real.log (pintzU1129 w₁.2.1 w₂.2.1 n) ^ 2 /
            Real.sqrt (pintzU1129 w₁.2.1 w₂.2.1 n) := h3
      _ = Sing n * (C * Real.log (pintzU1129 w₁.2.1 w₂.2.1 n) ^ 2 /
            Real.sqrt (pintzU1129 w₁.2.1 w₂.2.1 n)) := by ring
      _ ≤ Sing n * ε := mul_le_mul_of_nonneg_left h4 hS0
      _ = ε * Sing n := mul_comm _ _
  · rw [norm_zero]
    positivity

/-- Absorption of the power saving term of displays 2.10 and 10.27: once
B' e^(c H) <= X^(eps_0 / 2), the term B' X^(1 - eps_0 / 2) is at most X e^(-c H). -/
theorem pintz_power_absorb1129 {X B' c H ε₁ : ℝ} (hX : 0 < X)
    (hb : B' * Real.exp (c * H) ≤ X ^ (ε₁ / 2)) :
    B' * X ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) := by
  have hxe : 0 < X ^ (ε₁ / 2) := Real.rpow_pos_of_pos hX _
  have hexp := Real.exp_pos (c * H)
  have h1 : B' ≤ (Real.exp (c * H))⁻¹ * X ^ (ε₁ / 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hexp]
    exact hb
  rw [Real.rpow_sub hX, Real.rpow_one, show -c * H = -(c * H) by ring, Real.exp_neg,
    mul_div_assoc', div_le_iff₀ hxe]
  nlinarith [mul_le_mul_of_nonneg_left h1 hX.le]

/-! ### Checks on the definitions and on the literal reading of display 1.21 -/

/-- Check of display 2.1 at modulus 1: c_chi(m) = 1 for the character mod 1. -/
theorem pintzCsum_level_one1129 (χ : DirichletCharacter ℂ 1) (m : ℤ) :
    pintzCsum1129 χ m = 1 := by
  unfold pintzCsum1129 phase131
  have h1 : χ ((1 : ℕ) : ZMod 1) = 1 := by
    rw [Subsingleton.elim ((1 : ℕ) : ZMod 1) 1, map_one]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) : ℝ)) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [Finset.Icc_self, Finset.sum_singleton, h1, h2, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Check of display 2.2 at the pole pair: the term q = 1 of the series S(chi_0, chi_0, m) is 1,
the leading term of the classical singular series. -/
theorem pintzCterm_pole_one1129 (m : ℤ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 m = 1 := by
  unfold pintzCterm1129
  rw [dif_pos ⟨dvd_refl 1, dvd_refl 1⟩]
  simp [pintzCsum_level_one1129]

/-- Display 1.22 at the pole pair: U(chi_0, chi_0, m) = 1. -/
theorem pintzU_pole1129 (n : ℕ) :
    pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = 1 := by
  unfold pintzU1129
  have hc : ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left 1 1) (1 : DirichletCharacter ℂ 1) *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right 1 1)
        (1 : DirichletCharacter ℂ 1)).conductor : ℕ) = 1 :=
    Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
  rw [hc]
  simp

/-- QUESTION check for display 1.21 read literally, with no constant and no threshold. At the
pole pair U = 1 by display 1.22, and any reading f of log_2 with f(1) = 0, such as the logarithm
to base 2, or Lean's iterated logarithm, makes the right side 0, while the left side is
S(m) >= 1 by the Remark of page 19. So display 1.21 needs a threshold on U; the leaf
`pintz_sing_decay1129` carries one. The pole value is a hypothesis here, so this check uses no
leaf. -/
theorem pintz_121_literal_fails_at_pole1129 (n : ℕ) (hev : Even n) (hn : 1 ≤ n)
    (hpole : pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n =
      (Sing n : ℂ)) (f : ℝ → ℝ) (hf : f 1 = 0) :
    ¬ (‖pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n‖ ≤
      Sing n / Real.sqrt (pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n) *
        f (pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n) ^ 2) := by
  intro h
  have h1 : 1 ≤ Sing n := audit2_sing_ge_one1129 hev (by omega)
  rw [pintzU_pole1129, hf, hpole, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h
  norm_num at h
  linarith

/-! ### The assembly -/

/-- SPLIT of `ElazTheorem10Relative1129` along Pintz, arXiv 1804.05561 version 1: from the
truncated explicit formula, displays 2.10 and 10.27, and the three facts on the generalized
singular series, the pole value, display 1.20 and display 1.21 with 1.22.
Constants: c and H_0, T_0 from the formula, B + 1, eps_0 = 1 / max(U_1, U_2),
C(eps) = ceil(eps^(-3))!. P_0 = X^(41/100) and eps' = min(eps'_0, 1/100) put P inside
`AdmissibleP131`. The witness Sg is the cut coefficient `pintzSgCut1129`; the conductor witness
is the conductor of chi_i chi_j. The power saving term is absorbed by the choice of X_0 after H.
CONDITIONAL ON the four LEAFs of this file. -/
theorem elazTheorem10Relative_split1129 : ElazTheorem10Relative1129 := by
  classical
  obtain ⟨ε'₀, hε'₀, hL⟩ := pintz_explicit_formula_truncated1129
  obtain ⟨c, B, H₀, T₀, hc, hB, hmain⟩ :=
    hL (min ε'₀ (1 / 100)) (by positivity) (min_le_left _ _)
  obtain ⟨C, U₁, hC, hdec⟩ := pintz_sing_decay1129
  obtain ⟨U₂, hU₂, hdecay⟩ := pintz_log_decay1129 C hC
  have hU₃1 : 1 ≤ max U₁ U₂ := le_trans hU₂ (le_max_right _ _)
  have hU₃0 : 0 < max U₁ U₂ := by linarith
  refine ⟨c, 1 / max U₁ U₂, B + 1, H₀, T₀, hc, by positivity, by linarith,
    fun ε => (⌈ε ^ (-3 : ℤ)⌉₊).factorial, fun ε => Nat.factorial_pos _, ?_⟩
  intro H T hH hT
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hmain H T hH hT
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε₁ / 2)).eventually_ge_atTop
      (B' * Real.exp (c * H)))
  refine ⟨ε₁, hε₁, max X₀ (max ⌈b⌉₊ 1), fun X hXge => ?_⟩
  have hX0 : X₀ ≤ X := by omega
  have hXb : b ≤ X := Nat.ceil_le.mp (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  obtain ⟨P, hP1, hP2, K, z, hz0, hbox, hmult, hrem⟩ := hX X hX0
  have hPadm : AdmissibleP131 X P := by
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_) hP1, hP2⟩
    have h1 : min ε'₀ (1 / 100 : ℝ) ≤ 1 / 100 := min_le_right _ _
    linarith
  have hP1' : (1 : ℝ) ≤ P :=
    le_trans (Real.one_le_rpow hX1 (by norm_num)) hPadm.1
  have hprim : ∀ i, 1 ≤ (z i).1 ∧ (z i).2.1.IsPrimitive := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hz0]
      exact ⟨le_rfl, DirichletCharacter.isPrimitive_one_level_one⟩
    · have h1 := hbox i hi
      exact ⟨h1.1, h1.2.2.1⟩
  refine ⟨P, hPadm, K, z, fun i j n => pintzSgCut1129 P (z i) (z j) n,
    fun i j => (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (z i).1 (z j).1) (z i).2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right (z i).1 (z j).1) (z j).2.1).conductor,
    by rw [hz0], by rw [hz0], hbox, hmult, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    show pintzSgCut1129 P (z 0) (z 0) n = (Sing n : ℂ)
    rw [hz0]
    exact pintzSgCut_pole1129 P hP1' n hev hn1
  · intro i j n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    exact pintzSgCut_bound1129 P (z i) (z j) (hprim i) (hprim j) n hev hn1
  · intro ε hε hεε₀ i j n hn hnot
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ) := by
      have h1 : max U₁ U₂ < ε⁻¹ := by
        rw [one_div] at hεε₀
        exact (lt_inv_comm₀ hε hU₃0).mp hεε₀
      have h2 : (1 : ℝ) ≤ ε⁻¹ := by linarith
      rw [pintz_zpow_neg_three1129]
      exact le_trans h1.le (le_self_pow₀ h2 (by norm_num))
    exact pintzSgCut_small1129 hdec hdecay P (z i) (z j) (hprim i) (hprim j) n hev hn1 ε hε
      hεU hnot
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have h := hrem n hn1 hnX hev
    have hE1 : 0 ≤ (X : ℝ) / Real.sqrt T := by positivity
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) := by positivity
    have hpow : B' * (X : ℝ) ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) :=
      pintz_power_absorb1129 hXpos (hb X hXb)
    have hSE : 1 * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) ≤
        Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
      mul_le_mul_of_nonneg_right hS1 (by linarith)
    calc ‖elazMajor1762 X n P ε₁ -
          ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
            gammaPair481 (z i).2.2 (z j).2.2 n‖
        ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            B' * (X : ℝ) ^ (1 - ε₁ / 2) := h
      _ ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by linarith
      _ = (B + 1) * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_log_decay1129
#print axioms LeanLab.LPZ2007.pintz_ratio_dvd1129
#print axioms LeanLab.LPZ2007.pintzSgCut_bound1129
#print axioms LeanLab.LPZ2007.pintzSgCut_pole1129
#print axioms LeanLab.LPZ2007.pintzSgCut_small1129
#print axioms LeanLab.LPZ2007.pintz_power_absorb1129
#print axioms LeanLab.LPZ2007.pintzCsum_level_one1129
#print axioms LeanLab.LPZ2007.pintzCterm_pole_one1129
#print axioms LeanLab.LPZ2007.pintzU_pole1129
#print axioms LeanLab.LPZ2007.pintz_121_literal_fails_at_pole1129
#print axioms LeanLab.LPZ2007.elazTheorem10Relative_split1129
