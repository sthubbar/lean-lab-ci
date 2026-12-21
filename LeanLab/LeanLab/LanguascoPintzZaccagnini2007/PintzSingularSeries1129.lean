import LeanLab.LanguascoPintzZaccagnini2007.ElazRelative1129

/-!
Shared singular series definitions, pole coefficient identities and decay estimates.
These declarations supply both the arithmetic proofs and the relative explicit formula.
AI wrote the Lean code. Goldbach is open.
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

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.1 at the principal character mod q:
c_{chi_0}(m) is the Ramanujan sum, the sum over h in [1, q] coprime to q of e(h m / q). -/
theorem pintzCsum_principal1129 (q : ℕ) (m : ℤ) :
    pintzCsum1129 (1 : DirichletCharacter ℂ q) m =
      ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) := by
  unfold pintzCsum1129
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hc : Nat.Coprime h q
  · have hu : IsUnit ((h : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hc
    rw [if_pos hc, MulChar.one_apply hu, one_mul]
  · have hu : ¬ IsUnit ((h : ℕ) : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime h q).mp hu)
    rw [if_neg hc, MulChar.map_nonunit _ hu, zero_mul]

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.2 at the pole pair chi_1 = chi_2 = the
character mod 1: the q-th term of the series of display 2.3 is c_q(-m) c_q(1)^2 / phi(q)^2 with
c_q the Ramanujan sum. Holds for every q; at q = 0 both sides are 0. -/
theorem pintzCterm_pole_ramanujan1129 (q : ℕ) (m : ℤ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q m =
      ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-m : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) := by
  unfold pintzCterm1129
  rw [dif_pos ⟨one_dvd q, one_dvd q⟩]
  simp only [inv_one, DirichletCharacter.changeLevel_one, mul_one, pintzCsum_principal1129]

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

end

end LeanLab.LPZ2007
