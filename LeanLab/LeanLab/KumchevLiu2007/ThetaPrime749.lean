/-
P0088 pages 5 and 15. Prime sums for the corrected character estimate A1.2.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real Complex
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- On a finite set whose primes exceed the modulus, induction from the conductor
preserves the entire centered prime sum, including its principal term. -/
theorem theta_defect_eq_primitive {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime → q < p) :
    (∑ m ∈ S, ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
      (if χ = 1 then (1 : ℂ) else 0))) =
    ∑ m ∈ S, ((if m.Prime then χ.primitiveCharacter m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
      (if χ.primitiveCharacter = 1 then (1 : ℂ) else 0)) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hprincipal : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  simp_rw [hprincipal]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hprime : p.Prime
  · have hcop : p.Coprime q := hprime.coprime_iff_not_dvd.mpr
        (fun hd => (hS p hp hprime).not_ge (Nat.le_of_dvd hq hd))
    have happ := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
    simp only [hprime, ↓reduceIte]
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℂ => z * ((Real.log (p : ℝ) : ℝ) : ℂ) -
        (if χ = 1 then (1 : ℂ) else 0)) happ.symm
  · simp [hprime]

/-- For every sublinear power window the logarithmic moduli eventually lie
strictly below its left endpoint. This applies to the prime window on P0088 page 15. -/
theorem eventually_modulus_below_window (a B : ℝ) (ha : a < 1) :
    ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ B < X - X ^ a := by
  have hlog := (isLittleO_log_rpow_rpow_atTop B (s := 1) one_pos).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hpower := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop 2
  filter_upwards [hlog, hpower, Filter.eventually_gt_atTop (1 : ℝ)] with X hL hP hX
  have h0 : 0 < X := by linarith
  have hlogX := Real.log_pos hX
  have hL' : Real.log X ^ B ≤ 1 / 4 * X := by
    simpa only [Real.rpow_one, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hlogX.le _)] using hL
  have he : X ^ a * X ^ (1 - a) = X := by
    rw [← Real.rpow_add h0, show a + (1 - a) = 1 by ring, Real.rpow_one]
  have hY := mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg h0.le a)
  linarith

/-- The centered theta sum on a finite set of integers, in the corrected
normalization of P0088 page 15 and the sealed short interval statement. -/
noncomputable def thetaDiscrepancyOn {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) : ℂ :=
  ∑ m ∈ S, ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
    (if χ = 1 then (1 : ℂ) else 0))

/-- The count of primes controls the weighted part. The principal correction costs
at most one per integer. Both bounds are uniform in the character. -/
theorem thetaDiscrepancyOn_le_counts {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) {X : ℝ} (hS : ∀ p ∈ S, p.Prime → (p : ℝ) ≤ X) :
    ‖thetaDiscrepancyOn χ S‖ ≤ ((S.filter Nat.Prime).card : ℝ) * Real.log X + S.card := by
  rw [thetaDiscrepancyOn, Finset.sum_sub_distrib, ← Finset.sum_filter]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ S.filter Nat.Prime, Real.log X := by
        apply norm_sum_le_of_le
        intro p hp
        obtain ⟨hpS, hprime⟩ := Finset.mem_filter.mp hp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1)]
        exact (mul_le_of_le_one_left (Real.log_nonneg hp1) (DirichletCharacter.norm_le_one χ _)).trans
          (Real.log_le_log (by linarith) (hS p hpS hprime))
      _ = _ := by simp
  · by_cases h : χ = 1 <;> simp [h]

end LeanLab.KumchevLiu2007.Split1122A12Corr
