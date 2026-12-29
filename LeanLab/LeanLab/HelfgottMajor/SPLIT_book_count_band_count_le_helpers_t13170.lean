import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.RealAxisBand
import LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox
import LeanLab.HelfgottMajor.BookZeroSplit1122
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7_t316
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux9_r8k2d
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12_z4q7
import LeanLab.task7931.DecompF3164RightHalf

/-!
# Helpers for the two band multiplicity leaves, FREE-cursor task13170

Very low zeros: on the band the real axis is empty. For every conductor up to `17`
other than `13` and `17`, the box `0 < Im ≤ 1` is zero free.

Zeros above height one: the band puts `T ≤ 2πe / q`. For `q = 1` and `T ≤ 14.2` the
first zeta zero is isolated. For `q ∈ {7, 8, 9, 12, 16}` the window `(1, 2πe / q]` is
empty.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex
open LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux

variable {q : ℕ} [NeZero q]

lemma not_isPrimitive_of_unitsMap_injective_t13170 {n m : ℕ} [NeZero n] (hmn : m ∣ n)
    (hlt : m < n) (hinj : Function.Injective (ZMod.unitsMap hmn))
    (χ : DirichletCharacter ℂ n) : ¬ χ.IsPrimitive := by
  intro hχ
  have hFT : DirichletCharacter.FactorsThrough χ m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hmn]
    intro x hx
    have hx1 : x = 1 := hinj (by rw [hx, map_one])
    simp [hx1]
  have hcond : χ.conductor ≤ m :=
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hFT)
  have hone : χ.conductor = n := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega

lemma unitsMap_injective_of_nat_t13170 {n m : ℕ} [NeZero n] (hmn : m ∣ n)
    (hres : ∀ a, a < n → ∀ b, b < n → Nat.Coprime a n → Nat.Coprime b n → a % m = b % m →
      a = b) :
    Function.Injective (ZMod.unitsMap hmn) := by
  intro a b hab
  have hcast : ((a : ZMod n).cast : ZMod m) = ((b : ZMod n).cast : ZMod m) := by
    have h := congrArg (fun u : (ZMod m)ˣ => ((u : ZMod m))) hab
    simpa only [ZMod.unitsMap_val] using h
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at hcast
  have hmod : a.val.val % m = b.val.val % m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    exact hcast
  have hcopa : Nat.Coprime a.val.val n := by
    have hu : IsUnit ((a.val.val : ZMod n)) := by
      rw [ZMod.natCast_zmod_val]
      exact a.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hcopb : Nat.Coprime b.val.val n := by
    have hu : IsUnit ((b.val.val : ZMod n)) := by
      rw [ZMod.natCast_zmod_val]
      exact b.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hvals : a.val.val = b.val.val :=
    hres _ (ZMod.val_lt _) _ (ZMod.val_lt _) hcopa hcopb hmod
  exact Units.ext (ZMod.val_injective n hvals)

lemma not_isPrimitive_of_two_mod_four_t13170 (χ : DirichletCharacter ℂ q)
    (hq : q = 2 ∨ q = 6 ∨ q = 10 ∨ q = 14) : ¬ χ.IsPrimitive := by
  rcases hq with rfl | rfl | rfl | rfl
  · exact not_isPrimitive_of_unitsMap_injective_t13170 (show 1 ∣ 2 by norm_num) (by norm_num)
      (unitsMap_injective_of_nat_t13170 _ (by decide)) χ
  · exact not_isPrimitive_of_unitsMap_injective_t13170 (show 3 ∣ 6 by norm_num) (by norm_num)
      (unitsMap_injective_of_nat_t13170 _ (by decide)) χ
  · exact not_isPrimitive_of_unitsMap_injective_t13170 (show 5 ∣ 10 by norm_num) (by norm_num)
      (unitsMap_injective_of_nat_t13170 _ (by decide)) χ
  · exact not_isPrimitive_of_unitsMap_injective_t13170 (show 7 ∣ 14 by norm_num) (by norm_num)
      (unitsMap_injective_of_nat_t13170 _ (by decide)) χ

lemma noLowZero_level_one_t13170 (χ : DirichletCharacter ℂ q) (hq : q = 1) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  subst hq
  intro ρ hL h0 h1 ht0
  rw [DirichletCharacter.LFunction_modOne_eq] at hL
  by_contra hle
  exact LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox ρ h0 h1 ht0
    (not_lt.mp hle) hL

lemma noLowZero_of_ne_thirteen_seventeen_t13170 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h13 : q ≠ 13) (h17 : q ≠ 17)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  have hq17 : q ≤ 17 := LeanLab.HelfgottMajor.RealAxisKernel.modulus_le_seventeen_of_band hT hband
  have hq0 : q ≠ 0 := NeZero.ne q
  have hcases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact noLowZero_level_one_t13170 χ h
  · exact absurd hχ (not_isPrimitive_of_two_mod_four_t13170 χ (Or.inl h))
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_three χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_four χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_five χ hχ h)
  · exact absurd hχ (not_isPrimitive_of_two_mod_four_t13170 χ (Or.inr (Or.inl h)))
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_seven χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_eight χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_nine χ hχ h)
  · exact absurd hχ (not_isPrimitive_of_two_mod_four_t13170 χ (Or.inr (Or.inr (Or.inl h))))
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_eleven χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_twelve χ hχ h)
  · exact absurd hχ (not_isPrimitive_of_two_mod_four_t13170 χ (Or.inr (Or.inr (Or.inr h))))
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_fifteen χ hχ h)
  · exact noLowZero_of_rightHalf χ hχ (by omega) (rightHalfNoZero_level_sixteen χ hχ h)

lemma band_T_le_top_t13170 {T : ℝ}
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact (le_div_iff₀ hqpos).mpr (by simpa [mul_comm] using hband)

lemma above_one_sum_of_empty_t13170 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
  rw [hempty]
  simp

lemma window_empty_of_top_t13170 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hTtop : T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ))
    (hfree : ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1) :
    (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro ρ hρ hc
  have hmem : ρ ∈ stripZeros χ T := (stripZeros_finite χ T).mem_toFinset.mp hρ
  have htop : ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)) :=
    ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.trans hTtop⟩
  exact (not_le.mpr hc.2) (hfree ρ htop)

lemma window_empty_seven_t13170 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 7) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have him : 0 < ρ.im := lt_trans (by norm_num) hgt
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ) := by
    have := hρ.2.2.2
    rwa [abs_of_pos him] at this
  exact LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.LFunction_ne_zero_window_seven_t316
    χ hχ hρ.2.1 hρ.2.2.1 hgt hT hρ.1

lemma window_empty_sixteen_t13170 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have him : 0 < ρ.im := lt_trans (by norm_num) hgt
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
    have := hρ.2.2.2
    rwa [abs_of_pos him] at this
  have hq1 : q ≠ 1 := by omega
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · have := leaf_rightHalf_window_sixteen_7931 χ hχ hq ρ hρ.1 h hρ.2.2.1 hgt
    linarith
  · have hz := LFunction_one_sub_conj_eq_zero χ hχ hq1 hρ.1 hρ.2.1 hρ.2.2.1
    have := leaf_rightHalf_window_sixteen_7931 χ hχ hq _ hz (by simp; linarith)
      (by simp; linarith) (by simpa using hgt)
    have himz : (1 - (starRingEnd ℂ) ρ).im = ρ.im := by simp
    linarith [himz]

lemma above_one_zeta_le_fourteen_two_t13170 (χ : DirichletCharacter ℂ q) (hq : q = 1)
    {T : ℝ} (hTle : T ≤ 14.2) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
  subst hq
  set F := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) with hF
  have hmem : ∀ ρ ∈ F, ρ ∈ stripZeros χ T ∧ 0 ≤ ρ.im ∧ 1 < ρ.im := by
    intro ρ hρ
    rw [hF, Finset.mem_filter] at hρ
    exact ⟨(stripZeros_finite χ T).mem_toFinset.mp hρ.1, hρ.2⟩
  have hLzeta : ∀ ρ, DirichletCharacter.LFunction χ ρ = riemannZeta ρ := fun ρ => by
    simpa using DirichletCharacter.LFunction_modOne_eq (χ := χ) (s := ρ)
  have hloc : ∀ ρ ∈ F, ‖ρ - (1 / 2 + (14.134 : ℂ) * I)‖ < 0.009 := by
    intro ρ hρ
    obtain ⟨hz, h0, h1⟩ := hmem ρ hρ
    have hzζ : riemannZeta ρ = 0 := by rw [← hLzeta ρ]; exact hz.1
    have himT : ρ.im ≤ T := by
      have := hz.2.2.2
      rwa [abs_of_nonneg h0] at this
    have hfirst := LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_first_zero hzζ hz.2.1 hz.2.2.1
    have him : (14.13 : ℝ) < ρ.im := by
      rwa [abs_of_pos (lt_trans (by norm_num) h1)] at hfirst
    exact LeanLab.HelfgottMajor.BookZeroSplit1122.FirstZeroCert.zeta_first_strip_localizes
      hzζ hz.2.1 hz.2.2.1 (by linarith) (himT.trans hTle)
  have hcard : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have hza := hmem a ha
    have hzb := hmem b hb
    have hzaζ : riemannZeta a = 0 := by rw [← hLzeta a]; exact hza.1.1
    have hzbζ : riemannZeta b = 0 := by rw [← hLzeta b]; exact hzb.1.1
    exact LeanLab.HelfgottMajor.BookZeroSplit1122.FirstZeroCert.zeta_first_disk_unique
      (hloc a ha).le (hloc b hb).le hzaζ hzbζ
  have hmult : ∀ ρ ∈ F, (mult χ ρ : ℝ) ≤ 1 := by
    intro ρ hρ
    have hz := hmem ρ hρ
    have hzζ : riemannZeta ρ = 0 := by rw [← hLzeta ρ]; exact hz.1.1
    have hfun : DirichletCharacter.LFunction χ = riemannZeta := by
      funext s
      exact hLzeta s
    have : mult χ ρ = analyticOrderNatAt riemannZeta ρ := by
      simp [mult, hfun]
    rw [this]
    have hord := LeanLab.HelfgottMajor.BookZeroSplit1122.FirstZeroCert.zeta_first_disk_order_one
      (hloc ρ hρ).le hzζ
    exact_mod_cast (show analyticOrderNatAt riemannZeta ρ ≤ 1 from hord.le)
  calc (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ ∑ _ρ ∈ F, (1 : ℝ) := Finset.sum_le_sum hmult
    _ = (F.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard
    _ ≤ 1.389 := by norm_num

lemma very_low_sum_of_noLow_t13170 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hnl : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1),
      (mult χ ρ : ℝ)) ≤ 1 := by
  have hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ρ hρ hc
    have hz := (stripZeros_finite χ T).mem_toFinset.mp hρ
    have : 1 < ρ.im := hnl ρ hz.1 hz.2.1 hz.2.2.1 hc.1
    exact (not_le.mpr this) hc.2
  rw [hempty]
  simp

end LeanLab.HelfgottMajor.ZeroCount1623
