import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
/-!
# Helper module for Feed1122BandZeroFree: conductor eight (tag z4q7)
Generated certificate for the conductor 8 window (1, 2*pi*e/8].
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
lemma U_bound_all_eight_z4q7 (b : ℕ) (hb25 : 25 ≤ b) (hb32 : b ≤ 32) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 25 then (((1:ℚ)/(125))) else if b = 26 then (((7543:ℚ)/(1000000))) else if b = 27 then (((891:ℚ)/(125000))) else if b = 28 then (((27:ℚ)/(4000))) else if b = 29 then (((1601:ℚ)/(250000))) else if b = 30 then (((3043:ℚ)/(500000))) else if b = 31 then (((2897:ℚ)/(500000))) else if b = 32 then (((221:ℚ)/(40000))) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_z4q7 25 (by norm_num) (((1:ℚ)/(125))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 26 (by norm_num) (((7543:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 27 (by norm_num) (((891:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 28 (by norm_num) (((27:ℚ)/(4000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 29 (by norm_num) (((1601:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 30 (by norm_num) (((3043:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 31 (by norm_num) (((2897:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 32 (by norm_num) (((221:ℚ)/(40000))) (by norm_num) (by norm_num)
lemma sum_norm_rpow_le_eight_z4q7 (χ : DirichletCharacter ℂ 8) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), ‖χ a‖ * ((3*8 + a : ℕ) : ℝ)^(-sre-1) ≤ ((5323/100000 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 25 then (((1:ℚ)/(125))) else if b = 26 then (((7543:ℚ)/(1000000))) else if b = 27 then (((891:ℚ)/(125000))) else if b = 28 then (((27:ℚ)/(4000))) else if b = 29 then (((1601:ℚ)/(250000))) else if b = 30 then (((3043:ℚ)/(500000))) else if b = 31 then (((2897:ℚ)/(500000))) else if b = 32 then (((221:ℚ)/(40000))) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 8 : Finset ℕ),
      ‖χ a‖ * ((3*8 + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (24+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_z4q7 χ a (24+a) (by omega) sre hsre (U (24+a))
      (U_bound_all_eight_z4q7 (24+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), U (24+a)) = (5323/100000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), U (24+a)) ≤ (5323/100000 : ℚ) := by
    rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), U (24+a) : ℚ) : ℝ) ≤
      ((5323/100000 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), ((U (24+a) : ℚ) : ℝ)) ≤ ((5323/100000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR
lemma square_root_generic_eight_z4q7 (u : ℂ) (h : u ^ 2 = 1) : u = 1 ∨ u = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (show u ^ 2 = (1 : ℂ) ^ 2 by rw [h, one_pow])
lemma nonunit_zero_generic_eight_z4q7 {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ)
    (h : ¬ Nat.Coprime k q) : χ (k : ZMod q) = 0 :=
  MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
lemma toUnitHom_eq_one_of_val_eight_z4q7 {χ : DirichletCharacter ℂ 8}
    (x : (ZMod 8)ˣ) (hx : χ (x : ZMod 8) = 1) : χ.toUnitHom x = 1 := by
  apply Units.ext
  rw [MulChar.coe_toUnitHom, hx, Units.val_one]
lemma ker_four_mem_eight_z4q7 :
    ∀ x : (ZMod 8)ˣ, (ZMod.unitsMap (show 4 ∣ 8 by norm_num) x) = 1 →
      ((x : ZMod 8) = 1 ∨ (x : ZMod 8) = 5) := by
  decide
lemma not_primitive_four_eight_z4q7 (χ : DirichletCharacter ℂ 8)
    (hχ : χ.IsPrimitive)
    (hker : ∀ x : (ZMod 8)ˣ, (ZMod.unitsMap (show 4 ∣ 8 by norm_num) x) = 1 → χ.toUnitHom x = 1) : False := by
  have hd : (4 : ℕ) ∣ 8 := by norm_num
  have hf : χ.FactorsThrough 4 :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr (by
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      exact hker x hx)
  have hc : χ.conductor ≤ 4 := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hf)
  have hp : χ.conductor = 8 := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega
lemma character_row_eight_z4q7 (χ : DirichletCharacter ℂ 8) (hχ : χ.IsPrimitive) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a
    ∃ j : Fin 2, ∀ a ∈ Finset.Icc 1 8,
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a := by
  intro wOf
  let u := χ (3 : ZMod 8)
  let v := χ (5 : ZMod 8)
  have hu2 : u ^ 2 = 1 := by
    have e : (3 : ZMod 8) ^ 2 = 1 := by decide
    rw [← map_pow, e, map_one]
  have hv2 : v ^ 2 = 1 := by
    have e : (5 : ZMod 8) ^ 2 = 1 := by decide
    rw [← map_pow, e, map_one]
  have h1 : χ (1 : ZMod 8) = 1 := map_one χ
  have h3 : χ (3 : ZMod 8) = u := rfl
  have h5 : χ (5 : ZMod 8) = v := rfl
  have h7 : χ (7 : ZMod 8) = u * v := by
    have e : (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) := by decide
    rw [e, map_mul, h3, h5]
  have h2 : χ (2 : ZMod 8) = 0 := by simpa using nonunit_zero_generic_eight_z4q7 χ 2 (by decide)
  have h4 : χ (4 : ZMod 8) = 0 := by simpa using nonunit_zero_generic_eight_z4q7 χ 4 (by decide)
  have h6 : χ (6 : ZMod 8) = 0 := by simpa using nonunit_zero_generic_eight_z4q7 χ 6 (by decide)
  have h8 : χ (8 : ZMod 8) = 0 := by
    rw [show (8 : ZMod 8) = 0 by decide]; exact χ.map_zero' (by decide)
  rcases square_root_generic_eight_z4q7 v hv2 with hv | hv
  · exfalso; refine not_primitive_four_eight_z4q7 χ hχ ?_
    intro x hx
    rcases ker_four_mem_eight_z4q7 x hx with hx1 | hx5
    · exact toUnitHom_eq_one_of_val_eight_z4q7 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_eight_z4q7 x (by rw [hx5, h5, hv])
  · rcases square_root_generic_eight_z4q7 u hu2 with hu | hu
    · refine ⟨0, ?_⟩
      intro a ha
      obtain ⟨ha1, ha8⟩ := Finset.mem_Icc.mp ha
      interval_cases a <;> simp [wOf, h1, h2, h3, h4, h5, h6, h7, h8, hu, hv]
    · refine ⟨1, ?_⟩
      intro a ha
      obtain ⟨ha1, ha8⟩ := Finset.mem_Icc.mp ha
      interval_cases a <;> simp [wOf, h1, h2, h3, h4, h5, h6, h7, h8, hu, hv]
lemma height_eight_le_z4q7 : 2 * Real.pi * Real.exp 1 / (8 : ℝ) ≤ 214/100 := by
  have h := two_pi_exp_le_z4q7
  norm_num at h ⊢
  linarith
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
