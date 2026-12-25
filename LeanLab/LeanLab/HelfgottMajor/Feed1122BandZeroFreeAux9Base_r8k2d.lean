import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalfHelpersQ9Base
/-!
# Helper module for Feed1122BandZeroFree: conductor nine (tag r8k2d)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000
variable {q : ℕ} [NeZero q]
lemma U_bound_all_nine_r8k2d (b : ℕ) (hb28 : 28 ≤ b) (hb36 : b ≤ 36) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 28 then (((27:ℚ)/(4000))) else if b = 29 then (((1601:ℚ)/(250000))) else if b = 30 then (((3043:ℚ)/(500000))) else if b = 31 then (((2897:ℚ)/(500000))) else if b = 32 then (((221:ℚ)/(40000))) else if b = 33 then (((1319:ℚ)/(250000))) else if b = 34 then (((1009:ℚ)/(200000))) else if b = 35 then (((483:ℚ)/(100000))) else if b = 36 then (((463:ℚ)/(100000))) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_z4q7 28 (by norm_num) (((27:ℚ)/(4000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 29 (by norm_num) (((1601:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 30 (by norm_num) (((3043:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 31 (by norm_num) (((2897:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 32 (by norm_num) (((221:ℚ)/(40000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 33 (by norm_num) (((1319:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 34 (by norm_num) (((1009:ℚ)/(200000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 35 (by norm_num) (((483:ℚ)/(100000))) (by norm_num) (by norm_num)
  · simpa using Ubound_z4q7 36 (by norm_num) (((463:ℚ)/(100000))) (by norm_num) (by norm_num)
lemma sum_norm_rpow_le_nine_r8k2d (χ : DirichletCharacter ℂ 9) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), ‖χ a‖ * ((3*9 + a : ℕ) : ℝ)^(-sre-1) ≤ ((2517/50000 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 28 then (((27:ℚ)/(4000))) else if b = 29 then (((1601:ℚ)/(250000))) else if b = 30 then (((3043:ℚ)/(500000))) else if b = 31 then (((2897:ℚ)/(500000))) else if b = 32 then (((221:ℚ)/(40000))) else if b = 33 then (((1319:ℚ)/(250000))) else if b = 34 then (((1009:ℚ)/(200000))) else if b = 35 then (((483:ℚ)/(100000))) else if b = 36 then (((463:ℚ)/(100000))) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 9 : Finset ℕ),
      ‖χ a‖ * ((3*9 + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (27+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_z4q7 χ a (27+a) (by omega) sre hsre (U (27+a))
      (U_bound_all_nine_r8k2d (27+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), U (27+a)) = (2517/50000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), U (27+a)) ≤ (2517/50000 : ℚ) := by rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), U (27+a) : ℚ) : ℝ) ≤ ((2517/50000 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), ((U (27+a) : ℚ) : ℝ)) ≤ ((2517/50000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR
lemma sqrt3_close_r8k2d (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 3/4) :
    |y - ((34641:ℝ)/40000)| ≤ 1/1000000 := by
  have hsqr : ((34641:ℝ)/40000)^2 < 3/4 := by norm_num
  have hsqr_lo : ((34641:ℝ)/40000 - 1/1000000)^2 < 3/4 := by norm_num
  have hsqr2 : 3/4 < (((34641:ℝ)/40000) + 1/1000000)^2 := by norm_num
  have hyup : y < (34641:ℝ)/40000 + 1/1000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (34641:ℝ)/40000 + 1/1000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (34641:ℝ)/40000 - 1/1000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
lemma sqrt3_close_neg_r8k2d (y : ℝ) (hy0 : y ≤ 0) (hy : y^2 = 3/4) :
    |y - (-(34641:ℝ)/40000)| ≤ 1/1000000 := by
  have h := sqrt3_close_r8k2d (-y) (by linarith) (by simpa using hy)
  have h2 : -y - (34641:ℝ)/40000 = -(y - (-(34641:ℝ)/40000)) := by ring
  rw [h2, abs_neg] at h
  exact h
lemma norm_pow_sub_pow_le_r8k2d (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k : ℕ, ‖u^k - v^k‖ ≤ (k:ℝ) * ‖u - v‖ := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u^(k+1) - v^(k+1) = u*(u^k - v^k) + (u - v)*v^k := by ring
    have h1 : ‖u * (u^k - v^k)‖ ≤ (k:ℝ)*‖u-v‖ := by
      rw [norm_mul]
      calc ‖u‖*‖u^k-v^k‖ ≤ 1*((k:ℝ)*‖u-v‖) := mul_le_mul hu ih (norm_nonneg _) (by norm_num)
        _ = (k:ℝ)*‖u-v‖ := by ring
    have h2 : ‖(u-v)*v^k‖ ≤ ‖u-v‖ := by
      rw [norm_mul]
      have hvk : ‖v^k‖ ≤ 1 := by
        rw [norm_pow]
        calc ‖v‖^k ≤ 1^k := pow_le_pow_left₀ (norm_nonneg v) hv k
          _ = 1 := by simp
      calc ‖u-v‖*‖v^k‖ ≤ ‖u-v‖*1 := mul_le_mul_of_nonneg_left hvk (norm_nonneg _)
        _ = ‖u-v‖ := by ring
    calc ‖u^(k+1)-v^(k+1)‖ ≤ ‖u*(u^k - v^k)‖ + ‖(u - v)*v^k‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (k:ℝ)*‖u-v‖ + ‖u-v‖ := add_le_add h1 h2
      _ = ((k+1:ℕ):ℝ)*‖u-v‖ := by push_cast; ring
lemma nonunit_zero_generic_r8k2d {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ)
    (h : ¬ Nat.Coprime k q) : χ (k : ZMod q) = 0 :=
  MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
lemma character_row_nine_r8k2d (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 5 then (((1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 5 then (((1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 5 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 5 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ∃ j : Fin 4, ∀ a ∈ Finset.Icc 1 9,
      ‖((((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) - χ a)‖ ≤ 1/10000 := by
  intro wOf
  let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  have hcond : χ.conductor = 9 := hχ
  have hnot3 : ¬ χ.FactorsThrough 3 := by
    intro hf
    have hle : χ.conductor ≤ 3 := Nat.sInf_le (show 3 ∈ χ.conductorSet from hf)
    rw [hcond] at hle; norm_num at hle
  have hker3 : ∀ u : (ZMod 9)ˣ, ZMod.unitsMap (show (3:ℕ) ∣ 9 by norm_num) u = 1 → u = 1 ∨ u = ZMod.unitOfCoprime 4 (by norm_num) ∨ u = ZMod.unitOfCoprime 7 (by norm_num) := by decide
  have hnot3' : ¬ (ZMod.unitsMap (show (3:ℕ) ∣ 9 by norm_num)).ker ≤ χ.toUnitHom.ker := by
    rw [← DirichletCharacter.factorsThrough_iff_ker_unitsMap (show (3:ℕ) ∣ 9 by norm_num)]; exact hnot3
  have h1 : χ (1:ℕ) = 1 := by simpa using map_one χ
  have hzero : ∀ a : ℕ, ¬ Nat.Coprime a 9 → χ (a:ℕ) = 0 := by
    intro a ha
    have hzi : ¬ IsCoprime (a:ℤ) 9 := by rw [Int.isCoprime_iff_nat_coprime]; exact ha
    have h := (DirichletCharacter.apply_eq_zero_iff (χ:=χ) (n:=9) (a:ℤ)).mpr hzi
    simpa using h
  have h3 : χ (3:ℕ) = 0 := hzero 3 (by norm_num)
  have h6 : χ (6:ℕ) = 0 := hzero 6 (by norm_num)
  have h9 : χ (9:ℕ) = 0 := hzero 9 (by norm_num)
  let y : ℂ := χ (2:ℕ)
  have h2val : χ (2:ℕ) = y := rfl
  have h4val : χ (4:ℕ) = y^2 := by
    have hm := map_mul χ (((2:ℕ)):ZMod 9) (((2:ℕ)):ZMod 9)
    have hmul : (((2:ℕ)):ZMod 9) * (((2:ℕ)):ZMod 9) = ((4:ℕ):ZMod 9) := by decide
    rw [hmul] at hm
    calc χ (4:ℕ) = y * y := by simpa [y] using hm
      _ = y^2 := by ring
  have h8val : χ (8:ℕ) = y^3 := by
    have hm := map_mul χ (((4:ℕ)):ZMod 9) (((2:ℕ)):ZMod 9)
    have hmul : (((4:ℕ)):ZMod 9) * (((2:ℕ)):ZMod 9) = ((8:ℕ):ZMod 9) := by decide
    rw [hmul] at hm
    rw [h4val] at hm
    calc χ (8:ℕ) = (y^2) * y := by simpa [y] using hm
      _ = y^3 := by ring
  have h7val : χ (7:ℕ) = y^4 := by
    have hm := map_mul χ (((8:ℕ)):ZMod 9) (((2:ℕ)):ZMod 9)
    have hmul : (((8:ℕ)):ZMod 9) * (((2:ℕ)):ZMod 9) = ((7:ℕ):ZMod 9) := by decide
    rw [hmul] at hm
    rw [h8val] at hm
    calc χ (7:ℕ) = (y^3) * y := by simpa [y] using hm
      _ = y^4 := by ring
  have h5val : χ (5:ℕ) = y^5 := by
    have hm := map_mul χ (((7:ℕ)):ZMod 9) (((2:ℕ)):ZMod 9)
    have hmul : (((7:ℕ)):ZMod 9) * (((2:ℕ)):ZMod 9) = ((5:ℕ):ZMod 9) := by decide
    rw [hmul] at hm
    rw [h7val] at hm
    calc χ (5:ℕ) = (y^4) * y := by simpa [y] using hm
      _ = y^5 := by ring
  have hy6 : y^6 = 1 := by
    have hm := map_mul χ (((8:ℕ)):ZMod 9) (((8:ℕ)):ZMod 9)
    have hmul : (((8:ℕ)):ZMod 9) * (((8:ℕ)):ZMod 9) = 1 := by decide
    rw [hmul, map_one] at hm
    calc y^6 = (y^3) * (y^3) := by ring
      _ = χ (8:ℕ) * χ (8:ℕ) := by rw [h8val]
      _ = 1 := hm.symm
  have hy2ne1 : y*y ≠ 1 := by
    intro hyy1
    apply hnot3'
    intro u hu
    have hu' := hker3 u hu
    rw [MonoidHom.mem_ker]; apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    rcases hu' with rfl | rfl | rfl
    · simp
    · have hcu : ((ZMod.unitOfCoprime 4 (by norm_num) : (ZMod 9)ˣ) : ZMod 9) = (4:ZMod 9) := by rw [ZMod.coe_unitOfCoprime]; norm_num
      rw [hcu]
      have hv : χ (4:ℕ) = 1 := by rw [h4val, show y^2 = y*y by ring, hyy1]
      simpa using hv
    · have hcu : ((ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 9)ˣ) : ZMod 9) = (7:ZMod 9) := by rw [ZMod.coe_unitOfCoprime]; norm_num
      rw [hcu]
      have hv : χ (7:ℕ) = 1 := by rw [h7val, show y^4 = (y*y)*(y*y) by ring, hyy1]; norm_num
      simpa using hv
  have hyneg1 : y - 1 ≠ 0 := by
    intro h
    apply hy2ne1
    have hy1 : y = 1 := sub_eq_zero.mp h
    rw [hy1]; ring
  have hypos1 : y + 1 ≠ 0 := by
    intro h
    apply hy2ne1
    have hym1 : y = -1 := by linear_combination h
    rw [hym1]; ring
  have hnormy : ‖y‖ = 1 := by
    have h6n : ‖y‖^6 = 1 := by rw [← norm_pow, hy6, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) (by norm_num : 6 ≠ 0)).mp h6n
  have hy_cases : (y^2 + y + 1 = 0 ∧ 0 < y.im) ∨ (y^2 + y + 1 = 0 ∧ y.im < 0) ∨ (y^2 - y + 1 = 0 ∧ 0 < y.im) ∨ (y^2 - y + 1 = 0 ∧ y.im < 0) := by
    have hfac : ((y - 1) * (y + 1)) * ((y^2 + y + 1) * (y^2 - y + 1)) = 0 := by
      have hid : ((y - 1) * (y + 1)) * ((y^2 + y + 1) * (y^2 - y + 1)) = y^6 - 1 := by ring
      rw [hid, hy6]; ring
    have hprod1 : (y - 1) * (y + 1) ≠ 0 := mul_ne_zero hyneg1 hypos1
    have hcomp : (y^2 + y + 1) * (y^2 - y + 1) = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hprod1
      · exact h
    rcases mul_eq_zero.mp hcomp with hyrelp | hyrelm
    · have hcoords := q9_ord3_coords_n4k9 y hyrelp
      have hyim_ne : y.im ≠ 0 := by
        intro h0
        have h2 := hcoords.2
        rw [h0] at h2
        norm_num at h2
      rcases lt_or_gt_of_ne hyim_ne with hneg | hpos
      · exact Or.inr (Or.inl ⟨hyrelp, hneg⟩)
      · exact Or.inl ⟨hyrelp, hpos⟩
    · have hcoords := q9_ord6_coords_n4k9 y hyrelm
      have hyim_ne : y.im ≠ 0 := by
        intro h0
        have h2 := hcoords.2
        rw [h0] at h2
        norm_num at h2
      rcases lt_or_gt_of_ne hyim_ne with hneg | hpos
      · exact Or.inr (Or.inr (Or.inr ⟨hyrelm, hneg⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hyrelm, hpos⟩))
  rcases hy_cases with ⟨hyrel1, him0⟩ | ⟨hyrel1, him1⟩ | ⟨hyrel2, him0⟩ | ⟨hyrel2, him1⟩
  · refine ⟨2, ?_⟩
    change ∀ a ∈ Finset.Icc 1 9, ‖(((wOf 2 a).1 : ℂ) + ((wOf 2 a).2 : ℂ) * Complex.I) - χ (a:ℕ)‖ ≤ 1 / 10000
    have hcoord := q9_ord3_coords_n4k9 y hyrel1
    have hre : y.re = (-(1:ℝ)/2) := by have h := hcoord.1; norm_num at h ⊢; linarith
    have hyim2 : y.im^2 = 3/4 := by simpa using hcoord.2
    have hy2eq : y^2 = -y - 1 := by linear_combination hyrel1
    have hy3eq : y^3 = 1 := by linear_combination (y - 1) * hyrel1
    have hy4eq : y^4 = y := by linear_combination (y^2 - y) * hyrel1
    have hy5eq : y^5 = -y - 1 := by linear_combination (y^3 - y^2 + 1) * hyrel1
    let vap : ℂ := ((((-(1:ℚ))/2) : ℚ) : ℂ) + ((((34641:ℚ)/40000) : ℚ) : ℂ) * Complex.I
    have hvapre : vap.re = (-(1:ℝ)/2) := by simp [vap] <;> norm_num
    have hvapim : vap.im = (1:ℝ) * ((34641:ℝ)/40000) := by simp [vap] <;> norm_num
    have himclose : |y.im - (34641:ℝ)/40000| ≤ 1/1000000 := by
      exact sqrt3_close_r8k2d y.im (le_of_lt him0) hyim2
    have hvclose : ‖y - vap‖ ≤ 1/1000000 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (y - vap)
      have hre0 : (y - vap).re = 0 := by rw [Complex.sub_re, hre, hvapre]; norm_num
      have himdiff : (y - vap).im = y.im - ((34641:ℝ)/40000) := by rw [Complex.sub_im, hvapim]; ring
      rw [hre0, himdiff, abs_zero, zero_add] at hn
      exact hn.trans himclose
    have hvapnorm : ‖vap‖ ≤ 1 := by
      have hsq : ‖vap‖^2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [vap]
        norm_num
      nlinarith [norm_nonneg vap]
    intro a ha
    obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simp [TC, wOf, h1]
    · have hw : (((wOf 2 2).1 : ℂ) + ((wOf 2 2).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (2:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h2val]; ring
      have hd : (((wOf 2 2).1 : ℂ) + ((wOf 2 2).2 : ℂ) * Complex.I) - χ (2:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 2 3).1 : ℂ) + ((wOf 2 3).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (3:ℕ) = 0 from hzero 3 (by norm_num)]
      simp
    · have hw : (((wOf 2 4).1 : ℂ) + ((wOf 2 4).2 : ℂ) * Complex.I) = (-1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (4:ℕ) = (-1:ℂ) + (-1:ℂ) * y := by rw [h4val, hy2eq]; ring
      have hd : (((wOf 2 4).1 : ℂ) + ((wOf 2 4).2 : ℂ) * Complex.I) - χ (4:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 2 5).1 : ℂ) + ((wOf 2 5).2 : ℂ) * Complex.I) = (-1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (5:ℕ) = (-1:ℂ) + (-1:ℂ) * y := by rw [h5val, hy5eq]; ring
      have hd : (((wOf 2 5).1 : ℂ) + ((wOf 2 5).2 : ℂ) * Complex.I) - χ (5:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 2 6).1 : ℂ) + ((wOf 2 6).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (6:ℕ) = 0 from hzero 6 (by norm_num)]
      simp
    · have hw : (((wOf 2 7).1 : ℂ) + ((wOf 2 7).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (7:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h7val, hy4eq]; ring
      have hd : (((wOf 2 7).1 : ℂ) + ((wOf 2 7).2 : ℂ) * Complex.I) - χ (7:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 2 8).1 : ℂ) + ((wOf 2 8).2 : ℂ) * Complex.I) = (1:ℂ) := by
        apply Complex.ext <;> simp [wOf] <;> norm_num
      have hv : χ (8:ℕ) = (1:ℂ) := by rw [h8val, hy3eq]
      rw [hw, hv]; simp
    · have hw0 : (((wOf 2 9).1 : ℂ) + ((wOf 2 9).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (9:ℕ) = 0 from hzero 9 (by norm_num)]
      simp
  · refine ⟨3, ?_⟩
    change ∀ a ∈ Finset.Icc 1 9, ‖(((wOf 3 a).1 : ℂ) + ((wOf 3 a).2 : ℂ) * Complex.I) - χ (a:ℕ)‖ ≤ 1 / 10000
    have hcoord := q9_ord3_coords_n4k9 y hyrel1
    have hre : y.re = (-(1:ℝ)/2) := by have h := hcoord.1; norm_num at h ⊢; linarith
    have hyim2 : y.im^2 = 3/4 := by simpa using hcoord.2
    have hy2eq : y^2 = -y - 1 := by linear_combination hyrel1
    have hy3eq : y^3 = 1 := by linear_combination (y - 1) * hyrel1
    have hy4eq : y^4 = y := by linear_combination (y^2 - y) * hyrel1
    have hy5eq : y^5 = -y - 1 := by linear_combination (y^3 - y^2 + 1) * hyrel1
    let vap : ℂ := ((((-(1:ℚ))/2) : ℚ) : ℂ) + ((((-(34641:ℚ)/40000)) : ℚ) : ℂ) * Complex.I
    have hvapre : vap.re = (-(1:ℝ)/2) := by simp [vap] <;> norm_num
    have hvapim : vap.im = (-1:ℝ) * ((34641:ℝ)/40000) := by simp [vap] <;> norm_num
    have himclose : |y.im - (-(34641:ℝ)/40000)| ≤ 1/1000000 := by
      exact sqrt3_close_neg_r8k2d y.im (le_of_lt him1) hyim2
    have hvclose : ‖y - vap‖ ≤ 1/1000000 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (y - vap)
      have hre0 : (y - vap).re = 0 := by rw [Complex.sub_re, hre, hvapre]; norm_num
      have himdiff : (y - vap).im = y.im - (-(34641:ℝ)/40000) := by rw [Complex.sub_im, hvapim]; ring
      rw [hre0, himdiff, abs_zero, zero_add] at hn
      exact hn.trans himclose
    have hvapnorm : ‖vap‖ ≤ 1 := by
      have hsq : ‖vap‖^2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [vap]
        norm_num
      nlinarith [norm_nonneg vap]
    intro a ha
    obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simp [TC, wOf, h1]
    · have hw : (((wOf 3 2).1 : ℂ) + ((wOf 3 2).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (2:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h2val]; ring
      have hd : (((wOf 3 2).1 : ℂ) + ((wOf 3 2).2 : ℂ) * Complex.I) - χ (2:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 3 3).1 : ℂ) + ((wOf 3 3).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (3:ℕ) = 0 from hzero 3 (by norm_num)]
      simp
    · have hw : (((wOf 3 4).1 : ℂ) + ((wOf 3 4).2 : ℂ) * Complex.I) = (-1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (4:ℕ) = (-1:ℂ) + (-1:ℂ) * y := by rw [h4val, hy2eq]; ring
      have hd : (((wOf 3 4).1 : ℂ) + ((wOf 3 4).2 : ℂ) * Complex.I) - χ (4:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 3 5).1 : ℂ) + ((wOf 3 5).2 : ℂ) * Complex.I) = (-1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (5:ℕ) = (-1:ℂ) + (-1:ℂ) * y := by rw [h5val, hy5eq]; ring
      have hd : (((wOf 3 5).1 : ℂ) + ((wOf 3 5).2 : ℂ) * Complex.I) - χ (5:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 3 6).1 : ℂ) + ((wOf 3 6).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (6:ℕ) = 0 from hzero 6 (by norm_num)]
      simp
    · have hw : (((wOf 3 7).1 : ℂ) + ((wOf 3 7).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (7:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h7val, hy4eq]; ring
      have hd : (((wOf 3 7).1 : ℂ) + ((wOf 3 7).2 : ℂ) * Complex.I) - χ (7:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 3 8).1 : ℂ) + ((wOf 3 8).2 : ℂ) * Complex.I) = (1:ℂ) := by
        apply Complex.ext <;> simp [wOf] <;> norm_num
      have hv : χ (8:ℕ) = (1:ℂ) := by rw [h8val, hy3eq]
      rw [hw, hv]; simp
    · have hw0 : (((wOf 3 9).1 : ℂ) + ((wOf 3 9).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (9:ℕ) = 0 from hzero 9 (by norm_num)]
      simp
  · refine ⟨0, ?_⟩
    change ∀ a ∈ Finset.Icc 1 9, ‖(((wOf 0 a).1 : ℂ) + ((wOf 0 a).2 : ℂ) * Complex.I) - χ (a:ℕ)‖ ≤ 1 / 10000
    have hcoord := q9_ord6_coords_n4k9 y hyrel2
    have hre : y.re = ((1:ℝ)/2) := by have h := hcoord.1; norm_num at h ⊢; linarith
    have hyim2 : y.im^2 = 3/4 := by simpa using hcoord.2
    have hy2eq : y^2 = y - 1 := by linear_combination hyrel2
    have hy3eq : y^3 = -1 := by linear_combination (y + 1) * hyrel2
    have hy4eq : y^4 = -y := by linear_combination (y^2 + y) * hyrel2
    have hy5eq : y^5 = 1 - y := by linear_combination (y^3 + y^2 - 1) * hyrel2
    let vap : ℂ := ((((1:ℚ)/2) : ℚ) : ℂ) + ((((34641:ℚ)/40000) : ℚ) : ℂ) * Complex.I
    have hvapre : vap.re = ((1:ℝ)/2) := by simp [vap] <;> norm_num
    have hvapim : vap.im = (1:ℝ) * ((34641:ℝ)/40000) := by simp [vap] <;> norm_num
    have himclose : |y.im - (34641:ℝ)/40000| ≤ 1/1000000 := by
      exact sqrt3_close_r8k2d y.im (le_of_lt him0) hyim2
    have hvclose : ‖y - vap‖ ≤ 1/1000000 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (y - vap)
      have hre0 : (y - vap).re = 0 := by rw [Complex.sub_re, hre, hvapre]; norm_num
      have himdiff : (y - vap).im = y.im - ((34641:ℝ)/40000) := by rw [Complex.sub_im, hvapim]; ring
      rw [hre0, himdiff, abs_zero, zero_add] at hn
      exact hn.trans himclose
    have hvapnorm : ‖vap‖ ≤ 1 := by
      have hsq : ‖vap‖^2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [vap]
        norm_num
      nlinarith [norm_nonneg vap]
    intro a ha
    obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simp [TC, wOf, h1]
    · have hw : (((wOf 0 2).1 : ℂ) + ((wOf 0 2).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (2:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h2val]; ring
      have hd : (((wOf 0 2).1 : ℂ) + ((wOf 0 2).2 : ℂ) * Complex.I) - χ (2:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 0 3).1 : ℂ) + ((wOf 0 3).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (3:ℕ) = 0 from hzero 3 (by norm_num)]
      simp
    · have hw : (((wOf 0 4).1 : ℂ) + ((wOf 0 4).2 : ℂ) * Complex.I) = (-1:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (4:ℕ) = (-1:ℂ) + (1:ℂ) * y := by rw [h4val, hy2eq]; ring
      have hd : (((wOf 0 4).1 : ℂ) + ((wOf 0 4).2 : ℂ) * Complex.I) - χ (4:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 0 5).1 : ℂ) + ((wOf 0 5).2 : ℂ) * Complex.I) = (1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (5:ℕ) = (1:ℂ) + (-1:ℂ) * y := by rw [h5val, hy5eq]; ring
      have hd : (((wOf 0 5).1 : ℂ) + ((wOf 0 5).2 : ℂ) * Complex.I) - χ (5:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 0 6).1 : ℂ) + ((wOf 0 6).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (6:ℕ) = 0 from hzero 6 (by norm_num)]
      simp
    · have hw : (((wOf 0 7).1 : ℂ) + ((wOf 0 7).2 : ℂ) * Complex.I) = (0:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (7:ℕ) = (0:ℂ) + (-1:ℂ) * y := by rw [h7val, hy4eq]; ring
      have hd : (((wOf 0 7).1 : ℂ) + ((wOf 0 7).2 : ℂ) * Complex.I) - χ (7:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 0 8).1 : ℂ) + ((wOf 0 8).2 : ℂ) * Complex.I) = (-1:ℂ) := by
        apply Complex.ext <;> simp [wOf] <;> norm_num
      have hv : χ (8:ℕ) = (-1:ℂ) := by rw [h8val, hy3eq]
      rw [hw, hv]; simp
    · have hw0 : (((wOf 0 9).1 : ℂ) + ((wOf 0 9).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (9:ℕ) = 0 from hzero 9 (by norm_num)]
      simp
  · refine ⟨1, ?_⟩
    change ∀ a ∈ Finset.Icc 1 9, ‖(((wOf 1 a).1 : ℂ) + ((wOf 1 a).2 : ℂ) * Complex.I) - χ (a:ℕ)‖ ≤ 1 / 10000
    have hcoord := q9_ord6_coords_n4k9 y hyrel2
    have hre : y.re = ((1:ℝ)/2) := by have h := hcoord.1; norm_num at h ⊢; linarith
    have hyim2 : y.im^2 = 3/4 := by simpa using hcoord.2
    have hy2eq : y^2 = y - 1 := by linear_combination hyrel2
    have hy3eq : y^3 = -1 := by linear_combination (y + 1) * hyrel2
    have hy4eq : y^4 = -y := by linear_combination (y^2 + y) * hyrel2
    have hy5eq : y^5 = 1 - y := by linear_combination (y^3 + y^2 - 1) * hyrel2
    let vap : ℂ := ((((1:ℚ)/2) : ℚ) : ℂ) + ((((-(34641:ℚ)/40000)) : ℚ) : ℂ) * Complex.I
    have hvapre : vap.re = ((1:ℝ)/2) := by simp [vap] <;> norm_num
    have hvapim : vap.im = (-1:ℝ) * ((34641:ℝ)/40000) := by simp [vap] <;> norm_num
    have himclose : |y.im - (-(34641:ℝ)/40000)| ≤ 1/1000000 := by
      exact sqrt3_close_neg_r8k2d y.im (le_of_lt him1) hyim2
    have hvclose : ‖y - vap‖ ≤ 1/1000000 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (y - vap)
      have hre0 : (y - vap).re = 0 := by rw [Complex.sub_re, hre, hvapre]; norm_num
      have himdiff : (y - vap).im = y.im - (-(34641:ℝ)/40000) := by rw [Complex.sub_im, hvapim]; ring
      rw [hre0, himdiff, abs_zero, zero_add] at hn
      exact hn.trans himclose
    have hvapnorm : ‖vap‖ ≤ 1 := by
      have hsq : ‖vap‖^2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [vap]
        norm_num
      nlinarith [norm_nonneg vap]
    intro a ha
    obtain ⟨ha1, ha9⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simp [TC, wOf, h1]
    · have hw : (((wOf 1 2).1 : ℂ) + ((wOf 1 2).2 : ℂ) * Complex.I) = (0:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (2:ℕ) = (0:ℂ) + (1:ℂ) * y := by rw [h2val]; ring
      have hd : (((wOf 1 2).1 : ℂ) + ((wOf 1 2).2 : ℂ) * Complex.I) - χ (2:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 1 3).1 : ℂ) + ((wOf 1 3).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (3:ℕ) = 0 from hzero 3 (by norm_num)]
      simp
    · have hw : (((wOf 1 4).1 : ℂ) + ((wOf 1 4).2 : ℂ) * Complex.I) = (-1:ℂ) + (1:ℂ) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (4:ℕ) = (-1:ℂ) + (1:ℂ) * y := by rw [h4val, hy2eq]; ring
      have hd : (((wOf 1 4).1 : ℂ) + ((wOf 1 4).2 : ℂ) * Complex.I) - χ (4:ℕ) = vap - y := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖vap - y‖ = ‖y - vap‖ := norm_sub_rev _ _
        _ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 1 5).1 : ℂ) + ((wOf 1 5).2 : ℂ) * Complex.I) = (1:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (5:ℕ) = (1:ℂ) + (-1:ℂ) * y := by rw [h5val, hy5eq]; ring
      have hd : (((wOf 1 5).1 : ℂ) + ((wOf 1 5).2 : ℂ) * Complex.I) - χ (5:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw0 : (((wOf 1 6).1 : ℂ) + ((wOf 1 6).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (6:ℕ) = 0 from hzero 6 (by norm_num)]
      simp
    · have hw : (((wOf 1 7).1 : ℂ) + ((wOf 1 7).2 : ℂ) * Complex.I) = (0:ℂ) + ((-1:ℂ)) * vap := by
        apply Complex.ext <;> simp [wOf, vap, Complex.mul_re, Complex.mul_im, Complex.I_sq] <;> norm_num
      have hv : χ (7:ℕ) = (0:ℂ) + (-1:ℂ) * y := by rw [h7val, hy4eq]; ring
      have hd : (((wOf 1 7).1 : ℂ) + ((wOf 1 7).2 : ℂ) * Complex.I) - χ (7:ℕ) = y - vap := by
        rw [hw, hv]; ring
      rw [hd]
      calc ‖y - vap‖ ≤ 1/1000000 := hvclose
        _ ≤ 1/10000 := by norm_num
    · have hw : (((wOf 1 8).1 : ℂ) + ((wOf 1 8).2 : ℂ) * Complex.I) = (-1:ℂ) := by
        apply Complex.ext <;> simp [wOf] <;> norm_num
      have hv : χ (8:ℕ) = (-1:ℂ) := by rw [h8val, hy3eq]
      rw [hw, hv]; simp
    · have hw0 : (((wOf 1 9).1 : ℂ) + ((wOf 1 9).2 : ℂ) * Complex.I) = 0 := by simp [wOf]
      rw [hw0, show χ (9:ℕ) = 0 from hzero 9 (by norm_num)]
      simp
lemma height_nine_le_r8k2d : 2 * Real.pi * Real.exp 1 / (9 : ℝ) ≤ 190/100 := by
  have h := two_pi_exp_le_z4q7
  norm_num at h ⊢
  linarith
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
