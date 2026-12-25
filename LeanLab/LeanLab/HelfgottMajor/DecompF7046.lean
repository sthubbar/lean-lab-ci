import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7

open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real Set
open MeasureTheory Filter Topology HurwitzZeta

variable {q : ℕ} [NeZero q]

private theorem LFunction_eq_sum_Icc_hurwitzZeta_F7046 (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]

private lemma em2_unit_F7046 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsm : -s - 1 ≠ 0) (hs2 : -s - 2 ≠ 0) :
    (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
        s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']; congr 1; ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  set F : ℝ → ℂ := fun u => (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)
  have hFderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H (-s * (s + 1) / 2 * F u) u := by
    intro u hu; exact hderiv u hu
  have hint : IntervalIntegrable (fun u : ℝ => -s * (s + 1) / 2 * F u) volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

private lemma ibp_unit_B2_B3_F7046 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs2 : -s - 2 ≠ 0)
    (hs3 : -s - 3 ≠ 0) :
    (∫ u in x..x + 1,
      ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) =
      (s + 2) * ∫ u in x..x + 1,
        (((((u : ℂ) - x) ^ 3 - 3 / 2 * ((u : ℂ) - x) ^ 2 +
          (1 / 2 : ℂ) * ((u : ℂ) - x)) / 3) * (u : ℂ) ^ (-s - 3)) := by
  set P : ℝ → ℂ := fun u => (((u : ℂ) - x) ^ 3 - 3 / 2 * ((u : ℂ) - x) ^ 2 +
      (1 / 2 : ℂ) * ((u : ℂ) - x)) / 3 with hP
  set p : ℝ → ℂ := fun u => (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) with hp
  set G : ℝ → ℂ := fun u => P u * (u : ℂ) ^ (-s - 2) with hG
  set g1 : ℝ → ℂ := fun u => p u * (u : ℂ) ^ (-s - 2) with hg1
  set g2 : ℝ → ℂ := fun u => P u * (u : ℂ) ^ (-s - 3) with hg2
  have hle : x ≤ x + 1 := by linarith
  have hPderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt P (p u) u := by
    intro u hu
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h := (((lin.sub_const (x : ℂ)).pow 3).sub
        (((lin.sub_const (x : ℂ)).pow 2).const_mul (3 / 2 : ℂ))).add
        ((lin.sub_const (x : ℂ)).const_mul (1 / 2 : ℂ))
    have h' := h.div_const (3 : ℂ)
    convert h' using 1
    simp only [hP, hp]
    field_simp
    ring
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt G (g1 u - (s + 2) * g2 u) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hpow := hasDerivAt_ofReal_cpow_const hu0 hs2
    have hu' : u ∈ uIcc x (x + 1) := by rwa [uIcc_of_le hle]
    have h := (hPderiv u hu').mul hpow
    have e : (u : ℂ) ^ (-s - 2 - 1) = (u : ℂ) ^ (-s - 3) := by congr 1; ring
    rw [e] at h
    convert h using 1
    simp only [hG, hg1, hg2]
    ring
  have hcont_p : Continuous p := by
    simp only [hp]; fun_prop
  have hcont_P : Continuous P := by
    simp only [hP]; fun_prop
  have hint1 : IntervalIntegrable g1 volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    exact hcont_p.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hint2 : IntervalIntegrable g2 volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    exact hcont_P.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0 hs3).continuousAt
  have hint : IntervalIntegrable (fun u : ℝ => g1 u - (s + 2) * g2 u) volume x (x + 1) :=
    hint1.sub (hint2.const_mul _)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hP1 : P (x + 1) = 0 := by simp only [hP]; push_cast; ring
  have hP0 : P x = 0 := by simp only [hP]; ring
  have hbnd : G (x + 1) - G x = 0 := by
    simp only [hG, hP1, hP0]
    simp
  rw [hbnd] at hF
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _), intervalIntegral.integral_const_mul] at hF
  have h1 : (∫ u in x..x + 1, g1 u) = (s + 2) * ∫ u in x..x + 1, g2 u :=
    sub_eq_zero.mp hF
  have hg2eq : (∫ u in x..x + 1, g2 u) = (1 / 3) * ∫ u in x..x + 1,
      ((((u : ℂ) - x) ^ 3 - 3 / 2 * ((u : ℂ) - x) ^ 2 +
        (1 / 2 : ℂ) * ((u : ℂ) - x)) * (u : ℂ) ^ (-s - 3)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hg2, hP]
    ring
  rw [h1, hg2eq]

private lemma ibp_unit_B3_B4_F7046 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs3 : -s - 3 ≠ 0)
    (hs4 : -s - 4 ≠ 0) :
    (∫ u in x..x + 1,
      (((((u : ℂ) - x) ^ 3 - 3 / 2 * ((u : ℂ) - x) ^ 2 +
        (1 / 2 : ℂ) * ((u : ℂ) - x)) / 3) * (u : ℂ) ^ (-s - 3))) =
      ((x : ℂ) ^ (-s - 3) - ((x + 1 : ℝ) : ℂ) ^ (-s - 3)) / 360 +
      (s + 3) / 12 * ∫ u in x..x + 1,
        ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 -
          (1 / 30 : ℂ)) * (u : ℂ) ^ (-s - 4)) := by
  set P : ℝ → ℂ := fun u => (((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 +
      ((u : ℂ) - x) ^ 2 - (1 / 30 : ℂ)) / 12 with hP
  set p : ℝ → ℂ := fun u => (((u : ℂ) - x) ^ 3 - 3 / 2 * ((u : ℂ) - x) ^ 2 +
      (1 / 2 : ℂ) * ((u : ℂ) - x)) / 3 with hp
  set G : ℝ → ℂ := fun u => P u * (u : ℂ) ^ (-s - 3) with hG
  set g1 : ℝ → ℂ := fun u => p u * (u : ℂ) ^ (-s - 3) with hg1
  set g2 : ℝ → ℂ := fun u => P u * (u : ℂ) ^ (-s - 4) with hg2
  have hle : x ≤ x + 1 := by linarith
  have hPderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt P (p u) u := by
    intro u hu
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h := ((((lin.sub_const (x : ℂ)).pow 4).sub
        (((lin.sub_const (x : ℂ)).pow 3).const_mul (2 : ℂ))).add
        (((lin.sub_const (x : ℂ)).pow 2))).sub_const (1 / 30 : ℂ)
    have h' := h.div_const (12 : ℂ)
    convert h' using 1
    simp only [hP, hp]
    field_simp
    ring
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt G (g1 u - (s + 3) * g2 u) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hpow := hasDerivAt_ofReal_cpow_const hu0 hs3
    have hu' : u ∈ uIcc x (x + 1) := by rwa [uIcc_of_le hle]
    have h := (hPderiv u hu').mul hpow
    have e : (u : ℂ) ^ (-s - 3 - 1) = (u : ℂ) ^ (-s - 4) := by congr 1; ring
    rw [e] at h
    convert h using 1
    simp only [hG, hg1, hg2]
    ring
  have hcont_p : Continuous p := by simp only [hp]; fun_prop
  have hcont_P : Continuous P := by simp only [hP]; fun_prop
  have hint1 : IntervalIntegrable g1 volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    exact hcont_p.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0 hs3).continuousAt
  have hint2 : IntervalIntegrable g2 volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    exact hcont_P.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0 hs4).continuousAt
  have hint : IntervalIntegrable (fun u : ℝ => g1 u - (s + 3) * g2 u) volume x (x + 1) :=
    hint1.sub (hint2.const_mul _)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hP1 : P (x + 1) = -1 / 360 := by simp only [hP]; push_cast; ring
  have hP0 : P x = -1 / 360 := by simp only [hP]; ring
  have hbnd : G (x + 1) - G x =
      ((x : ℂ) ^ (-s - 3) - ((x + 1 : ℝ) : ℂ) ^ (-s - 3)) / 360 := by
    simp only [hG, hP1, hP0]
    ring
  rw [hbnd] at hF
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _), intervalIntegral.integral_const_mul] at hF
  have h1 : (∫ u in x..x + 1, g1 u) =
      ((x : ℂ) ^ (-s - 3) - ((x + 1 : ℝ) : ℂ) ^ (-s - 3)) / 360 +
        (s + 3) * ∫ u in x..x + 1, g2 u := by
    linear_combination hF
  have hg2eq : (∫ u in x..x + 1, g2 u) = (1 / 12) * ∫ u in x..x + 1,
      ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 -
        (1 / 30 : ℂ)) * (u : ℂ) ^ (-s - 4)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hg2, hP]
    ring
  rw [h1, hg2eq]
  ring

private lemma em4_unit_F7046 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsm : -s - 1 ≠ 0) (hs2 : -s - 2 ≠ 0) (hs3 : -s - 3 ≠ 0) (hs4 : -s - 4 ≠ 0) :
    (x : ℂ) ^ (-s) =
      (((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12 -
          s * (s + 1) * (s + 2) / 720 * (x : ℂ) ^ (-s - 3)) -
        (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
          s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12 -
          s * (s + 1) * (s + 2) / 720 * ((x + 1 : ℝ) : ℂ) ^ (-s - 3))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in x..x + 1,
        ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 -
          (1 / 30 : ℂ)) * (u : ℂ) ^ (-s - 4)) := by
  have h2 := em2_unit_F7046 hx hs0 hs1 hsm hs2
  have hb1 := ibp_unit_B2_B3_F7046 hx hs2 hs3
  have hb2 := ibp_unit_B3_B4_F7046 hx hs3 hs4
  rw [hb1, hb2] at h2
  set J : ℂ := ∫ u in x..x + 1,
    ((((u : ℂ) - x) ^ 4 - 2 * ((u : ℂ) - x) ^ 3 + ((u : ℂ) - x) ^ 2 -
      (1 / 30 : ℂ)) * (u : ℂ) ^ (-s - 4)) with hJdef
  have h2' : (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
        s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ((s + 2) * (((x : ℂ) ^ (-s - 3) - ((x + 1 : ℝ) : ℂ) ^ (-s - 3)) / 360 +
        (s + 3) / 12 * J)) := h2
  linear_combination h2'

private lemma hurwitzZeta_EM4_eq_of_one_lt_re_F7046 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((N : ℂ) + (α : ℂ)) ^ (-s - 3)) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs3 : -s - 3 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs4 : -s - 4 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 - s * (s + 1) * (s + 2) / 720 * (x : ℂ) ^ (-s - 3)
    with hQdef
  set Bf : ℝ → ℂ := fun u => ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) with hBfdef
  have hBr : Continuous fun x : ℝ => ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
      (Int.fract x) ^ 2 - 1 / 30) :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs4).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      ((((u : ℂ) - (y k : ℂ)) ^ 4 - 2 * ((u : ℂ) - (y k : ℂ)) ^ 3 +
        ((u : ℂ) - (y k : ℂ)) ^ 2 - (1 / 30 : ℂ)) * (u : ℂ) ^ (-s - 4))) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) -
        s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em4_unit_F7046 (hypos k) hs0 hs1 hsm hs2 hs3 hs4
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have h4 := ((hcpow0 (-s - 3) (by simp; linarith)).const_mul
      (s * (s + 1) * (s + 2) / 720)).neg
    have := ((h1.add h2).add h3).add h4
    simp only [zero_div, mul_zero, add_zero, neg_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 4 - 2 * (Int.fract (x - α)) ^ 3 +
        (Int.fract (x - α)) ^ 2 - 1 / 30) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((((hf.pow_const 4).sub ((hf.pow_const 3).const_mul 2)).add (hf.pow_const 2)).sub_const
        (1 / 30))
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 4 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 4 - 2 * (Int.fract (x - α)) ^ 3 +
          (Int.fract (x - α)) ^ 2 - 1 / 30| ≤ 1 := by
        set y := Int.fract (x - α) with hy
        have hsq : 0 ≤ y * (1 - y) := by nlinarith
        have hle : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
        have hsqle : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by
          have h := sq_le_sq' (by linarith : -(1/4:ℝ) ≤ y*(1-y)) hle
          nlinarith
        have hexpr : y ^ 4 - 2 * y ^ 3 + y ^ 2 = (y * (1 - y)) ^ 2 := by ring
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval

private theorem EM4_shift_int_analyticOnNhd_F7046 {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))
      {s : ℂ | -3 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
      (Int.fract x) ^ 2 - 1 / 30) :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    set y := Int.fract (x - α) with hy
    have hsq : 0 ≤ y * (1 - y) := by nlinarith
    have hle : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hsqle : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by
      have h := sq_le_sq' (by linarith : -(1/4:ℝ) ≤ y*(1-y)) hle
      nlinarith
    have hexpr : y ^ 4 - 2 * y ^ 3 + y ^ 2 = (y * (1 - y)) ^ 2 := by ring
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
      mellin g (-s - 3) := by
    intro s
    calc (∫ u in Ioi c,
          ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
            (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 3 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 3 - 1 = -s - 4 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 3 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 3) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
      fun s => mellin g (-s - 3) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 3)) {s : ℂ | -3 < s.re} := by
    intro z hz
    have hz' : -3 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 3).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 3) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re]; norm_num; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 3)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

private lemma isPreconnected_EM4_pieces_F7046 :
    IsPreconnected ((({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0})) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1})) := by
  have hHp : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hR : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hHm : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hS : IsPreconnected ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    ((convex_halfSpace_re_gt (-3)).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have m1 : (2 + I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} := by
    constructor <;> norm_num
  have m2 : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by
    show (1 : ℝ) < (2 + I).re
    norm_num
  have U1 := IsPreconnected.union (2 + I) m1 m2 hHp hR
  have m3 : (2 - I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re} := by
    right
    show (1 : ℝ) < (2 - I).re
    norm_num
  have m4 : (2 - I : ℂ) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0} := by
    constructor <;> norm_num
  have U2 := IsPreconnected.union (2 - I) m3 m4 U1 hHm
  have m5 : ((1 / 2 : ℂ) + I) ∈ ({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪
      {z : ℂ | 1 < z.re}) ∪ ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0}) := by
    left; left
    constructor
    · show (-3 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).im
      norm_num
  have m6 : ((1 / 2 : ℂ) + I) ∈ {z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1} := by
    constructor
    · show (-3 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show ((1 / 2 : ℂ) + I).re < 1
      norm_num
  exact IsPreconnected.union ((1 / 2 : ℂ) + I) m5 m6 U2 hS

private theorem hurwitzZeta_EM4_eq_F7046 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : -3 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((N : ℂ) + (α : ℂ)) ^ (-s - 3)) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := by
  set U : Set ℂ := (({z : ℂ | -3 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.im < 0})) ∪
      ({z : ℂ | -3 < z.re} ∩ {z : ℂ | z.re < 1}) with hUdef
  set V : Set ℂ := {z : ℂ | -3 < z.re} ∩ {1}ᶜ with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton
  have hUV : U ⊆ V := by
    intro z hz
    rcases hz with ((⟨h0, him⟩ | h1') | ⟨h0, him⟩) | ⟨h0, hre⟩
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · have h1'' : (1 : ℝ) < z.re := h1'
      refine ⟨(by linarith : (-3 : ℝ) < z.re), ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at h1''
      simp at h1''
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · refine ⟨h0, ?_⟩
      have hre' : z.re < 1 := hre
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at hre'
      simp at hre'
  have hsU : s ∈ U := by
    rcases lt_trichotomy 0 s.im with him | him | him
    · exact Or.inl (Or.inl (Or.inl ⟨hs, him⟩))
    · rcases lt_trichotomy 1 s.re with hre | hre | hre
      · exact Or.inl (Or.inl (Or.inr hre))
      · exfalso
        apply h1
        apply Complex.ext
        · simp [hre]
        · simp [him]
      · exact Or.inr ⟨hs, hre⟩
    · exact Or.inl (Or.inr ⟨hs, him⟩)
  have h2U : (2 : ℂ) ∈ U := by
    refine Or.inl (Or.inl (Or.inr ?_))
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb : ∀ m : ℕ, ((m : ℂ) + (α : ℂ)) ≠ 0 := by
    intro m h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, zero_re] at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hInt := EM4_shift_int_analyticOnNhd_F7046 (α := α) hc
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) U := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) ({1}ᶜ) :=
      fun w hw => (differentiableAt_hurwitzZeta _ hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hUV hz).2)
  have hG : AnalyticOnNhd ℂ (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12 -
        z * (z + 1) * (z + 2) / 720 * ((N : ℂ) + (α : ℂ)) ^ (-z - 3)) -
      z * (z + 1) * (z + 2) * (z + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 4))) U := by
    have hd : DifferentiableOn ℂ (fun z : ℂ =>
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
          ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
          z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12 -
          z * (z + 1) * (z + 2) / 720 * ((N : ℂ) + (α : ℂ)) ^ (-z - 3)) -
        z * (z + 1) * (z + 2) * (z + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
          ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
            (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 4))) V := by
      intro z hz
      have hz0 : -3 < z.re := hz.1
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
      have hI : DifferentiableAt ℂ (fun s : ℂ => ∫ u in Ioi ((N : ℝ) + α),
          ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
            (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) z :=
        (hInt z hz0).differentiableAt
      have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) z := differentiableAt_id.neg
      have hsum : DifferentiableAt ℂ
          (fun s : ℂ => ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) z :=
        DifferentiableAt.fun_sum (fun n _ => hneg.const_cpow (Or.inl (hb n)))
      have h1s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id |>.const_cpow
          (Or.inl (hb N))).div (differentiableAt_id.sub_const 1) hz1
      have h2s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (-s) / 2) z :=
        (hneg.const_cpow (Or.inl (hb N))).div_const 2
      have h3s : DifferentiableAt ℂ (fun s : ℂ => s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) z :=
        (differentiableAt_id.mul ((hneg.sub_const 1).const_cpow (Or.inl (hb N)))).div_const 12
      have h4s : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) * (s + 2) / 720 *
          ((N : ℂ) + (α : ℂ)) ^ (-s - 3)) z :=
        (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
          (differentiableAt_id.add_const 2)).div_const 720).mul
          ((hneg.sub_const 3).const_cpow (Or.inl (hb N)))
      have h5s : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) * (s + 2) * (s + 3) / 24) z :=
        ((((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
          (differentiableAt_id.add_const 2)).mul (differentiableAt_id.add_const 3)).div_const 24)
      exact ((((hsum.add h1s).add h2s).add h3s).sub h4s |>.sub (h5s.mul hI)).differentiableWithinAt
    intro z hz
    exact hd.analyticAt (hVo.mem_nhds (hUV hz))
  have hev : (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12 -
        z * (z + 1) * (z + 2) / 720 * ((N : ℂ) + (α : ℂ)) ^ (-z - 3)) -
      z * (z + 1) * (z + 2) * (z + 3) / 24 * ∫ u in Ioi ((N : ℝ) + α),
        ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
          (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 4))) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hmem] with z hz
    exact hurwitzZeta_EM4_eq_of_one_lt_re_F7046 hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG isPreconnected_EM4_pieces_F7046 h2U
    hev hsU


private lemma round_pair_error_F7046 (D : ℚ) (hD : 0 < D) (z : ℚ × ℚ) :
    ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
      ((((⌊D * z.1⌋ : ℚ) / D : ℚ) : ℂ) + (((⌊D * z.2⌋ : ℚ) / D : ℚ) : ℂ) * Complex.I))‖ ≤
      2 / (D : ℝ) := by
  set a : ℚ := (⌊D * z.1⌋ : ℚ) / D with ha
  set b : ℚ := (⌊D * z.2⌋ : ℚ) / D with hb
  have hDa : D * a = (⌊D * z.1⌋ : ℚ) := by
    rw [ha]; field_simp [hD.ne']
  have hDb : D * b = (⌊D * z.2⌋ : ℚ) := by
    rw [hb]; field_simp [hD.ne']
  have hle1 : a ≤ z.1 := by
    have h := Int.floor_le (D * z.1)
    have h' : (⌊D * z.1⌋ : ℚ) ≤ D * z.1 := by exact_mod_cast h
    rw [ha, div_le_iff₀ hD]
    simpa [mul_comm] using h'
  have hlt1 : z.1 < a + 1 / D := by
    have h := Int.lt_floor_add_one (D * z.1)
    have h' : D * z.1 < (⌊D * z.1⌋ : ℚ) + 1 := by exact_mod_cast h
    have h'' : D * z.1 < D * a + 1 := by rw [hDa]; exact h'
    calc z.1 = D * z.1 / D := by field_simp [hD.ne']
      _ < (D * a + 1) / D := div_lt_div_of_pos_right h'' hD
      _ = a + 1 / D := by field_simp [hD.ne']
  have hle2 : b ≤ z.2 := by
    have h := Int.floor_le (D * z.2)
    have h' : (⌊D * z.2⌋ : ℚ) ≤ D * z.2 := by exact_mod_cast h
    rw [hb, div_le_iff₀ hD]
    simpa [mul_comm] using h'
  have hlt2 : z.2 < b + 1 / D := by
    have h := Int.lt_floor_add_one (D * z.2)
    have h' : D * z.2 < (⌊D * z.2⌋ : ℚ) + 1 := by exact_mod_cast h
    have h'' : D * z.2 < D * b + 1 := by rw [hDb]; exact h'
    calc z.2 = D * z.2 / D := by field_simp [hD.ne']
      _ < (D * b + 1) / D := div_lt_div_of_pos_right h'' hD
      _ = b + 1 / D := by field_simp [hD.ne']
  have hdiff_pair : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
      (((a : ℚ) : ℂ) + ((b : ℚ) : ℂ) * Complex.I)) =
      (((z.1 - a : ℚ) : ℂ) + ((z.2 - b : ℚ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [show a = (⌊D * z.1⌋ : ℚ) / D from rfl, show b = (⌊D * z.2⌋ : ℚ) / D from rfl]
  rw [hdiff_pair]
  have hbound := TC_norm_le_gabs1_z4q7 (z := (z.1 - a, z.2 - b))
  refine hbound.trans ?_
  have hnon1 : 0 ≤ z.1 - a := sub_nonneg.mpr hle1
  have hnon2 : 0 ≤ z.2 - b := sub_nonneg.mpr hle2
  have hle1' : z.1 - a ≤ 1 / D := by linarith
  have hle2' : z.2 - b ≤ 1 / D := by linarith
  have hrho : |z.1 - a| + |z.2 - b| ≤ 2 / D := by
    rw [abs_of_nonneg hnon1, abs_of_nonneg hnon2]
    have htwo : (2 : ℚ) / D = 1 / D + 1 / D := by ring
    rw [htwo]; linarith
  have hcast : (((|z.1 - a| + |z.2 - b| : ℚ) : ℝ)) ≤ 2 / (D : ℝ) := by
    have h1 : (((|z.1 - a| + |z.2 - b| : ℚ) : ℝ)) ≤ ((2 / D : ℚ) : ℝ) := by
      exact_mod_cast hrho
    simpa [Rat.cast_div] using h1
  exact hcast

private lemma chain_sq_step_F7046 (u v w : ℂ) (e r : ℝ) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1 + 1 / 1000) (hr : r ≤ 1 / 100) (he : ‖u - v‖ ≤ e)
    (hw : ‖v ^ 2 - w‖ ≤ r) :
    ‖u ^ 2 - w‖ ≤ (201 / 100 : ℝ) * e + r := by
  have hid : u ^ 2 - w = (u - v) * (u + v) + (v ^ 2 - w) := by ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖u + v‖ ≤ (201 / 100 : ℝ) := by
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + (1 + 1 / 1000) := add_le_add hu hv
      _ ≤ 201 / 100 := by norm_num
  have h1 : ‖(u - v) * (u + v)‖ ≤ (201 / 100 : ℝ) * e := by
    rw [norm_mul]
    have he0 : 0 ≤ e := (norm_nonneg (u - v)).trans he
    calc ‖u - v‖ * ‖u + v‖ ≤ e * (201 / 100) :=
          mul_le_mul he hsum (norm_nonneg _) he0
      _ = (201 / 100 : ℝ) * e := by ring
  linarith [h1, hw]

set_option maxHeartbeats 2000000 in
private lemma cpow_box_error_F7046 (n : ℕ) (hn : 1 ≤ n) (S : ℚ × ℚ) (l : ℚ)
    (hσ0 : 0 ≤ S.1) (hσ1 : S.1 ≤ 1) (ht0 : -2 ≤ S.2) (ht1 : S.2 ≤ 2)
    (hl : |Real.log n - (l : ℝ)| ≤ 1 / 100000)
    (hl0 : 0 ≤ l) (hl4 : l ≤ 4) (hSnorm : S.1 ^ 2 + S.2 ^ 2 ≤ 25 / 4) :
    let gmul := fun z w : ℚ × ℚ => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
    let gscale := fun (r : ℚ) (z : ℚ × ℚ) => (r * z.1, r * z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z k => Nat.rec (1, 0) (fun _ acc => gmul z acc) k
    let D : ℚ := 16777216
    let roundD := fun z : ℚ × ℚ => ((⌊D * z.1⌋ : ℚ) / D, (⌊D * z.2⌋ : ℚ) / D)
    let w := gscale (-(1 / 16)) (gmul S (l, 0))
    let P := (Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow w j))
    let r1 := roundD (gmul P P)
    let r2 := roundD (gmul r1 r1)
    let r3 := roundD (gmul r2 r2)
    let r4 := roundD (gmul r3 r3)
    ‖(n : ℂ) ^ (-(((S.1 : ℚ) : ℂ) + ((S.2 : ℚ) : ℂ) * Complex.I)) -
      ((((r4.1 : ℚ) : ℂ) + (((r4.2 : ℚ) : ℂ)) * Complex.I))‖ ≤ 1 / 10000 := by
  intro gmul gscale gpow D roundD w P r1 r2 r3 r4
  set sQ : ℂ := ((S.1 : ℚ) : ℂ) + ((S.2 : ℚ) : ℂ) * Complex.I with hsQdef
  have hmul : ∀ z ww : ℚ × ℚ,
      ((((gmul z ww).1 : ℂ) + ((gmul z ww).2 : ℂ) * Complex.I)) =
        (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) * (((ww.1 : ℂ) + (ww.2 : ℂ) * Complex.I)) := by
    intro z ww; exact pair_mul_toC_z4q7 z ww
  have hsmul : ∀ (r : ℚ) (z : ℚ × ℚ),
      ((((gscale r z).1 : ℂ) + ((gscale r z).2 : ℂ) * Complex.I)) =
        (r : ℂ) * (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) := by
    intro r z; exact pair_scale_toC_z4q7 r z
  have hpowTC : ∀ (z : ℚ × ℚ) (j : ℕ),
      ((((gpow z j).1 : ℂ) + ((gpow z j).2 : ℂ) * Complex.I)) =
        (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) ^ j := by
    intro z j
    simpa only [gpow, gmul] using pair_pow_toC_z4q7 z j
  have hSnormC : ‖sQ‖ ≤ 5 / 2 := by
    have hre : sQ.re = (S.1 : ℝ) := by simp [sQ]
    have him : sQ.im = (S.2 : ℝ) := by simp [sQ]
    have hsq : ‖sQ‖ ^ 2 = ((S.1 ^ 2 + S.2 ^ 2 : ℚ) : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      push_cast; ring
    have hsqle : ((S.1 ^ 2 + S.2 ^ 2 : ℚ) : ℝ) ≤ (25 / 4 : ℝ) := by
      have hSn : (((S.1 ^ 2 + S.2 ^ 2 : ℚ) : ℝ)) ≤ (((25 / 4 : ℚ) : ℝ)) := by exact_mod_cast hSnorm
      norm_num at hSn
      push_cast
      exact hSn
    have hnn : 0 ≤ ‖sQ‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖sQ‖ - 5 / 2), hsq, hsqle]
  set wC : ℂ := (-(sQ)) * (l : ℂ) / 16 with hwCdef
  have hwTC : (((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) = wC := by
    dsimp only [w]
    rw [hsmul, hmul]
    have hlpair : ((((l : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I)) = (l : ℂ) := by push_cast; ring
    rw [hlpair]
    dsimp only [wC, sQ]
    push_cast; ring
  have hPTC : (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range 9, wC ^ j / (j.factorial : ℂ) := by
    dsimp only [P]
    have hsumTC := pair_sum_toC_z4q7 (Finset.range 9)
      (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow w j))
    have hP1 : (((((Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow w j))).1 : ℂ) +
        (((Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow w j))).2 : ℂ) * Complex.I)) =
        ∑ j ∈ Finset.range 9, ((((gscale ((j.factorial : ℚ)⁻¹) (gpow w j)).1 : ℂ) +
          ((gscale ((j.factorial : ℚ)⁻¹) (gpow w j)).2 : ℂ) * Complex.I)) := by
      simpa using hsumTC
    rw [hP1]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hsmul, hpowTC, hwTC]
    have hc : ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ)) = ((j.factorial : ℕ) : ℂ)⁻¹ := by
      push_cast; rfl
    rw [hc, div_eq_mul_inv]
    ring
  have hlR0 : 0 ≤ (l : ℝ) := by exact_mod_cast hl0
  have hlr : ((-(sQ)) * (l : ℂ)).re = -((S.1 : ℝ) * (l : ℝ)) := by
    have hl_c : ((l : ℚ) : ℂ) = ((l : ℝ) : ℂ) := by push_cast; rfl
    rw [hl_c]
    have hre_s : sQ.re = (S.1 : ℝ) := by simp [hsQdef]
    have hcomm : (-(sQ)) * ((l : ℝ) : ℂ) = -(((l : ℝ) : ℂ) * sQ) := by ring
    rw [hcomm, Complex.neg_re, Complex.re_ofReal_mul, hre_s]
    ring
  have hwre : wC.re ≤ 0 := by
    dsimp only [wC]
    rw [div_ofNat_re, hlr]
    have hσ : 0 ≤ (S.1 : ℝ) := by exact_mod_cast hσ0
    have h1 : 0 ≤ (S.1 : ℝ) * (l : ℝ) := mul_nonneg hσ hlR0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  have hexp_le_one : ‖Complex.exp wC‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hwre
  have hwnorm : ‖wC‖ ≤ 5 / 8 := by
    dsimp only [wC]
    have hl4R : (l : ℝ) ≤ 4 := by exact_mod_cast hl4
    have hl_norm : ‖((l : ℚ) : ℂ)‖ = (l : ℝ) := by
      rw [show ((l : ℚ) : ℂ) = ((l : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hlR0]
    rw [norm_div, norm_mul, norm_neg, hl_norm]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    have hprod : ‖sQ‖ * (l : ℝ) ≤ (5 / 2) * 4 := mul_le_mul hSnormC hl4R hlR0 (by norm_num)
    calc ‖sQ‖ * (l : ℝ) / 16 ≤ ((5 / 2) * 4) / 16 :=
          div_le_div_of_nonneg_right hprod (by norm_num)
      _ = 5 / 8 := by norm_num
  have hwnorm1 : ‖wC‖ ≤ 1 := hwnorm.trans (by norm_num)
  have hExp := Complex.exp_bound (x := wC) hwnorm1 (n := 9) (by norm_num)
  have hExpB : ‖Complex.exp wC - ∑ m ∈ Finset.range 9, wC ^ m / (m.factorial : ℂ)‖ ≤ 1 / 1000000 := by
    refine hExp.trans ?_
    have h1 : ‖wC‖ ^ 9 ≤ (5 / 8 : ℝ) ^ 9 := pow_le_pow_left₀ (norm_nonneg _) hwnorm 9
    have hcoef : (0 : ℝ) ≤ (((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ))⁻¹)) := by positivity
    calc ‖wC‖ ^ 9 * (((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ))⁻¹))
        ≤ (5 / 8 : ℝ) ^ 9 * (((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_right h1 hcoef
      _ ≤ 1 / 1000000 := by norm_num [Nat.factorial]
  have hTaylor : ‖Complex.exp wC - (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))‖ ≤ 1 / 1000000 := by
    rw [hPTC]; exact hExpB
  have hDpos : (0 : ℚ) < D := by norm_num [D]
  have hrval : (2 / (D : ℝ)) = 1 / 8388608 := by
    dsimp only [D]; norm_num
  have hr : (2 / (D : ℝ)) ≤ 1 / 100 := by rw [hrval]; norm_num
  have hround_gen : ∀ z : ℚ × ℚ,
      ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((roundD z).1 : ℂ) + ((roundD z).2 : ℂ) * Complex.I)))‖ ≤ 2 / (D : ℝ) := by
    intro z
    dsimp only [roundD]
    exact round_pair_error_F7046 D hDpos z
  have hr1 : ‖(((P.1 : ℂ) + (P.2 : ℂ) * Complex.I)) ^ 2 - (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖ ≤ 2 / (D : ℝ) := by
    have h := hround_gen (gmul P P)
    dsimp only [r1, roundD] at h ⊢
    rw [hmul] at h
    simpa [sq] using h
  have hv0 : ‖(((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 1000 := by
    have htri : ‖(((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))‖ ≤
        ‖Complex.exp wC‖ + ‖Complex.exp wC - (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))‖ := by
      have hsplit : (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I)) = Complex.exp wC -
          (Complex.exp wC - (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))) := by ring
      calc ‖(((P.1 : ℂ) + (P.2 : ℂ) * Complex.I))‖ =
            ‖Complex.exp wC - (Complex.exp wC - (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I)))‖ := by rw [← hsplit]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hstep1 := chain_sq_step_F7046 (u := Complex.exp wC)
    (v := (((P.1 : ℂ) + (P.2 : ℂ) * Complex.I)))
    (w := (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I)))
    (e := 1 / 1000000) (r := 2 / (D : ℝ)) hexp_le_one hv0 hr hTaylor hr1
  have hu1 : ‖(Complex.exp wC) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hexp_le_one
  have hv1 : ‖(((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 1000 := by
    have htri : ‖(((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖ ≤
        ‖(Complex.exp wC) ^ 2‖ + ‖(Complex.exp wC) ^ 2 - (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖ := by
      have hs : (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I)) = (Complex.exp wC) ^ 2 -
          ((Complex.exp wC) ^ 2 - (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))) := by ring
      calc ‖(((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖
          = ‖(Complex.exp wC) ^ 2 - ((Complex.exp wC) ^ 2 - (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I)))‖ := congrArg (fun z => ‖z‖) hs
        _ ≤ ‖(Complex.exp wC) ^ 2‖ + ‖(Complex.exp wC) ^ 2 - (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I))‖ := norm_sub_le _ _
    have hb : (201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ) ≤ 1 / 1000 := by
      rw [hrval]; norm_num
    linarith [hstep1, hb]
  have hr2 : ‖(((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I)) ^ 2 - (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖ ≤ 2 / (D : ℝ) := by
    have h := hround_gen (gmul r1 r1)
    dsimp only [r2, roundD] at h ⊢
    rw [hmul] at h
    simpa [sq] using h
  have hstep2 := chain_sq_step_F7046 (u := (Complex.exp wC) ^ 2)
    (v := (((r1.1 : ℂ) + (r1.2 : ℂ) * Complex.I)))
    (w := (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I)))
    (e := (201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) (r := 2 / (D : ℝ)) hu1 hv1 hr hstep1 hr2
  have hu2 : ‖((Complex.exp wC) ^ 2) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1
  have hv2 : ‖(((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 1000 := by
    have htri : ‖(((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖ ≤
        ‖((Complex.exp wC) ^ 2) ^ 2‖ + ‖((Complex.exp wC) ^ 2) ^ 2 - (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖ := by
      have hs : (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I)) = ((Complex.exp wC) ^ 2) ^ 2 -
          (((Complex.exp wC) ^ 2) ^ 2 - (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))) := by ring
      calc ‖(((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖
          = ‖((Complex.exp wC) ^ 2) ^ 2 - (((Complex.exp wC) ^ 2) ^ 2 - (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I)))‖ := congrArg (fun z => ‖z‖) hs
        _ ≤ ‖((Complex.exp wC) ^ 2) ^ 2‖ + ‖((Complex.exp wC) ^ 2) ^ 2 - (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I))‖ := norm_sub_le _ _
    have hb : (201 / 100 : ℝ) * ((201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) + 2 / (D : ℝ) ≤ 1 / 1000 := by
      rw [hrval]; norm_num
    linarith [hstep2, hb]
  have hr3 : ‖(((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I)) ^ 2 - (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖ ≤ 2 / (D : ℝ) := by
    have h := hround_gen (gmul r2 r2)
    dsimp only [r3, roundD] at h ⊢
    rw [hmul] at h
    simpa [sq] using h
  have hstep3 := chain_sq_step_F7046 (u := ((Complex.exp wC) ^ 2) ^ 2)
    (v := (((r2.1 : ℂ) + (r2.2 : ℂ) * Complex.I)))
    (w := (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I)))
    (e := (201 / 100 : ℝ) * ((201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) + 2 / (D : ℝ)) (r := 2 / (D : ℝ)) hu2 hv2 hr hstep2 hr3
  have hu3 : ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu2
  have hv3 : ‖(((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 1000 := by
    have htri : ‖(((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖ ≤
        ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2‖ + ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2 - (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖ := by
      have hs : (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I)) = (((Complex.exp wC) ^ 2) ^ 2) ^ 2 -
          ((((Complex.exp wC) ^ 2) ^ 2) ^ 2 - (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))) := by ring
      calc ‖(((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖
          = ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2 - ((((Complex.exp wC) ^ 2) ^ 2) ^ 2 - (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I)))‖ := congrArg (fun z => ‖z‖) hs
        _ ≤ ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2‖ + ‖(((Complex.exp wC) ^ 2) ^ 2) ^ 2 - (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I))‖ := norm_sub_le _ _
    have hb : (201 / 100 : ℝ) * ((201 / 100 : ℝ) * ((201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) + 2 / (D : ℝ)) + 2 / (D : ℝ) ≤ 1 / 1000 := by
      rw [hrval]; norm_num
    linarith [hstep3, hb]
  have hr4 : ‖(((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I)) ^ 2 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I))‖ ≤ 2 / (D : ℝ) := by
    have h := hround_gen (gmul r3 r3)
    dsimp only [r4, roundD] at h ⊢
    rw [hmul] at h
    simpa [sq] using h
  have hstep4 := chain_sq_step_F7046 (u := (((Complex.exp wC) ^ 2) ^ 2) ^ 2)
    (v := (((r3.1 : ℂ) + (r3.2 : ℂ) * Complex.I)))
    (w := (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I)))
    (e := (201 / 100 : ℝ) * ((201 / 100 : ℝ) * ((201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) + 2 / (D : ℝ)) + 2 / (D : ℝ)) (r := 2 / (D : ℝ)) hu3 hv3 hr hstep3 hr4
  have hchain : ‖(Complex.exp wC) ^ 16 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I))‖ ≤ 1 / 20000 := by
    have heq : ((((Complex.exp wC) ^ 2) ^ 2) ^ 2) ^ 2 = (Complex.exp wC) ^ 16 := by ring
    have hb : (201 / 100 : ℝ) * ((201 / 100 : ℝ) * ((201 / 100 : ℝ) * ((201 / 100 : ℝ) * (1 / 1000000) + 2 / (D : ℝ)) + 2 / (D : ℝ)) + 2 / (D : ℝ)) + 2 / (D : ℝ) ≤ 1 / 20000 := by
      rw [hrval]; norm_num
    have h := hstep4
    rw [heq] at h
    linarith [h, hb]
  have hexp16 : Complex.exp (16 * wC) = (Complex.exp wC) ^ 16 := by
    simpa using Complex.exp_nat_mul wC 16
  have hexp16eq : Complex.exp (16 * wC) = Complex.exp ((-sQ) * (l : ℂ)) := by
    congr 1
    dsimp only [wC]
    field_simp
  have hcp : (n : ℂ) ^ (-sQ) = Complex.exp ((-sQ) * (Real.log n : ℂ)) := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Complex.cpow_def_of_ne_zero hnC]
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast n, Complex.ofReal_log (by exact_mod_cast (show 0 ≤ n by omega))]
    rw [hlog]
    congr 1
    ring
  have hδ : ‖(-sQ) * (Real.log n : ℂ) - (-sQ) * (l : ℂ)‖ ≤ (5 / 2) * (1 / 100000) := by
    have hl_c : ((l : ℚ) : ℂ) = ((l : ℝ) : ℂ) := by push_cast; rfl
    rw [hl_c, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hSnormC hl (abs_nonneg _) (by norm_num)
  have hδ' : ‖(-sQ) * (Real.log n : ℂ) - (-sQ) * (l : ℂ)‖ < 1 := by
    have h := hδ; linarith [h]
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl ((-sQ) * (l : ℂ))
    ((-sQ) * (Real.log n : ℂ)) hδ'
  have hlogerr : ‖Complex.exp ((-sQ) * (l : ℂ)) - Complex.exp ((-sQ) * (Real.log n : ℂ))‖ ≤ 1 / 20000 := by
    have hexpnorm : ‖Complex.exp ((-sQ) * (l : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      have : ((-sQ) * (l : ℂ)).re = -((S.1 : ℝ) * (l : ℝ)) := hlr
      rw [this]
      have hσ : 0 ≤ (S.1 : ℝ) := by exact_mod_cast hσ0
      have h1 : 0 ≤ (S.1 : ℝ) * (l : ℝ) := mul_nonneg hσ hlR0
      linarith
    rw [norm_sub_rev]
    calc ‖Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))‖
        ≤ (1 + 1) * ‖Complex.exp ((-sQ) * (l : ℂ))‖ * ‖(-sQ) * (Real.log n : ℂ) - (-sQ) * (l : ℂ)‖ := hdiff
      _ ≤ 2 * 1 * ((5 / 2) * (1 / 100000)) := by gcongr <;> norm_num
      _ ≤ 1 / 20000 := by norm_num
  have hfin : ‖(n : ℂ) ^ (-sQ) - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000 := by
    have hsplit : (n : ℂ) ^ (-sQ) - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I)) =
        (Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))) +
        (Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16) +
        ((Complex.exp wC) ^ 16 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I))) := by
      rw [hcp]; ring
    rw [hsplit]
    have h1 : ‖Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))‖ ≤ 1 / 20000 := by
      rw [norm_sub_rev]; exact hlogerr
    have h2 : ‖Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16‖ ≤ 0 := by
      rw [← hexp16eq, hexp16, sub_self, norm_zero]
    calc ‖(Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))) +
          (Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16) +
          ((Complex.exp wC) ^ 16 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I)))‖
        ≤ ‖Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))‖ +
          ‖Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16‖ +
          ‖(Complex.exp wC) ^ 16 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I))‖ := by
          have h12 := norm_add_le
            (Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ)))
            (Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16)
          have h34 := norm_add_le
            ((Complex.exp ((-sQ) * (Real.log n : ℂ)) - Complex.exp ((-sQ) * (l : ℂ))) +
              (Complex.exp ((-sQ) * (l : ℂ)) - (Complex.exp wC) ^ 16))
            ((Complex.exp wC) ^ 16 - (((r4.1 : ℂ) + (r4.2 : ℂ) * Complex.I)))
          linarith [h12, h34]
      _ ≤ 1 / 10000 := by linarith [h1, h2, hchain]
  exact hfin


private lemma em4_single_int_F7046 {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
    {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 13 : ℝ)) : UnitAddCircle) s =
      ((a : ℂ) ^ (-s) +
        (((13 + a : ℕ) : ℂ)) ^ (-s) *
          ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
            (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
          ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
  have hα0 : 0 < (a : ℝ) / 13 := by positivity
  have hα1 : (a : ℝ) / 13 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have h : (a : ℝ) ≤ 12 := by exact_mod_cast ha12
    linarith
  have hEM := hurwitzZeta_EM4_eq_F7046 (α := (a : ℝ) / 13) hα0 hα1 hs h1 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
    Nat.cast_one, Complex.ofReal_one] at hEM
  rw [hEM]
  set M : ℕ := 13 + a with hMdef
  have hMpos : 0 < M := by omega
  have h13C : (13 : ℂ) ≠ 0 := by norm_num
  have hMC : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : (1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ) = ((M : ℕ) : ℂ) / 13 := by
    rw [hMdef]; push_cast; field_simp
  have haC : ((((a : ℝ) / 13 : ℝ)) : ℂ) = ((a : ℕ) : ℂ) / 13 := by
    push_cast; ring
  have hratio1 : (13 : ℂ) ^ (-s) / (13 : ℂ) ^ (1 - s) = 1 / 13 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (1 - s) = (-1 : ℂ) := by push_cast; ring
    rw [he, Complex.cpow_neg_one]
    ring
  have hratio2 : (13 : ℂ) ^ (-s) / (13 : ℂ) ^ (-s - 1) = 13 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (-s - 1) = (1 : ℂ) := by ring
    rw [he, Complex.cpow_one]
  have hratio3 : (13 : ℂ) ^ (-s) / (13 : ℂ) ^ (-s - 3) = 2197 := by
    rw [← Complex.cpow_sub _ _ h13C]
    have he : -s - (-s - 3) = (3 : ℂ) := by ring
    rw [he, Complex.cpow_ofNat]
    norm_num
  have hM1 : ((M : ℕ) : ℂ) ^ (-s - 1) = ((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) := by
    simpa only [Nat.cast_ofNat] using
      LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_neg_sub_one_nat_z4q7 M hMpos s
  have hM3 : ((M : ℕ) : ℂ) ^ (-s - 3) = ((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) ^ 3 := by
    rw [show (-s - 3 : ℂ) = (-s) - 3 by ring, Complex.cpow_sub _ _ hMC, Complex.cpow_ofNat]
  have hA : (13 : ℂ) ^ (-s) * ((((a : ℝ) / 13 : ℝ)) : ℂ) ^ (-s) = ((a : ℕ) : ℂ) ^ (-s) := by
    rw [haC]
    have h := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_mul_div_base_nat_z4q7 13 a
      (by norm_num) (by omega) s
    simpa only [Nat.cast_ofNat] using h
  have hB : (13 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1)) =
      ((M : ℕ) : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 13) * (s - 1)⁻¹) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 13 M
      (by norm_num) hMpos (1 - s)
    have hdiv' : ((((M : ℕ) : ℂ) / 13) ^ (1 - s)) = ((M : ℕ) : ℂ) ^ (1 - s) / (13 : ℂ) ^ (1 - s) := by
      simpa only [Nat.cast_ofNat] using hdiv
    have h1s := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_one_sub_nat_z4q7 M hMpos s
    calc
      (13 : ℂ) ^ (-s) * (((((M : ℕ) : ℂ) / 13) ^ (1 - s)) / (s - 1))
          = ((13 : ℂ) ^ (-s) / (13 : ℂ) ^ (1 - s)) * ((M : ℕ) : ℂ) ^ (1 - s) / (s - 1) := by
            rw [hdiv']; ring
      _ = (1 / 13) * (((M : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) / (s - 1) := by
            rw [hratio1, h1s]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 13) * (s - 1)⁻¹) := by
            field_simp [hMC]
  have hC : (13 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s)) / 2) =
      ((M : ℕ) : ℂ) ^ (-s) / 2 := by
    rw [hbase]
    have h := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_mul_div_base_nat_z4q7 13 M
      (by norm_num) hMpos s
    have h' : (13 : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 13) ^ (-s)) = ((M : ℕ) : ℂ) ^ (-s) := by
      simpa only [Nat.cast_ofNat] using h
    calc
      (13 : ℂ) ^ (-s) * (((((M : ℕ) : ℂ) / 13) ^ (-s)) / 2)
          = ((13 : ℂ) ^ (-s) * ((((M : ℕ) : ℂ) / 13) ^ (-s))) / 2 := by ring
      _ = ((M : ℕ) : ℂ) ^ (-s) / 2 := by rw [h']
  have hD : (13 : ℂ) ^ (-s) * (s * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 1)) / 12)) =
      ((M : ℕ) : ℂ) ^ (-s) * ((13 : ℂ) * s / (12 * ((M : ℕ) : ℂ))) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 13 M
      (by norm_num) hMpos (-s - 1)
    have hdiv' : ((((M : ℕ) : ℂ) / 13) ^ (-s - 1)) = ((M : ℕ) : ℂ) ^ (-s - 1) / (13 : ℂ) ^ (-s - 1) := by
      simpa only [Nat.cast_ofNat] using hdiv
    calc
      (13 : ℂ) ^ (-s) * (s * (((((M : ℕ) : ℂ) / 13) ^ (-s - 1)) / 12))
          = (s / 12) * (((13 : ℂ) ^ (-s) / (13 : ℂ) ^ (-s - 1)) * ((M : ℕ) : ℂ) ^ (-s - 1)) := by
            rw [hdiv']; ring
      _ = (s / 12) * (13 * (((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ))) := by
            rw [hratio2, hM1]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((13 : ℂ) * s / (12 * ((M : ℕ) : ℂ))) := by
            field_simp [hMC]
  have hE : (13 : ℂ) ^ (-s) *
      (s * (s + 1) * (s + 2) / 720 * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 3)))) =
      ((M : ℕ) : ℂ) ^ (-s) * ((2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)) := by
    rw [hbase]
    have hdiv := LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.cpow_div_nat_z4q7 13 M
      (by norm_num) hMpos (-s - 3)
    have hdiv' : ((((M : ℕ) : ℂ) / 13) ^ (-s - 3)) = ((M : ℕ) : ℂ) ^ (-s - 3) / (13 : ℂ) ^ (-s - 3) := by
      simpa only [Nat.cast_ofNat] using hdiv
    calc
      (13 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) / 720 * (((((M : ℕ) : ℂ) / 13) ^ (-s - 3))))
          = (s * (s + 1) * (s + 2) / 720) *
              (((13 : ℂ) ^ (-s) / (13 : ℂ) ^ (-s - 3)) * ((M : ℕ) : ℂ) ^ (-s - 3)) := by
            rw [hdiv']; ring
      _ = (s * (s + 1) * (s + 2) / 720) * (2197 * (((M : ℕ) : ℂ) ^ (-s) / ((M : ℕ) : ℂ) ^ 3)) := by
            rw [hratio3, hM3]
      _ = ((M : ℕ) : ℂ) ^ (-s) * ((2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)) := by
            field_simp [hMC]
  have hI : (13 : ℂ) ^ (-s) *
      ∫ u in Ioi (1 + (a : ℝ) / 13),
        ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
          (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) =
      (13 : ℂ) ^ (-s) *
      ∫ u in Ioi (1 + (a : ℝ) / 13),
        ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
          (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := rfl
  have hconv : (13 : ℂ) ^ (-s) *
      (((((a : ℝ) / 13 : ℝ)) : ℂ) ^ (-s) +
        (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1) +
        (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s)) / 2 +
        s * (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 1)) / 12 -
        s * (s + 1) * (s + 2) / 720 *
          (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 3)) -
        s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ∫ u in Ioi (1 + (a : ℝ) / 13),
            ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
      ((a : ℂ) ^ (-s) +
        ((M : ℕ) : ℂ) ^ (-s) *
          ((((M : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * s / (12 * ((M : ℕ) : ℂ)) -
            (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
          ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
    have hsplit : (13 : ℂ) ^ (-s) *
        (((((a : ℝ) / 13 : ℝ)) : ℂ) ^ (-s) +
          (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1) +
          (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s)) / 2 +
          s * (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 1)) / 12 -
          s * (s + 1) * (s + 2) / 720 *
            (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 3)) -
          s * (s + 1) * (s + 2) * (s + 3) / 24 *
            ∫ u in Ioi (1 + (a : ℝ) / 13),
              ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
        (13 : ℂ) ^ (-s) * (((((a : ℝ) / 13 : ℝ)) : ℂ) ^ (-s)) +
        (13 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (1 - s)) / (s - 1)) +
        (13 : ℂ) ^ (-s) * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s)) / 2) +
        (13 : ℂ) ^ (-s) * (s * ((((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 1)) / 12)) -
        (13 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) / 720 *
          (((1 : ℂ) + ((((a : ℝ) / 13 : ℝ)) : ℂ)) ^ (-s - 3))) -
        (13 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ∫ u in Ioi (1 + (a : ℝ) / 13),
            ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
      ring
    rw [hsplit, hA, hB, hC, hD, hE]
    ring
  exact hconv



private lemma b4fract_norm_le_F7046 (x : ℝ) :
    ‖((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
      (Int.fract x) ^ 2 - 1 / 30 : ℝ) : ℂ))‖ ≤ 1 / 30 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [Complex.norm_real, Real.norm_eq_abs]
  set y := Int.fract x with hy
  have hsq : 0 ≤ y * (1 - y) := by nlinarith
  have hle : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hsqle : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by
    have h := sq_le_sq' (by linarith : -(1/4:ℝ) ≤ y*(1-y)) hle
    nlinarith
  have hexpr : y ^ 4 - 2 * y ^ 3 + y ^ 2 = (y * (1 - y)) ^ 2 := by ring
  rw [abs_le]
  constructor <;> nlinarith

private lemma b4fract_continuous_F7046 (α : ℝ) :
    Continuous (fun u : ℝ => ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ))) := by
  have hBr : Continuous fun x : ℝ => ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
      (Int.fract x) ^ 2 - 1 / 30) :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  exact Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))

private lemma em4_integral_norm_le_F7046 {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
    {s : ℂ} (hs : -3 < s.re) :
    ‖∫ u in Ioi (1 + (a : ℝ) / 13),
      ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
        (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖ ≤
    (1 / 30) * (1 + (a : ℝ) / 13) ^ (-s.re - 3) / (s.re + 3) := by
  set α : ℝ := (a : ℝ) / 13 with hαdef
  set c : ℝ := 1 + α with hcdef
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hc : 0 < c := by dsimp [c]; linarith
  have hexp : -s.re - 4 < -1 := by linarith
  set f : ℝ → ℂ := (fun u => ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) with hf
  set g : ℝ → ℝ := fun u => (1 / 30) * u ^ (-s.re - 4) with hg
  have hdomInt : IntegrableOn g (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt hexp hc).const_mul _
  have hval : ∫ u in Ioi c, g u = (1 / 30) * c ^ (-s.re - 3) / (s.re + 3) := by
    rw [hg]; rw [integral_const_mul]
    rw [integral_Ioi_rpow_of_lt hexp hc]
    have e : -s.re - 4 + 1 = -s.re - 3 := by ring
    rw [e]
    have hne : s.re + 3 ≠ 0 := by linarith
    have hne2 : -s.re - 3 ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi c)) := by
    have hcontB := b4fract_continuous_F7046 α
    have hcontOn : ContinuousOn (fun u : ℝ => ‖f u‖) (Ioi c) := by
      intro u hu
      rw [mem_Ioi] at hu
      apply ContinuousAt.continuousWithinAt
      have hu0 : (u : ℝ) ≠ 0 := by linarith
      have hcne : (-s - 4 : ℂ) ≠ 0 := by
        intro hz; have hre := congrArg Complex.re hz; simp at hre; linarith
      have h2 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-s - 4)) u :=
        (hasDerivAt_ofReal_cpow_const hu0 hcne).continuousAt
      exact (hcontB.continuousAt.mul h2).norm
    exact hcontOn.aestronglyMeasurable measurableSet_Ioi
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi c)), ‖f u‖ ≤ g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hupos : 0 < u := lt_trans hc hu
    have hB := b4fract_norm_le_F7046 (u - α)
    simp only [hf, hg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hupos]
    have hpow_nonneg : 0 ≤ u ^ (-s.re - 4) := Real.rpow_nonneg hupos.le _
    have hB' : |(Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
        (Int.fract (u - α)) ^ 2 - 1 / 30| ≤ 1 / 30 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hB
    exact mul_le_mul_of_nonneg_right hB' hpow_nonneg
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi c) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  have hmain : ‖∫ u in Ioi c, f u‖ ≤ ∫ u in Ioi c, g u :=
    (MeasureTheory.norm_integral_le_integral_norm f).trans (integral_mono_ae hint hdomInt hle)
  simpa only [hcdef, hαdef] using hmain.trans (le_of_eq hval)

private lemma EM4_remainder_norm_le_F7046 (χ : DirichletCharacter ℂ 13)
    (hχ13 : χ ((13 : ℕ) : ZMod 13) = 0) {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    ‖s * (s + 1) * (s + 2) * (s + 3) / 24 *
      ((13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ∫ u in Ioi (1 + (a : ℝ) / 13),
          ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))‖ ≤
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) *
      (12 * ((1 / 30) / (s.re + 3))) := by
  set αsum : ℂ := ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
    ∫ u in Ioi (1 + (a : ℝ) / 13),
      ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
        (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))
  have hsum : ‖αsum‖ ≤ 12 * ((1 / 30) / (s.re + 3)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Finset.Icc 1 12, ‖χ ((a : ℕ) : ZMod 13) *
          ∫ u in Ioi (1 + (a : ℝ) / 13),
            ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
        ≤ ∑ _a ∈ Finset.Icc 1 12, ((1 / 30) / (s.re + 3)) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul]
          have hχn : ‖χ ((a : ℕ) : ZMod 13)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
          have hint := em4_integral_norm_le_F7046 ha1 ha12 hs
          have hc1 : 1 ≤ 1 + (a : ℝ) / 13 := by
            have hnn : (0:ℝ) ≤ (a:ℝ)/13 := by positivity
            linarith
          have hpowle : (1 + (a : ℝ) / 13) ^ (-s.re - 3) ≤ 1 := by
            have hnn : (0:ℝ) ≤ 1 + (a : ℝ) / 13 := by linarith
            have hExpNeg : -s.re - 3 ≤ 0 := by linarith
            -- base ≥1 -> rpow ≤1
            calc (1 + (a : ℝ) / 13) ^ (-s.re - 3) ≤ (1 + (a : ℝ) / 13) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hc1 hExpNeg
              _ = 1 := Real.rpow_zero _
          have h1' : ‖∫ u in Ioi (1 + (a : ℝ) / 13),
              ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
              ≤ (1 / 30) / (s.re + 3) := by
            have hden : 0 < s.re + 3 := by linarith
            have h := hint
            have h2 : (1 / 30) * (1 + (a : ℝ) / 13) ^ (-s.re - 3) / (s.re + 3)
                ≤ (1 / 30) / (s.re + 3) := by
              rw [div_le_div_iff₀ hden hden]
              nlinarith [hpowle, hden]
            linarith
          calc ‖χ ((a : ℕ) : ZMod 13)‖ * ‖∫ u in Ioi (1 + (a : ℝ) / 13),
              ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))‖
              ≤ 1 * ((1 / 30) / (s.re + 3)) :=
                mul_le_mul hχn h1' (norm_nonneg _) (by norm_num)
            _ = (1 / 30) / (s.re + 3) := by ring
        _ = ((12 : ℕ) : ℝ) * ((1 / 30) / (s.re + 3)) := by
          rw [Finset.sum_const, Nat.card_Icc]; norm_num
        _ = 12 * ((1 / 30) / (s.re + 3)) := by norm_num
  dsimp only [αsum] at hsum
  have h13norm : ‖(13 : ℂ) ^ (-s)‖ = (13 : ℝ) ^ (-s.re) := by
    have h13eq : (13 : ℂ) = ((13 : ℝ) : ℂ) := by norm_num
    rw [h13eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 13)]
    simp
  have hprod_norm : ‖s * (s + 1) * (s + 2) * (s + 3) / 24‖ =
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    norm_num
  have hleft : ‖s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((13 : ℂ) ^ (-s) * αsum)‖ =
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((13 : ℝ) ^ (-s.re) * ‖αsum‖) := by
    rw [norm_mul, hprod_norm, norm_mul, h13norm]
  rw [hleft]
  have h13pos : 0 ≤ (13 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have hpn : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum h13pos
  have h2 := mul_le_mul_of_nonneg_left h1 hpn
  calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((13 : ℝ) ^ (-s.re) * ‖αsum‖)
      ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
        ((13 : ℝ) ^ (-s.re) * (12 * ((1 / 30) / (s.re + 3)))) := by
          exact h2
    _ = _ := by ring


private lemma LFunction_EM4_decomp_F7046 (χ : DirichletCharacter ℂ 13)
    (hχ13 : χ ((13 : ℕ) : ZMod 13) = 0) {s : ℂ} (hs : -3 < s.re) (h1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s =
      (∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ((a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
          ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
            (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)))) -
      s * (s + 1) * (s + 2) * (s + 3) / 24 *
        ((13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
          ∫ u in Ioi (1 + (a : ℝ) / 13),
            ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) := by
  have hUr := LFunction_eq_sum_Icc_hurwitzZeta_F7046 χ s
  rw [hUr]
  simp only [Nat.cast_ofNat]
  have hIcc : Finset.Icc 1 13 = insert 13 (Finset.Icc 1 12) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
  simp only [hχ13, zero_mul, zero_add]
  have hstep : (13 : ℂ) ^ (-s) *
      (∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        hurwitzZeta ((((a : ℝ) / 13 : ℝ)) : UnitAddCircle) s) =
      ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ((13 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 13 : ℝ)) : UnitAddCircle) s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha; ring
  rw [hstep]
  have hsingle : ∀ a ∈ Finset.Icc 1 12,
      χ ((a : ℕ) : ZMod 13) *
        ((13 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 13 : ℝ)) : UnitAddCircle) s) =
      χ ((a : ℕ) : ZMod 13) *
        (((a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
          ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
            (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) -
        s * (s + 1) * (s + 2) * (s + 3) / 24 *
          ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
            ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
              (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
    rw [em4_single_int_F7046 ha1 ha12 hs h1]
  calc ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ((13 : ℂ) ^ (-s) * hurwitzZeta ((((a : ℝ) / 13 : ℝ)) : UnitAddCircle) s)
      = ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
          (((a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
            ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
              (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
              (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) -
          s * (s + 1) * (s + 2) * (s + 3) / 24 *
            ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
              ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) :=
        Finset.sum_congr rfl hsingle
    _ = _ := by
        have hsplit : ∀ a ∈ Finset.Icc 1 12,
            χ ((a : ℕ) : ZMod 13) *
              (((a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
                ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
                  (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
                  (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) -
              s * (s + 1) * (s + 2) * (s + 3) / 24 *
                ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
                  ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                    (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) =
            χ ((a : ℕ) : ZMod 13) *
              ((a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
                ((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
                  (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
                  (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) -
            (s * (s + 1) * (s + 2) * (s + 3) / 24) *
              (χ ((a : ℕ) : ZMod 13) *
                ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
                  ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                    (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))) := by
          intro a ha; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        congr 1
        have hfac : ∑ a ∈ Finset.Icc 1 12,
            χ ((a : ℕ) : ZMod 13) *
              ((13 : ℂ) ^ (-s) * ∫ u in Ioi (1 + (a : ℝ) / 13),
                ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                  (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4))) =
            (13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
              ∫ u in Ioi (1 + (a : ℝ) / 13),
                ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
                  (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro a ha; ring
        rw [← Finset.mul_sum, hfac]


private lemma sqrt_three_bounds_x7m4 :
    (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 ∧
      Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma root12_error_x7m4 :
    ‖Complex.exp (2 * Real.pi * Complex.I / 12) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I)‖ ≤ 1 / 10000000 := by
  have he : (2 * (Real.pi : ℂ) * Complex.I / 12) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hroot : Complex.exp (2 * Real.pi * Complex.I / 12) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  rw [hroot]
  have hsub : (((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I) =
      ((((Real.sqrt 3 / 2 - (173205080 / 200000000 : ℝ)) : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hS := sqrt_three_bounds_x7m4
  rw [abs_le]
  constructor <;> nlinarith

private lemma norm_pow_sub_pow_le_bound_x7m4 (z w : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ‖z‖ ≤ 1 + δ) (hw : ‖w‖ ≤ 1 + δ) :
    ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z ^ (n + 1) - w ^ (n + 1) = (z ^ n - w ^ n) * z + w ^ n * (z - w) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have hwn : ‖w ^ n‖ ≤ (1 + δ) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw n
    have hzn : ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := ih
    have h1δ : 0 ≤ 1 + δ := by linarith
    have hpow_nonneg : 0 ≤ (1 + δ) ^ n := pow_nonneg h1δ n
    have hmul1 : ‖(z ^ n - w ^ n) * z‖ ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) := by
      rw [norm_mul]
      exact mul_le_mul hzn hz (norm_nonneg z) (by positivity)
    have hmul2 : ‖w ^ n * (z - w)‖ ≤ (1 + δ) ^ n * ‖z - w‖ := by
      rw [norm_mul]
      exact mul_le_mul hwn le_rfl (norm_nonneg (z - w)) (by positivity)
    calc ‖(z ^ n - w ^ n) * z‖ + ‖w ^ n * (z - w)‖
        ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) +
            ((1 + δ) ^ n) * ‖z - w‖ := add_le_add hmul1 hmul2
      _ ≤ (n + 1 : ℕ) * (1 + δ) ^ (n + 1) * ‖z - w‖ := by
          rw [pow_succ]
          push_cast
          have hA : 0 ≤ (1 + δ) ^ n * ‖z - w‖ := by positivity
          nlinarith [mul_nonneg hδ hA]



private lemma pow_mod_order_x7m4 {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (m : ℕ) :
    z ^ m = z ^ (m % n) := by
  have hdm : m = m % n + n * (m / n) := (Nat.mod_add_div m n).symm
  conv_lhs => rw [hdm]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

private lemma thirteen_units_powers_x7m4 (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

private lemma seventeen_units_powers_x7m4 (a : ZMod 17) (ha : a ≠ 0) :
    ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 17, a ≠ 0 → ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by decide
  exact h a ha

private lemma thirteen_primitive_ne_one_x7m4 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

private lemma seventeen_primitive_ne_one_x7m4 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 17 := hχ
  omega

private lemma thirteen_primitive_gen_ne_one_x7m4 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_x7m4 χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_x7m4 (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

private lemma seventeen_primitive_gen_ne_one_x7m4 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ 3 ≠ 1 := by
  have : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply seventeen_primitive_ne_one_x7m4 χ hχ
  ext a
  obtain ⟨j, hj⟩ := seventeen_units_powers_x7m4 (a : ZMod 17) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (3 : ZMod 17) from
      ⟨⟨3, 6, by decide, by decide⟩, rfl⟩)]

private lemma thirteen_primitive_gen_exp_x7m4 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 11 ∧
      χ (2 : ZMod 13) = (Complex.exp (2 * Real.pi * Complex.I / 12)) ^ k := by
  have hroot : (χ (2 : ZMod 13)) ^ 12 = 1 := by
    rw [← map_pow, show (2 : ZMod 13) ^ 12 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_gen_ne_one_x7m4 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

private lemma seventeen_primitive_gen_exp_x7m4 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      χ (3 : ZMod 17) = (Complex.exp (2 * Real.pi * Complex.I / 16)) ^ k := by
  have hroot : (χ (3 : ZMod 17)) ^ 16 = 1 := by
    rw [← map_pow, show (3 : ZMod 17) ^ 16 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 16 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact seventeen_primitive_gen_ne_one_x7m4 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

private lemma thirteen_chi_value_x7m4 (χ : DirichletCharacter ℂ 13)
    (z : ℂ) (k : ℕ) (hk : χ (2 : ZMod 13) = z ^ k) (hzord : z ^ 12 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
      | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | _ => 6
    χ ((a : ℕ) : ZMod 13) = z ^ ((k * e a) % 12) := by
  intro e
  have hp : (2 : ZMod 13) ^ (e a) = ((a : ℕ) : ZMod 13) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_x7m4 hzord]

private lemma seventeen_chi_value_x7m4 (χ : DirichletCharacter ℂ 17)
    (z : ℂ) (k : ℕ) (hk : χ (3 : ZMod 17) = z ^ k) (hzord : z ^ 16 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha16 : a ≤ 16) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 14 | 3 => 1 | 4 => 12 | 5 => 5 | 6 => 15
      | 7 => 11 | 8 => 10 | 9 => 2 | 10 => 3 | 11 => 7 | 12 => 13
      | 13 => 4 | 14 => 9 | 15 => 6 | _ => 8
    χ ((a : ℕ) : ZMod 17) = z ^ ((k * e a) % 16) := by
  intro e
  have hp : (3 : ZMod 17) ^ (e a) = ((a : ℕ) : ZMod 17) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_x7m4 hzord]

private lemma chi_pow_box_error_x7m4 {z w : ℂ} {n : ℕ} (hn : n ≤ 16)
    (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 + 1 / 100000)
    (hδ : ‖z - w‖ ≤ 1 / 10000000) :
    ‖z ^ n - w ^ n‖ ≤ 1 / 500000 := by
  have h := norm_pow_sub_pow_le_bound_x7m4 z w n (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    (by rw [hz]; norm_num) hw
  have hprod : (n : ℝ) * (1 + 1 / 100000) ^ n * ‖z - w‖ ≤
      (16 : ℝ) * (1 + 1 / 100000) ^ 16 * (1 / 10000000) := by
    have hnR : (n : ℝ) ≤ 16 := by exact_mod_cast hn
    have hpow_le : (1 + 1 / 100000 : ℝ) ^ n ≤ (1 + 1 / 100000) ^ 16 := by
      exact pow_le_pow_right₀ (by norm_num) hn
    have hb1 : (0 : ℝ) ≤ (1 + 1 / 100000 : ℝ) ^ 16 := by positivity
    have h1 : (n : ℝ) * (1 + 1 / 100000) ^ n ≤
        (16 : ℝ) * (1 + 1 / 100000) ^ 16 := by
      exact mul_le_mul hnR hpow_le (by positivity) (by positivity)
    exact mul_le_mul h1 hδ (norm_nonneg _) (by positivity)
  refine h.trans ?_
  refine hprod.trans ?_
  norm_num

private lemma sqrt_two_bounds_x7m4 :
    (707106781 / 500000000 : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ (1414213563 / 1000000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma sqrt_two_add_bounds_x7m4 :
    (369551813 / 200000000 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) ∧
      Real.sqrt (2 + Real.sqrt 2) ≤ (923879533 / 500000000 : ℝ) := by
  have h2 := sqrt_two_bounds_x7m4
  constructor
  · have hpos : (0:ℝ) ≤ 2 + Real.sqrt 2 := by linarith [h2.1]
    apply (Real.le_sqrt (by norm_num) hpos).2
    have hsqrt2_low : (14142135623 / 10000000000 : ℝ) ≤ Real.sqrt 2 := by
      have hR2 : (14142135623 / 10000000000 : ℝ) ^ 2 ≤ 2 := by norm_num
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg 2, hsq, hR2]
    have hc2 : (369551813 / 200000000 : ℝ) ^ 2 ≤ 2 + (14142135623 / 10000000000 : ℝ) := by norm_num
    linarith [hsqrt2_low, hc2]
  · have hc2 : 2 + (1414213563 / 1000000000 : ℝ) ≤ (923879533 / 500000000 : ℝ) ^ 2 := by norm_num
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 923879533 / 500000000)).2
    nlinarith [h2.2, hc2]

private lemma cos_pi_div_sixteen_bounds_x7m4 :
    (1532477 / 1562500 : ℝ) ≤ Real.cos (π / 16) ∧
      Real.cos (π / 16) ≤ (980785281 / 1000000000 : ℝ) := by
  rw [Real.cos_pi_div_sixteen]
  have h2p := sqrt_two_add_bounds_x7m4
  have hTlo : (3847759065 / 1000000000 : ℝ) ≤ 2 + Real.sqrt (2 + Real.sqrt 2) := by
    have h : (369551813 / 200000000 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := h2p.1
    norm_num at h ⊢; linarith
  have hThi : 2 + Real.sqrt (2 + Real.sqrt 2) ≤ (3847759066 / 1000000000 : ℝ) := by
    have h : Real.sqrt (2 + Real.sqrt 2) ≤ (923879533 / 500000000 : ℝ) := h2p.2
    norm_num at h ⊢; linarith
  have hpos : (0:ℝ) ≤ 2 + Real.sqrt (2 + Real.sqrt 2) := by positivity
  have hsq := Real.sq_sqrt hpos
  have hrootnn : 0 ≤ Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 2)) := Real.sqrt_nonneg _
  constructor
  · have hsqlo : (3064954 / 1562500 : ℝ)^2 ≤ 2 + Real.sqrt (2 + Real.sqrt 2) := by
      norm_num at hTlo ⊢
      linarith
    have hnon : 0 ≤ (3064954 / 1562500 : ℝ) := by norm_num
    have hlhs : (1532477 / 1562500 : ℝ) = (3064954 / 1562500 : ℝ) / 2 := by norm_num
    rw [hlhs, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hsqlo, hsq, hnon, hrootnn]
  · have hsqhi : 2 + Real.sqrt (2 + Real.sqrt 2) ≤ (1961570562 / 1000000000 : ℝ)^2 := by
      norm_num at hThi ⊢
      linarith
    have hnon : 0 ≤ (1961570562 / 1000000000 : ℝ) := by norm_num
    have hlhs : (980785281 / 1000000000 : ℝ) = (1961570562 / 1000000000 : ℝ) / 2 := by norm_num
    rw [hlhs, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hsqhi, hsq, hnon, hrootnn]

private lemma sin_pi_div_sixteen_bounds_x7m4 :
    (195090321 / 1000000000 : ℝ) ≤ Real.sin (π / 16) ∧
      Real.sin (π / 16) ≤ (195090323 / 1000000000 : ℝ) := by
  rw [Real.sin_pi_div_sixteen]
  have h2p := sqrt_two_add_bounds_x7m4
  have hTlo : (152240934 / 1000000000 : ℝ) ≤ 2 - Real.sqrt (2 + Real.sqrt 2) := by
    have h : Real.sqrt (2 + Real.sqrt 2) ≤ (923879533 / 500000000 : ℝ) := h2p.2
    norm_num at h ⊢; linarith
  have hThi : 2 - Real.sqrt (2 + Real.sqrt 2) ≤ (152240935 / 1000000000 : ℝ) := by
    have h : (369551813 / 200000000 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := h2p.1
    norm_num at h ⊢; linarith
  have hpos : (0:ℝ) ≤ 2 - Real.sqrt (2 + Real.sqrt 2) := by linarith [h2p.2]
  have hsq := Real.sq_sqrt hpos
  have hrootnn : 0 ≤ Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) := Real.sqrt_nonneg _
  constructor
  · have hsqlo : (390180642 / 1000000000 : ℝ)^2 ≤ 2 - Real.sqrt (2 + Real.sqrt 2) := by
      norm_num at hTlo ⊢
      linarith
    have hnon : 0 ≤ (390180642 / 1000000000 : ℝ) := by norm_num
    have hlhs : (195090321 / 1000000000 : ℝ) = (390180642 / 1000000000 : ℝ) / 2 := by norm_num
    rw [hlhs, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hsqlo, hsq, hnon, hrootnn]
  · have hsqhi : 2 - Real.sqrt (2 + Real.sqrt 2) ≤ (390180646 / 1000000000 : ℝ)^2 := by
      norm_num at hThi ⊢
      linarith
    have hnon : 0 ≤ (390180646 / 1000000000 : ℝ) := by norm_num
    have hlhs : (195090323 / 1000000000 : ℝ) = (390180646 / 1000000000 : ℝ) / 2 := by norm_num
    rw [hlhs, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hsqhi, hsq, hnon, hrootnn]

private lemma rootBox32_error_x7m4 :
    ‖Complex.exp ((((Real.pi / 16 : ℝ) : ℂ)) * Complex.I) -
      ((((4113712 : ℚ) / 4194304 : ℚ) : ℂ) + (((818268 : ℚ) / 4194304 : ℚ) : ℂ) * Complex.I)‖ ≤
      1 / 5000000 := by
  have hζ : Complex.exp ((((Real.pi / 16 : ℝ) : ℂ)) * Complex.I) =
      (((Real.cos (Real.pi / 16) : ℝ) : ℂ) + ((Real.sin (Real.pi / 16) : ℝ) : ℂ) * Complex.I) := by
    have := Complex.exp_ofReal_mul_I (Real.pi / 16)
    simpa using this
  rw [hζ]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : ((((Real.cos (Real.pi / 16) : ℝ) : ℂ) + ((Real.sin (Real.pi / 16) : ℝ) : ℂ) * Complex.I) -
      ((((4113712 : ℚ) / 4194304 : ℚ) : ℂ) + (((818268 : ℚ) / 4194304 : ℚ) : ℂ) * Complex.I)).re =
      Real.cos (Real.pi / 16) - (4113712 / 4194304 : ℝ) := by
    simp [Complex.sub_re]
  have him : ((((Real.cos (Real.pi / 16) : ℝ) : ℂ) + ((Real.sin (Real.pi / 16) : ℝ) : ℂ) * Complex.I) -
      ((((4113712 : ℚ) / 4194304 : ℚ) : ℂ) + (((818268 : ℚ) / 4194304 : ℚ) : ℂ) * Complex.I)).im =
      Real.sin (Real.pi / 16) - (818268 / 4194304 : ℝ) := by
    simp [Complex.sub_im]
  rw [hre, him]
  have hc := cos_pi_div_sixteen_bounds_x7m4
  have hs := sin_pi_div_sixteen_bounds_x7m4
  have h1 : |Real.cos (Real.pi / 16) - (4113712 / 4194304 : ℝ)| ≤ 1 / 10000000 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [hc.1, hc.2]
  have h2 : |Real.sin (Real.pi / 16) - (818268 / 4194304 : ℝ)| ≤ 1 / 10000000 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [hs.1, hs.2]
  linarith

private lemma norm_ge_of_rat_sq_x7m4 (z : ℚ × ℚ) {L : ℚ} (hL : 0 ≤ L)
    (h : L ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) :
    (L : ℝ) ≤ ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ := by
  have hsq := TC_norm_sq_z4q7 z
  have hLr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h2 : ((L:ℝ))^2 ≤ ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))]

private lemma norm_le_of_rat_sq_x7m4 (z : ℚ × ℚ) {U : ℚ} (hU : 0 ≤ U)
    (h : z.1 ^ 2 + z.2 ^ 2 ≤ U ^ 2) :
    ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ (U : ℝ) := by
  have hsq := TC_norm_sq_z4q7 z
  have hUr : (0:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU
  have h2 : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 ≤ ((U:ℝ))^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))]

private lemma q_log_lower_13_x7m4 : (248 / 100 : ℝ) ≤ Real.log 13 := by
  have hlog12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * (2 ^ 2) := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog12ge : (248 / 100 : ℝ) ≤ Real.log 12 := by
    nlinarith [Real.log_three_gt_d9, Real.log_two_gt_d9]
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 13)
  linarith

private lemma three_le_rpow_13_49_100_x7m4 : (3 : ℝ) ≤ (13 : ℝ) ^ (49 / 100 : ℝ) := by
  have hlogq := q_log_lower_13_x7m4
  have hlog3 : Real.log 3 ≤ (49 / 100) * Real.log 13 := by
    have hu : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 13)).2 hlog3

private lemma two_le_rpow_13_three_tenths_x7m4 : (2 : ℝ) ≤ (13 : ℝ) ^ (3 / 10 : ℝ) := by
  have hlogq := q_log_lower_13_x7m4
  have hlog2 : Real.log 2 ≤ (3 / 10) * Real.log 13 := by
    have hu : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 13)).2 hlog2

private lemma rpow_neg_le_third_13_x7m4 {σ : ℝ} (hσ : 49 / 100 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 / 3 := by
  have hbase : (3 : ℝ) ≤ (13 : ℝ) ^ σ :=
    three_le_rpow_13_49_100_x7m4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ)
  have hposσ : 0 < (13 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 3)).2 hbase
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13) σ, one_div]
  simpa using hinv

private lemma rpow_neg_le_half_13_x7m4 {σ : ℝ} (hσ : 3 / 10 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hbase : (2 : ℝ) ≤ (13 : ℝ) ^ σ :=
    two_le_rpow_13_three_tenths_x7m4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ)
  have hposσ : 0 < (13 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 2)).2 hbase
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13) σ, one_div]
  simpa using hinv

private lemma rpow_neg_le_one_13_x7m4 {σ : ℝ} (hσ : 0 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

private lemma rpow_13_one_tenth_le_three_halves_x7m4 :
    (13 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 / 2 := by
  have hpow : ((13 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = (13 : ℝ) ^ 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) ≤ ((3 / 2 : ℝ)) ^ (10 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (10 : ℕ) ≠ 0)).1 hle

private lemma rpow_13_53_100_le_four_x7m4 :
    (13 : ℝ) ^ (53 / 100 : ℝ) ≤ 4 := by
  have hpow : ((13 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) = (13 : ℝ) ^ (53 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) ≤ (4 : ℝ) ^ (100 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (100 : ℕ) ≠ 0)).1 hle

private lemma rpow_neg_le_three_halves_13_x7m4 {σ : ℝ} (hσ : -1 / 10 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 3 / 2 := by
  have h : -σ ≤ 1 / 10 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_one_tenth_le_three_halves_x7m4

private lemma rpow_neg_le_four_13_x7m4 {σ : ℝ} (hσ : -53 / 100 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 4 := by
  have h : -σ ≤ 53 / 100 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_53_100_le_four_x7m4

private lemma rpow_13_one_quarter_le_nineteen_tenths_x7m4 :
    (13 : ℝ) ^ (1 / 4 : ℝ) ≤ 19 / 10 := by
  have hpow : ((13 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (13 : ℝ) ^ 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((19 / 10 : ℝ)) ^ (4 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (4 : ℕ) ≠ 0)).1 hle

private lemma rpow_neg_le_nineteen_tenths_13_x7m4 {σ : ℝ} (hσ : -1 / 4 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 19 / 10 := by
  have h : -σ ≤ 1 / 4 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_one_quarter_le_nineteen_tenths_x7m4

private lemma circleMap_neg_conj_x7m4 (c : ℂ) (R θ : ℝ) :
    circleMap c R (-θ) =
      (starRingEnd ℂ) (circleMap c R θ) + ((2 * c.im : ℝ) : ℂ) * Complex.I := by
  have hconjarg : (starRingEnd ℂ) (((θ : ℝ) : ℂ) * Complex.I) =
      (((-θ : ℝ) : ℂ)) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hconjexp : (starRingEnd ℂ) (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((-θ : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_conj, hconjarg]
  simp only [circleMap]
  simp only [map_add, map_mul, Complex.conj_ofReal, hconjexp]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

private lemma cpow_shift_x7m4 (n : ℕ) (hn : 1 ≤ n) (S : ℂ) (sh : ℤ)
    (hsh : sh = -1 ∨ sh = 0 ∨ sh = 1) :
    (n : ℂ) ^ (-S) =
      (if sh = 1 then (n : ℂ)⁻¹ else if sh = -1 then (n : ℂ) else 1) *
        (n : ℂ) ^ (-(S - ((sh : ℤ) : ℂ))) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rcases hsh with h | h | h
  · subst h
    have hif : (if (-1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (-1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ) := by norm_num
    rw [hif]
    have h1 : -S = (1 : ℂ) + (-(S - ((-1 : ℤ) : ℂ))) := by push_cast <;> ring
    rw [h1, Complex.cpow_add _ _ hnC, Complex.cpow_one]
  · subst h
    have hif : (if (0 : ℤ) = 1 then (n : ℂ)⁻¹ else if (0 : ℤ) = -1 then (n : ℂ) else 1) = (1 : ℂ) := by norm_num
    rw [hif]
    have h1 : -S = (0 : ℂ) + (-(S - ((0 : ℤ) : ℂ))) := by push_cast <;> ring
    rw [h1, Complex.cpow_add _ _ hnC, Complex.cpow_zero, one_mul]
  · subst h
    have hif : (if (1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ)⁻¹ := by norm_num
    rw [hif]
    have h1 : -S = (-1 : ℂ) + (-(S - ((1 : ℤ) : ℂ))) := by push_cast <;> ring
    rw [h1, Complex.cpow_add _ _ hnC, Complex.cpow_neg_one]

private lemma norm_cpow_diff_bounded_x7m4 {b : ℕ} (hb : 1 ≤ b) {z w : ℂ} {δ lb W : ℝ}
    (hδ0 : 0 ≤ δ) (hlb0 : 0 ≤ lb) (hδ : ‖z - w‖ ≤ δ)
    (hlog : Real.log (b : ℝ) ≤ lb) (hδlb : δ * lb ≤ 1)
    (hW0 : 0 ≤ W) (hw : ‖(b : ℂ) ^ (-w)‖ ≤ W) :
    ‖(b : ℂ) ^ (-z) - (b : ℂ) ^ (-w)‖ ≤ W * (δ * lb * (1 + δ * lb)) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbase : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; rfl
  set u : ℂ := -((z - w) * ((Real.log (b : ℝ) : ℂ))) with hudef
  have huz : (b : ℂ) ^ (-(z - w)) = Complex.exp u := by
    rw [Complex.cpow_def_of_ne_zero hbC]
    have hlogC : Complex.log (b : ℂ) = (Real.log (b : ℝ) : ℂ) := by
      rw [hbase, Complex.ofReal_log hb0.le]
    rw [hlogC]
    congr 1
    dsimp [u]; ring
  have hunorm : ‖u‖ ≤ δ * lb := by
    dsimp [u]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlog0 : 0 ≤ Real.log (b : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    rw [abs_of_nonneg hlog0]
    exact mul_le_mul hδ hlog hlog0 hδ0
  have hu1 : ‖u‖ ≤ 1 := hunorm.trans (by linarith [hδlb])
  have hdiff : (b : ℂ) ^ (-z) - (b : ℂ) ^ (-w) = (b : ℂ) ^ (-w) * (Complex.exp u - 1) := by
    have hexp : (b : ℂ) ^ (-z) = (b : ℂ) ^ (-w) * (b : ℂ) ^ (-(z - w)) := by
      rw [show -z = (-w) + (-(z - w)) by ring, Complex.cpow_add _ _ hbC]
    rw [hexp, huz]; ring
  rw [hdiff, norm_mul]
  have hexpbd : ‖Complex.exp u - 1‖ ≤ ‖u‖ + ‖u‖ ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le hu1
    have hsplit : Complex.exp u - 1 = (Complex.exp u - 1 - u) + u := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hu2 : ‖u‖ + ‖u‖ ^ 2 ≤ δ * lb + (δ * lb) ^ 2 := by
    have := hunorm
    have hnn := norm_nonneg u
    nlinarith [sq_nonneg (‖u‖ - δ * lb)]
  calc ‖(b : ℂ) ^ (-w)‖ * ‖Complex.exp u - 1‖
      ≤ W * (δ * lb + (δ * lb) ^ 2) :=
        mul_le_mul hw (hexpbd.trans hu2) (norm_nonneg _) hW0
    _ = W * (δ * lb * (1 + δ * lb)) := by ring

private lemma R_uniform_bounds_x7m4 (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
    (z w : ℂ) (δ d Z : ℝ) (hδ0 : 0 ≤ δ) (hδ01 : δ ≤ 1 / 100) (hd : 0 < d)
    (hδ : ‖z - w‖ ≤ δ) (hdw : d ≤ ‖w - 1‖) (hdz : d ≤ ‖z - 1‖)
    (hZ : ‖w‖ ≤ Z) (hZ0 : 0 ≤ Z) :
    let M : ℕ := 13 + a
    let R : ℂ → ℂ := fun s =>
      (((M : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * s / (12 * ((M : ℕ) : ℂ)) -
        (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * ((M : ℕ) : ℂ) ^ 3)
    ‖R w‖ ≤ ((25 : ℝ) / 13) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800 ∧
      ‖R z - R w‖ ≤ δ * (((25 : ℝ) / 13) / d ^ 2 + 1 / 12 +
        (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
  intro M R
  have hM14 : (14 : ℝ) ≤ (M : ℝ) := by dsimp [M]; exact_mod_cast (show 14 ≤ 13 + a by omega)
  have hM25 : (M : ℝ) ≤ 25 := by dsimp [M]; exact_mod_cast (show 13 + a ≤ 25 by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMC : ((M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set A : ℂ := ((M : ℕ) : ℂ) / 13 with hAdef
  set Bc : ℂ := (13 : ℂ) / (12 * ((M : ℕ) : ℂ)) with hBcdef
  set Cc : ℂ := (2197 : ℂ) / (720 * ((M : ℕ) : ℂ) ^ 3) with hCcdef
  have hA_norm : ‖A‖ ≤ (25 : ℝ) / 13 := by
    rw [hAdef, norm_div]
    have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h13, hMnorm, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hB_norm : ‖Bc‖ ≤ (1 : ℝ) / 12 := by
    rw [hBcdef, norm_div, norm_mul]
    have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h13, h12, hMnorm]
    have hpos : (0 : ℝ) < 12 * (M : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  have hC_norm : ‖Cc‖ ≤ (1 : ℝ) / 800 := by
    rw [hCcdef, norm_div, norm_mul, norm_pow]
    have h2197 : ‖(2197 : ℂ)‖ = 2197 := by norm_num
    have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
    have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by
      rw [show ((M : ℕ) : ℂ) = (((M : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h2197, h720, hMnorm]
    have hM3 : (14 : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hM14 3
    have hpos : (0 : ℝ) < 720 * (M : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    norm_num at hM3 ⊢
    nlinarith [pow_nonneg hMpos.le 3]
  -- helper bounds
  have hw1 : 0 < ‖w - 1‖ := lt_of_lt_of_le hd hdw
  have hz1 : 0 < ‖z - 1‖ := lt_of_lt_of_le hd hdz
  have hwinv : ‖(w - 1)⁻¹‖ ≤ 1 / d := by
    rw [norm_inv, one_div]
    exact (inv_le_inv₀ hw1 hd).2 hdw
  have hzinv : ‖(z - 1)⁻¹‖ ≤ 1 / d := by
    rw [norm_inv, one_div]
    exact (inv_le_inv₀ hz1 hd).2 hdz
  have hPw : ‖w * (w + 1) * (w + 2)‖ ≤ Z * (Z + 1) * (Z + 2) := by
    have h0 : ‖w + 1‖ ≤ Z + 1 := by
      calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ Z + 1 := by rw [norm_one]; linarith
    have h2 : ‖w + 2‖ ≤ Z + 2 := by
      calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ Z + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    calc ‖w * (w + 1) * (w + 2)‖ = ‖w‖ * ‖w + 1‖ * ‖w + 2‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Z * (Z + 1) * (Z + 2) := by
          have h1nn : 0 ≤ Z * (Z + 1) := mul_nonneg hZ0 (by linarith)
          have h2nn : 0 ≤ Z + 2 := by linarith
          exact mul_le_mul (mul_le_mul hZ h0 (norm_nonneg _) hZ0) h2 (norm_nonneg _) h1nn
  have hRw : ‖R w‖ ≤ ((25 : ℝ) / 13) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800 := by
    have hRwdef : R w = A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2)) := by
      dsimp only [R, A, Bc, Cc]; ring
    rw [hRwdef]
    have h1 : ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2))‖ ≤
        ‖A * (w - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖Bc * w‖ + ‖Cc * (w * (w + 1) * (w + 2))‖ := by
      calc ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w - Cc * (w * (w + 1) * (w + 2))‖
          ≤ ‖A * (w - 1)⁻¹ + 1 / 2 + Bc * w‖ + ‖Cc * (w * (w + 1) * (w + 2))‖ := norm_sub_le _ _
        _ ≤ (‖A * (w - 1)⁻¹ + 1 / 2‖ + ‖Bc * w‖) + ‖Cc * (w * (w + 1) * (w + 2))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖A * (w - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖Bc * w‖) +
            ‖Cc * (w * (w + 1) * (w + 2))‖ := by
            gcongr; exact norm_add_le _ _
    have hAterm : ‖A * (w - 1)⁻¹‖ ≤ ((25 : ℝ) / 13) / d := by
      rw [norm_mul]
      calc ‖A‖ * ‖(w - 1)⁻¹‖ ≤ ((25 : ℝ) / 13) * (1 / d) :=
            mul_le_mul hA_norm hwinv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 25/13)
        _ = ((25 : ℝ) / 13) / d := by rw [one_div, div_eq_mul_inv, div_eq_mul_inv]
    have hBterm : ‖Bc * w‖ ≤ (1 / 12) * Z := by
      rw [norm_mul]
      exact mul_le_mul hB_norm hZ (norm_nonneg _) (by norm_num)
    have hCterm : ‖Cc * (w * (w + 1) * (w + 2))‖ ≤ Z * (Z + 1) * (Z + 2) / 800 := by
      rw [norm_mul]
      have h := mul_le_mul hC_norm hPw (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/800)
      have heq : (1/800:ℝ) * (Z * (Z + 1) * (Z + 2)) = Z * (Z + 1) * (Z + 2) / 800 := by ring
      rwa [heq] at h
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith [h1, hAterm, hBterm, hCterm, hhalf]
  have hwz : ‖z‖ ≤ Z + 1 / 100 := by
    calc ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
          have hs : z = w + (z - w) := by ring
          calc ‖z‖ = ‖w + (z - w)‖ := by rw [← hs]
            _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ Z + δ := add_le_add hZ hδ
      _ ≤ Z + 1 / 100 := by linarith
  have hRzw : ‖R z - R w‖ ≤ δ * (((25 : ℝ) / 13) / d ^ 2 + 1 / 12 +
        (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
    have hRdiff : R z - R w =
        A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w) -
          Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)) := by
      dsimp only [R, A, Bc, Cc]
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hz1; simp at hz1)
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hw1; simp at hw1)
      field_simp [hz1', hw1']
      ring
    rw [hRdiff]
    have hinvbound : ‖A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))‖ ≤
        ((25 : ℝ) / 13) * (δ * (1 / d) * (1 / d)) := by
      rw [norm_mul, norm_mul, norm_mul]
      have hnorm1 : ‖(w - z)‖ ≤ δ := by rw [norm_sub_rev]; exact hδ
      have hprod : ‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖ ≤ (1 / d) * (1 / d) :=
        mul_le_mul hzinv hwinv (norm_nonneg _) (by positivity)
      calc ‖A‖ * (‖w - z‖ * (‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖))
          ≤ ((25 : ℝ) / 13) * (δ * ((1 / d) * (1 / d))) := by
            have hδnn : 0 ≤ δ := hδ0
            have hprod' : ‖w - z‖ * (‖(z - 1)⁻¹‖ * ‖(w - 1)⁻¹‖) ≤
                δ * ((1 / d) * (1 / d)) := by
              exact mul_le_mul hnorm1 hprod (by positivity) hδ0
            exact mul_le_mul hA_norm hprod' (by positivity) (by norm_num)
        _ = ((25 : ℝ) / 13) * (δ * (1 / d) * (1 / d)) := by ring
    have hBbound : ‖Bc * (z - w)‖ ≤ (1 / 12) * δ := by
      rw [norm_mul]
      exact mul_le_mul hB_norm hδ (norm_nonneg _) (by norm_num)
    have hpoly : ‖z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2‖ ≤
        (Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2 := by
      have hz2 : ‖z ^ 2‖ ≤ (Z + 1 / 100) ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwz 2
      have hzw : ‖z * w‖ ≤ (Z + 1 / 100) * Z := by
        rw [norm_mul]; exact mul_le_mul hwz hZ (norm_nonneg _) (by linarith)
      have hw2 : ‖w ^ 2‖ ≤ Z ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hZ 2
      have hsum : ‖z + w‖ ≤ (Z + 1 / 100) + Z := by
        calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
          _ ≤ (Z + 1 / 100) + Z := add_le_add hwz hZ
      have h3 : ‖(3 : ℂ) * (z + w)‖ ≤ 3 * ((Z + 1 / 100) + Z) := by
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      calc ‖z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2‖
          ≤ ‖z ^ 2 + z * w + w ^ 2‖ + ‖(3 : ℂ) * (z + w)‖ + ‖(2 : ℂ)‖ := by
            have h1 := norm_add_le (z ^ 2 + z * w + w ^ 2 + 3 * (z + w)) (2 : ℂ)
            have h0 := norm_add_le (z ^ 2 + z * w + w ^ 2) ((3 : ℂ) * (z + w))
            have h00 := norm_add_le (z ^ 2 + z * w) (w ^ 2)
            have h01 := norm_add_le (z ^ 2) (z * w)
            linarith
        _ ≤ ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2) +
            3 * ((Z + 1 / 100) + Z) + 2 := by
            have hsum23 : ‖z ^ 2 + z * w + w ^ 2‖ ≤
                (Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 := by
              have h00 := norm_add_le (z ^ 2 + z * w) (w ^ 2)
              have h01 := norm_add_le (z ^ 2) (z * w)
              linarith
            rw [h2]; linarith
    have hCbound : ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ ≤
        (1 / 800) * (δ * ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2)) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul hC_norm (mul_le_mul hδ hpoly (norm_nonneg _) hδ0)
        (by positivity) (by norm_num)
    have htri : ‖R z - R w‖ ≤
        ‖A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))‖ + ‖Bc * (z - w)‖ +
          ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ := by
      -- Rz - Rw = first + second - third
      have hrew : R z - R w =
          A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w) +
            (-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)))) := by
        rw [hRdiff]; ring
      rw [hrew]
      have h1 := norm_add_le (A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹)) + Bc * (z - w))
        (-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))))
      have h2 := norm_add_le (A * ((w - z) * ((z - 1)⁻¹ * (w - 1)⁻¹))) (Bc * (z - w))
      have hneg : ‖-(Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2)))‖ =
          ‖Cc * ((z - w) * (z ^ 2 + z * w + w ^ 2 + 3 * (z + w) + 2))‖ := norm_neg _
      linarith
    have hcoef : ((25 : ℝ) / 13) * (δ * (1 / d) * (1 / d)) + (1 / 12) * δ +
        (1 / 800) * (δ * ((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
          3 * ((Z + 1 / 100) + Z) + 2)) =
        δ * (((25 : ℝ) / 13) / d ^ 2 + 1 / 12 +
          (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
            3 * ((Z + 1 / 100) + Z) + 2) / 800)) := by
      field_simp
    rw [hRdiff] at htri
    linarith [htri, hinvbound, hBbound, hCbound, hcoef]
  exact ⟨hRw, hRzw⟩

private lemma G_diff_sum_bound_x7m4 (χ : DirichletCharacter ℂ 13)
    (z w : ℂ) (δ d Z Rmax Rdiffc : ℝ) (wtA wtM lA lM : ℕ → ℝ)
    (hδ0 : 0 ≤ δ) (hδ01 : δ ≤ 1 / 100) (hd : 0 < d)
    (hδ : ‖z - w‖ ≤ δ) (hdz : d ≤ ‖z - 1‖) (hdw : d ≤ ‖w - 1‖) (hZ : ‖w‖ ≤ Z)
    (hwtA : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → ‖(a : ℂ) ^ (-w)‖ ≤ wtA a)
    (hlA : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log (a : ℝ) ≤ lA a)
    (hlA0 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → 0 ≤ lA a)
    (hlA3 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → lA a ≤ 3)
    (hwtM : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → ‖(((13 + a : ℕ) : ℂ)) ^ (-w)‖ ≤ wtM a)
    (hlM : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log ((13 + a : ℕ) : ℝ) ≤ lM a)
    (hlM0 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → 0 ≤ lM a)
    (hlM4 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → lM a ≤ 4)
    (hRw : ∀ a ∈ Finset.Icc 1 12,
      ‖((((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
        (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))‖ ≤ Rmax)
    (hRzw : ∀ a ∈ Finset.Icc 1 12,
      ‖(((((13 + a : ℕ) : ℂ) / 13) * (z - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * z / (12 * (((13 + a : ℕ) : ℂ))) -
        (2197 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)) -
      ((((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
        (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)))‖ ≤ δ * Rdiffc)
    (hRmax0 : 0 ≤ Rmax) (hRdiff0 : 0 ≤ Rdiffc) :
    let T : ℕ → ℂ → ℂ := fun a s =>
      (a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
        (((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)))
    ‖∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * (T a z - T a w)‖ ≤
      ∑ a ∈ Finset.Icc 1 12,
        (wtA a * (δ * lA a * (1 + δ * lA a))
         + (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc)
         + wtM a * (δ * Rdiffc)) := by
  intro T
  have hchi : ∀ a ∈ Finset.Icc 1 12, ‖χ ((a : ℕ) : ZMod 13)‖ ≤ 1 :=
    fun a _ => DirichletCharacter.norm_le_one χ _
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro a ha
  rw [norm_mul]
  have hha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
  have hMpos : 1 ≤ 13 + a := by omega
  have hδA : δ * lA a ≤ 1 := by
    have := hlA0 a ha; have := hlA3 a ha
    nlinarith [hδ01]
  have hδM : δ * lM a ≤ 1 := by
    have := hlM0 a ha; have := hlM4 a ha
    nlinarith [hδ01]
  have hsimple' : ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)‖ ≤
      wtA a * (δ * lA a * (1 + δ * lA a)) :=
    norm_cpow_diff_bounded_x7m4 (b := a) (z := z) (w := w) (W := wtA a)
      hha1 hδ0 (hlA0 a ha) hδ (hlA a ha) hδA ((norm_nonneg _).trans (hwtA a ha)) (hwtA a ha)
  have hpdiff' : ‖(((13 + a : ℕ) : ℂ)) ^ (-z) - (((13 + a : ℕ) : ℂ)) ^ (-w)‖ ≤
      wtM a * (δ * lM a * (1 + δ * lM a)) :=
    norm_cpow_diff_bounded_x7m4 (b := 13 + a) (z := z) (w := w) (W := wtM a)
      hMpos hδ0 (hlM0 a ha) hδ (hlM a ha) hδM ((norm_nonneg _).trans (hwtM a ha)) (hwtM a ha)
  have hRw_a := hRw a ha
  have hRzw_a := hRzw a ha
  -- decompose T a z - T a w
  let M : ℂ := ((13 + a : ℕ) : ℂ)
  let Rz : ℂ := (((13 + a : ℕ) : ℂ) / 13) * (z - 1)⁻¹ + 1 / 2 +
      (13 : ℂ) * z / (12 * (((13 + a : ℕ) : ℂ))) -
      (2197 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)
  let Rw : ℂ := (((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
      (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
      (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)
  have hTdiff : T a z - T a w =
      ((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw) := by
    dsimp only [T, M, Rz, Rw]; ring
  rw [hTdiff]
  have hRz : ‖Rz‖ ≤ Rmax + δ * Rdiffc := by
    have h := hRw a ha
    have hsplit : Rz = Rw + (Rz - Rw) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      have hRwz : Rw = ((((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)) := by
        dsimp only [Rw]
      have hRzw1 : ‖Rz - Rw‖ ≤ δ * Rdiffc := by
        have h := hRzw a ha
        have heq : Rz - Rw = (((((13 + a : ℕ) : ℂ) / 13) * (z - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * z / (12 * (((13 + a : ℕ) : ℂ))) -
            (2197 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)) -
          ((((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
            (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
            (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) := by
          dsimp only [Rz, Rw]
        rw [heq]; exact h
      rw [hRwz]
      linarith [h, hRzw1])
  have htri : ‖((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw)‖ ≤
      ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)‖ +
        ‖((M ^ (-z) - M ^ (-w)) * Rz)‖ + ‖M ^ (-w) * (Rz - Rw)‖ := by
    have h1 := norm_add_le
      (((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w)) + (M ^ (-z) - M ^ (-w)) * Rz)
      (M ^ (-w) * (Rz - Rw))
    have h2 := norm_add_le
      ((a : ℂ) ^ (-z) - (a : ℂ) ^ (-w))
      ((M ^ (-z) - M ^ (-w)) * Rz)
    linarith
  have hmult1 : ‖(M ^ (-z) - M ^ (-w)) * Rz‖ ≤
      (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc) := by
    rw [norm_mul]
    have hpd : ‖M ^ (-z) - M ^ (-w)‖ ≤ wtM a * (δ * lM a * (1 + δ * lM a)) := by
      have h := hpdiff'
      have heqM : M ^ (-z) - M ^ (-w) =
          ((((13 + a : ℕ) : ℂ)) ^ (-z) - (((13 + a : ℕ) : ℂ)) ^ (-w)) := by
        dsimp only [M]
      rw [heqM]; exact h
    have hRmax0' : 0 ≤ Rmax + δ * Rdiffc := add_nonneg hRmax0 (mul_nonneg hδ0 hRdiff0)
    have hwt0 : 0 ≤ wtM a * (δ * lM a * (1 + δ * lM a)) := by
      have hwtM0 : 0 ≤ wtM a := (norm_nonneg _).trans (hwtM a ha)
      have hlm0 := hlM0 a ha
      have hδlm0 : 0 ≤ δ * lM a := mul_nonneg hδ0 hlm0
      have h1m : 0 ≤ 1 + δ * lM a := by linarith
      exact mul_nonneg hwtM0 (mul_nonneg hδlm0 h1m)
    exact mul_le_mul hpd hRz (norm_nonneg _) hwt0
  have hmult2 : ‖M ^ (-w) * (Rz - Rw)‖ ≤ wtM a * (δ * Rdiffc) := by
    rw [norm_mul]
    have hwt : ‖M ^ (-w)‖ ≤ wtM a := by
      have h := hwtM a ha
      have heqM : M ^ (-w) = ((((13 + a : ℕ) : ℂ)) ^ (-w)) := by dsimp only [M]
      rw [heqM]; exact h
    have hRzw1 : ‖Rz - Rw‖ ≤ δ * Rdiffc := by
      have h := hRzw a ha
      have heq : Rz - Rw = (((((13 + a : ℕ) : ℂ) / 13) * (z - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * z / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * z * (z + 1) * (z + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)) -
        ((((13 + a : ℕ) : ℂ) / 13) * (w - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * w / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * w * (w + 1) * (w + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3))) := by
        dsimp only [Rz, Rw]
      rw [heq]; exact h
    exact mul_le_mul hwt hRzw1 (norm_nonneg _) ((norm_nonneg _).trans (hwtM a ha))
  -- use χ norm
  have hbound : ‖(a : ℂ) ^ (-z) - (a : ℂ) ^ (-w) +
        (M ^ (-z) - M ^ (-w)) * Rz + M ^ (-w) * (Rz - Rw)‖ ≤
      wtA a * (δ * lA a * (1 + δ * lA a))
   + (wtM a * (δ * lM a * (1 + δ * lM a))) * (Rmax + δ * Rdiffc)
   + wtM a * (δ * Rdiffc) :=
    htri.trans (by linarith [hsimple', hmult1, hmult2])
  exact (mul_le_mul (hchi a ha) hbound (norm_nonneg _) zero_le_one).trans
    (le_of_eq (by ring))

private lemma rpow_12_three_fifths_le_five_x7m4 : (12 : ℝ) ^ (3 / 5 : ℝ) ≤ 5 := by
  have hpow : ((12 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) = (12 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hle : ((12 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (5 : ℝ) ^ (5 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (5 : ℕ) ≠ 0)).1 hle

private lemma rpow_25_three_fifths_le_seven_x7m4 : (25 : ℝ) ^ (3 / 5 : ℝ) ≤ 7 := by
  have hpow : ((25 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) = (25 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 25)]
    norm_num
  have hle : ((25 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (7 : ℝ) ^ (5 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (5 : ℕ) ≠ 0)).1 hle


























set_option maxHeartbeats 8000000 in
private theorem grid_bound_13_x7m4 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (ρ₀ : ℂ) (hLρ : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hdρ : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (kk : ℤ) (hkk : |kk| ≤ 16) :
    ‖DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * kk / 16))‖ ≤ 49 / 20 := by
  -- basic constants and rational pair operations
  let tQ : ℚ := 88396 / 100000
  let cQ : ℚ × ℚ := (1 / 2, tQ)
  let cC : ℂ := ⟨(1 / 2 : ℝ), (88396 / 100000 : ℝ)⟩
  let Rrad : ℝ := 101 / 100
  let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
  let gadd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2)
  let gsub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2)
  let gscale : ℚ → ℚ × ℚ → ℚ × ℚ := fun r z => (r * z.1, r * z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z m => Nat.rec (1, 0) (fun _ acc => gmul z acc) m
  let ginv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
  let DQ : ℚ := 16777216
  let roundD : ℚ × ℚ → ℚ × ℚ := fun z => ((⌊DQ * z.1⌋ : ℚ) / DQ, (⌊DQ * z.2⌋ : ℚ) / DQ)
  let ltab : ℕ → ℚ := fun n => match n with
      | 1 => ((0 : ℚ) / 131072)
      | 2 => ((90852 : ℚ) / 131072)
      | 3 => ((143997 : ℚ) / 131072)
      | 4 => ((181704 : ℚ) / 131072)
      | 5 => ((210952 : ℚ) / 131072)
      | 6 => ((234849 : ℚ) / 131072)
      | 7 => ((255054 : ℚ) / 131072)
      | 8 => ((272557 : ℚ) / 131072)
      | 9 => ((287995 : ℚ) / 131072)
      | 10 => ((301804 : ℚ) / 131072)
      | 11 => ((314297 : ℚ) / 131072)
      | 12 => ((325702 : ℚ) / 131072)
      | 13 => ((336193 : ℚ) / 131072)
      | 14 => ((345907 : ℚ) / 131072)
      | 15 => ((354950 : ℚ) / 131072)
      | 16 => ((363409 : ℚ) / 131072)
      | 17 => ((371355 : ℚ) / 131072)
      | 18 => ((378847 : ℚ) / 131072)
      | 19 => ((385934 : ℚ) / 131072)
      | 20 => ((392657 : ℚ) / 131072)
      | 21 => ((399052 : ℚ) / 131072)
      | 22 => ((405149 : ℚ) / 131072)
      | 23 => ((410975 : ℚ) / 131072)
      | 24 => ((416554 : ℚ) / 131072)
      | 25 => ((421904 : ℚ) / 131072)
      | 26 => ((427045 : ℚ) / 131072)
      | 27 => ((431992 : ℚ) / 131072)
      | 28 => ((436759 : ℚ) / 131072)
      | 29 => ((441358 : ℚ) / 131072)
      | 30 => ((445802 : ℚ) / 131072)
      | 31 => ((450100 : ℚ) / 131072)
      | 32 => ((454261 : ℚ) / 131072)
      | 33 => ((458294 : ℚ) / 131072)
      | 34 => ((462207 : ℚ) / 131072)
      | 35 => ((466007 : ℚ) / 131072)
      | 36 => ((469699 : ℚ) / 131072)
      | 37 => ((473290 : ℚ) / 131072)
      | 38 => ((476786 : ℚ) / 131072)
      | 39 => ((480190 : ℚ) / 131072)
      | 40 => ((483509 : ℚ) / 131072)
      | 41 => ((486745 : ℚ) / 131072)
      | 42 => ((489904 : ℚ) / 131072)
      | 43 => ((492988 : ℚ) / 131072)
      | 44 => ((496001 : ℚ) / 131072)
      | 45 => ((498947 : ℚ) / 131072)
      | 46 => ((501828 : ℚ) / 131072)
      | 47 => ((504647 : ℚ) / 131072)
      | 48 => ((507406 : ℚ) / 131072)
      | 49 => ((510109 : ℚ) / 131072)
      | 50 => ((512757 : ℚ) / 131072)
      | 51 => ((515352 : ℚ) / 131072)
      | _ => 0
  let TC : ℚ × ℚ → ℂ := fun z => ((z.1 : ℚ) : ℂ) + ((z.2 : ℚ) : ℂ) * Complex.I
  let cbox : ℚ × ℚ → ℕ → ℚ × ℚ := fun S n =>
    let wQ := gscale (-(1 / 16)) (gmul S (ltab n, 0))
    let P := (Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow wQ j))
    let r1 := roundD (gmul P P)
    let r2 := roundD (gmul r1 r1)
    let r3 := roundD (gmul r2 r2)
    roundD (gmul r3 r3)
  -- log bounds for ltab
  have hlogtab_gen : ∀ n : ℕ, 2 ≤ n → n ≤ 51 →
      |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n hn2 hn51
    have hg := logC_bound_tight_z4q7 n hn2 (by omega)
    let glog : ℚ := ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0)) n
    have hg' : |Real.log n - (glog : ℝ)| ≤ 1 / 10000000 := by simpa only [glog] using hg
    have hclose_q : |glog - ltab n| ≤ (9 / 1000000 : ℚ) := by
      dsimp only [glog, ltab]
      interval_cases n <;> decide +kernel
    have hclose : |(glog : ℝ) - (ltab n : ℝ)| ≤ 9 / 1000000 := by
      have hR : ((|glog - ltab n| : ℚ) : ℝ) ≤ (((9 / 1000000 : ℚ)) : ℝ) := by exact_mod_cast hclose_q
      rw [Rat.cast_abs] at hR
      norm_num at hR
      exact hR
    have hsum := abs_sub_le (Real.log n) (glog : ℝ) (ltab n : ℝ)
    have hstep : |Real.log n - (glog : ℝ)| + |(glog : ℝ) - (ltab n : ℝ)| ≤ 1 / 100000 :=
      (add_le_add hg' hclose).trans (by norm_num)
    exact hsum.trans hstep
  have hlogtab1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hlabs_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |ltab n| ≤ (4 : ℚ) := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlabs : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |(ltab n : ℝ)| ≤ 4 := by
    intro n h1 h51
    have hq := hlabs_q n h1 h51
    have hR : ((|ltab n| : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by exact_mod_cast hq
    rw [Rat.cast_abs] at hR
    simpa using hR
  have hlpos_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → (0 : ℚ) ≤ ltab n := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlpos : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → 0 ≤ (ltab n : ℝ) := by
    intro n h1 h51
    have hq := hlpos_q n h1 h51
    have hR : ((0 : ℚ) : ℝ) ≤ (ltab n : ℝ) := by exact_mod_cast hq
    simpa using hR
  have hlogtab : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n h1 h51
    rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Real.log_one]; norm_num [ltab]
    · exact hlogtab_gen n (by omega) h51
  -- cbox approximation
  have hcbox_err : ∀ (S : ℚ × ℚ) (n : ℕ), 1 ≤ n → n ≤ 51 →
      0 ≤ S.1 → S.1 ≤ 1 → -2 ≤ S.2 → S.2 ≤ 2 → S.1 ^ 2 + S.2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-(((S.1 : ℚ) : ℂ) + ((S.2 : ℚ) : ℂ) * Complex.I)) - TC (cbox S n)‖ ≤ 1 / 10000 := by
    intro S n hn1 hn51 hσ0 hσ1 ht0 ht1 hSnorm
    have hl0 : (0 : ℚ) ≤ ltab n := hlpos_q n hn1 hn51
    have hl4 : ltab n ≤ (4 : ℚ) := (abs_le.mp (hlabs_q n hn1 hn51)).2
    have h := cpow_box_error_F7046 n hn1 S (ltab n) hσ0 hσ1 ht0 ht1
      (hlogtab n hn1 hn51) hl0 hl4 hSnorm
    simpa only [cbox, TC, gmul, gscale, gpow, DQ, roundD] using h
  -- root of unity box and chi boxes
  let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
  let rootBox32 : ℚ × ℚ := (4113712 / 4194304, 818268 / 4194304)
  let nu : ℕ → ℕ := fun a => match a with
    | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
    | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | 12 => 6 | _ => 0
  let chiBox : ℕ → ℕ → ℚ × ℚ := fun m a => gpow rootBox ((m * nu a) % 12)
  have hroot_norm : ‖TC rootBox‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_x7m4 (z := rootBox) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox])
    have h' : ‖TC rootBox‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hroot_err : ‖Complex.exp (2 * Real.pi * Complex.I / 12) - TC rootBox‖ ≤
      1 / 10000000 := by
    have hroot := root12_error_x7m4
    have hr_eq : TC rootBox =
        ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) + (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [TC, rootBox] <;> norm_num
    rw [hr_eq]
    exact hroot
  have hchi_err : ∀ m a, 1 ≤ m → m ≤ 11 → 1 ≤ a → a ≤ 12 →
      ‖Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((m * nu a) % 12) -
        TC (chiBox m a)‖ ≤ 1 / 500000 := by
    intro m a hm1 hm11 ha1 ha12
    have hz : ‖Complex.exp (2 * Real.pi * Complex.I / 12)‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I / 12 = (((2 * Real.pi / 12 : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpow := chi_pow_box_error_x7m4 (z := Complex.exp (2 * Real.pi * Complex.I / 12))
      (w := TC rootBox) (n := (m * nu a) % 12) (by omega) hz hroot_norm hroot_err
    have hbox : TC (chiBox m a) = (TC rootBox) ^ ((m * nu a) % 12) := by
      dsimp only [chiBox]
      have h := pair_pow_toC_z4q7 rootBox ((m * nu a) % 12)
      simpa only [TC, gmul, gpow] using h
    simpa only [hbox] using hpow

  let ζ32 : ℂ := Complex.exp ((((Real.pi / 16 : ℝ) : ℂ)) * Complex.I)
  have hrootBox32_norm : ‖TC rootBox32‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_x7m4 (z := rootBox32) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox32])
    have h' : ‖TC rootBox32‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hrootBox32 : ‖ζ32 - TC rootBox32‖ ≤ 1 / 5000000 := by
    simpa only [ζ32, TC, rootBox32] using rootBox32_error_x7m4
  let Spos : ℕ → ℚ × ℚ := fun m => match m with
      | 0 => (((197919 : ℚ) / 131072), ((115862 : ℚ) / 131072))
      | 1 => (((195375 : ℚ) / 131072), ((141689 : ℚ) / 131072))
      | 2 => (((187842 : ℚ) / 131072), ((166523 : ℚ) / 131072))
      | 3 => (((175608 : ℚ) / 131072), ((189410 : ℚ) / 131072))
      | 4 => (((159145 : ℚ) / 131072), ((209471 : ℚ) / 131072))
      | 5 => (((139084 : ℚ) / 131072), ((225935 : ℚ) / 131072))
      | 6 => (((116197 : ℚ) / 131072), ((238168 : ℚ) / 131072))
      | 7 => (((91363 : ℚ) / 131072), ((245701 : ℚ) / 131072))
      | 8 => (((65536 : ℚ) / 131072), ((248245 : ℚ) / 131072))
      | 9 => (((39709 : ℚ) / 131072), ((245701 : ℚ) / 131072))
      | 10 => (((14875 : ℚ) / 131072), ((238168 : ℚ) / 131072))
      | 11 => (((-8012 : ℚ) / 131072), ((225935 : ℚ) / 131072))
      | 12 => (((-28073 : ℚ) / 131072), ((209471 : ℚ) / 131072))
      | 13 => (((-44536 : ℚ) / 131072), ((189410 : ℚ) / 131072))
      | 14 => (((-56770 : ℚ) / 131072), ((166523 : ℚ) / 131072))
      | 15 => (((-64303 : ℚ) / 131072), ((141689 : ℚ) / 131072))
      | 16 => (((-66847 : ℚ) / 131072), ((115862 : ℚ) / 131072))
      | _ => (0, 0)
  have hSpos_close : ∀ m : ℕ, m ≤ 16 →
      ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖ ≤ 1 / 50000 := by
    intro m hm
    have hcirc : circleMap cC Rrad (π * (m : ℝ) / 16) =
        cC + ((Rrad : ℝ) : ℂ) * (ζ32 ^ m) := by
      simp only [circleMap, ζ32]
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hz_norm : ‖ζ32‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hpow : ‖ζ32 ^ m - TC (gpow rootBox32 m)‖ ≤ 1 / 200000 := by
      have hbox : TC (gpow rootBox32 m) = (TC rootBox32) ^ m := by
        simpa only [TC, gmul, gpow] using pair_pow_toC_z4q7 rootBox32 m
      rw [hbox]
      have h := norm_pow_sub_pow_le_bound_x7m4 ζ32 (TC rootBox32) m
        (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        (by rw [hz_norm]; norm_num)
        hrootBox32_norm
      have hmR : (m : ℝ) ≤ 16 := by exact_mod_cast hm
      have hpowle : (1 + 1 / 100000 : ℝ) ^ m ≤ (1 + 1 / 100000) ^ 16 :=
        pow_le_pow_right₀ (by norm_num) hm
      have h1 : (m : ℝ) * (1 + 1 / 100000) ^ m ≤
          (16 : ℝ) * (1 + 1 / 100000) ^ 16 :=
        mul_le_mul hmR hpowle (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hrootBox32 (norm_nonneg _) (by positivity)
      refine h.trans ?_
      refine h2.trans ?_
      norm_num
    let dbox : ℚ × ℚ := (1 / 2 + (101 / 100) * (gpow rootBox32 m).1 - (Spos m).1,
      88396 / 100000 + (101 / 100) * (gpow rootBox32 m).2 - (Spos m).2)
    have hdiff_pair : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := by
      dsimp only [TC, dbox, cC, Rrad]
      apply Complex.ext <;> (simp; try push_cast; try ring)
    have hdiff_norm : ‖TC dbox‖ ≤ 1 / 100000 := by
      have h := TC_norm_le_gabs1_z4q7 (z := dbox)
      refine h.trans ?_
      have hrat : |dbox.1| + |dbox.2| ≤ (1 / 100000 : ℚ) := by
        dsimp only [dbox, Spos, gpow, gmul]
        interval_cases m <;> decide +kernel
      have hcast : (((|dbox.1| + |dbox.2| : ℚ) : ℝ)) ≤ 1 / 100000 := by
        have hq : ((|dbox.1| + |dbox.2| : ℚ) : ℝ) ≤ ((1 / 100000 : ℚ) : ℝ) := by
          exact_mod_cast hrat
        simpa using hq
      exact hcast
    have hnorm_pow : ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ ≤
        (101 / 100) * (1 / 200000) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hR : |Rrad| = 101 / 100 := by dsimp [Rrad]; norm_num
      rw [hR]
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hstep : circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m) =
        (((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))) + TC dbox := by
      rw [hcirc]
      have h' : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := hdiff_pair
      rw [h']
      ring
    calc ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖
        ≤ ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ + ‖TC dbox‖ := by
          rw [hstep]; exact norm_add_le _ _
      _ ≤ (101 / 100) * (1 / 200000) + 1 / 100000 := add_le_add hnorm_pow hdiff_norm
      _ ≤ 1 / 50000 := by norm_num
  let Sbox : ℤ → ℚ × ℚ := fun kk =>
    if 0 ≤ kk then Spos kk.toNat
    else let m := (-kk).toNat; ((Spos m).1, 2 * tQ - (Spos m).2)
  have hSbox_close : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := by
    intro kk hkk
    have hkL : -16 ≤ kk := (abs_le.mp hkk).1
    have hkU : kk ≤ 16 := (abs_le.mp hkk).2
    rcases lt_or_ge kk 0 with hneg | hnonneg
    · let m : ℕ := (-kk).toNat
      have hm_eq : (m : ℤ) = -kk := Int.toNat_of_nonneg (by omega)
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_eq : kk = -(m : ℤ) := by omega
      have hkm_real : (kk : ℝ) = -(m : ℝ) := by exact_mod_cast hk_eq
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (-(π * (m : ℝ) / 16)) := by
        congr 1; rw [hkm_real]; ring
      have hrel := circleMap_neg_conj_x7m4 cC Rrad (π * (m : ℝ) / 16)
      have hSboxk : TC (Sbox kk) = (starRingEnd ℂ) (TC (Spos m)) +
          ((2 * cC.im : ℝ) : ℂ) * Complex.I := by
        have hle0 : ¬ (0 ≤ kk) := by omega
        dsimp only [TC, Sbox]
        rw [if_neg hle0]
        have hm' : (-kk).toNat = m := rfl
        rw [hm']
        apply Complex.ext <;> (simp [cC, tQ, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]; try push_cast; try ring)
      have hsubeq :
          ((starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16)) +
              ((2 * cC.im : ℝ) : ℂ) * Complex.I) -
            ((starRingEnd ℂ) (TC (Spos m)) + ((2 * cC.im : ℝ) : ℂ) * Complex.I) =
          (starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)) := by
        simp only [map_sub]; ring
      rw [hcirc, hrel, hSboxk, hsubeq, Complex.norm_conj]
      exact hpos
    · let m : ℕ := kk.toNat
      have hm_eq : (m : ℤ) = kk := Int.toNat_of_nonneg hnonneg
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_real : (kk : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (π * (m : ℝ) / 16) := by
        congr 1; rw [hk_real]
      have hSboxk : Sbox kk = Spos m := by
        dsimp only [Sbox]
        rw [if_pos hnonneg]
      rw [hcirc, hSboxk]
      exact hpos
  let shiftI : ℤ → ℤ := fun kk => if kk ≤ 5 ∧ -5 ≤ kk then 1 else if kk ≤ 10 ∧ -10 ≤ kk then 0 else -1
  have hshift_val : ∀ kk : ℤ, shiftI kk = -1 ∨ shiftI kk = 0 ∨ shiftI kk = 1 := by
    intro kk
    dsimp only [shiftI]
    split_ifs <;> simp
  have hceq : cC = (⟨1 / 2, 88396 / 100000⟩ : ℂ) := by
    apply Complex.ext <;> (simp [cC, tQ]; try norm_num)
  have hTCcQ : TC cQ = cC := by
    apply Complex.ext <;> (simp [TC, cQ, cC, tQ]; try norm_num)
  let dQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((87 : ℚ) / 50)
      | -15 => ((41 : ℚ) / 25)
      | -14 => ((151 : ℚ) / 100)
      | -13 => ((137 : ℚ) / 100)
      | -12 => ((61 : ℚ) / 50)
      | -11 => ((53 : ℚ) / 50)
      | -10 => ((22 : ℚ) / 25)
      | -9 => ((7 : ℚ) / 10)
      | -8 => ((51 : ℚ) / 100)
      | -7 => ((8 : ℚ) / 25)
      | -6 => ((3 : ℚ) / 25)
      | -5 => ((7 : ℚ) / 100)
      | -4 => ((27 : ℚ) / 100)
      | -3 => ((23 : ℚ) / 50)
      | -2 => ((13 : ℚ) / 20)
      | -1 => ((21 : ℚ) / 25)
      | 0 => ((51 : ℚ) / 50)
      | 1 => ((59 : ℚ) / 50)
      | 2 => ((67 : ℚ) / 50)
      | 3 => ((37 : ℚ) / 25)
      | 4 => ((161 : ℚ) / 100)
      | 5 => ((43 : ℚ) / 25)
      | 6 => ((91 : ℚ) / 50)
      | 7 => ((189 : ℚ) / 100)
      | 8 => ((39 : ℚ) / 20)
      | 9 => ((199 : ℚ) / 100)
      | 10 => ((101 : ℚ) / 50)
      | 11 => ((101 : ℚ) / 50)
      | 12 => ((2 : ℚ))
      | 13 => ((197 : ℚ) / 100)
      | 14 => ((191 : ℚ) / 100)
      | 15 => ((46 : ℚ) / 25)
      | 16 => ((87 : ℚ) / 50)
      | _ => (0 : ℚ)
  let ZQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((103 : ℚ) / 100)
      | -15 => ((17 : ℚ) / 20)
      | -14 => ((33 : ℚ) / 50)
      | -13 => ((47 : ℚ) / 100)
      | -12 => ((7 : ℚ) / 25)
      | -11 => ((2 : ℚ) / 25)
      | -10 => ((13 : ℚ) / 100)
      | -9 => ((33 : ℚ) / 100)
      | -8 => ((13 : ℚ) / 25)
      | -7 => ((71 : ℚ) / 100)
      | -6 => ((89 : ℚ) / 100)
      | -5 => ((107 : ℚ) / 100)
      | -4 => ((123 : ℚ) / 100)
      | -3 => ((69 : ℚ) / 50)
      | -2 => ((38 : ℚ) / 25)
      | -1 => ((33 : ℚ) / 20)
      | 0 => ((7 : ℚ) / 4)
      | 1 => ((37 : ℚ) / 20)
      | 2 => ((48 : ℚ) / 25)
      | 3 => ((99 : ℚ) / 50)
      | 4 => ((201 : ℚ) / 100)
      | 5 => ((203 : ℚ) / 100)
      | 6 => ((203 : ℚ) / 100)
      | 7 => ((2 : ℚ))
      | 8 => ((49 : ℚ) / 25)
      | 9 => ((19 : ℚ) / 10)
      | 10 => ((183 : ℚ) / 100)
      | 11 => ((173 : ℚ) / 100)
      | 12 => ((81 : ℚ) / 50)
      | 13 => ((149 : ℚ) / 100)
      | 14 => ((27 : ℚ) / 20)
      | 15 => ((119 : ℚ) / 100)
      | 16 => ((103 : ℚ) / 100)
      | _ => (0 : ℚ)
  let sigTab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((-13 : ℚ) / 25)
      | -15 => ((-1 : ℚ) / 2)
      | -14 => ((-11 : ℚ) / 25)
      | -13 => ((-17 : ℚ) / 50)
      | -12 => ((-11 : ℚ) / 50)
      | -11 => ((-7 : ℚ) / 100)
      | -10 => ((11 : ℚ) / 100)
      | -9 => ((3 : ℚ) / 10)
      | -8 => ((49 : ℚ) / 100)
      | -7 => ((69 : ℚ) / 100)
      | -6 => ((22 : ℚ) / 25)
      | -5 => ((53 : ℚ) / 50)
      | -4 => ((121 : ℚ) / 100)
      | -3 => ((133 : ℚ) / 100)
      | -2 => ((143 : ℚ) / 100)
      | -1 => ((149 : ℚ) / 100)
      | 0 => ((3 : ℚ) / 2)
      | 1 => ((149 : ℚ) / 100)
      | 2 => ((143 : ℚ) / 100)
      | 3 => ((133 : ℚ) / 100)
      | 4 => ((121 : ℚ) / 100)
      | 5 => ((53 : ℚ) / 50)
      | 6 => ((22 : ℚ) / 25)
      | 7 => ((69 : ℚ) / 100)
      | 8 => ((49 : ℚ) / 100)
      | 9 => ((3 : ℚ) / 10)
      | 10 => ((11 : ℚ) / 100)
      | 11 => ((-7 : ℚ) / 100)
      | 12 => ((-11 : ℚ) / 50)
      | 13 => ((-17 : ℚ) / 50)
      | 14 => ((-11 : ℚ) / 25)
      | 15 => ((-1 : ℚ) / 2)
      | 16 => ((-13 : ℚ) / 25)
      | _ => (0 : ℚ)
  let Ut : ℤ → ℚ × ℚ × ℚ × ℚ := fun kk => match kk with
      | -16 => (((103 : ℚ) / 100), ((51 : ℚ) / 50), ((87 : ℚ) / 50), ((53 : ℚ) / 20))
      | -15 => (((17 : ℚ) / 20), ((43 : ℚ) / 50), ((83 : ℚ) / 50), ((261 : ℚ) / 100))
      | -14 => (((33 : ℚ) / 50), ((19 : ℚ) / 25), ((33 : ℚ) / 20), ((131 : ℚ) / 50))
      | -13 => (((47 : ℚ) / 100), ((37 : ℚ) / 50), ((17 : ℚ) / 10), ((67 : ℚ) / 25))
      | -12 => (((7 : ℚ) / 25), ((81 : ℚ) / 100), ((9 : ℚ) / 5), ((14 : ℚ) / 5))
      | -11 => (((2 : ℚ) / 25), ((19 : ℚ) / 20), ((97 : ℚ) / 50), ((147 : ℚ) / 50))
      | -10 => (((13 : ℚ) / 100), ((28 : ℚ) / 25), ((53 : ℚ) / 25), ((78 : ℚ) / 25))
      | -9 => (((33 : ℚ) / 100), ((131 : ℚ) / 100), ((231 : ℚ) / 100), ((331 : ℚ) / 100))
      | -8 => (((13 : ℚ) / 25), ((151 : ℚ) / 100), ((251 : ℚ) / 100), ((351 : ℚ) / 100))
      | -7 => (((71 : ℚ) / 100), ((171 : ℚ) / 100), ((27 : ℚ) / 10), ((37 : ℚ) / 10))
      | -6 => (((89 : ℚ) / 100), ((189 : ℚ) / 100), ((289 : ℚ) / 100), ((389 : ℚ) / 100))
      | -5 => (((107 : ℚ) / 100), ((207 : ℚ) / 100), ((307 : ℚ) / 100), ((407 : ℚ) / 100))
      | -4 => (((123 : ℚ) / 100), ((223 : ℚ) / 100), ((161 : ℚ) / 50), ((211 : ℚ) / 50))
      | -3 => (((69 : ℚ) / 50), ((237 : ℚ) / 100), ((84 : ℚ) / 25), ((109 : ℚ) / 25))
      | -2 => (((38 : ℚ) / 25), ((249 : ℚ) / 100), ((347 : ℚ) / 100), ((447 : ℚ) / 100))
      | -1 => (((33 : ℚ) / 20), ((259 : ℚ) / 100), ((89 : ℚ) / 25), ((91 : ℚ) / 20))
      | 0 => (((7 : ℚ) / 4), ((267 : ℚ) / 100), ((181 : ℚ) / 50), ((23 : ℚ) / 5))
      | 1 => (((37 : ℚ) / 20), ((68 : ℚ) / 25), ((183 : ℚ) / 50), ((231 : ℚ) / 50))
      | 2 => (((48 : ℚ) / 25), ((11 : ℚ) / 4), ((367 : ℚ) / 100), ((231 : ℚ) / 50))
      | 3 => (((99 : ℚ) / 50), ((69 : ℚ) / 25), ((91 : ℚ) / 25), ((229 : ℚ) / 50))
      | 4 => (((201 : ℚ) / 100), ((137 : ℚ) / 50), ((359 : ℚ) / 100), ((451 : ℚ) / 100))
      | 5 => (((203 : ℚ) / 100), ((269 : ℚ) / 100), ((88 : ℚ) / 25), ((221 : ℚ) / 50))
      | 6 => (((203 : ℚ) / 100), ((131 : ℚ) / 50), ((171 : ℚ) / 50), ((43 : ℚ) / 10))
      | 7 => (((201 : ℚ) / 100), ((253 : ℚ) / 100), ((329 : ℚ) / 100), ((83 : ℚ) / 20))
      | 8 => (((49 : ℚ) / 25), ((121 : ℚ) / 50), ((157 : ℚ) / 50), ((199 : ℚ) / 50))
      | 9 => (((19 : ℚ) / 10), ((229 : ℚ) / 100), ((297 : ℚ) / 100), ((19 : ℚ) / 5))
      | 10 => (((183 : ℚ) / 100), ((107 : ℚ) / 50), ((279 : ℚ) / 100), ((361 : ℚ) / 100))
      | 11 => (((173 : ℚ) / 100), ((197 : ℚ) / 100), ((13 : ℚ) / 5), ((341 : ℚ) / 100))
      | 12 => (((81 : ℚ) / 50), ((179 : ℚ) / 100), ((12 : ℚ) / 5), ((161 : ℚ) / 50))
      | 13 => (((149 : ℚ) / 100), ((159 : ℚ) / 100), ((221 : ℚ) / 100), ((303 : ℚ) / 100))
      | 14 => (((27 : ℚ) / 20), ((7 : ℚ) / 5), ((101 : ℚ) / 50), ((287 : ℚ) / 100))
      | 15 => (((119 : ℚ) / 100), ((6 : ℚ) / 5), ((93 : ℚ) / 50), ((137 : ℚ) / 50))
      | 16 => (((103 : ℚ) / 100), ((51 : ℚ) / 50), ((87 : ℚ) / 50), ((53 : ℚ) / 20))
      | _ => ((0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ))
  let UpTab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((129 : ℚ) / 100)
      | -15 => ((103 : ℚ) / 100)
      | -14 => ((21 : ℚ) / 25)
      | -13 => ((73 : ℚ) / 100)
      | -12 => ((69 : ℚ) / 100)
      | -11 => ((69 : ℚ) / 100)
      | -10 => ((69 : ℚ) / 100)
      | -9 => ((17 : ℚ) / 25)
      | -8 => ((33 : ℚ) / 50)
      | -7 => ((63 : ℚ) / 100)
      | -6 => ((61 : ℚ) / 100)
      | -5 => ((3 : ℚ) / 5)
      | -4 => ((59 : ℚ) / 100)
      | -3 => ((29 : ℚ) / 50)
      | -2 => ((29 : ℚ) / 50)
      | -1 => ((59 : ℚ) / 100)
      | 0 => ((61 : ℚ) / 100)
      | 1 => ((16 : ℚ) / 25)
      | 2 => ((17 : ℚ) / 25)
      | 3 => ((73 : ℚ) / 100)
      | 4 => ((79 : ℚ) / 100)
      | 5 => ((22 : ℚ) / 25)
      | 6 => ((99 : ℚ) / 100)
      | 7 => ((28 : ℚ) / 25)
      | 8 => ((32 : ℚ) / 25)
      | 9 => ((73 : ℚ) / 50)
      | 10 => ((33 : ℚ) / 20)
      | 11 => ((9 : ℚ) / 5)
      | 12 => ((189 : ℚ) / 100)
      | 13 => ((47 : ℚ) / 25)
      | 14 => ((44 : ℚ) / 25)
      | 15 => ((31 : ℚ) / 20)
      | 16 => ((129 : ℚ) / 100)
      | _ => (0 : ℚ)
  let wtMTab : ℕ → ℚ := fun a => match a with
      | 1 => ((67 : ℚ) / 250)
      | 2 => ((259 : ℚ) / 1000)
      | 3 => ((1 : ℚ) / 4)
      | 4 => ((243 : ℚ) / 1000)
      | 5 => ((59 : ℚ) / 250)
      | 6 => ((23 : ℚ) / 100)
      | 7 => ((28 : ℚ) / 125)
      | 8 => ((219 : ℚ) / 1000)
      | 9 => ((107 : ℚ) / 500)
      | 10 => ((209 : ℚ) / 1000)
      | 11 => ((41 : ℚ) / 200)
      | 12 => ((1 : ℚ) / 5)
      | _ => (0 : ℚ)
  let lATab : ℕ → ℚ := fun a => match a with
      | 1 => (0 : ℚ)
      | 2 => ((7 : ℚ) / 10)
      | 3 => ((11 : ℚ) / 10)
      | 4 => ((139 : ℚ) / 100)
      | 5 => ((161 : ℚ) / 100)
      | 6 => ((9 : ℚ) / 5)
      | 7 => ((39 : ℚ) / 20)
      | 8 => ((52 : ℚ) / 25)
      | 9 => ((11 : ℚ) / 5)
      | 10 => ((231 : ℚ) / 100)
      | 11 => ((12 : ℚ) / 5)
      | 12 => ((249 : ℚ) / 100)
      | _ => (0 : ℚ)
  let lMTab : ℕ → ℚ := fun a => match a with
      | 1 => ((66 : ℚ) / 25)
      | 2 => ((271 : ℚ) / 100)
      | 3 => ((139 : ℚ) / 50)
      | 4 => ((71 : ℚ) / 25)
      | 5 => ((29 : ℚ) / 10)
      | 6 => ((59 : ℚ) / 20)
      | 7 => ((3 : ℚ))
      | 8 => ((61 : ℚ) / 20)
      | 9 => ((31 : ℚ) / 10)
      | 10 => ((157 : ℚ) / 50)
      | 11 => ((159 : ℚ) / 50)
      | 12 => ((161 : ℚ) / 50)
      | _ => (0 : ℚ)
  let RmaxQ : ℚ → ℚ → ℚ := fun d Z =>
    ((25 : ℚ) / 13) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800
  let RdiffQ : ℚ → ℚ → ℚ := fun d Z =>
    ((25 : ℚ) / 13) / (d ^ 2) + 1 / 12 +
      (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
        3 * ((Z + 1 / 100) + Z) + 2) / 800)
  let sFac : ℤ → ℕ → ℚ := fun sh n => if sh = 1 then 1 / (n : ℚ) else if sh = -1 then (n : ℚ) else 1
  let boxAny : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh n =>
    gscale (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
  let RboxS : ℚ × ℚ → ℕ → ℚ × ℚ := fun S a =>
    let A : ℚ := ((13 + a : ℕ) : ℚ) / 13
    let Bc : ℚ := 13 / (12 * ((13 + a : ℕ) : ℚ))
    let inv := ginv (gsub S (1, 0))
    let poly := gmul (gmul S (gadd S (1, 0))) (gadd S (2, 0))
    gsub (gadd (gadd (gscale A inv) ((1 / 2, 0))) (gscale Bc S))
      (gscale (2197 / (720 * (((13 + a : ℕ) : ℚ) ^ 3))) poly)
  let TboxS : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh a =>
    gadd (boxAny S sh a) (gmul (boxAny S sh (13 + a)) (RboxS S a))
  let Pbox : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh m =>
    (Finset.Icc 1 12).sum (fun a => gmul (chiBox m a) (TboxS S sh a))
  let ErrBoxFun : ℚ × ℚ → ℤ → ℕ → ℚ := fun S sh m =>
    (Finset.Icc 1 12).sum (fun a =>
      (sFac sh a) * (1 / 10000) +
        (sFac sh (13 + a)) * (1 / 10000) *
          (|(RboxS S a).1| + |(RboxS S a).2|) +
        (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|))
  let Tfun : ℕ → ℂ → ℂ := fun a s =>
    (a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
      (((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
        (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)))
  let Gfun : ℂ → ℂ := fun s =>
    (Finset.Icc 1 12).sum (fun a => χ ((a : ℕ) : ZMod 13) * Tfun a s)
  let RemFun : ℂ → ℂ := fun s =>
    s * (s + 1) * (s + 2) * (s + 3) / 24 *
      ((13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ∫ u in Ioi (1 + (a : ℝ) / 13),
          ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))
  let GdiffQ : ℤ → ℚ := fun kk =>
    12 * (5 * ((1 / 50000 : ℚ) * (5 / 2) * (1 + (1 / 50000 : ℚ) * (5 / 2))) +
      7 * ((1 / 50000 : ℚ) * (13 / 4) * (1 + (1 / 50000 : ℚ) * (13 / 4))) *
        (RmaxQ (dQtab kk) (ZQtab kk) + (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk)) +
      7 * (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk))
  let remFac : ℤ → ℚ := fun kk =>
    if (49 / 100 : ℚ) ≤ sigTab kk then 1 / 3
    else if (3 / 10 : ℚ) ≤ sigTab kk then 1 / 2
    else if (0 : ℚ) ≤ sigTab kk then 1
    else if (-1 / 10 : ℚ) ≤ sigTab kk then 3 / 2
    else if (-1 / 4 : ℚ) ≤ sigTab kk then 19 / 10
    else 4
  let RemQ : ℤ → ℚ := fun kk =>
    ((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24) * remFac kk *
      (12 * ((1 / 30 : ℚ) / (sigTab kk + 3)))
  have hTCsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; simpa only [TC, gsub] using pair_sub_toC_z4q7 z w
  have hTCadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; simpa only [TC, gadd] using pair_add_toC_z4q7 z w
  have hTCmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; simpa only [TC, gmul] using pair_mul_toC_z4q7 z w
  have hTCscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by
    intro r z; simpa only [TC, gscale] using pair_scale_toC_z4q7 r z
  have hTCinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; simpa only [TC, ginv] using pair_inv_toC_z4q7 z hz
  have hTC1 : TC ((1 : ℚ), (0 : ℚ)) = 1 := by dsimp only [TC]; push_cast; ring
  have hTC2 : TC ((2 : ℚ), (0 : ℚ)) = 2 := by dsimp only [TC]; push_cast; ring
  have hTChalf : TC ((1 / 2 : ℚ), (0 : ℚ)) = 1 / 2 := by dsimp only [TC]; push_cast; ring
  have hRspec : ∀ (S : ℚ × ℚ) (a : ℕ), 1 ≤ a → a ≤ 12 →
      TC S - 1 ≠ 0 →
      TC (RboxS S a) =
        ((((13 + a : ℕ) : ℂ)) / 13) * (TC S - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3) := by
    intro S a ha1 ha12 hS1
    have hSne : TC (gsub S (1, 0)) ≠ 0 := by rw [hTCsub, hTC1]; exact hS1
    have hstep1 : TC (gsub S (1, 0)) = TC S - 1 := by rw [hTCsub, hTC1]
    have hstep2 : TC (gadd S (1, 0)) = TC S + 1 := by rw [hTCadd, hTC1]
    have hstep3 : TC (gadd S (2, 0)) = TC S + 2 := by rw [hTCadd, hTC2]
    have hInvTerm : TC (ginv (gsub S (1, 0))) = (TC S - 1)⁻¹ := by
      rw [hTCinv _ hSne, hstep1]
    dsimp only [RboxS]
    simp only [hTCsub, hTCadd, hTCmul, hTCscale, hTC1, hTC2, hTChalf, hInvTerm,
      hstep1, hstep2, hstep3]
    have hM : (((13 + a : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show 13 + a ≠ 0 by omega)
    have h13 : (13 : ℂ) ≠ 0 := by norm_num
    push_cast
    field_simp [hS1, hM, h13] <;> ring
  have hboxAny_err : ∀ (S : ℚ × ℚ) (sh : ℤ) (n : ℕ),
      1 ≤ n → n ≤ 25 → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-TC S) - TC (boxAny S sh n)‖ ≤ (sFac sh n : ℝ) * (1 / 10000) := by
    intro S sh n hn1 hn25 hsh hσ0 hσ1 ht0 ht1 hSn
    have hn0 : n ≠ 0 := by omega
    have hres : ‖(n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
        TC (cbox (gsub S ((sh : ℚ), 0)) n)‖ ≤ 1 / 10000 := by
      simpa only [TC] using hcbox_err (gsub S ((sh : ℚ), 0)) n hn1 (by omega) hσ0 hσ1 ht0 ht1 hSn
    have hfac_eq : (if sh = 1 then (n : ℂ)⁻¹ else if sh = -1 then (n : ℂ) else 1) =
        ((sFac sh n : ℚ) : ℂ) := by
      rcases hsh with h | h | h
      · subst h
        have hif : (if (-1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (-1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, if_false, show (-1 : ℤ) = -1 by norm_num, if_true]
        push_cast; rfl
      · subst h
        have hif : (if (0 : ℤ) = 1 then (n : ℂ)⁻¹ else if (0 : ℤ) = -1 then (n : ℂ) else 1) = (1 : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        push_cast; norm_num
      · subst h
        have hif : (if (1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ)⁻¹ := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (1 : ℤ) = 1 by norm_num, if_true]
        push_cast
        rw [one_div]
    have hshift := cpow_shift_x7m4 n hn1 (TC S) sh hsh
    have hsubTC : TC (gsub S ((sh : ℚ), 0)) = TC S - ((sh : ℤ) : ℂ) := by
      rw [hTCsub]; dsimp only [TC]; push_cast; ring
    rw [hfac_eq, ← hsubTC] at hshift
    have hboxTC : TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) * TC (cbox (gsub S ((sh : ℚ), 0)) n) := by
      dsimp only [boxAny]
      exact pair_scale_toC_z4q7 (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
    have hdiff_eq : (n : ℂ) ^ (-TC S) - TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) *
          ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
            TC (cbox (gsub S ((sh : ℚ), 0)) n)) := by
      rw [hshift, hboxTC]; ring
    rw [hdiff_eq]
    have hsc : ((sFac sh n : ℚ) : ℂ) = ((sFac sh n : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsfac_nonneg : 0 ≤ (sFac sh n : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp
    rw [abs_of_nonneg hsfac_nonneg]
    exact mul_le_mul_of_nonneg_left hres hsfac_nonneg
  have hTbox_approx : ∀ (S : ℚ × ℚ) (sh : ℤ) (a : ℕ),
      1 ≤ a → a ≤ 12 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖Tfun a (TC S) - TC (TboxS S sh a)‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (13 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
    intro S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hR := hRspec S a ha1 ha12 hSne
    have hRnorm : ‖TC (RboxS S a)‖ ≤ (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := RboxS S a)
    have hbox1 := hboxAny_err S sh a ha1 (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hbox2 := hboxAny_err S sh (13 + a) (by omega) (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hTbox_eq : TC (TboxS S sh a) =
        TC (boxAny S sh a) + TC (boxAny S sh (13 + a)) * TC (RboxS S a) := by
      dsimp only [TboxS]
      rw [hTCadd, hTCmul]
    have hTdiff : Tfun a (TC S) - TC (TboxS S sh a) =
        ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a)) +
          ((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) *
            TC (RboxS S a) := by
      rw [hTbox_eq]
      dsimp only [Tfun]
      rw [← hR]
      ring
    rw [hTdiff]
    have htri := norm_add_le
      ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a))
      (((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) * TC (RboxS S a))
    have hsfac13n : 0 ≤ (sFac sh (13 + a) : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp; positivity
    have hmulnorm : ‖((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) *
          TC (RboxS S a)‖ ≤
        ((sFac sh (13 + a) : ℝ) * (1 / 10000)) *
          (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul hbox2 hRnorm (norm_nonneg _) (by positivity)
    linarith [htri, hbox1, hmulnorm]
  have hG_box : ∀ (S : ℚ × ℚ) (sh : ℤ) (m : ℕ),
      1 ≤ m → m ≤ 11 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      (∀ a ∈ Finset.Icc 1 12,
        χ ((a : ℕ) : ZMod 13) = Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((m * nu a) % 12)) →
      ‖(∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * Tfun a (TC S)) - TC (Pbox S sh m)‖ ≤
        (ErrBoxFun S sh m : ℝ) := by
    intro S sh m hm1 hm11 hsh hSne hσ0 hσ1 ht0 ht1 hSn hval
    have hPboxTC : TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 12, TC (chiBox m a) * TC (TboxS S sh a) := by
      dsimp only [Pbox, TC]
      rw [pair_sum_toC_z4q7]
      refine Finset.sum_congr rfl ?_
      intro a ha
      dsimp only [gmul]
      exact pair_mul_toC_z4q7 (chiBox m a) (TboxS S sh a)
    have hsplit : (∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * Tfun a (TC S)) -
        TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 12,
          (χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a)) +
           (χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a)) := by
      rw [hPboxTC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha; ring
    rw [hsplit]
    have hErr_cast : (ErrBoxFun S sh m : ℝ) =
        ∑ a ∈ Finset.Icc 1 12,
          (((sFac sh a) * (1 / 10000) +
            (sFac sh (13 + a)) * (1 / 10000) * (|(RboxS S a).1| + |(RboxS S a).2|) +
            (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|)) : ℝ) := by
      dsimp only [ErrBoxFun]
      push_cast
      rfl
    rw [hErr_cast]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
    have h1 := hTbox_approx S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hchi := hchi_err m a hm1 hm11 ha1 ha12
    have hχeq := hval a ha
    have hχnorm : ‖χ ((a : ℕ) : ZMod 13)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have htri := norm_add_le
      (χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a)))
      ((χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a))
    have hnorm1 : ‖χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a))‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (13 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      have h := mul_le_mul hχnorm h1 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    have hTnorm : ‖TC (TboxS S sh a)‖ ≤ (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := TboxS S sh a)
    have hnorm2 : ‖(χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a)‖ ≤
        (1 / 500000 : ℝ) * (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      refine mul_le_mul ?_ hTnorm (norm_nonneg _) (by norm_num)
      rw [hχeq]
      exact hchi
    have hb := htri.trans (add_le_add hnorm1 hnorm2)
    simp only [Rat.cast_add] at hb
    exact hb
  have hshift_props : ∀ kk : ℤ, |kk| ≤ 16 →
      0 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ≤ 2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ^ 2 +
        (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [gsub, Sbox, Spos, shiftI, tQ]
    interval_cases kk <;> decide +kernel
  have hUrat : ∀ kk : ℤ, |kk| ≤ 16 →
      let U := Ut kk
      0 ≤ U.1 - 1 / 50000 ∧ 0 ≤ U.2.1 - 1 / 50000 ∧
      0 ≤ U.2.2.1 - 1 / 50000 ∧ 0 ≤ U.2.2.2 - 1 / 50000 ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 1) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 2) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 3) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.2 - 1 / 50000) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [Ut, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSigRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (-53 / 100 : ℚ) ≤ sigTab kk ∧ sigTab kk + 1 / 50000 ≤ (Sbox kk).1 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [sigTab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hDRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) < dQtab kk ∧
      (dQtab kk + 1 / 10000) ^ 2 ≤ ((Sbox kk).1 - 1) ^ 2 + (Sbox kk).2 ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [dQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hZRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ ZQtab kk ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (ZQtab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [ZQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hUpRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ UpTab kk ∧
      (Pbox (Sbox kk) (shiftI kk) 5).1 ^ 2 + (Pbox (Sbox kk) (shiftI kk) 5).2 ^ 2 ≤
        (UpTab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [UpTab, Pbox, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSbox_ne_one : ∀ kk : ℤ, |kk| ≤ 16 → TC (Sbox kk) - 1 ≠ 0 := by
    intro kk hkk hzero
    have hd := hDRat kk hkk
    have hpos : (0 : ℝ) < ((dQtab kk : ℚ) : ℝ) := by exact_mod_cast hd.1
    have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have h := norm_ge_of_rat_sq_x7m4 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by
          have := hd.1; have := hd.2; nlinarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by
        dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hz : ‖TC (Sbox kk) - 1‖ = 0 := by rw [hzero]; simp
    have hpos' : (0 : ℝ) < ((dQtab kk + 1 / 10000 : ℚ) : ℝ) := by
      have := hd.1; exact_mod_cast (show (0:ℚ) < dQtab kk + 1/10000 by linarith)
    linarith
  have hU_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by
    intro kk hkk
    have hcl := hSbox_close kk hkk
    have hrat := hUrat kk hkk
    have h0 : ‖TC (Sbox kk)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_x7m4 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := (Ut kk).1 - 1 / 50000) hrat.1 hrat.2.2.2.2.1
      push_cast at h
      simpa only [TC] using h
    have h1 : ‖TC (Sbox kk) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_x7m4 (z := ((Sbox kk).1 + 1, (Sbox kk).2))
        (U := (Ut kk).2.1 - 1 / 50000) hrat.2.1 hrat.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 1 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h2 : ‖TC (Sbox kk) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_x7m4 (z := ((Sbox kk).1 + 2, (Sbox kk).2))
        (U := (Ut kk).2.2.1 - 1 / 50000) hrat.2.2.1 hrat.2.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 2 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 2 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h3 : ‖TC (Sbox kk) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_x7m4 (z := ((Sbox kk).1 + 3, (Sbox kk).2))
        (U := (Ut kk).2.2.2 - 1 / 50000) hrat.2.2.2.1 hrat.2.2.2.2.2.2.2
      have heq : (((Sbox kk).1 + 3 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 3 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have hcl_le : ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := hcl
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          TC (Sbox kk) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h0, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 1 =
          (TC (Sbox kk) + 1) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h1, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 2 =
          (TC (Sbox kk) + 2) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h2, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 3 =
          (TC (Sbox kk) + 3) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h3, hcl_le])
  have hRe_sig : ∀ kk : ℤ, |kk| ≤ 16 →
      (sigTab kk : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by
    intro kk hkk
    have hsig := hSigRat kk hkk
    have hcl := hSbox_close kk hkk
    have hw : (sigTab kk : ℝ) + 1 / 50000 ≤ (TC (Sbox kk)).re := by
      have hcast : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by
        exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      have hcast' : (sigTab kk : ℝ) + 1 / 50000 = ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by push_cast; ring
      linarith
    have hre_abs : |(circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re| ≤ 1 / 50000 :=
      (Complex.abs_re_le_norm _).trans hcl
    have hre_low : -(1 / 50000 : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re :=
      (abs_le.mp hre_abs).1
    have hre_eq : (circleMap cC Rrad (π * (kk : ℝ) / 16)).re =
        (TC (Sbox kk)).re + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re := by
      simp
    linarith
  have hUp_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖TC (Pbox (Sbox kk) (shiftI kk) 5)‖ ≤ (UpTab kk : ℝ) := by
    intro kk hkk
    have hr := hUpRat kk hkk
    have h := norm_le_of_rat_sq_x7m4 (z := Pbox (Sbox kk) (shiftI kk) 5)
      (U := UpTab kk) hr.1 hr.2
    simpa only [TC] using h
  have hchiq : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hL_decomp : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      DirichletCharacter.LFunction χ s = Gfun s - RemFun s := by
    intro s hs h1
    simpa only [Gfun, Tfun, RemFun] using LFunction_EM4_decomp_F7046 χ hchiq hs h1
  have hRem_bound : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      ‖RemFun s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) *
        (12 * ((1 / 30) / (s.re + 3))) := by
    intro s hs h1
    simpa only [RemFun] using EM4_remainder_norm_le_F7046 χ hchiq hs h1
  let EbdC : ℚ := (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24 * (1 / 3) *
    (12 * ((1 / 30 : ℚ) / (1 / 2 + 3)))
  let EbdR : ℚ := (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24 * (1 / 3) *
    (12 * ((1 / 30 : ℚ) / (49 / 100 + 3)))
  let GdiffCenterQ : ℚ :=
    (Finset.Icc 1 12).sum (fun a =>
      1 * ((1 / 100 : ℚ) * lATab a * (1 + (1 / 100 : ℚ) * lATab a)) +
        (wtMTab a) * ((1 / 100 : ℚ) * lMTab a * (1 + (1 / 100 : ℚ) * lMTab a)) *
          (RmaxQ 1 (103 / 100) + (1 / 100 : ℚ) * RdiffQ 1 (103 / 100)) +
        (wtMTab a) * (1 / 100 : ℚ) * RdiffQ 1 (103 / 100))
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  have hzord : zroot ^ 12 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (12 : ℂ)) 12]
    have harg : ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (12 : ℂ)) = 2 * Real.pi * Complex.I := by
      have h12 : ((12 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rcases thirteen_primitive_gen_exp_x7m4 χ hχ with ⟨k, hk1, hk11, hχgen⟩
  have hχgen' : χ (2 : ZMod 13) = zroot ^ k := by simpa only [zroot] using hχgen
  have hχval12 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      χ ((a : ℕ) : ZMod 13) = zroot ^ ((k * nu a) % 12) := by
    intro a ha
    obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
    have h := thirteen_chi_value_x7m4 χ zroot k hχgen' hzord a ha1 ha12
    interval_cases a <;> (dsimp only [nu] at h ⊢; exact h)
  have hltabA : ∀ a : ℕ, 2 ≤ a → a ≤ 12 → ltab a ≤ lATab a - 1 / 100000 := by
    intro a ha1 ha12
    interval_cases a <;> norm_num [ltab, lATab]
  have hltabM : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → ltab (13 + a) ≤ lMTab a - 1 / 100000 := by
    intro a ha1 ha12
    interval_cases a <;> norm_num [ltab, lMTab]
  have hlogA_bound : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log (a : ℝ) ≤ (lATab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    rcases eq_or_lt_of_le ha1 with h1 | h2
    · rw [← h1]; norm_num [lATab]
    · have h := hlogtab a ha1 (by omega)
      have hh := abs_le.mp h
      have hq := hltabA a (by omega) ha12
      have hqR : (ltab a : ℝ) ≤ (lATab a : ℝ) - 1 / 100000 := by
        have hcast : ((ltab a : ℚ) : ℝ) ≤ ((lATab a - 1 / 100000 : ℚ) : ℝ) := by exact_mod_cast hq
        push_cast at hcast
        linarith
      linarith [hh.2]
  have hlogM_bound : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      Real.log ((13 + a : ℕ) : ℝ) ≤ (lMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h := hlogtab (13 + a) (by omega) (by omega)
    have hh := abs_le.mp h
    have hq := hltabM a ha1 ha12
    have hqR : (ltab (13 + a) : ℝ) ≤ (lMTab a : ℝ) - 1 / 100000 := by
      have hcast : ((ltab (13 + a) : ℚ) : ℝ) ≤ ((lMTab a - 1 / 100000 : ℚ) : ℝ) := by
        exact_mod_cast hq
      push_cast at hcast
      linarith
    have h13a : ((13 + a : ℕ) : ℝ) = (13 : ℝ) + a := by push_cast; ring
    rw [h13a] at hh ⊢
    linarith [hh.2]
  have hlAprops : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      (0 : ℝ) ≤ (lATab a : ℝ) ∧ (lATab a : ℝ) ≤ 3 := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    constructor
    · interval_cases a <;> norm_num [lATab]
    · interval_cases a <;> norm_num [lATab]
  have hlMprops : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      (0 : ℝ) ≤ (lMTab a : ℝ) ∧ (lMTab a : ℝ) ≤ 4 := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    constructor
    · interval_cases a <;> norm_num [lMTab]
    · interval_cases a <;> norm_num [lMTab]
  have hwtM_rat : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ((wtMTab a)⁻¹) ^ 2 ≤ ((13 + a : ℕ) : ℚ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> decide +kernel
  have hwtM_pos : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → (0 : ℝ) < (wtMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hq : (0 : ℚ) < wtMTab a := by
      interval_cases a <;> norm_num [wtMTab]
    exact_mod_cast hq
  have hwtA_center : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → ‖(a : ℂ) ^ (-cC)‖ ≤ (1 : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hbaseC : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    rw [hbaseC, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
    have hre : (-cC).re = -(1 / 2 : ℝ) := by simp [cC]
    rw [hre]
    have hbase : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  have hwtM_center : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(((13 + a : ℕ) : ℂ)) ^ (-cC)‖ ≤ (wtMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hbpos : (0 : ℝ) < ((13 + a : ℕ) : ℝ) := by
      have : (0 : ℝ) < (13 + a : ℕ) := by exact_mod_cast (show 0 < 13 + a by omega)
      exact this
    have hnormc : ‖((13 + a : ℕ) : ℂ) ^ (-cC)‖ =
        ((13 + a : ℕ) : ℝ) ^ (-cC).re := by
      have hbase : ((13 + a : ℕ) : ℂ) = (((13 + a : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    rw [hnormc]
    have hre : (-cC).re = -(1 / 2 : ℝ) := by simp [cC]
    rw [hre]
    have hrew : ((13 + a : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (((13 + a : ℕ) : ℝ)))⁻¹ := by
      rw [Real.rpow_neg hbpos.le, ← Real.sqrt_eq_rpow]
    rw [hrew]
    have hUpos := hwtM_pos a ha
    have hsqrtpos : 0 < Real.sqrt (((13 + a : ℕ) : ℝ)) := Real.sqrt_pos.mpr hbpos
    rw [inv_le_comm₀ hsqrtpos hUpos]
    rw [Real.le_sqrt (by positivity) hbpos.le]
    have hrat := hwtM_rat a ha
    have hratR : (((wtMTab a : ℝ)⁻¹) ^ 2) ≤ ((13 + a : ℕ) : ℝ) := by
      exact_mod_cast hrat
    simpa only [inv_pow] using hratR
  have hPboxCenterLow : ∀ m : ℕ, 1 ≤ m → m ≤ 11 → m ≠ 5 →
      (3 / 5 : ℚ) ^ 2 ≤ (Pbox cQ 0 m).1 ^ 2 + (Pbox cQ 0 m).2 ^ 2 := by
    intro m hm1 hm11 hm5
    interval_cases m <;> first | (exfalso; exact hm5 rfl) | decide +kernel
  have hErrCenter : ∀ m : ℕ, ErrBoxFun cQ 0 m ≤ (3 / 1000 : ℚ) := by
    intro m; decide +kernel
  have hc_ne1 : TC cQ - 1 ≠ 0 := by
    intro hz
    have hre : (TC cQ - 1).re = -(1 / 2 : ℝ) := by
      norm_num [TC, cQ, tQ, Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hz] at hre
    simp at hre
  have hc1_low : (101 / 100 : ℝ) ≤ ‖cC - 1‖ := by
    have h := norm_ge_of_rat_sq_x7m4 (z := ((-1 / 2 : ℚ), tQ)) (L := 101 / 100)
      (by norm_num) (by norm_num [tQ])
    have heq : ((((-1 / 2 : ℚ) : ℂ) + ((tQ : ℚ) : ℂ) * Complex.I)) = cC - 1 := by
      apply Complex.ext <;> simp [cC, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm0 : ‖cC‖ ≤ 51 / 50 := by
    have h := norm_le_of_rat_sq_x7m4 (z := cQ) (U := 51 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    push_cast at h
    have h' : ‖TC cQ‖ ≤ (51 / 50 : ℝ) := by simpa only [TC] using h
    simpa only [hTCcQ] using h'
  have hcnorm1 : ‖cC + 1‖ ≤ 7 / 4 := by
    have h := norm_le_of_rat_sq_x7m4 (z := (cQ.1 + 1, cQ.2)) (U := 7 / 4)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 1 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 1 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm2 : ‖cC + 2‖ ≤ 133 / 50 := by
    have h := norm_le_of_rat_sq_x7m4 (z := (cQ.1 + 2, cQ.2)) (U := 133 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 2 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 2 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm3 : ‖cC + 3‖ ≤ 181 / 50 := by
    have h := norm_le_of_rat_sq_x7m4 (z := (cQ.1 + 3, cQ.2)) (U := 181 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 3 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 3 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcprops0 : 0 ≤ (gsub cQ ((0 : ℚ), 0)).1 ∧ (gsub cQ ((0 : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub cQ ((0 : ℚ), 0)).2 ∧ (gsub cQ ((0 : ℚ), 0)).2 ≤ 2 ∧
      (gsub cQ ((0 : ℚ), 0)).1 ^ 2 + (gsub cQ ((0 : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    norm_num [gsub, cQ, tQ]
  have hc_ne19 : ∀ s : ℂ, s = cC → s ≠ 1 := by
    intro s hs h1
    subst hs
    have hre := congrArg Complex.re h1
    simp [cC] at hre
  have hRemC : ‖RemFun cC‖ ≤ (EbdC : ℝ) := by
    have hc_re : cC.re = 1 / 2 := by simp [cC]
    have h1 : cC ≠ 1 := hc_ne19 cC rfl
    have hraw := hRem_bound cC (by rw [hc_re]; norm_num) h1
    rw [hc_re] at hraw
    have hprodC : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 ≤
        (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24 := by
      have h12 : ‖cC‖ * ‖cC + 1‖ ≤ (51 / 50) * (7 / 4) :=
        mul_le_mul hcnorm0 hcnorm1 (norm_nonneg _) (by norm_num)
      have h123 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ ≤ (51 / 50) * (7 / 4) * (133 / 50) :=
        mul_le_mul h12 hcnorm2 (norm_nonneg _) (by norm_num)
      have h1234 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ ≤
          (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) :=
        mul_le_mul h123 hcnorm3 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right h1234 (by norm_num)
    have hpow : (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 :=
      rpow_neg_le_third_13_x7m4 (by norm_num)
    have hF0 : 0 ≤ 12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3)) := by positivity
    have hstep1 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) :=
      mul_le_mul hprodC hpow (by positivity) (by norm_num)
    have hstep2 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (13 : ℝ) ^ (-(1 / 2 : ℝ)) * (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) ≤
        ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) *
          (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) :=
      mul_le_mul_of_nonneg_right hstep1 hF0
    refine hraw.trans ?_
    refine hstep2.trans ?_
    have hE : (EbdC : ℝ) = ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) *
        (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) := by
      dsimp only [EbdC]; norm_num
    exact le_of_eq hE.symm
  have hGcenter_approx : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (ErrBoxFun cQ 0 k : ℝ) := by
    have h := hG_box cQ 0 k hk1 hk11 (by simp) hc_ne1 hcprops0.1 hcprops0.2.1 hcprops0.2.2.1
      hcprops0.2.2.2.1 hcprops0.2.2.2.2
      (by intro a ha; simpa only [zroot] using hχval12 a ha)
    simpa only [Gfun] using h
  have RmaxQ_eq : ∀ d Z : ℚ,
      ((25 : ℝ) / 13) / (d : ℝ) + 1 / 2 + (1 / 12) * (Z : ℝ) +
        (Z : ℝ) * ((Z : ℝ) + 1) * ((Z : ℝ) + 2) / 800 = (RmaxQ d Z : ℝ) := by
    intro d Z
    dsimp only [RmaxQ]
    push_cast
    try rfl
    try ring_nf
  have RdiffQ_eq : ∀ d Z : ℚ,
      ((25 : ℝ) / 13) / ((d : ℝ) ^ 2) + 1 / 12 +
        (((Z : ℝ) + 1 / 100) ^ 2 + ((Z : ℝ) + 1 / 100) * (Z : ℝ) + (Z : ℝ) ^ 2 +
          3 * (((Z : ℝ) + 1 / 100) + (Z : ℝ)) + 2) / 800 = (RdiffQ d Z : ℝ) := by
    intro d Z
    dsimp only [RdiffQ]
    push_cast
    try rfl
    try ring_nf
  have hk_eq5 : k = 5 := by
    by_contra hkne5
    have hPnorm_low : (3 / 5 : ℝ) ≤ ‖TC (Pbox cQ 0 k)‖ := by
      have h := norm_ge_of_rat_sq_x7m4 (z := Pbox cQ 0 k) (L := 3 / 5) (by norm_num)
        (hPboxCenterLow k hk1 hk11 hkne5)
      push_cast at h
      simpa only [TC] using h
    have hGnorm_low : (3 / 5 : ℝ) - 3 / 1000 ≤ ‖Gfun (TC cQ)‖ := by
      have hErrCk : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (3 / 1000 : ℝ) := by
        refine hGcenter_approx.trans ?_
        have hq : ((ErrBoxFun cQ 0 k : ℚ) : ℝ) ≤ ((3 / 1000 : ℚ) : ℝ) := by
          exact_mod_cast hErrCenter k
        push_cast at hq
        exact hq
      have htri : ‖TC (Pbox cQ 0 k)‖ ≤
          ‖Gfun (TC cQ)‖ + ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ := by
        have hs : TC (Pbox cQ 0 k) =
            Gfun (TC cQ) - (Gfun (TC cQ) - TC (Pbox cQ 0 k)) := by ring
        rw [congrArg norm hs]
        exact norm_sub_le _ _
      linarith
    have hc_re : cC.re = 1 / 2 := by simp [cC]
    have hc1_ne : cC ≠ 1 := hc_ne19 cC rfl
    have hLc_low : (567 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ cC‖ := by
      have hde := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hGnorm_c : (3 / 5 : ℝ) - 3 / 1000 ≤ ‖Gfun cC‖ := by
        have h': TC cQ = cC := hTCcQ
        rw [h'] at hGnorm_low
        exact hGnorm_low
      have htri : ‖Gfun cC‖ ≤ ‖DirichletCharacter.LFunction χ cC‖ + ‖RemFun cC‖ := by
        have hs : Gfun cC = DirichletCharacter.LFunction χ cC + RemFun cC := by
          rw [hde]; ring
        rw [hs]
        exact norm_add_le _ _
      have hEbd_le : (EbdC : ℝ) ≤ 3 / 100 := by
        have hq : ((EbdC : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by
          have hq0 : EbdC ≤ (3 / 100 : ℚ) := by dsimp only [EbdC]; norm_num
          exact_mod_cast hq0
        push_cast at hq
        exact hq
      have hRem_le' : ‖RemFun cC‖ ≤ 3 / 100 := hRemC.trans hEbd_le
      linarith [hGnorm_c, htri, hRem_le']
    have hdρ' : ‖ρ₀ - cC‖ < 1 / 100 := by
      rw [hceq]; exact hdρ
    have hρc_le : ‖ρ₀ - cC‖ ≤ 1 / 100 := le_of_lt hdρ'
    have hρnorm0 : ‖ρ₀‖ ≤ 103 / 100 := by
      have hs : ρ₀ = cC + (ρ₀ - cC) := by ring
      calc ‖ρ₀‖ = ‖cC + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 51 / 50 + 1 / 100 := add_le_add hcnorm0 hρc_le
        _ = 103 / 100 := by norm_num
    have hρnorm1 : ‖ρ₀ + 1‖ ≤ 44 / 25 := by
      have hs : ρ₀ + 1 = (cC + 1) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 1‖ = ‖(cC + 1) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 1‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 7 / 4 + 1 / 100 := add_le_add hcnorm1 hρc_le
        _ = 44 / 25 := by norm_num
    have hρnorm2 : ‖ρ₀ + 2‖ ≤ 27 / 10 := by
      have hs : ρ₀ + 2 = (cC + 2) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 2‖ = ‖(cC + 2) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 2‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 133 / 50 + 1 / 100 := add_le_add hcnorm2 hρc_le
        _ ≤ 27 / 10 := by norm_num
    have hρnorm3 : ‖ρ₀ + 3‖ ≤ 37 / 10 := by
      have hs : ρ₀ + 3 = (cC + 3) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 3‖ = ‖(cC + 3) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 3‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 181 / 50 + 1 / 100 := add_le_add hcnorm3 hρc_le
        _ ≤ 37 / 10 := by norm_num
    have hρ_re : (49 / 100 : ℝ) ≤ ρ₀.re := by
      have h := Complex.abs_re_le_norm (ρ₀ - cC)
      have h' : |(ρ₀ - cC).re| ≤ 1 / 100 := h.trans hρc_le
      have hlow := (abs_le.mp h').1
      have hcRe : cC.re = 1 / 2 := by simp [cC]
      have hred : (ρ₀ - cC).re = ρ₀.re - cC.re := by simp
      have hlow' : -(1 / 100 : ℝ) ≤ ρ₀.re - cC.re := by rw [← hred]; exact hlow
      rw [hcRe] at hlow'
      linarith
    have hρ_ne1 : ρ₀ ≠ 1 := by
      intro h1
      subst h1
      have hlt : ‖(1 : ℂ) - cC‖ < 1 / 100 := hdρ'
      have hrev : ‖(1 : ℂ) - cC‖ = ‖cC - 1‖ := norm_sub_rev _ _
      linarith [hc1_low, hlt, hrev]
    have hRemR : ‖RemFun ρ₀‖ ≤ (EbdR : ℝ) := by
      have hs : -3 < ρ₀.re := by linarith
      have hraw := hRem_bound ρ₀ hs hρ_ne1
      have hprodR : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 ≤
          (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24 := by
        have h12 : ‖ρ₀‖ * ‖ρ₀ + 1‖ ≤ (103 / 100) * (44 / 25) :=
          mul_le_mul hρnorm0 hρnorm1 (norm_nonneg _) (by norm_num)
        have h123 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ ≤ (103 / 100) * (44 / 25) * (27 / 10) :=
          mul_le_mul h12 hρnorm2 (norm_nonneg _) (by norm_num)
        have h1234 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ ≤
            (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) :=
          mul_le_mul h123 hρnorm3 (norm_nonneg _) (by norm_num)
        exact div_le_div_of_nonneg_right h1234 (by norm_num)
      have hpow : (13 : ℝ) ^ (-ρ₀.re) ≤ 1 / 3 :=
        rpow_neg_le_third_13_x7m4 (by linarith)
      have hdenpos : (0 : ℝ) < 49 / 100 + 3 := by norm_num
      have hfrac : (1 / 30 : ℝ) / (ρ₀.re + 3) ≤ (1 / 30 : ℝ) / (49 / 100 + 3) := by
        refine div_le_div_of_nonneg_left (by norm_num) hdenpos ?_
        linarith
      have hFrac12 : 12 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) ≤
          12 * ((1 / 30 : ℝ) / (49 / 100 + 3)) :=
        mul_le_mul_of_nonneg_left hfrac (by norm_num)
      have hF0 : 0 ≤ 12 * ((1 / 30 : ℝ) / (49 / 100 + 3)) := by positivity
      have hprodP0 : 0 ≤ ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 := by positivity
      have hstep1 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (13 : ℝ) ^ (-ρ₀.re) ≤
          ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) :=
        mul_le_mul hprodR hpow (by positivity) (by norm_num)
      have hstep2 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (13 : ℝ) ^ (-ρ₀.re) *
            (12 * ((1 / 30 : ℝ) / (ρ₀.re + 3))) ≤
          ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) *
            (12 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        have hC0 : (0 : ℝ) ≤ 12 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) := by
          have h3 : 0 < ρ₀.re + 3 := by linarith [hρ_re]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        exact mul_le_mul hstep1 hFrac12 hC0 (by norm_num)
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hE : (EbdR : ℝ) = ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) *
          (12 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        dsimp only [EbdR]; norm_num
      exact le_of_eq hE.symm
    have hdz : (1 : ℝ) ≤ ‖ρ₀ - 1‖ := by
      have htri : ‖cC - 1‖ ≤ ‖ρ₀ - 1‖ + ‖cC - ρ₀‖ := by
        have hs : cC - 1 = (ρ₀ - 1) + (cC - ρ₀) := by ring
        rw [hs]
        exact norm_add_le _ _
      have hcρ : ‖cC - ρ₀‖ ≤ 1 / 100 := by rw [norm_sub_rev]; exact hρc_le
      linarith [hc1_low, htri, hcρ]
    have hdw : (1 : ℝ) ≤ ‖cC - 1‖ := by linarith [hc1_low]
    have hZc : ‖cC‖ ≤ (103 / 100 : ℝ) := hcnorm0.trans (by norm_num)
    have hRmax0 : (0 : ℝ) ≤ (RmaxQ 1 (103 / 100) : ℝ) := by
      have hq : (0 : ℚ) ≤ RmaxQ 1 (103 / 100) := by dsimp only [RmaxQ]; norm_num
      exact_mod_cast hq
    have hRdiff0 : (0 : ℝ) ≤ (RdiffQ 1 (103 / 100) : ℝ) := by
      have hq : (0 : ℚ) ≤ RdiffQ 1 (103 / 100) := by dsimp only [RdiffQ]; norm_num
      exact_mod_cast hq
    have hRmaxC : ((25 : ℝ) / 13) / 1 + 1 / 2 + (1 / 12) * (103 / 100) +
        (103 / 100) * ((103 / 100) + 1) * ((103 / 100) + 2) / 800 =
        (RmaxQ 1 (103 / 100) : ℝ) := by dsimp only [RmaxQ]; norm_num
    have hRdiffC : ((25 : ℝ) / 13) / ((1 : ℝ) ^ 2) + 1 / 12 +
        (((103 / 100 : ℝ) + 1 / 100) ^ 2 + ((103 / 100 : ℝ) + 1 / 100) * (103 / 100) +
          (103 / 100 : ℝ) ^ 2 + 3 * (((103 / 100 : ℝ) + 1 / 100) + (103 / 100)) + 2) / 800 =
        (RdiffQ 1 (103 / 100) : ℝ) := by dsimp only [RdiffQ]; norm_num
    have hdiff_raw := G_diff_sum_bound_x7m4 χ ρ₀ cC (1 / 100) 1 (103 / 100)
      ((RmaxQ 1 (103 / 100) : ℚ) : ℝ) ((RdiffQ 1 (103 / 100) : ℚ) : ℝ)
      (fun _ => (1 : ℝ)) (fun a => (wtMTab a : ℝ)) (fun a => (lATab a : ℝ)) (fun a => (lMTab a : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hρc_le hdz hdw hZc
      (by intro a ha; exact hwtA_center a ha)
      (fun a ha => hlogA_bound a ha)
      (fun a ha => (hlAprops a ha).1)
      (fun a ha => (hlAprops a ha).2.trans (by norm_num))
      (by intro a ha; exact hwtM_center a ha)
      (fun a ha => hlogM_bound a ha)
      (fun a ha => (hlMprops a ha).1)
      (fun a ha => (hlMprops a ha).2)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_x7m4 a ha1 ha12 ρ₀ cC (1 / 100) (1 : ℝ) (103 / 100)
          (by norm_num) (by norm_num) (by norm_num) hρc_le hdw hdz hZc (by norm_num)).1
        rw [hRmaxC] at h
        exact h)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_x7m4 a ha1 ha12 ρ₀ cC (1 / 100) (1 : ℝ) (103 / 100)
          (by norm_num) (by norm_num) (by norm_num) hρc_le hdw hdz hZc (by norm_num)).2
        rw [hRdiffC] at h
        exact h)
      hRmax0 hRdiff0
    have hdiffCenter_le : ‖Gfun ρ₀ - Gfun cC‖ ≤ (GdiffCenterQ : ℝ) := by
      have hGdiff_eq : Gfun ρ₀ - Gfun cC =
          ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * (Tfun a ρ₀ - Tfun a cC) := by
        dsimp only [Gfun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a ha; ring
      rw [hGdiff_eq]
      refine hdiff_raw.trans ?_
      have hcast : ((GdiffCenterQ : ℚ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            ((1 : ℝ) * ((1 / 100 : ℝ) * (lATab a : ℝ) * (1 + (1 / 100 : ℝ) * (lATab a : ℝ))) +
              (wtMTab a : ℝ) * ((1 / 100 : ℝ) * (lMTab a : ℝ) * (1 + (1 / 100 : ℝ) * (lMTab a : ℝ))) *
                ((RmaxQ 1 (103 / 100) : ℝ) + (1 / 100 : ℝ) * (RdiffQ 1 (103 / 100) : ℝ)) +
              (wtMTab a : ℝ) * ((1 / 100 : ℝ) * (RdiffQ 1 (103 / 100) : ℝ))) := by
        dsimp only [GdiffCenterQ]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro a ha
        ring
      rw [hcast]
    have hdiff_bound : ‖DirichletCharacter.LFunction χ cC‖ < 567 / 1000 := by
      have hde_c := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hde_r := hL_decomp ρ₀ (by linarith) hρ_ne1
      have h0 : Gfun ρ₀ = RemFun ρ₀ := by
        have h := hde_r
        rw [hLρ] at h
        exact sub_eq_zero.mp h.symm
      have hdiff_eq : DirichletCharacter.LFunction χ cC =
          (Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC) := by
        rw [hde_c, h0]; ring
      have hLdiff_le : ‖DirichletCharacter.LFunction χ cC‖ ≤
          ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) := by
        calc ‖DirichletCharacter.LFunction χ cC‖ =
              ‖(Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC)‖ := by rw [hdiff_eq]
          _ ≤ ‖Gfun cC - Gfun ρ₀‖ + ‖RemFun ρ₀ - RemFun cC‖ := norm_add_le _ _
          _ = ‖Gfun ρ₀ - Gfun cC‖ + ‖RemFun ρ₀ - RemFun cC‖ := by rw [norm_sub_rev]
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + (‖RemFun ρ₀‖ + ‖RemFun cC‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) :=
              add_le_add le_rfl (add_le_add hRemR hRemC)
      have hGq : GdiffCenterQ ≤ (48 / 100 : ℚ) := by decide +kernel
      have hECq : EbdC ≤ (3 / 100 : ℚ) := by dsimp only [EbdC]; norm_num
      have hERq : EbdR ≤ (3 / 100 : ℚ) := by dsimp only [EbdR]; norm_num
      have hGr : ((GdiffCenterQ : ℚ) : ℝ) ≤ ((48 / 100 : ℚ) : ℝ) := by exact_mod_cast hGq
      push_cast at hGr
      have hECr : ((EbdC : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by exact_mod_cast hECq
      push_cast at hECr
      have hERr : ((EbdR : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by exact_mod_cast hERq
      push_cast at hERr
      have hG_le' : ‖Gfun ρ₀ - Gfun cC‖ ≤ (48 / 100 : ℝ) := hdiffCenter_le.trans hGr
      have h1 : (EbdR : ℝ) + (EbdC : ℝ) ≤ (6 / 100 : ℝ) := by
        have h2 := add_le_add hERr hECr
        have h3 : (3 / 100 : ℝ) + 3 / 100 = 6 / 100 := by norm_num
        rwa [h3] at h2
      have hsum : ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) ≤ (54 / 100 : ℝ) := by
        have h2 := add_le_add hG_le' h1
        have h3 : (48 / 100 : ℝ) + 6 / 100 = 54 / 100 := by norm_num
        rwa [h3] at h2
      have hlt54 : (54 / 100 : ℝ) < 567 / 1000 := by norm_num
      exact (hLdiff_le.trans hsum).trans_lt hlt54
    linarith [hLc_low, hdiff_bound]
  have hχval5 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      χ ((a : ℕ) : ZMod 13) = Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((5 * nu a) % 12) := by
    intro a ha
    have h := hχval12 a ha
    rw [hk_eq5] at h
    simpa only [zroot] using h
  -- uniform weight bounds on grid points
  have hwt_gridA : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(a : ℂ) ^ (-TC (Sbox kk))‖ ≤ (5 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hbaseC : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hq : (-53 / 100 : ℚ) ≤ sigTab kk + 1 / 50000 := by linarith [hsig.1]
      have h3 : (-53 / 100 : ℝ) ≤ ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hq
      have h4 : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      linarith
    rw [hbaseC, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
    have hbase : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hexp : (-(TC (Sbox kk))).re ≤ 3 / 5 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : (a : ℝ) ^ (-(TC (Sbox kk))).re ≤ (a : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have ha12R : (a : ℝ) ≤ 12 := by exact_mod_cast ha12
    have h2 : (a : ℝ) ^ (3 / 5 : ℝ) ≤ (12 : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ha12R (by norm_num)
    exact h1.trans (h2.trans rpow_12_three_fifths_le_five_x7m4)
  have hwt_gridM : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(((13 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ ≤ (7 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hbpos : (0 : ℝ) < ((13 + a : ℕ) : ℝ) := by
      have : (0 : ℝ) < (13 + a : ℕ) := by exact_mod_cast (show 0 < 13 + a by omega)
      exact this
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      have hq : (-53 / 100 : ℚ) ≤ (Sbox kk).1 := by linarith [hsig.1, hsig.2]
      have hqR : (-53 / 100 : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hq
      rw [hre]; exact hqR
    have hnormc : ‖(((13 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ =
        ((13 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re := by
      have hbase : ((13 + a : ℕ) : ℂ) = (((13 + a : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    rw [hnormc]
    have hbase : (1 : ℝ) ≤ ((13 + a : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 13 + a by omega)
    have hexp : (-(TC (Sbox kk))).re ≤ 3 / 5 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : ((13 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re ≤
        ((13 + a : ℕ) : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have hb25 : ((13 + a : ℕ) : ℝ) ≤ 25 := by
      have : (13 + a : ℕ) ≤ 25 := by omega
      exact_mod_cast this
    have h2 : ((13 + a : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (25 : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hb25 (by norm_num)
    exact h1.trans (h2.trans rpow_25_three_fifths_le_seven_x7m4)
  have hlogA_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log (a : ℝ) ≤ (5 / 2 : ℝ) := by
    intro a ha
    have h1 := hlogA_bound a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h2 : (lATab a : ℝ) ≤ (5 / 2 : ℝ) := by
      interval_cases a <;> norm_num [lATab]
    linarith
  have hlogM_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      Real.log ((13 + a : ℕ) : ℝ) ≤ (13 / 4 : ℝ) := by
    intro a ha
    have h1 := hlogM_bound a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h2 : (lMTab a : ℝ) ≤ (13 / 4 : ℝ) := by
      interval_cases a <;> norm_num [lMTab]
    linarith
  have hgrid_main : ‖DirichletCharacter.LFunction χ (circleMap cC Rrad (π * (kk : ℝ) / 16))‖ ≤ 49 / 20 := by
    set s : ℂ := circleMap cC Rrad (π * (kk : ℝ) / 16) with hsdef
    have hcl := hSbox_close kk hkk
    have hcl_s : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
    have hsig := hSigRat kk hkk
    have hdpos : 0 < (dQtab kk : ℝ) := by exact_mod_cast (hDRat kk hkk).1
    have hdQposQ : (0 : ℚ) < dQtab kk := (hDRat kk hkk).1
    have hUp_le := hUp_norm kk hkk
    have hB1 : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have hd := hDRat kk hkk
      have h := norm_ge_of_rat_sq_x7m4 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by linarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hdw : (dQtab kk : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have := hB1
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith
    have hdz : (dQtab kk : ℝ) ≤ ‖s - 1‖ := by
      have htri : ‖TC (Sbox kk) - 1‖ ≤ ‖s - 1‖ + ‖s - TC (Sbox kk)‖ := by
        have hs : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [hs]
        exact norm_sub_le _ _
      have hcl' : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith [hB1, htri, hcl']
    have hZ_le : ‖TC (Sbox kk)‖ ≤ (ZQtab kk : ℝ) := by
      have hZ := hZRat kk hkk
      have h := norm_le_of_rat_sq_x7m4 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := ZQtab kk) hZ.1 hZ.2
      simpa only [TC] using h
    have hRmax0 : (0 : ℝ) ≤ (RmaxQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RmaxQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 := by linarith
        have hZ2 : (0 : ℚ) ≤ ZQtab kk + 2 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RmaxQ]
        positivity
      exact_mod_cast hq
    have hRdiff0 : (0 : ℝ) ≤ (RdiffQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RdiffQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 / 100 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RdiffQ]
        positivity
      exact_mod_cast hq
    have hdiff_raw := G_diff_sum_bound_x7m4 χ s (TC (Sbox kk)) (1 / 50000)
      ((dQtab kk : ℚ) : ℝ) ((ZQtab kk : ℚ) : ℝ) ((RmaxQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ) ((RdiffQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ)
      (fun _ => (5 : ℝ)) (fun _ => (7 : ℝ)) (fun _ => (5 / 2 : ℝ)) (fun _ => (13 / 4 : ℝ))
      (by norm_num) (by norm_num) hdpos hcl_s hdz hdw hZ_le
      (fun a ha => hwt_gridA kk hkk a ha)
      (fun a ha => hlogA_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => hwt_gridM kk hkk a ha)
      (fun a ha => hlogM_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_x7m4 a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).1
        rw [RmaxQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_x7m4 a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).2
        rw [RdiffQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      hRmax0 hRdiff0
    have hGdiff_le : ‖Gfun s - Gfun (TC (Sbox kk))‖ ≤ (GdiffQ kk : ℝ) := by
      have hGdiff_eq : Gfun s - Gfun (TC (Sbox kk)) =
          ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
            (Tfun a s - Tfun a (TC (Sbox kk))) := by
        dsimp only [Gfun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a ha; ring
      rw [hGdiff_eq]
      refine hdiff_raw.trans ?_
      have hcast : ((GdiffQ kk : ℚ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            ((fun _ : ℕ => (5 : ℝ) * ((1 / 50000 : ℝ) * (5 / 2 : ℝ) *
                (1 + (1 / 50000 : ℝ) * (5 / 2 : ℝ))) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * (13 / 4 : ℝ) *
                (1 + (1 / 50000 : ℝ) * (13 / 4 : ℝ))) *
                ((RmaxQ (dQtab kk) (ZQtab kk) : ℝ) +
                  (1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ)) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ))) a) := by
        dsimp only [GdiffQ]
        rw [Finset.sum_const, Nat.card_Icc]
        push_cast
        ring
      rw [hcast]
    have hGbox_k := hG_box (Sbox kk) (shiftI kk) 5 (by norm_num) (by norm_num)
      (hshift_val kk) (hSbox_ne_one kk hkk)
      (hshift_props kk hkk).1 (hshift_props kk hkk).2.1
      (hshift_props kk hkk).2.2.1 (hshift_props kk hkk).2.2.2.1
      (hshift_props kk hkk).2.2.2.2
      (by intro a ha; exact hχval5 a ha)
    have hGbox_k' : ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)‖ ≤
        (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) := by
      simpa only [Gfun] using hGbox_k
    have hG_le : ‖Gfun s‖ ≤ (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
        (GdiffQ kk : ℝ) := by
      have htri1 : ‖Gfun s‖ ≤ ‖Gfun (TC (Sbox kk))‖ + ‖Gfun s - Gfun (TC (Sbox kk))‖ := by
        have hs : Gfun s = Gfun (TC (Sbox kk)) + (Gfun s - Gfun (TC (Sbox kk))) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      have htri2 : ‖Gfun (TC (Sbox kk))‖ ≤
          ‖TC (Pbox (Sbox kk) (shiftI kk) 5)‖ +
            ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)‖ := by
        have hs : Gfun (TC (Sbox kk)) = TC (Pbox (Sbox kk) (shiftI kk) 5) +
            (Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      linarith
    -- remainder bound at grid point
    have hs_re_gt : (-3 : ℝ) < s.re := by
      have hre := hRe_sig kk hkk
      have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
      have : s.re = (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by simp [hsdef]
      linarith
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have hcl1 : ‖1 - TC (Sbox kk)‖ ≤ 1 / 50000 := by
        simpa only [← hsdef, h1] using hcl
      have hd : ‖TC (Sbox kk) - 1‖ ≤ 1 / 50000 := by
        have htri : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [htri, h1]
        have hsub0 : (1 : ℂ) - 1 = 0 := by ring
        rw [hsub0, zero_sub, norm_neg]
        exact hcl1
      have hdQ := hDRat kk hkk
      have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        have h := norm_ge_of_rat_sq_x7m4 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
          (L := dQtab kk + 1 / 10000) (by linarith [hdQ.1]) hdQ.2
        have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
            TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
        rw [heq] at h
        exact h
      have hmin : (1 / 1000 : ℚ) ≤ dQtab kk := by
        have hklo : -16 ≤ kk := (abs_le.mp hkk).1
        have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
        interval_cases kk <;> (dsimp only [dQtab]; decide +kernel)
      have hminR : ((1 / 1000 : ℚ) : ℝ) ≤ (dQtab kk : ℝ) := by exact_mod_cast hmin
      push_cast at hminR
      have hplus : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by
        push_cast; ring
      linarith
    have hRem_le : ‖RemFun s‖ ≤ (RemQ kk : ℝ) := by
      have hraw := hRem_bound s hs_re_gt hs_ne1
      have hU := hU_norm kk hkk
      have hprodG : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 ≤
          (((Ut kk).1 : ℚ) * ((Ut kk).2.1 : ℚ) * ((Ut kk).2.2.1 : ℚ) *
            ((Ut kk).2.2.2 : ℚ) / 24 : ℚ) := by
        have h1 : ‖s‖ ≤ (((Ut kk).1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.1
        have h2 : ‖s + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.1
        have h3 : ‖s + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.1
        have h4 : ‖s + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.2
        have hrat := hUrat kk hkk
        have hU1n : (0 : ℝ) ≤ ((Ut kk).1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.1
          have heq : (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU2n : (0 : ℝ) ≤ ((Ut kk).2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.1
          have heq : (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU3n : (0 : ℝ) ≤ ((Ut kk).2.2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.1
          have heq : (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU4n : (0 : ℝ) ≤ ((Ut kk).2.2.2 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.2.1
          have heq : (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.2 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have h12 : ‖s‖ * ‖s + 1‖ ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
          have := mul_le_mul h1 h2 (norm_nonneg _) hU1n
          push_cast at this ⊢
          exact this
        have h123 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
          have hn3 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
            have : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 := by
              have := hrat.1; have := hrat.2.1; nlinarith
            exact_mod_cast this
          have := mul_le_mul h12 h3 (norm_nonneg _) hn3
          push_cast at this ⊢
          exact this
        have h1234 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) := by
          have hn4 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
            have hq1 : (0 : ℚ) ≤ (Ut kk).1 := by have := hrat.1; linarith
            have hq2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := hrat.2.1; linarith
            have hq3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := hrat.2.2.1; linarith
            have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 :=
              mul_nonneg (mul_nonneg hq1 hq2) hq3
            exact_mod_cast hq
          have := mul_le_mul h123 h4 (norm_nonneg _) hn4
          push_cast at this ⊢
          exact this
        have hEq : ((((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24) =
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
          push_cast; ring
        calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24
            ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24 :=
              div_le_div_of_nonneg_right h1234 (by norm_num)
          _ = (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := hEq
      have hfac_le : (13 : ℝ) ^ (-s.re) ≤ (remFac kk : ℝ) := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        dsimp only [remFac]
        by_cases h1 : (49 / 100 : ℚ) ≤ sigTab kk
        · rw [if_pos h1]
          have h1R : ((49 / 100 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h1
          push_cast at h1R
          have := rpow_neg_le_third_13_x7m4 (by linarith : (49 / 100 : ℝ) ≤ s.re)
          simpa using this
        · by_cases h2 : (3 / 10 : ℚ) ≤ sigTab kk
          · rw [if_neg h1, if_pos h2]
            have h2R : ((3 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h2
            push_cast at h2R
            have := rpow_neg_le_half_13_x7m4 (by linarith : (3 / 10 : ℝ) ≤ s.re)
            simpa using this
          · by_cases h3 : (0 : ℚ) ≤ sigTab kk
            · rw [if_neg h1, if_neg h2, if_pos h3]
              have h3R : (0 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h3
              have := rpow_neg_le_one_13_x7m4 (by linarith : (0 : ℝ) ≤ s.re)
              simpa using this
            · by_cases h4 : (-1 / 10 : ℚ) ≤ sigTab kk
              · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
                have h4R : ((-1 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h4
                push_cast at h4R
                have := rpow_neg_le_three_halves_13_x7m4 (by linarith : (-1 / 10 : ℝ) ≤ s.re)
                simpa using this
              · by_cases h5 : (-1 / 4 : ℚ) ≤ sigTab kk
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                  have h5R : ((-1 / 4 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h5
                  push_cast at h5R
                  have := rpow_neg_le_nineteen_tenths_13_x7m4 (by linarith : (-1 / 4 : ℝ) ≤ s.re)
                  simpa using this
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                  have := rpow_neg_le_four_13_x7m4 (by linarith : (-53 / 100 : ℝ) ≤ s.re)
                  simpa using this
      have hdenpos : (0 : ℝ) < (sigTab kk : ℝ) + 3 := by
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        linarith
      have hden_le : (sigTab kk : ℝ) + 3 ≤ s.re + 3 := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        linarith
      have hfrac_le : (1 / 30 : ℝ) / (s.re + 3) ≤ (1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by norm_num) hdenpos hden_le
      have hfac12_le : 12 * ((1 / 30 : ℝ) / (s.re + 3)) ≤
          12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
      have hfac0 : 0 ≤ (remFac kk : ℝ) := by
        have : (0 : ℚ) ≤ remFac kk := by
          dsimp only [remFac]
          split_ifs <;> norm_num
        exact_mod_cast this
      have hprod0 : 0 ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
        have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 := by
          have h1 : (0 : ℚ) ≤ (Ut kk).1 := by have := (hUrat kk hkk).1; linarith
          have h2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := (hUrat kk hkk).2.1; linarith
          have h3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := (hUrat kk hkk).2.2.1; linarith
          have h4 : (0 : ℚ) ≤ (Ut kk).2.2.2 := by have := (hUrat kk hkk).2.2.2.1; linarith
          have h12 := mul_nonneg h1 h2
          have h123 := mul_nonneg h12 h3
          have h1234 := mul_nonneg h123 h4
          exact div_nonneg h1234 (by norm_num)
        exact_mod_cast hq
      have hstep1 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) :=
        mul_le_mul hprodG hfac_le (by positivity) hprod0
      have hstep2 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) *
            (12 * ((1 / 30 : ℝ) / (s.re + 3))) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        have hC0 : (0 : ℝ) ≤ 12 * ((1 / 30 : ℝ) / (s.re + 3)) := by
          have h3 : 0 < s.re + 3 := by linarith [hs_re_gt]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        have hB0 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) := mul_nonneg hprod0 hfac0
        exact mul_le_mul hstep1 hfac12_le hC0 hB0
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hEq : (RemQ kk : ℝ) =
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        dsimp only [RemQ]
        push_cast
        try rfl
        try ring_nf
      exact le_of_eq hEq.symm
    have hL_le : ‖DirichletCharacter.LFunction χ s‖ ≤
        (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
          (GdiffQ kk : ℝ) + (RemQ kk : ℝ) := by
      have hde := hL_decomp s hs_re_gt hs_ne1
      have htri : ‖DirichletCharacter.LFunction χ s‖ ≤ ‖Gfun s‖ + ‖RemFun s‖ := by
        rw [hde]
        exact norm_sub_le _ _
      linarith [hG_le, hRem_le]
    have hsFac_nonnegR : ∀ (sh : ℤ) (n : ℕ), 1 ≤ n → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
        0 ≤ (sFac sh n : ℝ) := by
      intro sh n hn hsh
      rcases hsh with h | h | h
      · subst h
        dsimp only [sFac]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, if_false,
          show (-1 : ℤ) = -1 by norm_num, if_true]
        positivity
      · subst h
        dsimp only [sFac]
        simp only [show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        norm_num
      · subst h
        dsimp only [sFac]
        simp only [if_true]
        have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
        exact_mod_cast (by positivity : (0 : ℚ) ≤ 1 / (n : ℚ))
    have hcoord_le_norm : ∀ z : ℚ × ℚ,
        |(z.1 : ℝ)| ≤ ‖TC z‖ ∧ |(z.2 : ℝ)| ≤ ‖TC z‖ := by
      intro z
      constructor
      · have h := Complex.abs_re_le_norm (TC z)
        have hre : (TC z).re = (z.1 : ℝ) := by simp [TC]
        simpa [hre] using h
      · have h := Complex.abs_im_le_norm (TC z)
        have him : (TC z).im = (z.2 : ℝ) := by simp [TC]
        simpa [him] using h
    have hboxAny_norm : ∀ (S : ℚ × ℚ) (sh : ℤ) (n : ℕ),
        1 ≤ n → n ≤ 25 → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
        0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
        -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
        (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
        ‖TC (boxAny S sh n)‖ ≤ (sFac sh n : ℝ) * (1 + 1 / 10000) := by
      intro S sh n hn1 hn25 hsh hσ0 hσ1 ht0 ht1 hSn
      have hcberr := hcbox_err (gsub S ((sh : ℚ), 0)) n hn1 (by omega) hσ0 hσ1 ht0 ht1 hSn
      have hpow : ‖(n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0)))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
        have hre : (-TC (gsub S ((sh : ℚ), 0))).re =
            -((gsub S ((sh : ℚ), 0)).1 : ℝ) := by simp [TC]
        rw [hre]
        have hσ0R : (0 : ℝ) ≤ ((gsub S ((sh : ℚ), 0)).1 : ℝ) := by exact_mod_cast hσ0
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith [hσ0R])
      have hcb_norm : ‖TC (cbox (gsub S ((sh : ℚ), 0)) n)‖ ≤ 1 + 1 / 10000 := by
        have htri := norm_sub_le ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))))
          (((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0)))) -
            TC (cbox (gsub S ((sh : ℚ), 0)) n))
        have heq : TC (cbox (gsub S ((sh : ℚ), 0)) n) =
            (n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
              ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
                TC (cbox (gsub S ((sh : ℚ), 0)) n)) := by ring
        rw [heq]
        exact htri.trans (add_le_add hpow hcberr)
      have hboxTC : TC (boxAny S sh n) =
          ((sFac sh n : ℚ) : ℂ) * TC (cbox (gsub S ((sh : ℚ), 0)) n) := by
        dsimp only [boxAny]
        exact pair_scale_toC_z4q7 (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
      rw [hboxTC, norm_mul]
      have hsc : ((sFac sh n : ℚ) : ℂ) = ((sFac sh n : ℝ) : ℂ) := by push_cast; rfl
      rw [hsc, Complex.norm_real, Real.norm_eq_abs]
      have hfac := hsFac_nonnegR sh n hn1 hsh
      rw [abs_of_nonneg hfac]
      exact mul_le_mul_of_nonneg_left hcb_norm hfac
    have hRbox_norm : ∀ (S : ℚ × ℚ) (a : ℕ), 1 ≤ a → a ≤ 12 → TC S - 1 ≠ 0 →
        ‖TC S‖ ≤ 21 / 10 → (1 / 20 : ℝ) ≤ ‖TC S - 1‖ →
        ‖TC (RboxS S a)‖ ≤ 41 ∧
          ((1 : ℝ) ≤ ‖TC S - 1‖ → ‖TC (RboxS S a)‖ ≤ 11 / 4) := by
      intro S a ha1 ha12 hSne hZ hd20
      have hreq := hRspec S a ha1 ha12 hSne
      have h13a14 : (14 : ℝ) ≤ (((13 + a : ℕ) : ℝ)) := by
        exact_mod_cast (show 14 ≤ 13 + a by omega)
      have h13a25 : (((13 + a : ℕ) : ℝ)) ≤ 25 := by
        exact_mod_cast (show 13 + a ≤ 25 by omega)
      have hAterm : ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ ≤
          2 * ‖TC S - 1‖⁻¹ := by
        rw [norm_mul, norm_div, Complex.norm_natCast, norm_inv]
        have h13norm : ‖(13 : ℂ)‖ = 13 := by norm_num
        rw [h13norm]
        have hcoef : (((13 + a : ℕ) : ℝ)) / 13 ≤ 2 := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 13)]
          linarith [h13a25]
        exact mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr (norm_nonneg _))
      have hBterm : ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ ≤ 21 / 100 := by
        rw [norm_div, norm_mul]
        have h13norm : ‖(13 : ℂ)‖ = 13 := by norm_num
        have hden : ‖(12 : ℂ) * (((13 + a : ℕ) : ℂ))‖ = 12 * (((13 + a : ℕ) : ℝ)) := by
          rw [norm_mul, Complex.norm_natCast]
          have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
          rw [h12]
        rw [h13norm, hden]
        have hdenpos : (0 : ℝ) < 12 * (((13 + a : ℕ) : ℝ)) := by linarith
        rw [div_le_iff₀ hdenpos]
        nlinarith [hZ, h13a14]
      have hCterm : ‖(2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
          (720 * (((13 + a : ℕ) : ℂ)) ^ 3)‖ ≤ 1 / 25 := by
        rw [norm_div, norm_mul, norm_mul, norm_mul]
        have h2197 : ‖(2197 : ℂ)‖ = 2197 := by norm_num
        rw [h2197]
        have hden : ‖(720 : ℂ) * (((13 + a : ℕ) : ℂ)) ^ 3‖ =
            720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
          rw [h720]
        rw [hden]
        have hS1 : ‖TC S + 1‖ ≤ ‖TC S‖ + 1 := by
          have := norm_add_le (TC S) (1 : ℂ)
          simpa using this
        have hS2 : ‖TC S + 2‖ ≤ ‖TC S‖ + 2 := by
          have := norm_add_le (TC S) (2 : ℂ)
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          simpa [h2] using this
        have hS1' : ‖TC S + 1‖ ≤ 31 / 10 := by linarith [hS1, hZ]
        have hS2' : ‖TC S + 2‖ ≤ 41 / 10 := by linarith [hS2, hZ]
        have hm1 : ‖TC S‖ * ‖TC S + 1‖ ≤ (21 / 10) * (31 / 10) :=
          mul_le_mul hZ hS1' (norm_nonneg _) (by norm_num)
        have hm2 : ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ ≤
            (21 / 10) * (31 / 10) * (41 / 10) :=
          mul_le_mul hm1 hS2' (norm_nonneg _) (by norm_num)
        have hnum_le : 2197 * ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ ≤
            2197 * ((21 / 10) * (31 / 10) * (41 / 10)) := by
          have heq : 2197 * ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ =
              2197 * (‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
        have hdenpos : (0 : ℝ) < 720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          have h14pos : (0 : ℝ) < (((13 + a : ℕ) : ℝ)) := by linarith
          positivity
        rw [div_le_iff₀ hdenpos]
        have hden_ge : 720 * (14 : ℝ) ^ 3 ≤ 720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          have hpow : (14 : ℝ) ^ 3 ≤ (((13 + a : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h13a14 3
          nlinarith
        have hconst : 2197 * ((21 / 10) * (31 / 10) * (41 / 10)) ≤
            (1 / 25 : ℝ) * (720 * (14 : ℝ) ^ 3) := by norm_num
        nlinarith [hnum_le, hden_ge, hconst]
      have hsplit : ‖TC (RboxS S a)‖ ≤
          ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 +
            ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ +
            ‖(2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
              (720 * (((13 + a : ℕ) : ℂ)) ^ 3)‖ := by
        rw [hreq]
        have h1 := norm_sub_le
          (((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2 +
              (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))))
          ((2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
              (720 * (((13 + a : ℕ) : ℂ)) ^ 3))
        have h2 := norm_add_le
          ((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2)
          ((13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ))))
        have h3 := norm_add_le
          ((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)) (1 / 2 : ℂ)
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h3' : ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2‖ ≤
            ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 := by
          simpa [hhalf] using h3
        have h2' : ‖((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2) +
              (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ ≤
            ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 +
              ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ := by
          linarith [h2, h3']
        linarith [h1, h2']
      have hR_le : ‖TC (RboxS S a)‖ ≤ 2 * ‖TC S - 1‖⁻¹ + 1 / 2 + 21 / 100 + 1 / 25 := by
        linarith [hsplit, hAterm, hBterm, hCterm]
      constructor
      · have hpos : (0 : ℝ) < ‖TC S - 1‖ := by linarith
        have hinv20 : ‖TC S - 1‖⁻¹ ≤ 20 := by
          have h := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 20)).2 hd20
          have h20 : ((1 / 20 : ℝ))⁻¹ = 20 := by norm_num
          rwa [h20] at h
        linarith [hR_le, hinv20]
      · intro hd1
        have hpos : (0 : ℝ) < ‖TC S - 1‖ := by linarith
        have hinv1 : ‖TC S - 1‖⁻¹ ≤ 1 := by
          have h := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1)).2 hd1
          simpa using h
        linarith [hR_le, hinv1]
    have hErr_le : ErrBoxFun (Sbox kk) (shiftI kk) 5 ≤ (3 / 20 : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      have hSne := hSbox_ne_one kk hkk
      have hZbound : ‖TC (Sbox kk)‖ ≤ (21 / 10 : ℝ) := by
        have hZrat := hZRat kk hkk
        have h := norm_le_of_rat_sq_x7m4 (z := Sbox kk) (U := ZQtab kk) hZrat.1 hZrat.2
        have h' : ‖TC (Sbox kk)‖ ≤ ((ZQtab kk : ℚ) : ℝ) := by
          push_cast at h
          simpa only [TC] using h
        have hZqR : ((ZQtab kk : ℚ) : ℝ) ≤ (21 / 10 : ℝ) := by
          interval_cases kk <;> (dsimp only [ZQtab]; norm_num)
        exact h'.trans hZqR
      have hdlow : (1 / 20 : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        have hqR : (1 / 20 : ℝ) ≤ (dQtab kk : ℝ) := by
          interval_cases kk <;> (dsimp only [dQtab]; norm_num)
        exact hqR.trans hdw
      have hshift_iff : shiftI kk = -1 ↔ (kk < -10 ∨ 10 < kk) := by
        dsimp only [shiftI]
        by_cases h1 : kk ≤ 5 ∧ -5 ≤ kk
        · rw [if_pos h1]
          constructor <;> intro h <;> omega
        · rw [if_neg h1]
          by_cases h2 : kk ≤ 10 ∧ -10 ≤ kk
          · rw [if_pos h2]
            constructor <;> intro h <;> omega
          · rw [if_neg h2]
            constructor <;> intro h <;> omega
      have hd1fun : shiftI kk = -1 → (1 : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        intro hshm
        have hr : kk < -10 ∨ 10 < kk := hshift_iff.mp hshm
        have hqR : (1 : ℝ) ≤ (dQtab kk : ℝ) := by
          interval_cases kk <;> (first | omega | (dsimp only [dQtab]; norm_num))
        exact hqR.trans hdw
      let RN : ℝ := if shiftI kk = -1 then 11 / 4 else 41
      have hRbd : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → ‖TC (RboxS (Sbox kk) a)‖ ≤ RN := by
        intro a ha1 ha12
        have hb := hRbox_norm (Sbox kk) a ha1 ha12 hSne hZbound hdlow
        by_cases hsm : shiftI kk = -1
        · have hr := hb.2 (hd1fun hsm)
          dsimp only [RN]
          rw [if_pos hsm]
          exact hr
        · have hr := hb.1
          dsimp only [RN]
          rw [if_neg hsm]
          exact hr
      have hErr_cast : (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            (((sFac (shiftI kk) a) * (1 / 10000) +
              (sFac (shiftI kk) (13 + a)) * (1 / 10000) *
                (|(RboxS (Sbox kk) a).1| + |(RboxS (Sbox kk) a).2|) +
              (1 / 500000) * (|(TboxS (Sbox kk) (shiftI kk) a).1| +
                |(TboxS (Sbox kk) (shiftI kk) a).2|)) : ℝ) := by
        dsimp only [ErrBoxFun]
        push_cast
        rfl
      have hshval := hshift_val kk
      obtain ⟨hs0, hs1, ht0, ht1, hSn⟩ := hshift_props kk hkk
      have hpoint : ∀ a ∈ Finset.Icc 1 12,
          (((sFac (shiftI kk) a) * (1 / 10000) +
            (sFac (shiftI kk) (13 + a)) * (1 / 10000) *
              (|(RboxS (Sbox kk) a).1| + |(RboxS (Sbox kk) a).2|) +
            (1 / 500000) * (|(TboxS (Sbox kk) (shiftI kk) a).1| +
              |(TboxS (Sbox kk) (shiftI kk) a).2|)) : ℝ) ≤
          ((sFac (shiftI kk) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * RN) +
            (1 / 500000) * (2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN)) := by
        intro a ha
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have hRand := hRbd a ha1 ha12
        have hbox1 := hboxAny_norm (Sbox kk) (shiftI kk) a ha1 (by omega) hshval hs0 hs1 ht0 ht1 hSn
        have hbox2 := hboxAny_norm (Sbox kk) (shiftI kk) (13 + a) (by omega) (by omega)
          hshval hs0 hs1 ht0 ht1 hSn
        have hTTC : TC (TboxS (Sbox kk) (shiftI kk) a) =
            TC (boxAny (Sbox kk) (shiftI kk) a) +
              TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) * TC (RboxS (Sbox kk) a) := by
          dsimp only [TboxS]
          rw [hTCadd, hTCmul]
        have hTbd : ‖TC (TboxS (Sbox kk) (shiftI kk) a)‖ ≤
            ((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN := by
          rw [hTTC]
          have htri := norm_add_le (TC (boxAny (Sbox kk) (shiftI kk) a))
            (TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) * TC (RboxS (Sbox kk) a))
          have hmulnorm : ‖TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) *
                TC (RboxS (Sbox kk) a)‖ ≤
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN := by
            rw [norm_mul]
            have hnn := hsFac_nonnegR (shiftI kk) (13 + a) (by omega) hshval
            exact mul_le_mul hbox2 hRand (norm_nonneg _) (mul_nonneg hnn (by norm_num))
          linarith [htri, hbox1, hmulnorm]
        have hRsum : |(((RboxS (Sbox kk) a).1 : ℚ) : ℝ)| +
            |(((RboxS (Sbox kk) a).2 : ℚ) : ℝ)| ≤ 2 * RN := by
          have h1 := (hcoord_le_norm (RboxS (Sbox kk) a)).1
          have h2 := (hcoord_le_norm (RboxS (Sbox kk) a)).2
          linarith
        have hTsum : |(((TboxS (Sbox kk) (shiftI kk) a).1 : ℚ) : ℝ)| +
            |(((TboxS (Sbox kk) (shiftI kk) a).2 : ℚ) : ℝ)| ≤
            2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN) := by
          have h1 := (hcoord_le_norm (TboxS (Sbox kk) (shiftI kk) a)).1
          have h2 := (hcoord_le_norm (TboxS (Sbox kk) (shiftI kk) a)).2
          linarith
        push_cast
        have hcoefR : 0 ≤ ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) := by
          have hnn := hsFac_nonnegR (shiftI kk) (13 + a) (by omega) hshval
          exact mul_nonneg hnn (by norm_num)
        have hstepR : ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) *
            (|(((RboxS (Sbox kk) a).1 : ℚ) : ℝ)| + |(((RboxS (Sbox kk) a).2 : ℚ) : ℝ)|) ≤
            ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * RN) :=
          mul_le_mul_of_nonneg_left hRsum hcoefR
        have hstepT : (1 / 500000 : ℝ) *
            (|(((TboxS (Sbox kk) (shiftI kk) a).1 : ℚ) : ℝ)| +
              |(((TboxS (Sbox kk) (shiftI kk) a).2 : ℚ) : ℝ)|) ≤
            (1 / 500000 : ℝ) * (2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN)) :=
          mul_le_mul_of_nonneg_left hTsum (by norm_num)
        linarith [hstepR, hstepT]
      have hscm1 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (-1) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (-1) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * (11 / 4)) +
            (1 / 500000) * (2 * (((sFac (-1) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (-1) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * (11 / 4))))) ≤ 3 / 20 := by
        simp only [sFac, show (-1 : ℤ) ≠ 1 by norm_num, if_false,
          show (-1 : ℤ) = -1 by norm_num, if_true]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hsc0 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (0 : ℤ) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (0 : ℤ) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * 41) +
            (1 / 500000) * (2 * (((sFac (0 : ℤ) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (0 : ℤ) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * 41)))) ≤ 3 / 20 := by
        simp only [sFac, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hsc1 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (1 : ℤ) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (1 : ℤ) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * 41) +
            (1 / 500000) * (2 * (((sFac (1 : ℤ) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (1 : ℤ) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * 41)))) ≤ 3 / 20 := by
        simp only [sFac, if_true]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hErrR : ((ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℚ) : ℝ) ≤ (3 / 20 : ℝ) := by
        rw [hErr_cast]
        have hsum_bound := Finset.sum_le_sum hpoint
        rcases hshval with hshm1 | hsh0 | hshp1
        · dsimp only [RN] at hsum_bound
          rw [if_pos hshm1, hshm1] at hsum_bound
          rw [hshm1]
          exact hsum_bound.trans hscm1
        · dsimp only [RN] at hsum_bound
          have hne0 : shiftI kk ≠ -1 := by rw [hsh0]; norm_num
          rw [if_neg hne0, hsh0] at hsum_bound
          rw [hsh0]
          exact hsum_bound.trans hsc0
        · dsimp only [RN] at hsum_bound
          have hne1 : shiftI kk ≠ -1 := by rw [hshp1]; norm_num
          rw [if_neg hne1, hshp1] at hsum_bound
          rw [hshp1]
          exact hsum_bound.trans hsc1
      have hErrR' : ((ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℚ) : ℝ) ≤ ((3 / 20 : ℚ) : ℝ) := by
        refine hErrR.trans ?_
        norm_num
      exact_mod_cast hErrR'
    have htotalQ : UpTab kk + ErrBoxFun (Sbox kk) (shiftI kk) 5 + GdiffQ kk + RemQ kk ≤
        (49 / 20 : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      have hbase : UpTab kk + GdiffQ kk + RemQ kk ≤ (23 / 10 : ℚ) := by
        interval_cases kk <;>
          (dsimp only [UpTab, GdiffQ, RemQ, remFac, sigTab, Ut, dQtab, ZQtab, RmaxQ, RdiffQ];
           norm_num)
      have herr := hErr_le
      linarith [hbase, herr]
    have htotalR : (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
        (GdiffQ kk : ℝ) + (RemQ kk : ℝ) ≤ 49 / 20 := by
      have hcast : ((UpTab kk + ErrBoxFun (Sbox kk) (shiftI kk) 5 + GdiffQ kk + RemQ kk : ℚ) : ℝ) ≤
          ((49 / 20 : ℚ) : ℝ) := by exact_mod_cast htotalQ
      push_cast at hcast
      norm_num at hcast
      exact hcast
    exact hL_le.trans htotalR
  have htarget_eq : circleMap cC Rrad (π * (kk : ℝ) / 16) =
      circleMap (⟨1 / 2, 88396 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16) := by
    simp only [circleMap, Rrad, hceq]
  have hmain' : ‖DirichletCharacter.LFunction χ
      (circleMap (⟨1 / 2, 88396 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16))‖ ≤ 49 / 20 := by
    rw [← htarget_eq]
    exact hgrid_main
  exact hmain'

end LeanLab.HelfgottMajor.B1129S3_LnormCircle



/-!
# Split of the conductor thirteen grid bound

The grid estimate `thirteen_L_grid_le` of `SPLIT_low_zero_L_norm_circle` is reduced to
separate certified bounds for the real and imaginary parts of the Dirichlet L-value at
each of the thirty-three grid points `circleMap c (101/100) (pi * k / 16)`, `|k| <= 16`,
with `c = 1/2 + 0.88396 i`.  The assembly combines the two part bounds by the identity
`norm z = sqrt (re z ^ 2 + im z ^ 2)`: each part is at most `49 / 20`, and
`2 * (49 / 20) ^ 2 <= (7 / 2) ^ 2`.
AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- The grid endpoint with index sixteen lies in the left half-plane. -/
theorem thirteen_grid_left_endpoint_F7046 :
    circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * (16 : ℤ) / 16) =
      (⟨-51 / 100, 88396 / 100000⟩ : ℂ) := by
  norm_num [circleMap, Complex.exp_mul_I]
  apply Complex.ext <;> norm_num

/-- LEAF: Real-part grid estimate.  At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.88396 i`, the real part
of the Dirichlet L-value has absolute value at most `49 / 20`.  Strictly easier than the
target norm bound, since the norm is at most `sqrt 2` times this constant.  Numerically,
mpmath at 15 digits gives a maximum real-part absolute value near `1.87`.  A finite
rigorous interval evaluation of `L` at the thirty-three points certifies it. -/
theorem thirteen_L_grid_re_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))).re| ≤ 49 / 20 := by
  subst hq
  have h := grid_bound_13_x7m4 χ hχ ρ₀ hL hd k hk
  exact (Complex.abs_re_le_norm _).trans h

/-- LEAF: Imaginary-part grid estimate.  At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.88396 i`, the imaginary
part of the Dirichlet L-value has absolute value at most `49 / 20`.  Strictly easier than
the target norm bound, since the norm is at most `sqrt 2` times this constant.
Numerically, mpmath at 15 digits gives a maximum imaginary-part absolute value near
`0.42`.  A finite rigorous interval evaluation of `L` at the thirty-three points
certifies it. -/
theorem thirteen_L_grid_im_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))).im| ≤ 49 / 20 := by
  subst hq
  have h := grid_bound_13_x7m4 χ hχ ρ₀ hL hd k hk
  exact (Complex.abs_im_le_norm _).trans h

/-- The conductor thirteen grid bound, assembled from its real and imaginary parts:
each part is at most `49 / 20`, and `sqrt (2 * (49 / 20) ^ 2) <= 7 / 2`. -/
theorem thirteen_L_grid_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0) (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) : ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  set z := DirichletCharacter.LFunction χ
    (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16)) with hz
  have hre := thirteen_L_grid_re_le_F7046 χ hχ hq ρ₀ hL hd k hk
  have him := thirteen_L_grid_im_le_F7046 χ hχ hq ρ₀ hL hd k hk
  rw [← hz] at hre him
  have hre2 : z.re ^ 2 ≤ ((49 : ℝ) / 20) ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hre
    have key : (z.re - (49 : ℝ) / 20) * (z.re + (49 : ℝ) / 20) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hhi) (by linarith)
    nlinarith [key]
  have him2 : z.im ^ 2 ≤ ((49 : ℝ) / 20) ^ 2 := by
    obtain ⟨jlo, jhi⟩ := abs_le.mp him
    have key : (z.im - (49 : ℝ) / 20) * (z.im + (49 : ℝ) / 20) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 jhi) (by linarith)
    nlinarith [key]
  have hconst : ((49 : ℝ) / 20) ^ 2 + ((49 : ℝ) / 20) ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by norm_num
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

end LeanLab.HelfgottMajor.B1129S3_LnormCircle

#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_grid_left_endpoint_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_re_le_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_im_le_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_le_F7046
