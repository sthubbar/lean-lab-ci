import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7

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
theorem thirteen_grid_left_endpoint_k7q2 :
    circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * (16 : ℤ) / 16) =
      (⟨-51 / 100, 88396 / 100000⟩ : ℂ) := by
  norm_num [circleMap, Complex.exp_mul_I]
  apply Complex.ext <;> norm_num


open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Metric Real Set
open MeasureTheory Filter Topology HurwitzZeta

theorem LFunction_eq_sum_Icc_hurwitzZeta_k7q2 (χ : DirichletCharacter ℂ q) (s : ℂ) :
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

lemma em2_unit_k7q2 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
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

lemma ibp_unit_B2_B3_k7q2 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs2 : -s - 2 ≠ 0)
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

lemma ibp_unit_B3_B4_k7q2 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs3 : -s - 3 ≠ 0)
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

lemma em4_unit_k7q2 {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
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
  have h2 := em2_unit_k7q2 hx hs0 hs1 hsm hs2
  have hb1 := ibp_unit_B2_B3_k7q2 hx hs2 hs3
  have hb2 := ibp_unit_B3_B4_k7q2 hx hs3 hs4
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

lemma hurwitzZeta_EM4_eq_of_one_lt_re_k7q2 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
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
      have hu := em4_unit_k7q2 (hypos k) hs0 hs1 hsm hs2 hs3 hs4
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

theorem EM4_shift_int_analyticOnNhd_k7q2 {α c : ℝ} (hc : 0 < c) :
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

lemma isPreconnected_EM4_pieces_k7q2 :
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

theorem hurwitzZeta_EM4_eq_k7q2 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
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
  have hInt := EM4_shift_int_analyticOnNhd_k7q2 (α := α) hc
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
    exact hurwitzZeta_EM4_eq_of_one_lt_re_k7q2 hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG isPreconnected_EM4_pieces_k7q2 h2U
    hev hsU


lemma round_pair_error_k7q2 (D : ℚ) (hD : 0 < D) (z : ℚ × ℚ) :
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

lemma chain_sq_step_k7q2 (u v w : ℂ) (e r : ℝ) (hu : ‖u‖ ≤ 1)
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
lemma cpow_box_error_k7q2 (n : ℕ) (hn : 1 ≤ n) (S : ℚ × ℚ) (l : ℚ)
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
    exact round_pair_error_k7q2 D hDpos z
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
  have hstep1 := chain_sq_step_k7q2 (u := Complex.exp wC)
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
  have hstep2 := chain_sq_step_k7q2 (u := (Complex.exp wC) ^ 2)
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
  have hstep3 := chain_sq_step_k7q2 (u := ((Complex.exp wC) ^ 2) ^ 2)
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
  have hstep4 := chain_sq_step_k7q2 (u := (((Complex.exp wC) ^ 2) ^ 2) ^ 2)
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


lemma em4_single_int_k7q2 {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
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
  have hEM := hurwitzZeta_EM4_eq_k7q2 (α := (a : ℝ) / 13) hα0 hα1 hs h1 1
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



lemma b4fract_norm_le_k7q2 (x : ℝ) :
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

lemma b4fract_continuous_k7q2 (α : ℝ) :
    Continuous (fun u : ℝ => ((((Int.fract (u - α)) ^ 4 - 2 * (Int.fract (u - α)) ^ 3 +
      (Int.fract (u - α)) ^ 2 - 1 / 30 : ℝ) : ℂ))) := by
  have hBr : Continuous fun x : ℝ => ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
      (Int.fract x) ^ 2 - 1 / 30) :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30)
      (by fun_prop) (by norm_num)
  exact Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))

lemma em4_integral_norm_le_k7q2 {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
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
    have hcontB := b4fract_continuous_k7q2 α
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
    have hB := b4fract_norm_le_k7q2 (u - α)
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

lemma EM4_remainder_norm_le_k7q2 (χ : DirichletCharacter ℂ 13)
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
          have hint := em4_integral_norm_le_k7q2 ha1 ha12 hs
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


lemma LFunction_EM4_decomp_k7q2 (χ : DirichletCharacter ℂ 13)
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
  have hUr := LFunction_eq_sum_Icc_hurwitzZeta_k7q2 χ s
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
    rw [em4_single_int_k7q2 ha1 ha12 hs h1]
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


lemma sqrt_three_bounds_k7q2 :
    (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 ∧
      Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma root12_error_k7q2 :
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
  have hS := sqrt_three_bounds_k7q2
  rw [abs_le]
  constructor <;> nlinarith

lemma norm_pow_sub_pow_le_bound_k7q2 (z w : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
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



lemma pow_mod_order_k7q2 {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (m : ℕ) :
    z ^ m = z ^ (m % n) := by
  have hdm : m = m % n + n * (m / n) := (Nat.mod_add_div m n).symm
  conv_lhs => rw [hdm]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

lemma thirteen_units_powers_k7q2 (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma seventeen_units_powers_k7q2 (a : ZMod 17) (ha : a ≠ 0) :
    ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 17, a ≠ 0 → ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_primitive_ne_one_k7q2 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

lemma seventeen_primitive_ne_one_k7q2 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 17 := hχ
  omega

lemma thirteen_primitive_gen_ne_one_k7q2 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_k7q2 χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_k7q2 (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

lemma seventeen_primitive_gen_ne_one_k7q2 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ 3 ≠ 1 := by
  have : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply seventeen_primitive_ne_one_k7q2 χ hχ
  ext a
  obtain ⟨j, hj⟩ := seventeen_units_powers_k7q2 (a : ZMod 17) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (3 : ZMod 17) from
      ⟨⟨3, 6, by decide, by decide⟩, rfl⟩)]

lemma thirteen_primitive_gen_exp_k7q2 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 11 ∧
      χ (2 : ZMod 13) = (Complex.exp (2 * Real.pi * Complex.I / 12)) ^ k := by
  have hroot : (χ (2 : ZMod 13)) ^ 12 = 1 := by
    rw [← map_pow, show (2 : ZMod 13) ^ 12 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_gen_ne_one_k7q2 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

lemma seventeen_primitive_gen_exp_k7q2 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      χ (3 : ZMod 17) = (Complex.exp (2 * Real.pi * Complex.I / 16)) ^ k := by
  have hroot : (χ (3 : ZMod 17)) ^ 16 = 1 := by
    rw [← map_pow, show (3 : ZMod 17) ^ 16 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 16 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact seventeen_primitive_gen_ne_one_k7q2 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

lemma thirteen_chi_value_k7q2 (χ : DirichletCharacter ℂ 13)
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
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_k7q2 hzord]

lemma seventeen_chi_value_k7q2 (χ : DirichletCharacter ℂ 17)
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
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_k7q2 hzord]

lemma chi_pow_box_error_k7q2 {z w : ℂ} {n : ℕ} (hn : n ≤ 16)
    (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 + 1 / 100000)
    (hδ : ‖z - w‖ ≤ 1 / 10000000) :
    ‖z ^ n - w ^ n‖ ≤ 1 / 500000 := by
  have h := norm_pow_sub_pow_le_bound_k7q2 z w n (by norm_num : (0 : ℝ) ≤ 1 / 100000)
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

lemma sqrt_two_bounds_k7q2 :
    (707106781 / 500000000 : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ (1414213563 / 1000000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma sqrt_two_add_bounds_k7q2 :
    (369551813 / 200000000 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) ∧
      Real.sqrt (2 + Real.sqrt 2) ≤ (923879533 / 500000000 : ℝ) := by
  have h2 := sqrt_two_bounds_k7q2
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

lemma cos_pi_div_sixteen_bounds_k7q2 :
    (1532477 / 1562500 : ℝ) ≤ Real.cos (π / 16) ∧
      Real.cos (π / 16) ≤ (980785281 / 1000000000 : ℝ) := by
  rw [Real.cos_pi_div_sixteen]
  have h2p := sqrt_two_add_bounds_k7q2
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

lemma sin_pi_div_sixteen_bounds_k7q2 :
    (195090321 / 1000000000 : ℝ) ≤ Real.sin (π / 16) ∧
      Real.sin (π / 16) ≤ (195090323 / 1000000000 : ℝ) := by
  rw [Real.sin_pi_div_sixteen]
  have h2p := sqrt_two_add_bounds_k7q2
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

lemma rootBox32_error_k7q2 :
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
  have hc := cos_pi_div_sixteen_bounds_k7q2
  have hs := sin_pi_div_sixteen_bounds_k7q2
  have h1 : |Real.cos (Real.pi / 16) - (4113712 / 4194304 : ℝ)| ≤ 1 / 10000000 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [hc.1, hc.2]
  have h2 : |Real.sin (Real.pi / 16) - (818268 / 4194304 : ℝ)| ≤ 1 / 10000000 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [hs.1, hs.2]
  linarith

lemma norm_ge_of_rat_sq_k7q2 (z : ℚ × ℚ) {L : ℚ} (hL : 0 ≤ L)
    (h : L ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) :
    (L : ℝ) ≤ ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ := by
  have hsq := TC_norm_sq_z4q7 z
  have hLr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h2 : ((L:ℝ))^2 ≤ ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))]

lemma norm_le_of_rat_sq_k7q2 (z : ℚ × ℚ) {U : ℚ} (hU : 0 ≤ U)
    (h : z.1 ^ 2 + z.2 ^ 2 ≤ U ^ 2) :
    ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ (U : ℝ) := by
  have hsq := TC_norm_sq_z4q7 z
  have hUr : (0:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU
  have h2 : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 ≤ ((U:ℝ))^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))]

lemma q_log_lower_13_k7q2 : (248 / 100 : ℝ) ≤ Real.log 13 := by
  have hlog12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * (2 ^ 2) := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog12ge : (248 / 100 : ℝ) ≤ Real.log 12 := by
    nlinarith [Real.log_three_gt_d9, Real.log_two_gt_d9]
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 13)
  linarith

lemma three_le_rpow_13_49_100_k7q2 : (3 : ℝ) ≤ (13 : ℝ) ^ (49 / 100 : ℝ) := by
  have hlogq := q_log_lower_13_k7q2
  have hlog3 : Real.log 3 ≤ (49 / 100) * Real.log 13 := by
    have hu : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 13)).2 hlog3

lemma two_le_rpow_13_three_tenths_k7q2 : (2 : ℝ) ≤ (13 : ℝ) ^ (3 / 10 : ℝ) := by
  have hlogq := q_log_lower_13_k7q2
  have hlog2 : Real.log 2 ≤ (3 / 10) * Real.log 13 := by
    have hu : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 13)).2 hlog2

lemma rpow_neg_le_third_13_k7q2 {σ : ℝ} (hσ : 49 / 100 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 / 3 := by
  have hbase : (3 : ℝ) ≤ (13 : ℝ) ^ σ :=
    three_le_rpow_13_49_100_k7q2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ)
  have hposσ : 0 < (13 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 3)).2 hbase
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13) σ, one_div]
  simpa using hinv

lemma rpow_neg_le_half_13_k7q2 {σ : ℝ} (hσ : 3 / 10 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hbase : (2 : ℝ) ≤ (13 : ℝ) ^ σ :=
    two_le_rpow_13_three_tenths_k7q2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ)
  have hposσ : 0 < (13 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 2)).2 hbase
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13) σ, one_div]
  simpa using hinv

lemma rpow_neg_le_one_13_k7q2 {σ : ℝ} (hσ : 0 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

lemma rpow_13_one_tenth_le_three_halves_k7q2 :
    (13 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 / 2 := by
  have hpow : ((13 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = (13 : ℝ) ^ 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) ≤ ((3 / 2 : ℝ)) ^ (10 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (10 : ℕ) ≠ 0)).1 hle

lemma rpow_13_53_100_le_four_k7q2 :
    (13 : ℝ) ^ (53 / 100 : ℝ) ≤ 4 := by
  have hpow : ((13 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) = (13 : ℝ) ^ (53 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) ≤ (4 : ℝ) ^ (100 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (100 : ℕ) ≠ 0)).1 hle

lemma rpow_neg_le_three_halves_13_k7q2 {σ : ℝ} (hσ : -1 / 10 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 3 / 2 := by
  have h : -σ ≤ 1 / 10 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_one_tenth_le_three_halves_k7q2

lemma rpow_neg_le_four_13_k7q2 {σ : ℝ} (hσ : -53 / 100 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 4 := by
  have h : -σ ≤ 53 / 100 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_53_100_le_four_k7q2

lemma rpow_13_one_quarter_le_nineteen_tenths_k7q2 :
    (13 : ℝ) ^ (1 / 4 : ℝ) ≤ 19 / 10 := by
  have hpow : ((13 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (13 : ℝ) ^ 1 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hle : ((13 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((19 / 10 : ℝ)) ^ (4 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (4 : ℕ) ≠ 0)).1 hle

lemma rpow_neg_le_nineteen_tenths_13_k7q2 {σ : ℝ} (hσ : -1 / 4 ≤ σ) :
    (13 : ℝ) ^ (-σ) ≤ 19 / 10 := by
  have h : -σ ≤ 1 / 4 := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) h).trans
    rpow_13_one_quarter_le_nineteen_tenths_k7q2

lemma circleMap_neg_conj_k7q2 (c : ℂ) (R θ : ℝ) :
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

lemma cpow_shift_k7q2 (n : ℕ) (hn : 1 ≤ n) (S : ℂ) (sh : ℤ)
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

lemma norm_cpow_diff_bounded_k7q2 {b : ℕ} (hb : 1 ≤ b) {z w : ℂ} {δ lb W : ℝ}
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

lemma R_uniform_bounds_k7q2 (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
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

lemma G_diff_sum_bound_k7q2 (χ : DirichletCharacter ℂ 13)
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
    norm_cpow_diff_bounded_k7q2 (b := a) (z := z) (w := w) (W := wtA a)
      hha1 hδ0 (hlA0 a ha) hδ (hlA a ha) hδA ((norm_nonneg _).trans (hwtA a ha)) (hwtA a ha)
  have hpdiff' : ‖(((13 + a : ℕ) : ℂ)) ^ (-z) - (((13 + a : ℕ) : ℂ)) ^ (-w)‖ ≤
      wtM a * (δ * lM a * (1 + δ * lM a)) :=
    norm_cpow_diff_bounded_k7q2 (b := 13 + a) (z := z) (w := w) (W := wtM a)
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

lemma rpow_12_three_fifths_le_five_k7q2 : (12 : ℝ) ^ (3 / 5 : ℝ) ≤ 5 := by
  have hpow : ((12 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) = (12 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hle : ((12 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (5 : ℝ) ^ (5 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (5 : ℕ) ≠ 0)).1 hle

lemma rpow_25_three_fifths_le_seven_k7q2 : (25 : ℝ) ^ (3 / 5 : ℝ) ≤ 7 := by
  have hpow : ((25 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) = (25 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 25)]
    norm_num
  have hle : ((25 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (7 : ℝ) ^ (5 : ℕ) := by
    rw [hpow]; norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : (5 : ℕ) ≠ 0)).1 hle


























end LeanLab.HelfgottMajor.B1129S3_LnormCircle
