/-
Kumchev and Liu 2007, P0088. The first term of display 28 on the low theta2 slice.

This file copies the proof of BlockSplit628.block_inner_model_tail (page 7 display 27)
from SPLIT_block_inner_model_tail.lean into the namespace Task768a. The bound
eps at most 7/18 of every statement is replaced by eps below 5/6, the only
change needed because the proofs never read it, and the lower bound on H in the
arc sum step is weakened from X^(7/18+eps) P^(-4) to X^(7/18) P^(-4), which the
width estimate widths_small already needs and no more. The final result
termA_low_theta is the statement of Task768e.leaf_termA_low_theta.
No sorry. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.Task768a

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Private helpers of BlockMajorModels628, restated here because they are private
there and this file needs them below.  Statements unchanged. -/

private theorem fourier_shift_memLp_top (k : ℤ) (c : ℝ) :
    MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
  apply memLp_top_of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])

private theorem T1_memLp_top (X Y c : ℝ) : MemLp (fun α => T1 X Y (α - c)) ⊤ volume := by
  unfold T1
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top (m : ℤ) c).const_mul _)

private theorem measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

private theorem S1star_memLp_top (X Y H P : ℝ) : MemLp (S1star X Y H P) ⊤ volume := by
  unfold S1star
  exact memLp_finsetSum _ (fun v _ =>
    ((T1_memLp_top X Y (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc (H / P) v).nullMeasurableSet)






/-- Finite Dirichlet identity, auxiliary for P0088 page 7 before display 27. -/
theorem kernelDirichlet_mul_sin (N : ℕ) (t : ℝ) :
    Real.sin (π * t) * (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t = Real.sin ((2 * (N : ℝ) + 1) * π * t) := by
  have h := Real.sin_mul_sum_cos (N + 1) (2 * π * t) 0
  have he1 : 2 * π * t / 2 = π * t := by ring
  have he2 : (((N + 1 : ℕ) : ℝ) * (2 * π * t) / 2) = ((N : ℝ) + 1) * π * t := by push_cast; ring
  have he3 : ((((N + 1 : ℕ) : ℝ) - 1) * (2 * π * t) / 2 + 0) = (N : ℝ) * π * t := by push_cast; ring
  have hs : (∑ i ∈ Finset.range (N + 1), Real.cos ((2 * π * t) * i + 0)) =
      ∑ i ∈ Finset.range (N + 1), Real.cos (2 * π * (i : ℝ) * t) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [he1, he2, he3, hs] at h
  have hp : 2 * Real.sin (((N : ℝ) + 1) * π * t) * Real.cos ((N : ℝ) * π * t) =
      Real.sin ((2 * (N : ℝ) + 1) * π * t) + Real.sin (π * t) := by
    rw [Real.two_mul_sin_mul_cos]
    rw [add_comm (Real.sin _) (Real.sin _)]
    congr 1 <;> congr 1 <;> ring
  dsimp only []
  nlinarith [hp]

/-- The finite kernel is continuous. -/
theorem kernelDirichlet_continuous (N : ℕ) : Continuous ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) := by
  dsimp only []
  fun_prop

/-- The finite kernel is bounded by three times its positive index count. -/
theorem kernelDirichlet_abs_le (N : ℕ) (t : ℝ) :
    |(fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 3 * ((N : ℝ) + 1) := by
  let S := ∑ i ∈ Finset.range (N + 1), Real.cos (2 * π * (i : ℝ) * t)
  have hs : |S| ≤ (N : ℝ) + 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N + 1), |Real.cos (2 * π * (i : ℝ) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun i hi => Real.abs_cos_le_one _)
      _ = (N : ℝ) + 1 := by simp
  have hh : |2 * S - 1| ≤ 2 * |S| + 1 := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_two, abs_one] using (norm_sub_le (2 * S) (1 : ℝ))
  change |2 * S - 1| ≤ _
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The zeroth symmetric mass is the constant Fourier coefficient. -/
theorem kernelMass_zero (b : ℝ) : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b 0 = 1 - 2 * b := by
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Oscillatory sine integrals have the elementary reciprocal frequency bound. -/
theorem sine_integral_bound (c a d : ℝ) (hc : 0 < c) :
    |∫ t in a..d, Real.sin (c * t)| ≤ 2 / c := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.sin) c (a := a) (b := d)
  rw [integral_sin] at h
  have he : |c * ∫ t in a..d, Real.sin (c * t)| ≤ 2 := by
    rw [h, abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos (c*a), Real.cos_le_one (c*a),
      Real.neg_one_le_cos (c*d), Real.cos_le_one (c*d)]
  rw [abs_mul, abs_of_pos hc] at he
  apply (le_div_iff₀ hc).2
  nlinarith

/-- The symmetric finite kernel mass decays past the arc endpoint. -/
theorem kernelMass_decay (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 2 / (b * ((N : ℝ) + 1)) := by
  let c : ℝ := (2 * (N : ℝ) + 1) * π
  have hc : 0 < c := by dsimp [c]; positivity
  have hs (t : ℝ) (ht : t ∈ Set.Icc b (1/2 : ℝ)) : 2*b ≤ Real.sin (π*t) := by
    have hh := Real.mul_le_sin (x := π*t) (by apply mul_nonneg Real.pi_pos.le; linarith [ht.1])
      (by nlinarith [ht.2, Real.pi_pos])
    have he : 2/π * (π*t) = 2*t := by field_simp
    rw [he] at hh
    linarith [ht.1]
  have hf : AntitoneOn (fun t : ℝ => 1 / Real.sin (π*t)) (Set.Icc b (1/2 : ℝ)) := by
    intro x hx y hy hxy
    apply one_div_le_one_div_of_le (by nlinarith [hs x hx])
    apply Real.monotoneOn_sin
    · constructor <;> nlinarith [hx.1, hx.2, Real.pi_pos]
    · constructor <;> nlinarith [hy.1, hy.2, Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hxy Real.pi_pos.le
  have hg : IntervalIntegrable (fun t : ℝ => Real.sin (c*t)) volume b (1/2 : ℝ) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.sin (c*t))).intervalIntegrable _ _
  obtain ⟨ξ, hξ, hξb⟩ :=
    exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn hb'
      (by norm_num [show π*(1/2 : ℝ) = π/2 by ring, Real.sin_pi_div_two] : 0 ≤ 1 / Real.sin (π*(1/2 : ℝ))) hf hg
  have hid : (∫ t in b..(1/2 : ℝ), (1 / Real.sin (π*t)) • Real.sin (c*t)) =
      ∫ t in b..(1/2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc b (1/2 : ℝ) := by simpa only [Set.uIcc_of_le hb'] using ht
    have hst : Real.sin (π*t) ≠ 0 := ne_of_gt (by nlinarith [hs t ht'])
    change (1 / Real.sin (π*t)) * Real.sin (c*t) = _
    have hi := kernelDirichlet_mul_sin N t
    dsimp [c]
    rw [← hi]
    field_simp
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs] at hξb
  have hsb : 2*b ≤ Real.sin (π*b) := hs b ⟨le_rfl, hb'⟩
  have hrec : 1 / Real.sin (π*b) ≤ 1 / (2*b) :=
    one_div_le_one_div_of_le (by positivity) hsb
  have hi : |∫ t in b..(1/2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 1/(2*b) * (2/c) := by
    exact hξb.trans (mul_le_mul hrec (sine_integral_bound c b ξ hc)
      (abs_nonneg _) (by positivity))
  dsimp only []
  rw [abs_mul, abs_two]
  have hpi : 1 ≤ π := le_trans (by norm_num : (1:ℝ) ≤ 3) Real.pi_gt_three.le
  have hn : (N : ℝ) + 1 ≤ c := by dsimp [c]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hrec' := one_div_le_one_div_of_le (by positivity : 0 < (N : ℝ)+1) hn
  have he : 2 * (1 / (2*b) * (2/c)) = 2/b * (1/c) := by field_simp
  calc
    _ ≤ 2 * (1/(2*b) * (2/c)) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = 2/b * (1/c) := he
    _ ≤ 2/b * (1/((N:ℝ)+1)) := mul_le_mul_of_nonneg_left hrec' (by positivity)
    _ = _ := by field_simp

/-- The symmetric finite kernel mass has a uniform absolute bound. -/
theorem kernelMass_bounded (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 := by
  by_cases hN : N = 0
  · subst N
    rw [kernelMass_zero, abs_le]
    constructor <;> linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  by_cases hbd : δ ≤ b
  · have hh := kernelMass_decay b N hb hb'
    have hbn : 1 ≤ b * ((N : ℝ) + 1) := by
      have hd : δ * ((N : ℝ) + 1) = 1 := by dsimp [δ]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ (N : ℝ)+1)]
    have hh' : 2 / (b * ((N : ℝ) + 1)) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).2; linarith
    linarith
  · have hbd' : b ≤ δ := le_of_not_ge hbd
    have hint (x y : ℝ) : IntervalIntegrable ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) volume x y :=
      (kernelDirichlet_continuous N).intervalIntegrable _ _
    have he : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = 2 * (∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t) + (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N := by
      dsimp only []
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint b δ) (hint δ (1/2))]
      ring
    have hi : |∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 3 * ((N : ℝ)+1) * (δ-b) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := b) (b := δ) (fun t _ => (show ‖(fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t‖ ≤ 3*((N:ℝ)+1) by
          simpa only [Real.norm_eq_abs] using kernelDirichlet_abs_le N t))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbd')] using hh
    have hm : |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N| ≤ 2 := by
      have hh := kernelMass_decay δ N hδ hδ'
      have hd : δ * ((N : ℝ) + 1) = 1 := by dsimp [δ]; field_simp
      simpa only [hd, div_one] using hh
    have hd : ((N : ℝ)+1) * δ = 1 := by dsimp [δ]; field_simp
    rw [he]
    calc
      _ ≤ |2 * (∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t)| + |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N| := abs_add_le _ _
      _ ≤ 2 * (3*((N:ℝ)+1)*(δ-b)) + 2 := by
        rw [abs_mul, abs_two]
        nlinarith
      _ ≤ 8 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (N:ℝ)+1) hb.le]

/-- The symmetric finite kernel mass has both uniform size and endpoint decay. -/
theorem kernelMass_min_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  apply le_min
  · simpa using kernelMass_bounded b N hb hb'
  · have hh := kernelMass_decay b N hb hb'
    have hp : 0 ≤ 1 / (b * ((N : ℝ)+1)) := by positivity
    have he : 2 / (b * ((N:ℝ)+1)) = 2 * (1 / (b * ((N:ℝ)+1))) := by ring
    rw [he] at hh
    linarith

/-- Adding a frequency adds its two equal Fourier coefficients to the mass. -/
theorem kernelMass_succ (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b (N+1) = (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N + 2 * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (N+1 : ℕ) := by
  have hd (t : ℝ) : (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) (N+1) t = (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t +
      2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t) := by
    dsimp only []
    rw [Finset.sum_range_succ]
    ring
  have hc : (2*π*((N+1:ℕ):ℝ)) ≠ 0 := by positivity
  have hcos := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
    (2*π*((N+1:ℕ):ℝ)) (a := b) (b := (1/2:ℝ))
  rw [integral_cos] at hcos
  have he : 2*π*((N+1:ℕ):ℝ)*(1/2:ℝ) = ((N+1:ℕ):ℝ)*π := by ring
  rw [he, Real.sin_nat_mul_pi] at hcos
  have hik : IntervalIntegrable ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) volume b (1/2:ℝ) :=
    (kernelDirichlet_continuous N).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun t : ℝ => 2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t)) volume b (1/2:ℝ) :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t))).intervalIntegrable _ _
  have hkb : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (N+1 : ℕ) = -Real.sin (2*π*((N+1:ℕ):ℝ)*b) / (π*((N+1:ℕ):ℝ)) := by
    simp [Nat.cast_add, Nat.cast_one, show (N:ℤ)+1 ≠ 0 by omega, neg_div]
  dsimp only []
  simp_rw [hd]
  have hkb2 := hkb; dsimp only [] at hkb2; rw [intervalIntegral.integral_add hik hic, intervalIntegral.integral_const_mul, hkb2]
  have hn : (π*((N+1:ℕ):ℝ)) ≠ 0 := by positivity
  field_simp
  nlinarith [hcos]

/-- The mass is exactly the finite symmetric coefficient sum. -/
theorem kernelMass_eq_sum (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ) := by
  induction N with
  | zero => simp [kernelMass_zero]; ring
  | succ N ih => rw [kernelMass_succ, Finset.sum_range_succ, ih]; ring

/-- A symmetric finite sum of the paper's kernel has endpoint decay. -/
theorem kernel_symmetric_sum_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ)| ≤
      8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [← kernelMass_eq_sum]
  exact kernelMass_min_bound b N hb hb'








/-- PROVED. Swap of the two sums and the triangle inequality. -/
theorem kernel_sum_swap (X Y z b : ℝ) (n : ℕ) :
    |∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
          (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
      ∑ m2 ∈ squareWindow Y, |f2Weight z (m2 : ℝ)| * |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2| := by
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun m2 _ => ?_))
  rw [← abs_mul]; dsimp only []; rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m1 _ => ?_
  ring



/-- PROVED. Spacing of squares: (m' - m) 2m at most m'^2 - m^2 for m at most m'. -/
theorem sq_gap (m m' : ℕ) (h : m ≤ m') :
    ((m' : ℝ) - m) * (2 * m) ≤ (m' : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
  nlinarith [sq_nonneg ((m' : ℝ) - m)]

/-- PROVED. The decay weight is at most one. -/
theorem edgeDecay_le_one (X Y b : ℝ) (n m2 : ℕ) : (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 ≤ 1 :=
  min_le_left _ _

/-- PROVED. The decay weight is nonnegative for b at least zero. -/
theorem edgeDecay_nonneg (X Y b : ℝ) (n m2 : ℕ) (hb : 0 ≤ b) : 0 ≤ (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
  dsimp only []
  refine le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hb ?_))
  exact add_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) zero_le_one

/-- PROVED. Product to sum: 2 sin x sin y = cos (x - y) - cos (x + y). -/
theorem two_sin_mul_sin (x y : ℝ) : 2 * Real.sin x * Real.sin y =
    Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- PROVED. Telescoping: 2 sin x times the sum over j below N of sin 2 (M + j) x equals
cos (2M - 1) x minus cos (2 (M + N) - 1) x. -/
theorem two_sin_mul_sum_sin (x M : ℝ) (N : ℕ) :
    2 * Real.sin x * ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x) =
      Real.cos ((2 * M - 1) * x) - Real.cos ((2 * (M + N) - 1) * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, two_sin_mul_sin]
    have h1 : x - 2 * (M + N) * x = -((2 * (M + N) - 1) * x) := by ring
    have h2 : x + 2 * (M + N) * x = (2 * (M + ((N + 1 : ℕ) : ℝ)) - 1) * x := by
      push_cast; ring
    rw [h1, h2, Real.cos_neg]; ring

/-- PROVED. Abel summation input: |sin x| times |sum over j below N of sin 2 (M + j) x| is at
most one. With x = pi b this bounds partial sums of sin 2 pi k b by 1/sin pi b. -/
theorem abs_sin_mul_sum_le (x M : ℝ) (N : ℕ) :
    |Real.sin x| * |∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x)| ≤ 1 := by
  have h := two_sin_mul_sum_sin x M N
  set S := ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x)
  have hb : |2 * Real.sin x * S| ≤ 2 := by
    rw [h, abs_le]
    have a1 := Real.neg_one_le_cos ((2 * M - 1) * x)
    have a2 := Real.cos_le_one ((2 * M - 1) * x)
    have a3 := Real.neg_one_le_cos ((2 * (M + N) - 1) * x)
    have a4 := Real.cos_le_one ((2 * (M + N) - 1) * x)
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_two] at hb
  linarith

/-- PROVED. Partial sums of sin 2 pi k b over any run of consecutive k are at most 1/(2b) for
0 < b at most 1/2, by abs_sin_mul_sum_le and Jordan's inequality sin pi b at least 2b. -/
theorem abs_sum_sin_le (b M : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * (π * b))| ≤ 1 / (2 * b) := by
  have hpi := Real.pi_pos
  have hs : 2 * b ≤ Real.sin (π * b) := by
    have h0 := Real.mul_le_sin (x := π * b) (by positivity) (by nlinarith)
    have e : 2 / π * (π * b) = 2 * b := by field_simp
    linarith
  have h := abs_sin_mul_sum_le (π * b) M N
  set S := ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * (π * b))
  rw [abs_of_pos (by linarith : 0 < Real.sin (π * b))] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg S)]

/-- PROVED. The kernel at zero is 1 - 2b. -/
theorem Kb_zero (b : ℝ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 = 1 - 2 * b := by
  simp

/-- PROVED. Away from zero the kernel is -sin(2 pi k b)/(pi k), of size at most 1/(pi |k|). -/
theorem Kb_abs_le (b : ℝ) (k : ℤ) (hk : k ≠ 0) : |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k| ≤ 1 / (π * |(k : ℝ)|) := by
  have hpi := Real.pi_pos
  have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have e : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k = -(Real.sin (2 * π * (k : ℝ) * b) / (π * (k : ℝ))) := by
    simp [hk]
  rw [e, abs_neg, abs_div, abs_mul, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)




/-- PROVED. For e at most z0 at most sqrt u, the integral of 1/(t log t log(u/t)) over
[z0, sqrt u] is at most 1/log z0. -/
theorem f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  set L := Real.log z0
  set M := Real.log (Real.sqrt u)
  have hLM : 0 < L * M := by nlinarith
  have hpt : ∀ t ∈ Set.Icc z0 (Real.sqrt u),
      1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (L * M) * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    have h1 : L ≤ Real.log t := Real.log_le_log hz0 ht.1
    have hut : Real.sqrt u ≤ u / t := by
      rw [le_div_iff₀ ht0]
      have hs := Real.mul_self_sqrt hu.le
      nlinarith [ht.2]
    have h2 : M ≤ Real.log (u / t) := Real.log_le_log hsu hut
    have hk : t * L * M ≤ t * Real.log t * Real.log (u / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) h2 (by linarith)
        (mul_nonneg ht0.le (by linarith))
    calc 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (t * L * M) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) hk
      _ = 1 / (L * M) * (1 / t) := by field_simp
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (L * M) * (1 / t)) MeasureTheory.volume
      z0 (Real.sqrt u) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hzu] at hx
    exact ne_of_gt (lt_of_lt_of_le hz0 hx.1)
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) ≤ 1 / L := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hLM (by linarith)]
    nlinarith
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg zero_le_one (by linarith)

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is at most 2. -/
theorem f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    f2Weight z0 u ≤ 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  have h1 : 1 / Real.log u ≤ 1 := by rw [div_le_one (by linarith)]; exact hlu
  have h2 : 1 / Real.log z0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
  have h3 := f2_integral_le z0 u hz hzu
  unfold f2Weight
  linarith

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is nonnegative. -/
theorem f2Weight_nonneg (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    0 ≤ f2Weight z0 u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  unfold f2Weight
  refine add_nonneg (div_nonneg zero_le_one (by linarith)) ?_
  refine intervalIntegral.integral_nonneg hzu (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
  have h1 : 1 ≤ Real.log t := hL.trans (Real.log_le_log hz0 ht.1)
  have hut : Real.sqrt u ≤ u / t := by
    rw [le_div_iff₀ ht0]
    have hs := Real.mul_self_sqrt hu.le
    nlinarith [ht.2]
  have h2 : 1 ≤ Real.log (u / t) := (hL.trans hM).trans (Real.log_le_log hsu hut)
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))

/-- PROVED. |f2Weight z0 u| at most 2 for e at most z0 at most sqrt u. -/
theorem abs_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    |f2Weight z0 u| ≤ 2 := by
  rw [abs_of_nonneg (f2Weight_nonneg z0 u hz hzu)]
  exact f2Weight_le_two z0 u hz hzu

/-- PROVED. Square counting: if s at most m < m' and m^2, m'^2 lie in [A, A + H), then
(m' - m) 2s < H. -/
theorem square_gap_window (s A H : ℝ) (m m' : ℕ) (hs : s ≤ m) (hmm : m ≤ m')
    (hA : A ≤ (m : ℝ) ^ 2) (hH : (m' : ℝ) ^ 2 < A + H) :
    ((m' : ℝ) - m) * (2 * s) < H := by
  have h := sq_gap m m' hmm
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have h3 : ((m' : ℝ) - m) * (2 * s) ≤ ((m' : ℝ) - m) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith



/-- PROVED. If every m in S has s at most m and m^2 in [A, A + H), with s > 0 and H at least 0,
then S has at most H/(2s) + 1 elements. -/
theorem card_squares_window (s A H : ℝ) (hs : 0 < s) (hH : 0 ≤ H) (S : Finset ℕ)
    (hS : ∀ m ∈ S, s ≤ m ∧ A ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < A + H) :
    (S.card : ℝ) ≤ H / (2 * s) + 1 := by
  have hq : 0 ≤ H / (2 * s) := div_nonneg hH (by linarith)
  rcases S.eq_empty_or_nonempty with h | hne
  · subst h; simp only [Finset.card_empty, Nat.cast_zero]; linarith
  set m0 := S.min' hne
  have hm0 := hS m0 (S.min'_mem hne)
  have hsub : S ⊆ Finset.Icc m0 (m0 + ⌊H / (2 * s)⌋₊) := by
    intro m hm
    have hle : m0 ≤ m := S.min'_le m hm
    have hg := square_gap_window s A H m0 m hm0.1 hle hm0.2.1 (hS m hm).2.2
    rw [Finset.mem_Icc]
    refine ⟨hle, ?_⟩
    have h1 : ((m : ℝ) - m0) ≤ H / (2 * s) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : m - m0 ≤ ⌊H / (2 * s)⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hle]; exact h1)
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, show m0 + ⌊H / (2 * s)⌋₊ + 1 - m0 = ⌊H / (2 * s)⌋₊ + 1 by omega] at hc
  have hf := Nat.floor_le hq
  have hc' : (S.card : ℝ) ≤ ((⌊H / (2 * s)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  linarith

/-- Parameter step of P0088 page 11: for x at least 3 there is J at most 3 log x
with x below 2^J, the number of dyadic ranges of d. -/
theorem dyadic_count {x : ℝ} (hx : 3 ≤ x) :
    ∃ J : ℕ, x < (2 : ℝ) ^ J ∧ (J : ℝ) ≤ 3 * Real.log x := by
  have hX1 : 1 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⌊Real.logb 2 x⌋₊ + 1, ?_, ?_⟩
  · have h1 : Real.logb 2 x < ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
  · push_cast
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hX1.le
    have h1 : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlb
    have h2 : Real.logb 2 x ≤ 2 * Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    linarith
/-- P0088 page 2 display 5: the square root window has at most Y^(1/2) + 1 members. -/
theorem squareWindow_card_le (Y : ℝ) :
    ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
  have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    unfold squareWindow
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h' : ((squareWindow Y).card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (Real.sqrt_nonneg Y)]


/-- The kernel is even in its integer index. -/
theorem Kb_even (b : ℝ) (k : ℤ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-k) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k := by
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk, mul_neg, Real.sin_neg, neg_div_neg_eq]


/-- The increment of the finite primitive is the paper kernel. -/
theorem kernelPrimitive_step (b : ℝ) (k : ℤ) :
    (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (k+1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
  by_cases hk : 0 ≤ k
  · have hkp : 0 ≤ k+1 := by omega
    have he : (k+1).toNat = k.toNat+1 := by omega
    have he' : (k+1) = (k.toNat+1 : ℕ) := by omega
    simp only [ite_eq_left hk, ite_eq_left hkp, he]
    have hks := kernelMass_succ b k.toNat; dsimp only [] at hks; rw [hks, he']
    ring
  · by_cases hkm : k = -1
    · subst k
      norm_num [kernelMass_zero]
      ring
    · have hkp : ¬0 ≤ k+1 := by omega
      have he : (-k-1).toNat = (- (k+1)-1).toNat+1 := by omega
      have he' : -(k+1) = ((- (k+1)-1).toNat+1 : ℕ) := by omega
      simp only [ite_eq_right hk, ite_eq_right hkp, he]
      have hks := kernelMass_succ b ((-(k+1)-1).toNat); dsimp only [] at hks; rw [hks]
      have hkb : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b ((- (k+1)-1).toNat+1 : ℕ) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
        rw [← he', Kb_even]
      dsimp only [] at hkb; rw [hkb]
      ring

/-- The finite primitive has uniform size at most four. -/
theorem kernelPrimitive_bounded (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 := by
  dsimp only []
  split_ifs with hk <;> simp only [abs_div, abs_neg, abs_two]
  · linarith [kernelMass_bounded b k.toNat hb hb']
  · linarith [kernelMass_bounded b (-k-1).toNat hb hb']

/-- The primitive decays with its distance from zero. -/
theorem kernelPrimitive_decay (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 2 / (b * (|(k : ℝ)| + 1)) := by
  by_cases hk : 0 ≤ k
  · have hkR : 0 ≤ (k:ℝ) := by exact_mod_cast hk
    have he : (k.toNat : ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    dsimp only []
    rw [ite_eq_left hk, abs_div, abs_two, abs_of_nonneg hkR]
    have hh := kernelMass_decay b k.toNat hb hb'
    rw [he] at hh
    have hp : 0 ≤ 2/(b*((k:ℝ)+1)) := by positivity
    linarith
  · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he : ((-k-1).toNat : ℝ) = -(k:ℝ)-1 := by
      have hh : ((-k-1).toNat : ℤ) = -k-1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hh
    dsimp only []
    rw [ite_eq_right hk, abs_div, abs_neg, abs_two, abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
    have hh := kernelMass_decay b (-k-1).toNat hb hb'
    rw [he] at hh
    have hd : -(k:ℝ)-1+1 = -(k:ℝ) := by ring
    rw [hd] at hh
    calc
      _ ≤ (2 / (b * -(k:ℝ))) / 2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = 1 / (b * -(k:ℝ)) := by ring
      _ ≤ 2 / (b * (-(k:ℝ)+1)) := by
        apply (div_le_div_iff₀ (mul_pos hb (by linarith)) (mul_pos hb (by linarith))).2
        nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ -(k:ℝ)-1)]

/-- The finite primitive has both uniform size and endpoint decay. -/
theorem kernelPrimitive_min_bound (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1 / (b * (|(k:ℝ)|+1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using kernelPrimitive_bounded b k hb hb'
  · have hh := kernelPrimitive_decay b k hb hb'
    have he : 2/(b*(|(k:ℝ)|+1)) = 2*(1/(b*(|(k:ℝ)|+1))) := by ring
    rw [he] at hh
    have hp : 0 ≤ 1/(b*(|(k:ℝ)|+1)) := by positivity
    linarith

/-- The kernel sum on any finite consecutive block telescopes. -/
theorem kernel_sum_range (b : ℝ) (s : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N-1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hh := kernelPrimitive_step b (s+N-1)
    have he : s+(N:ℤ)-1+1 = s+N := by ring
    rw [he] at hh
    have he' : s+((N+1:ℕ):ℤ)-1 = s+N := by push_cast; ring
    rw [he']
    linarith

/-- Weighted kernel sums obey finite summation by parts. -/
theorem kernel_weighted_range (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) -
        ∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i) := by
  have h := Finset.sum_range_by_parts w (fun i : ℕ => (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)) (N+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  simp_rw [kernel_sum_range] at h
  have he (i : ℕ) : s+((i+1:ℕ):ℤ)-1 = s+i := by push_cast; ring
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_range_sub] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

/-- Weighted finite kernel sums cost endpoint mass plus weight variation. -/
theorem kernel_weighted_range_bound (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hw : ∀ i ≤ N, 0 ≤ w i)
    (hm : ∀ i < N, w (i+1) ≤ w i) (E : ℝ) (_hE : 0 ≤ E)
    (hlo : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| ≤ E) (hhi : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)| ≤ E) :
    |∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)| ≤
      (w N + w 0) * E + 4 * (w 0 - w N) := by
  dsimp only []; rw [kernel_weighted_range]
  have hv : |∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| ≤
      4 * (w 0 - w N) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, 4 * (w i - w (i+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hm i (Finset.mem_range.mp hi)))]
        have hh := kernelPrimitive_bounded b (s+i) hb hb'
        nlinarith [hm i (Finset.mem_range.mp hi)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  calc
    _ ≤ |w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| +
      |∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1))
          (∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)))
    _ ≤ (w N + w 0) * E + 4 * (w 0 - w N) := by
      have hh := norm_sub_le (w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)) (w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1))
      simp only [Real.norm_eq_abs] at hh
      rw [abs_mul, abs_mul, abs_of_nonneg (hw N le_rfl), abs_of_nonneg (hw 0 (Nat.zero_le N))] at hh
      nlinarith [mul_le_mul_of_nonneg_left hlo (hw 0 (Nat.zero_le N)),
        mul_le_mul_of_nonneg_left hhi (hw N le_rfl)]

/-- Moving a primitive endpoint by at most one costs only a fixed constant. -/
theorem kernelPrimitive_near_bound (b r : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : |r-(k:ℝ)| ≤ 1) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1/(b*(|r|+1))) := by
  have hdist : |r| ≤ |(k:ℝ)|+1 := by
    have hh := abs_add_le (r-(k:ℝ)) (k:ℝ)
    have he : r-(k:ℝ)+(k:ℝ) = r := by ring
    rw [he] at hh
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using kernelPrimitive_bounded b k hb hb'
  · have hh := kernelPrimitive_decay b k hb hb'
    calc
      _ ≤ 2/(b*(|(k:ℝ)|+1)) := hh
      _ ≤ 4/(b*(|r|+1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg hb.le (abs_nonneg (k:ℝ))]
      _ = _ := by ring

/-- The logarithmic weight varies by at most relative interval length. -/
theorem reciprocal_log_variation (u v : ℝ) (hu : 0 < u) (hu1 : 1 ≤ Real.log u)
    (huv : u ≤ v) :
    1/Real.log u - 1/Real.log v ≤ (v-u)/u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hlog : Real.log u ≤ Real.log v := Real.log_le_log hu huv
  have hlp : 0 < Real.log u := by linarith
  have hlvp : 0 < Real.log v := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu)] at hh
  have he : 1/Real.log u - 1/Real.log v =
      (Real.log v-Real.log u)/(Real.log u * Real.log v) := by field_simp
  rw [he]
  calc
    _ ≤ Real.log v-Real.log u := by
      apply (div_le_iff₀ (mul_pos hlp hlvp)).2
      have hd : 1 ≤ Real.log u * Real.log v := by nlinarith
      nlinarith
    _ ≤ v/u-1 := hh
    _ = _ := by field_simp

/-- The real window endpoints control the logarithmically weighted kernel sum. -/
theorem inner_window_elementary (X Y b : ℝ) (n m2 : ℕ)
    (hX : 16 ≤ X) (hL : 2 ≤ Real.log X) (hY : 0 < Y) (hYX : Y ≤ X/2)
    (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2| ≤ 32 * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X + Y/X) := by
  classical
  let a : ℕ := ⌈X-Y⌉₊
  let z : ℕ := ⌈X⌉₊
  have hX0 : 0 < X := by linarith
  have hXY : 0 ≤ X-Y := by linarith
  have ha : X-Y ≤ (a:ℝ) := Nat.le_ceil _
  have ha' : (a:ℝ) < X-Y+1 := Nat.ceil_lt_add_one hXY
  have hz : X ≤ (z:ℝ) := Nat.le_ceil _
  have hz' : (z:ℝ) < X+1 := Nat.ceil_lt_add_one hX0.le
  have haz : a ≤ z := Nat.ceil_mono (by linarith : X-Y ≤ X)
  have he0 : 0 ≤ (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := edgeDecay_nonneg _ _ _ _ _ hb.le
  have hR : 0 ≤ 32 * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X + Y/X) := by positivity
  by_cases he : a = z
  · dsimp only []
    rw [Task556d.primeWindow_eq_Ico]
    change |∑ _ ∈ Finset.Ico a z, _| ≤ _
    simp only [he, Finset.Ico_self, Finset.sum_empty, abs_zero]
    exact hR
  let N : ℕ := z-a-1
  have hNz : a+N+1 = z := by dsimp [N]; omega
  have hN : z-a = N+1 := by omega
  have ha0 : 0 < (a:ℝ) := by linarith
  have hlast : (a:ℝ)+(N:ℝ) < X := by
    have hh : (a:ℝ)+(N:ℝ)+1 = (z:ℝ) := by exact_mod_cast hNz
    linarith
  have hloga : Real.log X / 2 ≤ Real.log (a:ℝ) := by
    have hh := Real.log_le_log (by positivity : 0 < X/2) (by linarith : X/2 ≤ (a:ℝ))
    rw [Real.log_div (ne_of_gt hX0) (by norm_num)] at hh
    have h2 : Real.log 2 ≤ 1 := by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    linarith
  have hloga1 : 1 ≤ Real.log (a:ℝ) := by linarith
  let w : ℕ → ℝ := fun i => 1 / Real.log ((a:ℝ)+i)
  have hwlog (i : ℕ) : 1 ≤ Real.log ((a:ℝ)+i) := by
    have hh := Real.log_le_log ha0 (show (a:ℝ) ≤ (a:ℝ)+i by exact le_add_of_nonneg_right (Nat.cast_nonneg i))
    linarith
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact div_nonneg zero_le_one (by linarith [hwlog i])
  have hwL (i : ℕ) : w i ≤ 2/Real.log X := by
    have hh := Real.log_le_log ha0 (show (a:ℝ) ≤ (a:ℝ)+i by exact le_add_of_nonneg_right (Nat.cast_nonneg i))
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith [hwlog i]) (by linarith : 0 < Real.log X)).2
    linarith
  have hwm (i : ℕ) : w (i+1) ≤ w i := by
    dsimp [w]
    apply one_div_le_one_div_of_le (by linarith [hwlog i])
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hv : w 0 - w N ≤ 2*Y/X := by
    have hh := reciprocal_log_variation (a:ℝ) ((a:ℝ)+N) ha0 hloga1 (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    dsimp [w]
    simp only [Nat.cast_zero, add_zero]
    apply hh.trans
    apply (div_le_div_iff₀ ha0 hX0).2
    have hn : 0 ≤ (N:ℝ) := by positivity
    have hNY : (N:ℝ) ≤ Y := by linarith
    nlinarith
  let s : ℤ := -(n:ℤ)+((m2^2:ℕ):ℤ)+a
  let rlo : ℝ := -(n:ℝ)+(m2:ℝ)^2+(X-Y)
  let rhi : ℝ := -(n:ℝ)+(m2:ℝ)^2+X
  have heD : (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 = min 1 (1/(b*(min |rlo| |rhi|+1))) := by
    dsimp only []
    have hlo : (n:ℝ)-(m2:ℝ)^2-(X-Y) = -rlo := by dsimp [rlo]; ring
    have hhi : (n:ℝ)-(m2:ℝ)^2-X = -rhi := by dsimp [rhi]; ring
    rw [hlo, hhi, abs_neg, abs_neg]
  have hbound (r : ℝ) (k : ℤ) (hr : |r-(k:ℝ)| ≤ 1) (hd : min |rlo| |rhi| ≤ |r|) :
      |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply (kernelPrimitive_near_bound b r k hb hb' hr).trans
    rw [heD]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply min_le_min_left
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hlo : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply hbound rlo (s-1) _ (min_le_left _ _)
    have he : rlo-((s-1:ℤ):ℝ) = X-Y-(a:ℝ)+1 := by dsimp [rlo,s]; push_cast; ring
    rw [he, abs_le]
    constructor <;> linarith
  have hhi : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply hbound rhi (s+N) _ (min_le_right _ _)
    have he : rhi-((s+N:ℤ):ℝ) = X-((a:ℝ)+N) := by dsimp [rhi,s]; push_cast; ring
    rw [he, abs_le]
    have hh : (a:ℝ)+(N:ℝ)+1 = (z:ℝ) := by exact_mod_cast hNz
    constructor <;> linarith
  have hh := kernel_weighted_range_bound b s w N hb hb' (fun i _ => hw i)
    (fun i _ => hwm i) (4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2) (by positivity) hlo hhi
  have hsum : (fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2 = ∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) := by
    dsimp only []
    rw [Task556d.primeWindow_eq_Ico, Finset.sum_Ico_eq_sum_range]
    change (∑ i ∈ Finset.range (z-a), _) = _
    rw [hN]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w, s, a]
    push_cast
    ring_nf
  rw [hsum]
  apply hh.trans
  have hcoeff : w N + w 0 ≤ 4/Real.log X := by
    calc
      _ ≤ 2/Real.log X + 2/Real.log X := add_le_add (hwL N) (hwL 0)
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ 4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2)
  have he : 4/Real.log X * (4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2) = 16*((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X) := by ring
  rw [he] at hprod
  rw [mul_div_assoc] at hv
  nlinarith [div_nonneg he0 (by linarith : 0 ≤ Real.log X), div_nonneg hY.le hX0.le]


/-- P0088 page 7 before display 27. The unchanged inner estimate follows from the
finite primitive and logarithmic weight variation, with constant 32. -/
theorem inner_window_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n m2 : ℕ,
        m2 ∈ squareWindow (windowY X ε) →
        |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2| ≤
          C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 / Real.log X + windowY X ε / X) := by
  intro B hB ε hε hε'
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have e2 := (isLittleO_log_rpow_rpow_atTop (3*B)
    (by norm_num : (0:ℝ) < 7/12)).bound (by norm_num : (0:ℝ) < 1/2)
  have e3 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (5/12-ε/2) :=
    (tendsto_rpow_atTop (by linarith : (0:ℝ) < 5/12-ε/2)).eventually_ge_atTop 2
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨32, max 16 X1, by norm_num, ?_⟩
  intro X hX q hq1 hqP n m2 hm2
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL, hsmall, hpow⟩ := hbig X ((le_max_right _ _).trans hX)
  let P : ℝ := Real.log X ^ B
  let Y : ℝ := windowY X ε
  have hL0 : 0 < Real.log X := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hYhalf : Y ≤ X/2 := by
    have he : Y * X ^ (5/12-ε/2) = X := by
      dsimp [Y, windowY]
      rw [← Real.rpow_add hX0]
      rw [show 7/12+ε/2+(5/12-ε/2) = (1:ℝ) by ring, Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_left hpow hY0.le
    rw [he] at hh
    linarith
  have hYlo : X ^ (7/12:ℝ) ≤ Y := by
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP3 : P ^ 3 = Real.log X ^ (3*B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hPY : P ^ 3 ≤ Y/2 := by
    rw [hP3]
    change ‖Real.log X ^ (3*B)‖ ≤ (1/2:ℝ) * ‖X ^ (7/12:ℝ)‖ at hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 _), abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hsmall
    linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hbEq : (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q = P^3/((q:ℝ)*Y) := by
    dsimp only []
    change (Y * P ^ (-2:ℤ) / P)⁻¹ / q = _
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hb : 0 < (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q := by rw [hbEq]; positivity
  have hb' : (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q ≤ 1/2 := by
    rw [hbEq]
    apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)*Y)).2
    nlinarith [mul_le_mul_of_nonneg_right hq1' hY0.le]
  exact inner_window_elementary X Y ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 hX16 hL hY0 hYhalf hb hb'



/-- P0088 page 7 before display 27: a dyadic majorant for one edge weight. -/
theorem edge_dyadic_majorant (b d Y : ℝ) (J : ℕ) (hb : 0 < b) (hb1 : b ≤ 1)
    (_hd : 0 ≤ d) (hY : 0 < Y) (hJ : Y < (2 : ℝ) ^ J) :
    min 1 (1 / (b * (d + 1))) ≤
      (if d < b⁻¹ then 1 else 0) +
      (∑ j ∈ Finset.range J, if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
      1 / (b * Y) := by
  classical
  have hsum : 0 ≤ ∑ j ∈ Finset.range J,
      if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> positivity
  have hinit : 0 ≤ (if d < b⁻¹ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have htail : 0 ≤ 1 / (b * Y) := by positivity
  by_cases hsmall : d < b⁻¹
  · rw [if_pos hsmall]
    exact (min_le_left _ _).trans (by linarith)
  by_cases hfar : (2 : ℝ) ^ J / b ≤ d
  · have hdY : Y ≤ d := by
      have hp0 : 0 ≤ (2 : ℝ) ^ J := by positivity
      have hp : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ J / b := (le_div_iff₀ hb).mpr (by nlinarith)
      exact hJ.le.trans (hp.trans hfar)
    have hrec : 1 / (b * (d + 1)) ≤ 1 / (b * Y) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    exact (min_le_right _ _).trans (hrec.trans (by linarith))
  have hbd : 1 ≤ b * d := by
    have := (le_of_not_gt hsmall)
    have : 1 / b ≤ d := by simpa only [one_div] using this
    exact (div_le_iff₀ hb).mp this |>.trans_eq (by ring)
  have hbdJ : b * d < (2 : ℝ) ^ J := by
    have := (not_le.mp hfar)
    have := (lt_div_iff₀ hb).mp this
    nlinarith
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hbd (by norm_num : (1 : ℝ) < 2)
  have hjJ : j < J := by
    by_contra h
    have hh : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hcond : d < (2 : ℝ) ^ (j + 1) / b := by
    rw [lt_div_iff₀ hb]
    nlinarith
  have hw : min 1 (1 / (b * (d + 1))) ≤ (1 / 2 : ℝ) ^ j := by
    refine (min_le_right _ _).trans ?_
    have hden : (2 : ℝ) ^ j ≤ b * (d + 1) := by linarith
    have hh := one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) j) hden
    simpa only [one_div_pow, one_pow] using hh
  have hterm : (1 / 2 : ℝ) ^ j ≤
      ∑ i ∈ Finset.range J, if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0 := by
    have hh := Finset.single_le_sum
      (f := fun i : ℕ => if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0)
      (fun i hi => by split_ifs <;> positivity) (Finset.mem_range.mpr hjJ)
    simpa only [if_pos hcond] using hh
  linarith

/-- P0088 page 7 before display 27: one edge summed over the square window. -/
theorem square_edge_sum_le (Y b r : ℝ) (J : ℕ) (hY : 1 ≤ Y)
    (hb : 0 < b) (hb1 : b ≤ 1) (hJ : Y < (2 : ℝ) ^ J) :
    (∑ m ∈ squareWindow Y,
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r| + 1)))) ≤
      (4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3 := by
  classical
  set R := Real.sqrt Y with hR
  set S := squareWindow Y with hSdef
  let d : ℕ → ℝ := fun m => |(m : ℝ) ^ 2 - r|
  have hY0 : 0 < Y := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hY
    simpa only [Real.sqrt_one] using hh
  have hR2 : R * R = Y := Real.mul_self_sqrt hY0.le
  have hcard : ∀ T : ℝ, 0 ≤ T →
      ((S.filter (fun m => d m < T)).card : ℝ) ≤ 2 * T / R + 1 := by
    intro T hT
    have hh := card_squares_window (R / 2) (r - T) (2 * T)
      (by linarith) (by linarith) (S.filter (fun m => d m < T)) (fun m hm => ?_)
    · have he : 2 * (R / 2) = R := by ring
      rwa [he] at hh
    · obtain ⟨hmS, hmT⟩ := Finset.mem_filter.mp hm
      have hmwin := (Finset.mem_filter.mp hmS).2
      have hd := abs_lt.mp hmT
      exact ⟨hmwin.1, by linarith [hd.1], by linarith [hd.2]⟩
  have hScard : (S.card : ℝ) ≤ 2 * R := by
    have hsub : S ⊆ Finset.range (⌊R⌋₊ + 1) := fun m hm => (Finset.mem_filter.mp hm).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_range] at hh
    have hh' : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hh
    have hf := Nat.floor_le hR0.le
    linarith
  have sum_ind (T v : ℝ) :
      (∑ m ∈ S, if d m < T then v else 0) = ((S.filter (fun m => d m < T)).card : ℝ) * v := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hinner : ((S.filter (fun m => d m < b⁻¹)).card : ℝ) ≤ 2 / (b * R) + 1 := by
    have hh := hcard b⁻¹ (by positivity)
    convert hh using 1
    field_simp
  have hdyadic : ∀ j : ℕ,
      ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j ≤
        4 / (b * R) + (1 / 2 : ℝ) ^ j := by
    intro j
    have hh := mul_le_mul_of_nonneg_right
      (hcard ((2 : ℝ) ^ (j + 1) / b) (by positivity)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)
    refine hh.trans (le_of_eq ?_)
    rw [pow_succ, one_div_pow]
    field_simp
    ring
  have hdyadicSum :
      (∑ j ∈ Finset.range J,
        ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) ≤
        4 * (J : ℝ) / (b * R) + 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, (4 / (b * R) + (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum (fun j _ => hdyadic j)
      _ = (J : ℝ) * (4 / (b * R)) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 4 * (J : ℝ) / (b * R) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by ring
      _ ≤ 4 * (J : ℝ) / (b * R) + 2 := add_le_add le_rfl (sum_geometric_two_le J)
  have htail : (S.card : ℝ) / (b * Y) ≤ 2 / (b * R) := by
    refine (div_le_div_of_nonneg_right hScard (by positivity)).trans (le_of_eq ?_)
    field_simp
    nlinarith [hR2]
  calc
    _ ≤ ∑ m ∈ S, ((if d m < b⁻¹ then 1 else 0) +
        (∑ j ∈ Finset.range J, if d m < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
        1 / (b * Y)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact edge_dyadic_majorant b (d m) Y J hb hb1 (abs_nonneg _) hY0 hJ
    _ = ((S.filter (fun m => d m < b⁻¹)).card : ℝ) +
        (∑ j ∈ Finset.range J,
          ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) +
        (S.card : ℝ) / (b * Y) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp_rw [sum_ind]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (2 / (b * R) + 1) + (4 * (J : ℝ) / (b * R) + 2) + 2 / (b * R) :=
      add_le_add (add_le_add hinner hdyadicSum) htail
    _ = (4 * (J : ℝ) + 4) / (b * R) + 3 := by ring

/-- P0088 page 7 before display 27: the two square-window edges. -/
theorem edgeDecay_sum_le (X Y b : ℝ) (n : ℕ) (J : ℕ) (hY : 1 ≤ Y)
    (hb : 0 < b) (hb1 : b ≤ 1) (hJ : Y < (2 : ℝ) ^ J) :
    (∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) ≤
      (8 * (J : ℝ) + 8) / (b * Real.sqrt Y) + 6 := by
  set r1 := (n : ℝ) - (X - Y)
  set r2 := (n : ℝ) - X
  have hterm : ∀ m : ℕ, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m ≤
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1))) +
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1))) := by
    intro m
    have he1 : (n : ℝ) - (m : ℝ) ^ 2 - (X - Y) = -((m : ℝ) ^ 2 - r1) := by dsimp [r1]; ring
    have he2 : (n : ℝ) - (m : ℝ) ^ 2 - X = -((m : ℝ) ^ 2 - r2) := by dsimp [r2]; ring
    dsimp only []
    rw [he1, he2, abs_neg, abs_neg]
    have hpos (r : ℝ) : 0 ≤ min 1 (1 / (b * (|(m : ℝ) ^ 2 - r| + 1))) := by
      apply le_min zero_le_one
      positivity
    by_cases hd : |(m : ℝ) ^ 2 - r1| ≤ |(m : ℝ) ^ 2 - r2|
    · rw [min_eq_left hd]
      linarith [hpos r2]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hd))]
      linarith [hpos r1]
  calc
    _ ≤ ∑ m ∈ squareWindow Y,
        (min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1))) +
        min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1)))) :=
      Finset.sum_le_sum (fun m _ => hterm m)
    _ = (∑ m ∈ squareWindow Y, min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1)))) +
        ∑ m ∈ squareWindow Y, min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1))) :=
      Finset.sum_add_distrib
    _ ≤ ((4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3) +
        ((4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3) :=
      add_le_add (square_edge_sum_le Y b r1 J hY hb hb1 hJ)
        (square_edge_sum_le Y b r2 J hY hb hb1 hJ)
    _ = (8 * (J : ℝ) + 8) / (b * Real.sqrt Y) + 6 := by ring







/-- LEAF: P0088 page 7, the display before 27, kernel_sum_bound step 3, sum over squares. MEDIUM.
Squares near m2 ~ Y^(1/2) are spaced about Y^(1/2) apart, so at most q Y^(1/2)/P^3 + 1 of them
lie within 1/b of an edge, the rest give a harmonic sum of size q Y^(1/2) log Y / P^3, and
|f2Weight| is O(1/log Y); hence the total is O(Y^(1/2) P^(-2)). -/
theorem outer_square_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∀ C : ℝ, 0 < C → ∃ C' X0 : ℝ, 0 < C' ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ∑ m2 ∈ squareWindow (windowY X ε),
            |f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ)| *
              (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 / Real.log X + windowY X ε / X)) ≤
          C' * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε' C hC
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 7 / 96 ∧ 7 / 12 + ε / 2 + δ ≤ 1 :=
    ⟨min (7 / 96) (5 / 12 - ε / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by have := min_le_right (7 / 96 : ℝ) (5 / 12 - ε / 2); linarith⟩
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have e3 := (isLittleO_log_rpow_rpow_atTop (2 * B)
    hδ0).bound (by norm_num : (0 : ℝ) < 1)
  have e4 : ∀ᶠ X : ℝ in Filter.atTop, Real.exp 1 ≤ X ^ (δ : ℝ) :=
    (tendsto_rpow_atTop hδ0).eventually_ge_atTop (Real.exp 1)
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨80 * C, max 9 X1, by positivity, ?_⟩
  intro X hX q hq1 hqP n
  have hX9 : 9 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL1, hP2, habs, he⟩ := hbig X ((le_max_right _ _).trans hX)
  let L := Real.log X
  let P := L ^ B
  let Y := windowY X ε
  let R := Real.sqrt Y
  let T := Y ^ (1 / 4 : ℝ)
  let z := T * P ^ (-2 : ℤ)
  let b := (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q
  change (∑ m ∈ squareWindow Y, |f2Weight z (m : ℝ)| *
      (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X))) ≤ (80 * C) * R * P ^ (-2 : ℤ)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP1 : 1 ≤ P := by dsimp [P, L]; linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hY3 : 3 ≤ Y := by
    have h1 : 3 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : Real.sqrt X ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hY1
    simpa only [Real.sqrt_one] using hh
  have hR2 : R * R = Y := Real.mul_self_sqrt hY0.le
  have hP2eq : P ^ 2 = L ^ (2 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hPsmall : P ^ 2 ≤ X ^ (δ : ℝ) := by
    rw [hP2eq]
    change ‖L ^ (2 * B)‖ ≤ 1 * ‖X ^ (δ : ℝ)‖ at habs
    simpa only [Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 (δ : ℝ)), one_mul] using habs
  have hTlo : X ^ (7 / 48 : ℝ) ≤ T := by
    change X ^ (7 / 48 : ℝ) ≤ (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have heP : Real.exp 1 * P ^ 2 ≤ T := by
    calc
      _ ≤ X ^ (δ : ℝ) * X ^ (δ : ℝ) :=
        mul_le_mul he hPsmall (sq_nonneg P) (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (7 / 48 : ℝ) := by
          rw [← Real.rpow_add hX0]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ T := hTlo
  have hzEq : z = T / P ^ 2 := by simp only [z, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hze : Real.exp 1 ≤ z := by
    rw [hzEq]
    exact (le_div_iff₀ (by positivity : 0 < P ^ 2)).mpr heP
  have hT2 : T ^ 2 = R := by
    dsimp [T, R]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hzsq : z ^ 2 = R / P ^ 4 := by
    rw [hzEq, div_pow, hT2]
    congr 1
    ring
  have hP4 : 2 ≤ P ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 4
    norm_num at hh
    linarith
  have hf2 : ∀ m ∈ squareWindow Y, |f2Weight z (m : ℝ)| ≤ 2 := by
    intro m hm
    have hmwin := (Finset.mem_filter.mp hm).2
    have hzm : z ≤ Real.sqrt (m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [hzsq]
      refine le_trans ?_ hmwin.1
      exact div_le_div_of_nonneg_left hR0.le (by norm_num) hP4
    exact abs_f2Weight_le_two z (m : ℝ) hze hzm
  have hRlo : X ^ (7 / 24 : ℝ) ≤ R := by
    change X ^ (7 / 24 : ℝ) ≤ Real.sqrt (X ^ (7 / 12 + ε / 2))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hPR : P ^ 2 ≤ R := hPsmall.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hRlo)
  have hYP : Y * P ^ 2 ≤ X := by
    calc
      _ ≤ Y * X ^ (δ : ℝ) := mul_le_mul_of_nonneg_left hPsmall hY0.le
      _ = X ^ (7 / 12 + ε / 2 + δ) := by
        change X ^ (7 / 12 + ε / 2) * X ^ (δ : ℝ) = _
        rw [← Real.rpow_add hX0]
      _ ≤ X := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1
          hδ2
  have hP3Y : P ^ 3 ≤ Y := by
    calc
      P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
      _ = (P ^ 2) ^ 2 := by ring
      _ ≤ (X ^ (δ : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg P) hPsmall 2
      _ ≤ X ^ (7 / 48 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
      _ ≤ T := hTlo
      _ ≤ Y := by
        change Y ^ (1 / 4 : ℝ) ≤ Y
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hbEq : b = P ^ 3 / ((q : ℝ) * Y) := by
    dsimp only [b]
    change (Y * P ^ (-2 : ℤ) / P)⁻¹ / q = _
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hb0 : 0 < b := by rw [hbEq]; positivity
  have hb1 : b ≤ 1 := by
    rw [hbEq, div_le_one (by positivity)]
    exact hP3Y.trans (le_mul_of_one_le_left hY0.le hq1')
  have hbY : b * Y = P ^ 3 / (q : ℝ) := by rw [hbEq]; field_simp
  have hscale : 1 / (b * R) ≤ R / P ^ 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < b * R) (by positivity : 0 < P ^ 2)]
    have hh : P ^ 2 ≤ b * Y := by
      rw [hbY, le_div_iff₀ hq0]
      have hmul := mul_le_mul_of_nonneg_right hqP (sq_nonneg P)
      nlinarith
    calc
      1 * P ^ 2 ≤ b * Y := by simpa using hh
      _ = b * (R * R) := by rw [hR2]
      _ = R * (b * R) := by ring
  have hsmall : 1 / L ≤ R / P ^ 2 := by
    have hh : 1 ≤ R / P ^ 2 := (one_le_div (by positivity)).mpr hPR
    have hL1' : 1 ≤ L := hL1
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hL1').trans (by simpa using hh)
  obtain ⟨J, hJ, hJL⟩ := dyadic_count hY3
  have hYX : Y ≤ X := by
    exact (le_mul_of_one_le_right hY0.le (one_le_pow₀ hP1)).trans hYP
  have hlog : Real.log Y ≤ L := Real.log_le_log hY0 hYX
  have hJ32 : 8 * (J : ℝ) + 8 ≤ 32 * L := by linarith
  have hw : (∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) / L ≤ 38 * R / P ^ 2 := by
    have hh := edgeDecay_sum_le X Y b n J hY1 hb0 hb1 hJ
    have hh2 : (8 * (J : ℝ) + 8) / (b * R) + 6 ≤ 32 * L / (b * R) + 6 := by gcongr
    have hh3 := div_le_div_of_nonneg_right (hh.trans hh2) hL0.le
    calc
      _ ≤ (32 * L / (b * R) + 6) / L := hh3
      _ = 32 * (1 / (b * R)) + 6 * (1 / L) := by field_simp
      _ ≤ 32 * (R / P ^ 2) + 6 * (R / P ^ 2) := by gcongr
      _ = 38 * R / P ^ 2 := by ring
  have hcard : ((squareWindow Y).card : ℝ) ≤ 2 * R := by
    have hh := squareWindow_card_le Y
    linarith
  have hYXscale : Y / X ≤ 1 / P ^ 2 := by
    rw [div_le_div_iff₀ hX0 (by positivity)]
    simpa using hYP
  have herr : ((squareWindow Y).card : ℝ) * (Y / X) ≤ 2 * R / P ^ 2 := by
    calc
      _ ≤ (2 * R) * (Y / X) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (2 * R) * (1 / P ^ 2) := mul_le_mul_of_nonneg_left hYXscale (by positivity)
      _ = 2 * R / P ^ 2 := by ring
  calc
    _ ≤ ∑ m ∈ squareWindow Y, 2 * (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hp : 0 ≤ C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X) := by
        have hd := edgeDecay_nonneg X Y b n m hb0.le
        positivity
      exact mul_le_mul_of_nonneg_right (hf2 m hm) hp
    _ = 2 * C * ((∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) / L +
        ((squareWindow Y).card : ℝ) * (Y / X)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * C * (38 * R / P ^ 2 + 2 * R / P ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hw herr) (by positivity)
    _ = (80 * C) * R * P ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      ring




/-- P0088 page 7 before display 27. The original finite kernel tail estimate, proved
from the finite primitive, logarithmic weight variation and square spacing. -/
theorem kernel_sum_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        |∑ m1 ∈ primeWindow X (windowY X ε), ∑ m2 ∈ squareWindow (windowY X ε),
          1 / Real.log (m1 : ℝ) *
            f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ) *
          ((if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) -
            (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then
              2 * ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) else
              Real.sin (2 * π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
                  ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)) /
                (π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ))))| ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X1, hC, hI⟩ := inner_window_bound B hB ε hε hε'
  obtain ⟨C', X2, hC', hO⟩ := outer_square_bound B hB ε hε hε' C hC
  refine ⟨C', max X1 X2, hC', fun X hX q hq1 hqP n => ?_⟩
  have h1 : X1 ≤ X := (le_max_left _ _).trans hX
  have h2 : X2 ≤ X := (le_max_right _ _).trans hX
  let Y := windowY X ε
  let z := Y ^ (1/4:ℝ) * (Real.log X ^ B) ^ (-2:ℤ)
  let b := (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q
  change |∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
    1 / Real.log (m1:ℝ) * f2Weight z (m2:ℝ) *
      (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n:ℤ)+(m1:ℤ)+((m2^2:ℕ):ℤ))| ≤ _
  apply (kernel_sum_swap X Y z b n).trans
  apply (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
    (hI X h1 q hq1 hqP n m hm) (abs_nonneg (f2Weight z (m:ℝ)))).trans
  exact hO X h2 q hq1 hqP n

theorem arcPairs_unique {P r1 r2 α : ℝ} {v w : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hw : w ∈ arcPairs P) (h1 : |(v.1 : ℝ) * α - v.2| ≤ r1)
    (h2 : |(w.1 : ℝ) * α - w.2| ≤ r2) (hr : P * (r1 + r2) < 1) : v = w := by
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv hw
  obtain ⟨⟨⟨hv1, hvP⟩, -⟩, -, hvc⟩ := hv
  obtain ⟨⟨⟨hw1, hwP⟩, -⟩, -, hwc⟩ := hw
  have hP1 : 1 ≤ P := Nat.floor_pos.mp (lt_of_lt_of_le Nat.one_pos (hv1.trans hvP))
  have hvP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvP).trans (Nat.floor_le (by linarith))
  have hwP' : (w.1 : ℝ) ≤ P := (Nat.cast_le.mpr hwP).trans (Nat.floor_le (by linarith))
  have hr1 : 0 ≤ r1 := (abs_nonneg _).trans h1
  have hr2 : 0 ≤ r2 := (abs_nonneg _).trans h2
  set d : ℤ := (w.2 : ℤ) * v.1 - (v.2 : ℤ) * w.1 with hd
  have hdr : (d : ℝ) = (w.1 : ℝ) * ((v.1 : ℝ) * α - v.2) - (v.1 : ℝ) * ((w.1 : ℝ) * α - w.2) := by
    rw [hd]; push_cast; ring
  have hdabs : |(d : ℝ)| < 1 := by
    rw [hdr]
    have e1 : |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| ≤ P * r1 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hwP' h1 (abs_nonneg _) (by linarith)
    have e2 : |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| ≤ P * r2 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hvP' h2 (abs_nonneg _) (by linarith)
    calc _ ≤ |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| + |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| :=
          abs_sub _ _
      _ ≤ P * r1 + P * r2 := add_le_add e1 e2
      _ < 1 := by linarith
  have hd0 : d = 0 := by
    have : |d| < 1 := by exact_mod_cast (Int.cast_abs (R := ℝ) (a := d)) ▸ hdabs
    rw [abs_lt] at this; omega
  have heq : v.2 * w.1 = w.2 * v.1 := by
    have : (v.2 : ℤ) * w.1 = (w.2 : ℤ) * v.1 := by omega
    exact_mod_cast this
  have hd1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [heq, mul_comm]⟩
    exact (Nat.Coprime.symm hvc).dvd_of_dvd_mul_left this
  have hd2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hwc).dvd_of_dvd_mul_left this
  have hq : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  exact Prod.ext hq ha

/-- PROVED. P0088 page 4 display 15 and page 6 display 23: on one period the set M0 of
display 23 is the union of the arcs around a/q with q at most P, 0 at most a at most q,
a coprime to q, once the width P^3/Y is below one. -/
theorem Ioc_inter_majorArcs_eq {R0 P : ℝ} (hP1 : 1 ≤ P) (h1 : (R0 / P)⁻¹ < 1) :
    Set.Ioc (0 : ℝ) 1 ∩ majorArcs R0 P =
      ⋃ v ∈ arcPairs P, Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v := by
  ext α
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hα, q, hq1, hqP, a, hcop, habs⟩
    obtain ⟨hα0, hα1⟩ := hα
    have hab := abs_le.mp habs
    have hqα : (q : ℝ) * α ≤ q := by
      have : (0:ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
    have hqα0 : 0 ≤ (q : ℝ) * α := by positivity
    have ha0' : (-1 : ℝ) < a := by linarith [hab.1, hab.2]
    have haq' : (a : ℝ) < q + 1 := by linarith [hab.1, hab.2]
    have ha0 : (-1 : ℤ) < a := by exact_mod_cast ha0'
    have haq : a < (q : ℤ) + 1 := by exact_mod_cast haq'
    have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    lift a to ℕ using (by omega)
    refine ⟨(q, a), ?_, ⟨hα0, hα1⟩, ?_⟩
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range]
      refine ⟨⟨⟨hq1, hqfl⟩, by omega⟩, by omega, ?_⟩
      have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
      simpa [Int.gcd_natCast_natCast] using hg
    · show |((q : ℕ) : ℝ) * α - ((a : ℕ) : ℝ)| ≤ (R0 / P)⁻¹
      simpa using habs
  · rintro ⟨v, hv, hα, harc⟩
    refine ⟨hα, v.1, ?_, ?_, (v.2 : ℤ), ?_, ?_⟩
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      exact hv.1.1.1
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      exact (Nat.cast_le.mpr hv.1.1.2).trans (Nat.floor_le (by linarith))
    · simp only [arcPairs, Finset.mem_filter] at hv
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      simpa [Int.gcd_natCast_natCast] using hv.2.2
    · simpa [arc] using harc

/-- PROVED. P0088 page 5 displays 16 and 17: on M0, inside the arc around a/q, the
models S1* and S2* reduce to the single term of that arc, given P times the two widths
P^3/Y and P/H is below one and P^3/Y is at most P/H. -/
theorem S1star_on_arc {X Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S1star X Y H P α = ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
      T1 X Y (α - v.2 / v.1) := by
  unfold S1star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem (show α ∈ arc (H / P) v from le_trans hα hδ) _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    exact hne (arcPairs_unique hv hw hα hαw hs).symm
  · intro h; exact absurd hv h

/-- PROVED. P0088 page 5 displays 16 and 17, the same reduction for S2*. -/
theorem S2star_on_arc {Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S2star Y H P α = U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1) := by
  unfold S2star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem (show α ∈ arc (H / P) v from le_trans hα hδ) _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    exact hne (arcPairs_unique hv hw hα hαw hs).symm
  · intro h; exact absurd hv h

/-- PROVED. P0088 page 7, step to display 27: under the width conditions the integral
termA over M0 splits as the sum over the arcs of the single arc terms. -/
theorem termA_eq_general (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹) :
    termA X Y H P n =
      ∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
            (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  set R0 := Y * P ^ (-2 : ℤ) with hR0
  have hη0 : 0 ≤ (H / P)⁻¹ := hδ0.trans hδ
  have h1 : (R0 / P)⁻¹ < 1 := by nlinarith
  have hss : P * ((R0 / P)⁻¹ + (R0 / P)⁻¹) < 1 := by nlinarith
  unfold termA
  rw [Ioc_inter_majorArcs_eq hP1 h1]
  have hmeas : ∀ v ∈ arcPairs P, MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v) :=
    fun v _ => measurableSet_Ioc.inter (measurableSet_arc _ v)
  have hdisj : Set.Pairwise (↑(arcPairs P))
      (Function.onFun Disjoint fun v => Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v) := by
    intro v hv w hw hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨-, hαv⟩ ⟨-, hαw⟩
    exact hne (arcPairs_unique hv hw hαv hαw hss)
  have he : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))) ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hf : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (S1star X Y H P α * S2star Y H P α)) ⊤ volume :=
    he.mul (r := ⊤) ((S1star_memLp_top X Y H P).mul (r := ⊤) (S2star_memLp_top Y H P))
  have hper : IntegrableOn (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (S1star X Y H P α * S2star Y H P α)) (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  rw [integral_biUnion_finset _ hmeas hdisj (fun v _ => hper.mono_set Set.inter_subset_left)]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (hmeas v hv) (fun α hα => ?_)
  rw [S1star_on_arc hv hδ hs hα.2, S2star_on_arc hv hδ hs hα.2]
  ring

/-- PROVED. P0088 page 4 display 14 and page 6 display 23: in the block range, with
4 P^6 at most K = X^(7/18), K at most Y and K P^(-4) at most H at most Y P^(-4), the M0
width P^3/Y is at most the M width P/H, and P times their sum is below one. -/
theorem widths_small {P H Y K : ℝ} (hP1 : 1 ≤ P) (hK : 4 * P ^ 6 ≤ K) (hKY : K ≤ Y)
    (hHlo : K * P ^ (-4 : ℤ) ≤ H) (hHhi : H ≤ Y * P ^ (-4 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
      0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
  have hP : 0 < P := by linarith
  have hP4 : 0 < P ^ 4 := by positivity
  have hP6 : 0 < P ^ 6 := by positivity
  have hKpos : 0 < K := by linarith
  have hY : 0 < Y := by linarith
  have e4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have e2 : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e4] at hHlo hHhi
  have hKH : K ≤ H * P ^ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hP4] at hHlo; exact hHlo
  have hHY : H * P ^ 4 ≤ Y := by
    rw [← div_eq_mul_inv, le_div_iff₀ hP4] at hHhi; exact hHhi
  have hH : 0 < H := by
    by_contra h; push Not at h; nlinarith
  have hδe : (Y * P ^ (-2 : ℤ) / P)⁻¹ = P ^ 3 / Y := by
    rw [e2]; field_simp
  have hηe : (H / P)⁻¹ = P / H := inv_div H P
  rw [hδe, hηe]
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hp42 : P ^ 4 = P ^ 2 * P ^ 2 := by ring
  have hp6 : P ^ 6 = P ^ 2 * P ^ 4 := by ring
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ hY hH]
    have : P ^ 3 * H * P ^ 2 ≤ P * Y := by nlinarith
    nlinarith
  · have a1 : P * (P ^ 3 / Y) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hY]
      have : P * P ^ 3 = P ^ 4 := by ring
      rw [this]; nlinarith
    have a2 : P * (P / H) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hH]
      have : 4 * P ^ 2 * P ^ 4 ≤ H * P ^ 4 := by nlinarith
      have h4 : 4 * P ^ 2 ≤ H := le_of_mul_le_mul_right this hP4
      nlinarith
    rw [mul_add]; linarith

/-- PROVED. P0088 page 7, step to display 27, arc disjointness on M0: for large X in the
block range termA splits as the sum over the arcs of the single arc terms. -/
theorem termA_arc_sum :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1)) := by
  intro B hB ε hε hε'
  have hlit := (isLittleO_log_rpow_rpow_atTop (B * 6)
    (show (0 : ℝ) < 7 / 18 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (3 : ℝ)).and hlit)
  refine ⟨X0, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hbd⟩ := hX0 X hX
  have hX0' : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0']
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP6 : Real.log X ^ (B * 6) = P ^ 6 := by
    rw [Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num [hPdef]
  rw [hP6, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0'.le _)] at hbd
  have hK : 4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) := by linarith
  have hKY : X ^ (7 / 18 : ℝ) ≤ windowY X ε :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hHlo : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H := hlo
  obtain ⟨hδ, hs, hδ0⟩ := widths_small hP1 hK hKY hHlo hhi
  exact termA_eq_general X (windowY X ε) H P n hP1 hδ hs hδ0

/-- PROVED. P0088 page 7 display 27: for large X the M0 arc parameter Y P^(-3) exceeds one,
so each M0 arc has half width below 1/q. -/
theorem R_gt_one (B : ℝ) (_hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      1 < windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (3 * B) (by norm_num : (0:ℝ) < 7 / 12)).bound
    (by norm_num : (0:ℝ) < 1 / 2)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (h1.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨hb, hX3⟩ := hX0 X hX
  have hXpos : 0 < X := by linarith
  have hL : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt hXpos]
    have := Real.exp_one_lt_d9; linarith
  have hLpos : 0 < Real.log X := by linarith
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos _
  have hP3 : (Real.log X ^ B) ^ (3 : ℕ) = Real.log X ^ (3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; ring_nf
  have hY : X ^ (7 / 12 : ℝ) ≤ windowY X ε := by
    unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXp : 0 < X ^ (7 / 12 : ℝ) := Real.rpow_pos_of_pos hXpos _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
    Real.norm_of_nonneg hXp.le] at hb
  have hlt : (Real.log X ^ B) ^ (3 : ℕ) < windowY X ε := by rw [hP3]; linarith
  rw [zpow_neg, zpow_two, div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (Real.log X ^ B * Real.log X ^ B), ← div_eq_mul_inv, one_lt_div (by positivity)]
  calc (Real.log X ^ B * (Real.log X ^ B * Real.log X ^ B)) = (Real.log X ^ B) ^ (3 : ℕ) := by ring
    _ < _ := hlt

/-- PROVED. P0088 page 4 display 15: the arc M(q, a) is the closed interval
a/q - r/q to a/q + r/q with r = R^(-1). -/
theorem mem_arc_iff (R : ℝ) (q a : ℕ) (hq : 0 < q) (α : ℝ) :
    α ∈ arc R (q, a) ↔ α ∈ Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [arc, Set.mem_setOf_eq, Set.mem_Icc, abs_le]
  rw [← sub_div, ← add_div, div_le_iff₀ hq', le_div_iff₀ hq']
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- PROVED. P0088 page 7 display 27: shifting alpha by c turns e(-n alpha) into
e(-n c) e(-n beta). -/
theorem shift_integral (n : ℕ) (g : ℝ → ℂ) (l u c : ℝ) :
    (∫ α in l..u, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c)) =
      fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ)) *
        ∫ β in (l - c)..(u - c), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ)) *
        (fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β) with hF
  have h : ∀ α : ℝ, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c) = F (α - c) := by
    intro α
    simp only [hF]
    have : fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) = fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ))
        * fourier (-(n : ℤ)) ((α - c : ℝ) : AddCircle (1 : ℝ)) := by
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [this]; ring
  calc (∫ α in l..u, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c))
      = ∫ α in l..u, F (α - c) := by congr 1; funext α; exact h α
    _ = ∫ β in (l - c)..(u - c), F β := intervalIntegral.integral_comp_sub_right F c
    _ = _ := by rw [hF]; exact intervalIntegral.integral_const_mul _ _

/-- PROVED. P0088 page 9 display 45: e(-n a/q) on the circle is ee(-an/q). -/
theorem fourier_rat (n a q : ℕ) :
    fourier (-(n : ℤ)) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      U1534.ee (-((a * n : ℕ) : ℝ) / q) := by
  rw [fourier_coe_apply]
  unfold U1534.ee
  congr 1
  push_cast
  ring

/-- PROVED. P0088 page 7: e(-n) on the circle at one is one. -/
theorem fourier_at_one (n : ℕ) :
    fourier (-(n : ℤ)) (((1 : ℝ)) : AddCircle (1 : ℝ)) = 1 := by
  rw [AddCircle.coe_period]
  simp

/-- PROVED. P0088 page 4 display 8: S(1, a) = 1. -/
theorem gaussS_one (a : ℕ) : U1534.gaussS 1 a = 1 := by
  unfold U1534.gaussS
  have h2 : (Finset.range 1).filter (fun x => Nat.Coprime x 1) = {0} := rfl
  rw [h2, Finset.sum_singleton]
  simp [U1534.ee]

/-- PROVED. P0088 page 7 display 27: for q at least 2 and 1 at most a below q, the arc around
a/q of half width R^(-1)/q with R above one lies inside the period, and shifting by a/q gives
e(-an/q) times the integral over the centred interval. -/
theorem term_ge_two (R : ℝ) (hR : 1 < R) (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q)
    (n : ℕ) (g : ℝ → ℂ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - (a : ℝ) / q)) =
      U1534.ee (-((a * n : ℕ) : ℝ) / q) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha2
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hset : Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a) =
      Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    ext α
    rw [Set.mem_inter_iff, mem_arc_iff R q a (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have : 0 < (a : ℝ) / q - R⁻¹ / q := by
          rw [← sub_div]; exact div_pos (by linarith) hqpos
        linarith [h.1]
      · have : (a : ℝ) / q + R⁻¹ / q ≤ 1 := by
          rw [← add_div, div_le_one hqpos]; linarith
        linarith [h.2]
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by have : 0 ≤ R⁻¹ / q := by positivity
        linarith), shift_integral, fourier_rat]
  congr 2 <;> ring

/-- PROVED. P0088 page 7 display 27 at q = 1: the half arcs at 0 and at 1 inside the period
join, after the shift at 1, into one integral over the interval from -R^(-1) to R^(-1). -/
theorem term_one (R : ℝ) (hR : 1 < R) (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in -(R⁻¹ / ((1 : ℕ) : ℝ))..(R⁻¹ / ((1 : ℕ) : ℝ)),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hs0 : Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0) = Set.Ioc 0 R⁻¹ := by
    ext α
    rw [Set.mem_inter_iff, mem_arc_iff R 1 0 (by norm_num)]
    simp only [Set.mem_Ioc, Set.mem_Icc, Nat.cast_zero, Nat.cast_one, div_one, zero_sub,
      zero_add]
    constructor
    · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
  have hs1 : Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1) = Set.Icc (1 - R⁻¹) 1 := by
    ext α
    rw [Set.mem_inter_iff, mem_arc_iff R 1 1 (by norm_num)]
    simp only [Set.mem_Ioc, Set.mem_Icc, Nat.cast_one, div_one]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩
  have hf : Continuous (fun β : ℝ => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β) := by
    fun_prop
  have h0 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in (0 : ℝ)..R⁻¹, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
    rw [hs0, intervalIntegral.integral_of_le hr0.le]
    simp
  have h1 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in -R⁻¹..0, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
    rw [hs1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have := shift_integral n g (1 - R⁻¹) 1 1
    simp only [Nat.cast_one, div_one]
    rw [this, fourier_at_one, one_mul]
    congr 1 <;> ring
  rw [h0, h1, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp

/-- PROVED. P0088 page 7 display 27 with page 9 display 45: the sum over the arc pairs q, a
of mu(q) S(q, a) / phi(q)^2 times the arc integrals regroups by q into A2(n, q) times the
integral over the interval from -R^(-1)/q to R^(-1)/q, for any R above one. -/
theorem regroup_general (P R : ℝ) (hR : 1 < R) (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - v.2 / v.1)) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [← Finset.sum_filter]
  rw [Finset.mem_Icc] at hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ 1 ∧ Nat.Coprime a 1) = {0, 1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Nat.coprime_one_right_eq_true, and_true]
      omega
    rw [hset, Finset.sum_pair (by norm_num), U1534.A2_one, one_mul]
    simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one, gaussS_one]
    norm_num only [Int.cast_one, Nat.cast_one, div_one, one_mul]
    have := term_one R hR n g hg
    simp only [Nat.cast_one, Nat.cast_zero, div_one] at this
    simpa using this
  · have hset : (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
        rintro rfl
        rw [Nat.coprime_self] at h3; omega
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1.le, h2⟩
    rw [hset]
    unfold U1534.A2
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; rw [Nat.coprime_zero_left] at ha; omega
      · exact h
    simp only
    rw [term_ge_two R hR q a hq2 ha1 ha.1 n g]
    ring

/-- PROVED. P0088 page 5: T1 times T2 is continuous in beta, a finite trigonometric sum. -/
theorem T1T2_continuous (X Y P : ℝ) : Continuous (fun β => T1 X Y β * T2 Y P β) := by
  unfold T1 T2
  fun_prop

/-- PROVED. P0088 page 7 display 27 with page 9 display 45: regrouping of the M0 arc integrals
by q into A2(n, q) times the centred interval integrals. -/
theorem arc_sum_regroup :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ n : ℕ,
        (∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1))) =
          ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
            ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
                ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
              fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
  intro B hB ε hε _
  obtain ⟨X0, hX0⟩ := R_gt_one B hB ε hε
  refine ⟨X0, fun X hX n => ?_⟩
  exact regroup_general (Real.log X ^ B) _ (hX0 X hX) n
    (fun β => T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)
    (T1T2_continuous _ _ _)

/-- PROVED. P0088 page 7: e(k beta) integrates to one over [-1/2, 1/2] when k = 0 and to
zero otherwise. -/
theorem fourier_interval_integral (k : ℤ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2), fourier k (β : AddCircle (1 : ℝ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [fourier_zero, intervalIntegral.integral_const, ite_true]
    norm_num
  · rw [if_neg hk]
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have h : (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) =
        fun β : ℝ => Complex.exp ((2 * π * Complex.I * k) * β) := by
      funext β
      rw [fourier_coe_apply]; push_cast; rw [div_one]
    rw [h, integral_exp_mul_complex hc]
    have e : Complex.exp (2 * π * Complex.I * k * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * k * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (k * (2 * π * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- PROVED. P0088 page 7 after display 27, I(n) as the full integral of T1 T2 e(-beta n)
over [-1/2, 1/2], equal to the sum of f1(m1) f2(m2) over m1 + m2^2 = n, that is singInt.
Orthogonality of e(k beta) on one period, finite sums. -/
theorem fourier_completion (X Y P : ℝ) (n : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      (singInt X Y P n : ℂ) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  set a : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set b : ℕ → ℂ := fun m => ((f2Weight z0 (m : ℝ) : ℝ) : ℂ)
  have hexp : ∀ β : ℝ, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (a m1 * b m2) * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
          (β : AddCircle (1 : ℝ)) := by
    intro β
    unfold T1 T2
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [fourier_add, fourier_add]
    simp only [a, b, z0]
    ring
  simp_rw [hexp]
  have hint : ∀ k : ℤ, IntervalIntegrable (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ)))
      volume (-(1 / 2 : ℝ)) (1 / 2) := fun k =>
    ((fourier k).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _
  have hc1 : ∀ k : ℤ, Continuous (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) := fun k =>
    (fourier k).continuous.comp (AddCircle.continuous_mk' 1)
  have hcont : ∀ m1 : ℕ, Continuous (fun β : ℝ => ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) :=
    fun m1 => continuous_finset_sum _ (fun m2 _ => continuous_const.mul (hc1 _))
  rw [intervalIntegral.integral_finsetSum (fun m1 _ => (hcont m1).intervalIntegrable _ _)]
  have hin : ∀ m1 : ℕ, (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) =
      ∑ m2 ∈ squareWindow Y, a m1 * b m2 *
        (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) := by
    intro m1
    rw [intervalIntegral.integral_finsetSum (f := fun m2 (β : ℝ) => a m1 * b m2 *
        fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)))
      (fun m2 _ => (continuous_const.mul (hc1 _)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [intervalIntegral.integral_const_mul, fourier_interval_integral]
  simp_rw [hin]
  rw [← Finset.sum_product' (primeWindow X Y) (squareWindow Y) (fun m1 m2 => a m1 * b m2 *
    (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then (1 : ℂ) else 0))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold singInt windowPairs
  push_cast
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, primeWindow, squareWindow]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      refine ⟨⟨h1, h3⟩, h2.1, h2.2, h4.1, h4.2, ?_⟩
      have := (Nat.cast_pow v.2 2 : ((v.2 ^ 2 : ℕ) : ℤ) = (v.2 : ℤ) ^ 2)
      omega
    · rintro ⟨⟨h1, h3⟩, h2a, h2b, h4a, h4b, h5⟩
      refine ⟨⟨⟨h1, h2a, h2b⟩, h3, h4a, h4b⟩, ?_⟩
      have := (Nat.cast_pow v.2 2 : ((v.2 ^ 2 : ℕ) : ℤ) = (v.2 : ℤ) ^ 2)
      omega
  · intro v _
    simp only [a, b, z0]
    push_cast
    ring

/-- PROVED. P0088 page 7 display 27: the integral of e(k beta) over [-b, b] is 2b for k = 0
and sin(2 pi k b)/(pi k) otherwise. -/
theorem fourier_symm_integral (k : ℤ) (b : ℝ) :
    (∫ β in (-b)..b, fourier k (β : AddCircle (1 : ℝ))) =
      ((if k = 0 then 2 * b else Real.sin (2 * π * k * b) / (π * k) : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [fourier_zero, intervalIntegral.integral_const, if_pos]
    simp
    ring
  · rw [if_neg hk]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      simp [hpi, hk', Complex.I_ne_zero]
    have h : (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) =
        fun β : ℝ => Complex.exp ((2 * π * Complex.I * k) * β) := by
      funext β
      rw [fourier_coe_apply]; push_cast; rw [div_one]
    rw [h, integral_exp_mul_complex hc]
    push_cast
    rw [Complex.sin]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- PROVED. P0088 page 7 display 27: the integral of T1 T2 e(-n beta) over any interval
expands into the double sum over the two windows of f1 f2 times the integral of e(k beta),
k = m1 + m2^2 - n. -/
theorem integral_expand (X Y P c d : ℝ) (n : ℕ) :
    (∫ β in c..d, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        ∫ β in c..d, fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  set a : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set b : ℕ → ℂ := fun m => ((f2Weight z0 (m : ℝ) : ℝ) : ℂ)
  have hexp : ∀ β : ℝ, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (a m1 * b m2) * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
          (β : AddCircle (1 : ℝ)) := by
    intro β
    unfold T1 T2
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [fourier_add, fourier_add]
    simp only [a, b, z0]
    ring
  simp_rw [hexp]
  have hc1 : ∀ k : ℤ, Continuous (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) := fun k =>
    (fourier k).continuous.comp (AddCircle.continuous_mk' 1)
  have hcont : ∀ m1 : ℕ, Continuous (fun β : ℝ => ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) :=
    fun m1 => continuous_finset_sum _ (fun m2 _ => continuous_const.mul (hc1 _))
  rw [intervalIntegral.integral_finsetSum (fun m1 _ => (hcont m1).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [intervalIntegral.integral_finsetSum (f := fun m2 (β : ℝ) => a m1 * b m2 *
      fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)))
    (fun m2 _ => (continuous_const.mul (hc1 _)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [intervalIntegral.integral_const_mul]

/-- PROVED. P0088 page 7, the display before 27, in kernel form: the full integral minus the
integral over [-b, b] is the sum of f1(m1) f2(m2) K(m1 + m2^2 - n), with K(k) = 1 - 2b at
k = 0 and K(k) = -sin(2 pi k b)/(pi k) otherwise. -/
theorem tail_kernel_identity (X Y P b : ℝ) (n : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) -
      (∫ β in (-b)..b,
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      ((∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        1 / Real.log (m1 : ℝ) * f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) *
          ((if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) -
            (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 2 * b else
              Real.sin (2 * π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * b) /
                (π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)))) : ℝ) : ℂ) := by
  rw [integral_expand, integral_expand, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [fourier_interval_integral, fourier_symm_integral]
  split_ifs <;> push_cast <;> ring

/-- PROVED from kernel_sum_bound and tail_kernel_identity. P0088 page 7, the display before 27:
the integral of T1 T2 e(-beta n) over 1/(q Q0) at most |beta| at most 1/2 is O(Y^(1/2) P^(-2)),
uniformly in q at most P and in n. -/
theorem tail_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)) -
          ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
              ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hK⟩ := kernel_sum_bound B hB ε hε hε'
  refine ⟨C, X0, hC, fun X hX q hq1 hqP n => ?_⟩
  rw [tail_kernel_identity, Complex.norm_real, Real.norm_eq_abs]
  exact hK X hX q hq1 hqP n

/-- PROVED. P0088 page 3: e(x) has norm one. -/
theorem ee_norm (x : ℝ) : ‖U1534.ee x‖ = 1 := by
  unfold U1534.ee
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- PROVED. P0088 page 3 display 8: |S(q, a)| is at most phi(q), the number of
reduced residues in the sum. -/
theorem gaussS_norm_le (q a : ℕ) : ‖U1534.gaussS q a‖ ≤ (Nat.totient q : ℝ) := by
  unfold U1534.gaussS
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
      ‖U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ))‖ = 1 := fun x _ => ee_norm _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.totient]
  have : (Finset.range q).filter (fun x => Nat.Coprime x q) =
      (Finset.range q).filter (Nat.Coprime q) := by
    apply Finset.filter_congr
    intro x _
    exact Nat.coprime_comm
  rw [this]

/-- PROVED. P0088 page 9 display 45: |A2(n, q)| is at most one, from
|mu(q)| at most one, |S(q, a)| at most phi(q) and phi(q) terms in a. -/
theorem A2_norm_le_one (n q : ℕ) : ‖U1534.A2 n q‖ ≤ 1 := by
  unfold U1534.A2
  rw [norm_mul]
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  by_cases hq : Nat.totient q = 0
  · simp [hq]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hsum : ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ ≤
        (Nat.totient q : ℝ) * (Nat.totient q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ ≤ (Nat.totient q : ℝ) := by
      intro a _
      rw [norm_mul]
      have he : ‖U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ = 1 := ee_norm _
      rw [he, mul_one]
      exact gaussS_norm_le q a
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      rw [Nat.totient]
      congr 1
      apply Finset.filter_congr
      intro x _
      exact Nat.coprime_comm
    rw [hc]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ / (Nat.totient q : ℝ) ^ 2 *
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖
      ≤ 1 / (Nat.totient q : ℝ) ^ 2 * ((Nat.totient q : ℝ) * (Nat.totient q : ℝ)) := by
        gcongr
    _ = 1 := by field_simp
/-- P0088 page 7 display 27, the first term of display 28 against S2(n, P) I(n), on the
blocks of the low theta2 slice. The statement of Task768e.leaf_termA_low_theta, proved:
the proof of BlockSplit628.block_inner_model_tail, with the lower bound on H used only
through X^(7/18) P^(-4) at most H, which follows from Y^(2/3+eta) P^(-4) at most H.
The upper bound H < X^(7/18+eps) P^(-4) is not needed. -/
theorem termA_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨X1, hA⟩ := termA_arc_sum B hB ε hε hε'
  obtain ⟨X2, hR⟩ := arc_sum_regroup B hB ε hε hε'
  obtain ⟨C, X3, hC, hT⟩ := tail_bound B hB ε hε hε'
  refine ⟨C, max (max X1 X2) (max X3 3), hC, ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX4 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX4
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hPpos : 0 < P := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hKY : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 + η) := by
    have e : Y ^ (2 / 3 + η) = X ^ ((7 / 12 + ε / 2) * (2 / 3 + η)) := by
      rw [hY]
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hX1' (by nlinarith)
  have hlo' : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H :=
    le_trans (mul_le_mul_of_nonneg_right hKY (zpow_nonneg hPpos.le _)) hlo
  set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
    (T1 X Y β * T2 Y P β) with hF
  set b : ℕ → ℝ := fun q => (Y * P ^ (-2 : ℤ) / P)⁻¹ / q with hb
  have hfull : (singInt X Y P n : ℂ) = ∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β :=
    (fourier_completion X Y P n).symm
  have hser : series2 n P = ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q := rfl
  have hid : termA X Y H P n - series2 n P * (singInt X Y P n : ℂ) =
      -∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
        ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β) := by
    rw [hA X H hX1 hlo' hhi n, hR X hX2 n, hfull, hser, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  show ‖termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)‖ ≤ _
  rw [hid, norm_neg]
  have hterm : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊, ‖U1534.A2 n q *
      ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β)‖ ≤
        C * Real.sqrt Y * P ^ (-2 : ℤ) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq1 : 1 ≤ q := hq.1
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hPpos.le)
    rw [norm_mul]
    calc ‖U1534.A2 n q‖ * ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) -
          ∫ β in -(b q)..(b q), F β‖
        ≤ 1 * (C * Real.sqrt Y * P ^ (-2 : ℤ)) :=
          mul_le_mul (A2_norm_le_one n q) (hT X hX3 q hq1 hqP n) (norm_nonneg _) zero_le_one
      _ = C * Real.sqrt Y * P ^ (-2 : ℤ) := one_mul _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hPpos.le
  have hs : 0 ≤ C * Real.sqrt Y := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hz : P * P ^ (-2 : ℤ) ≤ P ^ (-(1 / 4 : ℝ)) := by
    have e1 : P * P ^ (-2 : ℤ) = P ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = ((-2 : ℤ) : ℝ) + 1 by norm_num,
        Real.rpow_add hPpos, Real.rpow_intCast, Real.rpow_one, mul_comm]
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hzpos : 0 ≤ P ^ (-2 : ℤ) := (zpow_pos hPpos _).le
  calc ((⌊P⌋₊ : ℕ) : ℝ) * (C * Real.sqrt Y * P ^ (-2 : ℤ))
      ≤ P * (C * Real.sqrt Y * P ^ (-2 : ℤ)) := by
        gcongr
    _ = C * Real.sqrt Y * (P * P ^ (-2 : ℤ)) := by ring
    _ ≤ C * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by gcongr

end LeanLab.KumchevLiu2007.Task768a

#print axioms LeanLab.KumchevLiu2007.Task768a.termA_low_theta
