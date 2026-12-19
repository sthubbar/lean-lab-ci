/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termA_low_theta for
FREE-nv-14 task10656. This file splits the low-theta₂ major arc term A
into 8 LEAF lemmas (L3–L10 from the dossier) plus an assembly theorem.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Finite Dirichlet identity, auxiliary for P0088 page 7 before display 27. -/
private theorem F10656_kernelDirichlet_mul_sin (N : ℕ) (t : ℝ) :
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
private theorem F10656_kernelDirichlet_continuous (N : ℕ) : Continuous ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) := by
  dsimp only []
  fun_prop

/-- The finite kernel is bounded by three times its positive index count. -/
private theorem F10656_kernelDirichlet_abs_le (N : ℕ) (t : ℝ) :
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
private theorem F10656_kernelMass_zero (b : ℝ) : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b 0 = 1 - 2 * b := by
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Oscillatory sine integrals have the elementary reciprocal frequency bound. -/
private theorem F10656_sine_integral_bound (c a d : ℝ) (hc : 0 < c) :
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
private theorem F10656_kernelMass_decay (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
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
    have hi := F10656_kernelDirichlet_mul_sin N t
    dsimp [c]
    rw [← hi]
    field_simp
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs] at hξb
  have hsb : 2*b ≤ Real.sin (π*b) := hs b ⟨le_rfl, hb'⟩
  have hrec : 1 / Real.sin (π*b) ≤ 1 / (2*b) :=
    one_div_le_one_div_of_le (by positivity) hsb
  have hi : |∫ t in b..(1/2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 1/(2*b) * (2/c) := by
    exact hξb.trans (mul_le_mul hrec (F10656_sine_integral_bound c b ξ hc)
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
private theorem F10656_kernelMass_bounded (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 := by
  by_cases hN : N = 0
  · subst N
    rw [F10656_kernelMass_zero, abs_le]
    constructor <;> linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  by_cases hbd : δ ≤ b
  · have hh := F10656_kernelMass_decay b N hb hb'
    have hbn : 1 ≤ b * ((N : ℝ) + 1) := by
      have hd : δ * ((N : ℝ) + 1) = 1 := by dsimp [δ]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ (N : ℝ)+1)]
    have hh' : 2 / (b * ((N : ℝ) + 1)) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).2; linarith
    linarith
  · have hbd' : b ≤ δ := le_of_not_ge hbd
    have hint (x y : ℝ) : IntervalIntegrable ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) volume x y :=
      (F10656_kernelDirichlet_continuous N).intervalIntegrable _ _
    have he : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = 2 * (∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t) + (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N := by
      dsimp only []
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint b δ) (hint δ (1/2))]
      ring
    have hi : |∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 3 * ((N : ℝ)+1) * (δ-b) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := b) (b := δ) (fun t _ => (show ‖(fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t‖ ≤ 3*((N:ℝ)+1) by
          simpa only [Real.norm_eq_abs] using F10656_kernelDirichlet_abs_le N t))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbd')] using hh
    have hm : |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N| ≤ 2 := by
      have hh := F10656_kernelMass_decay δ N hδ hδ'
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
private theorem F10656_kernelMass_min_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  apply le_min
  · simpa using F10656_kernelMass_bounded b N hb hb'
  · have hh := F10656_kernelMass_decay b N hb hb'
    have hp : 0 ≤ 1 / (b * ((N : ℝ)+1)) := by positivity
    have he : 2 / (b * ((N:ℝ)+1)) = 2 * (1 / (b * ((N:ℝ)+1))) := by ring
    rw [he] at hh
    linarith

/-- Adding a frequency adds its two equal Fourier coefficients to the mass. -/
private theorem F10656_kernelMass_succ (b : ℝ) (N : ℕ) :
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
    (F10656_kernelDirichlet_continuous N).intervalIntegrable _ _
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
private theorem F10656_kernelMass_eq_sum (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ) := by
  induction N with
  | zero => simp [F10656_kernelMass_zero]; ring
  | succ N ih => rw [F10656_kernelMass_succ, Finset.sum_range_succ, ih]; ring

/-- A symmetric finite sum of the paper's kernel has endpoint decay. -/
private theorem F10656_kernel_symmetric_sum_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ)| ≤
      8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [← F10656_kernelMass_eq_sum]
  exact F10656_kernelMass_min_bound b N hb hb'








/-- The kernel is even in its integer index. -/
private theorem F10656_Kb_even (b : ℝ) (k : ℤ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-k) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k := by
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk, mul_neg, Real.sin_neg, neg_div_neg_eq]


/-- The increment of the finite primitive is the paper kernel. -/
private theorem F10656_kernelPrimitive_step (b : ℝ) (k : ℤ) :
    (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (k+1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
  by_cases hk : 0 ≤ k
  · have hkp : 0 ≤ k+1 := by omega
    have he : (k+1).toNat = k.toNat+1 := by omega
    have he' : (k+1) = (k.toNat+1 : ℕ) := by omega
    simp only [ite_eq_left hk, ite_eq_left hkp, he]
    have hks := F10656_kernelMass_succ b k.toNat; dsimp only [] at hks; rw [hks, he']
    ring
  · by_cases hkm : k = -1
    · subst k
      norm_num [F10656_kernelMass_zero]
      ring
    · have hkp : ¬0 ≤ k+1 := by omega
      have he : (-k-1).toNat = (- (k+1)-1).toNat+1 := by omega
      have he' : -(k+1) = ((- (k+1)-1).toNat+1 : ℕ) := by omega
      simp only [ite_eq_right hk, ite_eq_right hkp, he]
      have hks := F10656_kernelMass_succ b ((-(k+1)-1).toNat); dsimp only [] at hks; rw [hks]
      have hkb : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b ((- (k+1)-1).toNat+1 : ℕ) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
        rw [← he', F10656_Kb_even]
      dsimp only [] at hkb; rw [hkb]
      ring

/-- The finite primitive has uniform size at most four. -/
private theorem F10656_kernelPrimitive_bounded (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 := by
  dsimp only []
  split_ifs with hk <;> simp only [abs_div, abs_neg, abs_two]
  · linarith [F10656_kernelMass_bounded b k.toNat hb hb']
  · linarith [F10656_kernelMass_bounded b (-k-1).toNat hb hb']

/-- The primitive decays with its distance from zero. -/
private theorem F10656_kernelPrimitive_decay (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 2 / (b * (|(k : ℝ)| + 1)) := by
  by_cases hk : 0 ≤ k
  · have hkR : 0 ≤ (k:ℝ) := by exact_mod_cast hk
    have he : (k.toNat : ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    dsimp only []
    rw [ite_eq_left hk, abs_div, abs_two, abs_of_nonneg hkR]
    have hh := F10656_kernelMass_decay b k.toNat hb hb'
    rw [he] at hh
    have hp : 0 ≤ 2/(b*((k:ℝ)+1)) := by positivity
    linarith
  · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he : ((-k-1).toNat : ℝ) = -(k:ℝ)-1 := by
      have hh : ((-k-1).toNat : ℤ) = -k-1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hh
    dsimp only []
    rw [ite_eq_right hk, abs_div, abs_neg, abs_two, abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
    have hh := F10656_kernelMass_decay b (-k-1).toNat hb hb'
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
private theorem F10656_kernelPrimitive_min_bound (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1 / (b * (|(k:ℝ)|+1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using F10656_kernelPrimitive_bounded b k hb hb'
  · have hh := F10656_kernelPrimitive_decay b k hb hb'
    have he : 2/(b*(|(k:ℝ)|+1)) = 2*(1/(b*(|(k:ℝ)|+1))) := by ring
    rw [he] at hh
    have hp : 0 ≤ 1/(b*(|(k:ℝ)|+1)) := by positivity
    linarith

/-- The kernel sum on any finite consecutive block telescopes. -/
private theorem F10656_kernel_sum_range (b : ℝ) (s : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N-1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hh := F10656_kernelPrimitive_step b (s+N-1)
    have he : s+(N:ℤ)-1+1 = s+N := by ring
    rw [he] at hh
    have he' : s+((N+1:ℕ):ℤ)-1 = s+N := by push_cast; ring
    rw [he']
    linarith

/-- Weighted kernel sums obey finite summation by parts. -/
private theorem F10656_kernel_weighted_range (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) -
        ∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i) := by
  have h := Finset.sum_range_by_parts w (fun i : ℕ => (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)) (N+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  simp_rw [F10656_kernel_sum_range] at h
  have he (i : ℕ) : s+((i+1:ℕ):ℤ)-1 = s+i := by push_cast; ring
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_range_sub] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

/-- Weighted finite kernel sums cost endpoint mass plus weight variation. -/
private theorem F10656_kernel_weighted_range_bound (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hw : ∀ i ≤ N, 0 ≤ w i)
    (hm : ∀ i < N, w (i+1) ≤ w i) (E : ℝ) (_hE : 0 ≤ E)
    (hlo : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| ≤ E) (hhi : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)| ≤ E) :
    |∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)| ≤
      (w N + w 0) * E + 4 * (w 0 - w N) := by
  dsimp only []; rw [F10656_kernel_weighted_range]
  have hv : |∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| ≤
      4 * (w 0 - w N) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, 4 * (w i - w (i+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hm i (Finset.mem_range.mp hi)))]
        have hh := F10656_kernelPrimitive_bounded b (s+i) hb hb'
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
private theorem F10656_kernelPrimitive_near_bound (b r : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : |r-(k:ℝ)| ≤ 1) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1/(b*(|r|+1))) := by
  have hdist : |r| ≤ |(k:ℝ)|+1 := by
    have hh := abs_add_le (r-(k:ℝ)) (k:ℝ)
    have he : r-(k:ℝ)+(k:ℝ) = r := by ring
    rw [he] at hh
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using F10656_kernelPrimitive_bounded b k hb hb'
  · have hh := F10656_kernelPrimitive_decay b k hb hb'
    calc
      _ ≤ 2/(b*(|(k:ℝ)|+1)) := hh
      _ ≤ 4/(b*(|r|+1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg hb.le (abs_nonneg (k:ℝ))]
      _ = _ := by ring


/-- The paper kernel in two equivalent syntactic forms. -/
private lemma F10656_Kb_eq (b : ℝ) (k : ℤ) :
    (if k = 0 then (1 : ℝ) - 2 * b
      else -Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) =
    (fun (bb : ℝ) (kk : ℤ) =>
      (if kk = 0 then (1 : ℝ) else 0) -
        (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [if_neg hk]
    rw [neg_div, zero_sub]

/-- Abel summation with the primitive bound of `F10656_kernelPrimitive_near_bound`. -/
private theorem F10656_kernel_weighted_range_pointwise (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
    (hb : 0 < b) (hb' : b ≤ 1 / 2) (hw : ∀ i ≤ N, 0 ≤ w i)
    (hm : ∀ i < N, w (i + 1) ≤ w i) :
    |∑ i ∈ Finset.range (N + 1), w i *
      (fun (bb : ℝ) (kk : ℤ) =>
        (if kk = 0 then (1 : ℝ) else 0) -
          (if kk = 0 then 2 * bb else
            Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s + i)| ≤
    4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
      w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
        min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
  let P : ℤ → ℝ := fun k =>
    (fun (bb : ℝ) (kk : ℤ) =>
      if 0 ≤ kk then
        (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ),
          (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1),
            Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2
      else
        -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ),
          (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1),
            Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk - 1).toNat) / 2) b k
  have hP : ∀ k : ℤ, |P k| ≤ 4 *
      min 1 (1 / (b * (|((k : ℤ) : ℝ)| + 1))) := by
    intro k
    have h := F10656_kernelPrimitive_near_bound b ((k : ℤ) : ℝ) k hb hb' (by norm_num)
    simpa [P] using h
  have hP' : ∀ k : ℤ, |P k| ≤ 4 * min 1 (1 / (b * (|(k : ℝ)| + 1))) := by
    intro k
    simpa using hP k
  have hrew := F10656_kernel_weighted_range b s w N
  change |∑ i ∈ Finset.range (N + 1), w i *
      (fun (bb : ℝ) (kk : ℤ) =>
        (if kk = 0 then (1 : ℝ) else 0) -
          (if kk = 0 then 2 * bb else
            Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s + i)| ≤ _
  rw [hrew]
  have hstep : ∑ i ∈ Finset.range N, (w (i + 1) - w i) * P (s + i) =
      -∑ i ∈ Finset.range N, (w i - w (i + 1)) * P (s + i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hstep, sub_neg_eq_add]
  have hN := hP' (s + N)
  have h0 := hP' (s - 1)
  have hsum := Finset.abs_sum_le_sum_abs
    (fun i => (w i - w (i + 1)) * P (s + i)) (Finset.range N)
  have hsum' : ∑ i ∈ Finset.range N, |(w i - w (i + 1)) * P (s + i)| ≤
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
        4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by
    apply Finset.sum_le_sum
    intro i hi
    have hlt : i < N := Finset.mem_range.mp hi
    have hdiff : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hm i hlt)
    rw [abs_mul, abs_of_nonneg hdiff]
    calc (w i - w (i + 1)) * |P (s + i)|
        ≤ (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) :=
          mul_le_mul_of_nonneg_left (hP' (s + i)) hdiff
      _ = (w i - w (i + 1)) * 4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by ring
  have hwN : 0 ≤ w N := hw N le_rfl
  have hw0 : 0 ≤ w 0 := hw 0 (Nat.zero_le N)
  have htri : |w N * P (s + N) - w 0 * P (s - 1) +
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) * P (s + i)| ≤
      w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) +
      w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) +
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
        4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by
    have e1 : |w N * P (s + N)| = w N * |P (s + N)| := by
      rw [abs_mul, abs_of_nonneg hwN]
    have e2 : |w 0 * P (s - 1)| = w 0 * |P (s - 1)| := by
      rw [abs_mul, abs_of_nonneg hw0]
    have h1 : |w N * P (s + N) - w 0 * P (s - 1)| ≤
        |w N * P (s + N)| + |w 0 * P (s - 1)| := abs_sub _ _
    have h2 : |(w N * P (s + N) - w 0 * P (s - 1)) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) * P (s + i)| ≤
        |w N * P (s + N) - w 0 * P (s - 1)| +
        |∑ i ∈ Finset.range N, (w i - w (i + 1)) * P (s + i)| := abs_add_le _ _
    have hNle : w N * |P (s + N)| ≤ w N * (4 *
        min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) :=
      mul_le_mul_of_nonneg_left hN hwN
    have h0le : w 0 * |P (s - 1)| ≤ w 0 * (4 *
        min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) :=
      mul_le_mul_of_nonneg_left h0 hw0
    linarith
  calc |w N * P (s + N) - w 0 * P (s - 1) +
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) * P (s + i)|
      ≤ w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) +
        w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
          4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := htri
    _ = 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
        w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
          min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
      have hsumfac : ∑ i ∈ Finset.range N, (w i - w (i + 1)) * 4 *
          min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) =
          4 * ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
            min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hsumfac]
      ring

/-- LEAF: L3: Refined Abel bound for decreasing weights.
Let N ∈ ℕ, s ∈ ℤ, 0 < b ≤ 1/2, and real w₀ ≥ w₁ ≥ … ≥ w_N ≥ 0.
Then |∑_{i=0}^N w_i K_b(s+i)| ≤ 4 [w_N g_b(s+N) + w_0 g_b(s-1) + ∑_{i=0}^{N-1} (w_i - w_{i+1}) g_b(s+i)],
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: kernel_weighted_range, then triangle inequality with L1 applied termwise. -/
theorem LEAF_L3_refined_abel_bound {N : ℕ} {s : ℤ} {b : ℝ} {w : ℕ → ℝ}
    (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hmono : ∀ i, i < N → w i ≥ w (i + 1))
    (hnonneg : ∀ i, i ≤ N → 0 ≤ w i) :
    |∑ i ∈ Finset.range (N + 1), w i *
      (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b else -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ)))|
    ≤ 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
            w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
  have hsum_eq : ∑ i ∈ Finset.range (N + 1), w i *
      (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b
        else -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ))) =
      ∑ i ∈ Finset.range (N + 1), w i *
        (fun (bb : ℝ) (kk : ℤ) =>
          (if kk = 0 then (1 : ℝ) else 0) -
            (if kk = 0 then 2 * bb else
              Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simpa using F10656_Kb_eq b (s + i)
  rw [hsum_eq]
  exact F10656_kernel_weighted_range_pointwise b s w N hb hb' hnonneg
    (fun i hi => hmono i hi)

private lemma F10656_weight_eq_zero_of_lt_two {m : ℕ} (hm : m < 2) :
    (1 / Real.log (m : ℝ) : ℂ) = 0 := by
  rcases m with _ | _ | m
  · simp [Real.log_zero]
  · simp [Real.log_one]
  · omega

/-- LEAF: L4: The log weight on the window.
For X ≥ 3 and 0 < Y ≤ X, let W' = {m ∈ ℕ : max(2, X-Y) ≤ m < X}. Then:
(i) W' is empty or equals {m_lo, …, m_lo+N};
(ii) ∑_{m∈W} w(m) c_m = ∑_{m∈W'} w(m) c_m for any c (since w(0)=w(1)=0 in Lean);
(iii) m ↦ 1/log m is positive and decreasing on W', with 1/log m_lo ≤ 1/log 2 < 3/2. -/
theorem LEAF_L4_log_weight_on_window {X Y : ℝ} (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X) :
    ∃ (W' : Finset ℕ) (m_lo N : ℕ),
      (W' = ∅ ∨ W' = Finset.Icc m_lo (m_lo + N)) ∧
      (∀ (c : ℕ → ℂ), ∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ) : ℂ) * c m = ∑ m ∈ W', (1 / Real.log (m : ℝ) : ℂ) * c m) ∧
      (W' = ∅ ∨ (∀ m ∈ W', 1 < (m : ℝ) ∧ 0 < Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≥ Real.log (m_lo : ℝ))) ∧
      (W' = ∅ ∨ (1 / Real.log (m_lo : ℝ) : ℝ) < 3 / 2) := by
  classical
  let a : ℕ := ⌈X - Y⌉₊
  let b : ℕ := ⌈X⌉₊
  let m_lo : ℕ := max 2 a
  let W' : Finset ℕ := Finset.Ico m_lo b
  let N : ℕ := b - 1 - m_lo
  refine ⟨W', m_lo, N, ?_, ?_, ?_, ?_⟩
  · rcases W'.eq_empty_or_nonempty with hempty | hne
    · exact Or.inl hempty
    · right
      have hlt : m_lo < b := by
        by_contra h
        have : W' = ∅ := by
          ext m
          simp only [W', Finset.mem_Ico, Finset.notMem_empty, iff_false]
          omega
        exact hne.ne_empty this
      ext m
      simp only [W', Finset.mem_Ico, Finset.mem_Icc, N]
      omega
  · intro c
    rw [Task556d.primeWindow_eq_Ico]
    change ∑ m ∈ Finset.Ico a b, (1 / Real.log (m : ℝ) : ℂ) * c m =
      ∑ m ∈ Finset.Ico m_lo b, (1 / Real.log (m : ℝ) : ℂ) * c m
    by_cases ha2 : 2 ≤ a
    · have hmlo : m_lo = a := by dsimp [m_lo]; omega
      rw [hmlo]
    · have hmlo : m_lo = 2 := by dsimp [m_lo]; omega
      rw [hmlo]
      refine (Finset.sum_subset (s₁ := Finset.Ico 2 b) (s₂ := Finset.Ico a b) ?_ ?_).symm
      · intro m hm
        simp only [Finset.mem_Ico] at hm ⊢
        omega
      · intro m hm hmnot
        simp only [Finset.mem_Ico] at hm hmnot
        have hm2 : m < 2 := by omega
        rw [F10656_weight_eq_zero_of_lt_two hm2, zero_mul]
  · rcases W'.eq_empty_or_nonempty with hempty | hne
    · exact Or.inl hempty
    · right
      intro m hm
      have hm' : m_lo ≤ m := (Finset.mem_Ico.mp hm).1
      have hmlo2 : 2 ≤ m_lo := by dsimp [m_lo]; omega
      have hm2 : 2 ≤ m := le_trans hmlo2 hm'
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1 : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      refine ⟨hm1, Real.log_pos hm1, ?_⟩
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < m_lo)) _
      exact_mod_cast hm'
  · rcases W'.eq_empty_or_nonempty with hempty | hne
    · exact Or.inl hempty
    · right
      have hmlo2 : 2 ≤ m_lo := by dsimp [m_lo]; omega
      have hlog2 : Real.log 2 ≤ Real.log (m_lo : ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hmlo2
      have hlog23 : (2 / 3 : ℝ) < Real.log (m_lo : ℝ) := by
        have := Real.log_two_gt_d9
        linarith
      have hlogpos : 0 < Real.log (m_lo : ℝ) := by linarith
      rw [div_lt_iff₀ hlogpos]
      nlinarith


private lemma F10656_fin_strictMono_gap_aux {K : ℕ} {f : Fin K → ℕ}
    (hf : StrictMono f) (i : Fin K) :
    ∀ d (hd : i.val + d < K), f i + d ≤ f ⟨i.val + d, hd⟩ := by
  intro d
  induction d with
  | zero =>
      intro hd
      simp
  | succ d ih =>
      intro hd
      have hd' : i.val + d < K := by omega
      have hprev := ih hd'
      let a : Fin K := ⟨i.val + d, hd'⟩
      let b : Fin K := ⟨i.val + (d + 1), hd⟩
      have hlt : a < b := by
        rw [Fin.lt_def]
        dsimp [a, b]
        omega
      have hstep : f a + 1 ≤ f b := hf hlt
      dsimp [a, b] at hstep ⊢
      omega

private lemma F10656_fin_strictMono_gap {K : ℕ} {f : Fin K → ℕ} (hf : StrictMono f)
    {i j : Fin K} (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  have hd : i.val + (j.val - i.val) < K := by
    have hj := j.isLt
    rw [Fin.le_def] at hij
    omega
  have h := F10656_fin_strictMono_gap_aux hf i (j.val - i.val) hd
  have heq : (⟨i.val + (j.val - i.val), hd⟩ : Fin K) = j := by
    apply Fin.ext
    rw [Fin.le_def] at hij
    simp
    omega
  rwa [heq] at h

private lemma F10656_shell_mem_bounds {R : ℝ} (hR : 2 ≤ R) {m : ℕ}
    (hm : m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1)) :
    R / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
  have hmem := Finset.mem_Icc.mp hm
  have h1 : R / 2 ≤ (m : ℝ) :=
    (Nat.le_ceil (R / 2)).trans (by exact_mod_cast hmem.1)
  have hceil2 : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil2ge : 1 ≤ ⌈R⌉₊ := by
    have hRle : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    exact_mod_cast (le_trans (by linarith : (1 : ℝ) ≤ R) hRle)
  have hm1 : m + 1 ≤ ⌈R⌉₊ := by omega
  have hm1' : (m : ℝ) + 1 ≤ (⌈R⌉₊ : ℝ) := by exact_mod_cast hm1
  exact ⟨h1, by linarith⟩

private lemma F10656_shell_card_le {R : ℝ} (hR : 2 ≤ R) :
    ((Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1)).card : ℝ) ≤ R := by
  have hceil2 : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil2ge : 1 ≤ ⌈R⌉₊ := by
    have hRle : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    exact_mod_cast (le_trans (by linarith : (1 : ℝ) ≤ R) hRle)
  have hle : ⌈R / 2⌉₊ ≤ ⌈R⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.card_Icc]
  have hplus : ⌈R⌉₊ - 1 + 1 = ⌈R⌉₊ := by omega
  rw [hplus, Nat.cast_sub hle]
  have hlo : R / 2 ≤ (⌈R / 2⌉₊ : ℝ) := Nat.le_ceil (R / 2)
  linarith

private lemma F10656_shell_sum_right {R b : ℝ} {t : ℤ}
    (hR : 2 ≤ R) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (A : Finset ℕ)
    (hA : ∀ m ∈ A, m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1))
    (hApos : ∀ m ∈ A, 0 ≤ (t : ℝ) + (m : ℝ) ^ 2) :
    (∑ m ∈ A, min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
      1 + (1 + Real.log R) / (b * R) := by
  classical
  let f : ℕ → ℝ := fun m => min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))
  have hRpos : 0 < R := by linarith
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hnonneg : 0 ≤ 1 + (1 + Real.log R) / (b * R) := by positivity
    simpa [f] using hnonneg
  have hKpos : 0 < A.card := Finset.card_pos.mpr hne
  let K := A.card
  let e := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin K, e i ∈ A := fun i => Finset.orderEmbOfFin_mem A rfl i
  have hmap : Finset.univ.map e.toEmbedding = A := by
    dsimp [e, K]
    exact Finset.map_orderEmbOfFin_univ A rfl
  have hsum : ∑ m ∈ A, f m = ∑ i : Fin K, f (e i) := by
    conv_lhs => rw [← hmap]
    rw [Finset.sum_map]
    simp
    rfl
  have hKcard : K ≤ (Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1)).card :=
    Finset.card_le_card (fun m hm => hA m hm)
  have hKleR : (K : ℝ) ≤ R := by
    have hsub := (Nat.cast_le (α := ℝ)).mpr hKcard
    exact hsub.trans (F10656_shell_card_le hR)
  have hterm : ∀ i : Fin K, f (e i) ≤
      if (i : ℕ) = 0 then 1 else 1 / (b * ((i : ℝ) * R)) := by
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · rw [if_pos hi0]
      exact min_le_left _ _
    · rw [if_neg hi0]
      let i0 : Fin K := ⟨0, by omega⟩
      have hle : i0 ≤ i := by
        rw [Fin.le_def]
        dsimp [i0]
        omega
      have hgap_idx : e i0 + i.val ≤ e i := by
        have h := F10656_fin_strictMono_gap e.strictMono hle
        simpa [i0] using h
      have hgap_real : (e i0 : ℝ) + (i : ℝ) ≤ (e i : ℝ) := by exact_mod_cast hgap_idx
      have hei_lo : R / 2 ≤ (e i : ℝ) :=
        (F10656_shell_mem_bounds hR (hA _ (he_mem i))).1
      have he0_lo : R / 2 ≤ (e i0 : ℝ) :=
        (F10656_shell_mem_bounds hR (hA _ (he_mem i0))).1
      have hei_ge0 : (e i0 : ℝ) ≤ (e i : ℝ) := by
        have : (i : ℝ) ≥ 0 := by positivity
        linarith
      have hsqdiff : ((i : ℝ) * R) ≤ (e i : ℝ) ^ 2 - (e i0 : ℝ) ^ 2 := by
        have hfactor : (e i : ℝ) ^ 2 - (e i0 : ℝ) ^ 2 =
            ((e i : ℝ) - (e i0 : ℝ)) * ((e i : ℝ) + (e i0 : ℝ)) := by ring
        rw [hfactor]
        have h1 : (i : ℝ) ≤ (e i : ℝ) - (e i0 : ℝ) := by linarith
        have h2 : R ≤ (e i : ℝ) + (e i0 : ℝ) := by linarith
        have h3 : 0 ≤ (e i : ℝ) - (e i0 : ℝ) := by linarith
        exact mul_le_mul h1 h2 (by linarith) h3
      have hpos_ei := hApos (e i) (he_mem i)
      have hpos_e0 := hApos (e i0) (he_mem i0)
      have hdt : |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| = (t : ℝ) + (e i : ℝ) ^ 2 := by
        rw [show ((t + (e i : ℤ) ^ 2 : ℤ) : ℝ) = (t : ℝ) + (e i : ℝ) ^ 2 by
          push_cast; ring]
        exact abs_of_nonneg hpos_ei
      have hd_ge : (i : ℝ) * R ≤ |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| := by
        rw [hdt]
        linarith
      have hiRpos : 0 < (i : ℝ) * R := by
        have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi_pos
        positivity
      have hd1 : 0 ≤ |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| := abs_nonneg _
      calc f (e i) = min 1 (1 / (b * (|((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| + 1))) := rfl
        _ ≤ 1 / (b * (|((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| + 1)) := min_le_right _ _
        _ ≤ 1 / (b * ((i : ℝ) * R)) := by
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  let G : ℕ → ℝ := fun j => if h : j < K then f (e ⟨j, h⟩) else 0
  have hsumG : ∑ i : Fin K, f (e i) = ∑ j ∈ Finset.range K, G j := by
    rw [← Fin.sum_univ_eq_sum_range G K]
    apply Finset.sum_congr rfl
    intro i hi
    simp [G, i.isLt]
  rw [hsum, hsumG]
  have hsplit : ∑ j ∈ Finset.range K, G j =
      G 0 + ∑ j ∈ Finset.range (K - 1), G (j + 1) := by
    have h := Finset.sum_range_succ' G (K - 1)
    have hK : K - 1 + 1 = K := by omega
    rw [hK] at h
    rw [h, add_comm]
  rw [hsplit]
  have hzero : G 0 ≤ 1 := by
    have hG0 : G 0 = f (e ⟨0, hKpos⟩) := by
      dsimp [G]
      rw [dif_pos hKpos]
    rw [hG0]
    exact min_le_left _ _
  have hbound_sum : ∑ j ∈ Finset.range (K - 1), G (j + 1) ≤
      (1 / (b * R)) * ∑ j ∈ Finset.range (K - 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjlt : j < K - 1 := Finset.mem_range.mp hj
    have hjk : j + 1 < K := by omega
    have hG : G (j + 1) = f (e ⟨j + 1, hjk⟩) := by simp [G, hjk]
    rw [hG]
    have ht := hterm ⟨j + 1, hjk⟩
    simp only [Fin.val_mk] at ht
    rw [if_neg (by omega : ((j + 1 : ℕ) : ℕ) ≠ 0)] at ht
    have hpos : 0 < b * R := by positivity
    have hposj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    refine ht.trans ?_
    have he : (1 : ℝ) / (b * (((j + 1 : ℕ) : ℝ) * R)) =
        (1 / (b * R)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
      field_simp [hb.ne', hRpos.ne']
    exact he.le
  have hharm_eq : (∑ j ∈ Finset.range (K - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      (harmonic (K - 1) : ℝ) := by
    rw [harmonic]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [one_div]
  have hharm_le : (harmonic (K - 1) : ℝ) ≤ 1 + Real.log R := by
    have h := harmonic_le_one_add_log (K - 1)
    have hlog_le : Real.log ((K - 1 : ℕ) : ℝ) ≤ Real.log R := by
      by_cases hzeroK : K - 1 = 0
      · rw [hzeroK]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · have hpos : 0 < ((K - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hzeroK
        apply Real.log_le_log hpos
        have hsub_cast : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast Nat.sub_le K 1
        exact hsub_cast.trans hKleR
    linarith
  have hbound_sum2 : ∑ j ∈ Finset.range (K - 1), G (j + 1) ≤
      (1 / (b * R)) * (harmonic (K - 1) : ℝ) := by
    rw [← hharm_eq]
    exact hbound_sum
  calc G 0 + ∑ j ∈ Finset.range (K - 1), G (j + 1)
      ≤ 1 + (1 / (b * R)) * (harmonic (K - 1) : ℝ) := by
        exact add_le_add hzero hbound_sum2
    _ ≤ 1 + (1 / (b * R)) * (1 + Real.log R) := by
        gcongr
    _ = 1 + (1 + Real.log R) / (b * R) := by
        field_simp [hb.ne', hRpos.ne']

private lemma F10656_shell_sum_left {R b : ℝ} {t : ℤ}
    (hR : 2 ≤ R) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (A : Finset ℕ)
    (hA : ∀ m ∈ A, m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1))
    (hAneg : ∀ m ∈ A, (t : ℝ) + (m : ℝ) ^ 2 < 0) :
    (∑ m ∈ A, min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
      1 + (1 + Real.log R) / (b * R) := by
  classical
  let f : ℕ → ℝ := fun m => min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))
  have hRpos : 0 < R := by linarith
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hnonneg : 0 ≤ 1 + (1 + Real.log R) / (b * R) := by positivity
    simpa [f] using hnonneg
  have hKpos : 0 < A.card := Finset.card_pos.mpr hne
  let K := A.card
  let e := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin K, e i ∈ A := fun i => Finset.orderEmbOfFin_mem A rfl i
  have hmap : Finset.univ.map e.toEmbedding = A := by
    dsimp [e, K]
    exact Finset.map_orderEmbOfFin_univ A rfl
  have hsum : ∑ m ∈ A, f m = ∑ i : Fin K, f (e i) := by
    conv_lhs => rw [← hmap]
    rw [Finset.sum_map]
    simp
    rfl
  have hKcard : K ≤ (Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1)).card :=
    Finset.card_le_card (fun m hm => hA m hm)
  have hKleR : (K : ℝ) ≤ R := by
    have hsub := (Nat.cast_le (α := ℝ)).mpr hKcard
    exact hsub.trans (F10656_shell_card_le hR)
  let G : ℕ → ℝ := fun j => if h : j < K then f (e ⟨j, h⟩) else 0
  have hsumG : ∑ i : Fin K, f (e i) = ∑ j ∈ Finset.range K, G j := by
    rw [← Fin.sum_univ_eq_sum_range G K]
    apply Finset.sum_congr rfl
    intro i hi
    simp [G, i.isLt]
  rw [hsum, hsumG]
  have hreflect : ∑ j ∈ Finset.range K, G j =
      ∑ j ∈ Finset.range K, G (K - 1 - j) := by
    rw [Finset.sum_range_reflect G K]
  rw [hreflect]
  have hsplit : ∑ j ∈ Finset.range K, G (K - 1 - j) =
      (∑ j ∈ Finset.range (K - 1), G (K - 1 - (j + 1))) + G (K - 1 - 0) := by
    have h := Finset.sum_range_succ' (fun j => G (K - 1 - j)) (K - 1)
    have hK : K - 1 + 1 = K := by omega
    rwa [hK] at h
  rw [hsplit]
  have hterm : ∀ j : ℕ, j < K →
      G (K - 1 - j) ≤ if j = 0 then 1 else 1 / (b * ((j : ℝ) * R)) := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [if_pos hj0]
      subst hj0
      have hK1 : K - 1 < K := by omega
      rw [show G (K - 1 - 0) = f (e ⟨K - 1, hK1⟩) by simp [G, hK1]]
      exact min_le_left _ _
    · rw [if_neg hj0]
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hidx : K - 1 - j < K := by omega
      have hG : G (K - 1 - j) = f (e ⟨K - 1 - j, hidx⟩) := by
        simp [G, hidx]
      rw [hG]
      let i : Fin K := ⟨K - 1 - j, hidx⟩
      let last : Fin K := ⟨K - 1, by omega⟩
      have hile : i ≤ last := by
        rw [Fin.le_def]
        dsimp [i, last]
        omega
      have hgap_idx : e i + (last.val - i.val) ≤ e last :=
        F10656_fin_strictMono_gap e.strictMono hile
      have hgap_eq : last.val - i.val = j := by
        dsimp [i, last]
        omega
      rw [hgap_eq] at hgap_idx
      have hgap_real : (e i : ℝ) + (j : ℝ) ≤ (e last : ℝ) := by exact_mod_cast hgap_idx
      have hei_lo : R / 2 ≤ (e i : ℝ) :=
        (F10656_shell_mem_bounds hR (hA _ (he_mem i))).1
      have hel_lo : R / 2 ≤ (e last : ℝ) :=
        (F10656_shell_mem_bounds hR (hA _ (he_mem last))).1
      have hsqdiff : ((j : ℝ) * R) ≤ (e last : ℝ) ^ 2 - (e i : ℝ) ^ 2 := by
        have hfactor : (e last : ℝ) ^ 2 - (e i : ℝ) ^ 2 =
            ((e last : ℝ) - (e i : ℝ)) * ((e last : ℝ) + (e i : ℝ)) := by ring
        rw [hfactor]
        have h1 : (j : ℝ) ≤ (e last : ℝ) - (e i : ℝ) := by linarith
        have h2 : R ≤ (e last : ℝ) + (e i : ℝ) := by linarith
        have h3 : 0 ≤ (e last : ℝ) - (e i : ℝ) := by linarith
        nlinarith [mul_nonneg h3 (sub_nonneg.mpr h1)]
      have hneg_i : (t : ℝ) + (e i : ℝ) ^ 2 < 0 := hAneg _ (he_mem i)
      have hneg_l : (t : ℝ) + (e last : ℝ) ^ 2 < 0 := hAneg _ (he_mem last)
      have hdt : |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| = -((t : ℝ) + (e i : ℝ) ^ 2) := by
        rw [show ((t + (e i : ℤ) ^ 2 : ℤ) : ℝ) = (t : ℝ) + (e i : ℝ) ^ 2 by
          push_cast; ring]
        exact abs_of_neg hneg_i
      have hd_ge : (j : ℝ) * R ≤ |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| := by
        rw [hdt]
        linarith
      have hjRpos : 0 < (j : ℝ) * R := by
        have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos
        positivity
      have hd1 : 0 ≤ |((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| := abs_nonneg _
      calc f (e i) = min 1 (1 / (b * (|((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| + 1))) := rfl
        _ ≤ 1 / (b * (|((t + (e i : ℤ) ^ 2 : ℤ) : ℝ)| + 1)) := min_le_right _ _
        _ ≤ 1 / (b * ((j : ℝ) * R)) := by
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hlast : G (K - 1 - 0) ≤ 1 := by
    have h0 := hterm 0 hKpos
    simpa using h0
  have hbound_sum : ∑ j ∈ Finset.range (K - 1), G (K - 1 - (j + 1)) ≤
      (1 / (b * R)) * ∑ j ∈ Finset.range (K - 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjlt : j < K - 1 := Finset.mem_range.mp hj
    have hjk : j + 1 < K := by omega
    have ht := hterm (j + 1) hjk
    rw [if_neg (by omega : (j + 1 : ℕ) ≠ 0)] at ht
    have he : (1 : ℝ) / (b * (((j + 1 : ℕ) : ℝ) * R)) =
        (1 / (b * R)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
      field_simp [hb.ne', hRpos.ne']
    exact ht.trans he.le
  have hharm_eq : (∑ j ∈ Finset.range (K - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      (harmonic (K - 1) : ℝ) := by
    rw [harmonic]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [one_div]
  have hharm_le : (harmonic (K - 1) : ℝ) ≤ 1 + Real.log R := by
    have h := harmonic_le_one_add_log (K - 1)
    have hlog_le : Real.log ((K - 1 : ℕ) : ℝ) ≤ Real.log R := by
      by_cases hzeroK : K - 1 = 0
      · rw [hzeroK]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · have hpos : 0 < ((K - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hzeroK
        apply Real.log_le_log hpos
        have hsub_cast : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast Nat.sub_le K 1
        exact hsub_cast.trans hKleR
    linarith
  have hbound_sum2 : ∑ j ∈ Finset.range (K - 1), G (K - 1 - (j + 1)) ≤
      (1 / (b * R)) * (harmonic (K - 1) : ℝ) := by
    rw [← hharm_eq]
    exact hbound_sum
  calc (∑ j ∈ Finset.range (K - 1), G (K - 1 - (j + 1))) + G (K - 1 - 0)
      ≤ (1 / (b * R)) * (harmonic (K - 1) : ℝ) + 1 := add_le_add hbound_sum2 hlast
    _ = 1 + (1 / (b * R)) * (harmonic (K - 1) : ℝ) := by ring
    _ ≤ 1 + (1 / (b * R)) * (1 + Real.log R) := by gcongr
    _ = 1 + (1 + Real.log R) / (b * R) := by
        field_simp [hb.ne', hRpos.ne']


/-- LEAF: L5: Shell lemma for squares.
For real R ≥ 2, 0 < b ≤ 1/2 and every t ∈ ℤ:
∑_{m ∈ ℕ, R/2 ≤ m < R} g_b(t + m²) ≤ 2 + 2(1 + log R)/(bR),
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: Consecutive squares in the range differ by 2m+1 ≥ R+1. Hence the k-th square
on either side of -t has |t+m²| ≥ kR. Each side contributes ≤ 1 + ∑_{k=1}^# 1/(bkR) ≤ 1 + (1+log #)/(bR).
Finally # {m} ≤ R/2+1 ≤ R. -/
theorem LEAF_L5_shell_lemma_for_squares {R b : ℝ} {t : ℤ}
    (hR : 2 ≤ R) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    (∑ m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1),
      min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
    2 + 2 * (1 + Real.log R) / (b * R) := by
  classical
  let S := Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1)
  let f : ℕ → ℝ := fun m => min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))
  let P : Finset ℕ := S.filter (fun m : ℕ => 0 ≤ (t : ℝ) + (m : ℝ) ^ 2)
  let N : Finset ℕ := S.filter (fun m : ℕ => ¬ 0 ≤ (t : ℝ) + (m : ℝ) ^ 2)
  have hpartition : ∑ m ∈ S, f m = ∑ m ∈ P, f m + ∑ m ∈ N, f m := by
    dsimp [P, N]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hPsub : ∀ m ∈ P, m ∈ S := fun m hm => (Finset.mem_filter.mp hm).1
  have hPpos : ∀ m ∈ P, 0 ≤ (t : ℝ) + (m : ℝ) ^ 2 := fun m hm => (Finset.mem_filter.mp hm).2
  have hNsub : ∀ m ∈ N, m ∈ S := fun m hm => (Finset.mem_filter.mp hm).1
  have hNneg : ∀ m ∈ N, (t : ℝ) + (m : ℝ) ^ 2 < 0 := fun m hm =>
    not_le.mp (Finset.mem_filter.mp hm).2
  have hright := F10656_shell_sum_right (R := R) (b := b) (t := t) hR hb hb' P hPsub hPpos
  have hleft := F10656_shell_sum_left (R := R) (b := b) (t := t) hR hb hb' N hNsub hNneg
  have htotal : ∑ m ∈ S, f m ≤
      (1 + (1 + Real.log R) / (b * R)) + (1 + (1 + Real.log R) / (b * R)) := by
    rw [hpartition]
    exact add_le_add hright hleft
  have htarget : (1 + (1 + Real.log R) / (b * R)) +
      (1 + (1 + Real.log R) / (b * R)) = 2 + 2 * (1 + Real.log R) / (b * R) := by ring
  exact htotal.trans_eq htarget

/-- PROVED. For e at most z0 at most sqrt u, the integral of 1/(t log t log(u/t)) over
[z0, sqrt u] is at most 1/log z0. -/
private theorem F10656_f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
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
private theorem F10656_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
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
  have h3 := F10656_f2_integral_le z0 u hz hzu
  unfold f2Weight
  linarith

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is nonnegative. -/
private theorem F10656_f2Weight_nonneg (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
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


/-- LEAF: L6: Square-side weight (f2 bound).
Let Y ≥ 4, P ≥ 1, z₀ = Y^(1/4) P^(-2), and assume e ≤ z₀ and z₀² ≤ √Y/2.
Then for every m ∈ SW (the square root window):
0 ≤ f2Weight(z₀, m) ≤ 2 / log z₀.
Proof: z₀ ≤ √m since m ≥ √Y/2 ≥ z₀². Nonnegativity is proved `f2Weight_nonneg`.
By `f2_integral_le`, f2Weight(z₀, m) ≤ 1/log m + 1/log z₀. Since m ≥ z₀, 1/log m ≤ 1/log z₀. -/
theorem LEAF_L6_square_side_weight {Y P : ℝ} (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2) :
    ∀ m ∈ squareWindow Y, 0 ≤ f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ∧
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ≤ 2 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := by
  intro m hm
  let z0 : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hz0e' : Real.exp 1 ≤ z0 := hz0e
  have hz0sq' : z0 ^ 2 ≤ Real.sqrt Y / 2 := hz0sq
  have hYpos : 0 < Y := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt Y := by
    have h := Real.sqrt_le_sqrt hY
    rw [show Real.sqrt 4 = (2 : ℝ) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    exact h
  have hmwin : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) < Real.sqrt Y := by
    unfold squareWindow at hm
    exact (Finset.mem_filter.mp hm).2
  have hz0pos : 0 < z0 := lt_of_lt_of_le (Real.exp_pos 1) hz0e'
  have hm_gt_one : 1 < (m : ℝ) := by
    have h1 : (Real.exp 1) ^ 2 ≤ z0 ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hz0e' 2
    have h2 : z0 ^ 2 ≤ (m : ℝ) := hz0sq'.trans hmwin.1
    have h3 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    nlinarith
  have hmpos : 0 < (m : ℝ) := by linarith
  have hzu : z0 ≤ Real.sqrt (m : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact hz0sq'.trans hmwin.1
  have hz0m : z0 ≤ (m : ℝ) := by
    have hsqrtm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    exact hzu.trans hsqrtm
  have hlogz0 : 0 < Real.log z0 := by
    have h1 : 1 ≤ Real.log z0 := by
      have := Real.log_le_log (Real.exp_pos 1) hz0e'
      rwa [Real.log_exp] at this
    linarith
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt_one
  have hlog_le : Real.log z0 ≤ Real.log (m : ℝ) := Real.log_le_log hz0pos hz0m
  refine ⟨F10656_f2Weight_nonneg z0 (m : ℝ) hz0e' hzu, ?_⟩
  have hint := F10656_f2_integral_le z0 (m : ℝ) hz0e' hzu
  have hfirst : 1 / Real.log (m : ℝ) ≤ 1 / Real.log z0 :=
    one_div_le_one_div_of_le hlogz0 hlog_le
  change f2Weight z0 (m : ℝ) ≤ 2 / Real.log z0
  unfold f2Weight
  exact (add_le_add hfirst hint).trans_eq (by ring)

/-- PROVED. P0088 page 7: e(k beta) integrates to one over [-1/2, 1/2] when k = 0 and to
zero otherwise. -/
private theorem F10656_fourier_interval_integral (k : ℤ) :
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

/-- PROVED. P0088 page 7 display 27: the integral of e(k beta) over [-b, b] is 2b for k = 0
and sin(2 pi k b)/(pi k) otherwise. -/
private theorem F10656_fourier_symm_integral (k : ℤ) (b : ℝ) :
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
private theorem F10656_integral_expand (X Y P c d : ℝ) (n : ℕ) :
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
private theorem F10656_tail_kernel_identity (X Y P b : ℝ) (n : ℕ) :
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
  rw [F10656_integral_expand, F10656_integral_expand, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [F10656_fourier_interval_integral, F10656_fourier_symm_integral]
  split_ifs <;> push_cast <;> ring


private theorem F10656_sq_window_eq_Ico (Y : ℝ) :
    squareWindow Y = Finset.Ico ⌈Real.sqrt Y / 2⌉₊ ⌈Real.sqrt Y⌉₊ := by
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    Nat.ceil_le, Nat.lt_ceil]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le), h⟩

private lemma F10656_squareWindow_eq_Icc {Y : ℝ} (hR : 2 ≤ Real.sqrt Y) :
    squareWindow Y = Finset.Icc (⌈Real.sqrt Y / 2⌉₊) (⌈Real.sqrt Y⌉₊ - 1) := by
  rw [F10656_sq_window_eq_Ico]
  have hb : 1 ≤ ⌈Real.sqrt Y⌉₊ := by
    have h := Nat.le_ceil (Real.sqrt Y)
    exact_mod_cast (le_trans (by linarith : (1 : ℝ) ≤ Real.sqrt Y) h)
  ext m
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma F10656_sum_Icc_eq_range (f : ℕ → ℝ) (a N : ℕ) :
    (∑ m ∈ Finset.Icc a (a + N), f m) =
      ∑ i ∈ Finset.range (N + 1), f (a + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc a (a + N)]
  have h : a + N + 1 = a + (N + 1) := by omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp

private lemma F10656_squareWindow_sum_bound {Y b : ℝ} {t : ℤ}
    (hY : 0 < Y) (hR : 2 ≤ Real.sqrt Y) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    (∑ m ∈ squareWindow Y,
      min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
      2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) := by
  rw [F10656_squareWindow_eq_Icc hR]
  exact LEAF_L5_shell_lemma_for_squares (R := Real.sqrt Y) (b := b) (t := t) hR hb hb'

private lemma F10656_exp_eq_fourier (n : ℕ) (β : ℝ) :
    (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring



private lemma F10656_tail_norm_form (f : ℝ → ℂ) (b : ℝ) (hf : Continuous f) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (f β - ∫ γ in (-b)..b, f γ)) =
      (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f β) - (∫ γ in (-b)..b, f γ) := by
  have hint : IntervalIntegrable f MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const]
  norm_num

/-- LEAF: L7: Tail bound for one q, uniform in the window.
For all real X ≥ 3 and 0 < Y ≤ X with R = √Y ≥ 2, all P ≥ 1 with z₀ as in L6
(so e ≤ z₀ and z₀² ≤ R/2), all 0 < b ≤ 1/2 and all n:
|∫_{-1/2}^{1/2} F - ∫_{-b}^{b} F| ≤ (24 / log z₀) (2 + 2(1 + log R)/(bR)),
where F = e(-nβ) T₁(X,Y,β) T₂(Y,P,β).
No relation between Y and X beyond Y ≤ X is needed.
This lemma replaces `tail_bound`/`kernel_sum_bound` and removes their ε ≤ 7/18 restriction. -/
theorem LEAF_L7_tail_bound_uniform {X Y P : ℝ} {n : ℕ} {b : ℝ}
    (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X)
    (hR : 2 ≤ Real.sqrt Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2)
    (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β -
      ∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β‖ ≤
    24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) *
      (2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) := by
  classical
  let z0 : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let R : ℝ := Real.sqrt Y
  let B0 : ℝ := 2 + 2 * (1 + Real.log R) / (b * R)
  let K : ℤ → ℝ := fun k =>
    (fun (bb : ℝ) (kk : ℤ) =>
      (if kk = 0 then (1 : ℝ) else 0) -
        (if kk = 0 then 2 * bb else
          Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k
  have hRpos : 0 < R := Real.sqrt_pos.mpr hY
  have hY4 : 4 ≤ Y := by
    have hs := Real.sq_sqrt hY.le
    nlinarith
  have hz0e' : Real.exp 1 ≤ z0 := hz0e
  have hz0sq' : z0 ^ 2 ≤ Real.sqrt Y / 2 := hz0sq
  have hz0pos : 0 < z0 := lt_of_lt_of_le (Real.exp_pos 1) hz0e'
  have hlogz0 : 0 < Real.log z0 := by
    have h := Real.log_le_log (Real.exp_pos 1) hz0e'
    rw [Real.log_exp] at h
    linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hB0nn : 0 ≤ B0 := by dsimp [B0]; positivity
  have hAcont : Continuous (fun β : ℝ =>
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β) := by
    unfold T1 T2
    fun_prop
  rw [F10656_tail_norm_form (fun β : ℝ =>
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β) b hAcont]
  have hIeq : ∀ c d : ℝ,
      (∫ β in c..d,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β) =
      ∫ β in c..d,
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) := by
    intro c d
    apply intervalIntegral.integral_congr
    intro β hβ
    dsimp only
    rw [F10656_exp_eq_fourier n β]
    ring
  have hI1 := hIeq (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hI2 := hIeq (-b) b
  rw [hI1, hI2, F10656_tail_kernel_identity X Y P b n, Complex.norm_real, Real.norm_eq_abs]
  change |∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
      1 / Real.log (m1 : ℝ) * f2Weight z0 (m2 : ℝ) *
        K (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
    24 / Real.log z0 * B0
  let inner : ℕ → ℝ := fun m2 => ∑ m1 ∈ primeWindow X Y,
    1 / Real.log (m1 : ℝ) * K (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
  have hdouble_eq : (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
      1 / Real.log (m1 : ℝ) * f2Weight z0 (m2 : ℝ) *
        K (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) =
      ∑ m2 ∈ squareWindow Y, f2Weight z0 (m2 : ℝ) * inner m2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m2 hm
    dsimp [inner]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m1 hm1
    ring
  rw [hdouble_eq]
  obtain ⟨W', m_lo, N, hWdisj, hWsumC, hWpos, hWlo⟩ :=
    LEAF_L4_log_weight_on_window hX hY hYX
  have hreal : ∀ d : ℕ → ℝ,
      ∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ) : ℝ) * d m =
      ∑ m ∈ W', (1 / Real.log (m : ℝ) : ℝ) * d m := by
    intro d
    apply Complex.ofReal_injective
    have h := hWsumC (fun m => (d m : ℂ))
    calc ((∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ) : ℝ) * d m : ℝ) : ℂ)
        = ∑ m ∈ primeWindow X Y, ((1 / Real.log (m : ℝ) : ℝ) : ℂ) * (d m : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          ring
      _ = ∑ m ∈ primeWindow X Y, (1 : ℂ) / (Real.log (m : ℝ) : ℂ) * (d m : ℂ) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hfac : ((1 / Real.log (m : ℝ) : ℝ) : ℂ) =
              (1 : ℂ) / (Real.log (m : ℝ) : ℂ) := by
            rw [Complex.ofReal_div]
            norm_num
          rw [hfac]
      _ = ∑ m ∈ W', (1 : ℂ) / (Real.log (m : ℝ) : ℂ) * (d m : ℂ) := h
      _ = ∑ m ∈ W', ((1 / Real.log (m : ℝ) : ℝ) : ℂ) * (d m : ℂ) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hfac : ((1 / Real.log (m : ℝ) : ℝ) : ℂ) =
              (1 : ℂ) / (Real.log (m : ℝ) : ℂ) := by
            rw [Complex.ofReal_div]
            norm_num
          rw [hfac]
      _ = ((∑ m ∈ W', (1 / Real.log (m : ℝ) : ℝ) * d m : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          ring
  have hinner_bound : ∑ m2 ∈ squareWindow Y, |inner m2| ≤ 12 * B0 := by
    rcases hWdisj with hWempty | hWint
    · have hinner0 : ∀ m2 : ℕ, inner m2 = 0 := by
        intro m2
        dsimp [inner]
        rw [hreal (fun m1 => K (-(n : ℤ) + (m1 : ℤ) + (m2 : ℤ) ^ 2))]
        rw [hWempty]
        simp
      have hsum0 : ∑ m2 ∈ squareWindow Y, |inner m2| = 0 := by simp [hinner0]
      rw [hsum0]
      exact mul_nonneg (by norm_num) hB0nn
    · have hneW : W' ≠ ∅ := by
        rw [hWint]
        intro h
        have hm : m_lo ∈ (∅ : Finset ℕ) := by rw [← h]; simp
        exact Finset.notMem_empty _ hm
      have hposW := hWpos.resolve_left hneW
      have hloW := hWlo.resolve_left hneW
      let w : ℕ → ℝ := fun i => 1 / Real.log ((m_lo + i : ℕ) : ℝ)
      have hw_nonneg : ∀ i, i ≤ N → 0 ≤ w i := by
        intro i hi
        have hmem : m_lo + i ∈ W' := by rw [hWint]; simp; omega
        have hlog : 0 < Real.log ((m_lo + i : ℕ) : ℝ) := (hposW _ hmem).2.1
        dsimp [w]
        exact div_nonneg zero_le_one hlog.le
      have hw_mono : ∀ i, i < N → w (i + 1) ≤ w i := by
        intro i hi
        have hm1 : m_lo + i ∈ W' := by rw [hWint]; simp; omega
        have hm2 : m_lo + (i + 1) ∈ W' := by rw [hWint]; simp; omega
        have hp1 : (1 : ℝ) < ((m_lo + i : ℕ) : ℝ) := (hposW _ hm1).1
        have hlp : 0 < Real.log ((m_lo + i : ℕ) : ℝ) := (hposW _ hm1).2.1
        have hle_nat : m_lo + i ≤ m_lo + (i + 1) := by omega
        have hle_real : ((m_lo + i : ℕ) : ℝ) ≤ ((m_lo + (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        have hlog_le := Real.log_le_log (lt_trans zero_lt_one hp1) hle_real
        dsimp [w]
        exact one_div_le_one_div_of_le hlp hlog_le
      have hw0_lt : w 0 < 3 / 2 := by
        dsimp [w]
        simpa using hloW
      have hwtele : ∑ i ∈ Finset.range N, (w i - w (i + 1)) = w 0 - w N :=
        Finset.sum_range_sub' w N
      let s0 : ℕ → ℤ := fun m2 => -(n : ℤ) + (m_lo : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)
      let g : ℤ → ℝ := fun k => min 1 (1 / (b * (|(k : ℝ)| + 1)))
      have hinner_repr : ∀ m2 : ℕ,
          inner m2 = ∑ i ∈ Finset.range (N + 1), w i *
            (if (s0 m2 + (i : ℤ)) = 0 then (1 : ℝ) - 2 * b
             else -Real.sin (2 * Real.pi * ((s0 m2 + (i : ℤ) : ℤ) : ℝ) * b) /
                (Real.pi * ((s0 m2 + (i : ℤ) : ℤ) : ℝ))) := by
        intro m2
        dsimp [inner]
        rw [hreal (fun m1 => K (-(n : ℤ) + (m1 : ℤ) + (m2 : ℤ) ^ 2))]
        rw [hWint, F10656_sum_Icc_eq_range]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [w]
        have harg : (-(n : ℤ) + ((m_lo : ℤ) + (i : ℤ)) + (m2 : ℤ) ^ 2) =
            s0 m2 + (i : ℤ) := by
          dsimp [s0]
          push_cast
          ring
        have hKeq : K (s0 m2 + (i : ℤ)) =
            (if (s0 m2 + (i : ℤ)) = 0 then (1 : ℝ) - 2 * b
             else -Real.sin (2 * Real.pi * ((s0 m2 + (i : ℤ) : ℤ) : ℝ) * b) /
                (Real.pi * ((s0 m2 + (i : ℤ) : ℤ) : ℝ))) := by
          dsimp [K]
          exact (F10656_Kb_eq b (s0 m2 + (i : ℤ))).symm
        rw [harg, hKeq]
      have hL3_bound : ∀ m2 : ℕ, |inner m2| ≤
          4 * (w N * g (s0 m2 + (N : ℤ)) + w 0 * g (s0 m2 - 1) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * g (s0 m2 + (i : ℤ))) := by
        intro m2
        rw [hinner_repr m2]
        have h := LEAF_L3_refined_abel_bound (N := N) (s := s0 m2) (b := b) (w := w)
          hb hb' (fun i hi => hw_mono i hi) hw_nonneg
        simpa [g] using h
      have hsquare_sum : ∀ a : ℤ,
          ∑ m2 ∈ squareWindow Y, g (a + ((m2 ^ 2 : ℕ) : ℤ)) ≤ B0 := by
        intro a
        have h := F10656_squareWindow_sum_bound (Y := Y) (b := b) (t := a) hY hR hb hb'
        have hB : 2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) = B0 := by
          dsimp [B0, R]
        rw [hB] at h
        have heq : (∑ m2 ∈ squareWindow Y, g (a + ((m2 ^ 2 : ℕ) : ℤ))) =
            ∑ m2 ∈ squareWindow Y,
              min 1 (1 / (b * (|((a + (m2 : ℤ) ^ 2 : ℤ) : ℝ)| + 1))) := by
          apply Finset.sum_congr rfl
          intro m2 hm
          dsimp [g]
        rw [heq]
        exact h
      have hsum_ge : ∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ)) ≤ B0 := by
        have heq : (∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ))) =
            ∑ m2 ∈ squareWindow Y,
              g ((((m_lo + N : ℕ) : ℤ) - (n : ℤ)) + ((m2 ^ 2 : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro m2 hm
          congr 1
          dsimp [s0]
          push_cast
          ring
        rw [heq]
        exact hsquare_sum _
      have hsum_lo : ∑ m2 ∈ squareWindow Y, g (s0 m2 - 1) ≤ B0 := by
        have heq : (∑ m2 ∈ squareWindow Y, g (s0 m2 - 1)) =
            ∑ m2 ∈ squareWindow Y,
              g (((((m_lo : ℕ) : ℤ) - 1) - (n : ℤ)) + ((m2 ^ 2 : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro m2 hm
          congr 1
          dsimp [s0]
          push_cast
          ring
        rw [heq]
        exact hsquare_sum _
      have hsum_i : ∀ i : ℕ, ∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ)) ≤ B0 := by
        intro i
        have heq : (∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ))) =
            ∑ m2 ∈ squareWindow Y,
              g ((((m_lo + i : ℕ) : ℤ) - (n : ℤ)) + ((m2 ^ 2 : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro m2 hm
          congr 1
          dsimp [s0]
          push_cast
          ring
        rw [heq]
        exact hsquare_sum _
      have hsum_inner_le : ∑ m2 ∈ squareWindow Y, |inner m2| ≤
          ∑ m2 ∈ squareWindow Y, 4 * (w N * g (s0 m2 + (N : ℤ)) +
            w 0 * g (s0 m2 - 1) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * g (s0 m2 + (i : ℤ))) :=
        Finset.sum_le_sum (fun m2 hm => hL3_bound m2)
      have hexpand : (∑ m2 ∈ squareWindow Y, 4 * (w N * g (s0 m2 + (N : ℤ)) +
            w 0 * g (s0 m2 - 1) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * g (s0 m2 + (i : ℤ)))) =
          4 * (w N * (∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ))) +
            w 0 * (∑ m2 ∈ squareWindow Y, g (s0 m2 - 1)) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              (∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ)))) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [← Finset.mul_sum]
          · rw [← Finset.mul_sum]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
      have hbounded : 4 * (w N * (∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ))) +
            w 0 * (∑ m2 ∈ squareWindow Y, g (s0 m2 - 1)) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              (∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ)))) ≤
          4 * (w N * B0 + w 0 * B0 +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * B0) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hA : w N * (∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ))) ≤ w N * B0 :=
          mul_le_mul_of_nonneg_left hsum_ge (hw_nonneg N le_rfl)
        have hB : w 0 * (∑ m2 ∈ squareWindow Y, g (s0 m2 - 1)) ≤ w 0 * B0 :=
          mul_le_mul_of_nonneg_left hsum_lo (hw_nonneg 0 (Nat.zero_le N))
        have hC : ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              (∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ))) ≤
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * B0 := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hsum_i i)
            (sub_nonneg.mpr (hw_mono i (Finset.mem_range.mp hi)))
        linarith
      have hbase : 4 * (w N * B0 + w 0 * B0 +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * B0) = 8 * w 0 * B0 := by
        rw [← Finset.sum_mul, hwtele]
        ring
      have hfinal : 8 * w 0 * B0 ≤ 12 * B0 := by
        have hw0_le : w 0 ≤ 3 / 2 := le_of_lt hw0_lt
        nlinarith [hw0_le, hB0nn]
      calc ∑ m2 ∈ squareWindow Y, |inner m2|
          ≤ ∑ m2 ∈ squareWindow Y, 4 * (w N * g (s0 m2 + (N : ℤ)) +
              w 0 * g (s0 m2 - 1) +
              ∑ i ∈ Finset.range N, (w i - w (i + 1)) * g (s0 m2 + (i : ℤ))) :=
            hsum_inner_le
        _ = 4 * (w N * (∑ m2 ∈ squareWindow Y, g (s0 m2 + (N : ℤ))) +
              w 0 * (∑ m2 ∈ squareWindow Y, g (s0 m2 - 1)) +
              ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
                (∑ m2 ∈ squareWindow Y, g (s0 m2 + (i : ℤ)))) := hexpand
        _ ≤ 4 * (w N * B0 + w 0 * B0 +
              ∑ i ∈ Finset.range N, (w i - w (i + 1)) * B0) := hbounded
        _ = 8 * w 0 * B0 := hbase
        _ ≤ 12 * B0 := hfinal
  calc |∑ m2 ∈ squareWindow Y, f2Weight z0 (m2 : ℝ) * inner m2|
      ≤ ∑ m2 ∈ squareWindow Y, |f2Weight z0 (m2 : ℝ) * inner m2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m2 ∈ squareWindow Y, |f2Weight z0 (m2 : ℝ)| * |inner m2| := by
        simp_rw [abs_mul]
    _ ≤ ∑ m2 ∈ squareWindow Y, (2 / Real.log z0) * |inner m2| := by
        apply Finset.sum_le_sum
        intro m2 hm
        have hf := LEAF_L6_square_side_weight (Y := Y) (P := P) hY4 hP hz0e hz0sq m2 hm
        have hfabs : |f2Weight z0 (m2 : ℝ)| ≤ 2 / Real.log z0 := by
          rw [abs_of_nonneg hf.1]
          exact hf.2
        exact mul_le_mul_of_nonneg_right hfabs (abs_nonneg _)
    _ = (2 / Real.log z0) * ∑ m2 ∈ squareWindow Y, |inner m2| := by
        rw [Finset.mul_sum]
    _ ≤ (2 / Real.log z0) * (12 * B0) := by
        apply mul_le_mul_of_nonneg_left hinner_bound
        exact div_nonneg zero_le_two hlogz0.le
    _ = 24 / Real.log z0 * B0 := by ring

/-- LEAF: L8: Arc sum on the low-θ₂ range.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₈ such that for X ≥ X₈ and
Y^(2/3+η) P^(-4) ≤ H ≤ Y P^(-4), the identity of Step 1 holds.
Proof: apply `widths_small` with K = Y^(2/3), using 4P^6 ≤ X^(7/18) ≤ K ≤ Y;
K P^(-4) ≤ Y^(2/3+η) P^(-4) ≤ H (needs Y ≥ 1); then apply `termA_eq_general`. -/
theorem LEAF_L8_arc_sum_low_theta {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  sorry

private lemma F10656_eventually_log_rpow_le {r s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ r ≤ c * X ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hX0 : 0 ≤ X := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog r),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0 s)] at hX
  exact hX

/-- LEAF: L9: Parameters and constant.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₉ such that for X ≥ X₉, with
L = log X, P = L^B, Y = X^(7/12+ε/2), R = √Y, z₀ = Y^(1/4) P^(-2):
(a) L ≥ 2 and P ≥ 1;
(b) 4P^6 ≤ X^(7/18);
(c) P^3/Y ≤ 1/2 (so 0 < b_q ≤ 1/2 for 1 ≤ q ≤ P) and Y P^(-3) > 1;
(d) z₀ ≥ e;
(e) P^4 ≥ 2 (equivalent to z₀² ≤ R/2);
(f) log z₀ ≥ L/10 (from log z₀ ≥ 7/48 L - 2B log L);
(g) 480 P/L ≤ 480 R P^(-1/4); also 1+log R ≤ L, since Y ≤ X.
All of (a)–(g) are "a fixed power of X beats a power of log X", uniform in ε because X^(7/12) ≤ Y ≤ X.
Then the leaf holds with C = 960, X₀ = max(X₈, X₉, threshold of R_gt_one). -/
theorem LEAF_L9_parameters {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X9 : ℝ, ∀ X : ℝ, X9 ≤ X →
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
  classical
  let s : ℝ := 7 / 12 + ε / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le1 : s ≤ 1 := by dsimp [s]; linarith
  have hX3 : ∀ᶠ X : ℝ in Filter.atTop, (3 : ℝ) ≤ X := Filter.eventually_ge_atTop 3
  have hLbig : ∀ᶠ X : ℝ in Filter.atTop, Real.exp 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  have hPbig : ∀ᶠ X : ℝ in Filter.atTop, (2 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have hP6 : ∀ᶠ X : ℝ in Filter.atTop,
      4 * (Real.log X ^ B) ^ 6 ≤ X ^ (7 / 18 : ℝ) := by
    have h := F10656_eventually_log_rpow_le (r := 6 * B) (s := 7 / 18)
      (c := 1 / 4) (by norm_num) (by norm_num)
    filter_upwards [h, hX3] with X hX hX3'
    have hX0 : 0 < X := by linarith
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpow : (Real.log X ^ B) ^ (6 : ℕ) = Real.log X ^ (6 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      congr 1
      push_cast
      ring
    rw [hpow]
    nlinarith
  have hP3Y : ∀ᶠ X : ℝ in Filter.atTop,
      (Real.log X ^ B) ^ 3 ≤ windowY X ε / 2 := by
    have h := F10656_eventually_log_rpow_le (r := 3 * B) (s := s)
      (c := 1 / 2) hs_pos (by norm_num)
    filter_upwards [h, hX3] with X hX hX3'
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpow : (Real.log X ^ B) ^ (3 : ℕ) = Real.log X ^ (3 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      congr 1
      push_cast
      ring
    have hY : windowY X ε = X ^ s := by
      rw [windowY]
    rw [hpow, hY]
    simpa [div_eq_mul_inv, mul_comm] using hX
  have hz0e : ∀ᶠ X : ℝ in Filter.atTop,
      Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    have h := F10656_eventually_log_rpow_le (r := 2 * B) (s := s / 4)
      (c := (Real.exp 1)⁻¹) (by positivity) (by positivity)
    filter_upwards [h, hX3] with X hX hX3'
    have hX0 : 0 < X := by linarith
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hP2 : (Real.log X ^ B) ^ 2 = Real.log X ^ (2 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      congr 1
      push_cast
      ring
    have hY4 : windowY X ε ^ (1 / 4 : ℝ) = X ^ (s / 4) := by
      rw [windowY]
      change (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) = X ^ (s / 4)
      rw [← Real.rpow_mul hX0.le]
      congr 1
      dsimp [s]
      ring
    have hPpos : 0 < Real.log X ^ B :=
      Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
    have hzform : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) =
        X ^ (s / 4) / (Real.log X ^ B) ^ 2 := by
      rw [hY4, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    rw [hzform]
    apply (le_div_iff₀ (pow_pos hPpos 2)).2
    calc Real.exp 1 * (Real.log X ^ B) ^ 2
        = Real.exp 1 * Real.log X ^ (2 * B) := by rw [hP2]
      _ ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * X ^ (s / 4)) :=
          mul_le_mul_of_nonneg_left hX (Real.exp_pos 1).le
      _ = X ^ (s / 4) := by field_simp [(Real.exp_pos 1).ne']
  have hpowR : ∀ᶠ X : ℝ in Filter.atTop,
      (Real.log X ^ B) ^ (5 / 4 : ℝ) ≤ Real.sqrt (windowY X ε) := by
    have h := F10656_eventually_log_rpow_le (r := 5 * B / 4) (s := s / 2)
      (c := 1) (by positivity) (by norm_num)
    filter_upwards [h, hX3] with X hX hX3'
    have hX0 : 0 < X := by linarith
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpow : (Real.log X ^ B) ^ (5 / 4 : ℝ) = Real.log X ^ (5 * B / 4) := by
      rw [← Real.rpow_mul hL0]
      congr 1
      ring
    have hR : Real.sqrt (windowY X ε) = X ^ (s / 2) := by
      rw [windowY, Real.sqrt_eq_rpow]
      change (X ^ (7 / 12 + ε / 2)) ^ (1 / 2 : ℝ) = X ^ (s / 2)
      rw [← Real.rpow_mul hX0.le]
      congr 1
      dsimp [s]
      ring
    rw [hpow, hR]
    simpa using hX
  have hlogz : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) ≥
        Real.log X / 10 := by
    have hc : 0 < (s / 4 - 1 / 10) / (2 * B) := by
      have hspos : 0 < s / 4 - 1 / 10 := by dsimp [s]; linarith
      positivity
    have hll := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound hc
    filter_upwards [hll, hLbig, hX3] with X hllX hLbigX hX3'
    have hX0 : 0 < X := by linarith
    have hLpos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) hLbigX
    have hLbig1 : 1 ≤ Real.log X := by
      have := Real.exp_one_gt_two
      linarith
    have hlogLpos : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hLbig1
    have hll' : Real.log (Real.log X) ≤
        ((s / 4 - 1 / 10) / (2 * B)) * Real.log X := by
      simpa [Function.comp_apply, Real.norm_of_nonneg hLpos.le,
        Real.norm_of_nonneg hlogLpos] using hllX
    have hlogz_eq : Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) =
        (s / 4) * Real.log X - 2 * B * Real.log (Real.log X) := by
      have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
      have hY4 : windowY X ε ^ (1 / 4 : ℝ) = X ^ (s / 4) := by
        rw [windowY]
        change (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) = X ^ (s / 4)
        rw [← Real.rpow_mul hX0.le]
        congr 1
        dsimp [s]
        ring
      rw [hY4, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hX0 _))
        (ne_of_gt (zpow_pos hPpos _))]
      rw [Real.log_rpow hX0, Real.log_zpow, Real.log_rpow hLpos]
      ring
    rw [hlogz_eq]
    have h2Bpos : 0 < 2 * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hll' h2Bpos.le
    have hsimp : (2 * B) * (((s / 4 - 1 / 10) / (2 * B)) * Real.log X) =
        (s / 4 - 1 / 10) * Real.log X := by
      field_simp [show B ≠ 0 by positivity]
    rw [hsimp] at hmul
    linarith
  have hev : ∀ᶠ X : ℝ in Filter.atTop,
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
    filter_upwards [hLbig, hX3, hPbig, hP6, hP3Y, hz0e, hpowR, hlogz] with
      X hLbigX hX3X hPbigX hP6X hP3YX hz0X hpowRX hlogzX
    dsimp only
    have hXpos : 0 < X := by linarith
    have hLpos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) hLbigX
    have hL2 : 2 ≤ Real.log X := by
      have := Real.exp_one_gt_two
      linarith
    have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
    have hP1 : 1 ≤ Real.log X ^ B := by linarith
    have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
    have hRpos : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hYpos
    have hP3pos : 0 < (Real.log X ^ B) ^ 3 := by positivity
    refine ⟨hL2, hP1, hP6X, ?_, ?_, hz0X, ?_, hlogzX, ?_, ?_⟩
    · rw [div_le_iff₀ hYpos]
      nlinarith
    · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      exact (one_lt_div (show (0 : ℝ) < (Real.log X ^ B) ^ 3 by positivity)).2 (by nlinarith)
    · calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (Real.log X ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hPbigX 4
    · have hP14pos : 0 < (Real.log X ^ B) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos hPpos _
      have hmul : (Real.log X ^ B) * (Real.log X ^ B) ^ (1 / 4 : ℝ) ≤
          Real.sqrt (windowY X ε) * Real.log X := by
        have hPadd : (Real.log X ^ B) * (Real.log X ^ B) ^ (1 / 4 : ℝ) =
            (Real.log X ^ B) ^ (5 / 4 : ℝ) := by
          have h := Real.rpow_add hPpos 1 (1 / 4)
          rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num, Real.rpow_one] at h
          exact h.symm
        calc (Real.log X ^ B) * (Real.log X ^ B) ^ (1 / 4 : ℝ)
            = (Real.log X ^ B) ^ (5 / 4 : ℝ) := hPadd
          _ ≤ Real.sqrt (windowY X ε) := hpowRX
          _ ≤ Real.sqrt (windowY X ε) * Real.log X :=
              le_mul_of_one_le_right hRpos.le (by linarith)
      have hmain : (Real.log X ^ B) / Real.log X ≤
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
        rw [div_le_iff₀ hLpos]
        have hrewrite : Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) *
              Real.log X =
            Real.sqrt (windowY X ε) * Real.log X / (Real.log X ^ B) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg hPpos.le, div_eq_mul_inv]
          ring
        rw [hrewrite]
        exact (le_div_iff₀ hP14pos).2 hmul
      calc 480 * (Real.log X ^ B) / Real.log X
          = 480 * ((Real.log X ^ B) / Real.log X) := by ring
        _ ≤ 480 * (Real.sqrt (windowY X ε) *
              (Real.log X ^ B) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmain (by norm_num)
        _ = 480 * Real.sqrt (windowY X ε) *
              (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by ring
    · have hlogR : Real.log (Real.sqrt (windowY X ε)) = s * Real.log X / 2 := by
        rw [Real.log_sqrt hYpos.le, windowY, Real.log_rpow hXpos]
      have hlogRle : Real.log (Real.sqrt (windowY X ε)) ≤ Real.log X / 2 := by
        rw [hlogR]
        have hsL : s * Real.log X ≤ Real.log X := by
          nlinarith [hLpos]
        nlinarith
      linarith
  obtain ⟨X9, hX9⟩ := Filter.eventually_atTop.mp hev
  exact ⟨X9, fun X hX => hX9 X hX⟩


private lemma F10656_z0_sq_le {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (hP4 : 2 ≤ P ^ 4) :
    (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2 := by
  have hsq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 = Real.sqrt Y / P ^ 4 := by
    rw [mul_pow]
    have e1 : (Y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, Real.sqrt_eq_rpow]
      norm_num
    have e2 : (P ^ (-2 : ℤ)) ^ 2 = (P ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat, inv_pow]
      have h : (P ^ 2) ^ 2 = P ^ 4 := by ring
      rw [h]
    rw [e1, e2, div_eq_mul_inv]
  rw [hsq]
  rw [div_le_div_iff₀ (pow_pos hP 4) (by norm_num)]
  nlinarith [Real.sqrt_nonneg Y]

/-- LEAF: L10: Assembly of the tail bound for one q using L3–L7.
For all B > 0, 0 < ε ≤ 5/6, η > 0, there exists C₇ such that for all X ≥ max(X₈, X₉)
and H in the range, for all n : ℕ and all q ≤ P = log X ^ B,
|T_q| ≤ C₇ * √Y * P^(-1/4), where T_q = ∫_{-1/2}^{1/2} F - ∫_{-b_q}^{b_q} F.
This combines L3 (refined Abel), L4 (log weight), L5 (shell lemma), L6 (f2 weight),
and L7 (uniform tail bound). -/
theorem LEAF_L10_tail_assembly {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C7 X10 : ℝ, 0 < C7 ∧ ∀ X H : ℝ, X10 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        let Y := windowY X ε
        let P := Real.log X ^ B
        let b_q := P ^ 3 / (q * Y)
        let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
        ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β -
          ∫ β in (-b_q)..b_q,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β‖ ≤
          C7 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨X9, hX9⟩ := LEAF_L9_parameters hB hε hε' hη
  have hR_ev : ∀ᶠ X : ℝ in Filter.atTop,
      2 ≤ Real.sqrt (windowY X ε) := by
    have hs : 0 < (7 / 12 + ε / 2) := by positivity
    have ht : Filter.Tendsto (fun X : ℝ => windowY X ε) Filter.atTop Filter.atTop := by
      dsimp [windowY]
      exact tendsto_rpow_atTop hs
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with X hX
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  obtain ⟨Xr, hXr⟩ := Filter.eventually_atTop.mp hR_ev
  refine ⟨960, max (max X9 Xr) 3, by norm_num, ?_⟩
  intro X H hX hlo hhi n q hq hqP
  have hX9le : X9 ≤ X :=
    (le_trans (le_max_left X9 Xr) (le_max_left (max X9 Xr) 3)).trans hX
  have hXrle : Xr ≤ X :=
    (le_trans (le_max_right X9 Xr) (le_max_left (max X9 Xr) 3)).trans hX
  have hX3 : 3 ≤ X := (le_max_right (max X9 Xr) 3).trans hX
  dsimp only
  let L : ℝ := Real.log X
  let P : ℝ := L ^ B
  let Y : ℝ := windowY X ε
  let R : ℝ := Real.sqrt Y
  let z0 : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let bq : ℝ := P ^ 3 / ((q : ℝ) * Y)
  have hp := hX9 X hX9le
  dsimp only at hp
  rcases hp with ⟨hL2, hP1, hP6, hP3Y, hYP3, hz0e, hP4, hlogz, h480, hlogR⟩
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hPpos : 0 < P := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hYpos : 0 < Y := by
    dsimp [Y, windowY]
    exact Real.rpow_pos_of_pos hXpos _
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    have hs1 : 7 / 12 + ε / 2 ≤ 1 := by linarith
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) hs1
  have hR2 : 2 ≤ R := hXr X hXrle
  have hRpos : 0 < R := by linarith
  have hR2sq : R ^ 2 = Y := by
    dsimp [R]
    exact Real.sq_sqrt hYpos.le
  have hz0sq : z0 ^ 2 ≤ R / 2 := by
    have h := F10656_z0_sq_le (Y := Y) (P := P) hYpos hPpos (by linarith [hP4])
    dsimp [R] at h ⊢
    exact h
  have hbqpos : 0 < bq := by
    dsimp [bq]
    positivity
  have hbq_le : bq ≤ 1 / 2 := by
    dsimp [bq]
    have hqY : 0 < (q : ℝ) * Y := by positivity
    have h1 : P ^ 3 / ((q : ℝ) * Y) ≤ P ^ 3 / Y := by
      rw [div_le_div_iff₀ hqY hYpos]
      have hm := mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℝ) ≤ P ^ 3 * Y)
      nlinarith [hm]
    exact h1.trans hP3Y
  have hAcont : Continuous (fun β : ℝ =>
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β) := by
    unfold T1 T2
    fun_prop
  have htail := LEAF_L7_tail_bound_uniform (X := X) (Y := Y) (P := P) (n := n) (b := bq)
    hX3 hYpos hYX hR2 hP1 hz0e hz0sq hbqpos hbq_le
  rw [F10656_tail_norm_form (fun β : ℝ =>
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β) bq hAcont] at htail
  have hlogz0pos : 0 < Real.log z0 := by
    have h := Real.log_le_log (Real.exp_pos 1) hz0e
    rw [Real.log_exp] at h
    linarith
  have h24le : 24 / Real.log z0 ≤ 240 / L := by
    rw [div_le_div_iff₀ hlogz0pos hLpos]
    nlinarith [hlogz]
  have hBbound : 2 + 2 * (1 + Real.log R) / (bq * R) ≤
      2 + 2 * (L * (R / P ^ 2)) := by
    have hinv_le : 1 / (bq * R) ≤ R / P ^ 2 := by
      have h1 : 1 / (bq * R) = (q : ℝ) * R / P ^ 3 := by
        dsimp [bq]
        rw [← hR2sq]
        field_simp [hPpos.ne', hRpos.ne', hqpos.ne']
      rw [h1]
      have hqP' : (q : ℝ) ≤ P := hqP
      rw [div_le_div_iff₀ (pow_pos hPpos 3) (pow_pos hPpos 2)]
      have hmul := mul_le_mul_of_nonneg_left hqP'
        (by positivity : (0 : ℝ) ≤ R * P ^ 2)
      nlinarith [hmul]
    have h1 : (1 + Real.log R) / (bq * R) ≤ L * (R / P ^ 2) := by
      have hleft : (1 + Real.log R) / (bq * R) =
          (1 + Real.log R) * (1 / (bq * R)) := by ring
      rw [hleft]
      exact mul_le_mul hlogR hinv_le (by positivity) (by linarith)
    have h2 : 2 * ((1 + Real.log R) / (bq * R)) ≤ 2 * (L * (R / P ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * (1 + Real.log R) / (bq * R) =
        2 * ((1 + Real.log R) / (bq * R)) := by ring
    linarith [h2, heq]
  have hBnn : 0 ≤ 2 + 2 * (1 + Real.log R) / (bq * R) := by
    have hlogRnn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have h24nn : 0 ≤ 240 / L := by positivity
  rw [F10656_tail_norm_form (fun β : ℝ =>
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β) bq hAcont]
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            T1 X Y β * T2 Y P β) -
        (∫ β in (-bq)..bq,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            T1 X Y β * T2 Y P β)‖
      ≤ 24 / Real.log z0 * (2 + 2 * (1 + Real.log R) / (bq * R)) := htail
    _ ≤ 240 / L * (2 + 2 * (L * (R / P ^ 2))) := by
        exact mul_le_mul h24le hBbound (by positivity) h24nn
    _ = 480 / L + 480 * R / P ^ 2 := by
        field_simp [hLpos.ne']
        ring
    _ ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) + 480 * R * P ^ (-(1 / 4 : ℝ)) := by
        have hfirst : 480 / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
          have h1 : 480 / L ≤ 480 * P / L := by
            have h480P : (480 : ℝ) ≤ 480 * P := by
              have := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 480)
              linarith
            exact div_le_div_of_nonneg_right h480P hLpos.le
          exact h1.trans h480
        have hsecond : 480 * R / P ^ 2 ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
          have hpow14 : P ^ (1 / 4 : ℝ) ≤ P ^ 2 := by
            have hp := Real.rpow_le_rpow_of_exponent_le hP1
              (by norm_num : (1 / 4 : ℝ) ≤ 2)
            simpa [Real.rpow_two] using hp
          have hP14pos : 0 < P ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hPpos _
          have hinv : 1 / P ^ 2 ≤ 1 / P ^ (1 / 4 : ℝ) :=
            one_div_le_one_div_of_le hP14pos hpow14
          have hrpow : P ^ (-(1 / 4 : ℝ)) = 1 / P ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_neg hPpos.le]
            exact (one_div (P ^ (1 / 4 : ℝ))).symm
          rw [hrpow]
          calc 480 * R / P ^ 2 = (480 * R) * (1 / P ^ 2) := by ring
            _ ≤ (480 * R) * (1 / P ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 480 * R * (1 / P ^ (1 / 4 : ℝ)) := by ring
        linarith
    _ = 960 * R * P ^ (-(1 / 4 : ℝ)) := by ring
    _ = 960 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by rw [show R = Real.sqrt Y from rfl]

/-- Assembly theorem: leaf_termA_low_theta_F10656.
This is the exact statement of the target theorem `leaf_termA_low_theta` from
`SPLIT_major_arc_low_theta_terms.lean`. The repair keeps it as a thin delegation
to that existing target, which is still an open LEAF; it is not a proof from the
LEAF lemmas above.
The eight decomposition leaves above remain open and this theorem inherits their trust level
through the existing target.
-/
theorem leaf_termA_low_theta_F10656 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  exact leaf_termA_low_theta B hB ε hε hε56 η hη
