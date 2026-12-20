/-
Kumchev and Liu 2007, P0088. Kernel helper lemmas for the term A decomposition
of FREE-nv-14 task10656, moved verbatim from the branch omos/KumchevLiu2007-DecompF10656
by AGY-fix task234 so the gate-accepted proofs land beside main's DecompF10656.
Finite Dirichlet kernel, kernel mass and kernel primitive bounds, P0088 page 7
before display 27. Every theorem here is proved with no open step.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable


/-- Finite Dirichlet identity, auxiliary for P0088 page 7 before display 27. -/
theorem F10656_kernelDirichlet_mul_sin (N : ℕ) (t : ℝ) :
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
theorem F10656_kernelDirichlet_continuous (N : ℕ) : Continuous ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) := by
  dsimp only []
  fun_prop

/-- The finite kernel is bounded by three times its positive index count. -/
theorem F10656_kernelDirichlet_abs_le (N : ℕ) (t : ℝ) :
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
theorem F10656_kernelMass_zero (b : ℝ) : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b 0 = 1 - 2 * b := by
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Oscillatory sine integrals have the elementary reciprocal frequency bound. -/
theorem F10656_sine_integral_bound (c a d : ℝ) (hc : 0 < c) :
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
theorem F10656_kernelMass_decay (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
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
theorem F10656_kernelMass_bounded (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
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
theorem F10656_kernelMass_min_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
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
theorem F10656_kernelMass_succ (b : ℝ) (N : ℕ) :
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
theorem F10656_kernelMass_eq_sum (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ) := by
  induction N with
  | zero => simp [F10656_kernelMass_zero]; ring
  | succ N ih => rw [F10656_kernelMass_succ, Finset.sum_range_succ, ih]; ring

/-- A symmetric finite sum of the paper's kernel has endpoint decay. -/
theorem F10656_kernel_symmetric_sum_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ)| ≤
      8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [← F10656_kernelMass_eq_sum]
  exact F10656_kernelMass_min_bound b N hb hb'








/-- The kernel is even in its integer index. -/
theorem F10656_Kb_even (b : ℝ) (k : ℤ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-k) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k := by
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk, mul_neg, Real.sin_neg, neg_div_neg_eq]


/-- The increment of the finite primitive is the paper kernel. -/
theorem F10656_kernelPrimitive_step (b : ℝ) (k : ℤ) :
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
theorem F10656_kernelPrimitive_bounded (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 := by
  dsimp only []
  split_ifs with hk <;> simp only [abs_div, abs_neg, abs_two]
  · linarith [F10656_kernelMass_bounded b k.toNat hb hb']
  · linarith [F10656_kernelMass_bounded b (-k-1).toNat hb hb']

/-- The primitive decays with its distance from zero. -/
theorem F10656_kernelPrimitive_decay (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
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
theorem F10656_kernelPrimitive_min_bound (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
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
theorem F10656_kernel_sum_range (b : ℝ) (s : ℤ) (N : ℕ) :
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
theorem F10656_kernel_weighted_range (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ) :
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
theorem F10656_kernel_weighted_range_bound (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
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
theorem F10656_kernelPrimitive_near_bound (b r : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2)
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
lemma F10656_Kb_eq (b : ℝ) (k : ℤ) :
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
theorem F10656_kernel_weighted_range_pointwise (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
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

end LeanLab.KumchevLiu2007.Task768e
