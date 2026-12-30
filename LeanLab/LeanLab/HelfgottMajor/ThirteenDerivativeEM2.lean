import LeanLab.HelfgottMajor.LFunctionEM2Proved
import Mathlib.Analysis.Complex.Liouville

/-!
# Euler Maclaurin reduction for the modulus 13 derivative bound

Helfgott, Major arcs for Goldbach's problem, Section 4.6 page 56.
The derivative estimate supports the lab's critical line grid. The paper uses
Platt's interval verification. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ThirteenDerivativeEM2

open Complex Finset

/-- The twenty term Euler Maclaurin main term for one residue class. -/
noncomputable def em2Block (a : ℕ) (s : ℂ) : ℂ :=
  let x : ℂ := 20 + (a : ℂ) / 13
  (∑ n ∈ range 20, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
    x ^ (1 - s) / (s - 1) + x ^ (-s) / 2 + s * x ^ (-s - 1) / 12

/-- The Euler Maclaurin approximation to the L function for modulus 13. -/
noncomputable def em2 (χ : DirichletCharacter ℂ 13) (s : ℂ) : ℂ :=
  (13 : ℂ) ^ (-s) * ∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * em2Block a s

/-- The termwise derivative of the Euler Maclaurin main term for one residue class. -/
noncomputable def em2BlockSlope (a : ℕ) (s : ℂ) : ℂ :=
  let x : ℂ := 20 + (a : ℂ) / 13
  (∑ n ∈ range 20,
    -log ((n : ℂ) + (a : ℂ) / 13) * ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
    ((-log x * x ^ (1 - s)) * (s - 1) - x ^ (1 - s)) / (s - 1) ^ 2 +
    (-log x * x ^ (-s)) / 2 + (x ^ (-s - 1) + s * (-log x * x ^ (-s - 1))) / 12

/-- The termwise derivative of the full Euler Maclaurin approximation. -/
noncomputable def em2Slope (χ : DirichletCharacter ℂ 13) (s : ℂ) : ℂ :=
  (13 : ℂ) ^ (-s) *
    ∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * (em2BlockSlope a s - log 13 * em2Block a s)

private theorem hasDerivAt_neg_cpow (s c : ℂ) (hc : c ≠ 0) :
    HasDerivAt (fun w : ℂ => c ^ (-w)) (-log c * c ^ (-s)) s := by
  convert ((hasDerivAt_id' s).neg.const_cpow (c := c) (Or.inl hc)) using 1
  simp only [Pi.neg_apply]
  ring

private theorem em2Block_hasDerivAt {a : ℕ} (ha : 1 ≤ a) {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (em2Block a) (em2BlockSlope a s) s := by
  let x : ℂ := 20 + (a : ℂ) / 13
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbase (n : ℕ) : (n : ℂ) + (a : ℂ) / 13 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp only [add_re, natCast_re, div_ofNat_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx : x ≠ 0 := by simpa [x] using hbase 20
  have hsum :
      HasDerivAt (fun w : ℂ => ∑ n ∈ range 20, ((n : ℂ) + (a : ℂ) / 13) ^ (-w))
        (∑ n ∈ range 20,
          -log ((n : ℂ) + (a : ℂ) / 13) * ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) s :=
    HasDerivAt.fun_sum (fun n _ => hasDerivAt_neg_cpow s _ (hbase n))
  have hpow1 : HasDerivAt (fun w : ℂ => x ^ (1 - w)) (-log x * x ^ (1 - s)) s := by
    convert (((hasDerivAt_id' s).const_sub (1 : ℂ)).const_cpow (c := x) (Or.inl hx))
      using 1
    ring
  have hpow3 : HasDerivAt (fun w : ℂ => x ^ (-w - 1)) (-log x * x ^ (-s - 1)) s := by
    convert (((hasDerivAt_id' s).neg.sub_const (1 : ℂ)).const_cpow (c := x) (Or.inl hx))
      using 1
    try simp only [Pi.neg_apply]
    ring
  have h1 := hpow1.div ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hs)
  have h2 := (hasDerivAt_neg_cpow s x hx).div_const 2
  have h3 := ((hasDerivAt_id' s).mul hpow3).div_const 12
  convert ((hsum.add h1).add h2).add h3 using 1
  all_goals first | rfl | simp [em2BlockSlope, x, add_comm]

/-- LEAF: Helfgott Section 4.6 page 56. Differentiate the finite Euler Maclaurin main term. -/
theorem em2_hasDerivAt (χ : DirichletCharacter ℂ 13) {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (em2 χ) (em2Slope χ s) s := by
  have hsum :
      HasDerivAt (fun w : ℂ => ∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * em2Block a w)
        (∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * em2BlockSlope a s) s :=
    HasDerivAt.fun_sum (fun a ha => (em2Block_hasDerivAt (mem_Icc.mp ha).1 hs).const_mul (χ (a : ZMod 13)))
  have h := (hasDerivAt_neg_cpow s 13 (by norm_num)).mul hsum
  apply h.congr_deriv
  unfold em2Slope
  calc
    _ = (13 : ℂ) ^ (-s) *
        ((∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * em2BlockSlope a s) -
          log 13 * ∑ a ∈ Icc (1 : ℕ) 13, χ (a : ZMod 13) * em2Block a s) := by ring
    _ = _ := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)

private theorem inv_rpow_261_le :
    (261 : ℝ) ^ (-(11 / 8) : ℝ) ≤ 1 / 2100 := by
  have hp : (2100 : ℝ) ≤ (261 : ℝ) ^ (11 / 8 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (z := (8 : ℝ))
      (by norm_num)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 261)]
    rw [show (11 / 8 : ℝ) * 8 = (11 : ℕ) by norm_num,
      show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  rw [Real.rpow_neg (by norm_num), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp

private theorem em2_scaled_term_bound {a : ℕ} (ha : 1 ≤ a) {σ : ℝ} (hσ : 3 / 8 ≤ σ) :
    (13 : ℝ) ^ (-σ) * (20 + (a : ℝ) / 13) ^ (-σ - 1) ≤ 13 / 2100 := by
  let x : ℝ := 20 + (a : ℝ) / 13
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hx : 0 < x := by dsimp [x]; linarith
  have hbase : 261 ≤ 13 * x := by dsimp [x]; linarith
  calc
    _ = (13 : ℝ) ^ (1 + (-σ - 1)) * x ^ (-σ - 1) := by
      rw [show 1 + (-σ - 1) = -σ by ring]
    _ = 13 * (13 * x) ^ (-σ - 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 13), Real.rpow_one,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 13) hx.le, mul_assoc]
    _ ≤ 13 * (261 : ℝ) ^ (-(11 / 8) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by norm_num))
    _ ≤ 13 / 2100 := by linarith [inv_rpow_261_le]

private theorem em2_scaled_sum_bound (χ : DirichletCharacter ℂ 13) {σ : ℝ}
    (hσ : 3 / 8 ≤ σ) :
    (13 : ℝ) ^ (-σ) *
        (∑ a ∈ Icc (1 : ℕ) 13, ‖χ (a : ZMod 13)‖ * (20 + (a : ℝ) / 13) ^ (-σ - 1)) ≤
      12 * (13 / 2100) := by
  let f : ℕ → ℝ := fun a =>
    (13 : ℝ) ^ (-σ) * (‖χ (a : ZMod 13)‖ * (20 + (a : ℝ) / 13) ^ (-σ - 1))
  rw [Finset.mul_sum]
  change (∑ a ∈ Icc (1 : ℕ) 13, f a) ≤ _
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 12) (by decide) f]
  have hzero : f 13 = 0 := by
    have hχ0 : χ ((13 : ℕ) : ZMod 13) = 0 := by
      rw [ZMod.natCast_self]
      exact χ.map_zero' (by decide)
    dsimp only [f]
    rw [hχ0, norm_zero, zero_mul, mul_zero]
  rw [hzero, add_zero]
  calc
    _ ≤ ∑ _a ∈ Icc 1 12, (13 / 2100 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      have hn := χ.norm_le_one (a : ZMod 13)
      dsimp [f]
      calc
        _ = ‖χ (a : ZMod 13)‖ * ((13 : ℝ) ^ (-σ) * (20 + (a : ℝ) / 13) ^ (-σ - 1)) := by ring
        _ ≤ 1 * (13 / 2100 : ℝ) :=
          mul_le_mul hn (em2_scaled_term_bound (mem_Icc.mp ha).1 hσ)
            (by positivity) (by norm_num)
        _ = _ := one_mul _
    _ = _ := by norm_num [Nat.card_Icc]

private theorem critical_disk_re_bounds {t : ℝ} {z : ℂ}
    (hz : ‖z - (⟨1 / 2, t⟩ : ℂ)‖ ≤ 1 / 8) :
    3 / 8 ≤ z.re ∧ z.re ≤ 5 / 8 := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz))
  change -(1 / 8 : ℝ) ≤ z.re - 1 / 2 ∧ z.re - 1 / 2 ≤ 1 / 8 at hr
  constructor <;> linarith [hr.1, hr.2]

/-- LEAF: Helfgott Section 4.6 page 56. Bound the Euler Maclaurin error on the Cauchy disk. -/
theorem em2_remainder_disk (χ : DirichletCharacter ℂ 13) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : ‖z - (⟨1 / 2, t⟩ : ℂ)‖ ≤ 1 / 8) :
    ‖DirichletCharacter.LFunction χ z - em2 χ z‖ ≤ 11 / 1000 := by
  let c : ℂ := ⟨1 / 2, t⟩
  have hzre := critical_disk_re_bounds hz
  have hz1 : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hzre
    linarith [hzre.2]
  have ht2 : t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hc : ‖c‖ ≤ 9 / 8 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
    norm_num [c, Complex.normSq_apply]
    nlinarith only [ht2]
  have hc1 : ‖c + 1‖ ≤ 73 / 40 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
    norm_num [c, Complex.normSq_apply]
    nlinarith only [ht2]
  have hzNorm : ‖z‖ ≤ 5 / 4 := calc
    _ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hzOneNorm : ‖z + 1‖ ≤ 39 / 20 := calc
    _ = ‖(z - c) + (c + 1)‖ := by rw [← add_assoc, sub_add_cancel]
    _ ≤ ‖z - c‖ + ‖c + 1‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have h := Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved χ (by linarith [hzre.1]) hz1 20
  have hsum := em2_scaled_sum_bound χ hzre.1
  refine h.trans ?_
  rw [mul_assoc (‖z‖ * ‖z + 1‖ / 12)]
  calc
    ‖z‖ * ‖z + 1‖ / 12 *
        ((13 : ℝ) ^ (-z.re) *
          ∑ a ∈ Icc (1 : ℕ) 13, ‖χ (a : ZMod 13)‖ * (20 + (a : ℝ) / 13) ^ (-z.re - 1)) /
        (z.re + 1) ≤ (5 / 4 * (39 / 20) / 12) * (12 * (13 / 2100)) / (11 / 8) := by
      have hd : (11 / 8 : ℝ) ≤ z.re + 1 := by linarith [hzre.1]
      gcongr
    _ ≤ _ := by norm_num

/-- LEAF: Helfgott Section 4.6 page 56. Pass the Euler Maclaurin error through Cauchy's estimate. -/
theorem em2_slope_error (χ : DirichletCharacter ℂ 13) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩ - em2Slope χ ⟨1 / 2, t⟩‖ ≤ 11 / 125 := by
  let c : ℂ := ⟨1 / 2, t⟩
  let E : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ z - em2 χ z
  have hd (z : ℂ) (hz : ‖z - c‖ ≤ 1 / 8) :
      HasDerivAt E (deriv (DirichletCharacter.LFunction χ) z - em2Slope χ z) z := by
    have hre := (critical_disk_re_bounds hz).2
    have hz1 : z ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hre
      linarith
    exact (DirichletCharacter.differentiableAt_LFunction χ z (.inl hz1)).hasDerivAt.sub
      (em2_hasDerivAt χ hz1)
  have hE : DiffContOnCl ℂ E (Metric.ball c (1 / 8)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hdisk : ‖z - c‖ ≤ 1 / 8 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closure_ball_subset_closedBall hz
    exact (hd z hdisk).differentiableAt.differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) hE (C := 11 / 1000) (fun z hz => by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact em2_remainder_disk χ ht0 ht1 hz.le)
  rw [(hd c (by norm_num)).deriv] at hc
  exact hc.trans (by norm_num)

private theorem em2_grid_cover {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : Fin 10, |t - (2 * (k : ℝ) + 1) / 20| ≤ 1 / 20 := by
  rcases eq_or_lt_of_le ht1 with rfl | ht
  · exact ⟨9, by norm_num⟩
  let n := ⌊10 * t⌋₊
  have hlo : (n : ℝ) ≤ 10 * t := Nat.floor_le (by positivity)
  have hhi : 10 * t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : n < 10 := by
    exact_mod_cast (show (n : ℝ) < 10 by linarith)
  refine ⟨⟨n, hn⟩, ?_⟩
  change |t - (2 * (n : ℝ) + 1) / 20| ≤ 1 / 20
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The finite Euler Maclaurin slope with character values written as twelfth roots of unity. -/
noncomputable def em2Mode (j : Fin 12) (s : ℂ) : ℂ :=
  (13 : ℂ) ^ (-s) *
    ∑ m : Fin 12,
      let a := ((2 : ZMod 13) ^ (m : ℕ)).val
      ((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ ((j : ℕ) * (m : ℕ)) *
        (em2BlockSlope a s - log 13 * em2Block a s)

/-- LEAF: Helfgott Section 4.6 page 56. Enumerate the Euler Maclaurin slopes by Fourier mode. -/
theorem em2Slope_eq_mode (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∃ j : Fin 12, 0 < (j : ℕ) ∧ ∀ s : ℂ, em2Slope χ s = em2Mode j s := by
  obtain ⟨j, hj, hgen⟩ := B1129S3_czh.thirteen_primitive_generator_exp_q3m8v χ hχ
  rw [B1129S3_czh.thirteen_generator_radical_q3m8v] at hgen
  refine ⟨j, hj, fun s => ?_⟩
  unfold em2Slope em2Mode
  congr 1
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 12) (by decide)]
  have hχ0 : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by decide)
  rw [hχ0, zero_mul, add_zero]
  symm
  refine Finset.sum_bij (fun m _ => ((2 : ZMod 13) ^ (m : ℕ)).val) ?_ ?_ ?_ ?_
  · intro m _
    have hm : ∀ m : Fin 12, ((2 : ZMod 13) ^ (m : ℕ)).val ∈ Icc 1 12 := by decide
    exact hm m
  · intro m _ n _ hmn
    have h : ∀ m n : Fin 12, ((2 : ZMod 13) ^ (m : ℕ)).val =
        ((2 : ZMod 13) ^ (n : ℕ)).val → m = n := by decide
    exact h m n hmn
  · intro a ha
    have ha' := mem_Icc.mp ha
    have hval : (a : ZMod 13).val = a := ZMod.val_natCast_of_lt (by omega)
    have hne : (a : ZMod 13) ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hval
      omega
    obtain ⟨m, hm⟩ := B1129S3_czh.thirteen_units_powers_q3m8v (a : ZMod 13) hne
    exact ⟨m, mem_univ _, by rw [← hm, hval]⟩
  · intro m _
    dsimp only
    rw [pow_mul, ← hgen, ← map_pow, ZMod.natCast_zmod_val]

/-- LEAF: Helfgott Section 4.6 page 56. Bound the explicit Euler Maclaurin slope in
each of ten cells for the eleven nonzero Fourier modes. -/
theorem em2_mode_cell_bound (j : Fin 12) (hj : 0 < (j : ℕ)) (k : Fin 10) {t : ℝ}
    (ht : |t - (2 * (k : ℝ) + 1) / 20| ≤ 1 / 20) :
    ‖em2Mode j ⟨1 / 2, t⟩‖ ≤ 139 / 100 + 1 / 400 := by
  -- The integer calculation is in numerics/codex_task946_em2_majorant.py.
  -- The Lean proof needs sound coefficient enclosures and the cell remainder bound.
  sorry

variable {q : ℕ} [NeZero q]

/-- CONDITIONAL on em2_mode_cell_bound. This assembles the sealed modulus 13
derivative estimate used in the grid reduction for Helfgott Section 4.6 page 56. -/
theorem thirteen_deriv_bound_of_em2 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 3 / 2 := by
  subst q
  obtain ⟨j, hj, hmode⟩ := em2Slope_eq_mode χ hχ
  obtain ⟨k, hk⟩ := em2_grid_cover ht0 ht1
  have hfinite := em2_mode_cell_bound j hj k hk
  have herr := em2_slope_error χ ht0 ht1
  let s : ℂ := ⟨1 / 2, t⟩
  calc
    ‖deriv (DirichletCharacter.LFunction χ) s‖ =
        ‖(deriv (DirichletCharacter.LFunction χ) s - em2Slope χ s) + em2Slope χ s‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖deriv (DirichletCharacter.LFunction χ) s - em2Slope χ s‖ + ‖em2Slope χ s‖ :=
      norm_add_le _ _
    _ ≤ 11 / 125 + (139 / 100 + 1 / 400) := by
      exact add_le_add herr ((hmode s).symm ▸ hfinite)
    _ ≤ 3 / 2 := by norm_num

end LeanLab.HelfgottMajor.ThirteenDerivativeEM2
