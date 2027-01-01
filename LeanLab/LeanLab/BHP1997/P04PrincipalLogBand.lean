/-
P0069 pages 51 and 52. Partial summation for the centered principal polynomial.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Abel514

namespace LeanLab.BHP1997.DecompC165d

open Complex

/-- Discrete partial summation on the critical line for the centered polynomial.
P0069 page 51 display 5.17 and page 52 display 5.22. A bound for the
unweighted prefixes controls the polynomial by the variation of the power weight. -/
theorem p04_dirichlet_norm_of_prefix {Y R : ℝ} (hY : 0 < Y) (hR : 0 ≤ R)
    {L U : ℕ} (hL : Y ≤ L) (hU : (U : ℝ) ≤ 2 * Y) (hLU : L ≤ U)
    (S : Finset ℕ) (hS : ∀ m ∈ S, L ≤ m ∧ m ≤ U) (a : ℕ → ℂ)
    (hP : ∀ i ∈ Finset.Icc L U, ‖∑ m ∈ S.filter (fun m => m ≤ i), a m‖ ≤ R)
    (s : ℂ) (hs : s.re = 1 / 2) :
    ‖∑ m ∈ S, a m / (m : ℂ) ^ s‖ ≤ (1 + ‖s‖) * Y ^ (-(1 / 2) : ℝ) * R := by
  classical
  let f : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  have hEnd : ‖f U‖ ≤ Y ^ (-(1 / 2) : ℝ) := by
    have hUY : Y ≤ (U : ℝ) := hL.trans (by exact_mod_cast hLU)
    change ‖(U : ℂ) ^ (-s)‖ ≤ _
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (hY.trans_le hUY),
      Complex.neg_re, hs]
    exact Real.rpow_le_rpow_of_nonpos hY hUY (by norm_num)
  have hstep (i : ℕ) (hi : i ∈ Finset.Ico L U) :
      ‖f (i + 1) - f i‖ ≤ ‖s‖ * Y ^ (-(3 / 2) : ℝ) := by
    have hiY : Y ≤ (i : ℝ) := hL.trans (by exact_mod_cast (Finset.mem_Ico.mp hi).1)
    have hs0 : -s ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num [hs] at hr
    have hDeriv : ∀ u ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
        HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ (-s))
          (-s * (u : ℂ) ^ (-s - 1)) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) u := by
      intro u hu
      exact (hasDerivAt_ofReal_cpow_const
        (hY.trans_le (hiY.trans hu.1)).ne' hs0).hasDerivWithinAt
    have hDerivBound : ∀ u ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1),
        ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * Y ^ (-(3 / 2) : ℝ) := by
      intro u hu
      have huY := hiY.trans hu.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hY.trans_le huY)]
      have hr : (-s - 1).re = -(3 / 2 : ℝ) := by norm_num [hs]
      rw [hr]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hY huY (by norm_num)) (norm_nonneg _)
    have ht := norm_image_sub_le_of_norm_deriv_le_segment' hDeriv hDerivBound ((i : ℝ) + 1)
      ⟨by linarith, le_rfl⟩
    simpa only [f, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, add_sub_cancel_left, mul_one] using ht
  have hlen : ((Finset.Ico L U).card : ℝ) ≤ Y := by
    rw [Nat.card_Ico, Nat.cast_sub hLU]
    linarith
  have hvar : ∑ i ∈ Finset.Ico L U, ‖f (i + 1) - f i‖ ≤
      ‖s‖ * Y ^ (-(1 / 2) : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.Ico L U, ‖s‖ * Y ^ (-(3 / 2) : ℝ) := Finset.sum_le_sum hstep
      _ = ((Finset.Ico L U).card : ℝ) * (‖s‖ * Y ^ (-(3 / 2) : ℝ)) := by simp
      _ ≤ Y * (‖s‖ * Y ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = _ := by
        rw [show Y * (‖s‖ * Y ^ (-(3 / 2) : ℝ)) = ‖s‖ * (Y * Y ^ (-(3 / 2) : ℝ)) from
          mul_left_comm _ _ _]
        have hPow : Y * Y ^ (-(3 / 2) : ℝ) = Y ^ (-(1 / 2) : ℝ) := by
          nth_rewrite 1 [← Real.rpow_one Y]
          rw [← Real.rpow_add hY]
          norm_num
        rw [hPow]
  have hFull : ‖∑ m ∈ S, a m‖ ≤ R := by
    have hFilter : S.filter (fun m => m ≤ U) = S :=
      Finset.filter_true_of_mem (fun m hm => (hS m hm).2)
    simpa only [hFilter] using hP U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)
  have hWeighted := Decomp514Abel.weighted_sum_norm_le S hS f a hFull
    (fun i hi => hP i (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩))
  calc
    _ = ‖∑ m ∈ S, f m * a m‖ := by
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [f]
      rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm]
    _ ≤ (‖f U‖ + ∑ i ∈ Finset.Ico L U, ‖f (i + 1) - f i‖) * R := hWeighted
    _ ≤ (Y ^ (-(1 / 2) : ℝ) + ‖s‖ * Y ^ (-(1 / 2) : ℝ)) * R :=
      mul_le_mul_of_nonneg_right (add_le_add hEnd hvar) hR
    _ = _ := by ring

/-- At heights bounded by a fixed power of the logarithm, the prefix error
supplies every logarithmic saving for the centered Dirichlet polynomial.
P0069 page 51 display 5.17 and page 52 display 5.22.
CONDITIONAL on the stated prefix estimate. -/
theorem p04_dirichlet_log_band_of_prefix
    (Y : ℝ → ℝ) (hY : ∃ X : ℝ, ∀ x ≥ X, 2 ≤ Y x) (a : ℝ → ℕ → ℂ)
    (hPrefix : ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x ≥ C, ∀ i ∈ Finset.Icc ⌊Y x⌋₊ ⌊2 * Y x⌋₊,
      ‖∑ m ∈ (Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊).filter (fun m => m ≤ i), a x m‖ ≤
        C * Y x * Real.log x ^ (-B))
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x ≥ C, ∀ t : ℝ, |t| ≤ Real.log x ^ B →
      ‖∑ m ∈ Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊, a x m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Y x) ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  classical
  obtain ⟨X, hX⟩ := hY
  obtain ⟨C₀, hC₀⟩ := hPrefix (A + B) (by linarith)
  let C := max (max X (max C₀ (Real.exp 1))) (3 * max C₀ 0)
  refine ⟨C, fun x hx t ht => ?_⟩
  have hxX : X ≤ x := (le_max_left X _).trans ((le_max_left _ _).trans hx)
  have hxC₀ : C₀ ≤ x := (le_max_left C₀ _).trans
    ((le_max_right X _).trans ((le_max_left _ _).trans hx))
  have hxexp : Real.exp 1 ≤ x := (le_max_right C₀ _).trans
    ((le_max_right X _).trans ((le_max_left _ _).trans hx))
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxexp
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hlogpos : 0 < Real.log x := by linarith
  have hsmall : 1 ≤ Real.log x ^ B := Real.one_le_rpow hlog hB
  have hy : 2 ≤ Y x := hX x hxX
  have hypos : 0 < Y x := by linarith
  let L := ⌊Y x⌋₊ + 1
  let U := ⌊2 * Y x⌋₊
  let S := Finset.Ioc ⌊Y x⌋₊ U
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let R := max C₀ 0 * Y x * Real.log x ^ (-(A + B))
  have hL : Y x ≤ (L : ℝ) := by
    dsimp [L]
    push_cast
    exact (Nat.lt_floor_add_one (Y x)).le
  have hU : (U : ℝ) ≤ 2 * Y x := Nat.floor_le (by positivity)
  have hLU : L ≤ U := by
    refine (Nat.le_floor_iff (by positivity)).2 ?_
    dsimp [L]
    push_cast
    linarith [Nat.floor_le hypos.le]
  have hP (i : ℕ) (hi : i ∈ Finset.Icc L U) :
      ‖∑ m ∈ S.filter (fun m => m ≤ i), a x m‖ ≤ R := by
    have hi' : i ∈ Finset.Icc ⌊Y x⌋₊ U := by
      obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨(Nat.le_succ _).trans hil, hiu⟩
    exact (hC₀ x hxC₀ i hi').trans (by
      dsimp only [R]
      gcongr
      exact le_max_left _ _)
  have hs : s.re = 1 / 2 := by simp [s]
  have hnorm : ‖s‖ ≤ 1 / 2 + |t| := by
    simpa [s, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_add_le (1 / 2 : ℂ) ((t : ℂ) * I)
  have hsBound : 1 + ‖s‖ ≤ 3 * Real.log x ^ B := by linarith
  have hpol := p04_dirichlet_norm_of_prefix hypos (show 0 ≤ R by dsimp [R]; positivity)
    hL hU hLU S (fun m hm => Finset.mem_Ioc.mp hm) (a x) hP s hs
  have hYcombine : Y x ^ (-(1 / 2) : ℝ) * Y x = Y x ^ (1 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (Y x)]
    rw [← Real.rpow_add hypos]
    norm_num
  have hlogcombine : Real.log x ^ B * Real.log x ^ (-(A + B)) = Real.log x ^ (-A) := by
    rw [← Real.rpow_add hlogpos]
    congr 1
    ring
  calc
    _ ≤ (1 + ‖s‖) * Y x ^ (-(1 / 2) : ℝ) * R := hpol
    _ ≤ (3 * Real.log x ^ B) * Y x ^ (-(1 / 2) : ℝ) * R := by gcongr
    _ = (3 * max C₀ 0) * ((Y x ^ (-(1 / 2) : ℝ) * Y x) *
          (Real.log x ^ B * Real.log x ^ (-(A + B)))) := by dsimp [R]; ring
    _ = (3 * max C₀ 0) * Y x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
      rw [hYcombine, hlogcombine]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end LeanLab.BHP1997.DecompC165d
