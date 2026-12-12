/-
P0069 pages 5 and 7. A counterexample to the lab's single modulus bound.
The coefficient family has one nonzero value in each short interval.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF6082

namespace LeanLab.BHP1997.Task792SingleModulus
open Classical Complex Filter MeasureTheory Thm2 Decomp561d Decomp561e Decomp561m
open scoped BigOperators

private theorem spike_polynomial {J : Finset ℕ} {m : ℕ} (hm : m ∈ J) (t : ℝ) :
    polynomial512 J (fun j => if j = m then 1 else 0) t = @fourier 1 (m : ℤ) (t : AddCircle (1 : ℝ)) := by
  unfold polynomial512
  simp [ite_mul, Finset.sum_ite_eq', hm]

private theorem spike_period_integral (S : Finset ℕ) (m N : ℕ) (hm : m ≤ N)
    (hS : N - m ∈ S) :
    (∫ t in (-(1 / 2 : ℝ))..(1 / 2), polynomial512 S (fun _ => 1) t *
      @fourier 1 (m : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) *
        @fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ))) = 1 := by
  have hshift (t : ℝ) : ((1 + t : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    rw [add_comm, AddCircle.coe_add_period]
  have hform (t : ℝ) : polynomial512 S (fun _ => 1) t *
      @fourier 1 (m : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) *
        @fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) =
      ∑ k ∈ S, @fourier 1 ((k : ℤ) + m - N) (t : AddCircle (1 : ℝ)) := by
    simp only [polynomial512, one_mul, hshift, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, fourier_add, fourier_add]
  simp only [hform]
  have hInt (k : ℕ) (_hk : k ∈ S) : IntervalIntegrable
      (fun t : ℝ => @fourier 1 ((k : ℤ) + m - N) (t : AddCircle (1 : ℝ)))
      volume (-(1 / 2 : ℝ)) (1 / 2) :=
    ((map_continuous (fourier ((k : ℤ) + m - N))).comp
      (AddCircle.continuous_mk' 1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hInt]
  have horth (k : ℕ) :
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), @fourier 1 ((k : ℤ) + m - N) (t : AddCircle (1 : ℝ))) =
      if k = N - m then 1 else 0 := by
    have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (@fourier 1 ((k : ℤ) + m - N))
      0 (-(1 / 2 : ℝ))
    rw [fourierCoeff_fourier, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    have hfreq : (k : ℤ) + m - N = 0 ↔ k = N - m := by omega
    simpa [Pi.single_apply, hfreq, eq_comm] using h.symm
  simp only [horth, Finset.sum_ite_eq', ite_eq_left hS]

private theorem prefix_spike_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        t ≤ 2 * length512 ε x →
        ‖∑ m ∈ (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊).filter
          (fun m : ℕ => (m : ℝ) ≤ t),
          (if m = ⌊length512 ε x⌋₊ + 1 then (1 : ℂ) else 0) * χ (m : ZMod q)‖ ≤
          C * length512 ε x * Real.log x ^ (-A) := by
  intro A hA
  have hθ : 0 < 11 / 20 + ε := by linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop A hθ).bound one_pos)
  let C := max (Real.exp 1) (max 1 X)
  refine ⟨C, fun x hx q hq hqA χ t ht => ?_⟩
  have hxe : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxe
  have hL : 0 < Real.log x := by
    have h1 := (Real.le_log_iff_exp_le hx0).mpr hxe
    linarith
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hYX : Real.log x ^ A ≤ length512 ε x := by
    simpa [length512, abs_of_nonneg (Real.rpow_nonneg hL.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using
      hX x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hpos : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL.le _
  have hb : (1 : ℝ) ≤ C * length512 ε x * Real.log x ^ (-A) := by
    calc (1 : ℝ) = Real.log x ^ A * Real.log x ^ (-A) := by
          rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
      _ ≤ length512 ε x * Real.log x ^ (-A) := mul_le_mul_of_nonneg_right hYX hpos
      _ ≤ _ := by
        have hY0 : 0 ≤ length512 ε x := by unfold length512; positivity
        have hmul := mul_le_mul_of_nonneg_right hC1 hY0
        rw [one_mul] at hmul
        exact mul_le_mul_of_nonneg_right hmul hpos
  refine le_trans ?_ hb
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  split_ifs
  · exact DirichletCharacter.norm_le_one χ _
  · simp

/-- P0069 pages 5 and 7, the lab estimate for a single modulus.
A one point coefficient and one complete period refute the stated bound. -/
theorem single_modulus_estimate_false :
    ¬ (type_of% Decomp561n.leaf_single_modulus_integral_estimate_F6082) := by
  rintro ⟨ε₀, hε₀, h⟩
  let ε := min (ε₀ / 2) (1 / 100 : ℝ)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεlt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hεsmall : ε ≤ 1 / 100 := min_le_right _ _
  let b (x : ℝ) (m : ℕ) : ℂ := if m = ⌊length512 ε x⌋₊ + 1 then 1 else 0
  have hh := h ε hε hεlt b 1 0
  dsimp only at hh
  obtain ⟨C, hC⟩ := hh (by
    simpa only [b, length512, ofReal_zero, mul_zero, zero_div, sub_zero] using prefix_spike_bound hε)
    1 one_pos
  let P := max 16 (|C| + 2)
  let B := max C (Real.exp P)
  let n : ℕ := 2 * ⌈B⌉₊
  let x : ℝ := n
  have hxB : B ≤ x := (Nat.le_ceil B).trans (by
    change (⌈B⌉₊ : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show ⌈B⌉₊ ≤ n by dsimp [n]; omega))
  have hxC : C ≤ x := (le_max_left _ _).trans hxB
  have hxexp : Real.exp P ≤ x := (le_max_right _ _).trans hxB
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxexp
  let L := Real.log x
  let Y := length512 ε x
  have hLP : P ≤ L := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hLP
  have hLC : |C| + 2 ≤ L := (le_max_right _ _).trans hLP
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx16 : 16 ≤ x := by linarith [Real.add_one_le_exp P, le_max_left (16 : ℝ) (|C| + 2)]
  have hY : 2 ≤ Y := by
    dsimp [Y, length512]
    rw [Real.rpow_def_of_pos hx0]
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0.le hε.le]))
  have hYx : Y ≤ x / 2 := by
    have hbase : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hp := (le_of_eq hbase.symm).trans (Real.rpow_le_rpow (by norm_num) hx16
      (by norm_num : (0 : ℝ) ≤ 1 / 4))
    have hm := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx0.le (3 / 4 : ℝ))
    rw [← Real.rpow_add hx0, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 11 / 20 + ε ≤ 3 / 4)).trans
      (by linarith)
  let m := ⌊Y⌋₊ + 1
  have hmR : (m : ℝ) ≤ Y + 1 := by
    dsimp [m]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ Y by linarith)]
  have hmLt : (m : ℝ) < 2 * Y := by linarith
  have hmn : m < n := by
    exact_mod_cast (show (m : ℝ) < (n : ℝ) from by change (m : ℝ) < x; linarith)
  have hmJ : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ :=
    Finset.mem_Ioc.mpr ⟨by dsimp [m]; omega, Nat.le_floor hmLt.le⟩
  have hkS : n - m ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊ := by
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · rw [Nat.floor_lt' (by omega : n - m ≠ 0), Nat.cast_sub hmn.le]
      change x - 2 * Y < x - (m : ℝ)
      linarith
    · change n - m ≤ ⌊(n : ℝ)⌋₊
      rw [Nat.floor_natCast]
      exact Nat.sub_le _ _
  have hnN : n ∈ frequencies512 ε x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · change ⌈(n : ℝ)⌉₊ ≤ n
      simp
    · apply Nat.le_floor
      change x ≤ x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
      exact le_add_of_nonneg_right (Real.rpow_nonneg hx0.le _)
    · exact ⟨⌈B⌉₊, by dsimp [n]; omega⟩
  let D := Real.log (Y / 2) / (4 * Real.log L)
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hD : 0 ≤ D := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hpw : L ^ (4 * D) = Y / 2 := by
    rw [Real.rpow_def_of_pos hL0, show Real.log L * (4 * D) = Real.log (Y / 2) by
      dsimp [D]; field_simp, Real.exp_log (by positivity)]
  have hwidth : L ^ (4 * D) / Y = 1 / 2 := by
    rw [hpw]
    have hY0 : 0 < Y := by linarith
    field_simp
  have hJsum : ∑ j ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ‖b x j‖ = 1 := by
    have hn (j : ℕ) : ‖b x j‖ = if j = m then (1 : ℝ) else 0 := by
      change ‖if j = m then (1 : ℂ) else 0‖ = _
      split_ifs <;> simp
    simp only [hn, Finset.sum_ite_eq', ite_eq_left hmJ]
  have hJpol (t : ℝ) : polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (b x) t =
      @fourier 1 (m : ℤ) (t : AddCircle (1 : ℝ)) := spike_polynomial hmJ t
  have hI := spike_period_integral (Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊) m n hmn.le hkS
  have hbad := hC x hxC D hD n hnN 1 (by norm_num)
    (by simpa using Real.one_le_rpow hL1 (show 0 ≤ 2 * D by positivity))
  simp only [ofReal_one, ofReal_zero, Nat.cast_one, one_mul, mul_zero, zero_mul,
    zero_div, sub_zero, div_one] at hbad
  change ‖(1 / (L : ℂ)) * ((ArithmeticFunction.moebius 1 : ℂ) / (Nat.totient 1 : ℂ)) *
      (∑ r ∈ (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1),
        ∫ t in (-(L ^ (4 * D) / Y))..(L ^ (4 * D) / Y),
          polynomial512 (Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊) (fun _ => 1) t *
          polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (b x) ((r : ℝ) + t) *
          @fourier 1 (-(n : ℤ)) (((r : ℝ) + t : ℝ) : AddCircle (1 : ℝ)))‖ ≤
      C * L ^ (-(1 + 6 * D + 3)) * (L ^ (4 * D) / Y) *
        (∑ j ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ‖b x j‖) at hbad
  have hqone : (Finset.Icc 1 1 : Finset ℕ).filter (fun r => Nat.Coprime r 1) = {1} := by decide
  simp only [hwidth, hJsum, hqone, Finset.sum_singleton, Nat.cast_one, div_one, hJpol, hI,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, mul_one,
    norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0] at hbad
  have hp2 : L ^ (-(1 + 6 * D + 3)) ≤ 1 / L ^ 2 := by
    have hb := Real.rpow_le_rpow_of_exponent_le hL1
      (show -(1 + 6 * D + 3) ≤ -(2 : ℝ) by linarith)
    simpa [Real.rpow_neg hL0.le, Real.rpow_two, one_div] using hb
  have hlt : (|C| / 2) < L := by linarith [abs_nonneg C]
  have hsmall : |C| * (1 / L ^ 2) * (1 / 2) < 1 / L := by
    calc _ = (|C| / 2) / L ^ 2 := by ring
      _ < L / L ^ 2 := div_lt_div_of_pos_right hlt (by positivity)
      _ = 1 / L := by field_simp
  have hfinal : C * L ^ (-(1 + 6 * D + 3)) * (1 / 2) ≤ |C| * (1 / L ^ 2) * (1 / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hp2 (Real.rpow_nonneg hL0.le _) (abs_nonneg _))
      (by norm_num)
  exact (not_lt_of_ge (hbad.trans hfinal)) hsmall

example : ¬ (type_of% Decomp561n.leaf_short_single_modulus561) := single_modulus_estimate_false

example : ¬ (type_of% Decomp561n.leaf_short_single_modulus561_F6082) := single_modulus_estimate_false

example : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), polynomial512 (Finset.Ioc 6 10) (fun _ => 1) t *
    @fourier 1 (3 : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) *
      @fourier 1 (-10 : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ))) = 1 :=
  spike_period_integral _ 3 10 (by decide) (by decide)

set_option pp.fullNames true in
#print axioms spike_polynomial
set_option pp.fullNames true in
#print axioms spike_period_integral
set_option pp.fullNames true in
#print axioms prefix_spike_bound

end LeanLab.BHP1997.Task792SingleModulus

#print axioms LeanLab.BHP1997.Task792SingleModulus.single_modulus_estimate_false
