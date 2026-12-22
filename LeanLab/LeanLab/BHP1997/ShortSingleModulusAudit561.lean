import LeanLab.BHP1997.SPLIT_leaf_short_prefix_replacement561
import LeanLab.BHP1997.Decomp512a

/-!
P0069 pages 5 and 6. The auxiliary single-modulus replacement allows
an unrestricted cutoff. A single coefficient and a complete period
contradict its proposed logarithmic saving.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Decomp561n

open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

/-- The sealed single-modulus replacement fails when the allowed width
grows to a complete period. The modulus is one and the short coefficient
has one nonzero entry. -/
theorem leaf_short_single_modulus561_refutation : ¬ (type_of% @leaf_short_single_modulus561) := by
  rintro ⟨ε₀, hε₀, h⟩
  let ε := min (ε₀ / 2) (1 / 10)
  let θ : ℝ := 11 / 20 + ε
  have hε : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hεlt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [show ε ≤ 1 / 10 from min_le_right _ _]
  let Y (x : ℝ) := x ^ θ
  let m₀ (x : ℝ) := ⌊Y x⌋₊ + 1
  let b (x : ℝ) (m : ℕ) : ℂ := if m = m₀ x then 1 else 0
  have hbound := h ε hε hεlt b 1 0 (by
    intro A hA
    have hlittle := (isLittleO_log_rpow_rpow_atTop A hθ).bound (by norm_num : (0 : ℝ) < 1)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hlittle
    refine ⟨max B 2, fun y hy q hq hqlog χ t ht => ?_⟩
    have hy2 := (le_max_right B (2 : ℝ)).trans hy
    have hy0 : 0 < y := by linarith
    have hlog : 0 < Real.log y := Real.log_pos (by linarith)
    have hY : 0 < Y y := Real.rpow_pos_of_pos hy0 _
    have hpow := hB y ((le_max_left _ _).trans hy)
    change ‖Real.log y ^ A‖ ≤ 1 * ‖Y y‖ at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _), Real.norm_of_nonneg hY.le, one_mul] at hpow
    have hone : 1 ≤ Y y * Real.log y ^ (-A) := by
      rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog _), one_mul]
      exact hpow
    let J := (Finset.Ioc ⌊Y y⌋₊ ⌊2 * Y y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t)
    change ‖∑ m ∈ J, (b y m * χ (m : ZMod q) - delta χ * ((0 : ℝ) : ℂ) / Real.log (Y y))‖ ≤
      max B 2 * Y y * Real.log y ^ (-A)
    simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
    have hs : ‖∑ m ∈ J, b y m * χ (m : ZMod q)‖ ≤ 1 := by
      simp only [b, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq']
      split_ifs
      · exact DirichletCharacter.norm_le_one χ _
      · simp
    refine hs.trans (hone.trans ?_)
    have hC : 1 ≤ max B 2 := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hC)
  obtain ⟨C, hC⟩ := hbound 1 zero_lt_one
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp <|
    ((tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (2 : ℝ))).and
      ((tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  let Z := max (max C T) (Real.exp (max 2 (|C| + 1)))
  let N : ℕ := 2 * (⌈Z⌉₊ + 1)
  let x : ℝ := N
  have hZ : Z ≤ x := (Nat.le_ceil _).trans
    (show (⌈Z⌉₊ : ℝ) ≤ (N : ℝ) by exact_mod_cast (show ⌈Z⌉₊ ≤ N by dsimp [N]; omega))
  have hxC : C ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hZ
  have hxT : T ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hZ
  have hxexp := (le_max_right _ _).trans hZ
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxexp
  let L := Real.log x
  have hlog := (Real.le_log_iff_exp_le hx0).mpr hxexp
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hlog
  have hLC : |C| + 1 ≤ L := (le_max_right _ _).trans hlog
  have hL : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  obtain ⟨hY2, hpow2⟩ := hT x hxT
  have hY0 : 0 < Y x := by change 2 ≤ Y x at hY2; linarith
  have h2Yx : 2 * Y x ≤ x := by
    calc
      _ ≤ x ^ (1 - θ) * Y x := mul_le_mul_of_nonneg_right hpow2 hY0.le
      _ = x := by
        change x ^ (1 - θ) * x ^ θ = x
        rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  let D := Real.log (Y x / 2) / (4 * Real.log L)
  have hD : 0 ≤ D := div_nonneg (Real.log_nonneg (by change 2 ≤ Y x at hY2; linarith)) (by positivity)
  have hU : L ^ (4 * D) / Y x = 1 / 2 := by
    rw [Real.rpow_def_of_pos hL]
    have helog : Real.log L * (4 * D) = Real.log (Y x / 2) := by
      dsimp [D]
      field_simp
    rw [helog, Real.exp_log (by positivity)]
    field_simp
  have hN : N ∈ frequencies512 ε x := by
    unfold frequencies512
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp [x], ?_⟩, ?_⟩
    · apply Nat.le_floor
      change x ≤ x + _
      exact le_add_of_nonneg_right (by positivity)
    · exact ⟨⌈Z⌉₊ + 1, by dsimp [N]; omega⟩
  let S := Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
  let J := Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
  let k₀ := N - m₀ x
  have hmlo : Y x < (m₀ x : ℝ) := Nat.lt_of_floor_lt (by dsimp [m₀]; omega)
  have hmhi : (m₀ x : ℝ) < 2 * Y x := by
    have hh := Nat.floor_le hY0.le
    change 2 ≤ Y x at hY2
    dsimp [m₀]
    push_cast
    linarith
  have hmN : m₀ x ≤ N := by
    have hmNx := hmhi.le.trans h2Yx
    change (m₀ x : ℝ) ≤ (N : ℝ) at hmNx
    exact_mod_cast hmNx
  have hmJ : m₀ x ∈ J := Finset.mem_Ioc.mpr
    ⟨by dsimp [m₀]; omega, (Nat.le_floor_iff (by positivity)).mpr hmhi.le⟩
  have hkS : k₀ ∈ S := by
    have hK : (k₀ : ℝ) = x - m₀ x := Nat.cast_sub hmN
    refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (sub_nonneg.mpr h2Yx)).mpr ?_, ?_⟩
    · rw [hK]
      linarith
    · simpa only [x, Nat.floor_natCast] using Nat.sub_le N (m₀ x)
  have hmass : ∑ m ∈ J, ‖b x m‖ = 1 := by
    simp only [b, apply_ite (fun z : ℂ => ‖z‖), norm_one, norm_zero, Finset.sum_ite_eq', ite_eq_left hmJ]
  have hconv : (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      polynomial512 S (fun _ => 1) t * polynomial512 J (b x) t *
        @fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ))) = 1 := by
    have hperiod := Section2MS.convolution_integral512 S J (fun _ => 1) (b x) N (-(1 / 2 : ℝ))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hperiod
    change (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      Section2MS.polynomial512 S (fun _ => 1) t * Section2MS.polynomial512 J (b x) t *
        @fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ))) = 1
    rw [hperiod]
    have hrow (k : ℕ) : (∑ m ∈ J, if k + m = N then (1 : ℂ) * b x m else 0) =
        if k + m₀ x = N then 1 else 0 := by
      rw [Finset.sum_eq_single_of_mem (m₀ x) hmJ]
      · simp [b]
      · intro m _ hm
        simp [b, hm]
    simp_rw [hrow]
    rw [Finset.sum_eq_single_of_mem k₀ hkS]
    · simp [show k₀ + m₀ x = N by dsimp [k₀]; omega]
    · intro k _ hk
      simp [show ¬ k + m₀ x = N by dsimp [k₀] at hk; omega]
  have hshift (t : ℝ) : ((1 + t : ℝ) : AddCircle (1 : ℝ)) = t := by
    rw [add_comm, AddCircle.coe_add_period]
  have hperiod (t : ℝ) : polynomial512 J (b x) (1 + t) = polynomial512 J (b x) t := by
    simp only [polynomial512, hshift]
  have hq : (1 : ℝ) ≤ L ^ (2 * D) := Real.one_le_rpow (by linarith) (by positivity)
  have htest := hC x hxC D hD N hN 1 le_rfl (by simpa only [Nat.cast_one] using hq)
  simp only [Nat.cast_one, one_mul, mul_one, div_one, Complex.ofReal_zero, Complex.ofReal_one,
    mul_zero, zero_mul, zero_div, sub_zero, Finset.Icc_self,
    Nat.coprime_self, Finset.filter_singleton, ite_true, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one] at htest
  change ‖((1 : ℝ) / L : ℂ) *
    (∫ t in (-(L ^ (4 * D) / Y x))..(L ^ (4 * D) / Y x),
      polynomial512 S (fun _ => 1) t * polynomial512 J (b x) (1 + t) *
        @fourier 1 (-(N : ℤ)) (((1 + t : ℝ) : AddCircle (1 : ℝ))))‖ ≤
      C * L ^ (-(1 + 6 * D + 3)) * (L ^ (4 * D) / Y x) * ∑ m ∈ J, ‖b x m‖ at htest
  simp only [hU, hperiod, hshift, hconv, hmass, mul_one, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hL.le)] at htest
  have hlogpow : L ^ (-(1 + 6 * D + 3)) ≤ L ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hmain := htest.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hL.le _)).trans
      (mul_le_mul_of_nonneg_left hlogpow (abs_nonneg C))) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [Real.rpow_neg hL.le, Real.rpow_ofNat,
    show |C| * (L ^ 2)⁻¹ * (1 / 2) = |C| / (2 * L ^ 2) by field_simp] at hmain
  have hcontr := (le_div_iff₀ (by positivity : 0 < 2 * L ^ 2)).mp hmain
  rw [show 1 / L * (2 * L ^ 2) = 2 * L by field_simp] at hcontr
  linarith

end LeanLab.BHP1997.Decomp561n
