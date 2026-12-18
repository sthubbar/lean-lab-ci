/-
P0069 pages 24, 26 and 27. The Section 4 height bound with both
outer dyadic exponents zero.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SmoothTaper860
import LeanLab.BHP1997.Decomp528g
import Mathlib.NumberTheory.Harmonic.Bounds
namespace LeanLab.BHP1997.LowerSupply795
open Classical Complex Filter MeasureTheory DecompC165b Decomp312c Decomp528a
open scoped Interval

/-- For a character restricted to multiples of s, the period q times
s gives a full-period mean of norm at most one over s. P0069 page 27,
the free factor contribution in the product after display 4.12. -/
theorem divisor_supported_character_period (q s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (χ : DirichletCharacter ℂ q) :
    let c (n : ℕ) := if s ∣ n then χ (n : ZMod q) else 0
    (∀ n, c (n + q * s) = c n) ∧ (∀ n, ‖c n‖ ≤ 1) ∧
      ‖(∑ n ∈ Finset.range (q * s), c n) / ((q * s : ℕ) : ℂ)‖ ≤ (s : ℝ)⁻¹ := by
  intro c
  classical
  have hqs : s ∣ q * s := dvd_mul_left _ _
  have hperiod (n : ℕ) : c (n + q * s) = c n := by
    have hdiv : s ∣ n + q * s ↔ s ∣ n := (Nat.dvd_add_iff_left hqs).symm
    have hnχ : χ ((n + q * s : ℕ) : ZMod q) = χ (n : ZMod q) := by
      congr 1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    by_cases hn : s ∣ n
    · simp only [c, ite_eq_left hn, ite_eq_left (hdiv.mpr hn), hnχ]
    · simp only [c, ite_eq_right hn, ite_eq_right (mt hdiv.mp hn)]
  have hterm (n : ℕ) : ‖c n‖ ≤ if s ∣ n then (1 : ℝ) else 0 := by
    dsimp only [c]
    split_ifs
    · exact DirichletCharacter.norm_le_one χ _
    · rw [norm_zero]
  have hb (n : ℕ) : ‖c n‖ ≤ 1 :=
    (hterm n).trans (by split_ifs <;> norm_num)
  have hI : (Finset.range (q * s)).filter (fun n => s ∣ n) =
      (Finset.range q).image (fun n => s * n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, ⟨j, rfl⟩⟩
      exact ⟨j, (Nat.mul_lt_mul_left hs).mp (by simpa only [mul_comm q s] using hn), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by simpa only [mul_comm q s] using Nat.mul_lt_mul_of_pos_left hj hs, dvd_mul_right _ _⟩
  have hinj : Function.Injective (fun n : ℕ => s * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hs h
  have hsum : ‖∑ n ∈ Finset.range (q * s), c n‖ ≤ q := calc
    _ ≤ ∑ n ∈ Finset.range (q * s), ‖c n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (q * s), (if s ∣ n then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = _ := by rw [← Finset.sum_filter, hI]; simp [Finset.card_image_of_injective _ hinj]
  refine ⟨hperiod, hb, ?_⟩
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ) / (q * s : ℕ) := div_le_div_of_nonneg_right hsum (by positivity)
    _ = (s : ℝ)⁻¹ := by
      push_cast
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      field_simp

/-- P0069 page 26, display 4.7. The truncated rough factor is the
weighted divisibility sum over the fixed truncated primorial divisors. -/
theorem truncatedRough_eq_primorial_divisor_sum {k : ℕ} (hk : k ≠ 0) (z γ : ℝ) :
    truncatedRough k z γ =
      ∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ),
        if d ∣ k then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hP := (Decomp312c.primorial_squarefree z).ne_zero
  rw [truncatedRough, ← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  tauto

/-- At zero outer exponents, the two dyadic factors in display 4.7
each have index two. The tapered block therefore expands into a
divisibility sum over the products of four and a truncated divisor.
P0069 page 26, display 4.7. -/
theorem section4Block_zero_outer_scales (ε x : ℝ) (a b : ℝ → ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    section4Block ε 0 0 a b x k =
      (a x 2 * b x 2) *
        ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
            (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)),
          (ArithmeticFunction.moebius d : ℝ) *
            (if (4 * d) ∣ k then taper x k else 0) := by
  unfold section4Block auxiliaryConvolution tapered
  simp only [Real.rpow_zero]
  rw [Decomp528g.finiteConvolution_eq_dyadic zero_le_one zero_le_one _ _ _ hk]
  have hI : Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊2 * (1 : ℝ)⌋₊ = {(2 : ℕ)} := by
    norm_num
  rw [hI, Finset.sum_singleton, Finset.sum_singleton]
  let Z := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let G := x ^ (ε / 12)
  change taper x k * (if 4 ∣ k then a x 2 * b x 2 * truncatedRough (k / 4) Z G else 0) = _
  rw [Finset.mul_sum]
  by_cases h4 : 4 ∣ k
  · have hk4 : k / 4 ≠ 0 := by
      intro hz
      exact hk (by rw [← Nat.div_mul_cancel h4, hz, zero_mul])
    rw [ite_eq_left h4, truncatedRough_eq_primorial_divisor_sum hk4, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdv : d ∣ k / 4 ↔ 4 * d ∣ k := Nat.dvd_div_iff_mul_dvd h4
    by_cases hdk : 4 * d ∣ k
    · rw [ite_eq_left hdk, ite_eq_left (hdv.mpr hdk)]
      ring
    · simp only [ite_eq_right hdk, ite_eq_right (mt hdv.mp hdk), mul_zero]
  · rw [ite_eq_right h4, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hd : ¬ 4 * d ∣ k := fun h => h4 ((dvd_mul_right 4 d).trans h)
    rw [ite_eq_right hd, mul_zero, mul_zero]

/-- On the truncated divisor set, the sum of reciprocal periods
is at most the harmonic sum to the truncation level, and the sum
of periods is at most four times the square of that level.
P0069 pages 26 and 27, the divisor ranges in displays 4.7 and 4.10. -/
theorem truncated_divisor_period_sums (P : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    let D := P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
    (∑ d ∈ D, ((4 * d : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log γ ∧
      (∑ d ∈ D, ((4 * d : ℕ) : ℝ)) ≤ 4 * γ ^ 2 := by
  intro D
  classical
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hD : D ⊆ Finset.Icc 1 ⌊γ⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hmem, hcut⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hmem, Nat.le_floor hcut⟩
  have hfloor : (⌊γ⌋₊ : ℝ) ≤ γ := Nat.floor_le hγ0.le
  have hfloor0 : (0 : ℝ) < ⌊γ⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hγ
  constructor
  · calc
      _ ≤ ∑ d ∈ D, (d : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
        push_cast
        exact (inv_le_inv₀ (by positivity) hdR).mpr (by linarith)
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊γ⌋₊, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by positivity)
      _ ≤ 1 + Real.log ⌊γ⌋₊ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_le_one_add_log ⌊γ⌋₊
      _ ≤ _ := add_le_add_right (Real.log_le_log hfloor0 hfloor) _
  · have hcard : (D.card : ℝ) ≤ γ := by
      calc
        _ ≤ ((Finset.Icc 1 ⌊γ⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hD
        _ = ⌊γ⌋₊ := by simp [Nat.card_Icc]
        _ ≤ _ := hfloor
    calc
      _ ≤ ∑ _ ∈ D, 4 * γ := by
        apply Finset.sum_le_sum
        intro d hd
        push_cast
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hd).2 (by norm_num)
      _ = (D.card : ℝ) * (4 * γ) := by simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * γ by positivity)]

/-- The height polynomial of the block with both outer exponents
zero is controlled by the sum of tapered polynomials restricted to
multiples of the truncated divisors. P0069 pages 26 and 27,
display 4.7 and the polynomial after display 4.12. -/
theorem section4Block_zero_outer_scales_polynomial_le (ε x t : ℝ)
    (a b : ℝ → ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    let D := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε 0 0 a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ≤
      |a x 2 * b x 2| *
        ∑ d ∈ D, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (taper x k : ℂ) * (if 4 * d ∣ k then χ (k : ZMod q) else 0) /
            (k : ℂ) ^ Thm4.half t‖ := by
  intro D
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let w := ((a x 2 * b x 2 : ℝ) : ℂ)
  let p (d k : ℕ) : ℂ := (taper x k : ℂ) * (if 4 * d ∣ k then χ (k : ZMod q) else 0) /
    (k : ℂ) ^ Thm4.half t
  let m (d : ℕ) := (ArithmeticFunction.moebius d : ℂ)
  have hpoly : (∑ k ∈ S, (section4Block ε 0 0 a b x k : ℂ) * χ (k : ZMod q) /
      (k : ℂ) ^ Thm4.half t) = w * ∑ d ∈ D, m d * ∑ k ∈ S, p d k := by
    calc
      _ = ∑ k ∈ S, ∑ d ∈ D, w * (m d * p d k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1).ne'
        rw [section4Block_zero_outer_scales ε x a b hk0, Complex.ofReal_mul, Complex.ofReal_sum]
        change w * (∑ d ∈ D, ((↑(ArithmeticFunction.moebius d) *
          (if 4 * d ∣ k then taper x k else 0) : ℝ) : ℂ)) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t = _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d _
        unfold p m
        by_cases hdk : 4 * d ∣ k
        · simp only [ite_eq_left hdk, Complex.ofReal_mul, Complex.ofReal_intCast, div_eq_mul_inv]
          ring
        · simp only [ite_eq_right hdk, Complex.ofReal_zero, mul_zero, zero_mul, zero_div]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  change ‖∑ k ∈ S, _‖ ≤ |a x 2 * b x 2| * ∑ d ∈ D, ‖∑ k ∈ S, p d k‖
  rw [hpoly, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  dsimp only [m]
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

/-- The tapered Section 4 block with both outer exponents zero
satisfies the paper height integral for every fixed divisor bound.
This is the zero outer scale case of P0069 page 24, display 4.1,
and pages 26 and 27, Lemma 12. -/
theorem section4Block_zero_outer_scales_meanValue41 {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (B : ℝ) (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    MeanValue41 ε (section4Block ε 0 0 a b) := by
  intro A _
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_periodic_height_integral hε hεu (A + 1)
  let H := (2 : ℝ) ^ B * (2 : ℝ) ^ B
  have hH : 0 ≤ H := by positivity
  have hθ : (0 : ℝ) < 0.45 - 2 * ε / 3 := by linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (2 * A) (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨H * (2 * K + 4 * C), eventually_atTop.mp ?_⟩
  filter_upwards [hLog, eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1),
    Decomp312aSupplyAdd.eventually_lower_le_upper hθ] with x hLog hxX hx horder
  intro q hq hqlog χ σ hσ
  let lo := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let hi := x ^ (0.45 - 2 * ε / 3)
  let L := Real.log x
  let G := x ^ (ε / 12)
  let D := (Thm2.primorialBelow (Real.exp (L ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => (d : ℝ) ≤ G)
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let c (d k : ℕ) : ℂ := if 4 * d ∣ k then χ (k : ZMod q) else 0
  let p (d : ℕ) (t : ℝ) :=
    ‖∑ k ∈ S, (taper x k : ℂ) * c d k / (k : ℂ) ^ Thm4.half (σ * t)‖
  let f (t : ℝ) :=
    ‖∑ k ∈ S, (section4Block ε 0 0 a b x k : ℂ) * χ (k : ZMod q) /
      (k : ℂ) ^ Thm4.half (σ * t)‖
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hG : 1 ≤ G := Real.one_le_rpow hx1 (by positivity)
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hGx : G ≤ x := by
    change x ^ (ε / 12) ≤ x
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one x
  have hlog : L ^ (2 * A) ≤ x ^ (1 / 10 : ℝ) := by
    simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hLog
  have hlogG : 1 + Real.log G ≤ 2 * L := by linarith [Real.log_le_log hG0 hGx]
  obtain ⟨hrecip, hmass⟩ := truncated_divisor_period_sums
    (Thm2.primorialBelow (Real.exp (L ^ (9 / 10 : ℝ)))) hG
  have hcard2 : (2 : ℕ).divisors.card = 2 := by decide
  have hab : |a x 2 * b x 2| ≤ H := by
    rw [abs_mul]
    have ha2 : |a x 2| ≤ (2 : ℝ) ^ B := by simpa only [hcard2, Nat.cast_ofNat] using ha x 2
    have hb2 : |b x 2| ≤ (2 : ℝ) ^ B := by simpa only [hcard2, Nat.cast_ofNat] using hb x 2
    exact mul_le_mul ha2 hb2 (abs_nonneg _) (by positivity)
  have hpoint (t : ℝ) : f t ≤ H * ∑ d ∈ D, p d t :=
    (section4Block_zero_outer_scales_polynomial_le ε x (σ * t) a b χ).trans
      (mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hf : Continuous f := Decomp312aSupplyAdd.integrand_continuous _ x σ χ
  have hp (d : ℕ) : Continuous (p d) := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun y k => if 4 * d ∣ k then taper y k else 0) x σ χ
    convert hcont using 2
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hdk : 4 * d ∣ k <;> simp [c, hdk]
  have hsumCont : Continuous (fun t => H * ∑ d ∈ D, p d t) :=
    continuous_const.mul (continuous_finsetSum _ (fun d _ => hp d))
  have hI := intervalIntegral.integral_mono_on (μ := volume) horder (hf.intervalIntegrable lo hi)
    (hsumCont.intervalIntegrable lo hi) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun d _ => (hp d).intervalIntegrable lo hi)] at hI
  have hP (d : ℕ) (hd : d ∈ D) :
      (∫ t in lo..hi, p d t) ≤
        K * ((4 * d : ℕ) : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * (q * (4 * d) : ℕ) * x ^ (0.4 - 4 * ε / 3) := by
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hsd : 0 < (4 * d : ℕ) := by positivity
    have hq0 : 0 < q := by omega
    obtain ⟨hper, hnorm, havg⟩ := divisor_supported_character_period q (4 * d) hq0 hsd χ
    refine (h x hxX _ (Nat.mul_pos hq0 hsd) (c d) hper hnorm σ hσ).trans ?_
    gcongr
  have htotal : (∑ d ∈ D, ∫ t in lo..hi, p d t) ≤
      K * (1 + Real.log G) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
        C * q * (4 * G ^ 2) * x ^ (0.4 - 4 * ε / 3) := by
    calc
      _ ≤ ∑ d ∈ D, (K * ((4 * d : ℕ) : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * (q * (4 * d) : ℕ) * x ^ (0.4 - 4 * ε / 3)) :=
        Finset.sum_le_sum hP
      _ = K * (∑ d ∈ D, ((4 * d : ℕ) : ℝ)⁻¹) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * q * (∑ d ∈ D, ((4 * d : ℕ) : ℝ)) * x ^ (0.4 - 4 * ε / 3) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Nat.cast_mul, mul_assoc]
      _ ≤ _ := by gcongr
  have hLmul : L * L ^ (-(A + 1)) = L ^ (-A) := calc
    _ = L ^ (1 : ℝ) * L ^ (-(A + 1)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hmain : K * (1 + Real.log G) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) ≤
      (2 * K) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := calc
    _ ≤ K * (2 * L) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) := by gcongr
    _ = (2 * K) * (x ^ (1 / 2 : ℝ) * (L * L ^ (-(A + 1)))) := by ring
    _ = _ := by rw [hLmul]
  have hGpow : G ^ 2 * x ^ (0.4 - 4 * ε / 3) ≤ x ^ (2 / 5 : ℝ) := by
    change (x ^ (ε / 12)) ^ (2 : ℕ) * x ^ (0.4 - 4 * ε / 3) ≤ x ^ (2 / 5 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have herror : C * q * (4 * G ^ 2) * x ^ (0.4 - 4 * ε / 3) ≤
      (4 * C) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := by
    have hqpow : (q : ℝ) * (G ^ 2 * x ^ (0.4 - 4 * ε / 3)) ≤
        x ^ (1 / 2 : ℝ) * L ^ (-A) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).mpr
      have hqL : (q : ℝ) * L ^ A ≤ x ^ (1 / 10 : ℝ) := calc
        _ ≤ L ^ A * L ^ A := mul_le_mul_of_nonneg_right hqlog (by positivity)
        _ = L ^ (2 * A) := by rw [← Real.rpow_add hL0]; congr 1; ring
        _ ≤ _ := hlog
      calc
        _ = ((q : ℝ) * L ^ A) * (G ^ 2 * x ^ (0.4 - 4 * ε / 3)) := by ring
        _ ≤ x ^ (1 / 10 : ℝ) * x ^ (2 / 5 : ℝ) :=
          mul_le_mul hqL hGpow (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hx0]; norm_num
    calc
      _ = (4 * C) * (q * (G ^ 2 * x ^ (0.4 - 4 * ε / 3))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqpow (by positivity)
  change (∫ t in lo..hi, f t) ≤ H * (2 * K + 4 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A)
  refine hI.trans ?_
  calc
    _ ≤ H * ((2 * K) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) +
        (4 * C) * (x ^ (1 / 2 : ℝ) * L ^ (-A))) :=
      mul_le_mul_of_nonneg_left (htotal.trans (add_le_add hmain herror)) hH
    _ = _ := by ring

end LeanLab.BHP1997.LowerSupply795
