import LeanLab.HelfgottMajor.BacklundApprox755
import LeanLab.HelfgottMajor.HardyEMMain746
import LeanLab.HelfgottMajor.ThetaStirling746
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
Rational evaluation for Backlund's calculation at height 200.
The logarithms and reduced angles use the same series bounds as the checked height 46.5 calculation.
See Backlund pages 348 to 351 and 375 and Edwards chapter 6 section 6.4.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund755

private def expPoly (x : ℚ) : ℚ :=
  ∑ n ∈ Finset.range 12, (x / 8) ^ n / (n.factorial : ℚ)

private def expLower (x : ℚ) : ℚ := expPoly x ^ 8
private def expUpper (x : ℚ) : ℚ := (expPoly x + 1 / 100000000) ^ 8

private theorem exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx8 : x ≤ 8) :
    (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
  let y : ℝ := (x : ℝ) / 8
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    have hx' : (x : ℝ) ≤ 8 := by exact_mod_cast hx8
    dsimp [y]
    linarith
  have hpoly : (expPoly x : ℝ) = ∑ n ∈ Finset.range 12, y ^ n / (n.factorial : ℝ) := by
    simp [expPoly, y]
  have hlow : (expPoly x : ℝ) ≤ Real.exp y := by
    rw [hpoly]
    exact Real.sum_le_exp_of_nonneg hy0 12
  have hrem : y ^ 12 * ((12 : ℕ) + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1 / 100000000 := by
    have hp : y ^ 12 ≤ 1 ^ (12 : ℕ) := pow_le_pow_left₀ hy0 hy1 _
    push_cast
    rw [show (12 : ℝ) + 1 = 13 by norm_num]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 13))
      (by norm_num [Nat.factorial] : (0 : ℝ) ≤ (Nat.factorial 12 : ℝ) * 12)).trans ?_
    norm_num [Nat.factorial]
  have hup : Real.exp y ≤ (expPoly x : ℝ) + 1 / 100000000 := by
    rw [hpoly]
    exact (Real.exp_bound' hy0 hy1 (n := 12) (by norm_num)).trans (by exact add_le_add_right hrem _)
  have hpow : Real.exp (x : ℝ) = Real.exp y ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hpoly0 : 0 ≤ (expPoly x : ℝ) := by
    rw [hpoly]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  constructor
  · simpa [expLower, hpow] using pow_le_pow_left₀ hpoly0 hlow 8
  · simpa [expUpper, hpow, Rat.cast_add, Rat.cast_div] using
      pow_le_pow_left₀ (Real.exp_pos y).le hup 8

private theorem log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
    (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 8)
    (hleft : (expUpper (guess - error) : ℝ) ≤ x)
    (hright : x ≤ (expLower (guess + error) : ℝ)) :
    |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
  have h₁ : (guess - error : ℚ) ≤ 8 := by linarith
  have h₂ : 0 ≤ (guess + error : ℚ) := by linarith
  have hmin : ((guess - error : ℚ) : ℝ) ≤ Real.log x := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hx]
    exact ((exp_enclosure _ hlo h₁).2.trans hleft)
  have hmax : Real.log x ≤ ((guess + error : ℚ) : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hx]
    exact hright.trans ((exp_enclosure _ h₂ hhi).1)
  push_cast at hmin hmax
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! Sine and cosine enclosures for reduced angles. -/

private def cosPoly (x : ℚ) : ℚ :=
  ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ)

private def sinPoly (x : ℚ) : ℚ :=
  ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

private theorem trig_enclosure (x : ℚ) (hx : |x| ≤ 16 / 5) :
    |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤ 1 / 80000 ∧
      |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤ 1 / 80000 := by
  let y : ℝ := x
  let z : ℂ := (y : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 16 / 5 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    change |(x : ℝ)| ≤ _
    have hh : ((|x| : ℚ) : ℝ) ≤ ((16 / 5 : ℚ) : ℝ) := by exact_mod_cast hx
    simpa using hh
  have hev (n : ℕ) : z ^ (2 * n) =
      (((-1 : ℝ) ^ n * y ^ (2 * n) : ℝ) : ℂ) := by
    dsimp [z]
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast
    ring
  have hod (n : ℕ) : z ^ (2 * n + 1) =
      (((-1 : ℝ) ^ n * y ^ (2 * n + 1) : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, hev]
    dsimp [z]
    push_cast
    ring
  let a (n : ℕ) : ℂ := z ^ n / (n.factorial : ℂ)
  have heosum (n : ℕ) : ∑ k ∈ Finset.range (2 * n), a k =
      (∑ k ∈ Finset.range n, a (2 * k)) + (∑ k ∈ Finset.range n, a (2 * k + 1)) := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, hn, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hcos : (∑ n ∈ Finset.range 8, a (2 * n)) = ((cosPoly x : ℝ) : ℂ) := by
    simp only [a, hev, cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, y]
  have hsin : (∑ n ∈ Finset.range 8, a (2 * n + 1)) = ((sinPoly x : ℝ) : ℂ) * Complex.I := by
    simp only [sinPoly, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [a, hod, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, y]
    ring
  have hb : ‖Complex.exp z - (∑ n ∈ Finset.range 16, a n)‖ ≤ 1 / 80000 := by
    refine (Complex.exp_bound' (x := z) (n := 16) (by norm_num; linarith)).trans ?_
    have hp := pow_le_pow_left₀ (norm_nonneg z) hz 16
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp (by norm_num [Nat.factorial] : (0 : ℝ) ≤ Nat.factorial 16))
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    norm_num [Nat.factorial]
  rw [show 16 = 2 * 8 by rfl, heosum, hcos, hsin] at hb
  constructor
  · have h := (Complex.abs_re_le_norm _).trans hb
    simpa [z, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re] using h
  · have h := (Complex.abs_im_le_norm _).trans hb
    simpa [z, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_im] using h

private abbrev piGuess : ℚ := 3.14159265

private theorem pi_error : |Real.pi - (piGuess : ℝ)| ≤ 1 / 100000000 := by
  have hlo : (piGuess : ℝ) ≤ Real.pi := by
    norm_num [piGuess]
    linarith [Real.pi_gt_d20]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  norm_num [piGuess]
  linarith [Real.pi_lt_d20]

private def roundDown (x : ℚ) : ℚ := (⌊1000000 * x⌋ : ℚ) / 1000000

private theorem roundDown_error (x : ℚ) :
    |(roundDown x : ℝ) - (x : ℝ)| ≤ 1 / 1000000 := by
  have hlo := Int.floor_le (1000000 * x)
  have hhi := Int.lt_floor_add_one (1000000 * x)
  have hlo' : ((⌊1000000 * x⌋ : ℤ) : ℝ) ≤ 1000000 * (x : ℝ) := by exact_mod_cast hlo
  have hhi' : 1000000 * (x : ℝ) < ((⌊1000000 * x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  simp only [roundDown, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  constructor <;> linarith

private def angleTurn (x : ℚ) : ℤ := ⌊x / (2 * piGuess) + 1 / 2⌋

private def reducedAngle (x : ℚ) : ℚ := x - (angleTurn x : ℚ) * (2 * piGuess)

private def cosApprox (x : ℚ) : ℚ := roundDown (cosPoly (reducedAngle x))

private theorem cos_approx_error (a : ℝ) (b : ℚ) (h : |a - (b : ℝ)| ≤ 31 / 100000)
    (hbound : |b| ≤ 1200) :
    |Real.cos a - (cosApprox b : ℝ)| ≤ 1 / 2500 := by
  have h₀ := Int.floor_le (b / (2 * piGuess) + 1 / 2)
  have h₁ := Int.lt_floor_add_one (b / (2 * piGuess) + 1 / 2)
  have hd : (0 : ℚ) < 2 * piGuess := by norm_num [piGuess]
  have hl := (le_div_iff₀ hd).mp
    (show (angleTurn b : ℚ) - 1 / 2 ≤ b / (2 * piGuess) by unfold angleTurn; linarith)
  have hh := (div_lt_iff₀ hd).mp
    (show b / (2 * piGuess) < (angleTurn b : ℚ) + 1 / 2 by unfold angleTurn; linarith)
  have hb : |reducedAngle b| ≤ 16 / 5 := by
    rw [reducedAngle, abs_le]
    norm_num [piGuess] at hl hh ⊢
    constructor <;> linarith
  have hk : |angleTurn b| ≤ 200 := by
    have hkb : |(angleTurn b : ℚ)| ≤ 200 := by
      rw [abs_le] at hbound ⊢
      norm_num [piGuess] at hl hh
      constructor <;> linarith
    exact_mod_cast hkb
  let u : ℝ := a - (angleTurn b : ℝ) * (2 * Real.pi)
  let v : ℝ := reducedAngle b
  have hk' : |(angleTurn b : ℝ)| ≤ 200 := by exact_mod_cast hk
  have hphase : |(angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ)))| ≤ 1 / 250000 := by
    rw [abs_mul, abs_mul, abs_two]
    have hh := mul_le_mul hk' (mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by norm_num)
    linarith
  have huv : u - v = a - (b : ℝ) - (angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ))) := by
    dsimp [u, v, reducedAngle]
    push_cast
    ring
  have hcos : Real.cos u = Real.cos a := Real.cos_sub_int_mul_two_pi _ _
  have htrig := (trig_enclosure _ hb).1
  have hround := roundDown_error (cosPoly (reducedAngle b))
  rw [← hcos]
  have hu : |u - v| ≤ 31 / 100000 + 1 / 250000 := by
    rw [huv]
    exact (abs_sub _ _).trans (add_le_add h hphase)
  calc
    _ ≤ |Real.cos u - Real.cos v| + |Real.cos v - (cosPoly (reducedAngle b) : ℝ)| +
        |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| :=
      (abs_sub_le _ (Real.cos v) _).trans (by
        rw [add_assoc]
        exact add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ _ := by
      have h₁ := (Real.abs_cos_sub_cos_le u v).trans hu
      have h₂ : |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| ≤ 1 / 1000000 := by
        rw [abs_sub_comm]
        exact hround
      linarith

private def logIndex : Fin 64 → ℚ := ![
  0.00000000, 0.69314718, 1.09861229, 1.38629436, 1.60943791, 1.79175947, 1.94591015, 2.07944154,
  2.19722458, 2.30258509, 2.39789527, 2.48490665, 2.56494936, 2.63905733, 2.70805020, 2.77258872,
  2.83321334, 2.89037176, 2.94443898, 2.99573227, 3.04452244, 3.09104245, 3.13549422, 3.17805383,
  3.21887582, 3.25809654, 3.29583687, 3.33220451, 3.36729583, 3.40119738, 3.43398720, 3.46573590,
  3.49650756, 3.52636052, 3.55534806, 3.58351894, 3.61091791, 3.63758616, 3.66356165, 3.68887945,
  3.71357207, 3.73766962, 3.76120012, 3.78418963, 3.80666249, 3.82864140, 3.85014760, 3.87120101,
  3.89182030, 3.91202301, 3.93182563, 3.95124372, 3.97029191, 3.98898405, 4.00733319, 4.02535169,
  4.04305127, 4.06044301, 4.07753744, 4.09434456, 4.11087386, 4.12713439, 4.14313473, 4.15888308
]

private def invRoot : Fin 64 → ℚ := ![
  1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
  0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
  0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
  0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
  0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
  0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337,
  0.142857, 0.141421, 0.140028, 0.138675, 0.137360, 0.136082, 0.134839, 0.133630,
  0.132453, 0.131306, 0.130188, 0.129099, 0.128036, 0.127000, 0.125988, 0.125000
]

private theorem log_index_enclosure (j : Fin 64) :
    |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ 1 / 1000000 := by
  by_cases h0 : j = 0
  · subst j
    norm_num [logIndex]
  have hc : ∀ j : Fin 64, j ≠ 0 →
      0 ≤ logIndex j - 1 / 1000000 ∧ logIndex j + 1 / 1000000 ≤ 8 ∧
      expUpper (logIndex j - 1 / 1000000) ≤ (j.val : ℚ) + 1 ∧
      (j.val : ℚ) + 1 ≤ expLower (logIndex j + 1 / 1000000) := by decide +kernel
  obtain ⟨ha, hb, hl, hr⟩ := hc j h0
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    log_enclosure _ (by positivity) _ _ (by norm_num) ha hb
      (by exact_mod_cast hl) (by exact_mod_cast hr)

private theorem inv_root_enclosure (j : Fin 64) :
    (invRoot j : ℝ) ≤ (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ∧
    (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ≤ (invRoot j : ℝ) + 1 / 1000000 ∧
      0 ≤ (invRoot j : ℝ) ∧ (invRoot j : ℝ) ≤ 1 := by
  have hc : ∀ j : Fin 64, 0 ≤ invRoot j ∧ invRoot j ≤ 1 ∧
      invRoot j ^ 2 * ((j.val : ℚ) + 1) ≤ 1 ∧
      1 ≤ (invRoot j + 1 / 1000000) ^ 2 * ((j.val : ℚ) + 1) := by decide +kernel
  obtain ⟨h₀, h₁, hlo, hhi⟩ := hc j
  let n : ℝ := (j.val : ℝ) + 1
  let r := (Real.sqrt n)⁻¹
  have hn : 0 < n := by dsimp [n]; positivity
  have hr₀ : 0 ≤ r := by positivity
  have hr : r ^ 2 * n = 1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have h₀' : (0 : ℝ) ≤ (invRoot j : ℝ) := by exact_mod_cast h₀
  have h₁' : (invRoot j : ℝ) ≤ 1 := by exact_mod_cast h₁
  have hlo' : (invRoot j : ℝ) ^ 2 * n ≤ 1 := by dsimp [n]; exact_mod_cast hlo
  have hhi' : 1 ≤ ((invRoot j : ℝ) + 1 / 1000000) ^ 2 * n := by
    dsimp [n]
    have hh : (1 : ℝ) ≤
        ((↑((invRoot j + 1 / 1000000 : ℚ)) : ℝ) ^ 2 * ↑((j.val : ℚ) + 1)) := by exact_mod_cast hhi
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hh
  refine ⟨(pow_le_pow_iff_left₀ h₀' hr₀ (by decide : (2 : ℕ) ≠ 0)).mp ?_,
    (pow_le_pow_iff_left₀ hr₀ (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_,
    h₀', h₁'⟩
  · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hlo')
  · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hhi')

open Complex

/-- The real part of the rotated Dirichlet sum is a real cosine sum. -/
theorem dirichlet_sum64_re (σ t θ : ℝ) :
    let s := (σ : ℂ) + (t : ℂ) * I
    (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
      ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos (θ - t * Real.log ((j.val : ℝ) + 1)) := by
  let s := (σ : ℂ) + (t : ℂ) * I
  change (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
    ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
      Real.cos (θ - t * Real.log ((j.val : ℝ) + 1))
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) *
    Real.cos (θ - t * Real.log ((n : ℝ) + 1))), Finset.mul_sum]
  change Complex.reCLM (∑ n ∈ Finset.range 64, Complex.exp ((θ : ℂ) * I) *
    (((n : ℂ) + 1) ^ (-s))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have he : Complex.log (x : ℂ) * (-s) =
      ((Real.log x * (-σ) : ℝ) : ℂ) + ((-t * Real.log x : ℝ) : ℂ) * I := by
    rw [← Complex.ofReal_log hx.le]
    dsimp [s]
    push_cast
    ring
  have hphase : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-t * Real.log x : ℝ) : ℂ) * I) =
      Complex.exp (((θ - t * Real.log x : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcast : (x : ℂ) = (n : ℂ) + 1 := by simp [x]
  rw [← hcast]
  change (Complex.exp ((θ : ℂ) * I) * (x : ℂ) ^ (-s)).re =
    x ^ (-σ) * Real.cos (θ - t * Real.log x)
  rw [Complex.cpow_def_of_ne_zero hxC, he, Complex.exp_add, ← Complex.ofReal_exp, mul_left_comm,
    hphase, ← Real.rpow_def_of_pos hx]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private def horizontalCoef (j : Fin 64) : ℚ := cosApprox (-(200 * logIndex j)) - 1 / 2500

private theorem horizontal_coef_le (j : Fin 64) :
    (horizontalCoef j : ℝ) ≤ Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
  have hc : ∀ j : Fin 64, |-(200 * logIndex j)| ≤ 1200 := by decide +kernel
  have hl := log_index_enclosure j
  have herr : |(0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - ((-(200 * logIndex j) : ℚ) : ℝ)| ≤
      31 / 100000 := by
    push_cast
    rw [show (0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - -(200 * (logIndex j : ℝ)) =
      -200 * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) by ring, abs_mul]
    norm_num
    linarith
  have h := (abs_le.mp (cos_approx_error _ _ herr (hc j))).1
  simp only [horizontalCoef, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  linarith

private def horizontalTerm (upper : Bool) (j : Fin 64) : ℚ :=
  let n : ℚ := j.val + 1
  let c := horizontalCoef j
  if 0 ≤ c then c * (if upper then n⁻¹ ^ 2 else n⁻¹)
  else c * (if upper then n⁻¹ else invRoot j + 1 / 1000000)

private theorem horizontal_term_le (σ : ℝ) (j : Fin 64) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 2) :
    (horizontalTerm (decide (1 ≤ σ)) j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-σ) *
      Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
  let n : ℝ := (j.val : ℝ) + 1
  let r := n ^ (-σ)
  have hn : 1 ≤ n := by
    dsimp [n]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hcoef := horizontal_coef_le j
  change _ ≤ r * _
  have hmul : (horizontalCoef j : ℝ) * r ≤
      r * Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_right hcoef hr
  refine le_trans ?_ hmul
  have hinv : n ^ (-1 : ℝ) = n⁻¹ := by
    rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_one]
  have hinv₂ : n ^ (-2 : ℝ) = n⁻¹ ^ (2 : ℕ) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_pow]
  have hinvHalf : n ^ (-(1 / 2) : ℝ) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  by_cases hs : 1 ≤ σ <;> by_cases hc : 0 ≤ horizontalCoef j
  · have hh : n⁻¹ ^ (2 : ℕ) ≤ r := by
      rw [← hinv₂]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    simpa [horizontalTerm, hs, hc, n] using
      mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
  · have hh : r ≤ n⁻¹ := by
      rw [← hinv]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    simpa [horizontalTerm, hs, hc, n] using
      mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
        (horizontalCoef j : ℝ) ≤ 0)
  · have hh : n⁻¹ ≤ r := by
      rw [← hinv]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    simpa [horizontalTerm, hs, hc, n] using
      mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
  · have hh : r ≤ (invRoot j : ℝ) + 1 / 1000000 := by
      refine le_trans ?_ (inv_root_enclosure j).2.1
      rw [← hinvHalf]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    simpa [horizontalTerm, hs, hc, n] using
      mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
        (horizontalCoef j : ℝ) ≤ 0)

/-- The real part of the Dirichlet sum at height 200 is above one half on the top edge. -/
theorem horizontal_sum_gt_half (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
    (1 / 2 : ℝ) <
      (∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-((σ : ℂ) + 200 * I))).re := by
  have hc : ∀ b : Bool, (1 / 2 : ℚ) < ∑ j : Fin 64, horizontalTerm b j := by decide +kernel
  have hc' : (1 / 2 : ℝ) < ∑ j : Fin 64,
      (horizontalTerm (decide (1 ≤ σ)) j : ℝ) := by
    have h := hc (decide (1 ≤ σ))
    rw [← Rat.cast_sum]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => horizontal_term_le σ j ha hb)
  have h := dirichlet_sum64_re σ 200 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_ofNat] at h
  rw [h]
  exact hc'.trans_le hs

/-- The logarithm at height 200 is below 3.465 in the Backlund main term. -/
theorem log_height_ratio_lt : Real.log (200 / (2 * Real.pi)) < 3.465 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).2
  have hE := (exp_enclosure (3.465 : ℚ) (by norm_num) (by norm_num)).1
  have hQ : (200 / (2 * 3.1415) : ℚ) < expLower (3.465 : ℚ) := by decide +kernel
  have hQ' : (200 / (2 * 3.1415) : ℝ) < (expLower (3.465 : ℚ) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hQ
    norm_num at h ⊢
    exact h
  have hdiv : (200 / (2 * Real.pi) : ℝ) ≤ 200 / (2 * 3.1415) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
  have hE' : (expLower (3.465 : ℚ) : ℝ) ≤ Real.exp 3.465 := by simpa using hE
  exact hdiv.trans_lt (hQ'.trans_le hE')

/-- A lower logarithm endpoint for the general count budget at height 200. -/
theorem log_height_ratio_gt : (3.45 : ℝ) < Real.log (200 / (2 * Real.pi)) := by
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  have hE := (exp_enclosure (3.45 : ℚ) (by norm_num) (by norm_num)).2
  have hQ : expUpper (3.45 : ℚ) < (200 / (2 * 3.1416) : ℚ) := by decide +kernel
  have hQ' : (expUpper (3.45 : ℚ) : ℝ) < (200 / (2 * 3.1416) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hQ
    norm_num at h ⊢
    exact h
  have hdiv : (200 / (2 * 3.1416) : ℝ) ≤ 200 / (2 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_d4])
  have hE' : Real.exp (3.45 : ℝ) ≤ (expUpper (3.45 : ℚ) : ℝ) := by simpa using hE
  exact hE'.trans_lt (hQ'.trans_le hdiv)


/-!
The 80 sample heights enclose 79 zeros, ending below height 200.
The first sample uses the corrected cutoff 49 sum for its smaller remainder.
The logarithms and phase values used in these calculations are enclosed in Lean.
-/

private def sampleQuarter : Fin 80 → ℕ := ![
  56, 80, 92, 110, 128, 140, 158, 170,
  184, 195, 206, 219, 231, 241, 253, 264,
  273, 284, 295, 305, 314, 325, 335, 345,
  352, 363, 374, 381, 390, 400, 410, 418,
  425, 436, 446, 453, 461, 470, 480, 489,
  495, 504, 514, 521, 529, 537, 546, 556,
  562, 569, 578, 587, 594, 602, 609, 618,
  627, 633, 640, 648, 657, 665, 672, 678,
  687, 696, 702, 710, 717, 725, 733, 741,
  746, 754, 762, 770, 777, 784, 790, 799
]

private def ratioLog : Fin 80 → ℚ := ![
  0.80118026, 1.15785521, 1.29761715, 1.47630894, 1.62785884, 1.71747100, 1.83842361, 1.91162701,
  1.99076433, 2.04882813, 2.10370474, 2.16490030, 2.21824628, 2.26062551, 2.30921806, 2.35177768,
  2.38530037, 2.42480281, 2.46280393, 2.49614035, 2.52522156, 2.55965375, 2.58995910, 2.61937299,
  2.63945975, 2.67023141, 2.70008437, 2.71862795, 2.74197531, 2.76729312, 2.79198573, 2.81131000,
  2.82791774, 2.85347082, 2.87614752, 2.89172070, 2.90922662, 2.92856127, 2.94961468, 2.96819106,
  2.98038634, 2.99840484, 3.01805184, 3.03157861, 3.04681700, 3.06182667, 3.07844755, 3.09659687,
  3.10733042, 3.11970901, 3.13540244, 3.15085339, 3.16270789, 3.17608602, 3.18764684, 3.20231703,
  3.21677511, 3.22629899, 3.23729675, 3.24971927, 3.26351259, 3.27561561, 3.28608691, 3.29497586,
  3.30816286, 3.32117823, 3.32976198, 3.34109354, 3.35090441, 3.36200023, 3.37297427, 3.38382920,
  3.39055417, 3.40122094, 3.41177513, 3.42221909, 3.43126892, 3.44023759, 3.44786152, 3.45918952
]

private def sampleHeight {R : Type*} [Field R] (i : Fin 80) : R :=
  (sampleQuarter i : R) / 4

private def phaseApprox (i : Fin 80) : ℚ :=
  let t : ℚ := sampleHeight i
  t / 2 * ratioLog i - t / 2 - piGuess / 8 + 1 / (48 * t)

private theorem sample_height_bounds (i : Fin 80) :
    (14 : ℝ) ≤ sampleHeight i ∧ (sampleHeight i : ℝ) ≤ 200 := by
  have h : ∀ i : Fin 80, 56 ≤ sampleQuarter i ∧ sampleQuarter i ≤ 800 := by decide +kernel
  obtain ⟨hl, hh⟩ := h i
  have hl' : (56 : ℝ) ≤ sampleQuarter i := by exact_mod_cast hl
  have hh' : (sampleQuarter i : ℝ) ≤ 800 := by exact_mod_cast hh
  dsimp [sampleHeight]
  constructor <;> linarith

private theorem sample_ratio_log (i : Fin 80) :
    |Real.log (sampleHeight i / (2 * Real.pi)) - (ratioLog i : ℝ)| ≤ 1 / 1000000 := by
  have h : ∀ i : Fin 80,
      0 ≤ ratioLog i - 1 / 1000000 ∧ ratioLog i + 1 / 1000000 ≤ 8 ∧
      expUpper (ratioLog i - 1 / 1000000) ≤ sampleHeight i / (2 * (piGuess + 1 / 100000000)) ∧
      sampleHeight i / (2 * piGuess) ≤ expLower (ratioLog i + 1 / 1000000) := by
    decide +kernel
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h i
  have ht : 0 < (sampleHeight i : ℝ) := by linarith [(sample_height_bounds i).1]
  have hbound := abs_le.mp pi_error
  have hl : ((sampleHeight i / (2 * (piGuess + 1 / 100000000)) : ℚ) : ℝ) ≤
      sampleHeight i / (2 * Real.pi) := by
    simp only [sampleHeight, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_natCast]
    change (sampleHeight i : ℝ) / (2 * ((piGuess : ℝ) + 1 / 100000000)) ≤ _
    exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith [hbound.2])
  have hh : sampleHeight i / (2 * Real.pi) ≤ ((sampleHeight i / (2 * piGuess) : ℚ) : ℝ) := by
    simp only [sampleHeight, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    change _ ≤ (sampleHeight i : ℝ) / (2 * (piGuess : ℝ))
    have hpi : (piGuess : ℝ) ≤ Real.pi := by norm_num [piGuess]; linarith [Real.pi_gt_d20]
    exact div_le_div_of_nonneg_left ht.le (by norm_num [piGuess]) (by linarith)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    log_enclosure _ (by positivity) _ _ (by norm_num) h₀ h₁
      ((by exact_mod_cast h₂ : (expUpper (ratioLog i - 1 / 1000000) : ℝ) ≤ _) |>.trans hl)
      (hh.trans (by exact_mod_cast h₃))

private theorem phase_approx_error (i : Fin 80) :
    |BookZeroS1127b.rsTheta (sampleHeight i) - (phaseApprox i : ℝ)| ≤ 102 / 1000000 := by
  let t : ℝ := sampleHeight i
  let m : ℝ := t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)
  obtain ⟨htl, htu⟩ := sample_height_bounds i
  have ht0 : 0 < t := by linarith
  have hrem : |BookZeroS1127b.rsTheta t - m| ≤ 1 / 1000000 := by
    have hs : |BookZeroS1127b.rsTheta t - m| ≤ 0.002 / t ^ 3 := by
      dsimp only [m]
      rw [sub_add_eq_sub_sub]
      exact BookZeroS1127b.theta_stirling_wired (by linarith)
    refine hs.trans ?_
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14) htl 3
    rw [div_le_iff₀ (by positivity)]
    norm_num at hp
    linarith
  have hm : m - (phaseApprox i : ℝ) =
      t / 2 * (Real.log (t / (2 * Real.pi)) - (ratioLog i : ℝ)) -
        (Real.pi - (piGuess : ℝ)) / 8 := by
    simp only [m, phaseApprox, sampleHeight, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, t]
    ring
  have hm' : |m - (phaseApprox i : ℝ)| ≤ 1 / 10000 + 1 / 800000000 := by
    rw [hm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h₁ := mul_le_mul (show t / 2 ≤ 100 by linarith) (sample_ratio_log i)
      (abs_nonneg _) (by norm_num)
    have h₂ := div_le_div_of_nonneg_right pi_error (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  exact (abs_sub_le _ m _).trans ((add_le_add hrem hm').trans (by norm_num))

private def sampleArg (i : Fin 80) (j : Fin 64) : ℚ :=
  phaseApprox i - sampleHeight i * logIndex j

private theorem sample_argument_bounds (i : Fin 80) (j : Fin 64) :
    let t : ℝ := sampleHeight i
    |BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
      (sampleArg i j : ℝ)| ≤ 303 / 1000000 ∧ |sampleArg i j| ≤ 1100 := by
  let t : ℝ := sampleHeight i
  have ht0 : 0 ≤ t := by linarith [(sample_height_bounds i).1]
  have htMax : t ≤ 200 := (sample_height_bounds i).2
  have hp : ∀ i : Fin 80, |phaseApprox i| ≤ 250 ∧ |(sampleHeight i : ℚ)| ≤ 200 := by
    decide +kernel
  have hL : ∀ j : Fin 64, |logIndex j| ≤ 21 / 5 := by decide +kernel
  constructor
  · have he : BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
          (sampleArg i j : ℝ) = BookZeroS1127b.rsTheta t - (phaseApprox i : ℝ) -
          t * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) := by
      simp only [sampleArg, t, sampleHeight, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_ofNat]
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht0]
    have hh := mul_le_mul htMax (log_index_enclosure j) (abs_nonneg _) (by norm_num)
    linarith [phase_approx_error i]
  · unfold sampleArg
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul (hp i).2 (hL j) (abs_nonneg _) (by norm_num)
    linarith [(hp i).1]

private theorem sample_cosine_error (i : Fin 80) (j : Fin 64) :
    let t : ℝ := sampleHeight i
    |Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1)) -
      (cosApprox (sampleArg i j) : ℝ)| ≤ 1 / 2500 := by
  obtain ⟨ha, hb⟩ := sample_argument_bounds i j
  exact cos_approx_error _ _ (ha.trans (by norm_num)) (hb.trans (by norm_num))

private def sampleValue (i : Fin 80) (terms : Finset (Fin 64)) : ℚ :=
  ∑ j ∈ terms, invRoot j * cosApprox (sampleArg i j)

private theorem sample_sum_error (i : Fin 80) (terms : Finset (Fin 64)) :
    let t : ℝ := sampleHeight i
    |(∑ j ∈ terms, (Real.sqrt ((j.val : ℝ) + 1))⁻¹ *
        Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1))) -
      (sampleValue i terms : ℝ)| ≤ 1 / 100 := by
  let t : ℝ := sampleHeight i
  let c (j : Fin 64) := Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1))
  let r (j : Fin 64) := (Real.sqrt ((j.val : ℝ) + 1))⁻¹
  have hterm (j : Fin 64) :
      |r j * c j - (invRoot j : ℝ) * (cosApprox (sampleArg i j) : ℝ)| ≤
        1 / 1000000 + (invRoot j : ℝ) / 2500 := by
    obtain ⟨hl, hh, hnonneg, _⟩ := inv_root_enclosure j
    have hr : |r j - (invRoot j : ℝ)| ≤ 1 / 1000000 := by
      change (invRoot j : ℝ) ≤ r j at hl
      change r j ≤ _ at hh
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
    have hcos := sample_cosine_error i j
    have hval : |c j| ≤ 1 := Real.abs_cos_le_one _
    have hcalc : r j * c j - (invRoot j : ℝ) * (cosApprox (sampleArg i j) : ℝ) =
        (r j - (invRoot j : ℝ)) * c j +
        (invRoot j : ℝ) * (c j - (cosApprox (sampleArg i j) : ℝ)) := by ring
    rw [hcalc]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hnonneg]
    have h₁ := mul_le_mul hr hval (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hcos hnonneg
    linarith
  have hQ : (∑ j : Fin 64, invRoot j) ≤ 16 := by decide +kernel
  have hQ' : (∑ j ∈ terms, (invRoot j : ℝ)) ≤ 16 := by
    calc
      _ ≤ ∑ j : Fin 64, (invRoot j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => (inv_root_enclosure j).2.2.1)
      _ ≤ _ := by rw [← Rat.cast_sum]; exact_mod_cast hQ
  have hcard : (terms.card : ℝ) ≤ 64 := by
    have h : terms.card ≤ 64 := by simpa using terms.card_le_univ
    exact_mod_cast h
  change |(∑ j ∈ terms, r j * c j) - (sampleValue i terms : ℝ)| ≤ _
  rw [sampleValue, Rat.cast_sum]
  simp only [Rat.cast_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
  have hd : (∑ j ∈ terms, (invRoot j : ℝ) / 2500) =
      (∑ j ∈ terms, (invRoot j : ℝ)) / 2500 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd]
  calc
    _ = (terms.card : ℝ) * (1 / 1000000) + (∑ j ∈ terms, (invRoot j : ℝ)) / 2500 := by ring
    _ ≤ (64 : ℝ) * (1 / 1000000) + 16 / 2500 := add_le_add
      (mul_le_mul_of_nonneg_right hcard (by norm_num))
      (div_le_div_of_nonneg_right hQ' (by norm_num))
    _ ≤ (1 / 100 : ℝ) := by norm_num

private theorem hardy_sample_error (i : Fin 80) :
    |hardyZ (sampleHeight i) - (sampleValue i Finset.univ : ℝ)| ≤
      sumError (sampleHeight i : ℝ) + 1 / 100 := by
  let t : ℝ := sampleHeight i
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let w := Complex.exp ((BookZeroS1127b.rsTheta t : ℂ) * I)
  let P := ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)
  have herr := zeta_sum64_error (1 / 2) t (by norm_num) (by norm_num)
    (by linarith [(sample_height_bounds i).1])
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at herr
  have hrot : ‖w * riemannZeta s - w * P‖ ≤ sumError t := by
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact herr
  have hreal := (Complex.abs_re_le_norm _).trans hrot
  have hZ : w * riemannZeta s = (hardyZ t : ℂ) := (BookZeroS1127b.hardyZ_eq_theta_mul_zeta t).symm
  rw [Complex.sub_re, hZ, Complex.ofReal_re] at hreal
  have hsum := dirichlet_sum64_re (1 / 2) t (BookZeroS1127b.rsTheta t)
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hsum
  change (w * P).re = _ at hsum
  have hroot (j : Fin 64) : ((j.val : ℝ) + 1) ^ (-(1 / 2) : ℝ) =
      (Real.sqrt ((j.val : ℝ) + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp_rw [hroot] at hsum
  have hsample := sample_sum_error i Finset.univ
  dsimp only at hsample
  rw [← hsum] at hsample
  exact (abs_sub_le _ (w * P).re _).trans (add_le_add hreal hsample)

private theorem hardy_first_sample_neg : hardyZ (sampleHeight (0 : Fin 80)) < 0 := by
  let j : Fin 64 := 48
  let q : ℚ := sampleArg 0 j
  let qs : ℚ := q - piGuess / 2
  let a : ℝ := BookZeroS1127b.rsTheta 14 - 14 * Real.log 49
  have h14 : (sampleHeight (0 : Fin 80) : ℝ) = 14 := by norm_num [sampleHeight, sampleQuarter]
  have hj : (j.val : ℝ) + 1 = 49 := by norm_num [j]
  have harg : |a - (q : ℝ)| ≤ 303 / 1000000 := by
    have h := (sample_argument_bounds (0 : Fin 80) j).1
    change |BookZeroS1127b.rsTheta (sampleHeight 0) -
      sampleHeight 0 * Real.log ((j.val : ℝ) + 1) - (q : ℝ)| ≤ _ at h
    rw [h14, hj] at h
    exact h
  have hq : |q| ≤ 1100 := (sample_argument_bounds (0 : Fin 80) j).2
  have hc := cos_approx_error a q (harg.trans (by norm_num)) (hq.trans (by norm_num))
  have hsarg : |a - Real.pi / 2 - (qs : ℝ)| ≤ 31 / 100000 := by
    have he : a - Real.pi / 2 - (qs : ℝ) =
        (a - (q : ℝ)) - (Real.pi - (piGuess : ℝ)) / 2 := by
      simp only [qs, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (add_le_add harg (div_le_div_of_nonneg_right pi_error (by norm_num))).trans (by norm_num)
  have hqs : |qs| ≤ 1200 := by
    refine (abs_sub _ _).trans ?_
    exact (add_le_add hq (by norm_num [piGuess] : |piGuess / 2| ≤ 2)).trans (by norm_num)
  have hs := cos_approx_error (a - Real.pi / 2) qs hsarg hqs
  rw [Real.cos_sub_pi_div_two] at hs
  let terms : Finset (Fin 64) := Finset.univ.filter fun k => k.val < 48
  let term (n : ℕ) : ℝ :=
    (Real.sqrt ((n : ℝ) + 1))⁻¹ *
      Real.cos (BookZeroS1127b.rsTheta 14 - 14 * Real.log ((n : ℝ) + 1))
  have hmatch : (∑ k ∈ terms, term k.val) = ∑ k ∈ Finset.range 48, term k := by
    dsimp only [terms]
    rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k < 48 then term k else 0),
      ← Finset.sum_filter]
    rw [show (Finset.range 64).filter (fun k => k < 48) = Finset.range 48 by decide]
  have hsum := sample_sum_error (0 : Fin 80) terms
  dsimp only at hsum
  rw [h14] at hsum
  change |(∑ k ∈ terms, term k.val) - (sampleValue 0 terms : ℝ)| ≤ _ at hsum
  rw [hmatch] at hsum
  let cR : ℚ := -(7 / 2) / (1 / 4 + 14 ^ 2) + 1 / 14 + 1 / 8232
  let cI : ℚ := -7 * 14 / (1 / 4 + 14 ^ 2) + 14 / 4116
  have hR : |(cR : ℝ) * Real.cos a - (cR : ℝ) * (cosApprox q : ℝ)| ≤ 1 / 2500 := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (by norm_num [cR] : |(cR : ℝ)| ≤ 1) hc (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hI : |(cI : ℝ) * Real.sin a - (cI : ℝ) * (cosApprox qs : ℝ)| ≤ 1 / 2500 := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (by norm_num [cI] : |(cI : ℝ)| ≤ 1) hs (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hz : |hardyZ 14 -
      ((∑ n ∈ Finset.range 48, term n) + (cR : ℝ) * Real.cos a - (cI : ℝ) * Real.sin a)| ≤ 1 / 25 := by
    have h := BookZeroS1127b.hardyZ_EM49_trig_error 14 (by norm_num)
    dsimp only at h
    simpa only [term, a, cR, cI, Rat.cast_div, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using h.trans (by norm_num)
  let value : ℚ := sampleValue 0 terms + cR * cosApprox q - cI * cosApprox qs
  have hvalue : value < -1 / 10 := by decide +kernel
  have hvalue' : (value : ℝ) < -1 / 10 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] using
      (Rat.cast_lt (K := ℝ)).2 hvalue
  have he : (value : ℝ) = (sampleValue 0 terms : ℝ) +
      (cR : ℝ) * (cosApprox q : ℝ) - (cI : ℝ) * (cosApprox qs : ℝ) := by
    simp only [value, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  have hsum' : (∑ n ∈ Finset.range 48, term n) ≤ (sampleValue 0 terms : ℝ) + 1 / 100 := by
    simpa only [add_comm (1 / 100 : ℝ)] using sub_le_iff_le_add.mp (abs_le.mp hsum).2
  have hR' : (cR : ℝ) * Real.cos a ≤ (cR : ℝ) * (cosApprox q : ℝ) + 1 / 2500 := by
    simpa only [add_comm (1 / 2500 : ℝ)] using sub_le_iff_le_add.mp (abs_le.mp hR).2
  have hI' := le_sub_iff_add_le.mp (abs_le.mp hI).1
  have hz' := sub_le_iff_le_add.mp (abs_le.mp hz).2
  rw [h14]
  calc
    hardyZ 14 ≤ ((∑ n ∈ Finset.range 48, term n) +
        (cR : ℝ) * Real.cos a - (cI : ℝ) * Real.sin a) + 1 / 25 := by
      simpa only [add_comm (1 / 25 : ℝ)] using hz'
    _ ≤ ((sampleValue 0 terms : ℝ) + 1 / 100 + ((cR : ℝ) * (cosApprox q : ℝ) + 1 / 2500) -
        (-(1 / 2500 : ℝ) + (cI : ℝ) * (cosApprox qs : ℝ))) + 1 / 25 :=
      add_le_add (sub_le_sub (add_le_add hsum' hR') hI') le_rfl
    _ = (value : ℝ) + (1 / 100 + 2 / 2500 + 1 / 25) := by rw [he]; ring
    _ < 0 := by linarith only [hvalue']

private def signedSample (i : Fin 80) : ℚ :=
  if i.val % 2 = 0 then -sampleValue i Finset.univ else sampleValue i Finset.univ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem signed_samples_rational (i : Fin 80) (hi : i ≠ 0) :
    sumError (sampleHeight i : ℚ) + 1 / 100 < signedSample i := by
  fin_cases i <;> first
  | exact (hi rfl).elim
  | decide +kernel

private theorem signed_samples (i : Fin 80) :
    if i.val % 2 = 0 then hardyZ (sampleHeight i) < 0 else 0 < hardyZ (sampleHeight i) := by
  by_cases hi₀ : i = 0
  · subst i
    exact hardy_first_sample_neg
  have h := (Rat.cast_lt (K := ℝ)).2 (signed_samples_rational i hi₀)
  have herr := abs_le.mp (hardy_sample_error i)
  have he : ((sumError (sampleHeight i : ℚ) : ℚ) : ℝ) = sumError (sampleHeight i : ℝ) := by
    simp [sumError, sampleHeight]
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, he] at h
  by_cases hi : i.val % 2 = 0
  · simpa [signedSample, hi] using (show hardyZ (sampleHeight i) < 0 by
      simp [signedSample, hi] at h
      linarith [herr.2])
  · simpa [signedSample, hi] using (show 0 < hardyZ (sampleHeight i) by
      simp [signedSample, hi] at h
      linarith [herr.1])

/-- The 80 tested samples locate one critical line zero below 20 and 78 above 20. -/
theorem critical_ordinates_separated_at_twenty :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      (∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0) ∧
      f 0 < 20 ∧ ∀ i, i ≠ 0 → 20 < f i := by
  classical
  have hm : StrictMono (sampleHeight : Fin 80 → ℝ) := by
    have hr : ∀ i j : Fin 80, i < j → sampleQuarter i < sampleQuarter j := by decide +kernel
    intro i j hij
    dsimp [sampleHeight]
    have h : (sampleQuarter i : ℝ) < sampleQuarter j := by exact_mod_cast hr i j hij
    linarith
  have hfirst : (sampleHeight (0 : Fin 80) : ℝ) = 14 := by norm_num [sampleHeight, sampleQuarter]
  have hlast : (sampleHeight (Fin.last 79) : ℝ) < 200 := by
    norm_num [sampleHeight, sampleQuarter, Fin.last]
  have hzero (i : Fin 79) :
      ∃ x ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ), hardyZ x = 0 := by
    have hle : (sampleHeight i.castSucc : ℝ) ≤ sampleHeight i.succ := hm.monotone (by change i.val ≤ i.val + 1; omega)
    have h₁ := signed_samples i.castSucc
    have h₂ := signed_samples i.succ
    change (if i.val % 2 = 0 then hardyZ (sampleHeight i.castSucc) < 0
      else 0 < hardyZ (sampleHeight i.castSucc)) at h₁
    change (if (i.val + 1) % 2 = 0 then hardyZ (sampleHeight i.succ) < 0
      else 0 < hardyZ (sampleHeight i.succ)) at h₂
    by_cases hi : i.val % 2 = 0
    · have hj : ¬ (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo hle continuous_hardyZ.continuousOn
        ⟨by simpa [hi] using h₁, by simpa [hj] using h₂⟩
    · have hj : (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo' hle continuous_hardyZ.continuousOn
        ⟨by simpa [hj] using h₂, by simpa [hi] using h₁⟩
  choose f hf hζ using hzero
  have htwenty : (sampleHeight (1 : Fin 80) : ℝ) = 20 := by norm_num [sampleHeight, sampleQuarter]
  refine ⟨f, ?_, fun i => ⟨?_, ?_, (hardyZ_eq_zero_iff _).mp (hζ i)⟩, ?_, ?_⟩
  · apply StrictMono.injective
    intro i j hij
    have hsep : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hf i).2.trans_le ((hm.monotone hsep).trans (hf j).1.le)
  · exact (by norm_num : (0 : ℝ) < 14).trans_le
      ((hfirst.ge.trans (hm.monotone (Fin.zero_le _))).trans (hf i).1.le)
  · exact (hf i).2.trans_le ((hm.monotone (Fin.le_last _)).trans hlast.le)
  · have h := (hf 0).2
    change f 0 < sampleHeight (1 : Fin 80) at h
    rwa [htwenty] at h
  · intro i hi
    have hpos : (1 : Fin 80) ≤ i.castSucc := by
      change 1 ≤ i.val
      exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    exact (htwenty.ge.trans (hm.monotone hpos)).trans_lt (hf i).1

/-- The 80 tested samples locate 79 distinct critical line zeros between zero and 200. -/
theorem critical_ordinates_below_200 :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0 := by
  obtain ⟨f, hinj, hzeros, _, _⟩ := critical_ordinates_separated_at_twenty
  exact ⟨f, hinj, hzeros⟩

#print axioms exp_enclosure
#print axioms log_enclosure
#print axioms trig_enclosure
#print axioms pi_error
#print axioms roundDown_error
#print axioms cos_approx_error
#print axioms log_index_enclosure
#print axioms inv_root_enclosure
#print axioms dirichlet_sum64_re
#print axioms horizontal_coef_le
#print axioms horizontal_term_le
#print axioms horizontal_sum_gt_half
#print axioms log_height_ratio_lt

#print axioms log_height_ratio_gt
#print axioms sample_height_bounds
#print axioms sample_ratio_log
#print axioms phase_approx_error
#print axioms sample_argument_bounds
#print axioms sample_cosine_error
#print axioms sample_sum_error
#print axioms hardy_sample_error
#print axioms hardy_first_sample_neg
#print axioms signed_samples_rational
#print axioms signed_samples
#print axioms critical_ordinates_separated_at_twenty
#print axioms critical_ordinates_below_200

end LeanLab.HelfgottMajor.Backlund755
