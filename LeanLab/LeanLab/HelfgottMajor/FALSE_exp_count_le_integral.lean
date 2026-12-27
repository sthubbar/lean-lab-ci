import LeanLab.HelfgottMajor.SPLIT_tail_mass_integral
import LeanLab.HelfgottMajor.BacklundNumerics755

namespace LeanLab.HelfgottMajor.Decomp269c
open Real

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem four_zeros_above_hundred_m4x9t :
    ∃ γ₁ γ₂ γ₃ γ₄ : ℝ,
      100 < γ₁ ∧ γ₁ < 102.5 ∧ 102.5 < γ₂ ∧ γ₂ < 104.5 ∧
      104.5 < γ₃ ∧ γ₃ < 106.25 ∧ 106.25 < γ₄ ∧ γ₄ < 109 ∧
      ∀ γ ∈ ({γ₁, γ₂, γ₃, γ₄} : Set ℝ),
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
  classical

  let expPoly : ℚ → ℚ := fun x =>
    ∑ n ∈ Finset.range 12, (x / 8) ^ n / (n.factorial : ℚ)
  let expLower : ℚ → ℚ := fun x => expPoly x ^ 8
  let expUpper : ℚ → ℚ := fun x => (expPoly x + 1 / 100000000) ^ 8

  have exp_enclosure : ∀ (x : ℚ), 0 ≤ x → x ≤ 8 → (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
    intro x hx hx8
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
  have log_enclosure : ∀ (x : ℝ), 0 < x → ∀ (guess error : ℚ), 0 ≤ error → 0 ≤ guess - error → guess + error ≤ 8 → (expUpper (guess - error) : ℝ) ≤ x → x ≤ (expLower (guess + error) : ℝ) → |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
    intro x hx guess error he hlo hhi hleft hright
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
  let cosPoly : ℚ → ℚ := fun x =>
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ)
  let sinPoly : ℚ → ℚ := fun x =>
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

  have trig_enclosure : ∀ (x : ℚ), |x| ≤ 16 / 5 → |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤ 1 / 80000 ∧ |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤ 1 / 80000 := by
    intro x hx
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
  let piGuess : ℚ := 3.14159265

  have pi_error : |Real.pi - (piGuess : ℝ)| ≤ 1 / 100000000 := by
    have hlo : (piGuess : ℝ) ≤ Real.pi := by
      norm_num [piGuess]
      linarith [Real.pi_gt_d20]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    norm_num [piGuess]
    linarith [Real.pi_lt_d20]
  let roundDown : ℚ → ℚ := fun x => (⌊1000000 * x⌋ : ℚ) / 1000000

  have roundDown_error : ∀ (x : ℚ), |(roundDown x : ℝ) - (x : ℝ)| ≤ 1 / 1000000 := by
    intro x
    have hlo := Int.floor_le (1000000 * x)
    have hhi := Int.lt_floor_add_one (1000000 * x)
    have hlo' : ((⌊1000000 * x⌋ : ℤ) : ℝ) ≤ 1000000 * (x : ℝ) := by exact_mod_cast hlo
    have hhi' : 1000000 * (x : ℝ) < ((⌊1000000 * x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
    rw [abs_le]
    simp only [roundDown, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    constructor <;> linarith
  let angleTurn : ℚ → ℤ := fun x => ⌊x / (2 * piGuess) + 1 / 2⌋
  let reducedAngle : ℚ → ℚ := fun x => x - (angleTurn x : ℚ) * (2 * piGuess)
  let cosApprox : ℚ → ℚ := fun x => roundDown (cosPoly (reducedAngle x))

  have cos_approx_error : ∀ (a : ℝ) (b : ℚ), |a - (b : ℝ)| ≤ 31 / 100000 → |b| ≤ 1200 → |Real.cos a - (cosApprox b : ℝ)| ≤ 1 / 2500 := by
    intro a b h hbound
    have h₀ := Int.floor_le (b / (2 * piGuess) + 1 / 2)
    have h₁ := Int.lt_floor_add_one (b / (2 * piGuess) + 1 / 2)
    have hd : (0 : ℚ) < 2 * piGuess := by norm_num [piGuess]
    have hl := (le_div_iff₀ hd).mp
      (show (angleTurn b : ℚ) - 1 / 2 ≤ b / (2 * piGuess) by dsimp only [angleTurn]; linarith)
    have hh := (div_lt_iff₀ hd).mp
      (show b / (2 * piGuess) < (angleTurn b : ℚ) + 1 / 2 by dsimp only [angleTurn]; linarith)
    have hb : |reducedAngle b| ≤ 16 / 5 := by
      dsimp only [reducedAngle]
      rw [abs_le]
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
  let logIndex : Fin 64 → ℚ := ![
    0.00000000, 0.69314718, 1.09861229, 1.38629436, 1.60943791, 1.79175947, 1.94591015, 2.07944154,
    2.19722458, 2.30258509, 2.39789527, 2.48490665, 2.56494936, 2.63905733, 2.70805020, 2.77258872,
    2.83321334, 2.89037176, 2.94443898, 2.99573227, 3.04452244, 3.09104245, 3.13549422, 3.17805383,
    3.21887582, 3.25809654, 3.29583687, 3.33220451, 3.36729583, 3.40119738, 3.43398720, 3.46573590,
    3.49650756, 3.52636052, 3.55534806, 3.58351894, 3.61091791, 3.63758616, 3.66356165, 3.68887945,
    3.71357207, 3.73766962, 3.76120012, 3.78418963, 3.80666249, 3.82864140, 3.85014760, 3.87120101,
    3.89182030, 3.91202301, 3.93182563, 3.95124372, 3.97029191, 3.98898405, 4.00733319, 4.02535169,
    4.04305127, 4.06044301, 4.07753744, 4.09434456, 4.11087386, 4.12713439, 4.14313473, 4.15888308
  ]
  let invRoot : Fin 64 → ℚ := ![
    1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
    0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
    0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
    0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
    0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
    0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337,
    0.142857, 0.141421, 0.140028, 0.138675, 0.137360, 0.136082, 0.134839, 0.133630,
    0.132453, 0.131306, 0.130188, 0.129099, 0.128036, 0.127000, 0.125988, 0.125000
  ]
  have log_index_enclosure : ∀ (j : Fin 64), |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ 1 / 1000000 := by
    intro j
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
  have inv_root_enclosure : ∀ (j : Fin 64), (invRoot j : ℝ) ≤ (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ∧ (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ≤ (invRoot j : ℝ) + 1 / 1000000 ∧ 0 ≤ (invRoot j : ℝ) ∧ (invRoot j : ℝ) ≤ 1 := by
    intro j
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
  let Hq : Fin 5 → ℚ := ![100, 102.5, 104.5, 106.25, 109]
  let H : Fin 5 → ℝ := fun i => (Hq i : ℝ)
  let ratioLog : Fin 5 → ℚ :=
    ![2.76729312, 2.79198573, 2.81131000, 2.82791774, 2.85347082]
  let phaseApprox : Fin 5 → ℚ := fun i =>
    let t : ℚ := Hq i
    t / 2 * ratioLog i - t / 2 - piGuess / 8 + 1 / (48 * t)
  let sampleArg : Fin 5 → Fin 64 → ℚ := fun i j => phaseApprox i - Hq i * logIndex j
  let sampleValue : Fin 5 → Finset (Fin 64) → ℚ := fun i terms =>
    ∑ j ∈ terms, invRoot j * cosApprox (sampleArg i j)

  have sample_height_bounds : ∀ i : Fin 5, (14 : ℝ) ≤ H i ∧ H i ≤ 200 := by
    intro i
    fin_cases i <;> dsimp [H, Hq] <;> norm_num

  have sample_ratio_log : ∀ i : Fin 5,
      |Real.log (H i / (2 * Real.pi)) - (ratioLog i : ℝ)| ≤ 1 / 1000000 := by
    intro i
    have h : ∀ i : Fin 5,
        0 ≤ ratioLog i - 1 / 1000000 ∧ ratioLog i + 1 / 1000000 ≤ 8 ∧
        expUpper (ratioLog i - 1 / 1000000) ≤ Hq i / (2 * (piGuess + 1 / 100000000)) ∧
        Hq i / (2 * piGuess) ≤ expLower (ratioLog i + 1 / 1000000) := by
      decide +kernel
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h i
    have ht : 0 < H i := by linarith [(sample_height_bounds i).1]
    have hH : H i = (Hq i : ℝ) := rfl
    rw [hH]
    have hbound := abs_le.mp pi_error
    have hl : (Hq i : ℝ) / (2 * ((piGuess : ℝ) + 1 / 100000000)) ≤
        (Hq i : ℝ) / (2 * Real.pi) := by
      exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith [hbound.2])
    have hh : (Hq i : ℝ) / (2 * Real.pi) ≤ (Hq i : ℝ) / (2 * piGuess) := by
      have hpi : (piGuess : ℝ) ≤ Real.pi := by norm_num [piGuess]; linarith [Real.pi_gt_d20]
      exact div_le_div_of_nonneg_left ht.le (by norm_num [piGuess]) (by linarith)
    have h₂' : (expUpper (ratioLog i - 1 / 1000000) : ℝ) ≤
        (Hq i : ℝ) / (2 * ((piGuess : ℝ) + 1 / 100000000)) := by
      have h := (Rat.cast_le (K := ℝ)).mpr h₂
      push_cast at h
      exact h
    have h₃' : (Hq i : ℝ) / (2 * piGuess) ≤
        (expLower (ratioLog i + 1 / 1000000) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr h₃
      push_cast at h
      exact h
    have hmain := log_enclosure _ (by positivity) (ratioLog i) (1 / 1000000)
      (by norm_num) h₀ h₁ (h₂'.trans hl) (hh.trans h₃')
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hmain

  have phase_approx_error : ∀ i : Fin 5,
      |BookZeroS1127b.rsTheta (H i) - (phaseApprox i : ℝ)| ≤ 102 / 1000000 := by
    intro i
    let t : ℝ := H i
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
      simp only [m, phaseApprox, H, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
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

  have sample_argument_bounds : ∀ (i : Fin 5) (j : Fin 64),
      let t : ℝ := H i
      |BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
        (sampleArg i j : ℝ)| ≤ 303 / 1000000 ∧ |sampleArg i j| ≤ 1100 := by
    intro i j
    let t : ℝ := H i
    have ht0 : 0 ≤ t := by linarith [(sample_height_bounds i).1]
    have htMax : t ≤ 200 := (sample_height_bounds i).2
    have hp : ∀ i : Fin 5, |phaseApprox i| ≤ 250 ∧ |(Hq i : ℚ)| ≤ 200 := by
      decide +kernel
    have hL : ∀ j : Fin 64, |logIndex j| ≤ 21 / 5 := by decide +kernel
    constructor
    · have he : BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
          (sampleArg i j : ℝ) = BookZeroS1127b.rsTheta t - (phaseApprox i : ℝ) -
          t * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) := by
        simp only [sampleArg, t, H, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
          Rat.cast_natCast, Rat.cast_ofNat]
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have hh := mul_le_mul htMax (log_index_enclosure j) (abs_nonneg _) (by norm_num)
      linarith [phase_approx_error i]
    · dsimp only [sampleArg]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hh := mul_le_mul (hp i).2 (hL j) (abs_nonneg _) (by norm_num)
      linarith [(hp i).1]

  have sample_cosine_error : ∀ (i : Fin 5) (j : Fin 64),
      let t : ℝ := H i
      |Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1)) -
        (cosApprox (sampleArg i j) : ℝ)| ≤ 1 / 2500 := by
    intro i j
    obtain ⟨ha, hb⟩ := sample_argument_bounds i j
    exact cos_approx_error _ _ (ha.trans (by norm_num)) (hb.trans (by norm_num))

  have sample_sum_error : ∀ (i : Fin 5) (terms : Finset (Fin 64)),
      let t : ℝ := H i
      |(∑ j ∈ terms, (Real.sqrt ((j.val : ℝ) + 1))⁻¹ *
          Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1))) -
        (sampleValue i terms : ℝ)| ≤ 1 / 100 := by
    intro i terms
    let t : ℝ := H i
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
    dsimp only [sampleValue]
    rw [Rat.cast_sum]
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

  have hardy_sample_error : ∀ i : Fin 5,
      |hardyZ (H i) - (sampleValue i Finset.univ : ℝ)| ≤
        ((Backlund755.sumError (Hq i) : ℚ) : ℝ) + 1 / 100 := by
    intro i
    let t : ℝ := H i
    let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
    let w := Complex.exp ((BookZeroS1127b.rsTheta t : ℂ) * Complex.I)
    let P := ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)
    have herr := Backlund755.zeta_sum64_error (1 / 2) t (by norm_num) (by norm_num)
      (by linarith [(sample_height_bounds i).1])
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at herr
    have hrot : ‖w * riemannZeta s - w * P‖ ≤ Backlund755.sumError t := by
      rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact herr
    have hreal := (Complex.abs_re_le_norm _).trans hrot
    have hZ : w * riemannZeta s = (hardyZ t : ℂ) :=
      (BookZeroS1127b.hardyZ_eq_theta_mul_zeta t).symm
    rw [Complex.sub_re, hZ, Complex.ofReal_re] at hreal
    have hsum := Backlund755.dirichlet_sum64_re (1 / 2) t (BookZeroS1127b.rsTheta t)
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hsum
    change (w * P).re = _ at hsum
    have hroot (j : Fin 64) : ((j.val : ℝ) + 1) ^ (-(1 / 2) : ℝ) =
        (Real.sqrt ((j.val : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp_rw [hroot] at hsum
    have hsample := sample_sum_error i Finset.univ
    dsimp only at hsample
    rw [← hsum] at hsample
    have hfin := (abs_sub_le _ (w * P).re _).trans (add_le_add hreal hsample)
    have hsumeq : Backlund755.sumError (Hq i : ℝ) =
        ((Backlund755.sumError (Hq i) : ℚ) : ℝ) := by
      simp only [Backlund755.sumError]
      push_cast
      ring
    simpa [t, H, hsumeq] using hfin

  have sign0 : 0 < hardyZ (H 0) := by
    have hsignQ : Backlund755.sumError (Hq 0) + 1 / 100 < sampleValue 0 Finset.univ := by
      decide +kernel
    have hsignR : ((Backlund755.sumError (Hq 0) : ℚ) : ℝ) + 1 / 100 <
        (sampleValue 0 Finset.univ : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hsignQ
      push_cast at h
      exact h
    have herr := abs_le.mp (hardy_sample_error 0)
    linarith [herr.1, hsignR]
  have sign1 : hardyZ (H 1) < 0 := by
    have hsignQ : Backlund755.sumError (Hq 1) + 1 / 100 < -sampleValue 1 Finset.univ := by
      decide +kernel
    have hsignR : ((Backlund755.sumError (Hq 1) : ℚ) : ℝ) + 1 / 100 <
        -(sampleValue 1 Finset.univ : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hsignQ
      push_cast at h
      exact h
    have herr := abs_le.mp (hardy_sample_error 1)
    linarith [herr.2, hsignR]
  have sign2 : 0 < hardyZ (H 2) := by
    have hsignQ : Backlund755.sumError (Hq 2) + 1 / 100 < sampleValue 2 Finset.univ := by
      decide +kernel
    have hsignR : ((Backlund755.sumError (Hq 2) : ℚ) : ℝ) + 1 / 100 <
        (sampleValue 2 Finset.univ : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hsignQ
      push_cast at h
      exact h
    have herr := abs_le.mp (hardy_sample_error 2)
    linarith [herr.1, hsignR]
  have sign3 : hardyZ (H 3) < 0 := by
    have hsignQ : Backlund755.sumError (Hq 3) + 1 / 100 < -sampleValue 3 Finset.univ := by
      decide +kernel
    have hsignR : ((Backlund755.sumError (Hq 3) : ℚ) : ℝ) + 1 / 100 <
        -(sampleValue 3 Finset.univ : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hsignQ
      push_cast at h
      exact h
    have herr := abs_le.mp (hardy_sample_error 3)
    linarith [herr.2, hsignR]
  have sign4 : 0 < hardyZ (H 4) := by
    have hsignQ : Backlund755.sumError (Hq 4) + 1 / 100 < sampleValue 4 Finset.univ := by
      decide +kernel
    have hsignR : ((Backlund755.sumError (Hq 4) : ℚ) : ℝ) + 1 / 100 <
        (sampleValue 4 Finset.univ : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hsignQ
      push_cast at h
      exact h
    have herr := abs_le.mp (hardy_sample_error 4)
    linarith [herr.1, hsignR]
  have h0v : H 0 = 100 := by norm_num [H, Hq]
  have h1v : H 1 = 102.5 := by norm_num [H, Hq]
  have h2v : H 2 = 104.5 := by norm_num [H, Hq]
  have h3v : H 3 = 106.25 := by norm_num [H, Hq]
  have h4v : H 4 = 109 := by norm_num [H, Hq]
  have z29 : ∃ x ∈ Set.Ioo (100 : ℝ) (102.5 : ℝ), hardyZ x = 0 := by
    have hle : (100 : ℝ) ≤ 102.5 := by norm_num
    exact intermediate_value_Ioo' hle continuous_hardyZ.continuousOn (by
      rw [← h0v, ← h1v]
      exact ⟨sign1, sign0⟩)
  have z31 : ∃ x ∈ Set.Ioo (102.5 : ℝ) (104.5 : ℝ), hardyZ x = 0 := by
    have hle : (102.5 : ℝ) ≤ 104.5 := by norm_num
    exact intermediate_value_Ioo hle continuous_hardyZ.continuousOn (by
      rw [← h1v, ← h2v]
      exact ⟨sign1, sign2⟩)
  have z32 : ∃ x ∈ Set.Ioo (104.5 : ℝ) (106.25 : ℝ), hardyZ x = 0 := by
    have hle : (104.5 : ℝ) ≤ 106.25 := by norm_num
    exact intermediate_value_Ioo' hle continuous_hardyZ.continuousOn (by
      rw [← h2v, ← h3v]
      exact ⟨sign3, sign2⟩)
  have z33 : ∃ x ∈ Set.Ioo (106.25 : ℝ) (109 : ℝ), hardyZ x = 0 := by
    have hle : (106.25 : ℝ) ≤ 109 := by norm_num
    exact intermediate_value_Ioo hle continuous_hardyZ.continuousOn (by
      rw [← h3v, ← h4v]
      exact ⟨sign3, sign4⟩)
  obtain ⟨γ₁, hγ₁, hz₁⟩ := z29
  obtain ⟨γ₂, hγ₂, hz₂⟩ := z31
  obtain ⟨γ₃, hγ₃, hz₃⟩ := z32
  obtain ⟨γ₄, hγ₄, hz₄⟩ := z33
  refine ⟨γ₁, γ₂, γ₃, γ₄, hγ₁.1, hγ₁.2, hγ₂.1, hγ₂.2, hγ₃.1, hγ₃.2, hγ₄.1, hγ₄.2, ?_⟩
  intro γ hγ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
  rcases hγ with h | h | h | h
  · rw [h]; exact (hardyZ_eq_zero_iff γ₁).mp hz₁
  · rw [h]; exact (hardyZ_eq_zero_iff γ₂).mp hz₂
  · rw [h]; exact (hardyZ_eq_zero_iff γ₃).mp hz₃
  · rw [h]; exact (hardyZ_eq_zero_iff γ₄).mp hz₄

private theorem exp_decay_lower_m4x9t {γ U c : ℝ}
    (hγ : γ < U) (hU100 : 100 ≤ U)
    (hU20 : 0.1598 * (U - 100) ≤ 20)
    (hc0 : 0 ≤ c)
    (hc : c ≤ (1 - 0.1598 * (U - 100) / 20) ^ 20) :
    c * exp (-0.1598 * 100) ≤ exp (-0.1598 * γ) := by
  have hpow : (1 - 0.1598 * (U - 100) / 20) ^ 20 ≤
      exp (-(0.1598 * (U - 100))) :=
    one_sub_div_pow_le_exp_neg (n := 20) (t := 0.1598 * (U - 100)) hU20
  have hstep : c * exp (-0.1598 * 100) ≤
      (1 - 0.1598 * (U - 100) / 20) ^ 20 * exp (-0.1598 * 100) :=
    mul_le_mul_of_nonneg_right hc (exp_pos _).le
  have hstep2 : (1 - 0.1598 * (U - 100) / 20) ^ 20 * exp (-0.1598 * 100) ≤
      exp (-(0.1598 * (U - 100))) * exp (-0.1598 * 100) :=
    mul_le_mul_of_nonneg_right hpow (exp_pos _).le
  have hrew : exp (-(0.1598 * (U - 100))) * exp (-0.1598 * 100) =
      exp (-0.1598 * U) := by
    rw [← exp_add]
    congr 1
    ring
  have hmono : exp (-0.1598 * U) ≤ exp (-0.1598 * γ) := by
    apply exp_le_exp.mpr
    nlinarith
  exact hstep.trans (hstep2.trans (hrew.trans_le hmono))


private theorem exp_count_refute_four_m4x9t
    (γ₁ γ₂ γ₃ γ₄ : ℝ)
    (h1 : 100 < γ₁) (h1' : γ₁ < 102.5)
    (h2 : 102.5 < γ₂) (h2' : γ₂ < 104.5)
    (h3 : 104.5 < γ₃) (h3' : γ₃ < 106.25)
    (h4 : 106.25 < γ₄) (h4' : γ₄ < 109)
    (hzero : ∀ γ ∈ ({γ₁, γ₂, γ₃, γ₄} : Set ℝ),
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0)
    (hleaf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 100 ≤ T),
        Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => exp (-0.1598 * |ρ.val.im|)) ∧
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, exp (-0.1598 * |ρ.val.im|)) ≤
          expTailIntegral q T) : False := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hL : DirichletCharacter.LFunction χ = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hT : (100 : ℝ) ≤ 100 := le_rfl
  obtain ⟨hs, hle⟩ := hleaf 1 χ 100 hT
  have hbound := exp_integral_bound 1 100 hT
  have hlog : log (((1 : ℕ) : ℝ) * 100 / (2 * π)) < 3 := by
    have hpi1 := Real.pi_gt_d2
    have hπ : 0 < π := Real.pi_pos
    rw [Nat.cast_one, one_mul]
    have hx : 0 < 100 / (2 * π) := by positivity
    rw [Real.log_lt_iff_lt_exp hx]
    have he : (2.7 : ℝ) ^ 3 < exp 3 := by
      have h := Real.exp_one_gt_d9
      have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hq : 100 / (2 * π) < 16.2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  let g : Fin 4 → ℝ := ![γ₁, γ₂, γ₃, γ₄]
  have hgmono : StrictMono g := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    fin_cases i <;> simp [g] <;> linarith
  have hgpos : ∀ k, 100 < g k := by
    intro k; fin_cases k <;> simp [g] <;> linarith
  have hgz : ∀ k, riemannZeta ((1 / 2 : ℂ) + (g k : ℂ) * Complex.I) = 0 := by
    intro k; fin_cases k <;> simp only [g] <;> apply hzero <;> simp
  let f : Fin 4 × Bool → ℂ := fun p =>
    (1 / 2 : ℂ) + ((if p.2 then g p.1 else -g p.1 : ℝ) : ℂ) * Complex.I
  have him : ∀ p, (f p).im = (if p.2 then g p.1 else -g p.1) := by
    intro p; simp [f]
  have hre : ∀ p, (f p).re = 1 / 2 := by
    intro p; simp [f]
  have habsim : ∀ p, |(f p).im| = g p.1 := by
    intro p
    have hp := hgpos p.1
    rw [him]; split_ifs
    · exact abs_of_pos (by linarith)
    · rw [abs_neg]; exact abs_of_pos (by linarith)
  have hfz : ∀ p, riemannZeta (f p) = 0 := by
    rintro ⟨k, b⟩
    cases b
    · have hc : f (k, false) = (starRingEnd ℂ) ((1 / 2 : ℂ) + (g k : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [f]
      rw [hc, riemannZeta_conj, hgz k, map_zero]
    · have hc : f (k, true) = (1 / 2 : ℂ) + (g k : ℂ) * Complex.I := by
        simp [f]
      rw [hc, hgz k]
  have hmem : ∀ p, DirichletCharacter.LFunction χ (f p) = 0 ∧ 0 < (f p).re ∧ (f p).re < 1 ∧
      (100 : ℝ) < |(f p).im| := by
    intro p
    refine ⟨by rw [hL]; exact hfz p, by rw [hre]; norm_num, by rw [hre]; norm_num, ?_⟩
    rw [habsim]; exact hgpos p.1
  let F : Fin 4 × Bool → {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ (100 : ℝ) < |ρ.im|} := fun p => ⟨f p, hmem p⟩
  have hFinj : Function.Injective F := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    have h := congrArg (fun x => x.val.im) hab
    simp only [F] at h
    rw [him, him] at h
    have ha := hgpos a
    have hc := hgpos c
    cases b <;> cases d <;> simp at h
    · exact Prod.ext (hgmono.injective h) rfl
    · linarith
    · linarith
    · exact Prod.ext (hgmono.injective h) rfl
  have hsle := hs.sum_le_tsum (Finset.univ.map ⟨F, hFinj⟩) (fun ρ _ => (Real.exp_pos _).le)
  rw [Finset.sum_map] at hsle
  simp only [Function.Embedding.coeFn_mk, F, habsim] at hsle
  rw [Fintype.sum_prod_type] at hsle
  simp only [Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Finset.sum_singleton, Fin.sum_univ_four] at hsle
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hsle
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hsle
  have e1 := exp_decay_lower_m4x9t (γ := γ₁) (U := 102.5) (c := 0.66)
    h1' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 := exp_decay_lower_m4x9t (γ := γ₂) (U := 104.5) (c := 0.48)
    h2' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 := exp_decay_lower_m4x9t (γ := γ₃) (U := 106.25) (c := 0.35)
    h3' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 := exp_decay_lower_m4x9t (γ := γ₄) (U := 109) (c := 0.22)
    h4' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE : 0 < exp (-0.1598 * (100 : ℝ)) := Real.exp_pos _
  have hub : 1.0242 * log (((1 : ℕ) : ℝ) * 100 / (2 * π)) * exp (-0.1598 * (100 : ℝ)) ≤
      1.0242 * 3 * exp (-0.1598 * (100 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog.le (by norm_num : (0 : ℝ) ≤ 1.0242)
    exact mul_le_mul_of_nonneg_right this hE.le
  push_cast at hbound hub hle
  linarith


theorem not_exp_count_le_integral :
    ¬ (type_of% @exp_count_le_integral) := by
  intro hleaf
  obtain ⟨γ₁, γ₂, γ₃, γ₄, h1, h1', h2, h2', h3, h3', h4, h4', hzero⟩ :=
    four_zeros_above_hundred_m4x9t
  exact exp_count_refute_four_m4x9t γ₁ γ₂ γ₃ γ₄ h1 h1' h2 h2' h3 h3' h4 h4' hzero hleaf

end LeanLab.HelfgottMajor.Decomp269c

#print axioms LeanLab.HelfgottMajor.Decomp269c.not_exp_count_le_integral
