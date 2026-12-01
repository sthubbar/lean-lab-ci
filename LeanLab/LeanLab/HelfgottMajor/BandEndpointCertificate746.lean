import LeanLab.HelfgottMajor.ThetaStirling746
import LeanLab.HelfgottMajor.HardyEMMain746
import LeanLab.HelfgottMajor.BandEndpoint746

/-!
A kernel checked witness for the first tall band at conductor one.
The nine heights bracket the first eight positive ordinates tabulated in Edwards chapter 6 page 96.
Euler Maclaurin and the explicit theta remainder reduce the sign tests to rational sums.
The decimal entries are rational approximants. Every enclosure and every sign is checked in Lean.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.HardySample746
open Real

/-! Exponential enclosures for the logarithm table. -/

private def expPoly (x : ℚ) : ℚ :=
  ∑ n ∈ Finset.range 12, (x / 4) ^ n / (n.factorial : ℚ)

private def expLower (x : ℚ) : ℚ := expPoly x ^ 4
private def expUpper (x : ℚ) : ℚ := (expPoly x + 1 / 100000000) ^ 4

private theorem exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
  let y : ℝ := (x : ℝ) / 4
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    have hx' : (x : ℝ) ≤ 4 := by exact_mod_cast hx4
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
  have hpow : Real.exp (x : ℝ) = Real.exp y ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hpoly0 : 0 ≤ (expPoly x : ℝ) := by
    rw [hpoly]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  constructor
  · simpa [expLower, hpow] using pow_le_pow_left₀ hpoly0 hlow 4
  · simpa [expUpper, hpow, Rat.cast_add, Rat.cast_div] using
      pow_le_pow_left₀ (Real.exp_pos y).le hup 4

private theorem log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
    (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 4)
    (hleft : (expUpper (guess - error) : ℝ) ≤ x)
    (hright : x ≤ (expLower (guess + error) : ℝ)) :
    |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
  have h₁ : (guess - error : ℚ) ≤ 4 := by linarith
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

/-! Rational data and their checked errors. -/

private abbrev piGuess : ℚ := 3.14159265
private abbrev sampleError : ℚ := 1 / 1000000

private def height : Fin 9 → ℕ :=
  ![14, 18, 23, 28, 31, 35, 39, 42,
    45]

private def logIndex : Fin 49 → ℚ :=
  ![0.0000000, 0.6931472, 1.0986123, 1.3862944, 1.6094379, 1.7917595, 1.9459101, 2.0794415,
    2.1972246, 2.3025851, 2.3978953, 2.4849066, 2.5649494, 2.6390573, 2.7080502, 2.7725887,
    2.8332133, 2.8903718, 2.9444390, 2.9957323, 3.0445224, 3.0910425, 3.1354942, 3.1780538,
    3.2188758, 3.2580965, 3.2958369, 3.3322045, 3.3672958, 3.4011974, 3.4339872, 3.4657359,
    3.4965076, 3.5263605, 3.5553481, 3.5835189, 3.6109179, 3.6375862, 3.6635616, 3.6888795,
    3.7135721, 3.7376696, 3.7612001, 3.7841896, 3.8066625, 3.8286414, 3.8501476, 3.8712010,
    3.8918203]

private def logRatio : Fin 9 → ℚ :=
  ![0.8011803, 1.0524947, 1.2976171, 1.4943274, 1.5961101, 1.7174710, 1.8256846, 1.8997926,
    1.9687854]

private def invRoot : Fin 49 → ℚ :=
  ![1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
    0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
    0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
    0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
    0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
    0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337,
    0.142857]

private theorem height_bounds (i : Fin 9) : (14 : ℝ) ≤ (height i : ℝ) ∧ (height i : ℝ) ≤ 45 := by
  fin_cases i <;> norm_num [height]

private theorem pi_enclosure : (piGuess : ℝ) ≤ Real.pi ∧ Real.pi ≤ ((piGuess + 1 / 100000000 : ℚ) : ℝ) := by
  constructor
  · norm_num [piGuess]
    linarith [Real.pi_gt_d20]
  · norm_num [piGuess]
    linarith [Real.pi_lt_d20]

private theorem log_index_enclosure (j : Fin 49) :
    |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ (sampleError : ℝ) := by
  by_cases h0 : j = 0
  · subst j
    norm_num [logIndex, sampleError]
  have hc : ∀ j : Fin 49, j ≠ 0 →
      0 ≤ logIndex j - sampleError ∧ logIndex j + sampleError ≤ 4 ∧
      expUpper (logIndex j - sampleError) ≤ (j.val : ℚ) + 1 ∧
      (j.val : ℚ) + 1 ≤ expLower (logIndex j + sampleError) := by decide +kernel
  obtain ⟨ha, hb, hl, hr⟩ := hc j h0
  exact log_enclosure _ (by positivity) _ _ (by norm_num [sampleError]) ha hb
    (by exact_mod_cast hl) (by exact_mod_cast hr)

private theorem log_ratio_enclosure (i : Fin 9) :
    |Real.log ((height i : ℝ) / (2 * Real.pi)) - (logRatio i : ℝ)| ≤ (sampleError : ℝ) := by
  have hc : ∀ i : Fin 9,
      0 ≤ logRatio i - sampleError ∧ logRatio i + sampleError ≤ 4 ∧
      expUpper (logRatio i - sampleError) ≤ (height i : ℚ) / (2 * (piGuess + 1 / 100000000)) ∧
      (height i : ℚ) / (2 * piGuess) ≤ expLower (logRatio i + sampleError) := by decide +kernel
  obtain ⟨ha, hb, hl, hr⟩ := hc i
  have hp0 : (0 : ℝ) < (piGuess : ℝ) := by norm_num [piGuess]
  have hlo : (((height i : ℚ) / (2 * (piGuess + 1 / 100000000)) : ℚ) : ℝ) ≤
      (height i : ℝ) / (2 * Real.pi) := by
    push_cast
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hh := pi_enclosure.2
    push_cast at hh
    linarith
  have hhi : (height i : ℝ) / (2 * Real.pi) ≤ (((height i : ℚ) / (2 * piGuess) : ℚ) : ℝ) := by
    push_cast
    have hp := pi_enclosure.1
    norm_num [piGuess] at hp
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact log_enclosure _ (by have hd := (height_bounds i).1; positivity) _ _
    (by norm_num [sampleError]) ha hb
    ((by exact_mod_cast hl : (expUpper (logRatio i - sampleError) : ℝ) ≤ _) |>.trans hlo)
    (hhi.trans (by exact_mod_cast hr))

private theorem inv_root_enclosure (j : Fin 49) :
    |(Real.sqrt ((j.val : ℝ) + 1))⁻¹ - (invRoot j : ℝ)| ≤ (sampleError : ℝ) ∧
    0 ≤ (invRoot j : ℝ) ∧ (invRoot j : ℝ) ≤ 1 := by
  have hc : ∀ j : Fin 49,
      0 ≤ invRoot j ∧ invRoot j ≤ 1 ∧ invRoot j ^ 2 * ((j.val : ℚ) + 1) ≤ 1 ∧
      1 ≤ (invRoot j + sampleError) ^ 2 * ((j.val : ℚ) + 1) := by decide +kernel
  obtain ⟨h0, h1, hsqlo, hsqhi⟩ := hc j
  let a : ℝ := invRoot j
  let d : ℝ := Real.sqrt ((j.val : ℝ) + 1)
  have hdp : 0 < d := Real.sqrt_pos.2 (by positivity)
  have ha : 0 ≤ a := by dsimp only [a]; exact_mod_cast h0
  have ha1 : a ≤ 1 := by dsimp only [a]; exact_mod_cast h1
  have hd : d ^ 2 = (j.val : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have he : (0 : ℝ) ≤ (sampleError : ℝ) := by positivity
  have hl : a * d ≤ 1 := by
    have hh : (a * d) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [mul_pow, hd, one_pow]
      dsimp only [a]
      exact_mod_cast hsqlo
    have h := sq_le_sq.mp hh
    rwa [abs_of_nonneg (mul_nonneg ha hdp.le), abs_one] at h
  have hu : (1 : ℝ) ≤ (a + (sampleError : ℝ)) * d := by
    have hh : (1 : ℝ) ^ 2 ≤ ((a + (sampleError : ℝ)) * d) ^ 2 := by
      rw [mul_pow, hd, one_pow]
      dsimp only [a]
      exact_mod_cast hsqhi
    have h := sq_le_sq.mp hh
    rwa [abs_one, abs_of_nonneg (mul_nonneg (add_nonneg ha he) hdp.le)] at h
  have h₁ : a ≤ 1 / d := (le_div_iff₀ hdp).mpr hl
  have h₂ : 1 / d ≤ a + (sampleError : ℝ) := (div_le_iff₀ hdp).mpr hu
  refine ⟨?_, ha, ha1⟩
  change |d⁻¹ - a| ≤ _
  rw [← one_div, abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

/-! Phase error after reduction by a whole number of turns. -/

private def thetaGuess (i : Fin 9) : ℚ :=
  (height i : ℚ) / 2 * logRatio i - (height i : ℚ) / 2 - piGuess / 8 +
    1 / (48 * (height i : ℚ))

private def turn (i : Fin 9) (j : Fin 49) : ℤ :=
  ⌊(thetaGuess i - (height i : ℚ) * logIndex j) / (2 * piGuess) + 1 / 2⌋

private def angleGuess (i : Fin 9) (j : Fin 49) : ℚ :=
  thetaGuess i - (height i : ℚ) * logIndex j - (turn i j : ℚ) * (2 * piGuess)

private theorem pi_error : |Real.pi - (piGuess : ℝ)| ≤ 1 / 100000000 := by
  rw [abs_of_nonneg (sub_nonneg.mpr pi_enclosure.1)]
  have hp := pi_enclosure.2
  push_cast at hp
  linarith

private theorem theta_enclosure (i : Fin 9) :
    |BookZeroS1127b.rsTheta (height i) - (thetaGuess i : ℝ)| ≤ 3 / 100000 := by
  let t : ℝ := height i
  let m : ℝ := t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)
  have ht14 : 14 ≤ t := (height_bounds i).1
  have ht45 : t ≤ 45 := (height_bounds i).2
  have ht0 : 0 < t := by linarith
  have hs : |BookZeroS1127b.rsTheta t - m| ≤ 0.002 / t ^ 3 := by
    dsimp only [m]
    rw [sub_add_eq_sub_sub]
    exact BookZeroS1127b.theta_stirling_wired ht14
  have hb : 0.002 / t ^ 3 ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (pow_pos ht0 3)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14) ht14 3
    norm_num at hp
    linarith
  have hm : m - (thetaGuess i : ℝ) =
      t / 2 * (Real.log (t / (2 * Real.pi)) - (logRatio i : ℝ)) -
      (Real.pi - (piGuess : ℝ)) / 8 := by
    dsimp [m, thetaGuess, t]
    push_cast
    ring
  have hl : |Real.log (t / (2 * Real.pi)) - (logRatio i : ℝ)| ≤ 1 / 1000000 := by
    simpa [sampleError] using log_ratio_enclosure i
  have hmb : |m - (thetaGuess i : ℝ)| ≤ 45 / 2000000 + 1 / 800000000 := by
    rw [hm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 := mul_le_mul (show t / 2 ≤ 45 / 2 by linarith) hl (abs_nonneg _) (by norm_num)
    have h2 := div_le_div_of_nonneg_right pi_error (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  change |BookZeroS1127b.rsTheta t - (thetaGuess i : ℝ)| ≤ _
  calc
    _ ≤ |BookZeroS1127b.rsTheta t - m| + |m - (thetaGuess i : ℝ)| := abs_sub_le _ _ _
    _ ≤ 1 / 1000000 + (45 / 2000000 + 1 / 800000000) := add_le_add (hs.trans hb) hmb
    _ ≤ _ := by norm_num

private theorem trig_sample_enclosure (i : Fin 9) (j : Fin 49) :
    let a := BookZeroS1127b.rsTheta (height i) - (height i : ℝ) * Real.log ((j.val : ℝ) + 1)
    |Real.cos a - (cosPoly (angleGuess i j) : ℝ)| ≤ 1 / 4000 ∧
      |Real.sin a - (sinPoly (angleGuess i j) : ℝ)| ≤ 1 / 4000 := by
  let t : ℝ := height i
  let a := BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1)
  let b := a - (turn i j : ℝ) * (2 * Real.pi)
  let c : ℝ := angleGuess i j
  have hc : ∀ i : Fin 9, ∀ j : Fin 49, |turn i j| ≤ 40 ∧ |angleGuess i j| ≤ 16 / 5 := by
    decide +kernel
  obtain ⟨hk, hx⟩ := hc i j
  have hk' : |(turn i j : ℝ)| ≤ 40 := by exact_mod_cast hk
  have ht0 : 0 ≤ t := by positivity
  have ht45 : t ≤ 45 := (height_bounds i).2
  have hl : |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ 1 / 1000000 := by
    simpa [sampleError] using log_index_enclosure j
  have he1 : |t * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ))| ≤ 45 / 1000000 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have h := mul_le_mul ht45 hl (abs_nonneg _) (by norm_num)
    linarith
  have he2 : |(turn i j : ℝ) * (2 * (Real.pi - (piGuess : ℝ)))| ≤ 80 / 100000000 := by
    rw [abs_mul, abs_mul, abs_two]
    have h := mul_le_mul hk' (mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by norm_num)
    linarith
  have hrep : b - c = (BookZeroS1127b.rsTheta t - (thetaGuess i : ℝ)) -
      t * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) -
      (turn i j : ℝ) * (2 * (Real.pi - (piGuess : ℝ))) := by
    dsimp [b, c, a, angleGuess, t]
    push_cast
    ring
  have hab : |b - c| ≤ 1 / 8000 := by
    rw [hrep]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith [theta_enclosure i, he1, he2]
  change |Real.cos a - (cosPoly (angleGuess i j) : ℝ)| ≤ 1 / 4000 ∧
    |Real.sin a - (sinPoly (angleGuess i j) : ℝ)| ≤ 1 / 4000
  have hcos : Real.cos b = Real.cos a := Real.cos_sub_int_mul_two_pi _ _
  have hsin : Real.sin b = Real.sin a := Real.sin_sub_int_mul_two_pi _ _
  obtain ⟨hC, hS⟩ := trig_enclosure _ hx
  constructor
  · rw [← hcos]
    exact (abs_sub_le _ (Real.cos c) _).trans
      ((add_le_add ((Real.abs_cos_sub_cos_le b c).trans hab) hC).trans (by norm_num))
  · rw [← hsin]
    exact (abs_sub_le _ (Real.sin c) _).trans
      ((add_le_add ((Real.abs_sin_sub_sin_le b c).trans hab) hS).trans (by norm_num))

/-! Error propagation into the signed Euler Maclaurin sums. -/

private def tailRe (i : Fin 9) : ℚ :=
  -(7 / 2) / (1 / 4 + (height i : ℚ) ^ 2) + 1 / 14 + 1 / 8232

private def tailIm (i : Fin 9) : ℚ :=
  -7 * (height i : ℚ) / (1 / 4 + (height i : ℚ) ^ 2) + (height i : ℚ) / 4116

private def approxValue (i : Fin 9) : ℚ :=
  (∑ j : Fin 48, invRoot j.castSucc * cosPoly (angleGuess i j.castSucc)) +
    tailRe i * cosPoly (angleGuess i (Fin.last 48)) -
    tailIm i * sinPoly (angleGuess i (Fin.last 48))

private def remainder (i : Fin 9) : ℚ :=
  ((height i : ℚ) + 1 / 2) * ((height i : ℚ) + 3 / 2) / 6174

private theorem bracket_value (i : Fin 9) :
    |hardyZ (height i) - (approxValue i : ℝ)| ≤ (remainder i : ℝ) + 1 / 40 := by
  let t : ℝ := height i
  let phase (x : ℝ) := BookZeroS1127b.rsTheta t - t * Real.log x
  let term (j : Fin 48) : ℝ := (Real.sqrt ((j.val : ℝ) + 1))⁻¹ * Real.cos (phase ((j.val : ℝ) + 1))
  let newTerm (j : Fin 48) : ℝ := (invRoot j.castSucc : ℝ) * (cosPoly (angleGuess i j.castSucc) : ℝ)
  let qcos := (cosPoly (angleGuess i (Fin.last 48)) : ℝ)
  let qsin := (sinPoly (angleGuess i (Fin.last 48)) : ℝ)
  let main : ℝ := (∑ j, term j) + (tailRe i : ℝ) * Real.cos (phase 49) - (tailIm i : ℝ) * Real.sin (phase 49)
  have hEM : |hardyZ t - main| ≤ (remainder i : ℝ) := by
    have h := BookZeroS1127b.hardyZ_EM49_trig_error t (by positivity)
    have hconvert : (∑ j : Fin 48, term j) = ∑ j ∈ Finset.range 48,
        (Real.sqrt ((j : ℝ) + 1))⁻¹ * Real.cos (phase ((j : ℝ) + 1)) :=
      Fin.sum_univ_eq_sum_range
        (fun j : ℕ => (Real.sqrt ((j : ℝ) + 1))⁻¹ * Real.cos (phase ((j : ℝ) + 1))) 48
    dsimp only [main]
    rw [hconvert]
    simpa [phase, tailRe, tailIm, remainder, t] using h
  have hterm (j : Fin 48) : |term j - newTerm j| ≤ 1 / 3000 := by
    let x : ℝ := (j.val : ℝ) + 1
    let w := (Real.sqrt x)⁻¹
    let wq : ℝ := invRoot j.castSucc
    let f := Real.cos (phase x)
    let fq : ℝ := cosPoly (angleGuess i j.castSucc)
    have hw : |w - wq| ≤ (sampleError : ℝ) ∧ 0 ≤ wq ∧ wq ≤ 1 :=
      inv_root_enclosure j.castSucc
    have hf : |f - fq| ≤ 1 / 4000 := (trig_sample_enclosure i j.castSucc).1
    have hf1 : |f| ≤ 1 := Real.abs_cos_le_one _
    change |w * f - wq * fq| ≤ _
    rw [show w * f - wq * fq = (w - wq) * f + wq * (f - fq) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw.2.1]
    have h₁ := mul_le_mul hw.1 hf1 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ (sampleError : ℝ))
    have h₂ := mul_le_mul hw.2.2 hf (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num [sampleError] at h₁ h₂
    linarith
  have hsum : |(∑ j, term j) - ∑ j, newTerm j| ≤ 48 / 3000 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin 48, (1 / 3000 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = _ := by norm_num
  have htail : |(tailRe i : ℝ) * (Real.cos (phase 49) - qcos) -
      (tailIm i : ℝ) * (Real.sin (phase 49) - qsin)| ≤ 1 / 4000 := by
    have hlast : ((Fin.last 48).val : ℝ) + 1 = 49 := by norm_num [Fin.last]
    have h₁ : |Real.cos (phase 49) - qcos| ≤ 1 / 4000 := by
      simpa only [hlast] using (trig_sample_enclosure i (Fin.last 48)).1
    have h₂ : |Real.sin (phase 49) - qsin| ≤ 1 / 4000 := by
      simpa only [hlast] using (trig_sample_enclosure i (Fin.last 48)).2
    have hc : ∀ i : Fin 9, |tailRe i| + |tailIm i| ≤ 1 := by decide +kernel
    have hsize : |(tailRe i : ℝ)| + |(tailIm i : ℝ)| ≤ 1 := by
      have h : (((|tailRe i| + |tailIm i| : ℚ) : ℝ)) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hc i
      simpa using h
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |(tailRe i : ℝ)| * (1 / 4000) + |(tailIm i : ℝ)| * (1 / 4000) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      _ = (|(tailRe i : ℝ)| + |(tailIm i : ℝ)|) * (1 / 4000) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsize (by norm_num : (0 : ℝ) ≤ 1 / 4000)
  have hd : main - (approxValue i : ℝ) =
      ((∑ j, term j) - ∑ j, newTerm j) +
        ((tailRe i : ℝ) * (Real.cos (phase 49) - qcos) - (tailIm i : ℝ) * (Real.sin (phase 49) - qsin)) := by
    dsimp only [main, approxValue, newTerm, qcos, qsin]
    push_cast
    ring
  have he : |main - (approxValue i : ℝ)| ≤ 1 / 40 := by
    rw [hd]
    refine (abs_add_le _ _).trans ((add_le_add hsum htail).trans ?_)
    norm_num
  exact (abs_sub_le _ main _).trans (add_le_add hEM he)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem signed_samples (i : Fin 9) :
    if i.val % 2 = 0 then hardyZ (height i) < 0 else 0 < hardyZ (height i) := by
  have hc : ∀ i : Fin 9,
      (if i.val % 2 = 0 then -approxValue i else approxValue i) > remainder i + 1 / 40 := by
    decide +kernel
  have hb := abs_le.mp (bracket_value i)
  have h := hc i
  by_cases hi : i.val % 2 = 0
  · simp only [hi, ite_true] at h ⊢
    have h' : (((remainder i + 1 / 40 : ℚ) : ℝ)) < (((-approxValue i : ℚ) : ℝ)) := by
      exact_mod_cast h
    push_cast at h'
    linarith [hb.2]
  · simp only [hi, ite_false] at h ⊢
    have h' : (((remainder i + 1 / 40 : ℚ) : ℝ)) < (approxValue i : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [hb.1]

/-- The eight certified positive critical ordinates strictly exceed fourteen. -/
theorem critical_ordinates_witness_above_fourteen :
    ∃ γ : Fin 8 ↪ ℝ, (∀ k, 14 < γ k) ∧ (∀ k, γ k ≤ 46) ∧
      ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0 := by
  let heights (i : Fin 9) : ℝ := height i
  have hmono : ∀ i j : Fin 9, i < j → height i < height j := by decide +kernel
  have hfirst : heights 0 = 14 := by norm_num [heights, height]
  rw [← hfirst]
  refine Decomp388a.eight_critical_ordinates_above_first_sample heights ?_ ?_ ?_
  · intro i j hij
    change (height i : ℝ) < (height j : ℝ)
    exact_mod_cast hmono i j hij
  · norm_num [heights, height, Fin.last]
  · intro i
    have h₁ := signed_samples i.castSucc
    have h₂ := signed_samples i.succ
    change (if i.val % 2 = 0 then hardyZ (heights i.castSucc) < 0 else 0 < hardyZ (heights i.castSucc)) at h₁
    change (if (i.val + 1) % 2 = 0 then hardyZ (heights i.succ) < 0 else 0 < hardyZ (heights i.succ)) at h₂
    by_cases hi : i.val % 2 = 0
    · have hj : ¬ (i.val + 1) % 2 = 0 := by omega
      exact mul_neg_of_neg_of_pos (by simpa [hi] using h₁)
        (by simpa [hj] using h₂)
    · have hj : (i.val + 1) % 2 = 0 := by omega
      exact mul_neg_of_pos_of_neg (by simpa [hi] using h₁)
        (by simpa [hj] using h₂)

/-- The nine certified Hardy signs give eight distinct positive critical ordinates. -/
theorem critical_ordinates_witness :
    ∃ γ : Fin 8 ↪ ℝ, (∀ k, 0 < γ k) ∧ (∀ k, γ k ≤ 46) ∧
      ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0 := by
  obtain ⟨γ, hlo, hhi, hzero⟩ := critical_ordinates_witness_above_fourteen
  exact ⟨γ, fun i => (by norm_num : (0 : ℝ) < 14).trans (hlo i), hhi, hzero⟩

/-- The certified critical line zeros and their conjugates give sixteen counted points. -/
theorem band_endpoint_critical_zero_set :
    ∃ Z : Finset ℂ, Z.card = 16 ∧ ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧
      1 ≤ Decomp388a.zeroWeight (1 : DirichletCharacter ℂ 1)
        (2 * Real.pi * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)) ρ := by
  obtain ⟨γ, hpos, hbound, hzero⟩ := critical_ordinates_witness
  exact Decomp388a.band_endpoint_critical_set_of_zeta_zeros γ hpos hbound hzero

/-- The conductor one count at the tall band endpoint is at least sixteen.
The proof certifies eight disjoint sign changes using the Euler Maclaurin method of
Edwards chapter 6 page 96. The count follows the convention of Helfgott display 4.26. -/
theorem band_endpoint_count_ge_sixteen :
    16 ≤ Decomp388a.zeroCount (1 : DirichletCharacter ℂ 1)
      (2 * Real.pi * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)) := by
  obtain ⟨γ, hpos, hbound, hzero⟩ := critical_ordinates_witness
  exact Decomp388a.band_endpoint_count_ge_sixteen_of_zeta_zeros γ hpos hbound hzero

/-- The primitive conductor one character refutes the sealed upper bound of thirteen. -/
theorem not_leaf_band_zero_count_at_top_verified :
    ¬ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → q ≤ 23 →
      Decomp388a.zeroCount χ (2 * Real.pi * Real.exp 1 * Real.exp 1 / (q : ℝ)) ≤ 13) := by
  intro h
  have hu := h 1 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one (by decide)
  have hl := band_endpoint_count_ge_sixteen
  linarith

/-! A uniform cosine enclosure for the horizontal counting segment. -/

private def horizontalTurn (j : Fin 48) : ℤ :=
  ⌊(93 / 2 : ℚ) * logIndex j.castSucc / (2 * piGuess) + 1 / 2⌋

private def horizontalAngle (j : Fin 48) : ℚ :=
  (93 / 2 : ℚ) * logIndex j.castSucc - (horizontalTurn j : ℚ) * (2 * piGuess)

/-- A rational lower endpoint for the cosine coefficient in the Dirichlet sum at height 93 over 2. -/
def horizontalCosLower (j : Fin 48) : ℚ := cosPoly (horizontalAngle j) - 1 / 10000

/-- The rational lower endpoint is valid for each term of the cutoff 49 Dirichlet sum. -/
theorem horizontal_cos_lower (j : Fin 48) :
    (horizontalCosLower j : ℝ) ≤ Real.cos ((93 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
  let a := (93 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)
  let b := a - (horizontalTurn j : ℝ) * (2 * Real.pi)
  let c : ℝ := horizontalAngle j
  have hc : ∀ j : Fin 48, |horizontalTurn j| ≤ 30 ∧ |horizontalAngle j| ≤ 16 / 5 := by
    decide +kernel
  obtain ⟨hk, hx⟩ := hc j
  have hk' : |(horizontalTurn j : ℝ)| ≤ 30 := by exact_mod_cast hk
  have hl : |Real.log ((j.val : ℝ) + 1) - (logIndex j.castSucc : ℝ)| ≤ 1 / 1000000 := by
    simpa [sampleError] using log_index_enclosure j.castSucc
  have he1 : |(93 / 2 : ℝ) * (Real.log ((j.val : ℝ) + 1) - (logIndex j.castSucc : ℝ))| ≤
      93 / 2000000 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 93 / 2)]
    linarith [mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 93 / 2)]
  have he2 : |(horizontalTurn j : ℝ) * (2 * (Real.pi - (piGuess : ℝ)))| ≤ 60 / 100000000 := by
    rw [abs_mul, abs_mul, abs_two]
    have h := mul_le_mul hk' (mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by norm_num)
    linarith
  have hrep : b - c = (93 / 2 : ℝ) * (Real.log ((j.val : ℝ) + 1) - (logIndex j.castSucc : ℝ)) -
      (horizontalTurn j : ℝ) * (2 * (Real.pi - (piGuess : ℝ))) := by
    dsimp [b, c, a, horizontalAngle]
    push_cast
    ring
  have hab : |b - c| ≤ 1 / 20000 := by
    rw [hrep]
    exact (abs_sub _ _).trans ((add_le_add he1 he2).trans (by norm_num))
  have hcos : Real.cos b = Real.cos a := Real.cos_sub_int_mul_two_pi _ _
  have hvalue : |Real.cos a - (cosPoly (horizontalAngle j) : ℝ)| ≤ 1 / 10000 := by
    rw [← hcos]
    exact (abs_sub_le _ (Real.cos c) _).trans
      ((add_le_add ((Real.abs_cos_sub_cos_le b c).trans hab) (trig_enclosure _ hx).1).trans (by norm_num))
  change (horizontalCosLower j : ℝ) ≤ Real.cos a
  simp only [horizontalCosLower, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  linarith [(abs_le.mp hvalue).1]

#print axioms exp_enclosure
#print axioms log_enclosure
#print axioms trig_enclosure
#print axioms height_bounds
#print axioms pi_enclosure
#print axioms log_index_enclosure
#print axioms log_ratio_enclosure
#print axioms inv_root_enclosure
#print axioms pi_error
#print axioms theta_enclosure
#print axioms trig_sample_enclosure
#print axioms bracket_value
#print axioms signed_samples
#print axioms critical_ordinates_witness

end LeanLab.HelfgottMajor.HardySample746
