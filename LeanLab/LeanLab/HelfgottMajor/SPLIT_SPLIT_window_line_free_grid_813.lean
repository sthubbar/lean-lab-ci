import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
import LeanLab.HelfgottMajor.DirichletPowerCertificate748
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite checks for the conductor 3, 4 and 5 windows

The segment comes from the lab reduction for Helfgott section 4.6 page 56.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Window813

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab mesh reduction.
A mesh point belongs to the upper window exactly when its integer product is at most 85. -/
theorem grid_index_iff {q : ℕ} (hq : 0 < q) (k : ℕ) :
    1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / q ↔ q * (5 + k) ≤ 85 := by
  have hlo : (85 : ℝ) ≤ 10 * Real.pi * Real.exp 1 := by
    nlinarith only [mul_le_mul Real.pi_gt_d2.le Real.exp_one_gt_d9.le
      (by norm_num : 0 ≤ (2.7182818283 : ℝ)) Real.pi_pos.le]
  have hhi : 10 * Real.pi * Real.exp 1 < 86 := by
    nlinarith only [mul_le_mul Real.pi_lt_d4.le Real.exp_one_lt_d9.le
      (Real.exp_pos 1).le (by norm_num : 0 ≤ (3.1416 : ℝ))]
  rw [le_div_iff₀ (by exact_mod_cast hq : 0 < (q : ℝ))]
  constructor
  · intro h
    have : (q : ℝ) * (5 + k) < 86 := by linarith
    have hn : q * (5 + k) < 86 := by exact_mod_cast this
    omega
  · intro h
    have : (q : ℝ) * (5 + k) ≤ 85 := by exact_mod_cast h
    linarith

open Complex

/-- The finite Euler Maclaurin expression from the lab proof of the window bounds.
Each residue class uses 81 terms and its two Bernoulli corrections. -/
noncomputable def emApprox {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
    ((∑ n ∈ Finset.range 81, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
      ((81 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) +
      ((81 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
      s * ((81 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab approximation.
On the enlarged window the omitted Euler Maclaurin tail has norm at most
24 times 81 to the power minus the real part minus one. -/
theorem em_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q ≤ 5) {s : ℂ} (hs : 1 / 4 ≤ s.re) (h1 : s ≠ 1)
    (hz : ‖s‖ ≤ 8) (hz' : ‖s + 1‖ ≤ 8) :
    ‖DirichletCharacter.LFunction χ s - emApprox χ s‖ ≤
      24 * (81 : ℝ) ^ (-s.re - 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  have hq5 : (q : ℝ) ≤ 5 := by exact_mod_cast hq
  have hexp : -s.re - 1 ≤ 0 := by linarith
  have hpow : (q : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hx : 0 ≤ (81 : ℝ) ^ (-s.re - 1) := by positivity
  have hsum : (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((81 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) ≤
      5 * (81 : ℝ) ^ (-s.re - 1) := by
    calc
      _ ≤ ∑ _a ∈ Finset.Icc 1 q, (81 : ℝ) ^ (-s.re - 1) := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          _ ≤ 1 * ((81 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
          _ ≤ _ := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) (le_add_of_nonneg_right (by positivity)) hexp
      _ = (q : ℝ) * (81 : ℝ) ^ (-s.re - 1) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq5 hx
  have h := Feed1127LowZeroEMHalf.LFunction_EM2_bound χ (by linarith) h1 81
  change ‖DirichletCharacter.LFunction χ s - emApprox χ s‖ ≤ _ at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < s.re + 1)).mpr ?_)
  calc
    _ ≤ (8 * 8 / 12 : ℝ) * 1 * (5 * (81 : ℝ) ^ (-s.re - 1)) := by
      push_cast
      gcongr
    _ ≤ _ := by nlinarith only [hx, mul_nonneg hx (show 0 ≤ s.re - 1 / 4 by linarith)]

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab derivative reduction.
The finite approximation is complex differentiable above the real axis. -/
theorem emApprox_differentiableAt {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hi : 0 < s.im) :
    DifferentiableAt ℂ (emApprox χ) s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hi
  have h1 : s ≠ 1 := by intro h; simp [h] at hi
  have hm : -s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hp : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  unfold emApprox
  fun_prop (disch := first | exact Or.inr hp | exact Or.inr hm | exact Or.inr (neg_ne_zero.mpr h0) | exact sub_ne_zero.mpr h1 | assumption)

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab derivative reduction.
On the critical segment the derivative error of the finite formula is at most two fifths.
The Cauchy circle has radius one quarter. -/
theorem deriv_em_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {t : ℝ} (ht : 1 ≤ t) (ht6 : t ≤ 6) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I) -
      deriv (emApprox χ) (1 / 2 + t * I)‖ ≤ 2 / 5 := by
  let c : ℂ := 1 / 2 + t * I
  have hc : c.re = 1 / 2 ∧ c.im = t := by simp [c]
  have box (z : ℂ) (hz : z ∈ Metric.closedBall c (1 / 4)) :
      1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4 ∧ 0 < z.im ∧ z.im ≤ 25 / 4 := by
    have hdist : ‖z - c‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr := abs_le.mp ((abs_re_le_norm (z - c)).trans hdist)
    have hi := abs_le.mp ((abs_im_le_norm (z - c)).trans hdist)
    rw [sub_re, hc.1] at hr
    rw [sub_im, hc.2] at hi
    exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩
  have hd (z : ℂ) (hz : 0 < z.im) := χ.differentiableAt_LFunction z
    (Or.inl (show z ≠ 1 by intro h; simp [h] at hz))
  have hdc : DifferentiableOn ℂ (fun z => DirichletCharacter.LFunction χ z - emApprox χ z)
      {z : ℂ | 0 < z.im} := fun z hz =>
    ((hd z hz).sub (emApprox_differentiableAt χ hz)).differentiableWithinAt
  have him : 0 < c.im := by rw [hc.2]; linarith
  change ‖deriv (DirichletCharacter.LFunction χ) c - deriv (emApprox χ) c‖ ≤ 2 / 5
  rw [← deriv_fun_sub (hd c him) (emApprox_differentiableAt χ him)]
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := c) (R := 1 / 4)
    (C := 1 / 10) (by norm_num) (hdc.diffContOnCl_ball (fun z hz => (box z hz).2.2.1))
  apply le_trans (h ?_) (by norm_num)
  intro z hz
  obtain ⟨hr, hr', hi, hi'⟩ := box z (Metric.sphere_subset_closedBall hz)
  have hnorm := norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re), abs_of_pos hi] at hnorm
  have hn1 : ‖z + 1‖ ≤ 8 := (norm_add_le z 1).trans (by rw [norm_one]; linarith)
  have herr := em_error_le χ hq hr (by intro he; simp [he] at hi) (by linarith) hn1
  refine herr.trans ?_
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 81)
    (show -z.re - 1 ≤ -(5 / 4) by linarith)
  have hval : (81 : ℝ) ^ (-(5 / 4) : ℝ) = 1 / 243 := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [hval] at hpow
  linarith


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab grid reduction.
At a critical line mesh point below height six the finite sum has error at most one thirtieth. -/
theorem grid_em_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {t : ℝ} (ht : 1 ≤ t) (ht6 : t ≤ 6) :
    ‖DirichletCharacter.LFunction χ (1 / 2 + t * I) - emApprox χ (1 / 2 + t * I)‖ ≤ 1 / 30 := by
  let c : ℂ := 1 / 2 + t * I
  have hc : c.re = 1 / 2 ∧ c.im = t := by simp [c]
  have hnorm := norm_le_abs_re_add_abs_im c
  rw [hc.1, hc.2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (by linarith : 0 ≤ t)] at hnorm
  have h1 : c ≠ 1 := by intro h; have := hc.2; rw [h, one_im] at this; linarith
  have h := em_error_le χ hq (s := c) (by rw [hc.1]; norm_num) h1 (by linarith)
    ((norm_add_le c 1).trans (by rw [norm_one]; linarith))
  refine h.trans ?_
  rw [hc.1, show (81 : ℝ) = 9 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
  norm_num


/-- Nine place lower rounding of a rational coefficient. -/
def round9 (x : ℚ) : ℚ := (⌊10^9 * x⌋ : ℚ) / 10^9

/-- Rational logarithm for the powers in the finite sum. Scale to the interval from one half
to one, then take thirty terms of the Taylor series. -/
def logCenter (n : ℕ) : ℚ :=
  let b := Nat.clog 2 n
  let x := 1 - (n : ℚ) / 2^b
  round9 (b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1))

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab power certificate.
For each positive integer base through 512 the logarithm error is at most one ten millionth. -/
theorem logCenter_error {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) :
    |Real.log n - (logCenter n : ℝ)| ≤ 1 / 10000000 := by
  let b := Nat.clog 2 n
  let x : ℚ := 1 - (n : ℚ) / 2^b
  let u : ℚ := b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  have htab : ∀ j : Fin 513, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2^(Nat.clog 2 j.val) ∧
      2^(Nat.clog 2 j.val) ≤ 2*j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, by omega⟩ hn
  change b ≤ 9 at hb
  change n ≤ 2^b at hl
  change 2^b ≤ 2*n at hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2^b := by exact_mod_cast hl
  have hbh : (2 : ℝ)^b ≤ 2*n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2^b := by simp [x]
  have hx0 : 0 ≤ (x : ℝ) := by rw [hxr]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbl)
  have hx2 : (x : ℝ) ≤ 1 / 2 := by
    rw [hxr]
    have : (1/2 : ℝ) ≤ n / 2^b := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have he := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ))
    (by rw [abs_of_nonneg hx0]; linarith) 30
  rw [abs_of_nonneg hx0] at he
  have he' : ((x : ℝ) ^ 31) / (1 - (x : ℝ)) ≤ 1 / 100000000 := by
    apply (div_le_iff₀ (by linarith)).mpr
    have hp := pow_le_pow_left₀ hx0 hx2 31
    norm_num at hp
    linarith
  have heq : Real.log (1 - (x : ℝ)) = Real.log n - b * Real.log 2 := by
    rw [hxr, sub_sub_cancel, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  rw [heq] at he
  have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10:ℚ)^9*u)
  have hfloor' := Int.lt_floor_add_one ((10:ℚ)^9*u)
  have hround : round9 u ≤ u ∧ u < round9 u + 1 / 10^9 := by
    unfold round9
    constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (round9 u : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (round9 u : ℝ) + 1 / 10^9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < ((round9 u + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi
      exact hi
  change |Real.log n - (round9 u : ℝ)| ≤ _
  obtain ⟨hlo, hup⟩ := abs_le.mp (he.trans he')
  have h2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have h2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  rw [abs_le]
  constructor <;> linarith [hround'.1, hround'.2, Nat.cast_nonneg (α := ℝ) b]


/-- Gaussian rational numbers for the finite checks. -/
abbrev GaussianQ := QuadraticAlgebra ℚ (-1) 0

/-- Map a Gaussian rational to the complex number with the same coordinates. -/
noncomputable def toComplex : GaussianQ →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨I, by norm_num [smul_eq_mul]⟩

/-- Round each coordinate of a Gaussian rational down to nine decimal places. -/
def roundGaussian (z : GaussianQ) : GaussianQ := ⟨round9 z.re, round9 z.im⟩

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab interval arithmetic.
Rounding both coordinates gives a complex error of at most two billionths. -/
theorem roundGaussian_error (z : GaussianQ) :
    ‖toComplex z - toComplex (roundGaussian z)‖ ≤ 2 / 10^9 := by
  have coord (u : ℚ) : |(u : ℝ) - (round9 u : ℝ)| ≤ 1 / 10^9 := by
    have hl : round9 u ≤ u := by
      unfold round9
      apply (div_le_iff₀ (by norm_num)).mpr
      rw [mul_comm u]
      exact Int.floor_le _
    have hh : u < round9 u + 1/10^9 := by
      unfold round9
      rw [← add_div, lt_div_iff₀ (by norm_num)]
      simpa [mul_comm] using Int.lt_floor_add_one ((10:ℚ)^9*u)
    have hl' : (round9 u : ℝ) ≤ (u : ℝ) := Rat.cast_le.mpr hl
    have hh' : (u : ℝ) < ((round9 u + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hh
    push_cast at hh'
    rw [abs_of_nonneg (sub_nonneg.mpr hl')]
    linarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have hr (v : GaussianQ) : (toComplex v).re = (v.re : ℝ) := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have hi (v : GaussianQ) : (toComplex v).im = (v.im : ℝ) := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  simp only [sub_re, sub_im, hr, hi, roundGaussian]
  linarith only [coord z.re, coord z.im]


/-- A scaled exponential Taylor sum with ten terms. -/
def baseTaylor (n : ℕ) (t : ℚ) : GaussianQ :=
  let s : GaussianQ := ⟨1/2, t⟩
  let z := (-s) * QuadraticAlgebra.C (logCenter n / 128)
  ∑ j ∈ Finset.range 10, ((j.factorial : ℚ)⁻¹) • z^j

/-- A rational center for the integer power on the critical line. -/
def powerCenter (n : ℕ) (t : ℚ) : GaussianQ :=
  roundGaussian ((roundGaussian (baseTaylor n t)) ^ 128)

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab mesh computation.
A finite rational Taylor certificate encloses an integer power to within three millionths.
The three rational side conditions bound the logarithm, height and scaled center. -/
theorem powerCenter_error {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) (t : ℚ)
    (ht : |t| ≤ 6) (hl : 0 ≤ logCenter n ∧ logCenter n ≤ 7)
    (ha : let a := roundGaussian (baseTaylor n t); a.re^2 + a.im^2 ≤ 1) :
    ‖(n : ℂ) ^ (-(1/2 + (t : ℂ)*I)) - toComplex (powerCenter n t)‖ ≤ 3 / 1000000 := by
  let s : ℂ := 1/2 + (t : ℂ)*I
  let l : ℝ := logCenter n
  let a := roundGaussian (baseTaylor n t)
  have ht' : |(t : ℝ)| ≤ 6 := by exact_mod_cast ht
  have hs : ‖s‖ ≤ 7 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [s] <;> linarith
  have hl0 : 0 ≤ l := by dsimp [l]; exact_mod_cast hl.1
  have hl7 : l ≤ 7 := by dsimp [l]; exact_mod_cast hl.2
  have hscaled : ‖(-s)*(l : ℂ)/128‖ ≤ 0.6 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    norm_num
    nlinarith only [mul_le_mul hs hl7 hl0 (by norm_num : (0:ℝ) ≤ 7)]
  have he (r : ℚ) : toComplex (QuadraticAlgebra.C r) = (r : ℂ) := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have heS : toComplex (⟨1/2,t⟩ : GaussianQ) = s := by
    norm_num [toComplex, QuadraticAlgebra.lift, Algebra.smul_def, s]
  have heT : toComplex (baseTaylor n t) =
      ∑ j ∈ Finset.range 10, ((-s)*(l : ℂ)/128)^j / j.factorial := by
    simp only [baseTaylor, map_sum, map_smul, map_pow, map_mul, map_neg, heS, he]
    apply Finset.sum_congr rfl
    intro j _
    simp [l, Algebra.smul_def, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hA : ‖toComplex a‖ ≤ 1 := by
    have hr : (toComplex a).re = (a.re : ℝ) := by
      simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
    have hi : (toComplex a).im = (a.im : ℝ) := by
      simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
    have ha' : (a.re : ℝ)^2 + (a.im : ℝ)^2 ≤ 1 := by exact_mod_cast ha
    nlinarith [Complex.sq_norm (toComplex a), show Complex.normSq (toComplex a) =
      (a.re : ℝ)^2 + (a.im : ℝ)^2 by rw [Complex.normSq_apply, hr, hi]; ring]
  have h := nat_cpow_taylor_certificate (n := n) (K := 128) hn (by decide) s
    (toComplex a) (toComplex (powerCenter n t)) l (1/10000000) (2/10^9) (2/10^9)
    hl0 (by norm_num [s]) (logCenter_error hn hn') (by linarith) hscaled hA
    (by simp only [Nat.cast_ofNat]; rw [← heT]; exact roundGaussian_error _) (by
      rw [← map_pow]; exact roundGaussian_error _)
  exact h.trans (by linarith)


/-- The same finite Euler Maclaurin expression written with positive integer bases.
The cutoff N counts periods of the character. -/
noncomputable def periodApprox {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range N, ((q*n+a : ℕ) : ℂ) ^ (-s)) +
    ((q*N+a : ℕ) : ℂ) ^ (-s) * (((N : ℂ) + (a : ℂ) / q) / (s - 1) + 1 / 2 +
      s / (12 * ((N : ℂ) + (a : ℂ) / q))))

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab numerical reduction.
Multiplying each shifted power by q to the power minus s gives a positive integer base. -/
theorem periodApprox_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) :
    periodApprox χ N s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  unfold periodApprox
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
  have pow_eq (n : ℕ) : ((q*n+a : ℕ) : ℂ) ^ (-s) =
      (q : ℂ) ^ (-s) * ((n : ℂ) + (a : ℂ) / q) ^ (-s) := by
    have h := Complex.mul_cpow_ofReal_nonneg hq.le (show 0 ≤ (n : ℝ) + a / q by positivity) (-s)
    push_cast at h
    rw [← h]
    congr 1
    push_cast
    field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q] <;> ring
  have hsum : (∑ n ∈ Finset.range N, ((q*n+a : ℕ) : ℂ) ^ (-s)) =
      (q : ℂ) ^ (-s) * ∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s) := by
    simp_rw [pow_eq, Finset.mul_sum]
  let x : ℂ := (N : ℂ) + (a : ℂ) / q
  have hx : x ≠ 0 := by
    have hr : 0 < (N : ℝ) + (a : ℝ) / q := by positivity
    have he : x = (((N : ℝ) + (a : ℝ) / q : ℝ) : ℂ) := by simp [x]
    exact he ▸ Complex.ofReal_ne_zero.mpr hr.ne'
  have hplus : x ^ (1-s) = x^(-s) * x := by
    rw [show (1-s) = -s + 1 by ring, Complex.cpow_add _ _ hx, Complex.cpow_one]
  have hminus : x ^ (-s-1) = x^(-s) / x := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hx, Complex.cpow_neg_one, div_eq_mul_inv]
  rw [hsum, pow_eq N]
  dsimp only [x] at hplus hminus
  rw [hplus, hminus, div_mul_eq_div_div]
  ring


/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab mesh computation.
Nine periods suffice on the grid. The error at height t is at most
one two hundred sixteenth of the product of t plus one and t plus two. -/
theorem nine_period_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖DirichletCharacter.LFunction χ (1/2 + t*I) - periodApprox χ 9 (1/2 + t*I)‖ ≤
      (t+1)*(t+2)/216 := by
  let s : ℂ := 1/2 + t*I
  have hc : s.re = 1/2 ∧ s.im = t := by simp [s]
  have h1 : s ≠ 1 := by intro h; have := hc.2; rw [h, one_im] at this; linarith
  have hz : ‖s‖ ≤ t+1 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [hc.1, hc.2, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), abs_of_nonneg (by linarith : 0 ≤ t)]
    linarith
  have hz' : ‖s+1‖ ≤ t+2 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq5 : (q : ℝ) ≤ 5 := by exact_mod_cast hq
  have hsqrt := Real.sq_sqrt hq0.le
  have hsqrt' := Real.sqrt_pos.mpr hq0
  have hsqrt9 : Real.sqrt q ≤ 9/4 := by nlinarith
  have hfactor : (q : ℝ) ^ (-(1/2) : ℝ) * q ≤ 9/4 := by
    rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul,
      div_le_iff₀ hsqrt']
    nlinarith only [hsqrt, mul_le_mul_of_nonneg_right hsqrt9 hsqrt'.le]
  have hbase : (9 : ℝ) ^ (-(1/2)-1 : ℝ) = 1/27 := by
    rw [show (9:ℝ) = 3 ^ (2:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hsum : (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((9 : ℝ) + (a : ℝ) / q) ^ (-(1/2 : ℝ)-1)) ≤
      (q : ℝ) * (1/27) := by
    calc
      _ ≤ ∑ _a ∈ Finset.Icc 1 q, (1/27 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ ≤ 1 * ((9 : ℝ) + (a : ℝ) / q) ^ (-(1/2 : ℝ)-1) :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
          _ ≤ _ := by
            rw [one_mul, ← hbase]
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) (le_add_of_nonneg_right (by positivity)) (by norm_num)
      _ = _ := by simp
  have h := Feed1127LowZeroEMHalf.LFunction_EM2_bound χ (s := s)
    (by rw [hc.1]; norm_num) h1 9
  rw [← periodApprox_eq, hc.1] at h
  refine h.trans ?_
  have hp : 0 ≤ (q : ℝ) ^ (-(1/2) : ℝ) := by positivity
  calc
    _ ≤ (t+1)*(t+2)/12 * (q : ℝ) ^ (-(1/2) : ℝ) * (q*(1/27 : ℝ)) / (1/2+1) := by
      push_cast
      gcongr
    _ = ((t+1)*(t+2)/486) * ((q : ℝ) ^ (-(1/2) : ℝ)*q) := by ring
    _ ≤ ((t+1)*(t+2)/486) * (9/4) := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by ring


/-- Integer centers at scale one hundred million for the amplitude and the phase step.
The index is the positive integer base in the nine period formula. -/
def meshTable : Array (ℤ × ℤ × ℤ) := #[
  (0,0,0), (100000000,100000000,0), (70710678,99040631,-13818582),
  (57735026,97595797,-21795876), (50000000,96180935,-27372023), (44721359,94863995,-31635775),
  (40824829,93647613,-35073129), (37796447,92521973,-37943173), (35355339,91475780,-40400267),
  (33333333,90498795,-42543718), (31622776,89582284,-44441132), (30151134,88718922,-46140575),
  (28867513,87902578,-47677422), (27735009,87128102,-49078445), (26726124,86391138,-50364384),
  (25819888,85687979,-51551627), (25000000,85015446,-52653336), (24253562,84370795,-53680247),
  (23570226,83751639,-54641218), (22941573,83155895,-55543650), (22360679,82581726,-56393780),
  (21821789,82027510,-57196918), (21320071,81491807,-57957615), (20851441,80973330,-58679806),
  (20412414,80470925,-59366911), (20000000,79983553,-60021922), (19611613,79510277,-60647471),
  (19245008,79050245,-61245887), (18898223,78602684,-61819236), (18569533,78166888,-62369363),
  (18257418,77742211,-62897921), (17960530,77328060,-63406396), (17677669,76923890,-63896127),
  (17407765,76529197,-64368329), (17149858,76143519,-64824104), (16903085,75766423,-65264455),
  (16666666,75397511,-65690298), (16439898,75036411,-66102472), (16222142,74682778,-66501748),
  (16012815,74336289,-66888833), (15811388,73996642,-67264381), (15617376,73663554,-67628993),
  (15430334,73336761,-67983228), (15249857,73016014,-68327604), (15075567,72701080,-68662602),
  (14907119,72391738,-68988667), (14744195,72087780,-69306218), (14586499,71789011,-69615643),
  (14433756,71495247,-69917305), (14285714,71206310,-70211546), (14142135,70922037,-70498684)]

/-- Amplitude center for the critical line power. -/
def meshAmplitude (n : ℕ) : GaussianQ :=
  ⟨((meshTable[n]?.getD (0,0,0)).1 : ℚ) / 10^8, 0⟩

/-- Phase center for one fifth of a unit of height. -/
def meshPhase (n : ℕ) : GaussianQ :=
  let row := meshTable[n]?.getD (0,0,0)
  ⟨(row.2.1 : ℚ) / 10^8, (row.2.2 : ℚ) / 10^8⟩

/-- Center after k mesh steps above height one. -/
def meshPower (n k : ℕ) : GaussianQ := meshAmplitude n * (meshPhase n)^(5+k)

/-- Squared absolute value of a Gaussian rational. -/
def squareNorm (v : GaussianQ) : ℚ := v.re^2 + v.im^2

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab rational certificate.
The squared norm of the embedded center equals the rational sum of coordinate squares. -/
theorem toComplex_sq_norm (v : GaussianQ) : ‖toComplex v‖^2 = (squareNorm v : ℝ) := by
  have hr : (toComplex v).re = (v.re : ℝ) := by simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have hi : (toComplex v).im = (v.im : ℝ) := by simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
  simp [squareNorm, sq]


/-- Rational endpoint multiplier for the shifted Euler Maclaurin sum at real part one half. -/
def endCoefficient (x t : ℚ) : GaussianQ :=
  let d := 1/4 + t^2
  ⟨-x/(2*d) + 1/2 + 1/(24*x), -x*t/d + t/(12*x)⟩

/-- Rational mesh center for the nine period formula with character values w. -/
def gridCenter (q : ℕ) (w p : ℕ → GaussianQ) (t : ℚ) : GaussianQ :=
  ∑ a ∈ Finset.Icc 1 q, w a * ((∑ n ∈ Finset.range 9, p (q*n+a)) +
    p (q*9+a) * endCoefficient (9+(a:ℚ)/q) t)

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab finite grid.
The rational endpoint multiplier maps to the coefficient in the complex Euler Maclaurin sum. -/
theorem endCoefficient_eq (x t : ℚ) :
    toComplex (endCoefficient x t) =
      (x : ℂ) / ((1/2 + (t : ℂ)*I) - 1) + 1/2 + (1/2 + (t : ℂ)*I)/(12*(x : ℂ)) := by
  let d : ℚ := 1/4 + t^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : (1/2 + (t : ℂ)*I) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have he : (1/2 + (t : ℂ)*I - 1) * (-(1/2) - (t : ℂ)*I) = (d : ℂ) := by
    dsimp [d]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have inv_eq : (1/2 + (t : ℂ)*I - 1)⁻¹ = (-(1/2) - (t : ℂ)*I) / (d : ℂ) := by
    apply (eq_div_iff (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)).mpr
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hmap (r i : ℚ) : toComplex (⟨r,i⟩ : GaussianQ) = (r : ℂ) + i*I := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  rw [endCoefficient, hmap]
  change ((-x/(2*d) + 1/2 + 1/(24*x) : ℚ) : ℂ) +
    ((-x*t/d + t/(12*x) : ℚ) : ℂ)*I = _
  push_cast
  rw [div_eq_mul_inv (x : ℂ), inv_eq]
  ring


/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab mesh computation.
Replacing all powers in nine periods by their rational centers costs at most twenty three thousandths. -/
theorem gridCenter_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    (w p : ℕ → GaussianQ) (hw : ∀ a ∈ Finset.Icc 1 q, toComplex (w a) = χ a)
    (t : ℚ) (ht : 1 ≤ t) (ht6 : t ≤ 6)
    (hp : ∀ n : ℕ, 0 < n → n ≤ 50 →
      ‖(n : ℂ)^(-(1/2 + (t : ℂ)*I)) - toComplex (p n)‖ ≤ 23/100000) :
    ‖periodApprox χ 9 (1/2 + (t : ℂ)*I) - toComplex (gridCenter q w p t)‖ ≤ 23/1000 := by
  let s : ℂ := 1/2 + (t : ℂ)*I
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht6' : (t : ℝ) ≤ 6 := by exact_mod_cast ht6
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq5 : (q : ℝ) ≤ 5 := by exact_mod_cast hq
  have hs : ‖s‖ ≤ 7 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [s, abs_of_nonneg (show 0 ≤ (t : ℝ) by linarith)] <;> linarith
  have hd : 1 ≤ ‖s-1‖ := by
    have h := Complex.im_le_norm (s-1)
    simpa [s] using ht'.trans (by simpa [s] using h : (t : ℝ) ≤ ‖s-1‖)
  unfold gridCenter periodApprox
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 q, (20*(23/100000) : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha1 : 0 < a := (Finset.mem_Icc.mp ha).1
      have haq := (Finset.mem_Icc.mp ha).2
      let x : ℚ := 9 + (a : ℚ)/q
      have hxa : 0 ≤ (a : ℝ)/q := by positivity
      have hxb : (a : ℝ)/q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast haq)
      have hx9 : 9 ≤ (x : ℝ) := by simp [x]; positivity
      have hx10 : (x : ℝ) ≤ 10 := by simp [x]; linarith
      have hx : 0 < x := by positivity
      have coeff : ‖toComplex (endCoefficient x t)‖ ≤ 11 := by
        rw [endCoefficient_eq x t]
        change ‖(x : ℂ)/(s-1) + 1/2 + s/(12*(x : ℂ))‖ ≤ 11
        grw [norm_add_le, norm_add_le]
        simp only [norm_div, norm_mul, norm_one]
        have hxnorm : ‖(x : ℂ)‖ = (x : ℝ) := by rw [Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast hx.le : 0 ≤ (x : ℝ))]
        rw [hxnorm]
        norm_num
        have h1 : (x : ℝ) / ‖s-1‖ ≤ 10 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        have h2 : ‖s‖ / (12*(x : ℝ)) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have he := endCoefficient_eq x t
      simp only [x, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at he
      simp only [Nat.cast_ofNat]
      rw [map_mul, hw a ha, map_add, map_sum, map_mul, ← he, ← mul_sub]
      rw [norm_mul]
      refine (mul_le_mul (DirichletCharacter.norm_le_one χ _) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_mul]
      grw [norm_add_le, norm_sum_le, norm_mul]
      have hsum : (∑ n ∈ Finset.range 9, ‖((q*n+a : ℕ) : ℂ)^(-s) -
          toComplex (p (q*n+a))‖) ≤ 9*(23/100000 : ℝ) := by
        calc
          _ ≤ ∑ _n ∈ Finset.range 9, (23/100000 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn' := Finset.mem_range.mp hn
            exact hp _ (by omega) (by nlinarith only [Nat.mul_le_mul hq (show n ≤ 9 by omega), haq, hq])
          _ = _ := by simp
      have he' := hp (q*9+a) (by omega) (by omega)
      change _ + ‖((q*9+a : ℕ):ℂ)^(-s) - _‖ * ‖toComplex (endCoefficient x t)‖ ≤ _
      nlinarith only [hsum, mul_le_mul he' coeff (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 23/100000)]
    _ ≤ _ := by simp; linarith


/-- Moduli of the five nontrivial character rows, in increasing conductor. -/
def rowMod (j : Fin 5) : ℕ := if j = 0 then 3 else if j = 1 then 4 else 5

/-- The nonprincipal character rows for residues from one to their modulus.
Rows two through four use character values minus one, i and minus i at two. -/
def rowValue (j : Fin 5) (a : ℕ) : GaussianQ :=
  let i : GaussianQ := ⟨0,1⟩
  match a with
  | 1 => 1
  | 2 => if j = 0 ∨ j = 2 then -1 else if j = 3 then i else if j = 4 then -i else 0
  | 3 => if j = 1 ∨ j = 2 then -1 else if j = 3 then -i else if j = 4 then i else 0
  | 4 => if j = 2 then 1 else if j = 3 ∨ j = 4 then -1 else 0
  | _ => 0


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab finite character check.
Every nonprincipal character of modulus three, four or five has one of the five rows. -/
theorem character_row {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hsmall : q = 3 ∨ q = 4 ∨ q = 5) :
    ∃ j : Fin 5, rowMod j = q ∧ ∀ a ∈ Finset.Icc 1 q, toComplex (rowValue j a) = χ a := by
  have hi : toComplex (⟨0,1⟩ : GaussianQ) = I := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have hmi : toComplex (⟨0,-1⟩ : GaussianQ) = -I := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  rcases hsmall with rfl | rfl | rfl
  · have h0 : χ (0 : ZMod 3) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 3).not.mpr (by decide))
    have hmod : χ (3 : ZMod 3) = 0 := h0
    have hu : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ
    rw [hu] at hs
    simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3))), Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))), Finset.sum_singleton, map_one, h0] at hs
    have h2 : χ (2 : ZMod 3) = -1 := by linear_combination hs
    refine ⟨0, rfl, ?_⟩
    intro a ha
    obtain ⟨hal, hah⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> norm_num [rowValue,hmod,hmi, h2, h0]
  · have h0 : χ (0 : ZMod 4) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 4).not.mpr (by decide))
    have hmod : χ (4 : ZMod 4) = 0 := h0
    have h2 : χ (2 : ZMod 4) = 0 := by
      apply χ.map_nonunit
      exact (ZMod.isUnit_iff_coprime 2 4).not.mpr (by decide)
    have hu : (Finset.univ : Finset (ZMod 4)) = {0,1,2,3} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ
    rw [hu] at hs
    simp only [Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1,2,3} : Finset (ZMod 4))), Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2,3} : Finset (ZMod 4))), Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))), Finset.sum_singleton, map_one, h0,h2] at hs
    have h3 : χ (3 : ZMod 4) = -1 := by linear_combination hs
    refine ⟨1, rfl, ?_⟩
    intro a ha
    obtain ⟨hal, hah⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> norm_num [rowValue,hmod,hmi,h2,h3,h0]
  · let x := χ (2 : ZMod 5)
    have h0 : χ (0 : ZMod 5) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 5).not.mpr (by decide))
    have hmod : χ (5 : ZMod 5) = 0 := h0
    have h3 : χ (3 : ZMod 5) = x^3 := by rw [← map_pow]; rfl
    have h4 : χ (4 : ZMod 5) = x^2 := by rw [← map_pow]; rfl
    have hu : (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ
    rw [hu] at hs
    simp only [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1,2,3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2,3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), Finset.sum_singleton, map_one, h0,h3,h4] at hs
    have hp : (x+1)*((x-I)*(x+I)) = 0 := by
      linear_combination hs - (x+1)*Complex.I_sq
    rcases mul_eq_zero.mp hp with h | h
    · have hx : x = -1 := by linear_combination h
      refine ⟨2,rfl,?_⟩
      intro a ha
      obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha
      interval_cases a <;> norm_num [rowValue,hmod,hmi,h0,h3,h4,← show x = χ (2 : ZMod 5) from rfl,hx]
    · rcases mul_eq_zero.mp h with h | h
      · have hx : x = I := sub_eq_zero.mp h
        refine ⟨3,rfl,?_⟩
        intro a ha
        obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha
        interval_cases a <;> norm_num [rowValue,hmod,hmi,h0,h3,h4,← show x = χ (2 : ZMod 5) from rfl,hx,hi,pow_succ]
      · have hx : x = -I := eq_neg_of_add_eq_zero_left h
        refine ⟨4,rfl,?_⟩
        intro a ha
        obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha
        interval_cases a <;> norm_num [rowValue,hmod,hmi,h0,h3,h4,← show x = χ (2 : ZMod 5) from rfl,hx,hi,pow_succ]


/-- The termwise complex derivative of the finite period sum, with character weights w. -/
noncomputable def periodDerivative (q N : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 q, w a * ((∑ n ∈ Finset.range N,
    -(Real.log ((q*n+a : ℕ) : ℝ) : ℂ) * ((q*n+a : ℕ) : ℂ)^(-s)) +
    let b := ((q*N+a : ℕ) : ℂ)
    let y := (N : ℂ) + (a : ℂ)/q
    b^(-s) * (-(Real.log ((q*N+a : ℕ) : ℝ) : ℂ) * (y/(s-1) + 1/2 + s/(12*y)) -
      y/(s-1)^2 + 1/(12*y)))

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, finite derivative.
Differentiating the Euler Maclaurin expression gives only logarithms, powers and rational
functions of s. All integer bases in the sum are positive. -/
theorem hasDerivAt_periodApprox {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ)
    {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (periodApprox χ N) (periodDerivative q N (fun a => χ a) s) s := by
  have power (b : ℕ) (hb : 0 < b) :
      HasDerivAt (fun z : ℂ => (b : ℂ)^(-z))
        (-(Real.log b : ℂ) * (b : ℂ)^(-s)) s := by
    have h := (hasDerivAt_id s).neg.const_cpow (c := (b : ℂ))
      (Or.inl (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'))
    convert h using 1 <;> simp [Complex.natCast_log, mul_comm]
  unfold periodApprox periodDerivative
  apply HasDerivAt.fun_sum
  intro a ha
  apply HasDerivAt.const_mul
  have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
  have hn (n : ℕ) : 0 < q*n+a := by omega
  apply HasDerivAt.add
  · exact HasDerivAt.fun_sum (fun n _ => power _ (hn n))
  · let y : ℂ := (N : ℂ) + (a : ℂ)/q
    let b : ℕ := q*N+a
    have hden := (hasDerivAt_id s).sub_const (1 : ℂ)
    have hratio := (hasDerivAt_const s y).div hden (sub_ne_zero.mpr hs)
    have hcorr := (hratio.add_const (1/2 : ℂ)).add ((hasDerivAt_id s).div_const (12*y))
    convert (power b (hn N)).mul hcorr using 1
    · funext z
      rfl
    · dsimp [b,y]
      ring


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab derivative transfer.
A bound of eight fifths on the finite derivative gives two on the L-function derivative. -/
theorem deriv_le_of_finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {t : ℝ} (ht : 1 ≤ t) (ht6 : t ≤ 6)
    (h : ‖periodDerivative q 81 (fun a => χ a) (1/2+t*I)‖ ≤ 8/5) :
    ‖deriv (DirichletCharacter.LFunction χ) (1/2+t*I)‖ ≤ 2 := by
  let s : ℂ := 1/2+t*I
  have h1 : s ≠ 1 := by
    intro he
    have he' := congrArg Complex.im he
    norm_num [s] at he'
    linarith
  have he : emApprox χ = periodApprox χ 81 := by
    funext z
    simpa only [emApprox, Nat.cast_ofNat] using (periodApprox_eq χ 81 z).symm
  have hd := (hasDerivAt_periodApprox χ 81 h1).deriv
  have herr := deriv_em_error_le χ hq ht ht6
  rw [he] at herr
  change ‖deriv (DirichletCharacter.LFunction χ) s - deriv (periodApprox χ 81) s‖ ≤ _ at herr
  rw [hd] at herr
  have hdiff := norm_sub_norm_le (deriv (DirichletCharacter.LFunction χ) s)
    (periodDerivative q 81 (fun a => χ a) s)
  change ‖periodDerivative q 81 (fun a => χ a) s‖ ≤ _ at h
  linarith


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab mesh cover.
Every height in the conductor window belongs to a panel starting at a valid grid index. -/
theorem window_panel {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 1 ≤ t)
    (hT : t ≤ 2 * Real.pi * Real.exp 1 / q) :
    ∃ k : ℕ, q*(5+k) ≤ 85 ∧ 1 + (k : ℝ)/5 ≤ t ∧ t ≤ 1 + ((k+1 : ℕ) : ℝ)/5 := by
  let k := ⌊5*(t-1)⌋₊
  have hlow : (k : ℝ) ≤ 5*(t-1) := Nat.floor_le (by linarith)
  have hhigh : 5*(t-1) < (k : ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨k, (grid_index_iff hq k).mp ((by linarith : 1+k*(1/5 : ℝ) ≤ t).trans hT),
    by linarith, by push_cast; linarith⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab power checks.
For the fifty bases the table has phase norm at most one. Its first two values are
within one millionth of the two rounded Taylor certificates. -/
theorem meshTable_checks (j : Fin 50) :
    let n := j.val+1
    let a := meshAmplitude n
    let u := meshPhase n
    0 ≤ logCenter n ∧ logCenter n ≤ 7 ∧
    squareNorm (roundGaussian (baseTaylor n 0)) ≤ 1 ∧
    squareNorm (roundGaussian (baseTaylor n (1/5))) ≤ 1 ∧
    squareNorm u ≤ 1 ∧ squareNorm (powerCenter n 0 - a) ≤ (1/1000000)^2 ∧
    squareNorm (powerCenter n (1/5) - a*u) ≤ (1/1000000)^2 := by
  fin_cases j <;> decide +kernel


/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab mesh propagation.
The two checked values for a base give every mesh power by multiplication by its phase.
No mesh requires more than 28 factors. -/
theorem meshPower_error {n k : ℕ} (hn : 0 < n) (hn' : n ≤ 50) (hk : k ≤ 23) :
    ‖(n : ℂ)^(-(1/2 + ((1 + (k : ℚ)/5 : ℚ) : ℂ)*I)) - toComplex (meshPower n k)‖ ≤
      23 / 100000 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := j+1
  have hcheck := meshTable_checks (⟨j, by omega⟩ : Fin 50)
  obtain ⟨hl, hl', ha0, ha1, hu, h0, h1⟩ := hcheck
  let a := toComplex (meshAmplitude n)
  let u := toComplex (meshPhase n)
  let v : ℂ := (n : ℂ)^(-(1/2 : ℂ))
  let r : ℂ := (n : ℂ)^(-(I/5))
  have hpos : 0 < n := by dsimp [n]; omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hr : ‖r‖ = 1 := by simp [r, Complex.norm_natCast_cpow_of_pos hpos]
  have hu' : ‖u‖ ≤ 1 := by
    have h : (squareNorm (meshPhase n) : ℝ) ≤ 1 := by exact_mod_cast hu
    rw [← toComplex_sq_norm] at h
    dsimp [u]
    nlinarith
  have herr (z : GaussianQ) (h : squareNorm z ≤ (1/1000000)^2) :
      ‖toComplex z‖ ≤ 1/1000000 := by
    have h' : (squareNorm z : ℝ) ≤ (1/1000000)^2 := by
      have hc : (squareNorm z : ℝ) ≤ (((1/1000000 : ℚ)^2 : ℚ) : ℝ) := Rat.cast_le.mpr h
      push_cast at hc
      exact hc
    rw [← toComplex_sq_norm] at h'
    nlinarith
  have hv0 := powerCenter_error (n := n) hpos (by dsimp [n]; omega) 0 (by norm_num) ⟨hl, hl'⟩ ha0
  have hv1 := powerCenter_error (n := n) hpos (by dsimp [n]; omega) (1/5) (by norm_num) ⟨hl, hl'⟩ ha1
  have he0 : ‖v - a‖ ≤ 4/1000000 := by
    have hh := herr _ h0
    rw [map_sub] at hh
    simp only [Rat.cast_zero, zero_mul, add_zero] at hv0
    exact (norm_sub_le_norm_sub_add_norm_sub _ (toComplex (powerCenter n 0)) _).trans (by dsimp [v,a]; linarith)
  have he1 : ‖v*r - a*u‖ ≤ 4/1000000 := by
    have hh := herr _ h1
    rw [map_sub, map_mul] at hh
    have he : v*r = (n : ℂ)^(-(1/2 + ((1/5 : ℚ) : ℂ)*I)) := by
      rw [show v*r = (n : ℂ)^(-(1/2 : ℂ) + -(I/5)) by rw [Complex.cpow_add _ _ hn0]]
      congr 1
      push_cast
      ring
    rw [he]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (toComplex (powerCenter n (1/5))) _).trans
      (by dsimp [a,u]; linarith)
  have hstep : ‖a*(r-u)‖ ≤ 8/1000000 := by
    rw [show a*(r-u) = (a-v)*r + (v*r-a*u) by ring]
    grw [norm_add_le, norm_mul]
    rw [hr, mul_one, norm_sub_rev a v]
    linarith
  have hpow (m : ℕ) : ‖a*(r^m-u^m)‖ ≤ m*(8/1000000 : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a*(r^(m+1)-u^(m+1)) = a*(r^m-u^m)*u + r^m*(a*(r-u)) := by ring
      rw [e]
      grw [norm_add_le]
      rw [norm_mul (a*(r^m-u^m)) u, norm_mul (r^m) (a*(r-u)), norm_pow]
      rw [hr, one_pow, one_mul]
      push_cast
      nlinarith only [hstep, mul_le_mul ih hu' (norm_nonneg _) (by positivity)]
  have he : (n : ℂ)^(-(1/2 + ((1 + (k : ℚ)/5 : ℚ) : ℂ)*I)) = v*r^(5+k) := by
    dsimp [v,r]
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hn0]
    congr 1
    push_cast
    ring
  change ‖(n : ℂ)^_ - toComplex (meshPower n k)‖ ≤ _
  rw [he, meshPower, map_mul, map_pow]
  change ‖v*r^(5+k) - a*u^(5+k)‖ ≤ _
  rw [show v*r^(5+k) - a*u^(5+k) = (v-a)*r^(5+k) + a*(r^(5+k)-u^(5+k)) by ring]
  grw [norm_add_le, norm_mul, norm_pow]
  rw [hr, one_pow, mul_one]
  have hlast := hpow (5+k)
  push_cast at hlast
  have hk' : (k : ℝ) ≤ 23 := by exact_mod_cast hk
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab numerical grid.
All eighty rational centers exceed the lower bound plus both the truncation
and the propagated rounding budgets. The check uses exact rational squares. -/
theorem gridCenter_checks (j : Fin 5) (k : Fin 24)
    (hk : rowMod j * (5+k.val) ≤ 85) :
    let t : ℚ := 1 + (k.val : ℚ)/5
    (1/2 + (t+1)*(t+2)/216 + 23/1000)^2 ≤
      squareNorm (gridCenter (rowMod j) (rowValue j) (fun n => meshPower n k.val) t) := by
  revert hk
  fin_cases j <;> fin_cases k <;> decide +kernel


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab grid calculation.
Every primitive row on the exact conductor three, four or five mesh has value norm at least one half. -/
theorem certified_grid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hsmall : q = 3 ∨ q = 4 ∨ q = 5) (k : ℕ) (hk : q*(5+k) ≤ 85) :
    1/2 ≤ ‖DirichletCharacter.LFunction χ
      (1/2 + ((1 + k*(1/5 : ℝ) : ℝ) : ℂ)*I)‖ := by
  obtain ⟨j, hj, hw⟩ := character_row χ hχ hsmall
  have hq3 : 3 ≤ q := by omega
  have hq5 : q ≤ 5 := by omega
  have h3 := (Nat.mul_le_mul_right (5+k) hq3).trans hk
  have hk23 : k ≤ 23 := by omega
  let t : ℚ := 1+(k : ℚ)/5
  let s : ℂ := 1/2+(t : ℂ)*I
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℚ) k]
  have ht6 : t ≤ 6 := by dsimp [t]; linarith [show (k : ℚ) ≤ 23 by exact_mod_cast hk23]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have rows := gridCenter_checks j (⟨k, by omega⟩ : Fin 24) (by simpa [hj] using hk)
  change (1/2 + (t+1)*(t+2)/216 + 23/1000)^2 ≤
    squareNorm (gridCenter (rowMod j) (rowValue j) (fun n => meshPower n k) t) at rows
  rw [hj] at rows
  let g := gridCenter q (rowValue j) (fun n => meshPower n k) t
  have hr : (((1/2+(t+1)*(t+2)/216+23/1000)^2 : ℚ) : ℝ) ≤ (squareNorm g : ℝ) :=
    Rat.cast_le.mpr rows
  push_cast at hr
  rw [← toComplex_sq_norm] at hr
  have hge : 1/2+((t:ℝ)+1)*(t+2)/216+23/1000 ≤ ‖toComplex g‖ :=
    le_of_sq_le_sq hr (norm_nonneg _)
  have hc := gridCenter_error χ hq5 (rowValue j) (fun n => meshPower n k) hw t ht ht6
    (fun n hn hn' => meshPower_error hn hn' hk23)
  have he := nine_period_error χ hq5 ht'
  have hcast : ((t : ℝ) : ℂ) = (t : ℂ) := by norm_cast
  rw [hcast] at he
  change ‖periodApprox χ 9 s - toComplex g‖ ≤ _ at hc
  change ‖DirichletCharacter.LFunction χ s - periodApprox χ 9 s‖ ≤ _ at he
  have hg := norm_sub_norm_le (toComplex g) (periodApprox χ 9 s)
  have hl := norm_sub_norm_le (periodApprox χ 9 s) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev] at hg hl
  have htcast : ((1 + k*(1/5 : ℝ) : ℝ) : ℂ) = (t : ℂ) := by
    dsimp [t]
    push_cast
    ring
  rw [htcast]
  change 1/2 ≤ ‖DirichletCharacter.LFunction χ s‖
  linarith


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab interpolation estimate.
The finite derivative is bounded by 12000 on the enlarged rectangle. -/
theorem periodDerivative_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {s : ℂ} (hr : 0 ≤ s.re) (hi : 1/2 ≤ s.im) (hs : ‖s‖ ≤ 8) :
    ‖periodDerivative q 81 (fun a => χ a) s‖ ≤ 12000 := by
  have hp (b : ℕ) (hb : 0 < b) : ‖(b : ℂ)^(-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hb]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hb) (by simpa using hr)
  have hl (b : ℕ) (hb : 0 < b) (hmax : b ≤ 410) : ‖(Real.log b : ℂ)‖ ≤ 7 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hb))]
    apply Real.log_le_iff_le_exp (by exact_mod_cast hb) |>.mpr
    have he : (410 : ℝ) ≤ (Real.exp 1)^7 := by
      calc
        _ ≤ (5/2 : ℝ)^7 := by norm_num
        _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    exact (show (b : ℝ) ≤ 410 by exact_mod_cast hmax).trans he
  have hz : 1/2 ≤ ‖s-1‖ := by
    have him := Complex.im_le_norm (s-1)
    simpa using hi.trans (by simpa using him : s.im ≤ ‖s-1‖)
  unfold periodDerivative
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 q, (2400 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha, haq⟩ := Finset.mem_Icc.mp ha
      let y : ℂ := 81 + (a : ℂ)/q
      have hf : 0 ≤ (a : ℝ)/q := by positivity
      have hqu : (a : ℝ)/q ≤ 1 := (div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast haq)
      have hyn : ‖y‖ = 81 + (a : ℝ)/q := by
        have h : y = ((81 + (a : ℝ)/q : ℝ) : ℂ) := by push_cast; rfl
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hy1 : 1 ≤ ‖y‖ := by rw [hyn]; linarith
      have hy82 : ‖y‖ ≤ 82 := by rw [hyn]; linarith
      have hend := hp (q*81+a) (by omega)
      have hell := hl (q*81+a) (by omega) (by omega)
      have h1 : ‖y/(s-1)‖ ≤ 164 := by rw [norm_div]; apply (div_le_iff₀ (by linarith)).mpr; linarith
      have h2 : ‖s/(12*y)‖ ≤ 1 := by
        rw [norm_div, norm_mul]; norm_num; apply (div_le_one (by positivity)).mpr; linarith
      have h3 : ‖y/(s-1)^2‖ ≤ 328 := by
        rw [norm_div, norm_pow]; apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hz]
      have h4 : ‖(1 : ℂ)/(12*y)‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]
        apply (div_le_one (by positivity)).mpr; linarith
      have hc : ‖y/(s-1)+1/2+s/(12*y)‖ ≤ 166 := by
        grw [norm_add_le, norm_add_le]
        rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
        linarith
      have he : ‖-(Real.log (q*81+a : ℕ) : ℂ)*(y/(s-1)+1/2+s/(12*y)) - y/(s-1)^2 + 1/(12*y)‖ ≤ 1500 := by
        grw [norm_add_le, norm_sub_le]; rw [norm_mul, norm_neg]
        nlinarith only [mul_le_mul hell hc (norm_nonneg _) (by norm_num), h3, h4]
      have hhead : ‖∑ n ∈ Finset.range 81, -(Real.log (q*n+a : ℕ) : ℂ)*((q*n+a : ℕ) : ℂ)^(-s)‖ ≤ 567 := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _n ∈ Finset.range 81, (7 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn' := Finset.mem_range.mp hn
            have hb : 0 < q*n+a := by omega
            have hmax : q*n+a ≤ 410 := by
              have := Nat.mul_le_mul hq (show n ≤ 81 by omega)
              omega
            rw [norm_mul, norm_neg]
            exact (mul_le_mul (hl _ hb hmax) (hp _ hb) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
          _ = _ := by norm_num
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
      rw [one_mul]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      change _ + _ * ‖-(Real.log (q*81+a : ℕ) : ℂ)*(y/(s-1)+1/2+s/(12*y)) - y/(s-1)^2 + 1/(12*y)‖ ≤ _
      linarith [mul_le_mul hend he (norm_nonneg _) (by norm_num)]
    _ ≤ _ := by simp; exact_mod_cast (show q*2400 ≤ 12000 by omega)

open Set

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab interpolation estimate.
Endpoint bounds and a second derivative bound control a closed panel. -/
theorem norm_le_of_endpoints {f g g' : ℝ → ℂ} {a b M C : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hC : ∀ x ∈ Icc a b, ‖g' x‖ ≤ C) (ha : ‖f a‖ ≤ M) (hb : ‖f b‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖f t‖ ≤ M + 2*C*(b-a)^2 := by
  have hC0 := (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab.le))
  have hg' (x : ℝ) (hx : x ∈ Icc a b) : ‖g x - g a‖ ≤ C*(b-a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => (hg y hy).hasDerivWithinAt) (fun y hy => hC y ⟨hy.1,hy.2.le⟩) x hx
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hC0)
  let A (x : ℝ) : ℂ := f a + (x-a) • g a
  have hA (x : ℝ) : HasDerivAt A (g a) x := by
    simpa [A] using (((hasDerivAt_id x).sub_const a).smul_const (g a)).const_add (f a)
  have hrem (x : ℝ) (hx : x ∈ Icc a b) : ‖f x - A x‖ ≤ C*(b-a)^2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y => f y - A y)
      (fun y hy => ((hf y hy).sub (hA y)).hasDerivWithinAt)
      (fun y hy => hg' y ⟨hy.1,hy.2.le⟩) x hx
    simp [A] at h ⊢
    nlinarith [mul_nonneg (mul_nonneg hC0 (sub_nonneg.mpr hab.le)) (sub_nonneg.mpr hx.2)]
  let u := (t-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])
  have hu2 : u*(b-a) = t-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have hlin : A t = (1-u) • f a + u • A b := by
    change f a + (t-a) • g a = (1-u) • f a + u • (f a + (b-a) • g a)
    rw [smul_add, smul_smul, hu2, sub_smul (1 : ℝ) u, one_smul]
    abel
  have hc : ‖(1-u) • f a + u • f b‖ ≤ M := by
    grw [norm_add_le]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu1), abs_of_nonneg hu]
    nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu1), mul_le_mul_of_nonneg_left hb hu]
  have hid : f t = (f t-A t) + ((1-u) • f a + u • f b) + u • (A b-f b) := by
    rw [hlin, smul_sub]
    abel
  rw [hid]
  grw [norm_add_le, norm_add_le]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, norm_sub_rev (A b)]
  have he := hrem b (right_mem_Icc.mpr hab.le)
  nlinarith only [hrem t ht, hc, mul_le_mul hu1 he (norm_nonneg _) (by norm_num)]

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab interpolation estimate.
The finite derivative is analytic on the upper half plane. -/
theorem periodDerivative_analyticAt {q : ℕ} (w : ℕ → ℂ) {s : ℂ} (hi : 0 < s.im) :
    AnalyticAt ℂ (periodDerivative q 81 w) s := by
  apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.im}) _ (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hi)
  intro z hz
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have h1 : z ≠ 1 := by intro h; simp [h] at hz
  unfold periodDerivative
  fun_prop (disch := first | exact Or.inr (neg_ne_zero.mpr h0) | exact sub_ne_zero.mpr h1 | positivity)


/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab interpolation estimate.
On the window the second derivative of the finite derivative has norm at most 96000. -/
theorem periodDerivative_curvature {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≤ 5)
    {t : ℝ} (ht : 1 ≤ t) (ht6 : t ≤ 6) :
    ‖deriv (deriv (periodDerivative q 81 (fun a => χ a))) (1/2+t*I)‖ ≤ 96000 := by
  let c : ℂ := 1/2+t*I
  have hc : c.re = 1/2 ∧ c.im = t := by simp [c]
  have box (z : ℂ) (hz : z ∈ Metric.closedBall c (1/2)) :
      0 ≤ z.re ∧ z.re ≤ 1 ∧ 1/2 ≤ z.im ∧ z.im ≤ 13/2 := by
    have hdist : ‖z-c‖ ≤ 1/2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr := abs_le.mp ((abs_re_le_norm (z-c)).trans hdist)
    have hi := abs_le.mp ((abs_im_le_norm (z-c)).trans hdist)
    rw [sub_re, hc.1] at hr
    rw [sub_im, hc.2] at hi
    exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩
  have hd : DifferentiableOn ℂ (periodDerivative q 81 (fun a => χ a)) (Metric.closedBall c (1/2)) :=
    fun z hz => (periodDerivative_analyticAt _ (by linarith [(box z hz).2.2.1])).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : (0 : ℝ) < 1/2) (hd.diffContOnCl_ball (fun _ h => h)) (C := 12000) (by
      intro z hz
      obtain ⟨hr,hr',hi,hi'⟩ := box z (Metric.sphere_subset_closedBall hz)
      apply periodDerivative_box χ hq hr hi
      have hh := norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ z.im)] at hh
      linarith)
  norm_num [c, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at h
  exact h

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, finite derivative samples.
The 201 endpoint values on one coarse panel bound its finite derivative everywhere.
The interpolation error is at most 192 thousandths. -/
theorem periodDerivative_panel_of_samples {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q ≤ 5) (k : ℕ) (hk : k ≤ 23) {t : ℝ}
    (hlo : 1+(k : ℝ)/5 ≤ t) (hhi : t ≤ 1+((k+1 : ℕ) : ℝ)/5)
    (hsamples : ∀ i : Fin 201,
      ‖periodDerivative q 81 (fun a => χ a) (1/2+((1+(k : ℝ)/5+(i.val : ℝ)/1000 : ℝ) : ℂ)*I)‖ ≤ 7/5) :
    ‖periodDerivative q 81 (fun a => χ a) (1/2+t*I)‖ ≤ 8/5 := by
  let l : ℝ := 1+(k : ℝ)/5
  let n := min 199 ⌊1000*(t-l)⌋₊
  have hn : n ≤ 199 := min_le_left _ _
  have hn' : (n : ℝ) ≤ 1000*(t-l) :=
    (show (n : ℝ) ≤ (⌊1000*(t-l)⌋₊ : ℕ) by exact_mod_cast min_le_right 199 _).trans
      (Nat.floor_le (by dsimp [l]; linarith))
  have hfl := Nat.lt_floor_add_one (1000*(t-l))
  have hbound : 1000*(t-l) ≤ 200 := by dsimp [l]; push_cast at hhi; linarith
  have hhi' : 1000*(t-l) ≤ (n : ℝ)+1 := by
    dsimp [n]; rcases le_total 199 ⌊1000*(t-l)⌋₊ with h | h
    · rw [min_eq_left h]; norm_num; linarith
    · rw [min_eq_right h]; exact hfl.le
  let a := l + (n : ℝ)/1000
  let b := l + ((n+1 : ℕ) : ℝ)/1000
  have hba : b-a = 1/1000 := by dsimp [a,b]; push_cast; ring
  have ha1 : 1 ≤ a := by dsimp [a,l]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hb6 : b ≤ 6 := by
    dsimp [b,l]; push_cast
    linarith [show (n : ℝ) ≤ 199 by exact_mod_cast hn, show (k : ℝ) ≤ 23 by exact_mod_cast hk]
  let F := periodDerivative q 81 (fun a => χ a)
  let s (x : ℝ) : ℂ := 1/2+x*I
  have hs (x : ℝ) : HasDerivAt s I x := by
    simpa [s] using ((hasDerivAt_id x).ofReal_comp.mul_const I).const_add (1/2 : ℂ)
  have han (x : ℝ) (hx : x ∈ Set.Icc a b) : AnalyticAt ℂ F (s x) := by
    apply periodDerivative_analyticAt
    simp [s]; linarith [hx.1]
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun y => deriv F (s y)*I) ((deriv (deriv F) (s x)*I)*I) x :=
    (((han x hx).deriv.differentiableAt.hasDerivAt.comp x (hs x)).mul_const I)
  have h := norm_le_of_endpoints (f := fun x => F (s x))
    (g := fun x => deriv F (s x)*I) (g' := fun x => (deriv (deriv F) (s x)*I)*I)
    (C := 96000) (M := 7/5) (by linarith : a < b)
    (fun x hx => (han x hx).differentiableAt.hasDerivAt.comp x (hs x)) hder (by
      intro x hx
      simpa [F,s,norm_mul] using periodDerivative_curvature χ hq (ha1.trans hx.1) (hx.2.trans hb6))
    (hsamples ⟨n, by omega⟩) (hsamples ⟨n+1, by omega⟩)
    (t := t) ⟨by dsimp [a]; linarith, by dsimp [b]; push_cast; linarith⟩
  rw [hba] at h
  exact h.trans (by norm_num)

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab derivative transfer.
Finite samples for the matching character row give the original derivative bound. -/
theorem deriv_of_row_samples {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : q = 3 ∨ q = 4 ∨ q = 5) {t : ℝ} (ht : 1 ≤ t)
    (hT : t ≤ 2 * Real.pi * Real.exp 1 / q)
    (hpan : ∀ j : Fin 5, rowMod j = q → ∀ k : ℕ, q*(5+k) ≤ 85 → ∀ i : Fin 201,
      ‖periodDerivative q 81 (fun a => toComplex (rowValue j a))
        (1/2+((1+(k : ℝ)/5+(i.val : ℝ)/1000 : ℝ) : ℂ)*I)‖ ≤ 7/5) :
    ‖deriv (DirichletCharacter.LFunction χ) (1/2+t*I)‖ ≤ 2 := by
  obtain ⟨k, hk, hlo, hhi⟩ := window_panel (NeZero.pos q) ht hT
  have h3 := (Nat.mul_le_mul_right (5+k) (show 3 ≤ q by omega)).trans hk
  have hk23 : k ≤ 23 := by omega
  have ht6 : t ≤ 6 := by
    push_cast at hhi
    linarith [show (k : ℝ) ≤ 23 by exact_mod_cast hk23]
  apply deriv_le_of_finite χ (by omega) ht ht6
  apply periodDerivative_panel_of_samples χ (by omega) k hk23 hlo hhi
  obtain ⟨j, hj, hw⟩ := character_row χ hχ hq
  intro i
  convert hpan j hj k hk i using 2
  unfold periodDerivative
  apply Finset.sum_congr rfl
  intro a ha
  dsimp only
  rw [hw a ha]

/-- The rational correction to the derivative after the endpoint logarithm term. -/
def endpointSlope (x t : ℚ) : GaussianQ :=
  let u : GaussianQ := endCoefficient 1 t - ⟨1/2 + 1/24, t/12⟩
  (-(QuadraticAlgebra.C x))*u^2 + QuadraticAlgebra.C (1/(12*x))

/-- Rational center for the finite derivative using given base powers and logarithms. -/
def derivativeCenter (q : ℕ) (w p : ℕ → GaussianQ) (l : ℕ → ℚ) (t : ℚ) : GaussianQ :=
  ∑ a ∈ Finset.Icc 1 q, w a * ((∑ n ∈ Finset.range 81,
      -(QuadraticAlgebra.C (l (q*n+a))) * p (q*n+a)) +
    let b := q*81+a
    let x := 81+(a : ℚ)/q
    p b * (-(QuadraticAlgebra.C (l b)) * endCoefficient x t + endpointSlope x t))

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab derivative samples.
Rational logarithms and powers with the stated accuracies give a derivative center
with total error at most one fiftieth. -/
theorem derivativeCenter_error {q : ℕ} [NeZero q] (hq : q ≤ 5) (w p : ℕ → GaussianQ)
    (l : ℕ → ℚ) (hw : ∀ a ∈ Finset.Icc 1 q, ‖toComplex (w a)‖ ≤ 1)
    (t : ℚ) (ht : 1 ≤ t) (ht6 : t ≤ 6)
    (hlog : ∀ b : ℕ, 0 < b → b ≤ 410 →
      |Real.log b - (l b : ℝ)| ≤ 1/10000000 ∧ |(l b : ℝ)| ≤ 7)
    (hpow : ∀ b : ℕ, 0 < b → b ≤ 410 →
      ‖(b : ℂ)^(-(1/2+(t : ℂ)*I)) - toComplex (p b)‖ ≤ 3/1000000) :
    ‖periodDerivative q 81 (fun a => toComplex (w a)) (1/2+(t : ℂ)*I) -
      toComplex (derivativeCenter q w p l t)‖ ≤ 1/50 := by
  have endpointSlope_eq (x t : ℚ) :
      toComplex (endpointSlope x t) = -(x : ℂ)/(1/2+(t : ℂ)*I-1)^2 + 1/(12*(x : ℂ)) := by
    have hm (r : ℚ) : toComplex (QuadraticAlgebra.C r) = (r : ℂ) := by
      simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
    have hc : toComplex (⟨1/2+1/24,t/12⟩ : GaussianQ) = 1/2+(1/2+(t : ℂ)*I)/12 := by
      simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
      ring
    rw [endpointSlope, map_add, map_mul, map_neg, map_pow, map_sub, hc, endCoefficient_eq, hm, hm]
    push_cast
    rw [div_eq_mul_inv (-(x : ℂ)), ← inv_pow]
    ring
  let s : ℂ := 1/2+(t : ℂ)*I
  let B (n : ℕ) := (n : ℂ)^(-s)
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht6' : (t : ℝ) ≤ 6 := by exact_mod_cast ht6
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hs : ‖s‖ ≤ 7 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [s, abs_of_nonneg (show 0 ≤ (t : ℝ) by linarith)] <;> linarith
  have hd : 1 ≤ ‖s-1‖ := ht'.trans (by simpa [s] using Complex.im_le_norm (s-1))
  have hm (r : ℚ) : toComplex (QuadraticAlgebra.C r) = (r : ℂ) := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have hB (b : ℕ) (hb : 0 < b) : ‖B b‖ ≤ 1 := by
    dsimp [B]; rw [Complex.norm_natCast_cpow_of_pos hb]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hb) (by norm_num [s])
  have hlog' (b : ℕ) (hb : 0 < b) (hmx : b ≤ 410) :
      ‖(Real.log b : ℂ) - (l b : ℂ)‖ ≤ 1/10000000 ∧ ‖(l b : ℂ)‖ ≤ 7 := by
    have h := hlog b hb hmx
    have he : (Real.log b : ℂ) - (l b : ℂ) = ((Real.log b - (l b : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ratCast]
    exact h
  have head (b : ℕ) (hb : 0 < b) (hmx : b ≤ 410) :
      ‖-(Real.log b : ℂ)*B b - (-(l b : ℂ)*toComplex (p b))‖ ≤ 22/1000000 := by
    have he : -(Real.log b : ℂ)*B b - (-(l b : ℂ)*toComplex (p b)) =
        -((Real.log b : ℂ)-(l b : ℂ))*B b - (l b : ℂ)*(B b-toComplex (p b)) := by ring
    rw [he]
    grw [norm_sub_le, norm_mul, norm_mul, norm_neg]
    obtain ⟨hl, hl'⟩ := hlog' b hb hmx
    nlinarith only [mul_le_mul hl (hB b hb) (norm_nonneg _) (by norm_num),
      mul_le_mul hl' (hpow b hb hmx) (norm_nonneg _) (by norm_num)]
  unfold derivativeCenter periodDerivative
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ Finset.Icc 1 q, (1/250 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
      let x : ℚ := 81+(a : ℚ)/q
      let b := q*81+a
      let c := toComplex (endCoefficient x t)
      let d := toComplex (endpointSlope x t)
      have hx : 81 ≤ (x : ℝ) := by simp [x]; positivity
      have hx82 : (x : ℝ) ≤ 82 := by
        have h := (div_le_one hq0).mpr (by exact_mod_cast haq : (a : ℝ) ≤ q)
        simp [x]; linarith
      have hxn : ‖(x : ℂ)‖ = (x : ℝ) := by
        rw [Complex.norm_ratCast, abs_of_nonneg (by linarith : 0 ≤ (x : ℝ))]
      have hc : ‖c‖ ≤ 84 := by
        dsimp [c]; rw [endCoefficient_eq]
        change ‖(x : ℂ)/(s-1)+1/2+s/(12*(x : ℂ))‖ ≤ 84
        grw [norm_add_le, norm_add_le]
        rw [norm_div, hxn, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num, norm_div, norm_mul, hxn,
          show ‖(12 : ℂ)‖=12 by norm_num]
        have h := (div_le_iff₀ (show 0 < ‖s-1‖ by linarith)).mpr (by linarith : (x : ℝ) ≤ 82*‖s-1‖)
        have h' := (div_le_one (show 0 < 12*(x : ℝ) by linarith)).mpr (by linarith : ‖s‖ ≤ 12*(x : ℝ))
        linarith
      have hd' : ‖d‖ ≤ 83 := by
        dsimp [d]; rw [endpointSlope_eq]
        change ‖-(x : ℂ)/(s-1)^2+1/(12*(x : ℂ))‖ ≤ 83
        grw [norm_add_le]
        rw [norm_div, norm_neg, hxn, norm_pow, norm_div, norm_one, norm_mul, hxn, show ‖(12 : ℂ)‖ = 12 by norm_num]
        have h1 : 1 ≤ ‖s-1‖^2 := by nlinarith [sq_nonneg (‖s-1‖-1)]
        have h := (div_le_iff₀ (show 0 < ‖s-1‖^2 by linarith)).mpr (by linarith : (x : ℝ) ≤ 82*‖s-1‖^2)
        have h' := (div_le_one (show 0 < 12*(x : ℝ) by linarith)).mpr (by linarith : (1 : ℝ) ≤ 12*(x : ℝ))
        linarith
      have hb : 0 < b := by dsimp [b]; omega
      have hb' : b ≤ 410 := by dsimp [b]; omega
      have tail : ‖B b * (-(Real.log b : ℂ)*c+d) - toComplex (p b)*(-(l b : ℂ)*c+d)‖ ≤ 21/10000 := by
        rw [show B b * (-(Real.log b : ℂ)*c+d) - toComplex (p b)*(-(l b : ℂ)*c+d) =
          (-(Real.log b : ℂ)*B b - (-(l b : ℂ)*toComplex (p b)))*c + (B b-toComplex (p b))*d by ring]
        grw [norm_add_le, norm_mul, norm_mul]
        nlinarith only [mul_le_mul (head b hb hb') hc (norm_nonneg _) (by norm_num),
          mul_le_mul (hpow b hb hb') hd' (norm_nonneg _) (by norm_num)]
      have ce := endCoefficient_eq x t
      have de := endpointSlope_eq x t
      simp only [x, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at ce de
      simp only [Nat.cast_ofNat, map_mul, map_add, map_sum, map_neg, hm]
      rw [← mul_sub, norm_mul]
      apply (mul_le_mul_of_nonneg_right (hw a ha) (norm_nonneg _)).trans
      rw [one_mul, add_sub_add_comm, ← Finset.sum_sub_distrib]
      grw [norm_add_le, norm_sum_le]
      have hsum : (∑ n ∈ Finset.range 81, ‖-(Real.log (q*n+a : ℕ) : ℂ)*B (q*n+a) -
          (-(l (q*n+a) : ℂ)*toComplex (p (q*n+a)))‖) ≤ 81*(22/1000000 : ℝ) := by
        calc
          _ ≤ ∑ _n ∈ Finset.range 81, (22/1000000 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            apply head _ (by omega)
            have h := Nat.mul_le_mul hq (Finset.mem_range.mp hn).le
            omega
          _ = _ := by norm_num
      have ee : -(Real.log b : ℂ)*c+d = -(Real.log b : ℂ)*((81+(a : ℂ)/q)/(s-1)+1/2+s/(12*(81+(a : ℂ)/q))) -
          (81+(a : ℂ)/q)/(s-1)^2+1/(12*(81+(a : ℂ)/q)) := by
        dsimp only [c,d]; rw [ce,de]; dsimp [s]; ring
      rw [← ee]
      change _ + ‖B b*(-(Real.log b : ℂ)*c+d) - toComplex (p b)*(-(l b : ℂ)*c+d)‖ ≤ _
      linarith
    _ ≤ _ := by simp; linarith [show (q : ℝ) ≤ 5 by exact_mod_cast hq]

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab numerical samples.
Every rational height from one to six has a power center with error at most
three millionths. The scaled exponential contracts enough to absorb rounding. -/
theorem samplePower_certificate {n : ℕ} (hn : 0 < n) (hn' : n ≤ 410) (t : ℚ) (ht : 1 ≤ t) (ht6 : t ≤ 6) :
    (0 ≤ logCenter n ∧ logCenter n ≤ 7) ∧
    ‖(n : ℂ)^(-(1/2+(t : ℂ)*I)) - toComplex (powerCenter n t)‖ ≤ 3/1000000 := by
  have hrange : 0 ≤ logCenter n ∧ logCenter n ≤ 7 ∧ (2 ≤ n → 1/2 ≤ logCenter n) := by
    by_cases h : n = 1
    · subst n; have he : logCenter 1 = 0 := by decide +kernel
      norm_num [he]
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hd := abs_le.mp (logCenter_error hn (by omega))
    have hlow := Real.log_le_log (by norm_num) h2
    have hup := Real.log_le_log (by exact_mod_cast hn : 0 < (n : ℝ)) (show (n : ℝ) ≤ 2^9 by exact_mod_cast (show n ≤ 2^9 by omega))
    rw [Real.log_pow] at hup
    norm_num at hup
    have hl : (1/2 : ℝ) ≤ (logCenter n : ℝ) := by linarith [Real.log_two_gt_d9, hd.2]
    have hu : (logCenter n : ℝ) ≤ 7 := by linarith [Real.log_two_lt_d9, hd.1]
    exact ⟨by exact_mod_cast (show (0:ℝ) ≤ (logCenter n : ℝ) by linarith), by exact_mod_cast hu,
      fun _ => Rat.cast_le.mp (by simpa using hl : (((1/2 : ℚ) : ℝ)) ≤ (logCenter n : ℝ))⟩
  obtain ⟨hl0,hl7,hl2⟩ := hrange
  refine ⟨⟨hl0,hl7⟩, ?_⟩
  apply powerCenter_error hn (by omega) t (by rw [abs_of_nonneg (by linarith)]; exact ht6) ⟨hl0,hl7⟩
  by_cases hone : n = 1
  · subst n
    have he : logCenter 1 = 0 := by decide +kernel
    have hb : baseTaylor 1 t = 1 := by
      simp [baseTaylor, he, Finset.sum_range_succ, zero_pow]
    rw [hb]; decide +kernel
  let s : ℂ := 1/2+(t : ℂ)*I
  let l : ℝ := logCenter n
  let z : ℂ := (-s)*(l : ℂ)/128
  have hhalf : 1/2 ≤ l := by
    dsimp [l]; simpa using (Rat.cast_le (K := ℝ)).mpr (hl2 (by omega))
  have hseven : l ≤ 7 := by dsimp [l]; exact_mod_cast hl7
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht6' : (t : ℝ) ≤ 6 := by exact_mod_cast ht6
  have hs : ‖s‖ ≤ 7 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [s, abs_of_nonneg (show 0 ≤ (t : ℝ) by linarith)] <;> linarith
  have hz : ‖z‖ ≤ 0.6 := by
    rw [show ‖z‖ = ‖s‖ * l / 128 by simp [z,norm_mul,norm_div,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ l)]]
    nlinarith only [mul_le_mul hs hseven (by linarith : 0 ≤ l) (by norm_num : (0:ℝ) ≤ 7)]
  have hm (r : ℚ) : toComplex (QuadraticAlgebra.C r) = (r : ℂ) := by
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def]
  have heS : toComplex (⟨1/2,t⟩ : GaussianQ) = s := by
    norm_num [toComplex, QuadraticAlgebra.lift, Algebra.smul_def, s]
  have hT : toComplex (baseTaylor n t) = ∑ j ∈ Finset.range 10, z^j / j.factorial := by
    simp only [baseTaylor, map_sum, map_smul, map_pow, map_mul, map_neg, heS, hm]
    apply Finset.sum_congr rfl
    intro j _
    simp [z,l,Algebra.smul_def,div_eq_mul_inv,mul_comm,mul_left_comm]
  have he : ‖Complex.exp z - toComplex (baseTaylor n t)‖ ≤ 1/1000000 := by
    rw [hT]
    have h := Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0<10)
    refine h.trans ?_
    calc _ ≤ (0.6:ℝ)^10*((11:ℝ)*((Nat.factorial 10:ℝ)*10)⁻¹) := by gcongr <;> norm_num
         _ ≤ _ := by norm_num [Nat.factorial]
  have hr : z.re = -(l/256) := by simp [z,s,Complex.div_ofNat_re,Complex.mul_re]; ring
  have hexp : ‖Complex.exp z‖ ≤ 512/513 := by
    rw [Complex.norm_exp,hr,Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (l/256)]
  let a := roundGaussian (baseTaylor n t)
  have ha : ‖toComplex a‖ ≤ 1 := by
    have h1 := norm_sub_norm_le (toComplex (baseTaylor n t)) (Complex.exp z)
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (toComplex a) (toComplex (baseTaylor n t))
    rw [norm_sub_rev] at h2
    linarith [roundGaussian_error (baseTaylor n t)]
  have hsq : (squareNorm a : ℝ) ≤ 1 := by rw [← toComplex_sq_norm]; nlinarith [norm_nonneg (toComplex a)]
  exact_mod_cast hsq

/-- The squared rational norm at a sample height of a single character row. -/
def sampleSquare (j : Fin 5) (t : ℚ) : ℚ :=
  squareNorm (derivativeCenter (rowMod j) (rowValue j) (fun n => powerCenter n t) logCenter t)

/-- LEAF Class EASY. Helfgott section 4.6 page 56, lab derivative samples.
A square norm check in rational arithmetic gives the finite derivative bound at the sample. -/
theorem sample_of_rational (j : Fin 5) (t : ℚ) (ht : 1 ≤ t) (ht6 : t ≤ 6)
    (h : sampleSquare j t ≤ (69/50)^2) :
    ‖periodDerivative (rowMod j) 81 (fun a => toComplex (rowValue j a)) (1/2+(t : ℂ)*I)‖ ≤ 7/5 := by
  have hq : 0 < rowMod j ∧ rowMod j ≤ 5 := by fin_cases j <;> decide
  letI : NeZero (rowMod j) := ⟨hq.1.ne'⟩
  have hw (a : ℕ) (ha : a ∈ Finset.Icc 1 (rowMod j)) : ‖toComplex (rowValue j a)‖ ≤ 1 := by
    obtain ⟨ha1,haq⟩ := Finset.mem_Icc.mp ha
    have ha5 := haq.trans hq.2
    have sq : squareNorm (rowValue j a) ≤ 1 := by interval_cases a <;> fin_cases j <;> decide +kernel
    have hr : (squareNorm (rowValue j a) : ℝ) ≤ 1 := by exact_mod_cast sq
    rw [← toComplex_sq_norm] at hr
    nlinarith
  have he := derivativeCenter_error hq.2 (rowValue j) (fun n => powerCenter n t) logCenter hw t ht ht6
    (fun b hb hb' => ⟨logCenter_error hb (by omega), by
      obtain ⟨h0,h7⟩ := (samplePower_certificate hb hb' t ht ht6).1
      rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ (logCenter b : ℝ))]
      exact_mod_cast h7⟩)
    (fun b hb hb' => (samplePower_certificate hb hb' t ht ht6).2)
  let v := derivativeCenter (rowMod j) (rowValue j) (fun n => powerCenter n t) logCenter t
  have hr : ((squareNorm v : ℚ) : ℝ) ≤ (69/50)^2 := by
    have h' : ((sampleSquare j t : ℚ) : ℝ) ≤ (((69/50)^2 : ℚ) : ℝ) := Rat.cast_le.mpr h
    push_cast at h'
    exact h'
  rw [← toComplex_sq_norm] at hr
  have hn : ‖toComplex v‖ ≤ 69/50 := le_of_sq_le_sq hr (by norm_num)
  have hg := norm_sub_norm_le (periodDerivative (rowMod j) 81 (fun a => toComplex (rowValue j a)) (1/2+(t : ℂ)*I)) (toComplex v)
  change ‖_ - toComplex v‖ ≤ _ at he
  linarith

/-- Scaled rational logarithms for integer bases through 410. -/
def sampleLogs : Array ℤ := #[
  0, 0, 693147180, 1098612287, 1386294360, 1609437910, 1791759467, 1945910147, 2079441540, 2197224575,
  2302585090, 2397895270, 2484906647, 2564949355, 2639057327, 2708050198, 2772588720, 2833213341, 2890371755, 2944438976,
  2995732270, 3044522434, 3091042450, 3135494213, 3178053827, 3218875822, 3258096535, 3295836863, 3332204507, 3367295827,
  3401197378, 3433987201, 3465735900, 3496507558, 3526360521, 3555348058, 3583518935, 3610917909, 3637586156, 3663561642,
  3688879450, 3713572063, 3737669614, 3761200112, 3784189630, 3806662486, 3828641393, 3850147598, 3871201007, 3891820294,
  3912023002, 3931825629, 3951243715, 3970291910, 3988984043, 4007333181, 4025351687, 4043051264, 4060443007, 4077537440,
  4094344558, 4110873860, 4127134381, 4143134723, 4158883080, 4174387265, 4189654738, 4204692615, 4219507701, 4234106500,
  4248495238, 4262679873, 4276666115, 4290459437, 4304065089, 4317488109, 4330733336, 4343805417, 4356708822, 4369447848,
  4382026630, 4394449150, 4406719243, 4418840603, 4430816794, 4442651252, 4454347292, 4465908114, 4477336810, 4488636365,
  4499809666, 4510859502, 4521788573, 4532599489, 4543294778, 4553876887, 4564348187, 4574710974, 4584967474, 4595119846,
  4605170182, 4615120512, 4624972809, 4634728984, 4644390895, 4653960346, 4663439090, 4672828830, 4682131223, 4691347878,
  4700480361, 4709530197, 4718498867, 4727387814, 4736198444, 4744932124, 4753590187, 4762173930, 4770684620, 4779123489,
  4787491738, 4795790541, 4804021040, 4812184351, 4820281561, 4828313733, 4836281903, 4844187082, 4852030260, 4859812399,
  4867534445, 4875197318, 4882801918, 4890349123, 4897839795, 4905274773, 4912654881, 4919980921, 4927253680, 4934473928,
  4941642418, 4948759885, 4955827053, 4962844625, 4969813295, 4976733737, 4983606617, 4990432582, 4997212269, 5003946301,
  5010635289, 5017279832, 5023880516, 5030437916, 5036952597, 5043425112, 5049856002, 5056245800, 5062595028, 5068904197,
  5075173810, 5081404360, 5087596330, 5093750196, 5099866423, 5105945469, 5111987783, 5117993807, 5123963974, 5129898710,
  5135798432, 5141663552, 5147494472, 5153291590, 5159055294, 5164785969, 5170483990, 5176149728, 5181783545, 5187385801,
  5192956846, 5198497026, 5204006682, 5209486148, 5214935753, 5220355820, 5225746669, 5231108612, 5236441958, 5241747010,
  5247024067, 5252273423, 5257495367, 5262690184, 5267858154, 5272999554, 5278114654, 5283203724, 5288267026, 5293304820,
  5298317362, 5303304903, 5308267692, 5313205974, 5318119989, 5323009974, 5327876164, 5332718788, 5337538075, 5342334247,
  5347107526, 5351858128, 5356586270, 5361292161, 5365976010, 5370638023, 5375278403, 5379897349, 5384495058, 5389071725,
  5393627541, 5398162697, 5402677377, 5407171766, 5411646047, 5416100397, 5420534994, 5424950013, 5429345624, 5433721999,
  5438079304, 5442417706, 5446737367, 5451038449, 5455321110, 5459585509, 5463831800, 5468060136, 5472270669, 5476463547,
  5480638918, 5484796929, 5488937721, 5493061438, 5497168220, 5501258206, 5505331531, 5509388332, 5513428741, 5517452891,
  5521460913, 5525452934, 5529429083, 5533389484, 5537334262, 5541263540, 5545177440, 5549076079, 5552959579, 5556828056,
  5560681625, 5564520402, 5568344498, 5572154027, 5575949098, 5579729820, 5583496303, 5587248653, 5590986975, 5594711374,
  5598421953, 5602118815, 5605802061, 5609471790, 5613128101, 5616771092, 5620400860, 5624017501, 5627621108, 5631211776,
  5634789598, 5638354664, 5641907065, 5645446892, 5648974233, 5652489175, 5655991805, 5659482210, 5662960475, 5666426683,
  5669880917, 5673323262, 5676753797, 5680172603, 5683579762, 5686975351, 5690359449, 5693732133, 5697093481, 5700443568,
  5703782469, 5707110259, 5710427012, 5713732800, 5717027696, 5720311771, 5723585096, 5726847742, 5730099777, 5733341271,
  5736572292, 5739792907, 5743003182, 5746203185, 5749392980, 5752572633, 5755742208, 5758901768, 5762051377, 5765191097,
  5768320990, 5771441118, 5774551540, 5777652318, 5780743510, 5783825177, 5786897376, 5789960165, 5793013603, 5796057745,
  5799092649, 5802118370, 5805134963, 5808142484, 5811140987, 5814130526, 5817111154, 5820082925, 5823045890, 5826000102,
  5828945612, 5831882472, 5834810732, 5837730442, 5840641652, 5843544411, 5846438770, 5849324774, 5852202474, 5855071917,
  5857933149, 5860786218, 5863631170, 5866468051, 5869296908, 5872117784, 5874930725, 5877735776, 5880532981, 5883322383,
  5886104026, 5888877953, 5891644206, 5894402829, 5897153862, 5899897348, 5902633328, 5905361843, 5908082933, 5910796639,
  5913503000, 5916202057, 5918893849, 5921578414, 5924255792, 5926926020, 5929589138, 5932245182, 5934894190, 5937536200,
  5940171247, 5942799370, 5945420603, 5948034984, 5950642547, 5953243329, 5955837364, 5958424687, 5961005334, 5963579338,
  5966146734, 5968707554, 5971261834, 5973809606, 5976350904, 5978885759, 5981414206, 5983936275, 5986452000, 5988961411,
  5991464542, 5993961422, 5996452083, 5998936556, 6001414872, 6003887062, 6006353154, 6008813180, 6011267169, 6013715151,
  6016157154]

/-- Read the integer numerator of a logarithm center. -/
def logInteger (n : ℕ) : ℤ := sampleLogs[n]?.getD 0

/-- Read the logarithm as a rational with denominator one billion. -/
def scaledLog (b : ℕ) : ℚ := (logInteger b : ℚ)/10^9

/-- Multiply two Gaussian integers in coordinates. -/
def gaussianMulInt (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)

/-- Square a Gaussian integer in coordinates. -/
def gaussianSquareInt (a : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*a.1-a.2*a.2, 2*a.1*a.2)

/-- The common denominator of a scaled exponent at a thousandth mesh point. -/
def taylorDivisor : ℕ := 128000*10^9

/-- Integer Horner coefficients for the degree nine Taylor polynomial. -/
def taylorCoefficients : List ℤ := (List.range 9).reverse.map
  (fun j => ((Nat.factorial 9 / Nat.factorial j * taylorDivisor^(9-j) : ℕ) : ℤ))

/-- Evaluate the scaled Taylor polynomial with integer numerators. -/
def gaussianHorner (z : ℤ × ℤ) : ℤ × ℤ :=
  taylorCoefficients.foldl (fun p c => let v := gaussianMulInt z p; (c+v.1,v.2)) (1,0)

/-- Compute the two rounded power coordinates with integer arithmetic. -/
def fastPowerNumerators (base height : ℕ) : ℤ × ℤ :=
  let l := logInteger base
  let z := gaussianHorner (-500*l, -(height : ℤ)*l)
  let d : ℤ := Nat.factorial 9 * taylorDivisor^9
  let a : ℤ × ℤ := (10^9*z.1/d, 10^9*z.2/d)
  let p := (gaussianSquareInt^[7]) a
  (10^9*p.1/(10^9)^128, 10^9*p.2/(10^9)^128)

/-- Restore the common denominator of the power coordinates. -/
def fastSamplePower (base height : ℕ) : GaussianQ :=
  let a := fastPowerNumerators base height
  ⟨a.1/10^9, a.2/10^9⟩

/-- The rational sample check with integer evaluation of the Taylor powers. -/
def fastSampleSquare (j : Fin 5) (m : ℕ) : ℚ :=
  squareNorm (derivativeCenter (rowMod j) (rowValue j) (fun n => fastSamplePower n m)
    scaledLog ((m : ℚ)/1000))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab finite arithmetic.
Integer Horner evaluation and seven Gaussian squarings give precisely the square norm
specified by the rational sample test. The identity holds at every thousandth mesh point. -/
theorem fastSample_square_eq (j : Fin 5) (m : ℕ) : fastSampleSquare j m = sampleSquare j ((m : ℚ)/1000) := by
  have data {n : ℕ} (hn : 0 < n) (hn' : n ≤ 410) :
      scaledLog n = logCenter n ∧ fastSamplePower n m = powerCenter n ((m : ℚ)/1000) := by
    have table : ∀ i : Fin 410, scaledLog (i.val+1) = logCenter (i.val+1) := by decide +kernel
    have hl := table (⟨n-1, by omega⟩ : Fin 410)
    change scaledLog (n-1+1) = logCenter (n-1+1) at hl
    rw [show n-1+1 = n by omega] at hl
    refine ⟨hl, ?_⟩
    let Q (v : ℤ × ℤ) : GaussianQ := ⟨(v.1 : ℚ),(v.2 : ℚ)⟩
    have hmul (a b : ℤ × ℤ) : Q (gaussianMulInt a b) = Q a * Q b := by
      ext <;> simp [Q,gaussianMulInt,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
    have hsquare (a : ℤ × ℤ) : Q (gaussianSquareInt a) = (Q a)^2 := by
      ext <;> simp [Q,gaussianSquareInt,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
    have hseven (a : ℤ × ℤ) : Q ((gaussianSquareInt^[7]) a) = (Q a)^128 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hsquare, ← pow_mul]
    let Z : ℤ × ℤ := (-500*logInteger n, -(m : ℤ)*logInteger n)
    let D : ℕ := taylorDivisor
    let A : ℕ := Nat.factorial 9 * D^9
    let z : GaussianQ := (1/(D : ℚ)) • Q Z
    have hr (a : ℤ × ℤ) (c : ℤ) : Q (c+a.1,a.2) = QuadraticAlgebra.C (c : ℚ) + Q a := by
      ext <;> simp [Q]
    have hhorner (a : ℤ × ℤ) (c : ℤ) :
        Q ((fun p c => let v := gaussianMulInt Z p; (c+v.1,v.2)) a c) =
          QuadraticAlgebra.C (c : ℚ) + Q Z * Q a := by
      rw [hr, hmul]
    have hpoly : Q (gaussianHorner Z) = (A : ℚ) • ∑ j ∈ Finset.range 10, ((j.factorial : ℚ)⁻¹) • z^j := by
      change Q (taylorCoefficients.foldl _ _) = _
      have hlist : taylorCoefficients = [
        9*(taylorDivisor : ℤ)^1, 72*(taylorDivisor : ℤ)^2, 504*(taylorDivisor : ℤ)^3,
        3024*(taylorDivisor : ℤ)^4, 15120*(taylorDivisor : ℤ)^5, 60480*(taylorDivisor : ℤ)^6,
        181440*(taylorDivisor : ℤ)^7, 362880*(taylorDivisor : ℤ)^8, 362880*(taylorDivisor : ℤ)^9] := by decide +kernel
      rw [hlist]
      simp only [List.foldl_cons, List.foldl_nil, hhorner]
      have hi {a b : GaussianQ} (h : toComplex a = toComplex b) : a = b := by
        ext
        · have h' := congrArg Complex.re h
          exact_mod_cast (by simpa [toComplex,QuadraticAlgebra.lift,Algebra.smul_def] using h' : (a.re : ℝ) = (b.re : ℝ))
        · have h' := congrArg Complex.im h
          exact_mod_cast (by simpa [toComplex,QuadraticAlgebra.lift,Algebra.smul_def] using h' : (a.im : ℝ) = (b.im : ℝ))
      apply hi
      have hm (r : ℚ) : toComplex (QuadraticAlgebra.C r) = (r : ℂ) := by
        simp [toComplex,QuadraticAlgebra.lift,Algebra.smul_def]
      have h1 : Q (1,0) = 1 := by rfl
      rw [h1]
      simp only [map_add,map_mul,map_pow,map_sum,map_smul,hm,z]
      norm_num [A,D,taylorDivisor,Nat.factorial,Finset.sum_range_succ,Algebra.smul_def]
      ring
    have hz : z = -(⟨1/2,(m : ℚ)/1000⟩ : GaussianQ)*QuadraticAlgebra.C (logCenter n/128) := by
      rw [← hl]; ext <;>
        simp [z,Z,D,Q,scaledLog,taylorDivisor,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
    have hbase : baseTaylor n ((m : ℚ)/1000) = (1/(A : ℚ)) • Q (gaussianHorner Z) := by
      rw [hpoly,smul_smul,one_div,inv_mul_cancel₀ (by norm_num [A,D,taylorDivisor,Nat.factorial]),one_smul]
      rw [hz]; rfl
    have hround (v : ℤ × ℤ) (d : ℕ) :
        roundGaussian ((1/(d : ℚ)) • Q v) =
          (1/(10^9 : ℚ)) • Q ((10^9*v.1)/(d : ℤ),(10^9*v.2)/(d : ℤ)) := by
      have hf (a : ℤ) : ⌊10^9*((1/(d : ℚ))*(a : ℚ))⌋ = (10^9*a)/(d : ℤ) := by
        rw [show (10^9 : ℚ)*((1/(d : ℚ))*(a : ℚ)) = ((10^9*a : ℤ) : ℚ)/(d : ℚ) by push_cast; ring]
        exact Rat.floor_intCast_div_natCast _ _
      have coord (a : ℤ) : round9 ((1/(d : ℚ))*(a : ℚ)) =
          (1/(10^9 : ℚ))*(((10^9*a)/(d : ℤ) : ℤ) : ℚ) := by rw [round9,hf]; ring
      ext
      · exact coord v.1
      · exact coord v.2
    let v := gaussianHorner Z
    let a : ℤ × ℤ := (10^9*v.1/(A : ℤ),10^9*v.2/(A : ℤ))
    have ha : roundGaussian (baseTaylor n ((m : ℚ)/1000)) = (1/(10^9 : ℚ)) • Q a := by
      rw [hbase,hround]
    rw [powerCenter,ha,smul_pow,← hseven]
    rw [show (1/(10^9 : ℚ))^128 = 1/(((10^9 : ℕ)^128 : ℕ) : ℚ) by norm_num]
    rw [hround]
    ext <;> simp [fastSamplePower,fastPowerNumerators,a,v,Z,A,D,Q] <;> ring
  have hq : rowMod j ≤ 5 := by fin_cases j <;> decide
  unfold fastSampleSquare sampleSquare
  congr 1
  unfold derivativeCenter
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ha1,haq⟩ := Finset.mem_Icc.mp ha
  congr 1
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro n hn
    have hm := Nat.mul_le_mul hq (Finset.mem_range.mp hn).le
    obtain ⟨hl,hp⟩ := data (n := rowMod j*n+a) (by omega) (by omega)
    dsimp only
    rw [hl,hp]
  · obtain ⟨hl,hp⟩ := data (n := rowMod j*81+a) (by omega) (by omega)
    dsimp only
    rw [hl,hp]

/-- The last fine mesh index in the closed panels of a character row. -/
def rowLastIndex (j : Fin 5) : ℕ := 200*(85/rowMod j-4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab derivative samples.
All five rows pass at the first five heights and at their final sampled height. -/
theorem edge_samples (j : Fin 5) :
    (∀ u : Fin 5, fastSampleSquare j (1000+u.val) ≤ (69/50)^2) ∧
      fastSampleSquare j (1000+rowLastIndex j) ≤ (69/50)^2 := by
  fin_cases j <;> constructor
  all_goals first | (intro u; fin_cases u <;> decide +kernel) | decide +kernel
private theorem sum_pair_gaussian {ι : Type*} (s : Finset ι) (f g : ι → ℚ) :
    (∑ i ∈ s, (⟨f i, g i⟩ : GaussianQ)) = ⟨∑ i ∈ s, f i, ∑ i ∈ s, g i⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
      rfl

private theorem negC_mul_mk (r x y : ℚ) :
    -(QuadraticAlgebra.C r) * (⟨x, y⟩ : GaussianQ) = ⟨-r*x, -r*y⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private theorem mul_mk_mk (a b c d : ℚ) :
    (⟨a, b⟩ : GaussianQ) * ⟨c, d⟩ = ⟨a*c - b*d, a*d + b*c⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private theorem inner_sum_eq (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (q a : ℕ) :
    (∑ n ∈ Finset.range 81, -(QuadraticAlgebra.C ((L (q*n+a) : ℚ)/10^9)) *
      (⟨((P (q*n+a)).1 : ℚ)/10^9, ((P (q*n+a)).2 : ℚ)/10^9⟩ : GaussianQ))
    = ⟨ -(∑ n ∈ Finset.range 81, (L (q*n+a) : ℚ) * ((P (q*n+a)).1 : ℚ)) / 10^18,
        -(∑ n ∈ Finset.range 81, (L (q*n+a) : ℚ) * ((P (q*n+a)).2 : ℚ)) / 10^18 ⟩ := by
  have hterm : ∀ n : ℕ, -(QuadraticAlgebra.C ((L (q*n+a) : ℚ)/10^9)) *
      (⟨((P (q*n+a)).1 : ℚ)/10^9, ((P (q*n+a)).2 : ℚ)/10^9⟩ : GaussianQ)
      = ⟨ -((L (q*n+a) : ℚ) * ((P (q*n+a)).1 : ℚ)) / 10^18,
          -((L (q*n+a) : ℚ) * ((P (q*n+a)).2 : ℚ)) / 10^18 ⟩ := by
    intro n
    rw [negC_mul_mk]
    congr 1 <;> ring
  simp only [hterm]
  rw [sum_pair_gaussian]
  congr 1
  · rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  · rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

private theorem coeff_325 (L : ℕ → ℤ) (m : ℕ) :
    (let Dm : ℚ := 250000 + (m : ℚ)^2;
     let C1 : ℚ := -(L 325 : ℚ) *
        (-6000*(325:ℚ)^2*Dm*10^6 + 24000*325*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2 : ℚ := -(L 325 : ℚ) *
        (-12000*(325:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^9*(m:ℚ));
     -(QuadraticAlgebra.C ((L 325 : ℚ)/10^9)) * endCoefficient (81 + (1:ℚ)/4) ((m:ℚ)/1000)
       + endpointSlope (81 + (1:ℚ)/4) ((m:ℚ)/1000)
       = ⟨ C1 / (10^9 * 48000 * 325 * Dm^2), C2 / (10^9 * 48000 * 325 * Dm^2) ⟩) := by
  dsimp only
  ext <;> dsimp only [endCoefficient, endpointSlope] <;>
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, pow_two]
  all_goals field_simp
  all_goals ring

private theorem coeff_327 (L : ℕ → ℤ) (m : ℕ) :
    (let Dm : ℚ := 250000 + (m : ℚ)^2;
     let C1 : ℚ := -(L 327 : ℚ) *
        (-6000*(327:ℚ)^2*Dm*10^6 + 24000*327*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2 : ℚ := -(L 327 : ℚ) *
        (-12000*(327:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^9*(m:ℚ));
     -(QuadraticAlgebra.C ((L 327 : ℚ)/10^9)) * endCoefficient (81 + (3:ℚ)/4) ((m:ℚ)/1000)
       + endpointSlope (81 + (3:ℚ)/4) ((m:ℚ)/1000)
       = ⟨ C1 / (10^9 * 48000 * 327 * Dm^2), C2 / (10^9 * 48000 * 327 * Dm^2) ⟩) := by
  dsimp only
  ext <;> dsimp only [endCoefficient, endpointSlope] <;>
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, pow_two]
  all_goals field_simp
  all_goals ring

private theorem derivativeCenter_one_coords (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    derivativeCenter 4 (rowValue 1)
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000) =
    (let Dm : ℚ := 250000 + (m : ℚ)^2;
     let K1 : ℚ := 48000 * 325 * Dm^2;
     let K3 : ℚ := 48000 * 327 * Dm^2;
     let Den : ℚ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+1) : ℚ) * ((P (4*n+1)).1 : ℚ);
     let SB1 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+1) : ℚ) * ((P (4*n+1)).2 : ℚ);
     let SA3 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+3) : ℚ) * ((P (4*n+3)).1 : ℚ);
     let SB3 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+3) : ℚ) * ((P (4*n+3)).2 : ℚ);
     let C1_1 : ℚ := -(L 325 : ℚ) * (-6000*(325:ℚ)^2*Dm*10^6 + 24000*325*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2_1 : ℚ := -(L 325 : ℚ) * (-12000*(325:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^9*(m:ℚ));
     let C1_3 : ℚ := -(L 327 : ℚ) * (-6000*(327:ℚ)^2*Dm*10^6 + 24000*327*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2_3 : ℚ := -(L 327 : ℚ) * (-12000*(327:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^9*(m:ℚ));
     let A1 : ℚ := ((P 325).1 : ℚ);
     let B1 : ℚ := ((P 325).2 : ℚ);
     let A3 : ℚ := ((P 327).1 : ℚ);
     let B3 : ℚ := ((P 327).2 : ℚ);
     let TR : ℚ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℚ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     ⟨ TR / Den, TI / Den ⟩) := by
  dsimp only
  unfold derivativeCenter
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3+1),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2+1),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1+1)]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [show rowValue 1 4 = 0 by decide, show rowValue 1 3 = -1 by decide,
      show rowValue 1 2 = 0 by decide, show rowValue 1 1 = 1 by decide]
  simp only [zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  rw [inner_sum_eq P L 4 1, inner_sum_eq P L 4 3]
  have hb1 : (4*81+1 : ℕ) = 325 := by norm_num
  have hb3 : (4*81+(2+1) : ℕ) = 327 := by norm_num
  have hx1 : (81 + (((1:ℕ) : ℚ) / ((4:ℕ) : ℚ)) : ℚ) = 81 + (1:ℚ)/4 := by norm_num
  have hx3 : (81 + (((2+1:ℕ) : ℚ) / ((4:ℕ) : ℚ)) : ℚ) = 81 + (3:ℚ)/4 := by norm_num
  simp only [hb1, hb3, hx1, hx3]
  rw [coeff_325 L m, coeff_327 L m]
  ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
  all_goals field_simp
  all_goals ring


private theorem derivativeCenter_congr (q : ℕ) (w : ℕ → GaussianQ) (P Q : ℕ → ℤ × ℤ) (L M : ℕ → ℤ)
    (t : ℚ)
    (hP : ∀ n ≤ 82*q, P n = Q n) (hL : ∀ n ≤ 82*q, L n = M n) :
    derivativeCenter q w
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) t =
    derivativeCenter q w
      (fun n => (⟨((Q n).1 : ℚ)/10^9, ((Q n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (M n : ℚ)/10^9) t := by
  unfold derivativeCenter
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
  refine congrArg (fun z => w a * z) ?_
  dsimp only
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro n hn
    have hn80 : n ≤ 80 := by
      have := Finset.mem_range.mp hn; omega
    have hb : q*n+a ≤ 82*q := by
      calc q*n+a ≤ q*80+q := add_le_add (Nat.mul_le_mul_left q hn80) haq
        _ = 81*q := by ring
        _ ≤ 82*q := by
            calc 81*q ≤ 82*q := Nat.mul_le_mul_right q (by norm_num)
              _ = 82*q := rfl
    rw [hP _ hb, hL _ hb]
  · have hb : q*81+a ≤ 82*q := by
      calc q*81+a ≤ q*81+q := add_le_add (le_refl (q*81)) haq
        _ = 82*q := by ring
    rw [hP _ hb, hL _ hb]

private theorem rat_sq_sum_le_iff (a b D : ℤ) (hD : 0 < D) :
    (((a : ℚ) / (D : ℚ))^2 + ((b : ℚ) / (D : ℚ))^2 ≤ (69/50)^2) ↔
      2500 * (a^2 + b^2) ≤ 4761 * D^2 := by
  have hD2 : (0 : ℚ) < (D : ℚ)^2 := by
    have : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    positivity
  have he : ((a : ℚ) / (D : ℚ))^2 + ((b : ℚ) / (D : ℚ))^2
      = (((a : ℚ)^2 + (b : ℚ)^2)) / (D : ℚ)^2 := by ring
  rw [he, div_le_iff₀ hD2]
  have h69 : (2500 : ℚ) * ((69 : ℚ)/50)^2 = 4761 := by norm_num
  constructor
  · intro h
    have h2 : (2500 : ℚ) * ((a : ℚ)^2 + (b : ℚ)^2) ≤ (2500 : ℚ) * ((69 : ℚ)/50)^2 * (D : ℚ)^2 := by
      nlinarith [h, h69]
    have h3 : (((2500 * (a^2 + b^2) : ℤ)) : ℚ) ≤ (((4761 * D^2 : ℤ)) : ℚ) := by
      push_cast
      rw [← h69]
      linarith [h2]
    exact_mod_cast h3
  · intro h
    have h2 : (((2500 * (a^2 + b^2) : ℤ)) : ℚ) ≤ (((4761 * D^2 : ℤ)) : ℚ) := by exact_mod_cast h
    push_cast at h2
    have h69' : ((69 : ℚ)/50)^2 = (4761 : ℚ)/2500 := by norm_num
    rw [h69']
    nlinarith [h2]

private theorem formula_casts (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    (let Dm : ℚ := 250000 + (m : ℚ)^2;
     let K1 : ℚ := 48000 * 325 * Dm^2;
     let K3 : ℚ := 48000 * 327 * Dm^2;
     let Den : ℚ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+1) : ℚ) * ((P (4*n+1)).1 : ℚ);
     let SB1 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+1) : ℚ) * ((P (4*n+1)).2 : ℚ);
     let SA3 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+3) : ℚ) * ((P (4*n+3)).1 : ℚ);
     let SB3 : ℚ := ∑ n ∈ Finset.range 81, (L (4*n+3) : ℚ) * ((P (4*n+3)).2 : ℚ);
     let C1_1 : ℚ := -(L 325 : ℚ) * (-6000*(325:ℚ)^2*Dm*10^6 + 24000*325*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2_1 : ℚ := -(L 325 : ℚ) * (-12000*(325:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(325:ℚ)^2*10^9*(m:ℚ));
     let C1_3 : ℚ := -(L 327 : ℚ) * (-6000*(327:ℚ)^2*Dm*10^6 + 24000*327*Dm^2 + 8000*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^6*(250000 - (m:ℚ)^2) + 16000*Dm^2);
     let C2_3 : ℚ := -(L 327 : ℚ) * (-12000*(327:ℚ)^2*(m:ℚ)*1000*Dm + 16*(m:ℚ)*Dm^2)
        + 10^9 * (-12000*(327:ℚ)^2*10^9*(m:ℚ));
     let A1 : ℚ := ((P 325).1 : ℚ);
     let B1 : ℚ := ((P 325).2 : ℚ);
     let A3 : ℚ := ((P 327).1 : ℚ);
     let B3 : ℚ := ((P 327).2 : ℚ);
     let TR : ℚ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℚ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     (TR, TI, Den)) =
    (let z : ℤ × ℤ × ℤ := (let Dm : ℤ := 250000 + (m : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     (TR, TI, Den));
     (((z.1 : ℤ) : ℚ), ((z.2.1 : ℤ) : ℚ), ((z.2.2 : ℤ) : ℚ))) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals push_cast
  all_goals ring

private theorem fastSampleSquare_one_le_iff_gen (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ)
    (hP : ∀ n ≤ 410, P n = fastPowerNumerators n m)
    (hL : ∀ n ≤ 410, L n = logInteger n) :
    fastSampleSquare 1 m ≤ (69/50)^2 ↔
    (let Dm : ℤ := 250000 + (m : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  have hrow : rowMod 1 = 4 := by decide
  have hsc : scaledLog = (fun n => (logInteger n : ℚ)/10^9) := rfl
  have h1 : fastSampleSquare 1 m = squareNorm (derivativeCenter 4 (rowValue 1)
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000)) := by
    unfold fastSampleSquare
    simp only [fastSamplePower, hrow, hsc]
    rw [← derivativeCenter_congr 4 (rowValue 1) P (fun n => fastPowerNumerators n m) L logInteger ((m:ℚ)/1000)
      (fun n hn => hP n (by omega)) (fun n hn => hL n (by omega))]
  rw [h1, derivativeCenter_one_coords]
  dsimp only
  simp only [squareNorm]
  have hcast := formula_casts P L m
  dsimp only at hcast
  have hTR := congrArg (fun z : ℚ × ℚ × ℚ => z.1) hcast
  have hTI := congrArg (fun z : ℚ × ℚ × ℚ => z.2.1) hcast
  have hDE := congrArg (fun z : ℚ × ℚ × ℚ => z.2.2) hcast
  dsimp only at hTR hTI hDE
  rw [hTR, hTI, hDE]
  have hDen : 0 < (10^18 * 48000 * 325 * 327 * (250000 + (m:ℤ)^2)^2 : ℤ) := by positivity
  exact rat_sq_sum_le_iff _ _ _ hDen

private theorem fastPowerNumerators_eq_fast
    (logBits : ℕ) (coeffs : List ℤ) (d p128 : ℤ)
    (hl : ∀ n ≤ 410, logInteger n = (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ))
    (hc : taylorCoefficients = coeffs)
    (hd : (Nat.factorial 9 : ℤ) * (taylorDivisor : ℤ)^9 = d)
    (hp : (10^9 : ℤ)^128 = p128)
    (b h : ℕ) (hb : b ≤ 410) :
    fastPowerNumerators b h =
      (let l : ℤ := (((logBits / 2^(36*b)) % 2^36 : ℕ) : ℤ);
       let z0 : ℤ × ℤ := (-500*l, -(h : ℤ)*l);
       let z : ℤ × ℤ := coeffs.foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0);
       let a : ℤ × ℤ := (10^9*z.1/d, 10^9*z.2/d);
       let p : ℤ × ℤ := (gaussianSquareInt^[7]) a;
       (10^9*p.1/p128, 10^9*p.2/p128)) := by
  simp only [fastPowerNumerators, gaussianHorner, hl b hb, hc, hd, hp]

private theorem fastSampleSquare_one_le_iff_lit
    (logBits : ℕ) (coeffs : List ℤ) (d p128 : ℤ)
    (hl : ∀ n ≤ 410, logInteger n = (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ))
    (hc : taylorCoefficients = coeffs)
    (hd : (Nat.factorial 9 : ℤ) * (taylorDivisor : ℤ)^9 = d)
    (hp : (10^9 : ℤ)^128 = p128)
    (m : ℕ) :
    fastSampleSquare 1 m ≤ (69/50)^2 ↔
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := (((logBits / 2^(36*b)) % 2^36 : ℕ) : ℤ);
         let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l);
         let z : ℤ × ℤ := coeffs.foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0);
         let a : ℤ × ℤ := (10^9*z.1/d, 10^9*z.2/d);
         let q : ℤ × ℤ := (gaussianSquareInt^[7]) a;
         (10^9*q.1/p128, 10^9*q.2/p128));
     let L : ℕ → ℤ := fun n => (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + (m : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  have hgen := fastSampleSquare_one_le_iff_gen (fun b =>
        (let l : ℤ := (((logBits / 2^(36*b)) % 2^36 : ℕ) : ℤ);
         let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l);
         let z : ℤ × ℤ := coeffs.foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0);
         let a : ℤ × ℤ := (10^9*z.1/d, 10^9*z.2/d);
         let q : ℤ × ℤ := (gaussianSquareInt^[7]) a;
         (10^9*q.1/p128, 10^9*q.2/p128)))
      (fun n => (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ)) m
      (fun n hn => (fastPowerNumerators_eq_fast logBits coeffs d p128 hl hc hd hp n m hn).symm)
      (fun n hn => (hl n hn).symm)
  exact hgen


private theorem w813_hl : ∀ n ≤ 410, logInteger n = (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ) := by
  intro n hn
  interval_cases n <;> decide +kernel

private theorem w813_hc : taylorCoefficients = [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] := by decide +kernel
private theorem w813_hd : (Nat.factorial 9 : ℤ) * (taylorDivisor : ℤ)^9 = 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem w813_hp : (10^9 : ℤ)^128 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by norm_num

private theorem red_fast_eq (logBits : ℕ) (coeffs : List ℤ) (d p128 : ℤ) (m : ℕ) :
    ((let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := (((logBits / 2^(36*b)) % 2^36 : ℕ) : ℤ);
         let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l);
         let z : ℤ × ℤ := coeffs.foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0);
         let a : ℤ × ℤ := (10^9*z.1/d, 10^9*z.2/d);
         let q : ℤ × ℤ := (gaussianSquareInt^[7]) a;
         (10^9*q.1/p128, 10^9*q.2/p128));
     let L : ℕ → ℤ := fun n => (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + (m : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+1) * (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, L (4*n+3) * (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2)) =
    ((let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((logBits / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg (m : ℤ)) l);
         let z : ℤ × ℤ := coeffs.foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) d, Int.ediv (Int.mul (10^9) z.2) d);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) p128, Int.ediv (Int.mul (10^9) q.2) p128));
     let L : ℕ → ℤ := fun n => (((logBits / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + (m : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - (m:ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*(m:ℤ)*1000*Dm + 16*(m:ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*(m:ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2)) := by
  rfl


private theorem fastPowerNumerators_eq_compact_r4x7n (L : ℕ → ℤ) (b h : ℕ)
    (hL : L b = logInteger b) :
    fastPowerNumerators b h =
      ((let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(h : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) := by
  simp only [fastPowerNumerators, gaussianHorner, w813_hc, w813_hd, w813_hp]
  rw [hL]
private theorem endc406_r4x7n (L : ℕ → ℤ) (m : ℕ) :
    -(QuadraticAlgebra.C ((L 406 : ℚ) / 10^9)) * endCoefficient (81 + ((1 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000) + endpointSlope (81 + ((1 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000)
    = (let Dm : ℤ := 250000 + (m : ℤ)^2; let C1 : ℤ := -(L 406) * (-406^2 * 4800000000 * Dm + 24000 * 406 * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * 406^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2);
       let C2 : ℤ := -(L 406) * (-9600 * 1000 * 406^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * 406^2 * (m : ℤ));
       ⟨(C1 : ℚ) / ((10^9 * 48000 * 406 * Dm^2 : ℤ) : ℚ), (C2 : ℚ) / ((10^9 * 48000 * 406 * Dm^2 : ℤ) : ℚ)⟩) := by
  dsimp only
  ext <;> simp only [endCoefficient, endpointSlope, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two] <;> push_cast <;> field_simp <;> ring
private theorem endc407_r4x7n (L : ℕ → ℤ) (m : ℕ) :
    -(QuadraticAlgebra.C ((L 407 : ℚ) / 10^9)) * endCoefficient (81 + ((2 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000) + endpointSlope (81 + ((2 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000)
    = (let Dm : ℤ := 250000 + (m : ℤ)^2; let C1 : ℤ := -(L 407) * (-407^2 * 4800000000 * Dm + 24000 * 407 * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * 407^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2);
       let C2 : ℤ := -(L 407) * (-9600 * 1000 * 407^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * 407^2 * (m : ℤ));
       ⟨(C1 : ℚ) / ((10^9 * 48000 * 407 * Dm^2 : ℤ) : ℚ), (C2 : ℚ) / ((10^9 * 48000 * 407 * Dm^2 : ℤ) : ℚ)⟩) := by
  dsimp only
  ext <;> simp only [endCoefficient, endpointSlope, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two] <;> push_cast <;> field_simp <;> ring
private theorem endc408_r4x7n (L : ℕ → ℤ) (m : ℕ) :
    -(QuadraticAlgebra.C ((L 408 : ℚ) / 10^9)) * endCoefficient (81 + ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000) + endpointSlope (81 + ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000)
    = (let Dm : ℤ := 250000 + (m : ℤ)^2; let C1 : ℤ := -(L 408) * (-408^2 * 4800000000 * Dm + 24000 * 408 * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * 408^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2);
       let C2 : ℤ := -(L 408) * (-9600 * 1000 * 408^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * 408^2 * (m : ℤ));
       ⟨(C1 : ℚ) / ((10^9 * 48000 * 408 * Dm^2 : ℤ) : ℚ), (C2 : ℚ) / ((10^9 * 48000 * 408 * Dm^2 : ℤ) : ℚ)⟩) := by
  dsimp only
  ext <;> simp only [endCoefficient, endpointSlope, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two] <;> push_cast <;> field_simp <;> ring
private theorem endc409_r4x7n (L : ℕ → ℤ) (m : ℕ) :
    -(QuadraticAlgebra.C ((L 409 : ℚ) / 10^9)) * endCoefficient (81 + ((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000) + endpointSlope (81 + ((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ((m : ℚ) / 1000)
    = (let Dm : ℤ := 250000 + (m : ℤ)^2; let C1 : ℤ := -(L 409) * (-409^2 * 4800000000 * Dm + 24000 * 409 * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * 409^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2);
       let C2 : ℤ := -(L 409) * (-9600 * 1000 * 409^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * 409^2 * (m : ℤ));
       ⟨(C1 : ℚ) / ((10^9 * 48000 * 409 * Dm^2 : ℤ) : ℚ), (C2 : ℚ) / ((10^9 * 48000 * 409 * Dm^2 : ℤ) : ℚ)⟩) := by
  dsimp only
  ext <;> simp only [endCoefficient, endpointSlope, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two] <;> push_cast <;> field_simp <;> ring
private theorem comb2_r4x7n (Dm : ℚ) (A1 : ℚ) (B1 : ℚ) (SA1 : ℚ) (SB1 : ℚ) (A2 : ℚ) (B2 : ℚ) (SA2 : ℚ) (SB2 : ℚ) (A3 : ℚ) (B3 : ℚ) (SA3 : ℚ) (SB3 : ℚ) (A4 : ℚ) (B4 : ℚ) (SA4 : ℚ) (SB4 : ℚ) (C1_1 : ℚ) (C1_2 : ℚ) (C1_3 : ℚ) (C1_4 : ℚ) (C2_1 : ℚ) (C2_2 : ℚ) (C2_3 : ℚ) (C2_4 : ℚ) (hDm : 0 < Dm) :
    (let t1 : GaussianQ := ⟨-(SA1) / 10^18, -(SB1) / 10^18⟩ + ⟨((A1) / 10^9), ((B1) / 10^9)⟩ * ⟨((C1_1) / (19488000000000000 * Dm^2)), ((C2_1) / (19488000000000000 * Dm^2))⟩;
     let t2 : GaussianQ := ⟨-(SA2) / 10^18, -(SB2) / 10^18⟩ + ⟨((A2) / 10^9), ((B2) / 10^9)⟩ * ⟨((C1_2) / (19536000000000000 * Dm^2)), ((C2_2) / (19536000000000000 * Dm^2))⟩;
     let t3 : GaussianQ := ⟨-(SA3) / 10^18, -(SB3) / 10^18⟩ + ⟨((A3) / 10^9), ((B3) / 10^9)⟩ * ⟨((C1_3) / (19584000000000000 * Dm^2)), ((C2_3) / (19584000000000000 * Dm^2))⟩;
     let t4 : GaussianQ := ⟨-(SA4) / 10^18, -(SB4) / 10^18⟩ + ⟨((A4) / 10^9), ((B4) / 10^9)⟩ * ⟨((C1_4) / (19632000000000000 * Dm^2)), ((C2_4) / (19632000000000000 * Dm^2))⟩;
     1 * t1 + (-1) * t2 + (-1) * t3 + 1 * t4)
    = (let TR : ℚ := (-SA1 * (19488000 * Dm^2) + (A1 * C1_1 - B1 * C2_1)) * 67916904 - (-SA2 * (19536000 * Dm^2) + (A2 * C1_2 - B2 * C2_2)) * 67750032 - (-SA3 * (19584000 * Dm^2) + (A3 * C1_3 - B3 * C2_3)) * 67583978 + (-SA4 * (19632000 * Dm^2) + (A4 * C1_4 - B4 * C2_4)) * 67418736; let TI : ℚ := (-SB1 * (19488000 * Dm^2) + (A1 * C2_1 + B1 * C1_1)) * 67916904 - (-SB2 * (19536000 * Dm^2) + (A2 * C2_2 + B2 * C1_2)) * 67750032 - (-SB3 * (19584000 * Dm^2) + (A3 * C2_3 + B3 * C1_3)) * 67583978 + (-SB4 * (19632000 * Dm^2) + (A4 * C2_4 + B4 * C1_4)) * 67418736; let Den : ℚ := 1323564625152000000000000000000000 * Dm^2; ⟨TR / Den, TI / Den⟩) := by
  dsimp only
  ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two]
  all_goals field_simp [ne_of_gt hDm]
  all_goals ring
private theorem coords2_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    derivativeCenter 5 (rowValue 2) (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ)) (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000) =
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Nr 2 - Nr 3 + Nr 4; let TI : ℤ := Ni 1 - Ni 2 - Ni 3 + Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     ⟨(TR : ℚ) / (Den : ℚ), (TI : ℚ) / (Den : ℚ)⟩) := by
  dsimp only
  unfold derivativeCenter
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1+1)]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [show rowValue 2 5 = 0 by decide, show rowValue 2 4 = 1 by decide, show rowValue 2 3 = -1 by decide, show rowValue 2 2 = -1 by decide, show rowValue 2 1 = 1 by decide]
  simp only [zero_mul, add_zero]
  rw [inner_sum_eq P L 5 1, inner_sum_eq P L 5 2, inner_sum_eq P L 5 3, inner_sum_eq P L 5 4]
  rw [endc406_r4x7n L m, endc407_r4x7n L m, endc408_r4x7n L m, endc409_r4x7n L m]
  try dsimp only
  push_cast
  refine (comb2_r4x7n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_).trans ?_
  · first | positivity | nlinarith [sq_nonneg (m : ℚ), sq_nonneg ((m : ℤ) : ℚ)]
  · rfl
private theorem fastSampleSquare_le_iff_gen2_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ)
    (hP : ∀ n ≤ 410, P n = fastPowerNumerators n m)
    (hL : ∀ n ≤ 410, L n = logInteger n) :
    fastSampleSquare 2 m ≤ (69/50)^2 ↔
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Nr 2 - Nr 3 + Nr 4; let TI : ℤ := Ni 1 - Ni 2 - Ni 3 + Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  have hrow : rowMod 2 = 5 := by decide
  have hsc : scaledLog = (fun n => (logInteger n : ℚ)/10^9) := rfl
  have h1 : fastSampleSquare 2 m = squareNorm (derivativeCenter 5 (rowValue 2)
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000)) := by
    unfold fastSampleSquare
    simp only [fastSamplePower, hrow, hsc]
    rw [← derivativeCenter_congr 5 (rowValue 2) P (fun n => fastPowerNumerators n m) L logInteger ((m:ℚ)/1000)
      (fun n hn => hP n (by omega)) (fun n hn => hL n (by omega))]
  rw [h1, coords2_r4x7n]
  dsimp only
  simp only [squareNorm]
  exact rat_sq_sum_le_iff _ _ _ (by positivity)
set_option maxHeartbeats 0 in
private theorem row2_le_iff_r4x7n (m : ℕ) :
    fastSampleSquare 2 m ≤ (69/50)^2 ↔
    (let L : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ));
     let P : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Nr 2 - Nr 3 + Nr 4; let TI : ℤ := Ni 1 - Ni 2 - Ni 3 + Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2)) := by
  let Lf : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ))
  let Pf : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := Lf b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
  have h := fastSampleSquare_le_iff_gen2_r4x7n Pf Lf m
    (fun n hn => by
      have hL : Lf n = logInteger n := by
        dsimp only [Lf]
        exact (w813_hl n (by omega)).symm
      dsimp only [Pf]
      exact (fastPowerNumerators_eq_compact_r4x7n Lf n m hL).symm)
    (fun n hn => by
      dsimp only [Lf]
      exact (w813_hl n (by omega)).symm)
  dsimp only [Lf, Pf] at h
  dsimp only
  exact h
private theorem comb3_r4x7n (Dm : ℚ) (A1 : ℚ) (B1 : ℚ) (SA1 : ℚ) (SB1 : ℚ) (A2 : ℚ) (B2 : ℚ) (SA2 : ℚ) (SB2 : ℚ) (A3 : ℚ) (B3 : ℚ) (SA3 : ℚ) (SB3 : ℚ) (A4 : ℚ) (B4 : ℚ) (SA4 : ℚ) (SB4 : ℚ) (C1_1 : ℚ) (C1_2 : ℚ) (C1_3 : ℚ) (C1_4 : ℚ) (C2_1 : ℚ) (C2_2 : ℚ) (C2_3 : ℚ) (C2_4 : ℚ) (hDm : 0 < Dm) :
    (let t1 : GaussianQ := ⟨-(SA1) / 10^18, -(SB1) / 10^18⟩ + ⟨((A1) / 10^9), ((B1) / 10^9)⟩ * ⟨((C1_1) / (19488000000000000 * Dm^2)), ((C2_1) / (19488000000000000 * Dm^2))⟩;
     let t2 : GaussianQ := ⟨-(SA2) / 10^18, -(SB2) / 10^18⟩ + ⟨((A2) / 10^9), ((B2) / 10^9)⟩ * ⟨((C1_2) / (19536000000000000 * Dm^2)), ((C2_2) / (19536000000000000 * Dm^2))⟩;
     let t3 : GaussianQ := ⟨-(SA3) / 10^18, -(SB3) / 10^18⟩ + ⟨((A3) / 10^9), ((B3) / 10^9)⟩ * ⟨((C1_3) / (19584000000000000 * Dm^2)), ((C2_3) / (19584000000000000 * Dm^2))⟩;
     let t4 : GaussianQ := ⟨-(SA4) / 10^18, -(SB4) / 10^18⟩ + ⟨((A4) / 10^9), ((B4) / 10^9)⟩ * ⟨((C1_4) / (19632000000000000 * Dm^2)), ((C2_4) / (19632000000000000 * Dm^2))⟩;
     1 * t1 + ⟨(0 : ℚ), (1 : ℚ)⟩ * t2 + ⟨(0 : ℚ), (-1 : ℚ)⟩ * t3 + (-1) * t4)
    = (let TR : ℚ := (-SA1 * (19488000 * Dm^2) + (A1 * C1_1 - B1 * C2_1)) * 67916904 - (-SB2 * (19536000 * Dm^2) + (A2 * C2_2 + B2 * C1_2)) * 67750032 + (-SB3 * (19584000 * Dm^2) + (A3 * C2_3 + B3 * C1_3)) * 67583978 - (-SA4 * (19632000 * Dm^2) + (A4 * C1_4 - B4 * C2_4)) * 67418736; let TI : ℚ := (-SB1 * (19488000 * Dm^2) + (A1 * C2_1 + B1 * C1_1)) * 67916904 + (-SA2 * (19536000 * Dm^2) + (A2 * C1_2 - B2 * C2_2)) * 67750032 - (-SA3 * (19584000 * Dm^2) + (A3 * C1_3 - B3 * C2_3)) * 67583978 - (-SB4 * (19632000 * Dm^2) + (A4 * C2_4 + B4 * C1_4)) * 67418736; let Den : ℚ := 1323564625152000000000000000000000 * Dm^2; ⟨TR / Den, TI / Den⟩) := by
  dsimp only
  ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two]
  all_goals field_simp [ne_of_gt hDm]
  all_goals ring
private theorem coords3_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    derivativeCenter 5 (rowValue 3) (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ)) (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000) =
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Ni 2 + Ni 3 - Nr 4; let TI : ℤ := Ni 1 + Nr 2 - Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     ⟨(TR : ℚ) / (Den : ℚ), (TI : ℚ) / (Den : ℚ)⟩) := by
  dsimp only
  unfold derivativeCenter
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1+1)]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [show rowValue 3 5 = 0 by decide, show rowValue 3 4 = -1 by decide, show rowValue 3 3 = ⟨0, -1⟩ by decide, show rowValue 3 2 = ⟨0, 1⟩ by decide, show rowValue 3 1 = 1 by decide]
  simp only [zero_mul, add_zero]
  rw [inner_sum_eq P L 5 1, inner_sum_eq P L 5 2, inner_sum_eq P L 5 3, inner_sum_eq P L 5 4]
  rw [endc406_r4x7n L m, endc407_r4x7n L m, endc408_r4x7n L m, endc409_r4x7n L m]
  try dsimp only
  push_cast
  refine (comb3_r4x7n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_).trans ?_
  · first | positivity | nlinarith [sq_nonneg (m : ℚ), sq_nonneg ((m : ℤ) : ℚ)]
  · rfl
private theorem fastSampleSquare_le_iff_gen3_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ)
    (hP : ∀ n ≤ 410, P n = fastPowerNumerators n m)
    (hL : ∀ n ≤ 410, L n = logInteger n) :
    fastSampleSquare 3 m ≤ (69/50)^2 ↔
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Ni 2 + Ni 3 - Nr 4; let TI : ℤ := Ni 1 + Nr 2 - Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  have hrow : rowMod 3 = 5 := by decide
  have hsc : scaledLog = (fun n => (logInteger n : ℚ)/10^9) := rfl
  have h1 : fastSampleSquare 3 m = squareNorm (derivativeCenter 5 (rowValue 3)
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000)) := by
    unfold fastSampleSquare
    simp only [fastSamplePower, hrow, hsc]
    rw [← derivativeCenter_congr 5 (rowValue 3) P (fun n => fastPowerNumerators n m) L logInteger ((m:ℚ)/1000)
      (fun n hn => hP n (by omega)) (fun n hn => hL n (by omega))]
  rw [h1, coords3_r4x7n]
  dsimp only
  simp only [squareNorm]
  exact rat_sq_sum_le_iff _ _ _ (by positivity)
set_option maxHeartbeats 0 in
private theorem row3_le_iff_r4x7n (m : ℕ) :
    fastSampleSquare 3 m ≤ (69/50)^2 ↔
    (let L : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ));
     let P : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 - Ni 2 + Ni 3 - Nr 4; let TI : ℤ := Ni 1 + Nr 2 - Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2)) := by
  let Lf : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ))
  let Pf : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := Lf b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
  have h := fastSampleSquare_le_iff_gen3_r4x7n Pf Lf m
    (fun n hn => by
      have hL : Lf n = logInteger n := by
        dsimp only [Lf]
        exact (w813_hl n (by omega)).symm
      dsimp only [Pf]
      exact (fastPowerNumerators_eq_compact_r4x7n Lf n m hL).symm)
    (fun n hn => by
      dsimp only [Lf]
      exact (w813_hl n (by omega)).symm)
  dsimp only [Lf, Pf] at h
  dsimp only
  exact h
private theorem comb4_r4x7n (Dm : ℚ) (A1 : ℚ) (B1 : ℚ) (SA1 : ℚ) (SB1 : ℚ) (A2 : ℚ) (B2 : ℚ) (SA2 : ℚ) (SB2 : ℚ) (A3 : ℚ) (B3 : ℚ) (SA3 : ℚ) (SB3 : ℚ) (A4 : ℚ) (B4 : ℚ) (SA4 : ℚ) (SB4 : ℚ) (C1_1 : ℚ) (C1_2 : ℚ) (C1_3 : ℚ) (C1_4 : ℚ) (C2_1 : ℚ) (C2_2 : ℚ) (C2_3 : ℚ) (C2_4 : ℚ) (hDm : 0 < Dm) :
    (let t1 : GaussianQ := ⟨-(SA1) / 10^18, -(SB1) / 10^18⟩ + ⟨((A1) / 10^9), ((B1) / 10^9)⟩ * ⟨((C1_1) / (19488000000000000 * Dm^2)), ((C2_1) / (19488000000000000 * Dm^2))⟩;
     let t2 : GaussianQ := ⟨-(SA2) / 10^18, -(SB2) / 10^18⟩ + ⟨((A2) / 10^9), ((B2) / 10^9)⟩ * ⟨((C1_2) / (19536000000000000 * Dm^2)), ((C2_2) / (19536000000000000 * Dm^2))⟩;
     let t3 : GaussianQ := ⟨-(SA3) / 10^18, -(SB3) / 10^18⟩ + ⟨((A3) / 10^9), ((B3) / 10^9)⟩ * ⟨((C1_3) / (19584000000000000 * Dm^2)), ((C2_3) / (19584000000000000 * Dm^2))⟩;
     let t4 : GaussianQ := ⟨-(SA4) / 10^18, -(SB4) / 10^18⟩ + ⟨((A4) / 10^9), ((B4) / 10^9)⟩ * ⟨((C1_4) / (19632000000000000 * Dm^2)), ((C2_4) / (19632000000000000 * Dm^2))⟩;
     1 * t1 + ⟨(0 : ℚ), (-1 : ℚ)⟩ * t2 + ⟨(0 : ℚ), (1 : ℚ)⟩ * t3 + (-1) * t4)
    = (let TR : ℚ := (-SA1 * (19488000 * Dm^2) + (A1 * C1_1 - B1 * C2_1)) * 67916904 + (-SB2 * (19536000 * Dm^2) + (A2 * C2_2 + B2 * C1_2)) * 67750032 - (-SB3 * (19584000 * Dm^2) + (A3 * C2_3 + B3 * C1_3)) * 67583978 - (-SA4 * (19632000 * Dm^2) + (A4 * C1_4 - B4 * C2_4)) * 67418736; let TI : ℚ := (-SB1 * (19488000 * Dm^2) + (A1 * C2_1 + B1 * C1_1)) * 67916904 - (-SA2 * (19536000 * Dm^2) + (A2 * C1_2 - B2 * C2_2)) * 67750032 + (-SA3 * (19584000 * Dm^2) + (A3 * C1_3 - B3 * C2_3)) * 67583978 - (-SB4 * (19632000 * Dm^2) + (A4 * C2_4 + B4 * C1_4)) * 67418736; let Den : ℚ := 1323564625152000000000000000000000 * Dm^2; ⟨TR / Den, TI / Den⟩) := by
  dsimp only
  ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, pow_two]
  all_goals field_simp [ne_of_gt hDm]
  all_goals ring
private theorem coords4_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    derivativeCenter 5 (rowValue 4) (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ)) (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000) =
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 + Ni 2 - Ni 3 - Nr 4; let TI : ℤ := Ni 1 - Nr 2 + Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     ⟨(TR : ℚ) / (Den : ℚ), (TI : ℚ) / (Den : ℚ)⟩) := by
  dsimp only
  unfold derivativeCenter
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2+1), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1+1)]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [show rowValue 4 5 = 0 by decide, show rowValue 4 4 = -1 by decide, show rowValue 4 3 = ⟨0, 1⟩ by decide, show rowValue 4 2 = ⟨0, -1⟩ by decide, show rowValue 4 1 = 1 by decide]
  simp only [zero_mul, add_zero]
  rw [inner_sum_eq P L 5 1, inner_sum_eq P L 5 2, inner_sum_eq P L 5 3, inner_sum_eq P L 5 4]
  rw [endc406_r4x7n L m, endc407_r4x7n L m, endc408_r4x7n L m, endc409_r4x7n L m]
  try dsimp only
  push_cast
  refine (comb4_r4x7n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_).trans ?_
  · first | positivity | nlinarith [sq_nonneg (m : ℚ), sq_nonneg ((m : ℤ) : ℚ)]
  · rfl
private theorem fastSampleSquare_le_iff_gen4_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ)
    (hP : ∀ n ≤ 410, P n = fastPowerNumerators n m)
    (hL : ∀ n ≤ 410, L n = logInteger n) :
    fastSampleSquare 4 m ≤ (69/50)^2 ↔
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 + Ni 2 - Ni 3 - Nr 4; let TI : ℤ := Ni 1 - Nr 2 + Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  have hrow : rowMod 4 = 5 := by decide
  have hsc : scaledLog = (fun n => (logInteger n : ℚ)/10^9) := rfl
  have h1 : fastSampleSquare 4 m = squareNorm (derivativeCenter 5 (rowValue 4)
      (fun n => (⟨((P n).1 : ℚ)/10^9, ((P n).2 : ℚ)/10^9⟩ : GaussianQ))
      (fun n => (L n : ℚ)/10^9) ((m : ℚ)/1000)) := by
    unfold fastSampleSquare
    simp only [fastSamplePower, hrow, hsc]
    rw [← derivativeCenter_congr 5 (rowValue 4) P (fun n => fastPowerNumerators n m) L logInteger ((m:ℚ)/1000)
      (fun n hn => hP n (by omega)) (fun n hn => hL n (by omega))]
  rw [h1, coords4_r4x7n]
  dsimp only
  simp only [squareNorm]
  exact rat_sq_sum_le_iff _ _ _ (by positivity)
set_option maxHeartbeats 0 in
private theorem row4_le_iff_r4x7n (m : ℕ) :
    fastSampleSquare 4 m ≤ (69/50)^2 ↔
    (let L : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ));
     let P : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let TR : ℤ := Nr 1 + Ni 2 - Ni 3 - Nr 4; let TI : ℤ := Ni 1 - Nr 2 + Nr 3 - Ni 4; let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2)) := by
  let Lf : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ))
  let Pf : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := Lf b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
  have h := fastSampleSquare_le_iff_gen4_r4x7n Pf Lf m
    (fun n hn => by
      have hL : Lf n = logInteger n := by
        dsimp only [Lf]
        exact (w813_hl n (by omega)).symm
      dsimp only [Pf]
      exact (fastPowerNumerators_eq_compact_r4x7n Lf n m hL).symm)
    (fun n hn => by
      dsimp only [Lf]
      exact (w813_hl n (by omega)).symm)
  dsimp only [Lf, Pf] at h
  dsimp only
  exact h
private theorem foldl_S_range_r4x7n (N a : ℕ) (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) :
    (List.range N).foldl (fun acc n => (let p := P (5*n+a); let l := L (5*n+a); (acc.1 + l*p.1, acc.2 + l*p.2))) (0,0)
    = (∑ n ∈ Finset.range N, L (5*n+a) * (P (5*n+a)).1,
       ∑ n ∈ Finset.range N, L (5*n+a) * (P (5*n+a)).2) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [Finset.sum_range_succ, Prod.mk.injEq, add_assoc, add_comm, add_left_comm]

private theorem pairfold_formula_iff_r4x7n (P : ℕ → ℤ × ℤ) (L : ℕ → ℤ) (m : ℕ) :
    (let Dm : ℤ := 250000 + (m : ℤ)^2;
     let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736;
     let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1;
     let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a;
     let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     let TR2 : ℤ := Nr 1 - Nr 2 - Nr 3 + Nr 4; let TI2 : ℤ := Ni 1 - Ni 2 - Ni 3 + Ni 4;
     let TR3 : ℤ := Nr 1 - Ni 2 + Ni 3 - Nr 4; let TI3 : ℤ := Ni 1 + Nr 2 - Nr 3 - Ni 4;
     let TR4 : ℤ := Nr 1 + Ni 2 - Ni 3 - Nr 4; let TI4 : ℤ := Ni 1 - Nr 2 + Nr 3 - Ni 4;
     (2500 * (TR2^2 + TI2^2) ≤ 4761 * Den^2) ∧ (2500 * (TR3^2 + TI3^2) ≤ 4761 * Den^2) ∧ (2500 * (TR4^2 + TI4^2) ≤ 4761 * Den^2))
    ↔
        (let Dm : ℤ := 250000 + (m : ℤ)^2;
     let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736;
     let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let S : ℕ → ℤ × ℤ := fun a => (List.range 81).foldl (fun acc n => (let p := P (5*n+a); let l := L (5*n+a); (acc.1 + l*p.1, acc.2 + l*p.2))) (0,0);
     let N : ℕ → ℤ × ℤ := fun a => (let p := P (405 + a); let sv := S a; let c1 := C1 a; let c2 := C2 a; let xa : ℤ := 405 + (a : ℤ); ((-sv.1 * (48000 * xa * Dm^2) + (p.1 * c1 - p.2 * c2)) * Xco a, (-sv.2 * (48000 * xa * Dm^2) + (p.1 * c2 + p.2 * c1)) * Xco a));
     let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     let N1 := N 1; let N2 := N 2; let N3 := N 3; let N4 := N 4;
     let TR2 : ℤ := N1.1 - N2.1 - N3.1 + N4.1; let TI2 : ℤ := N1.2 - N2.2 - N3.2 + N4.2;
     let TR3 : ℤ := N1.1 - N2.2 + N3.2 - N4.1; let TI3 : ℤ := N1.2 + N2.1 - N3.1 - N4.2;
     let TR4 : ℤ := N1.1 + N2.2 - N3.2 - N4.1; let TI4 : ℤ := N1.2 - N2.1 + N3.1 - N4.2;
     (2500 * (TR2^2 + TI2^2) ≤ 4761 * Den^2) ∧ (2500 * (TR3^2 + TI3^2) ≤ 4761 * Den^2) ∧ (2500 * (TR4^2 + TI4^2) ≤ 4761 * Den^2)) := by
  have hfold := fun a : ℕ => foldl_S_range_r4x7n 81 a P L
  dsimp only
  simp only [hfold]

set_option maxHeartbeats 0 in
private theorem rows234_le_iff_r4x7n (m : ℕ) :
    ((fastSampleSquare 2 m ≤ (69/50)^2) ∧ (fastSampleSquare 3 m ≤ (69/50)^2) ∧ (fastSampleSquare 4 m ≤ (69/50)^2)) ↔
    (let L : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ));
     let P : ℕ → ℤ × ℤ := fun b => ((let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
    (let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2));
     let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ)));
     let SA : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).1; let SB : ℕ → ℤ := fun a => ∑ n ∈ Finset.range 81, L (5*n+a) * (P (5*n+a)).2;
     let Nr : ℕ → ℤ := fun a => (-SA a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C1 a - (P (405 + a)).2 * C2 a)) * Xco a; let Ni : ℕ → ℤ := fun a => (-SB a * (48000 * (405 + (a : ℤ)) * Dm^2) + ((P (405 + a)).1 * C2 a + (P (405 + a)).2 * C1 a)) * Xco a;
     let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2;
     let TR2 : ℤ := Nr 1 - Nr 2 - Nr 3 + Nr 4; let TI2 : ℤ := Ni 1 - Ni 2 - Ni 3 + Ni 4;
     let TR3 : ℤ := Nr 1 - Ni 2 + Ni 3 - Nr 4; let TI3 : ℤ := Ni 1 + Nr 2 - Nr 3 - Ni 4;
     let TR4 : ℤ := Nr 1 + Ni 2 - Ni 3 - Nr 4; let TI4 : ℤ := Ni 1 - Nr 2 + Nr 3 - Ni 4;
     (2500 * (TR2^2 + TI2^2) ≤ 4761 * Den^2) ∧ (2500 * (TR3^2 + TI3^2) ≤ 4761 * Den^2) ∧ (2500 * (TR4^2 + TI4^2) ≤ 4761 * Den^2))) := by
  rw [row2_le_iff_r4x7n, row3_le_iff_r4x7n, row4_le_iff_r4x7n]
set_option maxHeartbeats 0 in
private theorem rows234_pair_le_iff_r4x7n (m : ℕ) :
    ((fastSampleSquare 2 m ≤ (69/50)^2) ∧ (fastSampleSquare 3 m ≤ (69/50)^2) ∧ (fastSampleSquare 4 m ≤ (69/50)^2)) ↔
(let L : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ)); let P : ℕ → ℤ × ℤ := fun b => (let l : ℤ := L b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)); let Dm : ℤ := 250000 + (m : ℤ)^2; let Xco : ℕ → ℤ := fun a => match a with | 1 => 67916904 | 2 => 67750032 | 3 => 67583978 | _ => 67418736; let C1 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-xa^2 * 4800000000 * Dm + 24000 * xa * Dm^2 + 10000 * Dm^2) + (10^9 : ℤ) * (-9600 * xa^2 * (250000000000 - 1000000 * (m : ℤ)^2) + 20000 * Dm^2)); let C2 : ℕ → ℤ := fun a => (let xa : ℤ := 405 + (a : ℤ); let lb : ℤ := L (405 + a); -lb * (-9600 * 1000 * xa^2 * (m : ℤ) * Dm + 20 * (m : ℤ) * Dm^2) + (10^9 : ℤ) * (-9600 * (10^9 : ℤ) * xa^2 * (m : ℤ))); let S : ℕ → ℤ × ℤ := fun a => (List.range 81).foldl (fun acc n => (let p := P (5*n+a); let l := L (5*n+a); (acc.1 + l*p.1, acc.2 + l*p.2))) (0,0); let N : ℕ → ℤ × ℤ := fun a => (let p := P (405 + a); let sv := S a; let c1 := C1 a; let c2 := C2 a; let xa : ℤ := 405 + (a : ℤ); ((-sv.1 * (48000 * xa * Dm^2) + (p.1 * c1 - p.2 * c2)) * Xco a, (-sv.2 * (48000 * xa * Dm^2) + (p.1 * c2 + p.2 * c1)) * Xco a)); let Den : ℤ := 10^18 * 48000 * 27574263024 * Dm^2; let N1 := N 1; let N2 := N 2; let N3 := N 3; let N4 := N 4; let TR2 : ℤ := N1.1 - N2.1 - N3.1 + N4.1; let TI2 : ℤ := N1.2 - N2.2 - N3.2 + N4.2; let TR3 : ℤ := N1.1 - N2.2 + N3.2 - N4.1; let TI3 : ℤ := N1.2 + N2.1 - N3.1 - N4.2; let TR4 : ℤ := N1.1 + N2.2 - N3.2 - N4.1; let TI4 : ℤ := N1.2 - N2.1 + N3.1 - N4.2; (2500 * (TR2^2 + TI2^2) ≤ 4761 * Den^2) ∧ (2500 * (TR3^2 + TI3^2) ≤ 4761 * Den^2) ∧ (2500 * (TR4^2 + TI4^2) ≤ 4761 * Den^2)) := by
  let L0 : ℕ → ℤ := (fun n : ℕ => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ))
  let P0 : ℕ → ℤ × ℤ := fun b => (let l : ℤ := L0 b; let z0 : ℤ × ℤ := (-500*l, -(m : ℤ)*l); let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => let v := gaussianMulInt z0 p; (c+v.1, v.2)) (1, 0); let a : ℤ × ℤ := (10^9*z.1/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*z.2/3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000); let q : ℤ × ℤ := (gaussianSquareInt^[7]) a; (10^9*q.1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 10^9*q.2/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  have h := (rows234_le_iff_r4x7n m).trans (pairfold_formula_iff_r4x7n P0 L0 m)
  dsimp only [L0, P0] at h
  dsimp only
  exact h

set_option maxHeartbeats 0 in private theorem chunk2405_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2405+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2405+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2405+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2421_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2421+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2421+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2421+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2437_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2437+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2437+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2437+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2453_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2453+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2453+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2453+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2469_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2469+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2469+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2469+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2485_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2485+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2485+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2485+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2501_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2501+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2501+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2501+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2517_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2517+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2517+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2517+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2533_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2533+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2533+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2533+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2549_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2549+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2549+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2549+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2565_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2565+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2565+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2565+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2581_r4x7n (u : Fin 16) : fastSampleSquare 2 (1000+(2581+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2581+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2581+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem chunk2597_r4x7n (u : Fin 3) : fastSampleSquare 2 (1000+(2597+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2597+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2597+u.val)) ≤ (69/50)^2 := by rw [rows234_pair_le_iff_r4x7n]; fin_cases u <;> decide +kernel
set_option maxHeartbeats 0 in private theorem leaf_rows234_2405_2599_r4x7n (u : Fin 195) : fastSampleSquare 2 (1000+(2405+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 3 (1000+(2405+u.val)) ≤ (69/50)^2 ∧ fastSampleSquare 4 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  by_cases h0 : u.val < 16
  · exact chunk2405_r4x7n ⟨u.val, h0⟩
  by_cases h1 : u.val < 32
  · rw [show 1000 + (2405 + u.val) = 1000 + (2421 + (u.val - 16)) by omega]; exact chunk2421_r4x7n ⟨u.val - 16, by omega⟩
  by_cases h2 : u.val < 48
  · rw [show 1000 + (2405 + u.val) = 1000 + (2437 + (u.val - 32)) by omega]; exact chunk2437_r4x7n ⟨u.val - 32, by omega⟩
  by_cases h3 : u.val < 64
  · rw [show 1000 + (2405 + u.val) = 1000 + (2453 + (u.val - 48)) by omega]; exact chunk2453_r4x7n ⟨u.val - 48, by omega⟩
  by_cases h4 : u.val < 80
  · rw [show 1000 + (2405 + u.val) = 1000 + (2469 + (u.val - 64)) by omega]; exact chunk2469_r4x7n ⟨u.val - 64, by omega⟩
  by_cases h5 : u.val < 96
  · rw [show 1000 + (2405 + u.val) = 1000 + (2485 + (u.val - 80)) by omega]; exact chunk2485_r4x7n ⟨u.val - 80, by omega⟩
  by_cases h6 : u.val < 112
  · rw [show 1000 + (2405 + u.val) = 1000 + (2501 + (u.val - 96)) by omega]; exact chunk2501_r4x7n ⟨u.val - 96, by omega⟩
  by_cases h7 : u.val < 128
  · rw [show 1000 + (2405 + u.val) = 1000 + (2517 + (u.val - 112)) by omega]; exact chunk2517_r4x7n ⟨u.val - 112, by omega⟩
  by_cases h8 : u.val < 144
  · rw [show 1000 + (2405 + u.val) = 1000 + (2533 + (u.val - 128)) by omega]; exact chunk2533_r4x7n ⟨u.val - 128, by omega⟩
  by_cases h9 : u.val < 160
  · rw [show 1000 + (2405 + u.val) = 1000 + (2549 + (u.val - 144)) by omega]; exact chunk2549_r4x7n ⟨u.val - 144, by omega⟩
  by_cases h10 : u.val < 176
  · rw [show 1000 + (2405 + u.val) = 1000 + (2565 + (u.val - 160)) by omega]; exact chunk2565_r4x7n ⟨u.val - 160, by omega⟩
  by_cases h11 : u.val < 192
  · rw [show 1000 + (2405 + u.val) = 1000 + (2581 + (u.val - 176)) by omega]; exact chunk2581_r4x7n ⟨u.val - 176, by omega⟩
  · rw [show 1000 + (2405 + u.val) = 1000 + (2597 + (u.val - 192)) by omega]; exact chunk2597_r4x7n ⟨u.val - 192, by omega⟩
/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 5 through 804. Each step has height one thousandth.
Check the integer Horner evaluator on the 800 specified indices. -/
theorem samples_three_quadratic_5_804 (u : Fin 800) :
    fastSampleSquare 0 (1000+(5+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 805 through 1604. Each step has height one thousandth.
Check the integer Horner evaluator on the 800 specified indices. -/
theorem samples_three_quadratic_805_1604 (u : Fin 800) :
    fastSampleSquare 0 (1000+(805+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 1605 through 2404. Each step has height one thousandth.
Check the integer Horner evaluator on the 800 specified indices. -/
theorem samples_three_quadratic_1605_2404 (u : Fin 800) :
    fastSampleSquare 0 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 2405 through 3204. Each step has height one thousandth.
Check the integer Horner evaluator on the 800 specified indices. -/
theorem samples_three_quadratic_2405_3204 (u : Fin 800) :
    fastSampleSquare 0 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 3205 through 4004. Each step has height one thousandth.
Check the integer Horner evaluator on the 800 specified indices. -/
theorem samples_three_quadratic_3205_4004 (u : Fin 800) :
    fastSampleSquare 0 (1000+(3205+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 0, fine indices 4005 through 4799. Each step has height one thousandth.
Check the integer Horner evaluator on the 795 specified indices. -/
theorem samples_three_quadratic_4005_4799 (u : Fin 795) :
    fastSampleSquare 0 (1000+(4005+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 5 through 604. Each step has height one thousandth.
Check the integer Horner evaluator on the 600 specified indices. -/
theorem samples_four_quadratic_5_604 (u : Fin 600) :
    fastSampleSquare 1 (1000+(5+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 605 through 1204. Each step has height one thousandth.
Check the integer Horner evaluator on the 600 specified indices. -/
theorem samples_four_quadratic_605_1204 (u : Fin 600) :
    fastSampleSquare 1 (1000+(605+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 1205 through 1804. Each step has height one thousandth.
Check the integer Horner evaluator on the 600 specified indices. -/
theorem samples_four_quadratic_1205_1804 (u : Fin 600) :
    fastSampleSquare 1 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 1805 through 2404. Each step has height one thousandth.
Check the integer Horner evaluator on the 600 specified indices. -/
theorem samples_four_quadratic_1805_2404 (u : Fin 600) :
    fastSampleSquare 1 (1000+(1805+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 2405 through 3004. Each step has height one thousandth.
Check the integer Horner evaluator on the 600 specified indices. -/
theorem samples_four_quadratic_2405_3004 (u : Fin 600) :
    fastSampleSquare 1 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  sorry

set_option maxHeartbeats 100000000 in
private theorem chunk_3005 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3005 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3005 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3005 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3005 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3005 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3005 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3005 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3005 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3005 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3005 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3055 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3055 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3055 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3055 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3055 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3055 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3055 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3055 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3055 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3055 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3055 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3105 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3105 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3105 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3105 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3105 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3105 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3105 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3105 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3105 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3105 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3105 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3155 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3155 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3155 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3155 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3155 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3155 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3155 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3155 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3155 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3155 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3155 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3205 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3205 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3205 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3205 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3205 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3205 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3205 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3205 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3205 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3205 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3205 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3255 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3255 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3255 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3255 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3255 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3255 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3255 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3255 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3255 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3255 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3255 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3305 : ∀ i : Fin 50,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3305 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3305 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3305 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3305 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3305 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3305 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3305 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3305 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3305 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3305 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
private theorem chunk_3355 : ∀ i : Fin 45,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3355 + i.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3355 + i.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3355 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3355 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3355 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3355 + i.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3355 + i.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3355 + i.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3355 + i.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3355 + i.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem leaf_red_3005 : ∀ u : Fin 395,
    (let P : ℕ → ℤ × ℤ := fun b =>
        (let l : ℤ := Int.ofNat (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*b)) % 2^36 : ℕ));
         let z0 : ℤ × ℤ := (Int.mul (Int.neg (Int.ofNat 500)) l, Int.mul (Int.neg ((1000 + (3005 + u.val) : ℕ) : ℤ)) l);
         let z : ℤ × ℤ := [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].foldl (fun p c => (Int.add c (Int.sub (Int.mul z0.1 p.1) (Int.mul z0.2 p.2)), Int.add (Int.mul z0.1 p.2) (Int.mul z0.2 p.1))) (1, 0);
         let a : ℤ × ℤ := (Int.ediv (Int.mul (10^9) z.1) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) z.2) 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000);
         let q : ℤ × ℤ := (let f : ℤ × ℤ → ℤ × ℤ := fun x => (Int.sub (Int.mul x.1 x.1) (Int.mul x.2 x.2), Int.mul (Int.mul 2 x.1) x.2); (f^[7]) a);
         (Int.ediv (Int.mul (10^9) q.1) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, Int.ediv (Int.mul (10^9) q.2) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
     let L : ℕ → ℤ := fun n => (((9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 / 2^(36*n)) % 2^36 : ℕ) : ℤ);
     let Dm : ℤ := 250000 + ((1000 + (3005 + u.val) : ℕ) : ℤ)^2;
     let K1 : ℤ := 48000 * 325 * Dm^2;
     let K3 : ℤ := 48000 * 327 * Dm^2;
     let Den : ℤ := 10^18 * 48000 * 325 * 327 * Dm^2;
     let SA1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).1;
     let SB1 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+1)) (P (4*n+1)).2;
     let SA3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).1;
     let SB3 : ℤ := ∑ n ∈ Finset.range 81, Int.mul (L (4*n+3)) (P (4*n+3)).2;
     let C1_1 : ℤ := -L 325 * (-6000*(325:ℤ)^2*Dm*(10^6:ℤ) + 24000*(325:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3005 + u.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_1 : ℤ := -L 325 * (-12000*(325:ℤ)^2*((1000 + (3005 + u.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3005 + u.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(325:ℤ)^2*(10^9:ℤ)*((1000 + (3005 + u.val) : ℕ) : ℤ));
     let C1_3 : ℤ := -L 327 * (-6000*(327:ℤ)^2*Dm*(10^6:ℤ) + 24000*(327:ℤ)*Dm^2 + 8000*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^6:ℤ)*(250000 - ((1000 + (3005 + u.val) : ℕ) : ℤ)^2) + 16000*Dm^2);
     let C2_3 : ℤ := -L 327 * (-12000*(327:ℤ)^2*((1000 + (3005 + u.val) : ℕ) : ℤ)*1000*Dm + 16*((1000 + (3005 + u.val) : ℕ) : ℤ)*Dm^2)
        + (10^9:ℤ) * (-12000*(327:ℤ)^2*(10^9:ℤ)*((1000 + (3005 + u.val) : ℕ) : ℤ));
     let A1 : ℤ := (P 325).1;
     let B1 : ℤ := (P 325).2;
     let A3 : ℤ := (P 327).1;
     let B3 : ℤ := (P 327).2;
     let TR : ℤ := (A1*C1_1 - B1*C2_1 - SA1*K1) * 327 - (A3*C1_3 - B3*C2_3 - SA3*K3) * 325;
     let TI : ℤ := (A1*C2_1 + B1*C1_1 - SB1*K1) * 327 - (A3*C2_3 + B3*C1_3 - SB3*K3) * 325;
     2500 * (TR^2 + TI^2) ≤ 4761 * Den^2) := by
  intro u
  by_cases h0 : u.val < 50
  · exact chunk_3005 ⟨u.val, h0⟩
  by_cases h1 : u.val < 100
  · have he : 1000 + (3005 + u.val) = 1000 + (3055 + (u.val - 50)) := by omega
    rw [he]
    exact chunk_3055 ⟨u.val - 50, by omega⟩
  by_cases h2 : u.val < 150
  · have he : 1000 + (3005 + u.val) = 1000 + (3105 + (u.val - 100)) := by omega
    rw [he]
    exact chunk_3105 ⟨u.val - 100, by omega⟩
  by_cases h3 : u.val < 200
  · have he : 1000 + (3005 + u.val) = 1000 + (3155 + (u.val - 150)) := by omega
    rw [he]
    exact chunk_3155 ⟨u.val - 150, by omega⟩
  by_cases h4 : u.val < 250
  · have he : 1000 + (3005 + u.val) = 1000 + (3205 + (u.val - 200)) := by omega
    rw [he]
    exact chunk_3205 ⟨u.val - 200, by omega⟩
  by_cases h5 : u.val < 300
  · have he : 1000 + (3005 + u.val) = 1000 + (3255 + (u.val - 250)) := by omega
    rw [he]
    exact chunk_3255 ⟨u.val - 250, by omega⟩
  by_cases h6 : u.val < 350
  · have he : 1000 + (3005 + u.val) = 1000 + (3305 + (u.val - 300)) := by omega
    rw [he]
    exact chunk_3305 ⟨u.val - 300, by omega⟩
  · have he : 1000 + (3005 + u.val) = 1000 + (3355 + (u.val - 350)) := by omega
    rw [he]
    exact chunk_3355 ⟨u.val - 350, by omega⟩

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 1, fine indices 3005 through 3399. Each step has height one thousandth.
Check the integer Horner evaluator on the 395 specified indices. -/
theorem samples_four_quadratic_3005_3399 (u : Fin 395) :
    fastSampleSquare 1 (1000+(3005+u.val)) ≤ (69/50)^2 :=
  (fastSampleSquare_one_le_iff_lit 9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 w813_hl w813_hc w813_hd w813_hp
    (1000 + (3005 + u.val))).mpr
    (Eq.mp (red_fast_eq 9595225214390369903697782213142319146150270908769980176108843610829327217153943225472128533259621090194366918461536520014602015466642525077138355167662970895964207090997872540027628340683553387839548939267868157179123469639401208312187214533549968906234136333644196905983068025422347641314766753298017205680421472633984722684760675160152478641619966785618255489886043637034471194076417153582091028521261303048781244502537826681632536815173833270432456161349131414858458709090590634434107714682413003595028793580172691067634044777066582162463356330870520432467797785579474378165026696798114460163636966282312303414282808069185904924371565879581740318092643112513994391281088568612738451476368447910838632774978512105845620935419989751773627959487312390957474592507762654169360085537566178485541341008611860281234210784070209857068045558849855994931036002410469508081953346792784283709930812544651382918892193346470253632679215347060399583482105934272663171848833819146408172339984153014816463467383851282576815067648041120440739174385605703637424769689741809360997611573144224767403647834615173144444050054242074926458625780813922472399104408041744886278000638226502605011339458346380663990583442507800024462910455567592328748269295700735669415990329320535865549402301578029835293510563480423235176735827972469816299842858178037576066379346034798983943506145085729102061143539077408557502931544045763239843101125818647076894962967648780372911246908795741953046329577195155463395595022225525159299236628024618170151526927531511851816547198623615733222212442776800564491400152104113302639243407834729786852502327273089016770264694971294657705244185628972542065904014454455881247637328681428107104141589981932696138069377089661222703494793859639361453109258630417848167786006307279996943300064486853844326270386699841979202009790551361126575136854127378236697791581686413424341995275122527433558360375497489519712801322681978183650044810019795261317718619851500121117570224303277226534335924519892255548517945262453351425169544741251078669460624367495037558489541733726665218194653106653279619963616804302694952542575194240088619678587164705080544321154781317886305376218652992349115739126653048570620914945619575790947704214549850855458337525078648023331734352007392752067460195456003930438001230096636274698685922173119705332615352222415191197690270461338895445852656349295259199521922184489645249332395506248872570443407242805426060534804878194747657731589530272053074082456418215121645137675683494642624725357753513032002147440645737313747386510886567315124276062253768723693867866463845090092420646140024330810167622390622592305726220272645349542723715259420126002957039680567102970477319546746566800960812275448972135644563300730537975202179275346580913793615195166858497205648419540575822945615943589038098550483453968314437882928340517047616373232447821470350411848330623577532037062726913593215330012541734428280931760566169045031501241907786257338591430132049725276759086699971668896694266985879784414597915849761693547242028720337273898757381637079796296050272681192762192401524479727629354210265271424483239163299506976376334074097771420068246215804508778032309897593197521240548258678926553721083232845861846649180085968475644209693481426186332599085934715404602803720021109453194407681265625094816529891116635431332776177884924228169272902943425317180675912935133578251995232255026831815823268834496730805081161493203621336412784807042070766141912198794889156810122130167820367375982260438449304976055634976707687877260815686040379921613908510355435152000570585417356590667270515689654733968040891970705959276505518263838812431672413298214988827637117126339196980962841416631133710952842687345369704351082638756384057250346870025912814784263939464434702375288392810542767924009058340755099952562329658914972667239449535396225923207404398186525667302144003528825112121703120772057297807710702706172440804972481296196279695121062506282214308939156927249979448897361999231742281573346563869866521999088261660377537029886790126376404648425437030245026054445851851652113007036811841814377102263479927587426618222010333194689713131202819952104685821659490987610477172473140827320657291507431606147038615746385994556191933225534448775633634065449578801842232747323638087228163250241623552330549042994786833703462680818595544550121430421513998745006956320334049514431758630083273083042799425515734291201463009229513350104166832818430017466617487687680 [1152000000000000, 1179648000000000000000000000000, 1056964608000000000000000000000000000000000000, 811748818944000000000000000000000000000000000000000000000000, 519519244124160000000000000000000000000000000000000000000000000000000000000, 265993852991569920000000000000000000000000000000000000000000000000000000000000000000000000, 102141639548762849280000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 26148259724483289415680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] 3346977244733861045207040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1000 + (3005 + u.val))).symm
      (leaf_red_3005 u))


/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 5 through 404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_5_404 (u : Fin 400) :
    fastSampleSquare 2 (1000+(5+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 405 through 804. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_405_804 (u : Fin 400) :
    fastSampleSquare 2 (1000+(405+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 805 through 1204. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_805_1204 (u : Fin 400) :
    fastSampleSquare 2 (1000+(805+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 1205 through 1604. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_1205_1604 (u : Fin 400) :
    fastSampleSquare 2 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 1605 through 2004. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_1605_2004 (u : Fin 400) :
    fastSampleSquare 2 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 2005 through 2404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quadratic_2005_2404 (u : Fin 400) :
    fastSampleSquare 2 (1000+(2005+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 2, fine indices 2405 through 2599. Each step has height one thousandth.
Check the integer Horner evaluator on the 195 specified indices. -/
theorem samples_five_quadratic_2405_2599 (u : Fin 195) :
    fastSampleSquare 2 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  exact (leaf_rows234_2405_2599_r4x7n u).1

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 5 through 404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_5_404 (u : Fin 400) :
    fastSampleSquare 3 (1000+(5+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 405 through 804. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_405_804 (u : Fin 400) :
    fastSampleSquare 3 (1000+(405+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 805 through 1204. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_805_1204 (u : Fin 400) :
    fastSampleSquare 3 (1000+(805+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 1205 through 1604. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_1205_1604 (u : Fin 400) :
    fastSampleSquare 3 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 1605 through 2004. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_1605_2004 (u : Fin 400) :
    fastSampleSquare 3 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 2005 through 2404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_pos_2005_2404 (u : Fin 400) :
    fastSampleSquare 3 (1000+(2005+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 3, fine indices 2405 through 2599. Each step has height one thousandth.
Check the integer Horner evaluator on the 195 specified indices. -/
theorem samples_five_quartic_pos_2405_2599 (u : Fin 195) :
    fastSampleSquare 3 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  exact (leaf_rows234_2405_2599_r4x7n u).2.1

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 5 through 404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_5_404 (u : Fin 400) :
    fastSampleSquare 4 (1000+(5+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 405 through 804. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_405_804 (u : Fin 400) :
    fastSampleSquare 4 (1000+(405+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 805 through 1204. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_805_1204 (u : Fin 400) :
    fastSampleSquare 4 (1000+(805+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 1205 through 1604. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_1205_1604 (u : Fin 400) :
    fastSampleSquare 4 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 1605 through 2004. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_1605_2004 (u : Fin 400) :
    fastSampleSquare 4 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 2005 through 2404. Each step has height one thousandth.
Check the integer Horner evaluator on the 400 specified indices. -/
theorem samples_five_quartic_neg_2005_2404 (u : Fin 400) :
    fastSampleSquare 4 (1000+(2005+u.val)) ≤ (69/50)^2 := by
  sorry

/-- LEAF Class MEDIUM. Helfgott section 4.6 page 56, lab rational derivative data.
Row 4, fine indices 2405 through 2599. Each step has height one thousandth.
Check the integer Horner evaluator on the 195 specified indices. -/
theorem samples_five_quartic_neg_2405_2599 (u : Fin 195) :
    fastSampleSquare 4 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  exact (leaf_rows234_2405_2599_r4x7n u).2.2

end LeanLab.HelfgottMajor.Window813
