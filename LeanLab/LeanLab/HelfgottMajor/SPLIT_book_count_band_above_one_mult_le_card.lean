import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le
import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le_card_level_le_six
import LeanLab.HelfgottMajor.SPLIT_book_count_band_above_one_mult_le_card_level_le_twelve
import LeanLab.HelfgottMajor.BookZeroS1127b
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq

/-!
# Split of `book_count_band_above_one_mult_le_card`

`book_count_band_above_one_mult_le_card` says that on the band `1 ≤ T`, `q * T ≤ 2πe`
the strip zeros of `L(·, χ)` whose imaginary part lies in `(1, T]` number at most one,
counted without multiplicity.

Two things are separated here, and neither is a cut of the numerical constant `1`, which
cannot be relaxed.

* The band ties the two parameters together: `T ≤ 2πe / q`, so the window at the height `T`
  sits inside the window at the single top height `2πe / q`, and the count at `T` is at most
  the count at that top height. This is the monotone half and it is proved below, so the
  leaves carry no `T` at all: each of them is one instance per `L`-function, at one height.
* The band also bounds the conductor, `q ≤ 2πe < 18` since `1 ≤ T`, so only the primitive
  characters with `q ≤ 17` occur. The counting input is a finite verification over those
  characters, and it is cut into four independent blocks: the conductor `1`, the conductors
  `2` to `6`, the conductors `7` to `12`, and the conductors `13` to `17`.

Each leaf is therefore one inequality about one height and one block of conductors, strictly
narrower than the parent statement, which quantifies over the whole band. The assembly is the
case analysis over the blocks together with the two proved arithmetic facts about the band.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-! Scratch: rational enclosures for the horizontal segment at height 35/2. -/


private theorem exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    (((∑ n ∈ Finset.range 12, (x / 4) ^ n / (n.factorial : ℚ)) ^ 4 : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤
        ((((∑ n ∈ Finset.range 12, (x / 4) ^ n / (n.factorial : ℚ)) + 1 / 100000000) ^ 4 : ℚ) : ℝ) := by
  let P : ℚ := ∑ n ∈ Finset.range 12, (x / 4) ^ n / (n.factorial : ℚ)
  let y : ℝ := (x : ℝ) / 4
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    have hx' : (x : ℝ) ≤ 4 := by exact_mod_cast hx4
    dsimp [y]
    linarith
  have hpoly : (P : ℝ) = ∑ n ∈ Finset.range 12, y ^ n / (n.factorial : ℝ) := by
    simp [P, y]
  have hlow : (P : ℝ) ≤ Real.exp y := by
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
  have hup : Real.exp y ≤ (P : ℝ) + 1 / 100000000 := by
    rw [hpoly]
    exact (Real.exp_bound' hy0 hy1 (n := 12) (by norm_num)).trans (by exact add_le_add_right hrem _)
  have hpow : Real.exp (x : ℝ) = Real.exp y ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hpoly0 : 0 ≤ (P : ℝ) := by
    rw [hpoly]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  constructor
  · simpa [P, hpow] using pow_le_pow_left₀ hpoly0 hlow 4
  · simpa [P, hpow, Rat.cast_add, Rat.cast_div] using
      pow_le_pow_left₀ (Real.exp_pos y).le hup 4

private theorem log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
    (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 4)
    (hleft : ((((∑ n ∈ Finset.range 12, ((guess - error) / 4) ^ n / (n.factorial : ℚ)) + 1 / 100000000) ^ 4 : ℚ) : ℝ) ≤ x)
    (hright : x ≤ (((∑ n ∈ Finset.range 12, ((guess + error) / 4) ^ n / (n.factorial : ℚ)) ^ 4 : ℚ) : ℝ)) :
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

private theorem trig_enclosure (x : ℚ) (hx : |x| ≤ 16 / 5) :
    |Real.cos (x : ℝ) - ((∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ) : ℚ) : ℝ)|
        ≤ 1 / 80000 ∧
      |Real.sin (x : ℝ) - ((∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ) : ℚ) : ℝ)|
        ≤ 1 / 80000 := by
  let cosP : ℚ := ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ)
  let sinP : ℚ := ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)
  let y : ℝ := (x : ℝ)
  let z : ℂ := (y : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 16 / 5 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    change |(x : ℝ)| ≤ _
    have hh : ((|x| : ℚ) : ℝ) ≤ ((16 / 5 : ℚ) : ℝ) := by exact_mod_cast hx
    simpa using hh
  have hev (n : ℕ) : z ^ (2 * n) = (((-1 : ℝ) ^ n * y ^ (2 * n) : ℝ) : ℂ) := by
    dsimp [z]
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast
    ring
  have hod (n : ℕ) : z ^ (2 * n + 1) = (((-1 : ℝ) ^ n * y ^ (2 * n + 1) : ℝ) : ℂ) * Complex.I := by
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
  have hcos : (∑ n ∈ Finset.range 8, a (2 * n)) = (((cosP : ℚ) : ℝ) : ℂ) := by
    simp only [a, hev, cosP, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, y]
  have hsin : (∑ n ∈ Finset.range 8, a (2 * n + 1)) = (((sinP : ℚ) : ℝ) : ℂ) * Complex.I := by
    simp only [sinP, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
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
  have hre : (Complex.exp z - ((((cosP : ℚ) : ℝ) : ℂ) + (((sinP : ℚ) : ℝ) : ℂ) * Complex.I)).re
      = Real.cos y - (cosP : ℝ) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, z, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (Complex.exp z - ((((cosP : ℚ) : ℝ) : ℂ) + (((sinP : ℚ) : ℝ) : ℂ) * Complex.I)).im
      = Real.sin y - (sinP : ℝ) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, z, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  constructor
  · have h := Complex.abs_re_le_norm
      (Complex.exp z - ((((cosP : ℚ) : ℝ) : ℂ) + (((sinP : ℚ) : ℝ) : ℂ) * Complex.I))
    rw [hre] at h
    simpa [cosP, y, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using h.trans hb
  · have h := Complex.abs_im_le_norm
      (Complex.exp z - ((((cosP : ℚ) : ℝ) : ℂ) + (((sinP : ℚ) : ℝ) : ℂ) * Complex.I))
    rw [him] at h
    simpa [sinP, y, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using h.trans hb

private theorem dirichlet_re_formula_35 (σ : ℝ) (x : ℝ) (hx : 0 < x) :
    (((x : ℂ) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I)))).re =
      x ^ (-σ) * Real.cos ((35 / 2 : ℝ) * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), Complex.exp_re,
    ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have hre : ((Real.log x : ℂ) * (-((σ : ℂ) + (35 / 2 : ℂ) * I))).re = Real.log x * (-σ) := by
    norm_num [Complex.mul_re, Complex.mul_im]
  have him : ((Real.log x : ℂ) * (-((σ : ℂ) + (35 / 2 : ℂ) * I))).im =
      -((35 / 2 : ℝ) * Real.log x) := by
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, him, Real.cos_neg]








/-- Euler Maclaurin enclosure at height `35/2`, adapted from the height `93/2` enclosure. -/
private theorem zeta_EM49_error_35 (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
    ‖riemannZeta ((σ : ℂ) + (35 / 2 : ℂ) * I) -
        ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I))‖ ≤ 3 / 5 := by
  let s := (σ : ℂ) + (35 / 2 : ℂ) * I
  let P := ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)
  let A := (49 : ℂ) ^ (1 - s) / (s - 1)
  let B := (49 : ℂ) ^ (-s) / 2
  let C := s * (49 : ℂ) ^ (-s - 1) / 12
  have hre : s.re = σ := by norm_num [s, Complex.mul_re]
  have him : s.im = 35 / 2 := by norm_num [s, Complex.mul_im]
  have hσ : 0 < σ := by linarith
  have hs0 : 0 < s.re := by rwa [hre]
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    norm_num at him
  have hEM := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (s := s) (by norm_num) (by norm_num) hs0 hs1 48
  have hcircle : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  have hC : ((48 : ℕ) : ℂ) + ((1 : ℝ) : ℂ) = 49 := by norm_num
  have hR : ((48 : ℕ) : ℝ) + 1 = 49 := by norm_num
  rw [hcircle, HurwitzZeta.hurwitzZeta_zero, hC, hR, hre, Complex.ofReal_one] at hEM
  have hsNorm : ‖s‖ ≤ 18 := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, Real.sqrt_le_left (by norm_num)]
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hb)]
  have hs1Norm : ‖s + 1‖ ≤ 18 := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      hre, him, Complex.one_re, Complex.one_im, add_zero, Real.sqrt_le_left (by norm_num)]
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hb)]
  have hdenom : (35 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, him, Complex.one_im, sub_zero, abs_of_pos (by norm_num)] at h
    exact h
  have hroot : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpowA : (49 : ℝ) ^ (1 - σ) ≤ 7 := by
    rw [← hroot, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpowB : (49 : ℝ) ^ (-σ) ≤ 1 / 7 := by
    have hbase : (49 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 7 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hroot, one_div]
    rw [← hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpowC : (49 : ℝ) ^ (-σ - 1) ≤ 1 / 343 := by
    have hbase : (49 : ℝ) ^ (-(1 / 2) - 1 : ℝ) = 1 / 343 := by
      rw [show (-(1 / 2) - 1 : ℝ) = -(1 / 2 * 3) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 49), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 49),
        ← Real.sqrt_eq_rpow, hroot, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnc (w : ℂ) : ‖(49 : ℂ) ^ w‖ = (49 : ℝ) ^ w.re :=
    by simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 49) w
  have hA : ‖A‖ ≤ 2 / 5 := by
    dsimp only [A]
    rw [norm_div, hnc, Complex.sub_re, Complex.one_re, hre]
    calc
      _ ≤ (7 : ℝ) / ‖s - 1‖ := div_le_div_of_nonneg_right hpowA (norm_nonneg _)
      _ ≤ 7 / (35 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdenom
      _ = _ := by norm_num
  have hB : ‖B‖ ≤ 1 / 14 := by
    dsimp only [B]
    rw [norm_div, hnc, Complex.neg_re, hre, Complex.norm_ofNat]
    calc
      _ ≤ (1 / 7 : ℝ) / 2 := div_le_div_of_nonneg_right hpowB (by norm_num)
      _ = _ := by norm_num
  have hC' : ‖C‖ ≤ 3 / 686 := by
    dsimp only [C]
    rw [norm_div, norm_mul, hnc, Complex.sub_re, Complex.neg_re, Complex.one_re, hre,
      Complex.norm_ofNat]
    calc
      _ ≤ (18 : ℝ) * (1 / 343) / 12 := div_le_div_of_nonneg_right
        (mul_le_mul hsNorm hpowC (by positivity) (by norm_num)) (by norm_num)
      _ = _ := by norm_num
  have hErr : ‖riemannZeta s - (P + A + B + C)‖ ≤ 324 / 6174 := by
    refine hEM.trans ?_
    have hN : ‖s‖ * ‖s + 1‖ * (49 : ℝ) ^ (-σ - 1) ≤ 18 * 18 * (1 / 343) :=
      mul_le_mul (mul_le_mul hsNorm hs1Norm (norm_nonneg _) (by norm_num))
        hpowC (by positivity) (by positivity)
    calc
      _ ≤ 18 * 18 * (1 / 343) / (12 * (σ + 1)) :=
        div_le_div_of_nonneg_right hN (by positivity)
      _ ≤ 18 * 18 * (1 / 343) / (12 * (1 / 2 + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = _ := by norm_num
  change ‖riemannZeta s - P‖ ≤ 3 / 5
  calc
    _ = ‖riemannZeta s - (P + A + B + C) + A + B + C‖ := by congr 1; ring
    _ ≤ ‖riemannZeta s - (P + A + B + C)‖ + ‖A‖ + ‖B‖ + ‖C‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3 / 5 := by linarith

private theorem zeta_re_pos_at_35 (σ : ℝ) (hmin : 1 / 2 ≤ σ) (hmax : σ ≤ 2) :
    0 < (riemannZeta ((σ : ℂ) + (35 / 2 : ℂ) * I)).re := by
  let LOGT : Fin 48 → ℚ := ![
    0.0000000, 0.6931472, 1.0986123, 1.3862944, 1.6094379, 1.7917595, 1.9459101, 2.0794415,
    2.1972246, 2.3025851, 2.3978953, 2.4849066, 2.5649494, 2.6390573, 2.7080502, 2.7725887,
    2.8332133, 2.8903718, 2.9444390, 2.9957323, 3.0445224, 3.0910425, 3.1354942, 3.1780538,
    3.2188758, 3.2580965, 3.2958369, 3.3322045, 3.3672958, 3.4011974, 3.4339872, 3.4657359,
    3.4965076, 3.5263605, 3.5553481, 3.5835189, 3.6109179, 3.6375862, 3.6635616, 3.6888795,
    3.7135721, 3.7376696, 3.7612001, 3.7841896, 3.8066625, 3.8286414, 3.8501476, 3.8712010]
  let TURN : Fin 48 → ℤ := ![
    0, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9,
    9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11]
  let piQ : ℚ := 3.1415925
  let ANG : Fin 48 → ℚ := fun j => 35 / 2 * LOGT j - (TURN j : ℚ) * (2 * piQ)
  let COS8 : Fin 48 → ℚ := fun j =>
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * (ANG j) ^ (2 * n) / ((2 * n).factorial : ℚ)
  let COSLO : Fin 48 → ℚ := fun j => COS8 j - 1 / 5000
  let SIG : Fin 7 → ℕ := ![8, 9, 11, 13, 16, 24, 32]
  let POW : Fin 7 → Fin 48 → ℚ := ![
    ![
    1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
    0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
    0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
    0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
    0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
    0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337],
    ![
    1.000000, 0.677127, 0.539037, 0.458502, 0.404416, 0.364997, 0.334681, 0.310464,
    0.290561, 0.273841, 0.259547, 0.247149, 0.236269, 0.226622, 0.217996, 0.210224,
    0.203176, 0.196747, 0.190853, 0.185425, 0.180406, 0.175746, 0.171406, 0.167352,
    0.163553, 0.159984, 0.156623, 0.153452, 0.150453, 0.147611, 0.144913, 0.142348,
    0.139905, 0.137576, 0.135351, 0.133223, 0.131185, 0.129232, 0.127357, 0.125557,
    0.123825, 0.122158, 0.120551, 0.119002, 0.117508, 0.116064, 0.114668, 0.113318],
    ![
    1.000000, 0.620928, 0.469871, 0.385552, 0.330718, 0.291756, 0.262418, 0.239400,
    0.220779, 0.205352, 0.192328, 0.181160, 0.171460, 0.162943, 0.155395, 0.148650,
    0.142582, 0.137088, 0.132086, 0.127509, 0.123303, 0.119422, 0.115827, 0.112487,
    0.109374, 0.106464, 0.103737, 0.101176, 0.098764, 0.096489, 0.094338, 0.092301,
    0.090369, 0.088533, 0.086786, 0.085122, 0.083533, 0.082016, 0.080564, 0.079174,
    0.077841, 0.076562, 0.075333, 0.074152, 0.073015, 0.071920, 0.070865, 0.069846],
    ![
    1.000000, 0.569394, 0.409580, 0.324209, 0.270449, 0.233212, 0.205758, 0.184603,
    0.167755, 0.153992, 0.142517, 0.132789, 0.124428, 0.117157, 0.110770, 0.105112,
    0.100059, 0.095519, 0.091413, 0.087682, 0.084274, 0.081148, 0.078270, 0.075609,
    0.073143, 0.070849, 0.068709, 0.066708, 0.064833, 0.063072, 0.061414, 0.059850,
    0.058372, 0.056973, 0.055647, 0.054388, 0.053190, 0.052050, 0.050963, 0.049925,
    0.048934, 0.047985, 0.047076, 0.046205, 0.045369, 0.044566, 0.043794, 0.043051],
    ![
    1.000000, 0.500000, 0.333333, 0.250000, 0.200000, 0.166666, 0.142857, 0.125000,
    0.111111, 0.100000, 0.090909, 0.083333, 0.076923, 0.071428, 0.066666, 0.062500,
    0.058823, 0.055555, 0.052631, 0.050000, 0.047619, 0.045454, 0.043478, 0.041666,
    0.040000, 0.038461, 0.037037, 0.035714, 0.034482, 0.033333, 0.032258, 0.031250,
    0.030303, 0.029411, 0.028571, 0.027777, 0.027027, 0.026315, 0.025641, 0.025000,
    0.024390, 0.023809, 0.023255, 0.022727, 0.022222, 0.021739, 0.021276, 0.020833],
    ![
    1.000000, 0.353553, 0.192450, 0.125000, 0.089442, 0.068041, 0.053994, 0.044194,
    0.037037, 0.031622, 0.027410, 0.024056, 0.021334, 0.019090, 0.017213, 0.015625,
    0.014266, 0.013094, 0.012074, 0.011180, 0.010391, 0.009690, 0.009065, 0.008505,
    0.008000, 0.007542, 0.007127, 0.006749, 0.006403, 0.006085, 0.005793, 0.005524,
    0.005275, 0.005044, 0.004829, 0.004629, 0.004443, 0.004268, 0.004105, 0.003952,
    0.003809, 0.003673, 0.003546, 0.003426, 0.003312, 0.003205, 0.003103, 0.003007],
    ![
    1.000000, 0.250000, 0.111111, 0.062500, 0.040000, 0.027777, 0.020408, 0.015625,
    0.012345, 0.010000, 0.008264, 0.006944, 0.005917, 0.005102, 0.004444, 0.003906,
    0.003460, 0.003086, 0.002770, 0.002500, 0.002267, 0.002066, 0.001890, 0.001736,
    0.001600, 0.001479, 0.001371, 0.001275, 0.001189, 0.001111, 0.001040, 0.000976,
    0.000918, 0.000865, 0.000816, 0.000771, 0.000730, 0.000692, 0.000657, 0.000625,
    0.000594, 0.000566, 0.000540, 0.000516, 0.000493, 0.000472, 0.000452, 0.000434]]
  have hlog : ∀ j : Fin 48, |Real.log ((j.val : ℝ) + 1) - (LOGT j : ℝ)| ≤ 1 / 1000000 := by
    intro j
    by_cases h0 : j.val = 0
    · have hje : j = 0 := by ext; simpa using h0
      subst hje
      norm_num [LOGT]
    have hc1 : ∀ j : Fin 48, (j.val = 0) ∨ (1 / 1000000 ≤ LOGT j) := by decide +kernel
    have hc2 : ∀ j : Fin 48, LOGT j + 1 / 1000000 ≤ 4 := by decide +kernel
    have hc3 : ∀ j : Fin 48,
        ((∑ n ∈ Finset.range 12, ((LOGT j - 1 / 1000000) / 4) ^ n / (n.factorial : ℚ))
          + 1 / 100000000) ^ 4 ≤ (j.val : ℚ) + 1 := by decide +kernel
    have hc4 : ∀ j : Fin 48,
        (j.val : ℚ) + 1 ≤ (∑ n ∈ Finset.range 12, ((LOGT j + 1 / 1000000) / 4) ^ n /
          (n.factorial : ℚ)) ^ 4 := by decide +kernel
    have key := log_enclosure ((j.val : ℝ) + 1) (by positivity) (LOGT j) (1 / 1000000)
      (by norm_num)
      (by rcases hc1 j with h | h
          · exact absurd h h0
          · linarith)
      (hc2 j) (by exact_mod_cast hc3 j) (by exact_mod_cast hc4 j)
    simpa using key
  have hpi : |Real.pi - (piQ : ℝ)| ≤ 1 / 1000000 := by
    have h1 := Real.pi_gt_d6
    have h2 := Real.pi_lt_d6
    norm_num [piQ] at h1 h2 ⊢
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have htb : ∀ j : Fin 48, |TURN j| ≤ 30 ∧ |ANG j| ≤ 16 / 5 := by decide +kernel
  have hcos : ∀ j : Fin 48,
      (COSLO j : ℝ) ≤ Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
    intro j
    let a : ℝ := (35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)
    let b : ℝ := a - (TURN j : ℝ) * (2 * Real.pi)
    let c : ℝ := (ANG j : ℝ)
    obtain ⟨hk, hx⟩ := htb j
    have hk' : |(TURN j : ℝ)| ≤ 30 := by exact_mod_cast hk
    have he1 : |(35 / 2 : ℝ) * (Real.log ((j.val : ℝ) + 1) - (LOGT j : ℝ))| ≤ 35 / 2000000 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 2)]
      linarith [mul_le_mul_of_nonneg_left (hlog j) (by norm_num : (0 : ℝ) ≤ 35 / 2)]
    have he2 : |(TURN j : ℝ) * (2 * (Real.pi - (piQ : ℝ)))| ≤ 60 / 1000000 := by
      rw [abs_mul, abs_mul, abs_two]
      have h := mul_le_mul hk'
        (mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by norm_num)
      linarith
    have hrep : b - c = (35 / 2 : ℝ) * (Real.log ((j.val : ℝ) + 1) - (LOGT j : ℝ)) -
        (TURN j : ℝ) * (2 * (Real.pi - (piQ : ℝ))) := by
      dsimp [b, c, a, ANG]
      push_cast
      ring
    have hab : |b - c| ≤ 1 / 10000 := by
      rw [hrep]
      exact (abs_sub _ _).trans ((add_le_add he1 he2).trans (by norm_num))
    have hcosb : Real.cos b = Real.cos a := Real.cos_sub_int_mul_two_pi a (TURN j)
    have hval : |Real.cos a - (COS8 j : ℝ)| ≤ 1 / 5000 := by
      rw [← hcosb]
      refine (abs_sub_le _ (Real.cos c) _).trans ?_
      have h1 : |Real.cos b - Real.cos c| ≤ 1 / 10000 :=
        (Real.abs_cos_sub_cos_le b c).trans hab
      have h2 : |Real.cos c - (COS8 j : ℝ)| ≤ 1 / 80000 := by
        have h := (trig_enclosure (ANG j) (by exact_mod_cast hx)).1
        simpa [c, COS8] using h
      linarith
    have hfin : (COSLO j : ℝ) ≤ Real.cos a := by
      simp only [COSLO, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      linarith [(abs_le.mp hval).1]
    simpa [a] using hfin
  have hpow : ∀ i : Fin 7, ∀ j : Fin 48,
      (POW i j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-(SIG i : ℝ) / 16) ∧
      ((j.val : ℝ) + 1) ^ (-(SIG i : ℝ) / 16) ≤ ((POW i j + 1 / 1000000 : ℚ) : ℝ) := by
    have hc : ∀ i : Fin 7, ∀ j : Fin 48,
        0 ≤ POW i j ∧ POW i j ^ 16 * ((j.val : ℚ) + 1) ^ (SIG i) ≤ 1 ∧
        1 ≤ (POW i j + 1 / 1000000) ^ 16 * ((j.val : ℚ) + 1) ^ (SIG i) := by
      decide +kernel
    intro i j
    obtain ⟨hL, hleft, hright⟩ := hc i j
    let x : ℝ := (j.val : ℝ) + 1
    let m : ℕ := SIG i
    let r : ℝ := x ^ (-(m : ℝ) / 16)
    have hx : 0 < x := by dsimp [x]; positivity
    have hr : 0 ≤ r := Real.rpow_nonneg hx.le _
    have hl : (0 : ℝ) ≤ (POW i j : ℝ) := by exact_mod_cast hL
    have hu : (0 : ℝ) ≤ ((POW i j + 1 / 1000000 : ℚ) : ℝ) := by
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; positivity
    have hpower : r ^ (16 : ℕ) * x ^ m = 1 := by
      dsimp only [r]
      rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x m,
        ← Real.rpow_add hx]
      norm_num
    have hl' : (POW i j : ℝ) ^ (16 : ℕ) * x ^ m ≤ 1 := by
      dsimp only [x, m]
      exact_mod_cast hleft
    have hu' : 1 ≤ ((POW i j + 1 / 1000000 : ℚ) : ℝ) ^ (16 : ℕ) * x ^ m := by
      dsimp only [x, m]
      exact_mod_cast hright
    have hxm : 0 < x ^ m := pow_pos hx _
    refine ⟨(pow_le_pow_iff_left₀ hl hr (by norm_num : (16 : ℕ) ≠ 0)).mp ?_,
      (pow_le_pow_iff_left₀ hr hu (by norm_num : (16 : ℕ) ≠ 0)).mp ?_⟩
    · exact (mul_le_mul_iff_left₀ hxm).mp (hpower ▸ hl')
    · exact (mul_le_mul_iff_left₀ hxm).mp (hpower ▸ hu')
  have hterm : ∀ i : Fin 6,
      (2 / 3 : ℚ) ≤ ∑ j : Fin 48,
        (if 0 ≤ COSLO j then COSLO j * POW (i.succ) j
          else COSLO j * (POW (i.castSucc) j + 1 / 1000000)) := by decide +kernel
  have hsum : (2 / 3 : ℝ) ≤
      ∑ j : Fin 48, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
    have key : ∀ i : Fin 6, (SIG i.castSucc : ℝ) / 16 ≤ σ → σ ≤ (SIG i.succ : ℝ) / 16 →
        (2 / 3 : ℝ) ≤ ∑ j : Fin 48, ((j.val : ℝ) + 1) ^ (-σ) *
          Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
      intro i hi1 hi2
      have hc' : (2 / 3 : ℝ) ≤ ∑ j : Fin 48,
          ((if 0 ≤ COSLO j then COSLO j * POW (i.succ) j
            else COSLO j * (POW (i.castSucc) j + 1 / 1000000) : ℚ) : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (hterm i)
        push_cast at h
        exact h
      refine hc'.trans (Finset.sum_le_sum fun j _ => ?_)
      let x : ℝ := (j.val : ℝ) + 1
      have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hxp : 0 ≤ x ^ (-σ) := Real.rpow_nonneg (by linarith) _
      have hl : (POW (i.succ) j : ℝ) ≤ x ^ (-σ) :=
        (hpow i.succ j).1.trans
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hi2]))
      have hu0 : x ^ (-σ) ≤ ((POW (i.castSucc) j + 1 / 1000000 : ℚ) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hi1])).trans (hpow i.castSucc j).2
      have hu : x ^ (-σ) ≤ (POW (i.castSucc) j : ℝ) + 1 / 1000000 := by
        simpa using hu0
      have hcosj := hcos j
      by_cases hs : 0 ≤ COSLO j
      · have hsR : (0 : ℝ) ≤ (COSLO j : ℝ) := by exact_mod_cast hs
        simp only [hs, if_true, Rat.cast_mul]
        calc (COSLO j : ℝ) * (POW (i.succ) j : ℝ) ≤ (COSLO j : ℝ) * x ^ (-σ) :=
              mul_le_mul_of_nonneg_left hl hsR
          _ ≤ Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) * x ^ (-σ) :=
              mul_le_mul_of_nonneg_right hcosj hxp
          _ = x ^ (-σ) * Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by ring
      · have hsR : (COSLO j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hs)
        simp only [hs, if_false, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
          Rat.cast_ofNat]
        calc (COSLO j : ℝ) * ((POW (i.castSucc) j : ℝ) + 1 / 1000000) ≤
              (COSLO j : ℝ) * x ^ (-σ) := mul_le_mul_of_nonpos_left hu hsR
          _ ≤ Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) * x ^ (-σ) :=
              mul_le_mul_of_nonneg_right hcosj hxp
          _ = x ^ (-σ) * Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by ring
    by_cases h9 : 16 * σ ≤ 9
    · refine key 0 ?_ ?_ <;> (norm_num [SIG]; linarith)
    by_cases h11 : 16 * σ ≤ 11
    · refine key 1 ?_ ?_ <;> (norm_num [SIG]; linarith)
    by_cases h13 : 16 * σ ≤ 13
    · refine key 2 ?_ ?_ <;> (norm_num [SIG]; linarith)
    by_cases h16 : 16 * σ ≤ 16
    · refine key 3 ?_ ?_ <;> (norm_num [SIG]; linarith)
    by_cases h24 : 16 * σ ≤ 24
    · refine key 4 ?_ ?_ <;> (norm_num [SIG]; linarith)
    · refine key 5 ?_ ?_ <;> (norm_num [SIG]; linarith)
  have hPre : (∑ n ∈ Finset.range 48,
      ((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I))).re =
      ∑ j : Fin 48, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
    change Complex.reCLM (∑ n ∈ Finset.range 48,
      ((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I))) = _
    rw [map_sum]
    change (∑ n ∈ Finset.range 48, (((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I))).re) = _
    rw [← Fin.sum_univ_eq_sum_range
      (fun n : ℕ => (((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I))).re) 48]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa using dirichlet_re_formula_35 σ ((j.val : ℝ) + 1) (by positivity)
  have herr := zeta_EM49_error_35 σ hmin hmax
  have hreal : |(riemannZeta ((σ : ℂ) + (35 / 2 : ℂ) * I)).re -
      (∑ j : Fin 48, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos ((35 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)))| ≤ 3 / 5 := by
    have h := (Complex.abs_re_le_norm (riemannZeta ((σ : ℂ) + (35 / 2 : ℂ) * I) -
      ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-((σ : ℂ) + (35 / 2 : ℂ) * I)))).trans herr
    rwa [Complex.sub_re, hPre] at h
  linarith [(abs_le.mp hreal).1, hsum]

open scoped Interval

/-- Zeta has positive real part along the vertical path at real part two. -/
private theorem zeta_re_pos_vertical (t : ℝ) : 0 < (riemannZeta (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  let f (n : ℕ) := 1 / (n : ℂ) ^ s
  have hre : s.re = 2 := by norm_num [s, Complex.mul_re]
  have hs : 1 < s.re := by rw [hre]; norm_num
  have hne : s ≠ 0 := by intro h; rw [h, zero_re] at hre; norm_num at hre
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hI : ∑ n ∈ Finset.range 2, f n = 1 := by
    simp [Finset.sum_range_succ, f, zero_cpow hne]
  have htail : riemannZeta s - 1 = ∑' n, f (n + 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, ← hsum.sum_add_tsum_nat_add 2, hI, add_sub_cancel_left]
  have hnorm (n : ℕ) : ‖f (n + 2)‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    dsimp only [f]
    rw [norm_div, norm_one, ← Complex.ofReal_natCast (n + 2),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrealI : ∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_succ]
  have hrealTail : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    rw [hasSum_zeta_two.tsum_eq, hrealI] at h
    linarith
  have hn : ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [htail, ← hrealTail, ← tsum_congr hnorm]
    apply norm_tsum_le_tsum_norm
    simpa only [hnorm] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hπ : Real.pi ^ 2 / 6 - 1 < 1 := by
    have hh := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith
  have h := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans_lt (hn.trans_lt hπ)
  rw [sub_re, one_re] at h
  change 0 < (riemannZeta s).re
  linarith [(abs_lt.mp h).1]

private lemma ii_vert {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun t : ℝ => f (2 + (t : ℂ) * I) * I) MeasureTheory.volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul _ continuousOn_const
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro t _; exact hS t)

private lemma ii_horiz {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (1 / 2) 2 := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro σ hσ; exact hS σ hσ)

private lemma cont_D : ContinuousOn (logDeriv riemannZeta)
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  have hZd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hZa := hZd.analyticOnNhd isOpen_compl_singleton
  have hsub : {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} ⊆ {1}ᶜ := fun s hs => hs.2.1
  have : ContinuousOn (fun s => deriv riemannZeta s / riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} :=
    (hZa.deriv.continuousOn.mono hsub).div (hZd.continuousOn.mono hsub) (fun s hs => hs.2.2)
  exact this

/-- Positivity along the horizontal edge keeps the argument term within one half. -/
private theorem zetaS_abs_lt_half_of_re_pos {T : ℝ} (hT : 0 < T)
    (htop : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re) :
    |LeanLab.HelfgottMajor.BookZeroS1127.zetaS T| < 1 / 2 := by
  let V (t : ℝ) : ℂ := 2 + (t : ℂ) * I
  let H (σ : ℝ) : ℂ := (σ : ℂ) + (T : ℂ) * I
  let U : Set ℂ := {s | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0}
  have hpre (t : ℝ) : 0 < (riemannZeta (V t)).re := zeta_re_pos_vertical t
  have hpos (σ : ℝ) (hσ : σ ∈ uIcc (1 / 2 : ℝ) 2) : 0 < (riemannZeta (H σ)).re := by
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    exact htop σ hσ.1 hσ.2
  have hvU (t : ℝ) : V t ∈ U := by
    have hv : (V t).re = 2 := by simp [V]
    refine ⟨by rw [hv]; norm_num, ?_, ?_⟩
    · intro h
      rw [h, one_re] at hv
      norm_num at hv
    · intro h
      have hp := hpre t
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hhU (σ : ℝ) (hσ : σ ∈ uIcc (1 / 2 : ℝ) 2) : H σ ∈ U := by
    have hr : (H σ).re = σ := by simp [H]
    have hi : (H σ).im = T := by simp [H]
    have ha : 1 / 2 ≤ σ := by rw [Set.uIcc_of_le (by norm_num)] at hσ; exact hσ.1
    refine ⟨by rw [hr]; linarith, ?_, ?_⟩
    · intro h
      rw [h, one_im] at hi
      exact hT.ne' hi.symm
    · intro h
      have hp := hpos σ hσ
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hD (s : ℂ) (hs : s ∈ U) (hp : 0 < (riemannZeta s).re) :
      HasDerivAt (fun w : ℂ => Complex.log (riemannZeta w)) (logDeriv riemannZeta s) s := by
    have h := (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hp))).comp s
      (differentiableAt_riemannZeta hs.2.1).hasDerivAt
    exact h.congr_deriv (by rw [logDeriv_apply]; ring)
  have hvD (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (V t)))
      (logDeriv riemannZeta (V t) * I) t := by
    have hv : HasDerivAt V I t := by
      simpa [V] using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add 2
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (hD (V t) (hvU t) (hpre t)).scomp t hv
  have hhD (σ : ℝ) (hσ : σ ∈ uIcc (1 / 2 : ℝ) 2) :
      HasDerivAt (fun σ : ℝ => Complex.log (riemannZeta (H σ))) (logDeriv riemannZeta (H σ)) σ := by
    have hh : HasDerivAt H 1 σ := by
      simpa [H] using ((hasDerivAt_id σ).ofReal_comp).add_const ((T : ℂ) * I)
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using
      (hD (H σ) (hhU σ hσ) (hpos σ hσ)).scomp σ hh
  have hvint : (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) =
      Complex.log (riemannZeta (V T)) - Complex.log (riemannZeta (V 0)) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hvD t)
      (ii_vert cont_D T hvU)
  have hhint : (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ)) =
      Complex.log (riemannZeta (H 2)) - Complex.log (riemannZeta (H (1 / 2))) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhD (ii_horiz cont_D T hhU)
  have he : V T = H 2 := by norm_num [V, H]
  have hzero : (Complex.log (riemannZeta (V 0))).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    refine ⟨(hpre 0).le, ?_⟩
    have h : riemannZeta (V 0) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by simp [V, riemannZeta_two]
    rw [h, ofReal_im]
  have hpath : LeanLab.HelfgottMajor.BookZeroS1127.zetaS T =
      (riemannZeta (H (1 / 2))).arg / Real.pi := by
    unfold LeanLab.HelfgottMajor.BookZeroS1127.zetaS
    change ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) -
      (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ))).im / Real.pi = _
    rw [hvint, hhint, he, sub_im, sub_im, sub_im, hzero]
    simp only [Complex.log_im]
    ring
  rw [hpath, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  have hp : 0 < (riemannZeta (H (1 / 2))).re := htop _ le_rfl (by norm_num)
  convert Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp) using 1
  ring


/-! ### A zero of zeta in the strip has multiplicity at least one -/

private theorem one_le_mult_zeta {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hne : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    apply DifferentiableOn.analyticAt (s := ({1} : Set ℂ)ᶜ)
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hne
  have hf : AnalyticOnNhd ℂ riemannZeta ({1} : Set ℂ)ᶜ := fun z hz => by
    apply DifferentiableOn.analyticAt (s := ({1} : Set ℂ)ᶜ)
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hz
  have hpre : IsPreconnected (({1} : Set ℂ)ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have hnotloc : ¬ (riemannZeta =ᶠ[𝓝 ρ] 0) := by
    intro hev
    have h2 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre
      (Set.mem_compl_singleton_iff.mpr hne) hev
      (Set.mem_compl_singleton_iff.mpr (by norm_num : (2 : ℂ) ≠ 1))
    rw [riemannZeta_two] at h2
    norm_num at h2
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => hnotloc (analyticOrderAt_eq_top.mp h)
  have hord0 : analyticOrderAt riemannZeta ρ ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hρ
  rw [Nat.one_le_iff_ne_zero]
  intro hc
  apply hord0
  rw [← Nat.cast_analyticOrderNatAt htop, hc]
  simp

/-! ### No strip zero of zeta at height 35 over 2 -/

private theorem zeta_zero_conj' {ρ : ℂ} (hz : riemannZeta ρ = 0) :
    riemannZeta (conj ρ) = 0 := by
  rw [riemannZeta_conj, hz, map_zero]

private theorem zeta_zero_one_sub' {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : riemannZeta (1 - ρ) = 0 := by
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs' : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h1
    exact lt_irrefl _ h1
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]

private theorem zeta_no_zero_height_35 {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : ρ.im ≠ 35 / 2 := by
  intro him
  have hright : ∀ σ : ℂ, riemannZeta σ = 0 → 1 / 2 ≤ σ.re → σ.re < 1 → σ.im ≠ 35 / 2 := by
    intro σ hz2 h2 h3 him2
    have hp : 0 < (riemannZeta ((σ.re : ℂ) + (35 / 2 : ℂ) * Complex.I)).re :=
      zeta_re_pos_at_35 σ.re h2 (by linarith)
    have heq : (riemannZeta ((σ.re : ℂ) + (35 / 2 : ℂ) * Complex.I)).re = 0 := by
      have hσ : σ = (σ.re : ℂ) + (35 / 2 : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp [him2]
      rw [← hσ, hz2]
      rfl
    linarith
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · exact hright ρ hz h h1 him
  · have hc : riemannZeta (1 - conj ρ) = 0 := by
      have := zeta_zero_one_sub' (zeta_zero_conj' hz) (by rw [conj_re]; exact h0)
        (by rw [conj_re]; exact h1)
      simpa using this
    exact hright _ hc (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
      (by simpa using him)

/-! ### The count bound at height 35 over 2 -/

private theorem bookCount_le_35 (χ : DirichletCharacter ℂ 1) :
    bookCount χ (35 / 2) ≤ 14784 / 10000 := by
  have hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 35 / 2 :=
    fun ρ hz h0 h1 => zeta_no_zero_height_35 hz h0 h1
  have hS : |LeanLab.HelfgottMajor.BookZeroS1127.zetaS (35 / 2)| < 1 / 2 :=
    zetaS_abs_lt_half_of_re_pos (by norm_num)
      (fun σ h1 h2 => by simpa using zeta_re_pos_at_35 σ h1 h2)
  have hweak := LeanLab.HelfgottMajor.BookZeroS1127b.book_362_weak_of χ (T := 35 / 2)
    (by norm_num) hord
  have hp4 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hp6 : Real.pi < 3.1416 := Real.pi_lt_d4
  have he9 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he9u : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpe_le : Real.pi * Real.exp 1 ≤ (3.1416 : ℝ) * 2.7182818286 :=
    mul_le_mul hp6.le he9u.le (le_of_lt he0) (by norm_num)
  have hpe_ge : (3.1415 : ℝ) * 2.7182818283 ≤ Real.pi * Real.exp 1 :=
    mul_le_mul hp4.le he9.le (by norm_num) hpi0.le
  have hup : 2 * (Real.pi * Real.exp 1) < 17.5 := by
    have h := hpe_le
    nlinarith [h, (by norm_num : (2:ℝ) * ((3.1416 : ℝ) * 2.7182818286) < 17.5)]
  have hlow : (16.9 : ℝ) ≤ 2 * (Real.pi * Real.exp 1) := by
    have h := hpe_ge
    nlinarith [h, (by norm_num : (16.9 : ℝ) ≤ 2 * ((3.1415 : ℝ) * 2.7182818283))]
  have h2pie_le : 2 * Real.pi * Real.exp 1 ≤ 17.5 := by linarith [hup]
  have hfrac_pos : 0 < (35 / 2) / (2 * Real.pi * Real.exp 1) :=
    div_pos (by norm_num) (by positivity)
  have hmain : bookMain 1 (35 / 2) ≤ 1 / 10 := by
    have hunfold : bookMain 1 (35 / 2) = (35 / 2) / (2 * Real.pi) *
        Real.log ((35 / 2) / (2 * Real.pi * Real.exp 1)) := by
      unfold bookMain
      norm_num
    rw [hunfold]
    have hfac : (35 / 2) / (2 * Real.pi) ≤ 2.79 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hlog : Real.log ((35 / 2) / (2 * Real.pi * Real.exp 1)) ≤ 1 / 30 := by
      have h := Real.log_le_sub_one_of_pos hfrac_pos
      have hx : (35 / 2) / (2 * Real.pi * Real.exp 1) ≤ 1 + 1 / 30 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hlow]
      linarith
    have hlog0 : 0 ≤ Real.log ((35 / 2) / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hup]
    have hfac0 : 0 ≤ (35 / 2) / (2 * Real.pi) := by positivity
    calc (35 / 2) / (2 * Real.pi) * Real.log ((35 / 2) / (2 * Real.pi * Real.exp 1))
        ≤ 2.79 * (1 / 30) := by gcongr
      _ ≤ 1 / 10 := by norm_num
  have herr : 5 / (48 * Real.pi * (35 / 2)) + 0.068 / (35 / 2) ^ 3 ≤ 1 / 300 := by
    have h1 : 5 / (48 * Real.pi * (35 / 2)) ≤ 5 / (48 * 3 * (35 / 2)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have h2 : 0.068 / (35 / 2 : ℝ) ^ 3 ≤ 1 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      norm_num
    calc 5 / (48 * Real.pi * (35 / 2)) + 0.068 / (35 / 2) ^ 3
        ≤ 5 / (48 * 3 * (35 / 2)) + 1 / 10000 := by linarith
      _ ≤ 1 / 300 := by norm_num
  have h1 := (abs_le.mp hweak).2
  have h2 := (abs_le.mp (le_of_lt hS)).2
  linarith


/-- The band caps the height at `2πe / q`, because `0 < q`. Proved, no input.

Degenerate cases: `q = 0` is excluded by `[NeZero q]`; the division is by a positive real
cast, so no Lean division by zero and no `Nat` division occurs. -/
private lemma card_split_band_top_ge {T : ℝ}
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [le_div_iff₀ hq]
  calc T * (q : ℝ) = (q : ℝ) * T := by ring
    _ ≤ 2 * Real.pi * Real.exp 1 := hband

/-- The window `1 < Im ρ` grows with the height: a strip zero of absolute imaginary part at
most `T` also has absolute imaginary part at most any `T' ≥ T`. Proved, no input.

Degenerate cases: at `T = T'` this is the identity; the empty set is contained in every set,
so the statement is not vacuous only when a zero exists, which is exactly what it is for. -/
private lemma card_split_window_subset (χ : DirichletCharacter ℂ q) {T T' : ℝ} (h : T ≤ T') :
    (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) ⊆
      (stripZeros_finite χ T').toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
  intro ρ hρ
  have hp := Finset.mem_filter.mp hρ
  have hz := (stripZeros_finite χ T).mem_toFinset.mp hp.1
  exact Finset.mem_filter.mpr
    ⟨(stripZeros_finite χ T').mem_toFinset.mpr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans h⟩, hp.2⟩

/-- The band bounds the conductor: `1 ≤ T` gives `q ≤ q * T ≤ 2πe < 18`, so `q ≤ 17`.
Proved from the two rational bounds on `π` and `exp 1`; no zero input.

Degenerate cases: `q = 1` is allowed, `q = 0` is excluded by `[NeZero q]`; `T` is real, so
no `Nat` subtraction or `Nat` division is involved. -/
private lemma card_split_band_mod_le {T : ℝ} (hT : 1 ≤ T)
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) : q ≤ 17 := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : (q : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hpi := Real.pi_lt_d4
  have hexp := Real.exp_one_lt_d9
  have hpie : Real.pi * Real.exp 1 < 3.1416 * 2.7182818286 := by
    nlinarith [hpi, hexp, Real.pi_pos, Real.exp_pos 1]
  have h2 : (q : ℝ) < 18 := by nlinarith
  have h3 : q < 18 := by exact_mod_cast h2
  omega

/-- LEAF. Conductor one, at the top height of the band: for a primitive character of modulus
`1` the strip zeros of `L(·, χ)` whose imaginary part lies in `(1, 2πe]` number at most one,
counted without multiplicity. This is the only conductor for which the window is not empty
above height `1` up to the full band height, so it is the block that carries the explicit
zero of `ζ` at height `14.1347…`; nothing is asserted about any other conductor and nothing
about multiplicities. -/
theorem book_count_band_above_one_mult_le_card_level_one (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 1) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1)).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by

  subst hq
  have hL : DirichletCharacter.LFunction χ = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  set T : ℝ := 35 / 2 with hT
  have hTpos : (0 : ℝ) < T := by rw [hT]; norm_num
  have h2pie_lt : 2 * Real.pi * Real.exp 1 < T := by
    rw [hT]
    have hp := Real.pi_lt_d4
    have he := Real.exp_one_lt_d9
    have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hpe : Real.pi * Real.exp 1 ≤ (3.1416 : ℝ) * 2.7182818286 :=
      mul_le_mul hp.le he.le (le_of_lt he0) (by norm_num)
    have hub : (2:ℝ) * ((3.1416 : ℝ) * 2.7182818286) < (17.5 : ℝ) := by norm_num
    nlinarith [hpe, hub]
  set W := (stripZeros_finite χ (2 * Real.pi * Real.exp 1)).toFinset.filter
    (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) with hW
  have hsub : W ⊆ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) := by
    intro ρ hρ
    obtain ⟨hmem, h0, h1⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, hre0, hre1, habs⟩ := (stripZeros_finite χ _).mem_toFinset.mp hmem
    refine Finset.mem_filter.mpr
      ⟨(stripZeros_finite χ T).mem_toFinset.mpr ⟨hz, hre0, hre1, ?_⟩, h0⟩
    rw [abs_of_nonneg h0] at habs ⊢
    exact habs.trans h2pie_lt.le
  have hw1 : ∀ ρ ∈ W, halfWeight T ρ.im * (mult χ ρ : ℝ) = (mult χ ρ : ℝ) := by
    intro ρ hρ
    obtain ⟨hmem, h0, h1⟩ := Finset.mem_filter.mp hρ
    have habs : |ρ.im| ≤ 2 * Real.pi * Real.exp 1 :=
      ((stripZeros_finite χ _).mem_toFinset.mp hmem).2.2.2
    have hne0 : ρ.im ≠ 0 := by linarith
    have hneT : ρ.im ≠ T := by
      intro hc
      rw [hc, abs_of_pos hTpos] at habs
      linarith
    unfold halfWeight
    rw [if_neg]
    · ring
    · intro hc
      rcases hc with h | h
      · exact hne0 h
      · exact hneT h
  have hsum_le : (∑ ρ ∈ W, (mult χ ρ : ℝ)) ≤ bookCount χ T := by
    have hbc : bookCount χ T = ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter
        (fun ρ => 0 ≤ ρ.im), halfWeight T ρ.im * (mult χ ρ : ℝ) := rfl
    rw [hbc]
    calc (∑ ρ ∈ W, (mult χ ρ : ℝ))
        = ∑ ρ ∈ W, halfWeight T ρ.im * (mult χ ρ : ℝ) := by
          exact (Finset.sum_congr rfl hw1).symm
      _ ≤ ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
            halfWeight T ρ.im * (mult χ ρ : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro ρ hρ _
          have hm : (0 : ℝ) ≤ (mult χ ρ : ℝ) := Nat.cast_nonneg _
          unfold halfWeight
          split_ifs <;> nlinarith
  have hcard_le : (W.card : ℝ) ≤ ∑ ρ ∈ W, (mult χ ρ : ℝ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hmem, -, -⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, hre0, hre1, -⟩ := (stripZeros_finite χ _).mem_toFinset.mp hmem
    have hz' : riemannZeta ρ = 0 := by rw [← hL]; exact hz
    have hne1 : ρ ≠ 1 := by
      intro h
      rw [h] at hre1
      simp at hre1
    have hone := one_le_mult_zeta hz' hne1
    have hme : mult χ ρ = analyticOrderNatAt riemannZeta ρ := by simp [mult, hL]
    rw [hme]
    exact_mod_cast hone
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (∑ ρ ∈ W, (mult χ ρ : ℝ)) = m :=
    ⟨∑ ρ ∈ W, mult χ ρ, by push_cast; ring⟩
  have hbound := bookCount_le_35 χ
  have hm2 : (m : ℝ) ≤ 14784 / 10000 := by rw [← hm]; linarith
  have hm1 : m ≤ 1 := by
    have h : (m : ℝ) < 2 := by linarith
    have h' : m < 2 := by exact_mod_cast h
    omega
  have hcard1 : W.card ≤ m := by
    have h1 : (W.card : ℝ) ≤ (m : ℝ) := by rw [← hm]; exact hcard_le
    exact_mod_cast h1
  omega

/-- LEAF. Conductors `2` to `6`, at the top height of the band: for a primitive character of
modulus `q` in that range the strip zeros of `L(·, χ)` with imaginary part in
`(1, 2πe / q]` number at most one, counted without multiplicity. The band height
`2πe / q` is at most `πe` here, so this block asks only that no two zeros of one such
`L`-function sit above height `1` below that fixed bound; multiplicities are not mentioned and
no statement is made about the conductors outside the block. -/
theorem book_count_band_above_one_mult_le_card_level_le_six (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  exact book_count_band_above_one_mult_le_card_level_le_six_of_leaves χ hχ hq2 hq6

/-- LEAF. Conductors `7` to `12`, at the top height of the band: for a primitive character of
modulus `q` in that range the strip zeros of `L(·, χ)` with imaginary part in
`(1, 2πe / q]` number at most one, counted without multiplicity. The band height is at most
`2πe / 7 < 1.6` here, so the window is a short one just above height `1`; the ζ-block and the
multiplicities are outside this leaf. -/
theorem book_count_band_above_one_mult_le_card_level_le_twelve (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hq12 : q ≤ 12) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  exact book_count_band_above_one_mult_le_card_level_le_twelve_of_leaves χ hχ hq7 hq12

/-- Every zero of the `L`-function of a non-principal character has multiplicity at least one:
`L(·, χ)` is entire and not identically zero at `2`, so the vanishing order at a zero is a
positive natural number. Proved, no input. -/
private lemma one_le_mult_LFunction {χ : DirichletCharacter ℂ q} (hχne : χ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  set f := DirichletCharacter.LFunction χ with hfdef
  have hf : AnalyticOnNhd ℂ f Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχne).analyticAt z
  have hana : AnalyticAt ℂ f ρ := hf ρ (Set.mem_univ ρ)
  have hne : f 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne) (by norm_num)
  have htop : analyticOrderAt f ρ ≠ ⊤ := by
    intro h
    have hzero : f =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp h
    have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ρ) hzero (Set.mem_univ (2 : ℂ))
    exact hne hall
  have h0 : analyticOrderAt f ρ ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hρ
  rw [Nat.one_le_iff_ne_zero]
  intro hc
  apply h0
  rw [← Nat.cast_analyticOrderNatAt htop, hc]
  simp

/-- LEAF. Conductors `13` to `17`, at the top height of the band: for a primitive character of
modulus `q` in that range the strip zeros of `L(·, χ)` with imaginary part in
`(1, 2πe / q]` number at most one, counted without multiplicity. The band height is at most
`2πe / 13 < 1.32` here, so the window is the shortest of the four blocks; since `q ≤ 17`
covers the whole band this block is the last one, and multiplicities are outside it. -/
theorem book_count_band_above_one_mult_le_card_level_le_seventeen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq13 : 13 ≤ q) (hq17 : q ≤ 17) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq13R : (13 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq13
  have hq17R : (q : ℝ) ≤ 17 := by exact_mod_cast hq17
  have hT : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
    rw [le_div_iff₀ hqpos, one_mul]
    nlinarith [Real.pi_gt_d4, Real.exp_one_gt_d9, hq17R]
  have hband : (q : ℝ) * (2 * Real.pi * Real.exp 1 / (q : ℝ)) ≤ 2 * Real.pi * Real.exp 1 := by
    have hcancel : (q : ℝ) * (2 * Real.pi * Real.exp 1 / (q : ℝ)) = 2 * Real.pi * Real.exp 1 := by
      field_simp
    rw [hcancel]
  have hsum := book_count_band_above_one_mult_le χ hχ hT hband
  have hχne : χ ≠ 1 := by
    intro h1
    have hone : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hcond : χ.conductor = q := (DirichletCharacter.isPrimitive_def χ).mp hχ
    omega
  have hcard_le : (((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) ≤
      ∑ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
        (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hmem, -, -⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, -, -, -⟩ := (stripZeros_finite χ _).mem_toFinset.mp hmem
    have hone := one_le_mult_LFunction hχne hz
    exact_mod_cast hone
  have hlt : (((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) < 2 := by linarith
  have hlt' : ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card < 2 := by exact_mod_cast hlt
  omega

/-- Assembly: the counting half of the band bound follows from the four conductor blocks and
the two arithmetic facts about the band. The band caps the height at `2πe / q`, the window is
monotone in the height, so the count at `T` is at most the count at the top height; the band
also bounds the conductor by `17`, and the four blocks cover `q = 1` and `2 ≤ q ≤ 6`,
`7 ≤ q ≤ 12`, `13 ≤ q ≤ 17`. -/
theorem book_count_band_above_one_mult_le_card_split (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have htop : T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := card_split_band_top_ge hband
  have hmono : ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤
      ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
        (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card :=
    Finset.card_le_card (card_split_window_subset χ htop)
  have hq17 : q ≤ 17 := card_split_band_mod_le hT hband
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rcases eq_or_ne q 1 with h1 | h1
  · have hqR : (q : ℝ) = 1 := by rw [h1]; norm_num
    have htop1 : 2 * Real.pi * Real.exp 1 / (q : ℝ) = 2 * Real.pi * Real.exp 1 := by
      rw [hqR, div_one]
    rw [htop1] at hmono
    exact hmono.trans (book_count_band_above_one_mult_le_card_level_one χ hχ h1)
  · have h2 : 2 ≤ q := by omega
    by_cases h6 : q ≤ 6
    · exact hmono.trans (book_count_band_above_one_mult_le_card_level_le_six χ hχ h2 h6)
    · have h7 : 7 ≤ q := by omega
      by_cases h12 : q ≤ 12
      · exact hmono.trans
          (book_count_band_above_one_mult_le_card_level_le_twelve χ hχ h7 h12)
      · have h13 : 13 ≤ q := by omega
        exact hmono.trans
          (book_count_band_above_one_mult_le_card_level_le_seventeen χ hχ h13 hq17)

#print axioms book_count_band_above_one_mult_le_card_level_one

#print axioms book_count_band_above_one_mult_le_card_split

end LeanLab.HelfgottMajor.ZeroCount1623
