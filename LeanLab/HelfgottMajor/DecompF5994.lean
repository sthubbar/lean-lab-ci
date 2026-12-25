import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.HelfgottMajor.DecompF6103
/-!
# Split of the seventeen grid upper bound, FREE-nv-11 task5994
The target `seventeen_grid_upper` in `SPLIT_critical_zero_height_grid.lean` states that for a
primitive Dirichlet character `χ` modulo `17` and every `k < 100`, the norm of `L(1/2 + t i, χ)`
at `t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`. This is a certified numerical
grid bound over `100` points.
The split divides the `100` grid points into four blocks of `25` consecutive `k` values. Each
leaf covers one block and is strictly easier than the full `100` point statement. The assembly
recombines the four blocks by case analysis on `k`.
AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
variable {q : ℕ} [NeZero q]
/-- Every first-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_first_quarter_in_unit (k : ℕ) (hk : k < 25) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk24 : (k : ℝ) ≤ 24 := by exact_mod_cast (show k ≤ 24 by omega)
  constructor <;> linarith
/-- Every second-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_second_quarter_in_unit (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk25 : (25 : ℝ) ≤ k := by exact_mod_cast hk
  have hk49 : (k : ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
  constructor <;> linarith
/-- Every third-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_third_quarter_in_unit (k : ℕ) (hk : 50 ≤ k) (hk' : k < 75) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hk74 : (k : ℝ) ≤ 74 := by exact_mod_cast (show k ≤ 74 by omega)
  constructor <;> linarith
/-- Every fourth-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_fourth_quarter_in_unit (k : ℕ) (hk : 75 ≤ k) (hk' : k < 100) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk75 : (75 : ℝ) ≤ k := by exact_mod_cast hk
  have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
  constructor <;> linarith
/-- LEAF. Grid upper bound on the first quarter of the grid. For `χ` primitive modulo `17` and
`k < 25`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers the first `25` of the `100` certified points. -/
theorem seventeen_grid_upper_first_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 25) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact seventeen_grid_upper χ hχ hq k (by omega)
private theorem nat_cpow_taylor_cert_F8864_cmfu0 {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (s A B : ℂ) (l δ e d : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s.re)
    (hlog : |Real.log n-l| ≤ δ) (hclose : ‖s‖*δ < 1)
    (hz : ‖(-s)*(l:ℂ)/K‖ ≤ 0.6) (hA : ‖A‖ ≤ 1)
    (hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s)*(l:ℂ)/K)^j / j.factorial)-A‖ ≤ e)
    (hPow : ‖A^K-B‖ ≤ d) :
    ‖(n:ℂ)^(-s)-B‖ ≤ 2*‖s‖*δ + K*(2 / 1000000000 + e)+d := by
  let z := (-s)*(l:ℂ)/K
  have hK' : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hlr : ((-s)*(l:ℂ)).re ≤ 0 := by
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hl
  have hzr : z.re ≤ 0 := by
    dsimp [z]
    rw [← Complex.ofReal_natCast K, Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hlr (Nat.cast_nonneg _)
  have hb : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hzr
  have hlarge : ‖Complex.exp ((-s)*(l:ℂ))‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hlr
  have hδ : ‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ ≤ ‖s‖*δ := by
    rw [← mul_sub, ← Complex.ofReal_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl ((-s)*(l:ℂ))
    ((-s)*(Real.log n:ℂ)) (hδ.trans_lt hclose)
  have hd : ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖ ≤ 2*‖s‖*δ := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n, ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
    calc _ ≤ (1+1)*‖Complex.exp ((-s)*(l:ℂ))‖*‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ := hdiff
         _ ≤ (1+1)*1*(‖s‖*δ) := by gcongr
         _ = _ := by ring
  let P := ∑ j ∈ Finset.range 10, z^j/j.factorial
  have he : ‖Complex.exp z-P‖ ≤ 0.000000002 := by
    have h := Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0<10)
    refine h.trans ?_
    calc _ ≤ (0.6:ℝ)^10*((11:ℝ)*((Nat.factorial 10:ℝ)*10)⁻¹) := by gcongr <;> norm_num
         _ ≤ _ := by norm_num [Nat.factorial]
  have hbase : ‖Complex.exp z-A‖ ≤ 0.000000002+e :=
    (norm_sub_le_norm_sub_add_norm_sub _ P _).trans (add_le_add he hTaylor)
  have hpower (k : ℕ) : ‖Complex.exp z^k-A^k‖ ≤ k*(0.000000002+e) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : Complex.exp z^(k+1)-A^(k+1) =
          (Complex.exp z^k-A^k)*A + Complex.exp z^k*(Complex.exp z-A) := by ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,norm_pow]
      have hk := pow_le_one₀ (norm_nonneg _) hb (n := k)
      calc _ ≤ (k*(0.000000002+e))*1+1*(0.000000002+e) := by
               have hae := (norm_nonneg _).trans hbase
               have hk' := (norm_nonneg _).trans ih
               gcongr
           _ = _ := by push_cast; ring
  have hprod : Complex.exp ((-s)*(l:ℂ)) = Complex.exp z^K := by
    rw [← Complex.exp_nat_mul]
    dsimp [z]
    congr 1
    field_simp <;> ring
  calc _ ≤ ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖+
          ‖Complex.exp ((-s)*(l:ℂ))-B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖s‖*δ + (‖Complex.exp z^K-A^K‖+‖A^K-B‖) := by
         apply add_le_add hd
         rw [hprod]
         exact norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hpower K,hPow]
private theorem norm_le_abs_re_add_abs_im_cmfu0 (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h0 : 0 ≤ |z.re| + |z.im| := by positivity
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt ((|z.re| + |z.im|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |z.re| + |z.im| := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h0]
private theorem exp_iq_enclosure_cmfu0 (q : ℚ) (hq : |q| ≤ 6) :
    |Real.cos (q : ℝ) -
        ((∑ n ∈ Finset.range 13, (-1 : ℚ) ^ n * q ^ (2 * n) / ((2 * n).factorial : ℚ)) : ℝ)| ≤
        1 / 1000000 ∧
    |Real.sin (q : ℝ) -
        ((∑ n ∈ Finset.range 13, (-1 : ℚ) ^ n * q ^ (2 * n + 1) /
          ((2 * n + 1).factorial : ℚ)) : ℝ)| ≤ 1 / 1000000 := by
  let cosPoly : ℚ → ℚ := fun z =>
    ∑ n ∈ Finset.range 13, (-1 : ℚ) ^ n * z ^ (2 * n) / ((2 * n).factorial : ℚ)
  let sinPoly : ℚ → ℚ := fun z =>
    ∑ n ∈ Finset.range 13, (-1 : ℚ) ^ n * z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)
  let y : ℝ := (q : ℝ)
  let z : ℂ := (y : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 6 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hh : ((|q| : ℚ) : ℝ) ≤ ((6 : ℚ) : ℝ) := by exact_mod_cast hq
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
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hn, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hcos : (∑ n ∈ Finset.range 13, a (2 * n)) = ((cosPoly q : ℝ) : ℂ) := by
    simp only [a, hev, cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, y]
  have hsin : (∑ n ∈ Finset.range 13, a (2 * n + 1)) = ((sinPoly q : ℝ) : ℂ) * Complex.I := by
    simp only [sinPoly, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [a, hod, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, y]
    ring
  have hb : ‖Complex.exp z - (∑ n ∈ Finset.range 26, a n)‖ ≤ 1 / 1000000 := by
    refine (Complex.exp_bound' (x := z) (n := 26) ?_).trans ?_
    · have h27 : ((Nat.succ 26 : ℕ) : ℝ) = 27 := by norm_num
      rw [h27, div_le_iff₀ (by norm_num : (0 : ℝ) < 27)]
      linarith
    · have hp := pow_le_pow_left₀ (norm_nonneg z) hz 26
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hp (by norm_num [Nat.factorial] : (0 : ℝ) ≤ Nat.factorial 26))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      norm_num [Nat.factorial]
  rw [show 26 = 2 * 13 by rfl, heosum, hcos, hsin] at hb
  constructor
  · have h := (Complex.abs_re_le_norm _).trans hb
    have h' : |Real.cos (q : ℝ) - (cosPoly q : ℝ)| ≤ 1 / 1000000 := by
      simpa [z, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re] using h
    simpa [cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using h'
  · have h := (Complex.abs_im_le_norm _).trans hb
    have h' : |Real.sin (q : ℝ) - (sinPoly q : ℝ)| ≤ 1 / 1000000 := by
      simpa [z, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im] using h
    simpa [sinPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using h'
private theorem logFormula_bound_cmfu0 (n : ℕ) (hn : 1 ≤ n) (hn33 : n ≤ 50) :
    |Real.log n - (((⌊(10 : ℚ) ^ 6 * (((Nat.clog 2 n : ℚ) * (69314718 / 100000000 : ℚ)) - ∑ j ∈ Finset.range 30, (1 - (n : ℚ) / (2 : ℚ) ^ (Nat.clog 2 n)) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 : ℝ)| ≤ 1 / 500000 := by
  let b := Nat.clog 2 n
  let x : ℚ := 1 - (n : ℚ) / 2 ^ b
  let u : ℚ := b * (69314718 / 100000000 : ℚ) - ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  have htab : ∀ j : Fin 51, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2 ^ (Nat.clog 2 j.val) ∧
      2 ^ (Nat.clog 2 j.val) ≤ 2 * j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, Nat.lt_succ_of_le hn33⟩ (lt_of_lt_of_le Nat.zero_lt_one hn)
  change b ≤ 9 at hb
  change n ≤ 2 ^ b at hl
  change 2 ^ b ≤ 2 * n at hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2 ^ b := by exact_mod_cast hl
  have hbh : (2 : ℝ) ^ b ≤ 2 * n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2 ^ b := by simp [x]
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
  have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10 : ℚ) ^ 6 * u)
  have hfloor' := Int.lt_floor_add_one ((10 : ℚ) ^ 6 * u)
  have hround : ((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 ≤ u ∧
      u < ((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 + 1 / (10 : ℚ) ^ 6 := by
    constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 : ℝ) ≤ (u : ℝ) ∧
      (u : ℝ) < (((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 : ℝ) + 1 / (10 : ℚ) ^ 6 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < (((((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6) + 1 / (10 : ℚ) ^ 6 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi
      exact hi
  have hlog2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hlog2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hsum_abs : |(∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1)) + Real.log (1 - (x : ℝ))| ≤ 1/100000000 := he.trans he'
  have hlog2approx : |(69314718 / 100000000 : ℝ) - Real.log 2| ≤ 1/1000000000 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hubl : |(u : ℝ) - Real.log n| ≤ 1/100000000 + (b:ℝ)*(1/1000000000) := by
    have hrew : (u:ℝ) - Real.log n = -((∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1)) + Real.log (1 - (x : ℝ))) + (b:ℝ)*((69314718/100000000:ℝ) - Real.log 2) := by
      rw [hu, heq]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    have := mul_le_mul_of_nonneg_left hlog2approx (Nat.cast_nonneg (α:=ℝ) b)
    linarith
  have hb9' : (b:ℝ)* (1/1000000000) ≤ 1/100000000 := by nlinarith
  have hfinal : |Real.log n - (((⌊(10 : ℚ) ^ 6 * u⌋ : ℤ):ℚ)/(10 : ℚ)^6 : ℝ)| ≤ 1/500000 := by
    have h := abs_le.mp hubl
    have hr := hround'
    rw [abs_le]
    constructor <;> linarith
  simpa [u, x, b] using hfinal
private theorem logFormula_bound9_cmfu0 (n : ℕ) (hn : 1 ≤ n) (hn356 : n ≤ 356) :
    |Real.log n - (((⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 n : ℚ) * (69314718 / 100000000 : ℚ)) - ∑ j ∈ Finset.range 30, (1 - (n : ℚ) / (2 : ℚ) ^ (Nat.clog 2 n)) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9 : ℝ)| ≤ 1 / 25000000 := by
  let b := Nat.clog 2 n
  let x : ℚ := 1 - (n : ℚ) / 2 ^ b
  let u : ℚ := b * (69314718 / 100000000 : ℚ) - ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  have htab : ∀ j : Fin 357, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2 ^ (Nat.clog 2 j.val) ∧
      2 ^ (Nat.clog 2 j.val) ≤ 2 * j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, Nat.lt_succ_of_le hn356⟩ (lt_of_lt_of_le Nat.zero_lt_one hn)
  change b ≤ 9 at hb
  change n ≤ 2 ^ b at hl
  change 2 ^ b ≤ 2 * n at hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2 ^ b := by exact_mod_cast hl
  have hbh : (2 : ℝ) ^ b ≤ 2 * n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2 ^ b := by simp [x]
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
  have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10 : ℚ) ^ 9 * u)
  have hfloor' := Int.lt_floor_add_one ((10 : ℚ) ^ 9 * u)
  have hround : ((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9 ≤ u ∧
      u < ((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9 + 1 / (10 : ℚ) ^ 9 := by
    constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9 : ℝ) ≤ (u : ℝ) ∧
      (u : ℝ) < (((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9 : ℝ) + 1 / (10 : ℚ) ^ 9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < (((((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 9) + 1 / (10 : ℚ) ^ 9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi
      exact hi
  have hlog2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hlog2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hsum_abs : |(∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1)) + Real.log (1 - (x : ℝ))| ≤ 1/100000000 := he.trans he'
  have hlog2approx : |(69314718 / 100000000 : ℝ) - Real.log 2| ≤ 1/1000000000 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hubl : |(u : ℝ) - Real.log n| ≤ 1/100000000 + (b:ℝ)*(1/1000000000) := by
    have hrew : (u:ℝ) - Real.log n = -((∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1)) + Real.log (1 - (x : ℝ))) + (b:ℝ)*((69314718/100000000:ℝ) - Real.log 2) := by
      rw [hu, heq]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    have := mul_le_mul_of_nonneg_left hlog2approx (Nat.cast_nonneg (α:=ℝ) b)
    linarith
  have hb9' : (b:ℝ)* (1/1000000000) ≤ 1/100000000 := by nlinarith
  have hfinal : |Real.log n - (((⌊(10 : ℚ) ^ 9 * u⌋ : ℤ):ℚ)/(10 : ℚ)^9 : ℝ)| ≤ 1/25000000 := by
    have h := abs_le.mp hubl
    have hr := hround'
    rw [abs_le]
    constructor <;> linarith
  simpa [u, x, b] using hfinal
private theorem log9_real_approx_cmfu0 (i : Fin 356) :
    |Real.log (i.val + 1) - ((⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℝ) / 1000000000| ≤ 1 / 25000000 := by
  have h := logFormula_bound9_cmfu0 (i.val + 1) (by omega) (by omega)
  convert h using 1 <;> norm_num

private theorem log9_nonneg_cmfu0 (i : Fin 356) :
    0 ≤ ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  by_cases hn : i.val + 1 = 1
  · have hi : i = 0 := by apply Fin.ext; omega
    subst i
    decide +kernel
  · have hn2 : 2 ≤ i.val + 1 := by omega
    have hlog := log9_real_approx_cmfu0 i
    have habs := abs_le.mp hlog
    have hgt : (0 : ℝ) < ((⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℝ) / 1000000000 := by
      have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast hn2 : (2 : ℝ) ≤ i.val + 1)
      linarith [habs.2, hlog2, Real.log_two_gt_d9]
    have hR : (0 : ℝ) < ((⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℝ) := by
      have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).mp hgt
      rw [zero_mul] at h
      exact h
    exact_mod_cast hR.le

private theorem log9_le_six_e9_cmfu0 (i : Fin 356) :
    ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ ≤ 6000000000 := by
  have hn356 : i.val + 1 ≤ 356 := by omega
  have hlogle : Real.log (i.val + 1) ≤ 6 - 1 / 100 := by
    have hnpos : (0 : ℝ) < i.val + 1 := by positivity
    have hratio : (0 : ℝ) < (i.val + 1 : ℝ) / 256 := by positivity
    have hlogr := Real.log_le_sub_one_of_pos hratio
    have hsplit : Real.log ((i.val + 1 : ℝ) / 256) =
        Real.log (i.val + 1) - 8 * Real.log 2 := by
      rw [Real.log_div hnpos.ne' (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num,
        Real.log_pow]
      norm_num
    have hnle : (i.val + 1 : ℝ) ≤ 356 := by exact_mod_cast hn356
    have hrle : (i.val + 1 : ℝ) / 256 - 1 ≤ 25 / 64 := by linarith
    rw [hsplit] at hlogr
    linarith [hlogr, hrle, Real.log_two_lt_d9]
  have hlog := log9_real_approx_cmfu0 i
  have habs := abs_le.mp hlog
  have hdiv : ((⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℝ) / 1000000000 ≤ 6 := by
    linarith [habs.1, hlogle]
  have hR := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).mp hdiv
  have hZi : ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
      ∑ j ∈ Finset.range 30, (1 - (((i.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1))) ^ (j + 1) / (j + 1))⌋ ≤ 6 * 1000000000 := by
    exact_mod_cast hR
  omega



private theorem log9_chunk_00_cmfu0 (ji : Fin 16) :
    (![0, 693147180, 1098612287, 1386294360, 1609437910, 1791759467, 1945910147, 2079441540, 2197224575, 2302585090, 2397895270, 2484906647, 2564949355, 2639057327, 2708050198, 2772588720] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (0 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((0 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (0 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_01_cmfu0 (ji : Fin 16) :
    (![2833213341, 2890371755, 2944438976, 2995732270, 3044522434, 3091042450, 3135494213, 3178053827, 3218875822, 3258096535, 3295836863, 3332204507, 3367295827, 3401197378, 3433987201, 3465735900] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (1 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((1 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (1 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_02_cmfu0 (ji : Fin 16) :
    (![3496507558, 3526360521, 3555348058, 3583518935, 3610917909, 3637586156, 3663561642, 3688879450, 3713572063, 3737669614, 3761200112, 3784189630, 3806662486, 3828641393, 3850147598, 3871201007] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (2 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((2 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (2 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_03_cmfu0 (ji : Fin 16) :
    (![3891820294, 3912023002, 3931825629, 3951243715, 3970291910, 3988984043, 4007333181, 4025351687, 4043051264, 4060443007, 4077537440, 4094344558, 4110873860, 4127134381, 4143134723, 4158883080] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (3 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((3 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (3 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_04_cmfu0 (ji : Fin 16) :
    (![4174387265, 4189654738, 4204692615, 4219507701, 4234106500, 4248495238, 4262679873, 4276666115, 4290459437, 4304065089, 4317488109, 4330733336, 4343805417, 4356708822, 4369447848, 4382026630] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (4 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((4 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (4 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_05_cmfu0 (ji : Fin 16) :
    (![4394449150, 4406719243, 4418840603, 4430816794, 4442651252, 4454347292, 4465908114, 4477336810, 4488636365, 4499809666, 4510859502, 4521788573, 4532599489, 4543294778, 4553876887, 4564348187] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (5 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((5 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (5 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_06_cmfu0 (ji : Fin 16) :
    (![4574710974, 4584967474, 4595119846, 4605170182, 4615120512, 4624972809, 4634728984, 4644390895, 4653960346, 4663439090, 4672828830, 4682131223, 4691347878, 4700480361, 4709530197, 4718498867] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (6 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((6 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (6 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_07_cmfu0 (ji : Fin 16) :
    (![4727387814, 4736198444, 4744932124, 4753590187, 4762173930, 4770684620, 4779123489, 4787491738, 4795790541, 4804021040, 4812184351, 4820281561, 4828313733, 4836281903, 4844187082, 4852030260] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (7 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((7 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (7 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_08_cmfu0 (ji : Fin 16) :
    (![4859812399, 4867534445, 4875197318, 4882801918, 4890349123, 4897839795, 4905274773, 4912654881, 4919980921, 4927253680, 4934473928, 4941642418, 4948759885, 4955827053, 4962844625, 4969813295] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (8 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((8 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (8 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_09_cmfu0 (ji : Fin 16) :
    (![4976733737, 4983606617, 4990432582, 4997212269, 5003946301, 5010635289, 5017279832, 5023880516, 5030437916, 5036952597, 5043425112, 5049856002, 5056245800, 5062595028, 5068904197, 5075173810] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (9 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((9 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (9 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_10_cmfu0 (ji : Fin 16) :
    (![5081404360, 5087596330, 5093750196, 5099866423, 5105945469, 5111987783, 5117993807, 5123963974, 5129898710, 5135798432, 5141663552, 5147494472, 5153291590, 5159055294, 5164785969, 5170483990] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (10 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((10 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (10 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_11_cmfu0 (ji : Fin 16) :
    (![5176149728, 5181783545, 5187385801, 5192956846, 5198497026, 5204006682, 5209486148, 5214935753, 5220355820, 5225746669, 5231108612, 5236441958, 5241747010, 5247024067, 5252273423, 5257495367] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (11 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((11 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (11 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_12_cmfu0 (ji : Fin 16) :
    (![5262690184, 5267858154, 5272999554, 5278114654, 5283203724, 5288267026, 5293304820, 5298317362, 5303304903, 5308267692, 5313205974, 5318119989, 5323009974, 5327876164, 5332718788, 5337538075] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (12 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((12 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (12 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_13_cmfu0 (ji : Fin 16) :
    (![5342334247, 5347107526, 5351858128, 5356586270, 5361292161, 5365976010, 5370638023, 5375278403, 5379897349, 5384495058, 5389071725, 5393627541, 5398162697, 5402677377, 5407171766, 5411646047] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (13 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((13 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (13 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_14_cmfu0 (ji : Fin 16) :
    (![5416100397, 5420534994, 5424950013, 5429345624, 5433721999, 5438079304, 5442417706, 5446737367, 5451038449, 5455321110, 5459585509, 5463831800, 5468060136, 5472270669, 5476463547, 5480638918] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (14 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((14 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (14 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_15_cmfu0 (ji : Fin 16) :
    (![5484796929, 5488937721, 5493061438, 5497168220, 5501258206, 5505331531, 5509388332, 5513428741, 5517452891, 5521460913, 5525452934, 5529429083, 5533389484, 5537334262, 5541263540, 5545177440] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (15 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((15 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (15 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_16_cmfu0 (ji : Fin 16) :
    (![5549076079, 5552959579, 5556828056, 5560681625, 5564520402, 5568344498, 5572154027, 5575949098, 5579729820, 5583496303, 5587248653, 5590986975, 5594711374, 5598421953, 5602118815, 5605802061] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (16 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((16 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (16 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_17_cmfu0 (ji : Fin 16) :
    (![5609471790, 5613128101, 5616771092, 5620400860, 5624017501, 5627621108, 5631211776, 5634789598, 5638354664, 5641907065, 5645446892, 5648974233, 5652489175, 5655991805, 5659482210, 5662960475] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (17 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((17 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (17 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_18_cmfu0 (ji : Fin 16) :
    (![5666426683, 5669880917, 5673323262, 5676753797, 5680172603, 5683579762, 5686975351, 5690359449, 5693732133, 5697093481, 5700443568, 5703782469, 5707110259, 5710427012, 5713732800, 5717027696] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (18 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((18 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (18 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_19_cmfu0 (ji : Fin 16) :
    (![5720311771, 5723585096, 5726847742, 5730099777, 5733341271, 5736572292, 5739792907, 5743003182, 5746203185, 5749392980, 5752572633, 5755742208, 5758901768, 5762051377, 5765191097, 5768320990] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (19 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((19 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (19 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_20_cmfu0 (ji : Fin 16) :
    (![5771441118, 5774551540, 5777652318, 5780743510, 5783825177, 5786897376, 5789960165, 5793013603, 5796057745, 5799092649, 5802118370, 5805134963, 5808142484, 5811140987, 5814130526, 5817111154] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (20 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((20 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (20 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_21_cmfu0 (ji : Fin 16) :
    (![5820082925, 5823045890, 5826000102, 5828945612, 5831882472, 5834810732, 5837730442, 5840641652, 5843544411, 5846438770, 5849324774, 5852202474, 5855071917, 5857933149, 5860786218, 5863631170] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (21 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((21 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (21 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel

private theorem log9_chunk_22_cmfu0 (ji : Fin 16) :
    (![5866468051, 5869296908, 5872117784, 5874930725, 5877735776, 5880532981, 5883322383, 5886104026, 5888877953, 5891644206, 5894402829, 5897153862, 5899897348, 5902633328, 5905361843, 5908082933] : Fin 16 → ℤ) ji = ⌊(10 : ℚ) ^ 9 * (((Nat.clog 2 (22 * 16 + ji.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
    ∑ j ∈ Finset.range 30, (1 - (((22 * 16 + ji.val + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (22 * 16 + ji.val + 1))) ^ (j + 1) / (j + 1))⌋ := by
  fin_cases ji <;> decide +kernel
private lemma rpow_three_halves_le_cmfu0 (x q : ℝ) (hx0 : 0 ≤ x) (hq : 0 ≤ q) (h : x^3 ≤ q^2) :
    x ^ ((3:ℝ)/2) ≤ q := by
  have hu0 : 0 ≤ x ^ ((3:ℝ)/2) := Real.rpow_nonneg hx0 _
  have hsq : (x ^ ((3:ℝ)/2))^2 = x^3 := by
    rcases eq_or_lt_of_le hx0 with hx | hxpos
    · rw [← hx]; simp [Real.zero_rpow]
    · rw [← Real.rpow_natCast (x ^ ((3:ℝ)/2)) 2, ← Real.rpow_mul hx0]
      norm_num
  have hle : (x ^ ((3:ℝ)/2))^2 ≤ q^2 := by rw [hsq]; exact h
  have hq2 := sq_le_sq.mp hle
  rw [abs_of_nonneg hu0, abs_of_nonneg hq] at hq2
  exact hq2
private theorem sum_Icc1_eq_sum_range_gen_cmfu0 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ j ∈ Finset.range n, f (j + 1) := by
  have hset : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg f (Nat.add_comm 1 j)
private theorem sum16_bound_N20_cmfu0 :
    (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (20 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) ≤ 18/100 := by
  let qT : Fin 16 → ℚ := ![(11131196/1000000000), (11082411/1000000000), (11033981/1000000000), (10985902/1000000000), (10938172/1000000000), (10890787/1000000000), (10843742/1000000000), (10797036/1000000000), (10750663/1000000000), (10704622/1000000000), (10658908/1000000000), (10613519/1000000000), (10568451/1000000000), (10523701/1000000000), (10479266/1000000000), (10435143/1000000000)]
  have hqpos : ∀ i : Fin 16, (0:ℚ) ≤ qT i := by decide +kernel
  have hqtab : ∀ i : Fin 16, ((17:ℚ)/(340 + (i.val + 1))) ^ 3 ≤ (qT i)^2 := by decide +kernel
  have hsumq : ∑ i : Fin 16, qT i ≤ (18/100 : ℚ) := by decide +kernel
  have hIcc : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (20 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) =
      ∑ i : Fin 16, ((17:ℝ)/(340 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2) := by
    rw [sum_Icc1_eq_sum_range_gen_cmfu0]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((17:ℝ)/(340 + (j : ℝ) + 1)) ^ ((3:ℝ)/2)) 16]
    apply Finset.sum_congr rfl
    intro j hj
    have hj16 : j < 16 := Finset.mem_range.mp hj
    push_cast
    have hy0 : (0:ℝ) < (340 + (j:ℝ) + 1)/17 := by positivity
    have hxe : 20 + ((j:ℝ) + 1)/17 = (340 + (j:ℝ) + 1)/17 := by field_simp; ring
    rw [hxe]
    rw [Real.rpow_neg hy0.le (3 / 2)]
    rw [← Real.inv_rpow hy0.le (3 / 2)]
    congr 1
    field_simp <;> ring
  rw [hIcc]
  calc ∑ i : Fin 16, ((17:ℝ)/(340 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2)
      ≤ ∑ i : Fin 16, (qT i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        let x : ℝ := (17:ℝ)/(340 + (i.val : ℝ) + 1)
        have hx0 : 0 ≤ x := by positivity
        have hq0 : (0:ℝ) ≤ (qT i : ℝ) := by exact_mod_cast hqpos i
        have hrat := hqtab i
        have hratR : x^3 ≤ ((qT i : ℝ))^2 := by
          have hcast : x = (((17:ℚ)/(340 + (i.val + 1))) : ℝ) := by
            dsimp [x]; push_cast; ring
          have h' : (((17:ℚ)/(340 + (i.val + 1)) : ℚ) : ℝ) ^ 3 ≤ (((qT i)^2 : ℚ) : ℝ) := by
            exact_mod_cast hrat
          rw [hcast]
          simpa using h'
        exact rpow_three_halves_le_cmfu0 x (qT i : ℝ) hx0 hq0 hratR
    _ ≤ 18/100 := by
        have h := hsumq
        have h' : ((∑ i : Fin 16, qT i : ℚ) : ℝ) ≤ ((18/100 : ℚ) : ℝ) := by exact_mod_cast h
        simpa using h'
private theorem horner_exp16_pair_cmfu0 (L TT : ℤ) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 3200000000000000
    let E : ℤ := 362880 * D ^ 9
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    pairC q0 = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := by
  intros gmul Z D E q9 q8 q7 q6 q5 q4 q3 q2 q1 q0 pairC
  have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp [gmul] <;> ring
  have hstepC (c : ℤ) (v : ℤ × ℤ) : pairC (c + v.1, v.2) = (c : ℂ) + pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp <;> ring
  have hq9 : pairC q9 = 1 := by simp [q9, pairC]
  have hq8 : pairC q8 = (9 * D : ℂ) + pairC Z * pairC q9 := by
    rw [show pairC q8 = pairC (let v := gmul Z q9; (9 * D + v.1, v.2)) from rfl, hstepC, hgmulC]
    simp
  have hq7 : pairC q7 = (72 * D ^ 2 : ℂ) + pairC Z * pairC q8 := by
    rw [show pairC q7 = pairC (let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)) from rfl, hstepC, hgmulC, hq8]
    simp
  have hq6 : pairC q6 = (504 * D ^ 3 : ℂ) + pairC Z * pairC q7 := by
    rw [show pairC q6 = pairC (let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)) from rfl, hstepC, hgmulC, hq7]
    simp
  have hq5 : pairC q5 = (3024 * D ^ 4 : ℂ) + pairC Z * pairC q6 := by
    rw [show pairC q5 = pairC (let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)) from rfl, hstepC, hgmulC, hq6]
    simp
  have hq4 : pairC q4 = (15120 * D ^ 5 : ℂ) + pairC Z * pairC q5 := by
    rw [show pairC q4 = pairC (let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)) from rfl, hstepC, hgmulC, hq5]
    simp
  have hq3 : pairC q3 = (60480 * D ^ 6 : ℂ) + pairC Z * pairC q4 := by
    rw [show pairC q3 = pairC (let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)) from rfl, hstepC, hgmulC, hq4]
    simp
  have hq2 : pairC q2 = (181440 * D ^ 7 : ℂ) + pairC Z * pairC q3 := by
    rw [show pairC q2 = pairC (let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)) from rfl, hstepC, hgmulC, hq3]
    simp
  have hq1 : pairC q1 = (362880 * D ^ 8 : ℂ) + pairC Z * pairC q2 := by
    rw [show pairC q1 = pairC (let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)) from rfl, hstepC, hgmulC, hq2]
    simp
  have hq0 : pairC q0 = (362880 * D ^ 9 : ℂ) + pairC Z * pairC q1 := by
    rw [show pairC q0 = pairC (let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)) from rfl, hstepC, hgmulC, hq1]
    simp
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]
  have hDne : (D : ℂ) ≠ 0 := by norm_num [D]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial]
  dsimp only [pairC, D, E]
  apply Complex.ext <;> field_simp [hDne] <;> ring


private theorem horner_exp8_pair_cmfu0 (L TT : ℤ) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 1600000000000
    let E : ℤ := 362880 * D ^ 9
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    pairC q0 = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := by
  intros gmul Z D E q9 q8 q7 q6 q5 q4 q3 q2 q1 q0 pairC
  have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp [gmul] <;> ring
  have hstepC (c : ℤ) (v : ℤ × ℤ) : pairC (c + v.1, v.2) = (c : ℂ) + pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp <;> ring
  have hq9 : pairC q9 = 1 := by simp [q9, pairC]
  have hq8 : pairC q8 = (9 * D : ℂ) + pairC Z * pairC q9 := by
    rw [show pairC q8 = pairC (let v := gmul Z q9; (9 * D + v.1, v.2)) from rfl, hstepC, hgmulC]
    simp
  have hq7 : pairC q7 = (72 * D ^ 2 : ℂ) + pairC Z * pairC q8 := by
    rw [show pairC q7 = pairC (let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)) from rfl, hstepC, hgmulC, hq8]
    simp
  have hq6 : pairC q6 = (504 * D ^ 3 : ℂ) + pairC Z * pairC q7 := by
    rw [show pairC q6 = pairC (let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)) from rfl, hstepC, hgmulC, hq7]
    simp
  have hq5 : pairC q5 = (3024 * D ^ 4 : ℂ) + pairC Z * pairC q6 := by
    rw [show pairC q5 = pairC (let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)) from rfl, hstepC, hgmulC, hq6]
    simp
  have hq4 : pairC q4 = (15120 * D ^ 5 : ℂ) + pairC Z * pairC q5 := by
    rw [show pairC q4 = pairC (let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)) from rfl, hstepC, hgmulC, hq5]
    simp
  have hq3 : pairC q3 = (60480 * D ^ 6 : ℂ) + pairC Z * pairC q4 := by
    rw [show pairC q3 = pairC (let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)) from rfl, hstepC, hgmulC, hq4]
    simp
  have hq2 : pairC q2 = (181440 * D ^ 7 : ℂ) + pairC Z * pairC q3 := by
    rw [show pairC q2 = pairC (let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)) from rfl, hstepC, hgmulC, hq3]
    simp
  have hq1 : pairC q1 = (362880 * D ^ 8 : ℂ) + pairC Z * pairC q2 := by
    rw [show pairC q1 = pairC (let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)) from rfl, hstepC, hgmulC, hq2]
    simp
  have hq0 : pairC q0 = (362880 * D ^ 9 : ℂ) + pairC Z * pairC q1 := by
    rw [show pairC q0 = pairC (let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)) from rfl, hstepC, hgmulC, hq1]
    simp
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]
  have hDne : (D : ℂ) ≠ 0 := by norm_num [D]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial]
  dsimp only [pairC, D, E]
  apply Complex.ext <;> field_simp [hDne] <;> ring


private theorem sum16_bound_cmfu0 :
    (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (1 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) ≤ 93/10 := by
  let qT : Fin 16 → ℚ := ![(917836/1000000), (846337/1000000), (783662/1000000), (728358/1000000), (679266/1000000), (635451/1000000), (596152/1000000), (560743/1000000), (528705/1000000), (499607/1000000), (473082/1000000), (448825/1000000), (426572/1000000), (406098/1000000), (387212/1000000), (369746/1000000)]
  have hqpos : ∀ i : Fin 16, (0:ℚ) ≤ qT i := by decide +kernel
  have hqtab : ∀ i : Fin 16, ((17:ℚ)/(17 + (i.val + 1))) ^ 3 ≤ (qT i)^2 := by decide +kernel
  have hsumq : ∑ i : Fin 16, qT i ≤ (93/10 : ℚ) := by decide +kernel
  have hIcc : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (1 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) =
      ∑ i : Fin 16, ((17:ℝ)/(17 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2) := by
    rw [sum_Icc1_eq_sum_range_gen_cmfu0]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((17:ℝ)/(17 + (j : ℝ) + 1)) ^ ((3:ℝ)/2)) 16]
    apply Finset.sum_congr rfl
    intro j hj
    have hj16 : j < 16 := Finset.mem_range.mp hj
    push_cast
    have hy0 : (0:ℝ) < (17 + (j:ℝ) + 1)/17 := by positivity
    have hxe : 1 + ((j:ℝ) + 1)/17 = (17 + (j:ℝ) + 1)/17 := by field_simp; ring
    rw [hxe]
    rw [Real.rpow_neg hy0.le (3 / 2)]
    rw [← Real.inv_rpow hy0.le (3 / 2)]
    congr 1
    field_simp <;> ring
  rw [hIcc]
  calc ∑ i : Fin 16, ((17:ℝ)/(17 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2)
      ≤ ∑ i : Fin 16, (qT i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        let x : ℝ := (17:ℝ)/(17 + (i.val : ℝ) + 1)
        have hx0 : 0 ≤ x := by positivity
        have hq0 : (0:ℝ) ≤ (qT i : ℝ) := by exact_mod_cast hqpos i
        have hrat := hqtab i
        have hratR : x^3 ≤ ((qT i : ℝ))^2 := by
          have hcast : x = (((17:ℚ)/(17 + (i.val + 1))) : ℝ) := by
            dsimp [x]; push_cast; ring
          have h' : (((17:ℚ)/(17 + (i.val + 1)) : ℚ) : ℝ) ^ 3 ≤ (((qT i)^2 : ℚ) : ℝ) := by
            exact_mod_cast hrat
          rw [hcast]
          simpa using h'
        exact rpow_three_halves_le_cmfu0 x (qT i : ℝ) hx0 hq0 hratR
    _ ≤ 93/10 := by
        have h := hsumq
        have h' : ((∑ i : Fin 16, qT i : ℚ) : ℝ) ≤ ((93/10 : ℚ) : ℝ) := by exact_mod_cast h
        simpa using h'
private theorem norm_ofReal_add_ofReal_mul_I_le_cmfu0 (a b : ℝ) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ |a| + |b| := by
  have hre : (((a : ℂ) + (b : ℂ) * Complex.I).re) = a := by simp
  have him : (((a : ℂ) + (b : ℂ) * Complex.I).im) = b := by simp
  simpa [hre, him] using norm_le_abs_re_add_abs_im_cmfu0 (((a : ℂ) + (b : ℂ) * Complex.I))
private theorem pair_floor_error_cmfu0 (u v M : ℤ) (hM : 0 < M) :
    ‖(((u : ℂ) + (v : ℂ) * Complex.I) / (M : ℂ) -
      (((u / M : ℤ) : ℂ) + ((v / M : ℤ) : ℂ) * Complex.I))‖ ≤ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hre : (((u : ℂ) + (v : ℂ) * Complex.I) / (M : ℂ) -
      (((u / M : ℤ) : ℂ) + ((v / M : ℤ) : ℂ) * Complex.I)).re =
      (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp
  have him : (((u : ℂ) + (v : ℂ) * Complex.I) / (M : ℂ) -
      (((u / M : ℤ) : ℂ) + ((v / M : ℤ) : ℂ) * Complex.I)).im =
      (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp
  refine (norm_le_abs_re_add_abs_im_cmfu0 _).trans ?_
  rw [hre, him]
  have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
    have hdec := Int.mul_ediv_add_emod x M
    have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
    have hmodlt := Int.emod_lt_of_pos x hM
    have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
      exact_mod_cast hdec
    have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
      field_simp [ne_of_gt hMpos]; linarith
    rw [hxeq, abs_of_nonneg (by positivity), div_lt_one hMpos]
    exact_mod_cast hmodlt
  have h1 := coord u
  have h2 := coord v
  have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
  have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
  linarith
private theorem pow8_enclosure_cmfu0 (n : ℕ) (hn1 : 1 ≤ n) (L TT : ℤ)
    (hLnonneg : 0 ≤ L) (hLupper : L ≤ 4000000) (hLone : n = 1 → L = 0)
    (hlog : |Real.log n - (L : ℝ) / 1000000| ≤ 1 / 500000)
    (hTT : |TT| ≤ 100000) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let powQ : ℤ → ℤ → ℤ × ℤ := fun L TT =>
      let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
      let D : ℤ := 1600000000000
      let q9 : ℤ × ℤ := (1, 0)
      let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
      let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
      let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
      let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
      let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
      let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
      let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
      let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
      let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
      q0
    let E : ℤ := 362880 * (1600000000000 : ℤ) ^ 9
    let powFormula : ℤ → ℤ → ℤ × ℤ := fun L TT =>
      let q := powQ L TT
      let a0 : ℤ × ℤ := ((1000000 * q.1) / E, (1000000 * q.2) / E)
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      (a8.1 / (1000000 : ℤ) ^ 7, a8.2 / (1000000 : ℤ) ^ 7)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
      pairC (powFormula L TT) / 1000000‖ ≤ 1 / 40000 := by
    intros gmul powQ E powFormula pairC
    have hLnn : (0 : ℤ) ≤ L := hLnonneg
    have hLle : L ≤ 4000000 := hLupper
    have hl0 : (0 : ℝ) ≤ (L : ℝ) / 1000000 := by
      exact div_nonneg (by exact_mod_cast hLnn) (by norm_num)
    have hl4 : (L : ℝ) / 1000000 ≤ 4 := by
      have hL4 : (L : ℝ) ≤ 4000000 := by exact_mod_cast hLle
      rw [div_le_iff₀ (by norm_num)]
      norm_num
      linarith
    let s : ℂ := 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
    let l : ℝ := (L : ℝ) / 1000000
    let z : ℂ := (-s) * (l : ℂ) / 8
    have htabs : |(TT : ℝ)| ≤ 100000 := by exact_mod_cast hTT
    have hnim : |((TT : ℝ) / 100000)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000)]
      have : |(TT : ℝ)| / 100000 ≤ 100000 / 100000 :=
        div_le_div_of_nonneg_right htabs (by norm_num)
      norm_num at this ⊢
      linarith
    have hsnorm : ‖s‖ ≤ 112 / 100 := by
      have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + ((TT : ℝ) / 100000) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have hsqle : ((TT : ℝ) / 100000) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        nlinarith [sq_abs ((TT : ℝ) / 100000), hnim, abs_nonneg ((TT : ℝ) / 100000)]
      have hsq2 : ‖s‖ ^ 2 ≤ (112 / 100) ^ 2 := by rw [hsq]; nlinarith
      nlinarith [norm_nonneg s]
    have hz8 : ‖(-s) * (l : ℂ) / 8‖ ≤ 0.6 := by
      have hl : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      rw [norm_div, norm_mul, norm_neg, hl, Complex.norm_ofNat]
      have hnum : ‖s‖ * l ≤ (112 / 100) * 4 := by
        exact mul_le_mul hsnorm hl4 hl0 (by norm_num)
      nlinarith
    have hclose : ‖s‖ * (1 / 500000) < 1 := by nlinarith [norm_nonneg s, hsnorm]
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 1600000000000
    let Q : ℤ × ℤ := powQ L TT
    let Aint : ℤ × ℤ := ((1000000 * Q.1) / E, (1000000 * Q.2) / E)
    let A : ℂ := pairC Aint / 1000000
    let B : ℂ := pairC (powFormula L TT) / 1000000
    have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
      dsimp only [pairC]
      apply Complex.ext <;> simp [gmul] <;> ring
    have hQpair : pairC Q = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := horner_exp8_pair_cmfu0 L TT
    have hzD : (-s) * (l : ℂ) / 8 = pairC Z / (D : ℂ) := by
      dsimp only [pairC]
      apply Complex.ext <;> simp [s, l, Z, D] <;> field_simp <;> ring
    have hP : (∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 8) ^ j / (j.factorial : ℂ)) = pairC Q / (E : ℂ) := by
      rw [hzD, hQpair]
      have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
      field_simp [hEne] <;> ring
    have hfloor_err (u v : ℤ) (M : ℤ) (hM : 0 < M) :
        ‖pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)‖ ≤ 2 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hre : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).re =
          (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairC]
      have him : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).im =
          (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairC]
      refine (norm_le_abs_re_add_abs_im_cmfu0 _).trans ?_
      rw [hre, him]
      have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
        have hdec := Int.mul_ediv_add_emod x M
        have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
        have hmodlt := Int.emod_lt_of_pos x hM
        have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
          exact_mod_cast hdec
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
          field_simp [ne_of_gt hMpos]; linarith
        rw [hxeq, abs_of_nonneg (by positivity)]
        rw [div_lt_one hMpos]
        exact_mod_cast hmodlt
      have h1 := coord u
      have h2 := coord v
      have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
      have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
      linarith
    have hTaylor_bound : ‖(∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 8) ^ j / (j.factorial : ℂ)) - A‖ ≤ 2 / 1000000 := by
      rw [hP]
      have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
      have hscale : pairC Q / (E : ℂ) - pairC Aint / 1000000 =
          (pairC (1000000 * Q.1, 1000000 * Q.2) / (E : ℂ) - pairC Aint) / 1000000 := by
        dsimp only [pairC]
        apply Complex.ext <;> simp [Aint] <;> field_simp [hEne] <;> ring
      have hAint : Aint = ((1000000 * Q.1) / E, (1000000 * Q.2) / E) := rfl
      dsimp only [A]
      rw [hscale]
      simp only [Aint]
      rw [norm_div, Complex.norm_ofNat]
      have hfe := hfloor_err (1000000 * Q.1) (1000000 * Q.2) E (by norm_num [E])
      linarith [hfe]
    have hPow_bound : ‖A ^ 8 - B‖ ≤ 2 / 1000000 := by
      have hpowC (u : ℤ × ℤ) : pairC (gmul u u) = pairC u * pairC u := by
        rw [hgmulC]
      let a0 : ℤ × ℤ := Aint
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      have hA0 : pairC a0 = pairC Aint := rfl
      have hA2 : pairC a2 = pairC Aint ^ 2 := by
        dsimp only [a2, a0]; rw [hgmulC]; ring
      have hA4 : pairC a4 = pairC Aint ^ 4 := by
        dsimp only [a4, a2, a0]; simp only [hgmulC]; ring
      have hA8 : pairC a8 = pairC Aint ^ 8 := by
        dsimp only [a8, a4, a2, a0]; simp only [hgmulC]; ring
      have hBeq : B = pairC (a8.1 / (1000000 : ℤ) ^ 7, a8.2 / (1000000 : ℤ) ^ 7) / 1000000 := by
        dsimp only [B, a8, a4, a2, a0]
      have hA8pow : A ^ 8 = pairC a8 / ((1000000 : ℂ) ^ 8) := by
        dsimp only [A]
        rw [div_pow, ← hA8]
      have hdiff : A ^ 8 - B = ((pairC a8 / ((1000000 : ℤ) ^ 7 : ℂ)) - pairC (a8.1 / (1000000 : ℤ) ^ 7, a8.2 / (1000000 : ℤ) ^ 7)) / 1000000 := by
        rw [hA8pow, hBeq]
        have hS7 : ((1000000 : ℤ) ^ 7 : ℂ) = (1000000 : ℂ) ^ 7 := by norm_num
        rw [hS7]
        field_simp <;> ring
      rw [hdiff, norm_div, Complex.norm_ofNat]
      have hfe := hfloor_err a8.1 a8.2 ((1000000 : ℤ) ^ 7 : ℤ) (by norm_num)
      linarith
    have hexp_z_bound : ‖Complex.exp z - (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ))‖ ≤ 2 / 1000000 := by
      have h := Complex.exp_bound (x := z) (n := 10) (by
        have : ‖z‖ = ‖(-s) * (l : ℂ) / 8‖ := rfl
        rw [this]; linarith) (by decide)
      refine h.trans ?_
      have hz06 : ‖z‖ ≤ 0.6 := by simpa only [z] using hz8
      have hp : ‖z‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 := pow_le_pow_left₀ (norm_nonneg z) hz06 10
      have hfac : (0 : ℝ) ≤ ((Nat.succ 10 : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℝ))⁻¹) := by positivity
      have hstep := mul_le_mul_of_nonneg_right hp hfac
      refine hstep.trans ?_
      norm_num [Nat.factorial]
    have hA_le_one : ‖A‖ ≤ 1 := by
      by_cases hn1eq : n = 1
      · subst n
        have hL0 : L = 0 := hLone (by rfl)
        have hQone : Q = (E, 0) := by
          dsimp only [Q, powQ, gmul, Z]
          rw [hL0]
          simp
          rfl
        have hAint : Aint = (1000000, 0) := by
          dsimp only [Aint]
          rw [hQone]
          decide
        have hA1 : A = 1 := by
          dsimp only [A, pairC]
          rw [hAint]
          apply Complex.ext <;> simp
        rw [hA1]; norm_num
      · have hn2 : 2 ≤ n := by omega
        have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hl_ge : (1 / 2 : ℝ) ≤ l := by
          have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR2
          have hgt := Real.log_two_gt_d9
          have hlb := abs_le.mp hlog
          dsimp only [l]
          linarith
        have hz_re : z.re = - (l / 16) := by
          dsimp only [z]
          simp [s, Complex.mul_re, Complex.div_ofNat_re]; ring
        have hznorm : ‖Complex.exp z‖ ≤ 32 / 33 := by
          rw [Complex.norm_exp, hz_re, Real.exp_neg]
          have hpos : (0 : ℝ) < l / 16 := by linarith
          have hle : (1 : ℝ) + l / 16 ≤ (l / 16).exp := by
            have h := Real.add_one_le_exp (l / 16)
            linarith
          have hge : (1 : ℝ) / (l / 16).exp ≤ 1 / (1 + l / 16) := by
            apply one_div_le_one_div_of_le (by positivity) hle
          have hle2 : (1 : ℝ) / (1 + l / 16) ≤ 1 / (1 + (1/2) / 16) := by
            apply one_div_le_one_div_of_le (by norm_num) (by linarith)
          calc ((l / 16).exp)⁻¹ = 1 / (l / 16).exp := by rw [one_div]
            _ ≤ 1 / (1 + l / 16) := hge
            _ ≤ 1 / (1 + (1/2) / 16) := hle2
            _ ≤ 32 / 33 := by norm_num
        have hP_eq : (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ)) = pairC Q / (E : ℂ) := by
          dsimp only [z]
          rw [hzD, hQpair]
          have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
          field_simp [hEne] <;> ring
        have hA_bound : ‖A - pairC Q / (E : ℂ)‖ ≤ 2 / 1000000 := by
          rw [← hP_eq, norm_sub_rev]
          simpa [z] using hTaylor_bound
        have hP_norm : ‖pairC Q / (E : ℂ)‖ ≤ 32 / 33 + 2 / 1000000 := by
          have h := norm_add_le (pairC Q / (E : ℂ) - Complex.exp z) (Complex.exp z)
          have hone : pairC Q / (E : ℂ) - Complex.exp z + Complex.exp z = pairC Q / (E : ℂ) := by ring
          rw [hone] at h
          have hdiff : ‖pairC Q / (E : ℂ) - Complex.exp z‖ ≤ 2 / 1000000 := by
            rw [← hP_eq, norm_sub_rev]
            exact hexp_z_bound
          linarith [h, hznorm, hdiff]
        calc ‖A‖ = ‖(A - pairC Q / (E : ℂ)) + pairC Q / (E : ℂ)‖ := by congr 1; ring
          _ ≤ ‖A - pairC Q / (E : ℂ)‖ + ‖pairC Q / (E : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 := by linarith [hA_bound, hP_norm]
    have hpowcert := nat_cpow_taylor_cert_F8864_cmfu0 (n := n) (K := 8) (by omega) (by decide) s A B l (1 / 500000) (2 / 1000000) (2 / 1000000)
      hl0 (by rw [show s.re = 1 / 2 by simp [s]]; norm_num) hlog hclose hz8 hA_le_one hTaylor_bound hPow_bound
    have hBeq : B = pairC (powFormula L TT) / 1000000 := by
      rfl
    rw [hBeq] at hpowcert
    refine hpowcert.trans ?_
    have h1 : 2 * ‖s‖ * (1 / 500000 : ℝ) ≤ 2 * (112 / 100) * (1 / 500000) := by
      nlinarith [norm_nonneg s, hsnorm]
    have h2 : ((8 : ℕ) : ℝ) * ((2 / 1000000000 : ℝ) + 2 / 1000000) + 2 / 1000000 ≤ 18016 / 1000000000 := by norm_num
    linarith [h1, h2]


private theorem pow16_enclosure_cmfu0 (n : ℕ) (hn1 : 1 ≤ n) (L TT : ℤ)
    (hLnonneg : 0 ≤ L) (hLupper : L ≤ 6000000000) (hLone : n = 1 → L = 0)
    (hlog : |Real.log n - (L : ℝ) / 1000000000| ≤ 1 / 25000000)
    (hTT : |TT| ≤ 100000) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let powQ : ℤ → ℤ → ℤ × ℤ := fun L TT =>
      let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
      let D : ℤ := 3200000000000000
      let q9 : ℤ × ℤ := (1, 0)
      let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
      let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
      let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
      let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
      let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
      let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
      let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
      let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
      let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
      q0
    let E : ℤ := 362880 * (3200000000000000 : ℤ) ^ 9
    let powFormula : ℤ → ℤ → ℤ × ℤ := fun L TT =>
      let q := powQ L TT
      let a0 : ℤ × ℤ := ((1000000000 * q.1) / E, (1000000000 * q.2) / E)
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      let a16 : ℤ × ℤ := gmul a8 a8
      (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
      pairC (powFormula L TT) / 1000000000‖ ≤ 1 / 5000000 := by
    intros gmul powQ E powFormula pairC
    have hLnn : (0 : ℤ) ≤ L := hLnonneg
    have hLle : L ≤ 6000000000 := hLupper
    have hl0 : (0 : ℝ) ≤ (L : ℝ) / 1000000000 := by
      exact div_nonneg (by exact_mod_cast hLnn) (by norm_num)
    have hl6 : (L : ℝ) / 1000000000 ≤ 6 := by
      have hL6 : (L : ℝ) ≤ 6000000000 := by exact_mod_cast hLle
      rw [div_le_iff₀ (by norm_num)]
      norm_num
      linarith
    let s : ℂ := 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
    let l : ℝ := (L : ℝ) / 1000000000
    let z : ℂ := (-s) * (l : ℂ) / 16
    have htabs : |(TT : ℝ)| ≤ 100000 := by exact_mod_cast hTT
    have hnim : |((TT : ℝ) / 100000)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000)]
      have : |(TT : ℝ)| / 100000 ≤ 100000 / 100000 :=
        div_le_div_of_nonneg_right htabs (by norm_num)
      norm_num at this ⊢
      linarith
    have hsnorm : ‖s‖ ≤ 112 / 100 := by
      have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + ((TT : ℝ) / 100000) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have hsqle : ((TT : ℝ) / 100000) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        nlinarith [sq_abs ((TT : ℝ) / 100000), hnim, abs_nonneg ((TT : ℝ) / 100000)]
      have hsq2 : ‖s‖ ^ 2 ≤ (112 / 100) ^ 2 := by rw [hsq]; nlinarith
      nlinarith [norm_nonneg s]
    have hz16 : ‖(-s) * (l : ℂ) / 16‖ ≤ 0.6 := by
      have hl : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      rw [norm_div, norm_mul, norm_neg, hl, Complex.norm_ofNat]
      have hnum : ‖s‖ * l ≤ (112 / 100) * 6 := by
        exact mul_le_mul hsnorm hl6 hl0 (by norm_num)
      nlinarith
    have hclose : ‖s‖ * (1 / 25000000) < 1 := by nlinarith [norm_nonneg s, hsnorm]
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 3200000000000000
    let Q : ℤ × ℤ := powQ L TT
    let Aint : ℤ × ℤ := ((1000000000 * Q.1) / E, (1000000000 * Q.2) / E)
    let A : ℂ := pairC Aint / 1000000000
    let B : ℂ := pairC (powFormula L TT) / 1000000000
    have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
      dsimp only [pairC]
      apply Complex.ext <;> simp [gmul] <;> ring
    have hQpair : pairC Q = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := horner_exp16_pair_cmfu0 L TT
    have hzD : (-s) * (l : ℂ) / 16 = pairC Z / (D : ℂ) := by
      dsimp only [pairC]
      apply Complex.ext <;> simp [s, l, Z, D] <;> field_simp <;> ring
    have hP : (∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) = pairC Q / (E : ℂ) := by
      rw [hzD, hQpair]
      have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
      field_simp [hEne] <;> ring
    have hfloor_err (u v : ℤ) (M : ℤ) (hM : 0 < M) :
        ‖pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)‖ ≤ 2 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hre : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).re =
          (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairC]
      have him : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).im =
          (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairC]
      refine (norm_le_abs_re_add_abs_im_cmfu0 _).trans ?_
      rw [hre, him]
      have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
        have hdec := Int.mul_ediv_add_emod x M
        have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
        have hmodlt := Int.emod_lt_of_pos x hM
        have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
          exact_mod_cast hdec
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
          field_simp [ne_of_gt hMpos]; linarith
        rw [hxeq, abs_of_nonneg (by positivity)]
        rw [div_lt_one hMpos]
        exact_mod_cast hmodlt
      have h1 := coord u
      have h2 := coord v
      have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
      have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
      linarith
    have hTaylor_bound : ‖(∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) - A‖ ≤ 2 / 1000000000 := by
      rw [hP]
      have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
      have hscale : pairC Q / (E : ℂ) - pairC Aint / 1000000000 =
          (pairC (1000000000 * Q.1, 1000000000 * Q.2) / (E : ℂ) - pairC Aint) / 1000000000 := by
        dsimp only [pairC]
        apply Complex.ext <;> simp [Aint] <;> field_simp [hEne] <;> ring
      have hAint : Aint = ((1000000000 * Q.1) / E, (1000000000 * Q.2) / E) := rfl
      dsimp only [A]
      rw [hscale]
      simp only [Aint]
      rw [norm_div, Complex.norm_ofNat]
      have hfe := hfloor_err (1000000000 * Q.1) (1000000000 * Q.2) E (by norm_num [E])
      linarith [hfe]
    have hPow_bound : ‖A ^ 16 - B‖ ≤ 2 / 1000000000 := by
      have hpowC (u : ℤ × ℤ) : pairC (gmul u u) = pairC u * pairC u := by
        rw [hgmulC]
      let a0 : ℤ × ℤ := Aint
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      let a16 : ℤ × ℤ := gmul a8 a8
      have hA0 : pairC a0 = pairC Aint := rfl
      have hA2 : pairC a2 = pairC Aint ^ 2 := by
        dsimp only [a2, a0]; rw [hgmulC]; ring
      have hA4 : pairC a4 = pairC Aint ^ 4 := by
        dsimp only [a4, a2, a0]; simp only [hgmulC]; ring
      have hA8 : pairC a8 = pairC Aint ^ 8 := by
        dsimp only [a8, a4, a2, a0]; simp only [hgmulC]; ring
      have hA16 : pairC a16 = pairC Aint ^ 16 := by
        dsimp only [a16, a8]
        rw [hgmulC, hA8]
        ring
      have hBeq : B = pairC (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15) / 1000000000 := by
        dsimp only [B, a16, a8, a4, a2, a0]
      have hA16pow : A ^ 16 = pairC a16 / ((1000000000 : ℂ) ^ 16) := by
        dsimp only [A]
        rw [div_pow, ← hA16]
      have hdiff : A ^ 16 - B = ((pairC a16 / ((1000000000 : ℤ) ^ 15 : ℂ)) - pairC (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)) / 1000000000 := by
        rw [hA16pow, hBeq]
        have hS15 : ((1000000000 : ℤ) ^ 15 : ℂ) = (1000000000 : ℂ) ^ 15 := by norm_num
        rw [hS15]
        field_simp <;> ring
      rw [hdiff, norm_div, Complex.norm_ofNat]
      have hfe := hfloor_err a16.1 a16.2 ((1000000000 : ℤ) ^ 15 : ℤ) (by norm_num)
      linarith
    have hexp_z_bound : ‖Complex.exp z - (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ))‖ ≤ 2 / 1000000000 := by
      have h := Complex.exp_bound (x := z) (n := 10) (by
        have : ‖z‖ = ‖(-s) * (l : ℂ) / 16‖ := rfl
        rw [this]; linarith) (by decide)
      refine h.trans ?_
      have hz06 : ‖z‖ ≤ 0.6 := by simpa only [z] using hz16
      have hp : ‖z‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 := pow_le_pow_left₀ (norm_nonneg z) hz06 10
      have hfac : (0 : ℝ) ≤ ((Nat.succ 10 : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℝ))⁻¹) := by positivity
      have hstep := mul_le_mul_of_nonneg_right hp hfac
      refine hstep.trans ?_
      norm_num [Nat.factorial]
    have hA_le_one : ‖A‖ ≤ 1 := by
      by_cases hn1eq : n = 1
      · subst n
        have hL0 : L = 0 := hLone (by rfl)
        have hQone : Q = (E, 0) := by
          dsimp only [Q, powQ, gmul, Z]
          rw [hL0]
          simp
          rfl
        have hAint : Aint = (1000000000, 0) := by
          dsimp only [Aint]
          rw [hQone]
          decide
        have hA1 : A = 1 := by
          dsimp only [A, pairC]
          rw [hAint]
          apply Complex.ext <;> simp
        rw [hA1]; norm_num
      · have hn2 : 2 ≤ n := by omega
        have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hl_ge : (1 / 2 : ℝ) ≤ l := by
          have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR2
          have hgt := Real.log_two_gt_d9
          have hlb := abs_le.mp hlog
          dsimp only [l]
          linarith
        have hz_re : z.re = - (l / 32) := by
          dsimp only [z]
          simp [s, Complex.mul_re, Complex.div_ofNat_re]; ring
        have hznorm : ‖Complex.exp z‖ ≤ 64 / 65 := by
          rw [Complex.norm_exp, hz_re, Real.exp_neg]
          have hpos : (0 : ℝ) < l / 32 := by linarith
          have hle : (1 : ℝ) + l / 32 ≤ (l / 32).exp := by
            have h := Real.add_one_le_exp (l / 32)
            linarith
          have hge : (1 : ℝ) / (l / 32).exp ≤ 1 / (1 + l / 32) := by
            apply one_div_le_one_div_of_le (by positivity) hle
          have hle2 : (1 : ℝ) / (1 + l / 32) ≤ 1 / (1 + (1/2) / 32) := by
            apply one_div_le_one_div_of_le (by norm_num) (by linarith)
          calc ((l / 32).exp)⁻¹ = 1 / (l / 32).exp := by rw [one_div]
            _ ≤ 1 / (1 + l / 32) := hge
            _ ≤ 1 / (1 + (1/2) / 32) := hle2
            _ ≤ 64 / 65 := by norm_num
        have hP_eq : (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ)) = pairC Q / (E : ℂ) := by
          dsimp only [z]
          rw [hzD, hQpair]
          have hEne : (E : ℂ) ≠ 0 := by norm_num [E]
          field_simp [hEne] <;> ring
        have hA_bound : ‖A - pairC Q / (E : ℂ)‖ ≤ 2 / 1000000000 := by
          rw [← hP_eq, norm_sub_rev]
          simpa [z] using hTaylor_bound
        have hP_norm : ‖pairC Q / (E : ℂ)‖ ≤ 64 / 65 + 2 / 1000000000 := by
          have h := norm_add_le (pairC Q / (E : ℂ) - Complex.exp z) (Complex.exp z)
          have hone : pairC Q / (E : ℂ) - Complex.exp z + Complex.exp z = pairC Q / (E : ℂ) := by ring
          rw [hone] at h
          have hdiff : ‖pairC Q / (E : ℂ) - Complex.exp z‖ ≤ 2 / 1000000000 := by
            rw [← hP_eq, norm_sub_rev]
            exact hexp_z_bound
          linarith [h, hznorm, hdiff]
        calc ‖A‖ = ‖(A - pairC Q / (E : ℂ)) + pairC Q / (E : ℂ)‖ := by congr 1; ring
          _ ≤ ‖A - pairC Q / (E : ℂ)‖ + ‖pairC Q / (E : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 := by linarith [hA_bound, hP_norm]
    have hpowcert := nat_cpow_taylor_cert_F8864_cmfu0 (n := n) (K := 16) (by omega) (by decide) s A B l (1 / 25000000) (2 / 1000000000) (2 / 1000000000)
      hl0 (by rw [show s.re = 1 / 2 by simp [s]]; norm_num) hlog hclose hz16 hA_le_one hTaylor_bound hPow_bound
    have hBeq : B = pairC (powFormula L TT) / 1000000000 := by
      rfl
    rw [hBeq] at hpowcert
    refine hpowcert.trans ?_
    have h1 : 2 * ‖s‖ * (1 / 25000000 : ℝ) ≤ 2 * (112 / 100) * (1 / 25000000) := by
      nlinarith [norm_nonneg s, hsnorm]
    have h2 : ((16 : ℕ) : ℝ) * ((2 / 1000000000 : ℝ) + 2 / 1000000000) + 2 / 1000000000 ≤ 1 / 5000000 := by norm_num
    linarith [h1, h2]


private theorem gmulS_error9_cmfu0 (u v : ℤ × ℤ) :
    let gmulS : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      ((u.1 * v.1 - u.2 * v.2) / 1000000000, (u.1 * v.2 + u.2 * v.1) / 1000000000)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    ‖pairC (gmulS u v) / 1000000000 -
      (pairC u / 1000000000) * (pairC v / 1000000000)‖ ≤ 1 / 500000000 := by
  intros gmulS pairC
  let x : ℤ := u.1 * v.1 - u.2 * v.2
  let y : ℤ := u.1 * v.2 + u.2 * v.1
  have hgS : gmulS u v = (x / 1000000000, y / 1000000000) := rfl
  have hM1 : (1000000000 : ℂ) ≠ 0 := by norm_num
  have hxy : pairC (x, y) = pairC u * pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp [x, y] <;> ring
  have hprod : (pairC u / 1000000000) * (pairC v / 1000000000) =
      pairC (x, y) / ((1000000000 : ℂ) ^ 2) := by
    rw [hxy]
    field_simp [hM1] <;> ring
  have hdiff : pairC (x / 1000000000, y / 1000000000) / 1000000000 -
      pairC (x, y) / ((1000000000 : ℂ) ^ 2) =
      -(pairC (x, y) / 1000000000 -
        pairC (x / 1000000000, y / 1000000000)) / 1000000000 := by
    dsimp only [pairC]
    field_simp [hM1] <;> ring
  rw [hgS, hprod, hdiff, norm_div, norm_neg, Complex.norm_ofNat]
  have hfe : ‖pairC (x, y) / 1000000000 -
      pairC (x / 1000000000, y / 1000000000)‖ ≤ 2 := by
    simpa [pairC] using pair_floor_error_cmfu0 x y 1000000000 (by norm_num)
  linarith
private theorem trig_table_bound_cmfu0 (m : Fin 16) :
    |Real.cos (Real.pi * (m.val : ℝ) / 8) -
        (((![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885] : Fin 16 → ℤ) m : ℝ) / 1000000)| ≤ 1 / 50000 ∧
    |Real.sin (Real.pi * (m.val : ℝ) / 8) -
        (((![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671] : Fin 16 → ℤ) m : ℝ) / 1000000)| ≤ 1 / 50000 := by
  let cosT : Fin 16 → ℤ := ![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885]
  let sinT : Fin 16 → ℤ := ![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671]
  change |Real.cos (Real.pi * (m.val : ℝ) / 8) - (cosT m : ℝ) / 1000000| ≤ 1 / 50000 ∧
    |Real.sin (Real.pi * (m.val : ℝ) / 8) - (sinT m : ℝ) / 1000000| ≤ 1 / 50000
  let q : ℚ := (31416 / 10000 : ℚ) * (m.val : ℚ) / 8
  have hq6 : |q| ≤ 6 := by
    dsimp [q]
    have hm : (m.val : ℚ) ≤ 15 := by exact_mod_cast (Nat.le_of_lt_succ m.isLt)
    have hm0 : 0 ≤ (m.val : ℚ) := by positivity
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨hcosP, hsinP⟩ := exp_iq_enclosure_cmfu0 q hq6
  have htab : ∀ m : Fin 16,
      |(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * ((31416 / 10000 : ℚ) * (m.val : ℚ) / 8) ^ (2*n) / ((2*n).factorial : ℚ)) - (cosT m : ℚ)/1000000| ≤ 1 / 1000000 ∧
      |(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * ((31416 / 10000 : ℚ) * (m.val : ℚ) / 8) ^ (2*n+1) / ((2*n+1).factorial : ℚ)) - (sinT m : ℚ)/1000000| ≤ 1 / 1000000 := by
    decide +kernel
  obtain ⟨hc, hs⟩ := htab m
  have hcq : |(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ)) - (cosT m : ℚ)/1000000| ≤ 1/1000000 := by
    simpa [q] using hc
  have hsq : |(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ)) - (sinT m : ℚ)/1000000| ≤ 1/1000000 := by
    simpa [q] using hs
  have hcqR : |(((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ) - (cosT m : ℝ)/1000000)| ≤ 1/1000000 := by
    have hcast : (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ) - (cosT m : ℝ)/1000000) =
        ((((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ)) - (cosT m : ℚ)/1000000 : ℚ) : ℝ)) := by push_cast; ring
    have hreal : ((|(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ)) - (cosT m : ℚ)/1000000| : ℚ) : ℝ) ≤ ((1/1000000 : ℚ) : ℝ) := by
      exact_mod_cast hcq
    have habs : ((|(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ)) - (cosT m : ℚ)/1000000| : ℚ) : ℝ) =
        |(((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ) - (cosT m : ℝ)/1000000)| := by rw [Rat.cast_abs]; push_cast; ring
    rw [← habs]
    simpa using hreal
  have hsqR : |(((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ) - (sinT m : ℝ)/1000000)| ≤ 1/1000000 := by
    have hcast : (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ) - (sinT m : ℝ)/1000000) =
        ((((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ)) - (sinT m : ℚ)/1000000 : ℚ) : ℝ)) := by push_cast; ring
    have hreal : ((|(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ)) - (sinT m : ℚ)/1000000| : ℚ) : ℝ) ≤ ((1/1000000 : ℚ) : ℝ) := by
      exact_mod_cast hsq
    have habs : ((|(∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ)) - (sinT m : ℚ)/1000000| : ℚ) : ℝ) =
        |(((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ) - (sinT m : ℝ)/1000000)| := by rw [Rat.cast_abs]; push_cast; ring
    rw [← habs]
    simpa using hreal
  have hpi8 : |Real.pi - (31416/10000 : ℝ)| ≤ 8/1000000 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hm15 : (m.val : ℝ) ≤ 15 := by exact_mod_cast (Nat.le_of_lt_succ m.isLt)
  have hm0 : (0:ℝ) ≤ (m.val : ℝ) := by positivity
  have harg : |Real.pi * (m.val : ℝ) / 8 - (q : ℝ)| ≤ 15/1000000 := by
    have hqeq : (q : ℝ) = (31416/10000 : ℝ) * (m.val : ℝ) / 8 := by simp [q]
    have heq : Real.pi * (m.val : ℝ) / 8 - (q : ℝ) = (Real.pi - (31416/10000 : ℝ)) * (m.val : ℝ) / 8 := by
      rw [hqeq]; ring
    rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8), abs_of_nonneg hm0]
    have h1 : |Real.pi - (31416/10000 : ℝ)| * (m.val : ℝ) ≤ (8/1000000) * 15 :=
      mul_le_mul hpi8 hm15 hm0 (by norm_num)
    nlinarith [h1]
  constructor
  · have h1 : |Real.cos (Real.pi * (m.val : ℝ) / 8) - Real.cos (q : ℝ)| ≤ 15/1000000 :=
      (Real.abs_cos_sub_cos_le _ _).trans harg
    have h2 : |Real.cos (q : ℝ) - (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ))| ≤ 1/1000000 := by
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using hcosP
    have h12 : |Real.cos (Real.pi * (m.val : ℝ) / 8) - (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ))| ≤ 15/1000000 + 1/1000000 := by
      have hsub := abs_sub_le (Real.cos (Real.pi * (m.val : ℝ) / 8)) (Real.cos (q : ℝ))
        (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ))
      linarith [h1, h2, hsub]
    have htri := abs_sub_le (Real.cos (Real.pi * (m.val : ℝ) / 8))
      (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n) / ((2*n).factorial : ℚ) : ℚ) : ℝ)) ((cosT m : ℝ)/1000000)
    linarith [h12, hcqR, htri]
  · have h1 : |Real.sin (Real.pi * (m.val : ℝ) / 8) - Real.sin (q : ℝ)| ≤ 15/1000000 :=
      (Real.abs_sin_sub_sin_le _ _).trans harg
    have h2 : |Real.sin (q : ℝ) - (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ))| ≤ 1/1000000 := by
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using hsinP
    have h12 : |Real.sin (Real.pi * (m.val : ℝ) / 8) - (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ))| ≤ 15/1000000 + 1/1000000 := by
      have hsub := abs_sub_le (Real.sin (Real.pi * (m.val : ℝ) / 8)) (Real.sin (q : ℝ))
        (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ))
      linarith [h1, h2, hsub]
    have htri := abs_sub_le (Real.sin (Real.pi * (m.val : ℝ) / 8))
      (((∑ n ∈ Finset.range 13, (-1 : ℚ)^n * q ^ (2*n+1) / ((2*n+1).factorial : ℚ) : ℚ) : ℝ)) ((sinT m : ℝ)/1000000)
    linarith [h12, hsqR, htri]
private theorem sum16_bound_N2_cmfu0 :
    (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (2 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) ≤ 42/10 := by
  let qT : Fin 16 → ℚ := ![(338510/1000000), (324504/1000000), (311438/1000000), (299226/1000000), (287791/1000000), (277067/1000000), (266992/1000000), (257514/1000000), (248583/1000000), (240157/1000000), (232196/1000000), (224666/1000000), (217534/1000000), (210772/1000000), (204353/1000000), (198253/1000000)]
  have hqpos : ∀ i : Fin 16, (0:ℚ) ≤ qT i := by decide +kernel
  have hqtab : ∀ i : Fin 16, ((17:ℚ)/(34 + (i.val + 1))) ^ 3 ≤ (qT i)^2 := by decide +kernel
  have hsumq : ∑ i : Fin 16, qT i ≤ (42/10 : ℚ) := by decide +kernel
  have hIcc : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (2 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) =
      ∑ i : Fin 16, ((17:ℝ)/(34 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2) := by
    rw [sum_Icc1_eq_sum_range_gen_cmfu0]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((17:ℝ)/(34 + (j : ℝ) + 1)) ^ ((3:ℝ)/2)) 16]
    apply Finset.sum_congr rfl
    intro j hj
    have hj16 : j < 16 := Finset.mem_range.mp hj
    push_cast
    have hy0 : (0:ℝ) < (34 + (j:ℝ) + 1)/17 := by positivity
    have hxe : 2 + ((j:ℝ) + 1)/17 = (34 + (j:ℝ) + 1)/17 := by field_simp; ring
    rw [hxe]
    rw [Real.rpow_neg hy0.le (3 / 2)]
    rw [← Real.inv_rpow hy0.le (3 / 2)]
    congr 1
    field_simp <;> ring
  rw [hIcc]
  calc ∑ i : Fin 16, ((17:ℝ)/(34 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2)
      ≤ ∑ i : Fin 16, (qT i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        let x : ℝ := (17:ℝ)/(34 + (i.val : ℝ) + 1)
        have hx0 : 0 ≤ x := by positivity
        have hq0 : (0:ℝ) ≤ (qT i : ℝ) := by exact_mod_cast hqpos i
        have hrat := hqtab i
        have hratR : x^3 ≤ ((qT i : ℝ))^2 := by
          have hcast : x = (((17:ℚ)/(34 + (i.val + 1))) : ℝ) := by
            dsimp [x]; push_cast; ring
          have h' : (((17:ℚ)/(34 + (i.val + 1)) : ℚ) : ℝ) ^ 3 ≤ (((qT i)^2 : ℚ) : ℝ) := by
            exact_mod_cast hrat
          rw [hcast]
          simpa using h'
        exact rpow_three_halves_le_cmfu0 x (qT i : ℝ) hx0 hq0 hratR
    _ ≤ 42/10 := by
        have h := hsumq
        have h' : ((∑ i : Fin 16, qT i : ℚ) : ℝ) ≤ ((42/10 : ℚ) : ℝ) := by exact_mod_cast h
        simpa using h'
set_option maxHeartbeats 4000000 in
set_option Elab.async false in
private theorem grid_bound_second_quarter_N2_generic_cmfu0 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 25 ≤ k) (hk' : k < 50)
    (χ : DirichletCharacter ℂ 17)
    (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  let T : ℤ := 40431 + 600 * (k : ℤ)
  let s : ℂ := ⟨1 / 2, 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000)⟩
  change 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ s‖
  have hTs : ((T : ℝ) / 100000) = 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000) := by
    dsimp [T]; push_cast; ring
  have hs_eq : s = 1 / 2 + ((T : ℝ) / 100000 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, hTs] <;> ring
  have hTabs : |T| ≤ 100000 := by
    dsimp [T]
    rw [abs_le]
    have hk1 : (25 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hk2 : (k : ℤ) < 50 := by exact_mod_cast hk'
    constructor <;> omega
  let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let powQ : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (14400000000000 + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (184320000000000000000000000 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (2064384000000000000000000000000000000000 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (19818086400000000000000000000000000000000000000000000 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (158544691200000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (1014686023680000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (4870492913664000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (15585577323724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    q0
  let E : ℤ := 24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let powFormula : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let q := powQ L TT
    let a0 : ℤ × ℤ := ((1000000 * q.1) / E, (1000000 * q.2) / E)
    let a2 : ℤ × ℤ := gmul a0 a0
    let a4 : ℤ × ℤ := gmul a2 a2
    let a8 : ℤ × ℤ := gmul a4 a4
    (a8.1 / 1000000000000000000000000000000000000000000, a8.2 / 1000000000000000000000000000000000000000000)
  let coefFormula : ℕ → ℤ → ℤ × ℤ := fun r TT =>
    let r17 : ℤ := 34 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let num_re : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let num_im : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    ((1000000 * num_re) / Dtot, (1000000 * num_im) / Dtot)
  let gmulS : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => ((u.1 * v.1 - u.2 * v.2) / 1000000, (u.1 * v.2 + u.2 * v.1) / 1000000)
  let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
  let logTab : Fin 50 → ℤ := ![0, 693147, 1098612, 1386294, 1609437, 1791759, 1945910, 2079441, 2197224, 2302585, 2397895, 2484906, 2564949, 2639057, 2708050, 2772588, 2833213, 2890371, 2944438, 2995732, 3044522, 3091042, 3135494, 3178053, 3218875, 3258096, 3295836, 3332204, 3367295, 3401197, 3433987, 3465735, 3496507, 3526360, 3555348, 3583518, 3610917, 3637586, 3663561, 3688879, 3713572, 3737669, 3761200, 3784189, 3806662, 3828641, 3850147, 3871201, 3891820, 3912023]
  let dlog : Fin 16 → ℕ := ![0, 14, 1, 12, 5, 15, 11, 10, 2, 3, 7, 13, 4, 9, 6, 8]
  let cosT : Fin 16 → ℤ := ![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885]
  let sinT : Fin 16 → ℤ := ![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671]
  let Tk : Fin 25 → ℤ := fun i => 55431 + 600 * (i.val : ℤ)
  let chiPair : Fin 15 → Fin 16 → ℤ × ℤ := fun ai ri =>
    let mm := ((ai.val + 1) * dlog ri) % 16
    (cosT ⟨mm, Nat.mod_lt _ (by norm_num)⟩, sinT ⟨mm, Nat.mod_lt _ (by norm_num)⟩)
  let Tr : Fin 25 → Fin 16 → ℤ × ℤ := fun ki ri =>
    let P1 := powFormula (logTab ⟨ri.val, Nat.lt_trans ri.isLt (by norm_num : 16 < 50)⟩) (Tk ki)
    let P2 := powFormula (logTab ⟨ri.val + 17, Nat.lt_trans (Nat.add_lt_add_right ri.isLt 17) (by norm_num : 33 < 50)⟩) (Tk ki)
    let P3 := powFormula (logTab ⟨ri.val + 34, Nat.add_lt_add_right ri.isLt 34⟩) (Tk ki)
    let C := coefFormula (ri.val + 1) (Tk ki)
    let W := gmulS C P3
    (P1.1 + P2.1 + W.1, P1.2 + P2.2 + W.2)
  let Afix : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (Tr ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (Tr ki ri)).2)
  let trTab : Fin 25 → Fin 16 → ℤ × ℤ := ![
      ![(764603, 104337), (416507, -143285), (231707, -191638), (115559, -192569), (35378, -177373), (-23305, -155958), (-67961, -132179), (-102878, -107740), (-130724, -83428), (-153249, -59624), (-171648, -36507), (-186783, -14149), (-199276, 7430), (-209601, 28242), (-218125, 48301), (-225131, 67656)], ![(766714, 105724), (417764, -144559), (232139, -193256), (115538, -194020), (35130, -178510), (-23617, -156758), (-68230, -132664), (-103041, -107929), (-130737, -83350), (-153079, -59305), (-171264, -35983), (-186173, -13440), (-198427, 8298), (-208509, 29248), (-216782, 49432), (-223534, 68885)],
      ![(768827, 107108), (419011, -145840), (232560, -194876), (115497, -195458), (34869, -179644), (-23940, -157556), (-68516, -133130), (-103222, -108100), (-130763, -83254), (-152913, -58978), (-170890, -35447), (-185570, -12723), (-197588, 9174), (-207426, 30259), (-215444, 50563), (-221938, 70119)], ![(770941, 108482), (420257, -147135), (232966, -196498), (115436, -196896), (34586, -180760), (-24281, -158335), (-68821, -133587), (-103415, -108258), (-130797, -83151), (-152757, -58634), (-170523, -34898), (-184974, -11996), (-196750, 10059), (-206335, 31280), (-214098, 51695), (-220339, 71346)],
      ![(773062, 109846), (421499, -148432), (233355, -198120), (115352, -198329), (34288, -181872), (-24646, -159103), (-69140, -134030), (-103624, -108404), (-130846, -83027), (-152611, -58283), (-170164, -34335), (-184385, -11254), (-195913, 10954), (-205244, 32299), (-212760, 52830), (-218740, 72569)], ![(775190, 111197), (422733, -149736), (233729, -199746), (115252, -199761), (33968, -182976), (-25021, -159857), (-69475, -134455), (-103845, -108534), (-130903, -82894), (-152476, -57912), (-169809, -33767), (-183792, -10508), (-195080, 11855), (-204163, 33330), (-211417, 53960), (-217140, 73798)],
      ![(777318, 112542), (423957, -151052), (234090, -201371), (115132, -201185), (33629, -184070), (-25421, -160600), (-69832, -134871), (-104083, -108649), (-130975, -82742), (-152352, -57531), (-169464, -33183), (-183208, -9749), (-194248, 12758), (-203080, 34360), (-210071, 55097), (-215533, 75022)], ![(779449, 113878), (425174, -152374), (234437, -203002), (115001, -202607), (33269, -185156), (-25840, -161335), (-70193, -135277), (-104328, -108751), (-131057, -82578), (-152230, -57138), (-169120, -32586), (-182630, -8980), (-193422, 13668), (-201994, 35396), (-208731, 56237), (-213926, 76244)],
      ![(781582, 115205), (426384, -153707), (234768, -204635), (114840, -204023), (32899, -186233), (-26276, -162061), (-70579, -135658), (-104591, -108838), (-131149, -82401), (-152127, -56731), (-168790, -31985), (-182053, -8208), (-192600, 14588), (-200912, 36431), (-207389, 57375), (-212320, 77455)], ![(783725, 116521), (427589, -155052), (235087, -206265), (114673, -205440), (32500, -187301), (-26726, -162768), (-70973, -136036), (-104866, -108911), (-131257, -82215), (-152023, -56312), (-168460, -31363), (-181487, -7426), (-191781, 15511), (-199836, 37472), (-206043, 58511), (-210708, 78672)],
      ![(785868, 117825), (428786, -156404), (235381, -207904), (114482, -206851), (32085, -188362), (-27190, -163465), (-71393, -136402), (-105155, -108974), (-131370, -82009), (-151929, -55880), (-168142, -30736), (-180926, -6632), (-190956, 16440), (-198753, 38522), (-204697, 59648), (-209097, 79878)], ![(788015, 119119), (429978, -157762), (235665, -209546), (114271, -208260), (31652, -189410), (-27676, -164156), (-71818, -136748), (-105455, -109022), (-131497, -81793), (-151846, -55439), (-167826, -30100), (-180359, -5832), (-190143, 17379), (-197674, 39565), (-203356, 60783), (-207487, 81086)],
      ![(790163, 120402), (431159, -159133), (235935, -211188), (114039, -209659), (31201, -190459), (-28185, -164828), (-72269, -137083), (-105772, -109055), (-131633, -81564), (-151773, -54981), (-167516, -29454), (-179804, -5026), (-189325, 18317), (-196593, 40621), (-202002, 61924), (-205874, 82292)], ![(792314, 121672), (432336, -160510), (236189, -212838), (113794, -211062), (30731, -191498), (-28707, -165500), (-72728, -137409), (-106099, -109073), (-131780, -81322), (-151706, -54510), (-167212, -28796), (-179251, -4205), (-188513, 19265), (-195514, 41669), (-200657, 63060), (-204256, 83495)],
      ![(794474, 122934), (433505, -161903), (236426, -214486), (113533, -212461), (30238, -192526), (-29242, -166154), (-73205, -137718), (-106441, -109082), (-131934, -81070), (-151646, -54032), (-166917, -28129), (-178705, -3384), (-187700, 20221), (-194435, 42725), (-199312, 64195), (-202636, 84682)], ![(796634, 124177), (434663, -163305), (236649, -216141), (113248, -213859), (29733, -193545), (-29796, -166797), (-73694, -138019), (-106799, -109075), (-132101, -80799), (-151593, -53539), (-166622, -27452), (-178154, -2555), (-186892, 21171), (-193359, 43780), (-197960, 65322), (-201014, 85869)],
      ![(798795, 125413), (435818, -164717), (236860, -217801), (112946, -215248), (29203, -194559), (-30370, -167431), (-74204, -138302), (-107159, -109054), (-132276, -80514), (-151548, -53042), (-166338, -26765), (-177610, -1714), (-186083, 22135), (-192278, 44840), (-196612, 66460), (-199392, 87055)], ![(800961, 126633), (436964, -166141), (237046, -219467), (112621, -216638), (28660, -195566), (-30960, -168053), (-74716, -138578), (-107540, -109026), (-132465, -80222), (-151512, -52525), (-166055, -26065), (-177070, -866), (-185275, 23102), (-191201, 45900), (-195257, 67587), (-197765, 88239)],
      ![(803129, 127845), (438104, -167580), (237222, -221126), (112284, -218032), (28098, -196564), (-31567, -168663), (-75251, -138834), (-107927, -108980), (-132660, -79920), (-151483, -52003), (-165773, -25361), (-176530, -15), (-184466, 24076), (-190117, 46961), (-193904, 68713), (-196141, 89411)], ![(805304, 129040), (439232, -169023), (237382, -222801), (111927, -219413), (27518, -197555), (-32188, -169261), (-75805, -139085), (-108327, -108920), (-132863, -79600), (-151456, -51467), (-165506, -24649), (-175998, 844), (-183662, 25048), (-189040, 48020), (-192549, 69841), (-194508, 90575)],
      ![(807480, 130221), (440354, -170482), (237521, -224475), (111549, -220793), (26920, -198537), (-32826, -169851), (-76364, -139323), (-108740, -108851), (-133076, -79270), (-151437, -50919), (-165236, -23920), (-175467, 1714), (-182860, 26032), (-187967, 49089), (-191192, 70966), (-192875, 91736)], ![(809657, 131392), (441468, -171955), (237652, -226155), (111157, -222175), (26302, -199512), (-33481, -170432), (-76944, -139543), (-109163, -108767), (-133298, -78925), (-151432, -50363), (-164969, -23187), (-174934, 2589), (-182055, 27013), (-186882, 50151), (-189837, 72084), (-191240, 92893)],
      ![(811838, 132544), (442570, -173441), (237764, -227844), (110745, -223547), (25667, -200482), (-34152, -170999), (-77535, -139753), (-109597, -108671), (-133528, -78566), (-151421, -49793), (-164713, -22446), (-174407, 3469), (-181248, 28000), (-185803, 51216), (-188474, 73204), (-189608, 94045)], ![(814024, 133685), (443673, -174937), (237861, -229524), (110313, -224928), (25012, -201441), (-34839, -171557), (-78133, -139952), (-110043, -108558), (-133771, -78200), (-151424, -49207), (-164453, -21692), (-173875, 4356), (-180445, 28988), (-184716, 52277), (-187111, 74316), (-187964, 95188)],
      ![(816208, 134814), (444761, -176445), (237942, -231221), (109860, -226300), (24341, -202396), (-35543, -172106), (-78753, -140139), (-110499, -108437), (-134020, -77820), (-151434, -48622), (-164202, -20932), (-173356, 5248), (-179645, 29982), (-183636, 53348), (-185750, 75431), (-186324, 96326)]]
  let AfixLit : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).2)
  have hlogTabEq : ∀ i : Fin 50, logTab i = ⌊(10 : ℚ) ^ 6 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
        ∑ j ∈ Finset.range 30, (1 - (((i.val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1)))) ^ (j + 1) / (j + 1))⌋ := by
    decide +kernel
  have hlogTabBound : ∀ i : Fin 50,
      |Real.log ((i.val + 1 : ℕ) : ℝ) - (logTab i : ℝ) / 1000000| ≤ 1 / 500000 := by
    intro i
    have h := logFormula_bound_cmfu0 (i.val + 1) (by omega) (by omega)
    have heq := hlogTabEq i
    rw [← heq] at h
    norm_num at h
    simpa using h
  have hlogTab_nn : ∀ i : Fin 50, (0 : ℤ) ≤ logTab i := by decide +kernel
  have hlogTab_le : ∀ i : Fin 50, logTab i ≤ 4000000 := by decide +kernel
  have hPowBound : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hn33 : n ≤ 50) (TT : ℤ) (hTT : |TT| ≤ 100000), ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
        pairC (powFormula (logTab ⟨n - 1, by omega⟩) TT) / 1000000‖ ≤ 1 / 40000 := by
    intro n hn1 hn33 TT hTT
    let L : ℤ := logTab ⟨n - 1, by omega⟩
    exact pow8_enclosure_cmfu0 n hn1 L TT
      (by dsimp only [L]; exact hlogTab_nn ⟨n - 1, by omega⟩)
      (by dsimp only [L]; exact hlogTab_le ⟨n - 1, by omega⟩)
      (by intro hn; subst n; rfl)
      (by dsimp only [L]; simpa [Nat.sub_add_cancel hn1] using hlogTabBound ⟨n - 1, by omega⟩) hTT
  have hpairC_mul (u v : ℤ × ℤ) :
      pairC (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1) = pairC u * pairC v := by
    apply Complex.ext <;> simp [pairC] <;> ring
  have hpairC_re (u : ℤ × ℤ) : (pairC u / 1000000).re = (u.1 : ℝ) / 1000000 := by
    dsimp only [pairC]; simp
  have hpairC_im (u : ℤ × ℤ) : (pairC u / 1000000).im = (u.2 : ℝ) / 1000000 := by
    dsimp only [pairC]; simp
  have hfloor_err0 (u v : ℤ) (M : ℤ) (hM : 0 < M) :
      ‖pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)‖ ≤ 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hre : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).re =
        (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairC]
    have him : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).im =
        (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairC]
    refine (norm_le_abs_re_add_abs_im_cmfu0 _).trans ?_
    rw [hre, him]
    have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
      have hdec := Int.mul_ediv_add_emod x M
      have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
      have hmodlt := Int.emod_lt_of_pos x hM
      have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
        exact_mod_cast hdec
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]; linarith
      rw [hxeq, abs_of_nonneg (by positivity)]
      rw [div_lt_one hMpos]
      exact_mod_cast hmodlt
    have h1 := coord u
    have h2 := coord v
    have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
    have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
    linarith
  have hgmulS_err (u v : ℤ × ℤ) :
      ‖pairC (gmulS u v) / 1000000 - (pairC u / 1000000) * (pairC v / 1000000)‖ ≤ 1 / 500000 := by
    let x : ℤ := u.1 * v.1 - u.2 * v.2
    let y : ℤ := u.1 * v.2 + u.2 * v.1
    have hgS : gmulS u v = (x / 1000000, y / 1000000) := rfl
    have hM1 : (1000000 : ℂ) ≠ 0 := by norm_num
    have hxy : pairC (x, y) = pairC u * pairC v := hpairC_mul u v
    have hprod : (pairC u / 1000000) * (pairC v / 1000000) = pairC (x, y) / ((1000000 : ℂ) ^ 2) := by
      rw [hxy]
      field_simp [hM1] <;> ring
    have hdiff : pairC (x / 1000000, y / 1000000) / 1000000 - pairC (x, y) / ((1000000 : ℂ) ^ 2) =
        -(pairC (x, y) / 1000000 - pairC (x / 1000000, y / 1000000)) / 1000000 := by
      dsimp only [pairC]
      field_simp [hM1] <;> ring
    rw [hgS, hprod, hdiff, norm_div, norm_neg, Complex.norm_ofNat]
    have hfe := hfloor_err0 x y 1000000 (by norm_num)
    linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  have hsim0 : 0 ≤ s.im := by
    have hk75 : (25 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [s]
    nlinarith
  have hsim1 : s.im ≤ 69831 / 100000 := by
    have hk75 : (25 : ℝ) ≤ k := by exact_mod_cast hk
    have hk99 : (k : ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
    dsimp [s]
    nlinarith
  have hsn : ‖s‖ ≤ 112 / 100 := by
    have hsq : ‖s‖ ^ 2 ≤ (112 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hsre]
      have hs2 : s.im * s.im ≤ (69831 / 100000 : ℝ)^2 := by nlinarith [hsim0, hsim1]
      have hnum : (1 / 2 : ℝ) * (1 / 2) + (69831 / 100000 : ℝ)^2 ≤ (112 / 100 : ℝ)^2 := by norm_num
      linarith [hs2, hnum]
    nlinarith [norm_nonneg s, hsq]
  let sT : ℤ → ℂ := fun TT => 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
  have hsT : s = sT T := hs_eq
  have hCoefBound : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr16 : r ≤ 16) (TT : ℤ), ‖(34 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (34 + (r : ℂ))) -
          pairC (coefFormula r TT) / 1000000‖ ≤ 1 / 500000 := by
    intro r hr1 hr16 TT
    let r17 : ℤ := 34 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let nre : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let nim : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    have hsqTT : (0 : ℤ) ≤ TT * TT := mul_self_nonneg TT
    have hdenpos : (0 : ℤ) < den := by dsimp [den]; nlinarith [hsqTT]
    have hr17pos : (0 : ℤ) < r17 := by dsimp [r17]; omega
    have hDpos : (0 : ℤ) < Dtot := by
      dsimp [Dtot]
      positivity
    have hdenC : (den : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hdenR : ((10000000000 + 4 * TT * TT : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (show (0:ℤ) < 10000000000 + 4 * TT * TT from by dsimp [den] at hdenpos; exact hdenpos))
    have hdenRf : (den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hr17R : (34 + (r : ℝ)) ≠ 0 := by
      have h : (0:ℝ) < 34 + (r:ℝ) := by
        have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr1
        linarith
      exact ne_of_gt h
    have hDtotR : (((17 * (10000000000 + 4 * TT * TT) * 24 * (34 + (r : ℤ)) * 100000 : ℤ)) : ℝ) ≠ 0 := by
      have h : (0:ℝ) < ((Dtot : ℤ) : ℝ) := by exact_mod_cast hDpos
      simpa [Dtot, den, r17] using ne_of_gt h
    have hDtotRfold : (Dtot : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
    have hden2 : (((10000000000 + 4 * TT * TT : ℤ) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hdenR
    have hr172 : (34 + (r : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hr17R
    have hDtot2 : ((((17 * (10000000000 + 4 * TT * TT) * 24 * (34 + (r : ℤ)) * 100000 : ℤ)) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotR
    have hDtot2fold : (Dtot : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotRfold
    have hsne : sT TT - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [sT] at this
      norm_num at this
    have hdiv : (1 : ℂ) / (sT TT - 1) = ((-20000000000 : ℂ) + ((-400000 * (TT : ℝ)) : ℂ) * Complex.I) / (den : ℂ) := by
      rw [div_eq_iff hsne]
      apply Complex.ext
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
    have hCex_eq : (34 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (34 + (r : ℂ)))
        = ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) := by
      have hr17C : (34 + (r : ℂ)) ≠ 0 := by
        have hpos : (0 : ℝ) < 34 + (r : ℝ) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          linarith
        have hcast : (34 + (r : ℂ)) = ((34 + (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        exact_mod_cast (ne_of_gt hpos)
      have hC1 : (34 + (r : ℂ)) / (17 * (sT TT - 1)) = ((34 + (r : ℂ)) / 17) * (1 / (sT TT - 1)) := by
        field_simp [hsne] <;> ring
      rw [hC1, hdiv]
      apply Complex.ext
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
    have hcoef_eq : coefFormula r TT = (((1000000 * nre) / Dtot), ((1000000 * nim) / Dtot)) := by
      rfl
    have hrew : ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) - pairC (coefFormula r TT) / 1000000 =
        (pairC (1000000 * nre, 1000000 * nim) / (Dtot : ℂ) - pairC (((1000000 * nre) / Dtot), ((1000000 * nim) / Dtot))) / 1000000 := by
      rw [hcoef_eq]
      apply Complex.ext <;> simp [pairC] <;> field_simp [hDtotR, hDtotRfold, hDtot2, hDtot2fold] <;> ring
    rw [hCex_eq, hrew, norm_div, Complex.norm_ofNat]
    have hfe := hfloor_err0 (1000000 * nre) (1000000 * nim) Dtot hDpos
    linarith
  have htrigInt : ∀ mm : Fin 16,
      |Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000| ≤ 1 / 50000 ∧
      |Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000| ≤ 1 / 50000 := by
    intro mm
    have h := trig_table_bound_cmfu0 mm
    have hcoseq : (((![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885] : Fin 16 → ℤ) mm : ℝ) / 1000000) = (cosT mm : ℝ) / 1000000 := by
      fin_cases mm <;> norm_num [cosT]
    have hsineq : (((![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671] : Fin 16 → ℤ) mm : ℝ) / 1000000) = (sinT mm : ℝ) / 1000000 := by
      fin_cases mm <;> norm_num [sinT]
    simpa [hcoseq, hsineq] using h
  have hexp16 : ∀ e : ℕ, Complex.exp (2 * Real.pi * I * (e : ℂ) / 16) =
      Complex.exp (2 * Real.pi * I * ((e % 16 : ℕ) : ℂ) / 16) := by
    intro e
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((e / 16 : ℕ) : ℤ), ?_⟩
    have hdecomp : (e : ℂ) = ((e % 16 : ℕ) : ℂ) + 16 * ((e / 16 : ℕ) : ℂ) := by
      have h : e = e % 16 + 16 * (e / 16) := by
        have := Nat.div_add_mod e 16
        omega
      exact_mod_cast h
    have hcastn : (((e / 16 : ℕ) : ℤ) : ℂ) = ((e / 16 : ℕ) : ℂ) := by norm_cast
    rw [hcastn, hdecomp]
    push_cast
    ring
  have hind : ∀ ri : Fin 16, (3 : ZMod 17) ^ (dlog ri) = ((ri.val + 1 : ℕ) : ZMod 17) := by decide
  have hchi_exp : ∀ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) =
        Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) := by
    intro ri
    rw [← hind ri, map_pow, hχval]
    rw [show (Complex.exp (2 * Real.pi * I * (a : ℂ) / 16)) ^ (dlog ri) =
        Complex.exp (2 * Real.pi * I * ((a * dlog ri : ℕ) : ℂ) / 16) by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring]
    exact hexp16 (a * dlog ri)
  let aIdx : Fin 15 := ⟨a - 1, by omega⟩
  let kIdx : Fin 25 := ⟨k - 25, by omega⟩
  have haIdx : aIdx.val + 1 = a := by dsimp [aIdx]; omega
  have hkIdx : kIdx.val = k - 25 := rfl
  have hTk : Tk kIdx = T := by
    dsimp [Tk, T]
    rw [hkIdx]
    have hcast : ((k - 25 : ℕ) : ℤ) = (k : ℤ) - 25 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [hcast]
    ring
  have hTkabs : |Tk kIdx| ≤ 100000 := by rw [hTk]; exact hTabs
  have hchi_bound : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
    intro ri
    let mm : Fin 16 := ⟨(a * dlog ri) % 16, Nat.mod_lt _ (by norm_num)⟩
    have hpair : pairC (chiPair aIdx ri) / 1000000 =
        (((cosT mm : ℤ) : ℝ) / 1000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000 : ℂ)) * Complex.I := by
      dsimp only [chiPair, mm]
      rw [haIdx]
      simp only [pairC]
      push_cast
      ring
    have htrig_mm := htrigInt mm
    rw [hchi_exp ri, hpair]
    have hexp_trig : Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) =
        (Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I := by
      have harg : 2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16 =
          (((Real.pi * (mm.val : ℝ) / 8 : ℝ) : ℂ)) * Complex.I := by
        dsimp [mm]
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I]
    rw [hexp_trig]
    have hsub : ((Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I) -
        ((((cosT mm : ℤ) : ℝ) / 1000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000 : ℂ)) * Complex.I) =
        ((Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000 : ℝ) : ℂ) +
          ((Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub]
    have hnorm := norm_ofReal_add_ofReal_mul_I_le_cmfu0
      (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000)
      (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000)
    refine hnorm.trans ?_
    have h1 := htrig_mm.1
    have h2 := htrig_mm.2
    have a1 := abs_nonneg (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000)
    have a2 := abs_nonneg (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000)
    linarith
  let Pex : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  let Cex : ℕ → ℂ := fun r => (34 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (34 + (r : ℂ)))
  let Aex : ℂ := ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
    (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35))
  let Aini : ℂ := pairC (Afix aIdx kIdx) / 1000000
  have hPnorm : ∀ n : ℕ, 1 ≤ n → ‖Pex n‖ ≤ 1 := by
    intro n hn
    dsimp only [Pex]
    rw [Complex.norm_natCast_cpow_of_pos (n := n) (by omega) (-s)]
    have hre : (-s).re = -1 / 2 := by rw [Complex.neg_re, hsre]; norm_num
    rw [hre]
    have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hr := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    simpa using hr
  have hCnorm : ∀ r : ℕ, 1 ≤ r → r ≤ 16 → ‖Cex r‖ ≤ 7 := by
    intro r hr1 hr16
    dsimp only [Cex]
    have hs1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have hsq : ‖s - 1‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre]; ring
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg s.im]
      nlinarith [norm_nonneg (s - 1)]
    have h17r_le : ‖(34 + (r : ℂ))‖ ≤ 50 := by
      rw [show (34 + (r : ℂ)) = ((34 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 34 + r ≤ 50)
    have h17r_ge : (35 : ℝ) ≤ ‖(34 + (r : ℂ))‖ := by
      rw [show (34 + (r : ℂ)) = ((34 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 35 ≤ 34 + r)
    have hn17 : ‖(17 : ℂ)‖ = 17 := by simp
    have hterm1 : ‖(34 + (r : ℂ)) / (17 * (s - 1))‖ ≤ 100 / 17 := by
      rw [norm_div]
      have hden_eq : ‖17 * (s - 1)‖ = 17 * ‖s - 1‖ := by
        rw [norm_mul, hn17]
      rw [hden_eq]
      have hden : 17 * ‖s - 1‖ ≥ 17 / 2 := by nlinarith
      calc ‖(34 + (r : ℂ))‖ / (17 * ‖s - 1‖)
          ≤ 50 / (17 / 2) := by
            apply div_le_div₀ (by norm_num) h17r_le (by positivity) hden
        _ = 100 / 17 := by norm_num
    have hterm2 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
    have hterm3 : ‖17 * s / (12 * (34 + (r : ℂ)))‖ ≤ 17 * (112 / 100) / 420 := by
      rw [norm_div]
      have hnum : ‖17 * s‖ = 17 * ‖s‖ := by rw [norm_mul, hn17]
      have hden : ‖12 * (34 + (r : ℂ))‖ = 12 * ‖34 + (r : ℂ)‖ := by
        have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
        rw [norm_mul, h12]
      rw [hnum, hden]
      have hdenpos : (0 : ℝ) < 12 * ‖34 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      have hdenge : (420 : ℝ) ≤ 12 * ‖34 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      calc 17 * ‖s‖ / (12 * ‖(34 + (r : ℂ))‖)
          ≤ 17 * (112 / 100) / 420 := by
            apply div_le_div₀ (by positivity) (by nlinarith [hsn]) (by norm_num : (0:ℝ) < 420) hdenge
        _ = 17 * (112 / 100) / 420 := by norm_num
    have htri := norm_add_le (((34 + (r : ℂ)) / (17 * (s - 1))) + 1 / 2) (17 * s / (12 * (34 + (r : ℂ))))
    have htri2 := norm_add_le ((34 + (r : ℂ)) / (17 * (s - 1))) (1 / 2)
    have hhalf : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    have : ‖(34 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (34 + (r : ℂ)))‖ ≤ 100 / 17 + 1 / 2 + 17 * (112 / 100) / 420 := by
      have h1 : ‖(34 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2‖ ≤ 100 / 17 + 1 / 2 := by
        have := htri2; rw [hhalf] at this; linarith [hterm1]
      linarith [htri, h1, hterm3]
    have hnum : 100 / 17 + 1 / 2 + 17 * (112 / 100) / 420 ≤ 7 := by norm_num
    linarith
  have hPbound : ∀ (i : Fin 50), ‖Pex (i.val + 1) - pairC (powFormula (logTab i) (Tk kIdx)) / 1000000‖ ≤ 1 / 40000 := by
    intro i
    have h := hPowBound (i.val + 1) (by omega) (by omega) (Tk kIdx) hTkabs
    have hs : s = 1 / 2 + ((Tk kIdx : ℝ) / 100000 : ℂ) * Complex.I := by
      rw [hsT, hTk]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin 50) = i := by
      apply Fin.ext; simp
    rw [hidx] at h
    simpa [Pex, hs] using h
  have hCbound : ∀ r : ℕ, 1 ≤ r → r ≤ 16 →
      ‖Cex r - pairC (coefFormula r (Tk kIdx)) / 1000000‖ ≤ 1 / 500000 := by
    intro r hr1 hr16
    have h := hCoefBound r hr1 hr16 (Tk kIdx)
    simpa [Cex, hsT, hTk] using h
  have hchiB : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
    intro ri
    simpa [aIdx] using hchi_bound ri
  have hterm : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) *
          (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35)) -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤ 1 / 1200 := by
    intro ri
    let r : ℕ := ri.val + 1
    let i1 : Fin 50 := ⟨ri.val, by omega⟩
    let i2 : Fin 50 := ⟨ri.val + 17, by omega⟩
    let i3 : Fin 50 := ⟨ri.val + 34, by omega⟩
    let P1int : ℤ × ℤ := powFormula (logTab i1) (Tk kIdx)
    let P2int : ℤ × ℤ := powFormula (logTab i2) (Tk kIdx)
    let P3int : ℤ × ℤ := powFormula (logTab i3) (Tk kIdx)
    let Cint : ℤ × ℤ := coefFormula r (Tk kIdx)
    let Q1 : ℂ := pairC P1int / 1000000
    let Q2 : ℂ := pairC P2int / 1000000
    let Q3 : ℂ := pairC P3int / 1000000
    let Cq : ℂ := pairC Cint / 1000000
    let Tapp : ℂ := pairC (Tr kIdx ri) / 1000000
    let Tex : ℂ := Pex r + Pex (r + 17) + Cex r * Pex (r + 34)
    let chiQ : ℂ := pairC (chiPair aIdx ri) / 1000000
    change ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤ 1 / 1200
    have hTrdef : Tr kIdx ri =
        (P1int.1 + P2int.1 + (gmulS Cint P3int).1, P1int.2 + P2int.2 + (gmulS Cint P3int).2) := rfl
    have hP1 : ‖Pex r - Q1‖ ≤ 1 / 40000 := by
      have hr1 : r = i1.val + 1 := rfl
      rw [hr1, show Q1 = pairC (powFormula (logTab i1) (Tk kIdx)) / 1000000 from rfl]
      exact hPbound i1
    have hP2 : ‖Pex (r + 17) - Q2‖ ≤ 1 / 40000 := by
      have hr2 : r + 17 = i2.val + 1 := rfl
      rw [hr2, show Q2 = pairC (powFormula (logTab i2) (Tk kIdx)) / 1000000 from rfl]
      exact hPbound i2
    have hP3 : ‖Pex (r + 34) - Q3‖ ≤ 1 / 40000 := by
      have hr3 : r + 34 = i3.val + 1 := rfl
      rw [hr3, show Q3 = pairC (powFormula (logTab i3) (Tk kIdx)) / 1000000 from rfl]
      exact hPbound i3
    have hCq : ‖Cex r - Cq‖ ≤ 1 / 500000 := by
      have hcq : Cq = pairC (coefFormula r (Tk kIdx)) / 1000000 := rfl
      rw [hcq]
      exact hCbound r (by simp only [r]; omega) (by simp only [r]; omega)
    have hPex_r_norm : ‖Pex r‖ ≤ 1 := by
      dsimp [Pex, r]; exact hPnorm (ri.val + 1) (by omega)
    have hPex_r17_norm : ‖Pex (r + 17)‖ ≤ 1 := by
      dsimp [Pex, r]; exact hPnorm (ri.val + 18) (by omega)
    have hPex_r34_norm : ‖Pex (r + 34)‖ ≤ 1 := by
      dsimp [Pex, r]; exact hPnorm (ri.val + 35) (by omega)
    have hCex_norm : ‖Cex r‖ ≤ 7 := by
      dsimp [Cex, r]; exact hCnorm (ri.val + 1) (by omega) (by omega)
    have hQ3norm : ‖Q3‖ ≤ 1 + 1 / 40000 := by
      have h := norm_add_le (Pex (r + 34)) (Q3 - Pex (r + 34))
      have heq : Pex (r + 34) + (Q3 - Pex (r + 34)) = Q3 := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hP3, hPex_r34_norm]
    have hCqnorm : ‖Cq‖ ≤ 7 + 1 / 500000 := by
      have h := norm_add_le (Cex r) (Cq - Cex r)
      have heq : Cex r + (Cq - Cex r) = Cq := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hCq, hCex_norm]
    have hTex_norm : ‖Tex‖ ≤ 9 := by
      dsimp [Tex]
      have h := norm_add_le (Pex r + Pex (r + 17)) (Cex r * Pex (r + 34))
      have h0 := norm_add_le (Pex r) (Pex (r + 17))
      have hmul : ‖Cex r * Pex (r + 34)‖ ≤ 7 * 1 := by
        rw [norm_mul]
        exact mul_le_mul hCex_norm hPex_r34_norm (norm_nonneg _) (by norm_num)
      linarith [h, h0, hmul, hPex_r_norm, hPex_r17_norm]
    have hTex_mid : ‖Tex - (Q1 + Q2 + Cq * Q3)‖ ≤ 1 / 4000 := by
      dsimp [Tex]
      have hsplit : Pex r + Pex (r + 17) + Cex r * Pex (r + 34) -
          (Q1 + Q2 + Cq * Q3) =
          (Pex r - Q1) + (Pex (r + 17) - Q2) +
            Cex r * (Pex (r + 34) - Q3) + (Cex r - Cq) * Q3 := by ring
      rw [hsplit]
      have h1 := norm_add_le
        ((Pex r - Q1) + (Pex (r + 17) - Q2) + Cex r * (Pex (r + 34) - Q3))
        ((Cex r - Cq) * Q3)
      have h2 := norm_add_le
        ((Pex r - Q1) + (Pex (r + 17) - Q2))
        (Cex r * (Pex (r + 34) - Q3))
      have h3 := norm_add_le (Pex r - Q1) (Pex (r + 17) - Q2)
      have h4 : ‖Cex r * (Pex (r + 34) - Q3)‖ ≤ 7 * (1 / 40000) := by
        rw [norm_mul]
        exact mul_le_mul hCex_norm hP3 (norm_nonneg _) (by norm_num)
      have h5 : ‖(Cex r - Cq) * Q3‖ ≤ (1 / 500000) * (1 + 1 / 40000) := by
        rw [norm_mul]
        exact mul_le_mul hCq hQ3norm (norm_nonneg _) (by norm_num)
      linarith [h1, h2, h3, h4, h5, hP1, hP2]
    have hTapp_mid : ‖Tapp - (Q1 + Q2 + Cq * Q3)‖ ≤ 1 / 500000 := by
      have hTr : Tapp = Q1 + Q2 + pairC (gmulS Cint P3int) / 1000000 := by
        dsimp [Tapp, Q1, Q2, P1int, P2int, Cint]
        rw [hTrdef]
        simp [pairC, P1int, P2int, P3int, Cint]
        ring
      rw [hTr]
      have heq3 : Q1 + Q2 + pairC (gmulS Cint P3int) / 1000000 -
          (Q1 + Q2 + Cq * Q3) =
          pairC (gmulS Cint P3int) / 1000000 -
            (pairC Cint / 1000000) * (pairC P3int / 1000000) := by
        dsimp only [Cq, Q3]; ring
      rw [heq3]
      exact hgmulS_err Cint P3int
    have hTex_Tapp : ‖Tex - Tapp‖ ≤ 1 / 3000 := by
      have h := norm_sub_le_norm_sub_add_norm_sub Tex (Q1 + Q2 + Cq * Q3) Tapp
      rw [norm_sub_rev (Q1 + Q2 + Cq * Q3) Tapp] at h
      linarith [h, hTex_mid, hTapp_mid]
    have hTapp_norm : ‖Tapp‖ ≤ 10 := by
      have h := norm_add_le Tex (Tapp - Tex)
      have heq : Tex + (Tapp - Tex) = Tapp := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hTex_norm, hTex_Tapp]
    have hchiQ_norm : ‖chiQ‖ ≤ 1 + 1 / 20000 := by
      have hchi_ex : ‖χ (((ri.val + 1 : ℕ) : ZMod 17))‖ ≤ 1 :=
        DirichletCharacter.norm_le_one χ _
      have h := norm_add_le (χ (((ri.val + 1 : ℕ) : ZMod 17)))
        (chiQ - χ (((ri.val + 1 : ℕ) : ZMod 17)))
      have heq : χ (((ri.val + 1 : ℕ) : ZMod 17)) +
          (chiQ - χ (((ri.val + 1 : ℕ) : ZMod 17))) = chiQ := by ring
      rw [heq, norm_sub_rev] at h
      have hb : ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ‖ ≤ 1 / 20000 := hchiB ri
      linarith [h, hchi_ex, hb]
    have houter : ‖pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 - chiQ * Tapp‖ ≤
        1 / 500000 := by
      have h := hgmulS_err (chiPair aIdx ri) (Tr kIdx ri)
      dsimp only [chiQ, Tapp]
      simpa using h
    have hsplit : χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 =
        (χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp) +
          (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000) := by ring
    rw [hsplit]
    have ht1 : ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex‖ ≤
        (1 / 20000) * 9 := by
      rw [norm_mul]
      exact mul_le_mul (hchiB ri) hTex_norm (norm_nonneg _) (by norm_num)
    have ht2 : ‖chiQ * (Tex - Tapp)‖ ≤ (1 + 1 / 20000) * (1 / 3000) := by
      rw [norm_mul]
      exact mul_le_mul hchiQ_norm hTex_Tapp (norm_nonneg _) (by norm_num)
    have ht3 : ‖chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤
        1 / 500000 := by rw [norm_sub_rev]; exact houter
    have htri := norm_add_le
      ((χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp))
      (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)
    have htri2 := norm_add_le
      ((χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex)
      (chiQ * (Tex - Tapp))
    have hsum : ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex +
        chiQ * (Tex - Tapp) +
        (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)‖ ≤
        ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex‖ + ‖chiQ * (Tex - Tapp)‖ +
          ‖chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ :=
      htri.trans (add_le_add htri2 le_rfl)
    linarith [hsum, ht1, ht2, ht3]
  have hAapprox : ‖Aex - Aini‖ ≤ 1 / 70 := by
    have hfin : Aex = ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35)) := rfl
    have hAeq : Aini = ∑ ri : Fin 16, pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 := by
      have hre : Aini.re = ∑ ri : Fin 16, ((gmulS (chiPair aIdx ri) (Tr kIdx ri)).1 : ℝ) / 1000000 := by
        dsimp only [Aini, Afix, pairC, aIdx, kIdx]
        simp [Complex.re_sum, Finset.sum_div]
      have him : Aini.im = ∑ ri : Fin 16, ((gmulS (chiPair aIdx ri) (Tr kIdx ri)).2 : ℝ) / 1000000 := by
        dsimp only [Aini, Afix, pairC, aIdx, kIdx]
        simp [Complex.im_sum, Finset.sum_div]
      apply Complex.ext
      · rw [hre]
        simp [Complex.re_sum, pairC]
      · rw [him]
        simp [Complex.im_sum, pairC]
    rw [hfin, hAeq, ← Finset.sum_sub_distrib]
    calc ‖∑ ri : Fin 16, (χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35)) -
            pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)‖
        ≤ ∑ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35)) -
            pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ := norm_sum_le _ _
      _ ≤ ∑ _ri : Fin 16, (1 / 1200 : ℝ) := Finset.sum_le_sum (fun ri _ => hterm ri)
      _ = 16 * (1 / 1200 : ℝ) := by simp
      _ ≤ 1 / 70 := by norm_num
  have hTrEq : ∀ ki : Fin 25, ∀ ri : Fin 16, Tr ki ri = trTab ki ri := by
    decide +kernel
  have hAfix_eq : ∀ ai : Fin 15, ∀ ki : Fin 25, Afix ai ki = AfixLit ai ki := by
    intro ai ki
    apply Prod.ext
    · simp only [Afix, AfixLit]
      apply Finset.sum_congr rfl
      intro ri _
      rw [hTrEq ki ri]
    · simp only [Afix, AfixLit]
      apply Finset.sum_congr rfl
      intro ri _
      rw [hTrEq ki ri]
  have hcheck : ∀ ai : Fin 15, ∀ ki : Fin 25, 135000 ^ 2 ≤ (AfixLit ai ki).1 ^ 2 + (AfixLit ai ki).2 ^ 2 := by
    decide +kernel
  have hAfix_ge : (135 / 1000 : ℝ) ≤ ‖Aini‖ := by
    have hsqQ := hcheck aIdx kIdx
    have hAfix_val : Afix aIdx kIdx = AfixLit aIdx kIdx := hAfix_eq aIdx kIdx
    have hsqR : ((135 / 1000 : ℝ) ^ 2) ≤ ‖Aini‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hAiniRe : Aini.re = ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_re (Afix aIdx kIdx), hAfix_val]
      have hAiniIm : Aini.im = ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_im (Afix aIdx kIdx), hAfix_val]
      rw [hAiniRe, hAiniIm]
      have hQ : ((135000:ℤ)^2 : ℝ) ≤ (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) := by
        exact_mod_cast hsqQ
      have hQ2 : (135000:ℝ)^2 ≤ ((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2 := by
        simpa using hQ
      have hdiv : ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).1 : ℝ) / 1000000) +
          ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).2 : ℝ) / 1000000) =
          (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) / (1000000:ℝ)^2 := by ring
      rw [hdiv]
      have hden : (0:ℝ) < (1000000:ℝ)^2 := by norm_num
      rw [le_div_iff₀ hden]
      have hsq24 : (135 / 1000 : ℝ)^2 * (1000000:ℝ)^2 = (135000:ℝ)^2 := by norm_num
      linarith [hQ2, hsq24]
    have hpos : (0 : ℝ) ≤ ‖Aini‖ := norm_nonneg _
    have h := Real.le_sqrt_of_sq_le hsqR
    rw [Real.sqrt_sq hpos] at h
    linarith [h]
  have hAex_ge : (12 / 100 : ℝ) ≤ ‖Aex‖ := by
    have h := norm_sub_norm_le Aini Aex
    rw [norm_sub_rev] at h
    linarith [h, hAfix_ge, hAapprox]
  let AEM : ℂ := (17 : ℂ) ^ (-s) * ∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (-s)) + ((2 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((2 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (2 + (aa : ℂ) / 17) ^ (-s - 1) / 12))
  have hAEM_eq : AEM = Aex := by
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    have hsum17 : (∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (-s)) + ((2 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((2 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (2 + (aa : ℂ) / 17) ^ (-s - 1) / 12))) =
        ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s)) + ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12)) := by
      rw [sum_Icc1_eq_sum_range_gen_cmfu0 (f := fun aa : ℕ => χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (-s)) + ((2 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((2 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (2 + (aa : ℂ) / 17) ^ (-s - 1) / 12))) 17]
      rw [Finset.sum_range_succ]
      have hlast : χ ((((16 + 1 : ℕ)) : ZMod 17)) = 0 := by simpa using hchi17
      rw [hlast, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => χ (((j + 1 : ℕ) : ZMod 17)) *
        (((((j + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (-s)) + ((2 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((2 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (2 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) 16]
    have hterm_eq : ∀ r : ℕ, 1 ≤ r → r ≤ 16 →
        (17 : ℂ)^(-s) * ((((r : ℂ) / 17) ^ (-s)) + ((1 + (r : ℂ) / 17) ^ (-s)) +
          ((2 + (r : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((2 + (r : ℂ) / 17) ^ (-s) / 2) + (s * (2 + (r : ℂ) / 17) ^ (-s - 1) / 12)) =
        (r : ℂ) ^ (-s) + ((r + 17 : ℕ) : ℂ) ^ (-s) + Cex r * (((r + 34 : ℕ) : ℂ) ^ (-s)) := by
      intro r hr1 hr16
      have hrpos : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr1
      have h17pos : (0:ℝ) < 17 := by norm_num
      have hr17pos : (0:ℝ) < ((r+17:ℕ):ℝ) := by positivity
      have hr34pos : (0:ℝ) < ((r+34:ℕ):ℝ) := by positivity
      have h17C : (17:ℂ) ≠ 0 := by norm_num
      have hR17C : (((r+17:ℕ):ℂ) ≠ 0) := by exact_mod_cast (ne_of_gt hr17pos)
      have hR34C : (((r+34:ℕ):ℂ) ≠ 0) := by exact_mod_cast (ne_of_gt hr34pos)
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        rw [Complex.sub_re, Complex.one_re, hsre] at hre
        norm_num at hre
      have hbase1 : (1 + (r:ℂ)/17) = (((r+17:ℕ):ℂ)/17) := by push_cast; field_simp; ring
      have hbase2 : (2 + (r:ℂ)/17) = (((r+34:ℕ):ℂ)/17) := by push_cast; field_simp; ring
      have h17nz : (17:ℂ)^(-s) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]; exact Or.inl h17C
      have h1 : (17:ℂ)^(-s) * (((r:ℂ)/17)^(-s)) = (r:ℂ)^(-s) := by
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := (r:ℝ)) (b := (17:ℝ)) hrpos.le h17pos.le (-s)
        have hdiv' : ((r:ℂ)/17)^(-s) = (r:ℂ)^(-s)/(17:ℂ)^(-s) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h1b : (17:ℂ)^(-s) * (((1 + (r:ℂ)/17))^(-s)) = (((r+17:ℕ):ℂ)^(-s)) := by
        rw [hbase1]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+17:ℕ):ℝ)) (b := (17:ℝ)) hr17pos.le h17pos.le (-s)
        have hdiv' : ((((r+17:ℕ):ℂ)/17)^(-s)) = (((r+17:ℕ):ℂ)^(-s))/(17:ℂ)^(-s) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h2 : (17:ℂ)^(-s) * (((2 + (r:ℂ)/17)^(1-s))/(s-1)) =
          (((r+34:ℕ):ℂ)/(17*(s-1))) * (((r+34:ℕ):ℂ)^(-s)) := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+34:ℕ):ℝ)) (b := (17:ℝ)) hr34pos.le h17pos.le (1-s)
        have hdiv' : ((((r+34:ℕ):ℂ)/17)^(1-s)) = (((r+34:ℕ):ℂ)^(1-s))/(17:ℂ)^(1-s) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r+34:ℕ):ℂ))^(1-s) = (((r+34:ℕ):ℂ)) * (((r+34:ℕ):ℂ)^(-s)) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hR34C, Complex.cpow_one]
        have h17split : (17:ℂ)^(1-s) = 17 * (17:ℂ)^(-s) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hs1] <;> ring
      have h3 : (17:ℂ)^(-s) * (((2 + (r:ℂ)/17)^(-s))/2) = (((r+34:ℕ):ℂ)^(-s))/2 := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+34:ℕ):ℝ)) (b := (17:ℝ)) hr34pos.le h17pos.le (-s)
        have hdiv' : ((((r+34:ℕ):ℂ)/17)^(-s)) = (((r+34:ℕ):ℂ)^(-s))/(17:ℂ)^(-s) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h4 : (17:ℂ)^(-s) * (s * (2 + (r:ℂ)/17)^(-s-1) / 12) =
          17 * s * ((r+34:ℕ):ℂ)^(-s) / (12 * ((r+34:ℕ):ℂ)) := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+34:ℕ):ℝ)) (b := (17:ℝ)) hr34pos.le h17pos.le (-s-1)
        have hdiv' : ((((r+34:ℕ):ℂ)/17)^(-s-1)) = (((r+34:ℕ):ℂ)^(-s-1))/(17:ℂ)^(-s-1) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r+34:ℕ):ℂ))^(-s-1) = (((r+34:ℕ):ℂ)^(-s)) / (((r+34:ℕ):ℂ)) := by
          rw [show (-s-1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 hR34C, Complex.cpow_one]
        have h17split : (17:ℂ)^(-s-1) = (17:ℂ)^(-s) / 17 := by
          rw [show (-s-1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hR34C] <;> ring
      calc (17:ℂ)^(-s) * ((((r:ℂ)/17)^(-s)) + ((1+(r:ℂ)/17)^(-s)) +
            ((2+(r:ℂ)/17)^(1-s)/(s-1)) + ((2+(r:ℂ)/17)^(-s)/2) +
            (s*(2+(r:ℂ)/17)^(-s-1)/12))
          = (17:ℂ)^(-s)*(((r:ℂ)/17)^(-s)) + (17:ℂ)^(-s)*(((1+(r:ℂ)/17)^(-s))) +
            (17:ℂ)^(-s)*(((2+(r:ℂ)/17)^(1-s))/(s-1)) +
            (17:ℂ)^(-s)*(((2+(r:ℂ)/17)^(-s))/2) +
            (17:ℂ)^(-s)*(s*(2+(r:ℂ)/17)^(-s-1)/12) := by ring
        _ = (r:ℂ)^(-s) + (((r+17:ℕ):ℂ)^(-s)) +
            (((r+34:ℕ):ℂ)/(17*(s-1))) * (((r+34:ℕ):ℂ)^(-s)) +
            (((r+34:ℕ):ℂ)^(-s))/2 +
            17*s*(((r+34:ℕ):ℂ)^(-s))/(12*((r+34:ℕ):ℂ)) := by rw [h1,h1b,h2,h3,h4]
        _ = (r:ℂ)^(-s) + ((r+17:ℕ):ℂ)^(-s) + Cex r * (((r+34:ℕ):ℂ)^(-s)) := by
          dsimp only [Cex]
          have hRcast : (34 + (r : ℂ)) = ((r + 34 : ℕ) : ℂ) := by push_cast; ring
          rw [hRcast]
          field_simp [hs1, hR34C] <;> ring
    dsimp only [AEM, Aex]
    rw [hsum17, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ri _
    rw [show (17 : ℂ) ^ (-s) * (χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s)) + ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) =
        χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((17 : ℂ) ^ (-s) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s)) + ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) by ring]
    have h := hterm_eq (ri.val + 1) (by omega) (by omega)
    calc χ (((ri.val + 1 : ℕ) : ZMod 17)) *
          ((17 : ℂ) ^ (-s) * (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) +
            ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s)) +
            ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
            ((2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) +
            (s * (2 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12)))
        = χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (((ri.val + 1 : ℕ) : ℂ) ^ (-s) + ((ri.val + 1 + 17 : ℕ) : ℂ) ^ (-s) +
              Cex (ri.val + 1) * (((ri.val + 1 + 34 : ℕ) : ℂ) ^ (-s))) := by rw [h]
      _ = χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (Pex (ri.val + 1) + Pex (ri.val + 18) + Cex (ri.val + 1) * Pex (ri.val + 35)) := by
          dsimp only [Pex]
  have hEM := LeanLab.HelfgottMajor.Feed1127HurwitzEM2.LFunction_EM2_bound_of_hurwitz (q := 17) χ (s := s) (by rw [hsre]; norm_num) (by
    intro h
    have := congrArg Complex.re h
    rw [Complex.one_re, hsre] at this
    norm_num at this) 2
  have hEbound : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤ 9 / 100 := by
    have h := hEM
    have hformula : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤
        ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-s.re) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-s.re - 1)) / (s.re + 1) := by
      simpa [AEM, Finset.sum_range_succ, Finset.range_one] using h
    refine hformula.trans ?_
    rw [hsre]
    have hden : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [hden]
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    have hsum_le : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤ 42 / 10 := by
      have hsplit : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) =
          (∑ aa ∈ Finset.Icc 1 16, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) := by
        have h17c : χ (((16 + 1 : ℕ) : ZMod 17)) = 0 := by simpa using hchi17
        have hf17 : ‖χ (((16 + 1 : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (((16 + 1 : ℕ)) : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) = 0 := by
          rw [h17c]; simp
        rw [Finset.sum_Icc_succ_top (a := 1) (b := 16) (by norm_num : 1 ≤ 16 + 1)]
        rw [hf17, add_zero]
      rw [hsplit]
      refine (Finset.sum_le_sum (fun aa haa => ?_)).trans sum16_bound_N2_cmfu0
      have h1 := DirichletCharacter.norm_le_one χ (((aa : ℕ) : ZMod 17))
      have h2 : (0 : ℝ) ≤ ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by positivity
      calc ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)
          ≤ 1 * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
            exact mul_le_mul_of_nonneg_right h1 h2
        _ = ((2 : ℝ) + (aa : ℝ) / 17) ^ (-((3 : ℝ) / 2)) := by
            rw [one_mul]; congr 1; norm_num
    have hsprod : ‖s‖ * ‖s + 1‖ ≤ 3 / 2 := by
      have him2 : s.im ^ 2 ≤ (69831 / 100000 : ℝ) ^ 2 := by
        have h0 : 0 ≤ s.im := hsim0
        have h1 : s.im ≤ 69831 / 100000 := by
          dsimp [s]
          have hk1 : (k : ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
          nlinarith
        nlinarith [sq_nonneg (s.im - 69831 / 100000), h0, h1]
      have hsq : (‖s‖ * ‖s + 1‖) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hsre, add_zero]
        have hA : (1 / 2 : ℝ) * (1 / 2) + s.im * s.im ≤ (1 / 2 : ℝ) * (1 / 2) + (69831 / 100000 : ℝ) ^ 2 := by
          nlinarith [him2]
        have hB : (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + s.im * s.im ≤ (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + (69831 / 100000 : ℝ) ^ 2 := by
          nlinarith [him2]
        have hB0 : (0 : ℝ) ≤ (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + s.im * s.im := by positivity
        have hmul := mul_le_mul hA hB hB0 (by norm_num)
        nlinarith [hmul]
      nlinarith [norm_nonneg s, norm_nonneg (s + 1), hsq]
    have h17rpow : (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 / 412 := by
      have hsqrt : (412 / 100 : ℝ) ≤ Real.sqrt 17 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hsqpos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
      have hinv : (1 : ℝ) / Real.sqrt 17 ≤ 1 / (412 / 100) := by
        apply one_div_le_one_div_of_le (by norm_num) hsqrt
      have heq : (17 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 17 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      rw [heq]
      norm_num at hinv ⊢
      linarith
    have hpossum : (0 : ℝ) ≤ ∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
      apply Finset.sum_nonneg; intro aa _; positivity
    have hcoef1 : ‖s‖ * ‖s + 1‖ / 12 ≤ (3 / 2) / 12 := by
      apply div_le_div_of_nonneg_right hsprod (by norm_num)
    have hstep1 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((3 / 2) / 12) * (100 / 412) := by
      exact mul_le_mul hcoef1 h17rpow (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hstep2 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤
        ((3 / 2) / 12) * (100 / 412) * (42 / 10) := by
      have hmul := mul_le_mul hstep1 hsum_le hpossum (by positivity)
      simpa [mul_assoc] using hmul
    calc ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((2 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) / (3 / 2)
        ≤ (((3 / 2) / 12) * (100 / 412) * (42 / 10)) / (3 / 2) := by
          apply div_le_div_of_nonneg_right hstep2 (by norm_num)
      _ ≤ 9 / 100 := by norm_num
  have hLfinal : ‖DirichletCharacter.LFunction χ s‖ ≥ (12 / 100 : ℝ) - 9 / 100 := by
    have h := norm_sub_norm_le Aex (DirichletCharacter.LFunction χ s)
    rw [norm_sub_rev] at h
    have hb := hEbound
    rw [hAEM_eq] at hb
    linarith [h, hb, hAex_ge]
  have hgoal : (8 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    linarith [hLfinal]
  exact hgoal
/-- LEAF. Grid upper bound on the second quarter of the grid. For `χ` primitive modulo `17` and
`25 ≤ k < 50`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `25` through `49`. -/
theorem seventeen_grid_upper_second_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum χ hχ
  exact grid_bound_second_quarter_N2_generic_cmfu0 a k ha1 ha2 hk hk' χ hχval
/-- LEAF. Grid upper bound on the third quarter of the grid. For `χ` primitive modulo `17` and
`50 ≤ k < 75`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `50` through `74`. -/
theorem seventeen_grid_upper_third_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 50 ≤ k) (hk' : k < 75) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ :=
  _root_.LeanLab.HelfgottMajor.B1129S3_czh.seventeen_grid_upper_third_quarter_F5994_F6103 χ hχ hq k hk hk'
set_option maxHeartbeats 4000000 in
set_option Elab.async false in
private theorem grid_bound_fourth_quarter_generic_cmfu0 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 75 ≤ k) (hk' : k < 100)
    (χ : DirichletCharacter ℂ 17)
    (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  let T : ℤ := 40431 + 600 * (k : ℤ)
  let s : ℂ := ⟨1 / 2, 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000)⟩
  change 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ s‖
  have hTs : ((T : ℝ) / 100000) = 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000) := by
    dsimp [T]; push_cast; ring
  have hs_eq : s = 1 / 2 + ((T : ℝ) / 100000 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, hTs] <;> ring
  have hTabs : |T| ≤ 100000 := by
    dsimp [T]
    rw [abs_le]
    have hk1 : (75 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hk2 : (k : ℤ) < 100 := by exact_mod_cast hk'
    constructor <;> omega
  let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let powQ : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (14400000000000 + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (184320000000000000000000000 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (2064384000000000000000000000000000000000 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (19818086400000000000000000000000000000000000000000000 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (158544691200000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (1014686023680000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (4870492913664000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (15585577323724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    q0
  let E : ℤ := 24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let powFormula : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let q := powQ L TT
    let a0 : ℤ × ℤ := ((1000000 * q.1) / E, (1000000 * q.2) / E)
    let a2 : ℤ × ℤ := gmul a0 a0
    let a4 : ℤ × ℤ := gmul a2 a2
    let a8 : ℤ × ℤ := gmul a4 a4
    (a8.1 / 1000000000000000000000000000000000000000000, a8.2 / 1000000000000000000000000000000000000000000)
  let coefFormula : ℕ → ℤ → ℤ × ℤ := fun r TT =>
    let r17 : ℤ := 17 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let num_re : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let num_im : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    ((1000000 * num_re) / Dtot, (1000000 * num_im) / Dtot)
  let gmulS : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => ((u.1 * v.1 - u.2 * v.2) / 1000000, (u.1 * v.2 + u.2 * v.1) / 1000000)
  let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
  let logTab : Fin 33 → ℤ := ![0, 693147, 1098612, 1386294, 1609437, 1791759, 1945910, 2079441, 2197224, 2302585, 2397895, 2484906, 2564949, 2639057, 2708050, 2772588, 2833213, 2890371, 2944438, 2995732, 3044522, 3091042, 3135494, 3178053, 3218875, 3258096, 3295836, 3332204, 3367295, 3401197, 3433987, 3465735, 3496507]
  let dlog : Fin 16 → ℕ := ![0, 14, 1, 12, 5, 15, 11, 10, 2, 3, 7, 13, 4, 9, 6, 8]
  let cosT : Fin 16 → ℤ := ![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885]
  let sinT : Fin 16 → ℤ := ![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671]
  let Tk : Fin 25 → ℤ := fun i => 85431 + 600 * (i.val : ℤ)
  let chiPair : Fin 15 → Fin 16 → ℤ × ℤ := fun ai ri =>
    let mm := ((ai.val + 1) * dlog ri) % 16
    (cosT ⟨mm, Nat.mod_lt _ (by norm_num)⟩, sinT ⟨mm, Nat.mod_lt _ (by norm_num)⟩)
  let Tr : Fin 25 → Fin 16 → ℤ × ℤ := fun ki ri =>
    let P1 := powFormula (logTab ⟨ri.val, Nat.lt_trans ri.isLt (by norm_num : 16 < 33)⟩) (Tk ki)
    let P2 := powFormula (logTab ⟨ri.val + 17, Nat.add_lt_add_right ri.isLt 17⟩) (Tk ki)
    let C := coefFormula (ri.val + 1) (Tk ki)
    let W := gmulS C P2
    (P1.1 + W.1, P1.2 + W.2)
  let Afix : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (Tr ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (Tr ki ri)).2)
  let trTab : Fin 25 → Fin 16 → ℤ × ℤ := ![
      ![(874528, 157982), (470409, -220932), (234608, -277508), (92046, -261541), (1106, -224825), (-58805, -182800), (-98801, -140886), (-125352, -101078), (-142488, -64039), (-152824, -29910), (-158130, 1419), (-159653, 30116), (-158289, 56398), (-154689, 80479), (-149344, 102556), (-142631, 122809)], ![(876761, 158645), (471233, -222831), (234225, -279354), (91093, -262856), (-27, -225572), (-59899, -183053), (-99721, -140742), (-126031, -100619), (-142879, -63351), (-152911, -29056), (-157904, 2371), (-159115, 31130), (-157439, 57428), (-153538, 81491), (-147906, 103517), (-140916, 123697)],
      ![(878993, 159291), (472040, -224748), (233828, -281203), (90124, -264170), (-1176, -226310), (-61004, -183298), (-100651, -140579), (-126716, -100151), (-143275, -62654), (-152995, -28195), (-157674, 3333), (-158568, 32143), (-156585, 58458), (-152383, 82495), (-146461, 104471), (-139196, 124570)], ![(881227, 159917), (472843, -226678), (233409, -283064), (89137, -265477), (-2342, -227041), (-62122, -183526), (-101593, -140411), (-127403, -99673), (-143673, -61944), (-153081, -27328), (-157442, 4303), (-158021, 33163), (-155726, 59486), (-151227, 83498), (-145016, 105414), (-137476, 125435)],
      ![(883460, 160525), (473628, -228630), (232969, -284924), (88126, -266783), (-3525, -227763), (-63250, -183743), (-102539, -140226), (-128096, -99178), (-144072, -61224), (-153168, -26450), (-157208, 5281), (-157471, 34186), (-154863, 60513), (-150065, 84495), (-143565, 106352), (-135752, 126286)], ![(885693, 161115), (474406, -230591), (232515, -286797), (87101, -268082), (-4726, -228475), (-64389, -183953), (-103498, -140029), (-128796, -98673), (-144475, -60493), (-153253, -25565), (-156974, 6258), (-156916, 35212), (-153998, 61541), (-148899, 85489), (-142110, 107281), (-134026, 127125)],
      ![(887927, 161683), (475171, -232568), (232039, -288665), (86058, -269382), (-5938, -229180), (-65546, -184147), (-104461, -139818), (-129498, -98154), (-144876, -59749), (-153338, -24669), (-156734, 7245), (-156358, 36237), (-153129, 62566), (-147725, 86477), (-140654, 108202), (-132295, 127953)], ![(890159, 162232), (475923, -234569), (231545, -290547), (84993, -270677), (-7167, -229871), (-66710, -184329), (-105433, -139596), (-130205, -97620), (-145279, -58994), (-153421, -23767), (-156494, 8238), (-155795, 37269), (-152255, 63592), (-146552, 87461), (-139194, 109114), (-130562, 128772)],
      ![(892390, 162765), (476663, -236576), (231034, -292427), (83912, -271967), (-8410, -230558), (-67890, -184499), (-106414, -139357), (-130918, -97076), (-145687, -58230), (-153506, -22853), (-156253, 9237), (-155232, 38300), (-151377, 64614), (-145372, 88440), (-137728, 110023), (-128826, 129576)], ![(894621, 163274), (477390, -238600), (230504, -294316), (82807, -273255), (-9671, -231233), (-69078, -184656), (-107403, -139108), (-131633, -96521), (-146093, -57457), (-153588, -21934), (-156004, 10240), (-154663, 39337), (-150493, 65639), (-144190, 89415), (-136260, 110917), (-127085, 130367)],
      ![(896853, 163767), (478107, -240641), (229951, -296213), (81686, -274538), (-10948, -231900), (-70279, -184803), (-108397, -138845), (-132352, -95953), (-146502, -56668), (-153667, -21006), (-155756, 11248), (-154088, 40374), (-149607, 66659), (-143004, 90387), (-134787, 111803), (-125342, 131147)], ![(899082, 164240), (478801, -242699), (229381, -298108), (80550, -275817), (-12239, -232556), (-71493, -184938), (-109403, -138567), (-133077, -95368), (-146908, -55872), (-153747, -20068), (-155502, 12263), (-153511, 41410), (-148715, 67680), (-141812, 91348), (-133310, 112681), (-123599, 131914)],
      ![(901309, 164693), (479489, -244771), (228795, -300012), (79392, -277090), (-13550, -233201), (-72716, -185058), (-110410, -138278), (-133803, -94774), (-147319, -55063), (-153825, -19121), (-155246, 13283), (-152930, 42451), (-147818, 68696), (-140616, 92306), (-131830, 113551), (-121855, 132670)], ![(903536, 165126), (480164, -246858), (228186, -301919), (78216, -278361), (-14871, -233841), (-73948, -185164), (-111429, -137975), (-134533, -94167), (-147729, -54245), (-153897, -18169), (-154987, 14306), (-152340, 43497), (-146918, 69713), (-139413, 93263), (-130349, 114414), (-120106, 133412)],
      ![(905762, 165540), (480827, -248962), (227558, -303830), (77022, -279631), (-16210, -234468), (-75199, -185260), (-112453, -137657), (-135266, -93545), (-148135, -53415), (-153971, -17206), (-154724, 15336), (-151750, 44540), (-146014, 70728), (-138211, 94210), (-128859, 115264), (-118353, 134140)], ![(907987, 165933), (481472, -251079), (226912, -305747), (75807, -280894), (-17563, -235083), (-76452, -185344), (-113483, -137329), (-136004, -92912), (-148547, -52571), (-154044, -16234), (-154456, 16373), (-151154, 45585), (-145101, 71740), (-137000, 95152), (-127371, 116108), (-116599, 134862)],
      ![(910209, 166306), (482108, -253220), (226244, -307668), (74574, -282150), (-18932, -235689), (-77720, -185412), (-114522, -136984), (-136743, -92267), (-148957, -51722), (-154110, -15256), (-154186, 17412), (-150554, 46633), (-144185, 72750), (-135784, 96088), (-125871, 116939), (-114839, 135564)], ![(912431, 166661), (482722, -255367), (225563, -309593), (73325, -283401), (-20314, -236286), (-78998, -185466), (-115563, -136625), (-137488, -91609), (-149363, -50859), (-154174, -14272), (-153911, 18456), (-149948, 47683), (-143265, 73758), (-134567, 97020), (-124375, 117763), (-113082, 136254)],
      ![(914651, 166995), (483330, -257533), (224855, -311524), (72056, -284648), (-21714, -236874), (-80286, -185510), (-116615, -136252), (-138229, -90939), (-149770, -49984), (-154236, -13274), (-153630, 19509), (-149336, 48732), (-142337, 74764), (-133343, 97945), (-122871, 118577), (-111321, 136931)], ![(916866, 167308), (483924, -259717), (224127, -313457), (70769, -285893), (-23129, -237448), (-81584, -185539), (-117667, -135865), (-138974, -90254), (-150176, -49102), (-154297, -12272), (-153348, 20560), (-148722, 49785), (-141404, 75770), (-132109, 98865), (-121366, 119381), (-109554, 137595)],
      ![(919081, 167602), (484501, -261913), (223385, -315395), (69460, -287130), (-24555, -238011), (-82895, -185556), (-118732, -135469), (-139724, -89556), (-150585, -48207), (-154352, -11261), (-153056, 21622), (-148097, 50835), (-140467, 76770), (-130876, 99779), (-119853, 120177), (-107791, 138245)], ![(921295, 167875), (485065, -264125), (222620, -317335), (68133, -288361), (-25997, -238566), (-84212, -185558), (-119800, -135051), (-140473, -88849), (-150988, -47300), (-154403, -10242), (-152762, 22684), (-147472, 51889), (-139523, 77769), (-129640, 100683), (-118339, 120962), (-106020, 138882)],
      ![(923505, 168130), (485608, -266351), (221831, -319281), (66786, -289587), (-27455, -239108), (-85543, -185545), (-120869, -134627), (-141223, -88124), (-151394, -46386), (-154453, -9218), (-152462, 23753), (-146835, 52944), (-138573, 78766), (-128394, 101583), (-116821, 121734), (-104251, 139506)], ![(925712, 168363), (486144, -268595), (221028, -321231), (65425, -290811), (-28927, -239638), (-86882, -185521), (-121947, -134185), (-141979, -87389), (-151793, -45457), (-154499, -8185), (-152159, 24824), (-146200, 53999), (-137621, 79759), (-127143, 102478), (-115300, 122497), (-102476, 140119)],
      ![(927917, 168576), (486662, -270854), (220201, -323182), (64038, -292026), (-30415, -240159), (-88231, -185483), (-123032, -133728), (-142733, -86640), (-152192, -44519), (-154538, -7140), (-151850, 25902), (-145554, 55055), (-136661, 80748), (-125890, 103364), (-113774, 123251), (-100702, 140713)]
    ]
  let AfixLit : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).2)
  have hlogTabEq : ∀ i : Fin 33, logTab i = ⌊(10 : ℚ) ^ 6 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
        ∑ j ∈ Finset.range 30, (1 - (((i.val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1)))) ^ (j + 1) / (j + 1))⌋ := by
    decide +kernel
  have hlogTabBound : ∀ i : Fin 33,
      |Real.log ((i.val + 1 : ℕ) : ℝ) - (logTab i : ℝ) / 1000000| ≤ 1 / 500000 := by
    intro i
    have h := logFormula_bound_cmfu0 (i.val + 1) (by omega) (by omega)
    have heq := hlogTabEq i
    rw [← heq] at h
    norm_num at h
    simpa using h
  have hlogTab_nn : ∀ i : Fin 33, (0 : ℤ) ≤ logTab i := by decide +kernel
  have hlogTab_le : ∀ i : Fin 33, logTab i ≤ 4000000 := by decide +kernel
  have hPowBound : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hn33 : n ≤ 33) (TT : ℤ) (hTT : |TT| ≤ 100000), ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
        pairC (powFormula (logTab ⟨n - 1, by omega⟩) TT) / 1000000‖ ≤ 1 / 40000 := by
    intro n hn1 hn33 TT hTT
    let L : ℤ := logTab ⟨n - 1, by omega⟩
    exact pow8_enclosure_cmfu0 n hn1 L TT
      (by dsimp only [L]; exact hlogTab_nn ⟨n - 1, by omega⟩)
      (by dsimp only [L]; exact hlogTab_le ⟨n - 1, by omega⟩)
      (by intro hn; subst n; rfl)
      (by dsimp only [L]; simpa [Nat.sub_add_cancel hn1] using hlogTabBound ⟨n - 1, by omega⟩) hTT
  have hpairC_mul (u v : ℤ × ℤ) :
      pairC (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1) = pairC u * pairC v := by
    apply Complex.ext <;> simp [pairC] <;> ring
  have hpairC_re (u : ℤ × ℤ) : (pairC u / 1000000).re = (u.1 : ℝ) / 1000000 := by
    dsimp only [pairC]; simp
  have hpairC_im (u : ℤ × ℤ) : (pairC u / 1000000).im = (u.2 : ℝ) / 1000000 := by
    dsimp only [pairC]; simp
  have hfloor_err0 (u v : ℤ) (M : ℤ) (hM : 0 < M) :
      ‖pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)‖ ≤ 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hre : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).re =
        (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairC]
    have him : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).im =
        (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairC]
    refine (norm_le_abs_re_add_abs_im_cmfu0 _).trans ?_
    rw [hre, him]
    have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
      have hdec := Int.mul_ediv_add_emod x M
      have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
      have hmodlt := Int.emod_lt_of_pos x hM
      have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
        exact_mod_cast hdec
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]; linarith
      rw [hxeq, abs_of_nonneg (by positivity)]
      rw [div_lt_one hMpos]
      exact_mod_cast hmodlt
    have h1 := coord u
    have h2 := coord v
    have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
    have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
    linarith
  have hgmulS_err (u v : ℤ × ℤ) :
      ‖pairC (gmulS u v) / 1000000 - (pairC u / 1000000) * (pairC v / 1000000)‖ ≤ 1 / 500000 := by
    let x : ℤ := u.1 * v.1 - u.2 * v.2
    let y : ℤ := u.1 * v.2 + u.2 * v.1
    have hgS : gmulS u v = (x / 1000000, y / 1000000) := rfl
    have hM1 : (1000000 : ℂ) ≠ 0 := by norm_num
    have hxy : pairC (x, y) = pairC u * pairC v := hpairC_mul u v
    have hprod : (pairC u / 1000000) * (pairC v / 1000000) = pairC (x, y) / ((1000000 : ℂ) ^ 2) := by
      rw [hxy]
      field_simp [hM1] <;> ring
    have hdiff : pairC (x / 1000000, y / 1000000) / 1000000 - pairC (x, y) / ((1000000 : ℂ) ^ 2) =
        -(pairC (x, y) / 1000000 - pairC (x / 1000000, y / 1000000)) / 1000000 := by
      dsimp only [pairC]
      field_simp [hM1] <;> ring
    rw [hgS, hprod, hdiff, norm_div, norm_neg, Complex.norm_ofNat]
    have hfe := hfloor_err0 x y 1000000 (by norm_num)
    linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  have hsim0 : 0 ≤ s.im := by
    have hk75 : (75 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [s]
    nlinarith
  have hsim1 : s.im ≤ 99831 / 100000 := by
    have hk75 : (75 : ℝ) ≤ k := by exact_mod_cast hk
    have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
    dsimp [s]
    nlinarith
  have hsn : ‖s‖ ≤ 112 / 100 := by
    have hsq : ‖s‖ ^ 2 ≤ (112 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hsre]
      have hs2 : s.im * s.im ≤ (99831 / 100000 : ℝ)^2 := by nlinarith [hsim0, hsim1]
      have hnum : (1 / 2 : ℝ) * (1 / 2) + (99831 / 100000 : ℝ)^2 ≤ (112 / 100 : ℝ)^2 := by norm_num
      linarith [hs2, hnum]
    nlinarith [norm_nonneg s, hsq]
  let sT : ℤ → ℂ := fun TT => 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
  have hsT : s = sT T := hs_eq
  have hCoefBound : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr16 : r ≤ 16) (TT : ℤ), ‖(17 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (17 + (r : ℂ))) -
          pairC (coefFormula r TT) / 1000000‖ ≤ 1 / 500000 := by
    intro r hr1 hr16 TT
    let r17 : ℤ := 17 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let nre : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let nim : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    have hsqTT : (0 : ℤ) ≤ TT * TT := mul_self_nonneg TT
    have hdenpos : (0 : ℤ) < den := by dsimp [den]; nlinarith [hsqTT]
    have hr17pos : (0 : ℤ) < r17 := by dsimp [r17]; omega
    have hDpos : (0 : ℤ) < Dtot := by
      dsimp [Dtot]
      positivity
    have hdenC : (den : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hdenR : ((10000000000 + 4 * TT * TT : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (show (0:ℤ) < 10000000000 + 4 * TT * TT from by dsimp [den] at hdenpos; exact hdenpos))
    have hdenRf : (den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hr17R : (17 + (r : ℝ)) ≠ 0 := by
      have h : (0:ℝ) < 17 + (r:ℝ) := by
        have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr1
        linarith
      exact ne_of_gt h
    have hDtotR : (((17 * (10000000000 + 4 * TT * TT) * 24 * (17 + (r : ℤ)) * 100000 : ℤ)) : ℝ) ≠ 0 := by
      have h : (0:ℝ) < ((Dtot : ℤ) : ℝ) := by exact_mod_cast hDpos
      simpa [Dtot, den, r17] using ne_of_gt h
    have hDtotRfold : (Dtot : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
    have hden2 : (((10000000000 + 4 * TT * TT : ℤ) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hdenR
    have hr172 : (17 + (r : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hr17R
    have hDtot2 : ((((17 * (10000000000 + 4 * TT * TT) * 24 * (17 + (r : ℤ)) * 100000 : ℤ)) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotR
    have hDtot2fold : (Dtot : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotRfold
    have hsne : sT TT - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [sT] at this
      norm_num at this
    have hdiv : (1 : ℂ) / (sT TT - 1) = ((-20000000000 : ℂ) + ((-400000 * (TT : ℝ)) : ℂ) * Complex.I) / (den : ℂ) := by
      rw [div_eq_iff hsne]
      apply Complex.ext
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
    have hCex_eq : (17 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (17 + (r : ℂ)))
        = ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) := by
      have hr17C : (17 + (r : ℂ)) ≠ 0 := by
        have hpos : (0 : ℝ) < 17 + (r : ℝ) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          linarith
        have hcast : (17 + (r : ℂ)) = ((17 + (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        exact_mod_cast (ne_of_gt hpos)
      have hC1 : (17 + (r : ℂ)) / (17 * (sT TT - 1)) = ((17 + (r : ℂ)) / 17) * (1 / (sT TT - 1)) := by
        field_simp [hsne] <;> ring
      rw [hC1, hdiv]
      apply Complex.ext
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
    have hcoef_eq : coefFormula r TT = (((1000000 * nre) / Dtot), ((1000000 * nim) / Dtot)) := by
      rfl
    have hrew : ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) - pairC (coefFormula r TT) / 1000000 =
        (pairC (1000000 * nre, 1000000 * nim) / (Dtot : ℂ) - pairC (((1000000 * nre) / Dtot), ((1000000 * nim) / Dtot))) / 1000000 := by
      rw [hcoef_eq]
      apply Complex.ext <;> simp [pairC] <;> field_simp [hDtotR, hDtotRfold, hDtot2, hDtot2fold] <;> ring
    rw [hCex_eq, hrew, norm_div, Complex.norm_ofNat]
    have hfe := hfloor_err0 (1000000 * nre) (1000000 * nim) Dtot hDpos
    linarith
  have htrigInt : ∀ mm : Fin 16,
      |Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000| ≤ 1 / 50000 ∧
      |Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000| ≤ 1 / 50000 := by
    intro mm
    have h := trig_table_bound_cmfu0 mm
    have hcoseq : (((![1000000, 923879, 707105, 382680, -4, -382688, -707111, -923882, -1000000, -923877, -707101, -382675, 11, 382694, 707115, 923885] : Fin 16 → ℤ) mm : ℝ) / 1000000) = (cosT mm : ℝ) / 1000000 := by
      fin_cases mm <;> norm_num [cosT]
    have hsineq : (((![0, 382684, 707108, 923880, 999999, 923877, 707102, 382677, -8, -382692, -707114, -923884, -1000000, -923875, -707098, -382671] : Fin 16 → ℤ) mm : ℝ) / 1000000) = (sinT mm : ℝ) / 1000000 := by
      fin_cases mm <;> norm_num [sinT]
    simpa [hcoseq, hsineq] using h
  have hexp16 : ∀ e : ℕ, Complex.exp (2 * Real.pi * I * (e : ℂ) / 16) =
      Complex.exp (2 * Real.pi * I * ((e % 16 : ℕ) : ℂ) / 16) := by
    intro e
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((e / 16 : ℕ) : ℤ), ?_⟩
    have hdecomp : (e : ℂ) = ((e % 16 : ℕ) : ℂ) + 16 * ((e / 16 : ℕ) : ℂ) := by
      have h : e = e % 16 + 16 * (e / 16) := by
        have := Nat.div_add_mod e 16
        omega
      exact_mod_cast h
    have hcastn : (((e / 16 : ℕ) : ℤ) : ℂ) = ((e / 16 : ℕ) : ℂ) := by norm_cast
    rw [hcastn, hdecomp]
    push_cast
    ring
  have hind : ∀ ri : Fin 16, (3 : ZMod 17) ^ (dlog ri) = ((ri.val + 1 : ℕ) : ZMod 17) := by decide
  have hchi_exp : ∀ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) =
        Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) := by
    intro ri
    rw [← hind ri, map_pow, hχval]
    rw [show (Complex.exp (2 * Real.pi * I * (a : ℂ) / 16)) ^ (dlog ri) =
        Complex.exp (2 * Real.pi * I * ((a * dlog ri : ℕ) : ℂ) / 16) by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring]
    exact hexp16 (a * dlog ri)
  let aIdx : Fin 15 := ⟨a - 1, by omega⟩
  let kIdx : Fin 25 := ⟨k - 75, by omega⟩
  have haIdx : aIdx.val + 1 = a := by dsimp [aIdx]; omega
  have hkIdx : kIdx.val = k - 75 := rfl
  have hTk : Tk kIdx = T := by
    dsimp [Tk, T]
    rw [hkIdx]
    have hcast : ((k - 75 : ℕ) : ℤ) = (k : ℤ) - 75 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [hcast]
    ring
  have hTkabs : |Tk kIdx| ≤ 100000 := by rw [hTk]; exact hTabs
  have hchi_bound : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
    intro ri
    let mm : Fin 16 := ⟨(a * dlog ri) % 16, Nat.mod_lt _ (by norm_num)⟩
    have hpair : pairC (chiPair aIdx ri) / 1000000 =
        (((cosT mm : ℤ) : ℝ) / 1000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000 : ℂ)) * Complex.I := by
      dsimp only [chiPair, mm]
      rw [haIdx]
      simp only [pairC]
      push_cast
      ring
    have htrig_mm := htrigInt mm
    rw [hchi_exp ri, hpair]
    have hexp_trig : Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) =
        (Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I := by
      have harg : 2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16 =
          (((Real.pi * (mm.val : ℝ) / 8 : ℝ) : ℂ)) * Complex.I := by
        dsimp [mm]
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I]
    rw [hexp_trig]
    have hsub : ((Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I) -
        ((((cosT mm : ℤ) : ℝ) / 1000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000 : ℂ)) * Complex.I) =
        ((Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000 : ℝ) : ℂ) +
          ((Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub]
    have hnorm := norm_ofReal_add_ofReal_mul_I_le_cmfu0
      (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000)
      (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000)
    refine hnorm.trans ?_
    have h1 := htrig_mm.1
    have h2 := htrig_mm.2
    have a1 := abs_nonneg (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000)
    have a2 := abs_nonneg (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000)
    linarith
  let Pex : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  let Cex : ℕ → ℂ := fun r => (17 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (17 + (r : ℂ)))
  let Aex : ℂ := ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
    (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18))
  let Aini : ℂ := pairC (Afix aIdx kIdx) / 1000000
  have hPnorm : ∀ n : ℕ, 1 ≤ n → ‖Pex n‖ ≤ 1 := by
    intro n hn
    dsimp only [Pex]
    rw [Complex.norm_natCast_cpow_of_pos (n := n) (by omega) (-s)]
    have hre : (-s).re = -1 / 2 := by rw [Complex.neg_re, hsre]; norm_num
    rw [hre]
    have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hr := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    simpa using hr
  have hCnorm : ∀ r : ℕ, 1 ≤ r → r ≤ 16 → ‖Cex r‖ ≤ 5 := by
    intro r hr1 hr16
    dsimp only [Cex]
    have hs1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have hsq : ‖s - 1‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre]; ring
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg s.im]
      nlinarith [norm_nonneg (s - 1)]
    have h17r_le : ‖(17 + (r : ℂ))‖ ≤ 33 := by
      rw [show (17 + (r : ℂ)) = ((17 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 17 + r ≤ 33)
    have h17r_ge : (18 : ℝ) ≤ ‖(17 + (r : ℂ))‖ := by
      rw [show (17 + (r : ℂ)) = ((17 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 18 ≤ 17 + r)
    have hn17 : ‖(17 : ℂ)‖ = 17 := by simp
    have hterm1 : ‖(17 + (r : ℂ)) / (17 * (s - 1))‖ ≤ 66 / 17 := by
      rw [norm_div]
      have hden_eq : ‖17 * (s - 1)‖ = 17 * ‖s - 1‖ := by
        rw [norm_mul, hn17]
      rw [hden_eq]
      have hden : 17 * ‖s - 1‖ ≥ 17 / 2 := by nlinarith
      calc ‖(17 + (r : ℂ))‖ / (17 * ‖s - 1‖)
          ≤ 33 / (17 / 2) := by
            apply div_le_div₀ (by norm_num) h17r_le (by positivity) hden
        _ = 66 / 17 := by norm_num
    have hterm2 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
    have hterm3 : ‖17 * s / (12 * (17 + (r : ℂ)))‖ ≤ 17 * (112 / 100) / 216 := by
      rw [norm_div]
      have hnum : ‖17 * s‖ = 17 * ‖s‖ := by rw [norm_mul, hn17]
      have hden : ‖12 * (17 + (r : ℂ))‖ = 12 * ‖17 + (r : ℂ)‖ := by
        have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
        rw [norm_mul, h12]
      rw [hnum, hden]
      have hdenpos : (0 : ℝ) < 12 * ‖17 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      have hdenge : (216 : ℝ) ≤ 12 * ‖17 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      calc 17 * ‖s‖ / (12 * ‖(17 + (r : ℂ))‖)
          ≤ 17 * (112 / 100) / 216 := by
            apply div_le_div₀ (by positivity) (by nlinarith [hsn]) (by norm_num : (0:ℝ) < 216) hdenge
        _ = 17 * (112 / 100) / 216 := by norm_num
    have htri := norm_add_le (((17 + (r : ℂ)) / (17 * (s - 1))) + 1 / 2) (17 * s / (12 * (17 + (r : ℂ))))
    have htri2 := norm_add_le ((17 + (r : ℂ)) / (17 * (s - 1))) (1 / 2)
    have hhalf : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    have : ‖(17 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (17 + (r : ℂ)))‖ ≤ 66 / 17 + 1 / 2 + 17 * (112 / 100) / 216 := by
      have h1 : ‖(17 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2‖ ≤ 66 / 17 + 1 / 2 := by
        have := htri2; rw [hhalf] at this; linarith [hterm1]
      linarith [htri, h1, hterm3]
    have hnum : 66 / 17 + 1 / 2 + 17 * (112 / 100) / 216 ≤ 5 := by norm_num
    linarith
  have hPbound : ∀ (i : Fin 33), ‖Pex (i.val + 1) - pairC (powFormula (logTab i) (Tk kIdx)) / 1000000‖ ≤ 1 / 40000 := by
    intro i
    have h := hPowBound (i.val + 1) (by omega) (by omega) (Tk kIdx) hTkabs
    have hs : s = 1 / 2 + ((Tk kIdx : ℝ) / 100000 : ℂ) * Complex.I := by
      rw [hsT, hTk]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin 33) = i := by
      apply Fin.ext; simp
    rw [hidx] at h
    simpa [Pex, hs] using h
  have hCbound : ∀ r : ℕ, 1 ≤ r → r ≤ 16 →
      ‖Cex r - pairC (coefFormula r (Tk kIdx)) / 1000000‖ ≤ 1 / 500000 := by
    intro r hr1 hr16
    have h := hCoefBound r hr1 hr16 (Tk kIdx)
    simpa [Cex, hsT, hTk] using h
  have hchiB : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
    intro ri
    simpa [aIdx] using hchi_bound ri
  have hterm : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤ 1 / 1900 := by
    intro ri
    let r : ℕ := ri.val + 1
    let i1 : Fin 33 := ⟨ri.val, by omega⟩
    let i2 : Fin 33 := ⟨ri.val + 17, by omega⟩
    let P1int : ℤ × ℤ := powFormula (logTab i1) (Tk kIdx)
    let P2int : ℤ × ℤ := powFormula (logTab i2) (Tk kIdx)
    let Cint : ℤ × ℤ := coefFormula r (Tk kIdx)
    let Q1 : ℂ := pairC P1int / 1000000
    let Q2 : ℂ := pairC P2int / 1000000
    let Cq : ℂ := pairC Cint / 1000000
    let Tapp : ℂ := pairC (Tr kIdx ri) / 1000000
    let Tex : ℂ := Pex r + Cex r * Pex (r + 17)
    let chiQ : ℂ := pairC (chiPair aIdx ri) / 1000000
    change ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤ 1 / 1900
    have hTrdef : Tr kIdx ri = (P1int.1 + (gmulS Cint P2int).1, P1int.2 + (gmulS Cint P2int).2) := rfl
    have hP1 : ‖Pex r - Q1‖ ≤ 1 / 40000 := by
      have hr1 : r = i1.val + 1 := rfl
      rw [hr1, show Q1 = pairC (powFormula (logTab i1) (Tk kIdx)) / 1000000 from rfl]
      exact hPbound i1
    have hP2 : ‖Pex (r + 17) - Q2‖ ≤ 1 / 40000 := by
      have hr2 : r + 17 = i2.val + 1 := rfl
      rw [hr2, show Q2 = pairC (powFormula (logTab i2) (Tk kIdx)) / 1000000 from rfl]
      exact hPbound i2
    have hCq : ‖Cex r - Cq‖ ≤ 1 / 500000 := by
      have hcq : Cq = pairC (coefFormula r (Tk kIdx)) / 1000000 := rfl
      rw [hcq]
      exact hCbound r (by simp only [r]; omega) (by simp only [r]; omega)
    have hPex_r_norm : ‖Pex r‖ ≤ 1 := by dsimp [Pex, r]; exact hPnorm (ri.val + 1) (by omega)
    have hPex_r17_norm : ‖Pex (r + 17)‖ ≤ 1 := by dsimp [Pex, r]; exact hPnorm (ri.val + 18) (by omega)
    have hCex_norm : ‖Cex r‖ ≤ 5 := by dsimp [Cex, r]; exact hCnorm (ri.val + 1) (by omega) (by omega)
    have hQ2norm : ‖Q2‖ ≤ 1 + 1 / 40000 := by
      have h := norm_add_le (Pex (r + 17)) (Q2 - Pex (r + 17))
      have heq : Pex (r + 17) + (Q2 - Pex (r + 17)) = Q2 := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hP2, hPex_r17_norm]
    have hCqnorm : ‖Cq‖ ≤ 5 + 1 / 500000 := by
      have h := norm_add_le (Cex r) (Cq - Cex r)
      have heq : Cex r + (Cq - Cex r) = Cq := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hCq, hCex_norm]
    have hTex_norm : ‖Tex‖ ≤ 6 := by
      dsimp [Tex]
      have h := norm_add_le (Pex r) (Cex r * Pex (r + 17))
      have hmul : ‖Cex r * Pex (r + 17)‖ ≤ 5 * 1 := by
        rw [norm_mul]; exact mul_le_mul hCex_norm hPex_r17_norm (norm_nonneg _) (by norm_num)
      linarith [h, hmul, hPex_r_norm]
    have hTex_mid : ‖Tex - (Q1 + Cq * Q2)‖ ≤ 1 / 6000 := by
      dsimp [Tex]
      have hsplit : Pex r + Cex r * Pex (r + 17) - (Q1 + Cq * Q2) =
          (Pex r - Q1) + Cex r * (Pex (r + 17) - Q2) + (Cex r - Cq) * Q2 := by ring
      rw [hsplit]
      have h1 : ‖(Pex r - Q1) + Cex r * (Pex (r + 17) - Q2) + (Cex r - Cq) * Q2‖ ≤
          ‖Pex r - Q1‖ + ‖Cex r * (Pex (r + 17) - Q2)‖ + ‖(Cex r - Cq) * Q2‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖Cex r * (Pex (r + 17) - Q2)‖ ≤ 5 * (1 / 40000) := by
        rw [norm_mul]; exact mul_le_mul hCex_norm hP2 (norm_nonneg _) (by norm_num)
      have h3 : ‖(Cex r - Cq) * Q2‖ ≤ (1 / 500000) * (1 + 1 / 40000) := by
        rw [norm_mul]; exact mul_le_mul hCq hQ2norm (norm_nonneg _) (by norm_num)
      have h4 : ‖Pex r - Q1‖ ≤ 1 / 40000 := hP1
      linarith [h1, h2, h3, h4]
    have hTapp_mid : ‖Tapp - (Q1 + Cq * Q2)‖ ≤ 1 / 500000 + 1 / 500000 := by
      have hTr : Tapp = Q1 + pairC (gmulS Cint P2int) / 1000000 := by
        dsimp [Tapp, Q1, P1int, Cint]
        rw [hTrdef]
        simp [pairC, P1int, P2int, Cint]
        ring
      rw [hTr]
      have heq2 : Q1 + pairC (gmulS Cint P2int) / 1000000 - (Q1 + Cq * Q2) =
          pairC (gmulS Cint P2int) / 1000000 - (pairC Cint / 1000000) * (pairC P2int / 1000000) := by
        dsimp only [Cq, Q2]; ring
      rw [heq2]
      linarith [hgmulS_err Cint P2int]
    have hTex_Tapp : ‖Tex - Tapp‖ ≤ 1 / 5000 := by
      have h := norm_sub_le_norm_sub_add_norm_sub (Tex) (Q1 + Cq * Q2) (Tapp)
      rw [norm_sub_rev (Q1 + Cq * Q2) Tapp] at h
      linarith [h, hTex_mid, hTapp_mid]
    have hTapp_norm : ‖Tapp‖ ≤ 7 := by
      have h := norm_add_le Tex (Tapp - Tex)
      have heq : Tex + (Tapp - Tex) = Tapp := by ring
      rw [heq, norm_sub_rev] at h
      linarith [hTex_norm, hTex_Tapp]
    have hchiQ_norm : ‖chiQ‖ ≤ 1 + 1 / 20000 := by
      have hchi_ex : ‖χ (((ri.val + 1 : ℕ) : ZMod 17))‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have h := norm_add_le (χ (((ri.val + 1 : ℕ) : ZMod 17))) (chiQ - χ (((ri.val + 1 : ℕ) : ZMod 17)))
      have heq : χ (((ri.val + 1 : ℕ) : ZMod 17)) + (chiQ - χ (((ri.val + 1 : ℕ) : ZMod 17))) = chiQ := by ring
      rw [heq, norm_sub_rev] at h
      have hb : ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ‖ ≤ 1 / 20000 := hchiB ri
      linarith [h, hchi_ex, hb]
    have hχex_norm : ‖χ (((ri.val + 1 : ℕ) : ZMod 17))‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have houter : ‖pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 - chiQ * Tapp‖ ≤ 1 / 500000 := by
      have h := hgmulS_err (chiPair aIdx ri) (Tr kIdx ri)
      dsimp only [chiQ, Tapp]
      simpa using h
    have hsplit : χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex -
        pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 =
        (χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp) +
          (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000) := by ring
    rw [hsplit]
    have ht1 : ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex‖ ≤ (1 / 20000) * 6 := by
      rw [norm_mul]
      exact mul_le_mul (hchiB ri) hTex_norm (norm_nonneg _) (by norm_num)
    have ht2 : ‖chiQ * (Tex - Tapp)‖ ≤ (1 + 1 / 20000) * (1 / 5000) := by
      rw [norm_mul]
      exact mul_le_mul hchiQ_norm hTex_Tapp (norm_nonneg _) (by norm_num)
    have ht3 : ‖chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ ≤ 1 / 500000 := by
      rw [norm_sub_rev]; exact houter
    have htri := norm_add_le
      ((χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp))
      (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)
    have htri2 := norm_add_le
      ((χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex)
      (chiQ * (Tex - Tapp))
    have hsum : ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp) +
        (chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)‖ ≤
        ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex‖ + ‖chiQ * (Tex - Tapp)‖ +
          ‖chiQ * Tapp - pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ := by
      exact htri.trans (add_le_add htri2 le_rfl)
    linarith [hsum, ht1, ht2, ht3]
  have hAapprox : ‖Aex - Aini‖ ≤ 1 / 100 := by
    have hfin : Aex = ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) := rfl
    have hAeq : Aini = ∑ ri : Fin 16, pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000 := by
      have hre : Aini.re = ∑ ri : Fin 16, ((gmulS (chiPair aIdx ri) (Tr kIdx ri)).1 : ℝ) / 1000000 := by
        dsimp only [Aini, Afix, pairC, aIdx, kIdx]
        simp [Complex.re_sum, Finset.sum_div]
      have him : Aini.im = ∑ ri : Fin 16, ((gmulS (chiPair aIdx ri) (Tr kIdx ri)).2 : ℝ) / 1000000 := by
        dsimp only [Aini, Afix, pairC, aIdx, kIdx]
        simp [Complex.im_sum, Finset.sum_div]
      apply Complex.ext
      · rw [hre]
        simp [Complex.re_sum, pairC]
      · rw [him]
        simp [Complex.im_sum, pairC]
    rw [hfin, hAeq, ← Finset.sum_sub_distrib]
    calc ‖∑ ri : Fin 16, (χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) -
            pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000)‖
        ≤ ∑ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) -
            pairC (gmulS (chiPair aIdx ri) (Tr kIdx ri)) / 1000000‖ := norm_sum_le _ _
      _ ≤ ∑ _ri : Fin 16, (1 / 1900 : ℝ) := Finset.sum_le_sum (fun ri _ => hterm ri)
      _ = 16 * (1 / 1900 : ℝ) := by simp
      _ ≤ 1 / 100 := by norm_num
  have hTrEq : ∀ ki : Fin 25, ∀ ri : Fin 16, Tr ki ri = trTab ki ri := by
    decide +kernel
  have hAfix_eq : ∀ ai : Fin 15, ∀ ki : Fin 25, Afix ai ki = AfixLit ai ki := by
    intro ai ki
    apply Prod.ext
    · simp only [Afix, AfixLit]
      apply Finset.sum_congr rfl
      intro ri _
      rw [hTrEq ki ri]
    · simp only [Afix, AfixLit]
      apply Finset.sum_congr rfl
      intro ri _
      rw [hTrEq ki ri]
  have hcheck : ∀ ai : Fin 15, ∀ ki : Fin 25, 330000 ^ 2 ≤ (AfixLit ai ki).1 ^ 2 + (AfixLit ai ki).2 ^ 2 := by
    decide +kernel
  have hAfix_ge : (33 / 100 : ℝ) ≤ ‖Aini‖ := by
    have hsqQ := hcheck aIdx kIdx
    have hAfix_val : Afix aIdx kIdx = AfixLit aIdx kIdx := hAfix_eq aIdx kIdx
    have hsqR : ((33 / 100 : ℝ) ^ 2) ≤ ‖Aini‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hAiniRe : Aini.re = ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_re (Afix aIdx kIdx), hAfix_val]
      have hAiniIm : Aini.im = ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_im (Afix aIdx kIdx), hAfix_val]
      rw [hAiniRe, hAiniIm]
      have hQ : ((330000:ℤ)^2 : ℝ) ≤ (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) := by
        exact_mod_cast hsqQ
      have hQ2 : (330000:ℝ)^2 ≤ ((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2 := by
        simpa using hQ
      have hdiv : ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).1 : ℝ) / 1000000) +
          ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).2 : ℝ) / 1000000) =
          (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) / (1000000:ℝ)^2 := by ring
      rw [hdiv]
      have hden : (0:ℝ) < (1000000:ℝ)^2 := by norm_num
      rw [le_div_iff₀ hden]
      have hsq24 : (33 / 100 : ℝ)^2 * (1000000:ℝ)^2 = (330000:ℝ)^2 := by norm_num
      linarith [hQ2, hsq24]
    have hpos : (0 : ℝ) ≤ ‖Aini‖ := norm_nonneg _
    have h := Real.le_sqrt_of_sq_le hsqR
    rw [Real.sqrt_sq hpos] at h
    linarith [h]
  have hAex_ge : (32 / 100 : ℝ) ≤ ‖Aex‖ := by
    have h := norm_sub_norm_le Aini Aex
    rw [norm_sub_rev] at h
    linarith [h, hAfix_ge, hAapprox]
  let AEM : ℂ := (17 : ℂ) ^ (-s) * ∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((1 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (1 + (aa : ℂ) / 17) ^ (-s - 1) / 12))
  have hAEM_eq : AEM = Aex := by
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    have hsum17 : (∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((1 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (1 + (aa : ℂ) / 17) ^ (-s - 1) / 12))) =
        ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12)) := by
      rw [sum_Icc1_eq_sum_range_gen_cmfu0 (f := fun aa : ℕ => χ (((aa : ℕ) : ZMod 17)) *
        ((((aa : ℂ) / 17) ^ (-s)) + ((1 + (aa : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((1 + (aa : ℂ) / 17) ^ (-s) / 2) + (s * (1 + (aa : ℂ) / 17) ^ (-s - 1) / 12))) 17]
      rw [Finset.sum_range_succ]
      have hlast : χ ((((16 + 1 : ℕ)) : ZMod 17)) *
          (((((16 + 1 : ℕ)) : ℂ) / 17) ^ (-s) + ((1 + ((((16 + 1 : ℕ)) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
            ((1 + ((((16 + 1 : ℕ)) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + ((((16 + 1 : ℕ)) : ℂ) / 17)) ^ (-s - 1) / 12)) = 0 := by
        have h17eq : (((16 + 1 : ℕ)) : ZMod 17) = 0 := by simpa using (ZMod.natCast_self 17)
        rw [h17eq]
        haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
        rw [MulChar.map_zero]
        ring
      rw [hlast, add_zero]
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => χ (((j + 1 : ℕ) : ZMod 17)) *
        (((((j + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((1 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + (((j + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) 16]
    have hterm_eq : ∀ r : ℕ, 1 ≤ r → r ≤ 16 →
        (17 : ℂ)^(-s) * ((((r : ℂ) / 17) ^ (-s)) + ((1 + (r : ℂ) / 17) ^ (1 - s) / (s - 1)) +
          ((1 + (r : ℂ) / 17) ^ (-s) / 2) + (s * (1 + (r : ℂ) / 17) ^ (-s - 1) / 12)) =
        (r : ℂ) ^ (-s) + Cex r * (((r + 17 : ℕ) : ℂ) ^ (-s)) := by
      intro r hr1 hr16
      have hrpos : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr1
      have h17pos : (0:ℝ) < 17 := by norm_num
      have hr17pos : (0:ℝ) < ((r+17:ℕ):ℝ) := by positivity
      have h17C : (17:ℂ) ≠ 0 := by norm_num
      have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hrpos)
      have hR17C : (((r+17:ℕ):ℂ) ≠ 0) := by exact_mod_cast (ne_of_gt hr17pos)
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        rw [Complex.sub_re, Complex.one_re, hsre] at hre
        norm_num at hre
      have hbase : (1 + (r:ℂ)/17) = (((r+17:ℕ):ℂ)/17) := by push_cast; field_simp; ring
      have h17nz : (17:ℂ)^(-s) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]; exact Or.inl h17C
      have h1 : (17:ℂ)^(-s) * (((r:ℂ)/17)^(-s)) = (r:ℂ)^(-s) := by
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := (r:ℝ)) (b := (17:ℝ)) hrpos.le h17pos.le (-s)
        have hdiv' : ((r:ℂ)/17)^(-s) = (r:ℂ)^(-s)/(17:ℂ)^(-s) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h2 : (17:ℂ)^(-s) * (((1 + (r:ℂ)/17)^(1-s))/(s-1)) =
          (((r+17:ℕ):ℂ)/(17*(s-1))) * (((r+17:ℕ):ℂ)^(-s)) := by
        rw [hbase]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+17:ℕ):ℝ)) (b := (17:ℝ)) hr17pos.le h17pos.le (1-s)
        have hdiv' : ((((r+17:ℕ):ℂ)/17)^(1-s)) = (((r+17:ℕ):ℂ)^(1-s))/(17:ℂ)^(1-s) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r+17:ℕ):ℂ))^(1-s) = (((r+17:ℕ):ℂ)) * (((r+17:ℕ):ℂ)^(-s)) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hR17C, Complex.cpow_one]
        have h17split : (17:ℂ)^(1-s) = 17 * (17:ℂ)^(-s) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hs1] <;> ring
      have h3 : (17:ℂ)^(-s) * (((1 + (r:ℂ)/17)^(-s))/2) = (((r+17:ℕ):ℂ)^(-s))/2 := by
        rw [hbase]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+17:ℕ):ℝ)) (b := (17:ℝ)) hr17pos.le h17pos.le (-s)
        have hdiv' : ((((r+17:ℕ):ℂ)/17)^(-s)) = (((r+17:ℕ):ℂ)^(-s))/(17:ℂ)^(-s) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h4 : (17:ℂ)^(-s) * (s * (1 + (r:ℂ)/17)^(-s-1) / 12) =
          17 * s * ((r+17:ℕ):ℂ)^(-s) / (12 * ((r+17:ℕ):ℂ)) := by
        rw [hbase]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r+17:ℕ):ℝ)) (b := (17:ℝ)) hr17pos.le h17pos.le (-s-1)
        have hdiv' : ((((r+17:ℕ):ℂ)/17)^(-s-1)) = (((r+17:ℕ):ℂ)^(-s-1))/(17:ℂ)^(-s-1) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r+17:ℕ):ℂ))^(-s-1) = (((r+17:ℕ):ℂ)^(-s)) / (((r+17:ℕ):ℂ)) := by
          rw [show (-s-1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 hR17C, Complex.cpow_one]
        have h17split : (17:ℂ)^(-s-1) = (17:ℂ)^(-s) / 17 := by
          rw [show (-s-1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hR17C] <;> ring
      calc (17:ℂ)^(-s) * ((((r:ℂ)/17)^(-s)) + ((1+(r:ℂ)/17)^(1-s)/(s-1)) + ((1+(r:ℂ)/17)^(-s)/2) + (s*(1+(r:ℂ)/17)^(-s-1)/12))
          = (17:ℂ)^(-s)*(((r:ℂ)/17)^(-s)) + (17:ℂ)^(-s)*(((1+(r:ℂ)/17)^(1-s))/(s-1)) + (17:ℂ)^(-s)*(((1+(r:ℂ)/17)^(-s))/2) + (17:ℂ)^(-s)*(s*(1+(r:ℂ)/17)^(-s-1)/12) := by ring
        _ = (r:ℂ)^(-s) + (((r+17:ℕ):ℂ)/(17*(s-1))) * (((r+17:ℕ):ℂ)^(-s)) + (((r+17:ℕ):ℂ)^(-s))/2 + 17*s*(((r+17:ℕ):ℂ)^(-s))/(12*((r+17:ℕ):ℂ)) := by rw [h1,h2,h3,h4]
        _ = (r:ℂ)^(-s) + Cex r * (((r+17:ℕ):ℂ)^(-s)) := by
          dsimp only [Cex]
          have hRcast : (17 + (r : ℂ)) = ((r + 17 : ℕ) : ℂ) := by push_cast; ring
          rw [hRcast]
          field_simp [hs1, hR17C] <;> ring
    dsimp only [AEM, Aex]
    rw [hsum17, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ri _
    rw [show (17 : ℂ) ^ (-s) * (χ (((ri.val + 1 : ℕ) : ZMod 17)) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) =
        χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((17 : ℂ) ^ (-s) *
        (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
          ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12))) by ring]
    have h := hterm_eq (ri.val + 1) (by omega) (by omega)
    calc χ (((ri.val + 1 : ℕ) : ZMod 17)) *
          ((17 : ℂ) ^ (-s) * (((((ri.val + 1 : ℕ) : ℂ) / 17) ^ (-s)) + ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (1 - s) / (s - 1)) +
            ((1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s) / 2) + (s * (1 + (((ri.val + 1 : ℕ) : ℂ) / 17)) ^ (-s - 1) / 12)))
        = χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((ri.val + 1 : ℕ) : ℂ) ^ (-s) +
            χ (((ri.val + 1 : ℕ) : ZMod 17)) * Cex (ri.val + 1) * (((ri.val + 1 + 17 : ℕ) : ℂ) ^ (-s)) := by
          rw [h]; ring
      _ = χ (((ri.val + 1 : ℕ) : ZMod 17)) *
            ((ri.val + 1 : ℕ) : ℂ) ^ (-s) + χ (((ri.val + 1 : ℕ) : ZMod 17)) * Cex (ri.val + 1) *
            ((ri.val + 18 : ℕ) : ℂ) ^ (-s) := by
          have : ri.val + 1 + 17 = ri.val + 18 := by omega
          rw [this]
      _ = χ (((ri.val + 1 : ℕ) : ZMod 17)) * (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) := by
          dsimp only [Pex]; ring
  have hEM := LeanLab.HelfgottMajor.Feed1127HurwitzEM2.LFunction_EM2_bound_of_hurwitz (q := 17) χ (s := s) (by rw [hsre]; norm_num) (by
    intro h
    have := congrArg Complex.re h
    rw [Complex.one_re, hsre] at this
    norm_num at this) 1
  have hEbound : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤ 264 / 1000 := by
    have h := hEM
    have hformula : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤
        ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-s.re) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-s.re - 1)) / (s.re + 1) := by
      simpa [AEM, Finset.sum_range_one, Finset.range_one] using h
    refine hformula.trans ?_
    rw [hsre]
    have hden : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [hden]
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    have hsum_le : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤ 93 / 10 := by
      have hsplit : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) =
          (∑ aa ∈ Finset.Icc 1 16, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) := by
        have h17c : χ (((16 + 1 : ℕ) : ZMod 17)) = 0 := by simpa using hchi17
        have hf17 : ‖χ (((16 + 1 : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (((16 + 1 : ℕ)) : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) = 0 := by
          rw [h17c]; simp
        rw [Finset.sum_Icc_succ_top (a := 1) (b := 16) (by norm_num : 1 ≤ 16 + 1)]
        rw [hf17, add_zero]
      rw [hsplit]
      refine (Finset.sum_le_sum (fun aa haa => ?_)).trans sum16_bound_cmfu0
      have h1 := DirichletCharacter.norm_le_one χ (((aa : ℕ) : ZMod 17))
      have h2 : (0 : ℝ) ≤ ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by positivity
      calc ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)
          ≤ 1 * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
            exact mul_le_mul_of_nonneg_right h1 h2
        _ = ((1 : ℝ) + (aa : ℝ) / 17) ^ (-((3 : ℝ) / 2)) := by
            rw [one_mul]; congr 1; norm_num
    have hsprod : ‖s‖ * ‖s + 1‖ ≤ 21 / 10 := by
      have him2 : s.im ^ 2 ≤ (99831 / 100000 : ℝ) ^ 2 := by
        have h0 : 0 ≤ s.im := hsim0
        have h1 : s.im ≤ 99831 / 100000 := by
          dsimp [s]
          have hk1 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
          nlinarith
        nlinarith [sq_nonneg (s.im - 99831 / 100000), h0, h1]
      have hsq : (‖s‖ * ‖s + 1‖) ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hsre, add_zero]
        have hA : (1 / 2 : ℝ) * (1 / 2) + s.im * s.im ≤ (1 / 2 : ℝ) * (1 / 2) + (99831 / 100000 : ℝ) ^ 2 := by
          nlinarith [him2]
        have hB : (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + s.im * s.im ≤ (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + (99831 / 100000 : ℝ) ^ 2 := by
          nlinarith [him2]
        have hB0 : (0 : ℝ) ≤ (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + s.im * s.im := by positivity
        have hmul := mul_le_mul hA hB hB0 (by norm_num)
        nlinarith [hmul]
      nlinarith [norm_nonneg s, norm_nonneg (s + 1), hsq]
    have h17rpow : (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 / 412 := by
      have hsqrt : (412 / 100 : ℝ) ≤ Real.sqrt 17 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hsqpos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
      have hinv : (1 : ℝ) / Real.sqrt 17 ≤ 1 / (412 / 100) := by
        apply one_div_le_one_div_of_le (by norm_num) hsqrt
      have heq : (17 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 17 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      rw [heq]
      norm_num at hinv ⊢
      linarith
    have hpossum : (0 : ℝ) ≤ ∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
      apply Finset.sum_nonneg; intro aa _; positivity
    have hcoef1 : ‖s‖ * ‖s + 1‖ / 12 ≤ (21 / 10) / 12 := by
      apply div_le_div_of_nonneg_right hsprod (by norm_num)
    have hstep1 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((21 / 10) / 12) * (100 / 412) := by
      exact mul_le_mul hcoef1 h17rpow (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hstep2 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤
        ((21 / 10) / 12) * (100 / 412) * (93 / 10) := by
      have hmul := mul_le_mul hstep1 hsum_le hpossum (by positivity)
      simpa [mul_assoc] using hmul
    calc ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) / (3 / 2)
        ≤ (((21 / 10) / 12) * (100 / 412) * (93 / 10)) / (3 / 2) := by
          apply div_le_div_of_nonneg_right hstep2 (by norm_num)
      _ ≤ 264 / 1000 := by norm_num
  have hLfinal : ‖DirichletCharacter.LFunction χ s‖ ≥ (32 / 100 : ℝ) - 264 / 1000 := by
    have h := norm_sub_norm_le Aex (DirichletCharacter.LFunction χ s)
    rw [norm_sub_rev] at h
    have hb := hEbound
    rw [hAEM_eq] at hb
    linarith [h, hb, hAex_ge]
  have hgoal : (8 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    linarith [hLfinal]
  exact hgoal
/-- LEAF. Grid upper bound on the fourth quarter of the grid. For `χ` primitive modulo `17` and
`75 ≤ k < 100`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `75` through `99`. -/
theorem seventeen_grid_upper_fourth_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 75 ≤ k) (hk' : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum χ hχ
  exact grid_bound_fourth_quarter_generic_cmfu0 a k ha1 ha2 hk hk' χ hχval
/-- Assembly of the seventeen grid upper bound from the four quarter leaves. Every `k < 100`
falls into exactly one of the four quarters, and the corresponding leaf gives the bound. -/
theorem seventeen_grid_upper_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (k : ℕ) (hk : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h0 : k < 25
  · exact seventeen_grid_upper_first_quarter_F5994 χ hχ hq k h0
  · by_cases h1 : k < 50
    · exact seventeen_grid_upper_second_quarter_F5994 χ hχ hq k (by omega) h1
    · by_cases h2 : k < 75
      · exact seventeen_grid_upper_third_quarter_F5994 χ hχ hq k (by omega) h2
      · exact seventeen_grid_upper_fourth_quarter_F5994 χ hχ hq k (by omega) hk
end LeanLab.HelfgottMajor.B1129S3_czh



