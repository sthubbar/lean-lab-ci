import Mathlib
import LeanLab.HelfgottMajor.Feed1127HurwitzEM2

/-!
# Split of the third-quarter grid bound by index, FREE-nv-10 task8864

The target is a finite collection of certified lower bounds for Dirichlet L-function norms.
There are fifteen character indices and twenty-five height indices. This split groups the
height indices into five consecutive blocks of five. Each leaf therefore concerns seventy-five
pointwise certificates instead of the original three hundred seventy-five. The assembly only
selects the block containing the given height index.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set Real

variable {q : ℕ} [NeZero q]

private theorem nat_cpow_taylor_cert_F8864 {n K : ℕ} (hn : 0<n) (hK : 0<K)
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
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n,
      ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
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


private theorem norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h0 : 0 ≤ |z.re| + |z.im| := by positivity
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt ((|z.re| + |z.im|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |z.re| + |z.im| := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h0]

private theorem exp_iq_enclosure (q : ℚ) (hq : |q| ≤ 6) :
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
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, hn, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hcos : (∑ n ∈ Finset.range 13, a (2 * n)) = ((cosPoly q : ℝ) : ℂ) := by
    simp only [a, hev, cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, y]
  have hsin : (∑ n ∈ Finset.range 13, a (2 * n + 1)) = ((sinPoly q : ℝ) : ℂ) * Complex.I := by
    simp only [sinPoly, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [a, hod, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast, y]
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
      simpa [z, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re] using h
    simpa [cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using h'
  · have h := (Complex.abs_im_le_norm _).trans hb
    have h' : |Real.sin (q : ℝ) - (sinPoly q : ℝ)| ≤ 1 / 1000000 := by
      simpa [z, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im] using h
    simpa [sinPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using h'


private theorem logFormula_bound (n : ℕ) (hn : 1 ≤ n) (hn33 : n ≤ 33) :
    |Real.log n - (((⌊(10 : ℚ) ^ 6 * (((Nat.clog 2 n : ℚ) * (69314718 / 100000000 : ℚ)) - ∑ j ∈ Finset.range 30, (1 - (n : ℚ) / (2 : ℚ) ^ (Nat.clog 2 n)) ^ (j + 1) / (j + 1))⌋ : ℤ) : ℚ) / (10 : ℚ) ^ 6 : ℝ)| ≤ 1 / 500000 := by
  let b := Nat.clog 2 n
  let x : ℚ := 1 - (n : ℚ) / 2 ^ b
  let u : ℚ := b * (69314718 / 100000000 : ℚ) - ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  have htab : ∀ j : Fin 34, 0 < j.val →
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

private lemma rpow_three_halves_le (x q : ℝ) (hx0 : 0 ≤ x) (hq : 0 ≤ q) (h : x^3 ≤ q^2) :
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

private theorem sum_Icc1_eq_sum_range_gen {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ j ∈ Finset.range n, f (j + 1) := by
  have hset : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg f (Nat.add_comm 1 j)

private theorem sum16_bound :
    (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (1 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) ≤ 93/10 := by
  let qT : Fin 16 → ℚ := ![(917836/1000000), (846337/1000000), (783662/1000000), (728358/1000000), (679266/1000000), (635451/1000000), (596152/1000000), (560743/1000000), (528705/1000000), (499607/1000000), (473082/1000000), (448825/1000000), (426572/1000000), (406098/1000000), (387212/1000000), (369746/1000000)]
  have hqpos : ∀ i : Fin 16, (0:ℚ) ≤ qT i := by decide +kernel
  have hqtab : ∀ i : Fin 16, ((17:ℚ)/(17 + (i.val + 1))) ^ 3 ≤ (qT i)^2 := by decide +kernel
  have hsumq : ∑ i : Fin 16, qT i ≤ (93/10 : ℚ) := by decide +kernel
  have hIcc : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), (1 + (a : ℝ)/17) ^ (-((3:ℝ)/2))) =
      ∑ i : Fin 16, ((17:ℝ)/(17 + (i.val : ℝ) + 1)) ^ ((3:ℝ)/2) := by
    rw [sum_Icc1_eq_sum_range_gen]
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
        exact rpow_three_halves_le x (qT i : ℝ) hx0 hq0 hratR
    _ ≤ 93/10 := by
        have h := hsumq
        have h' : ((∑ i : Fin 16, qT i : ℚ) : ℝ) ≤ ((93/10 : ℚ) : ℝ) := by exact_mod_cast h
        simpa using h'

private theorem norm_ofReal_add_ofReal_mul_I_le (a b : ℝ) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ |a| + |b| := by
  have hre : (((a : ℂ) + (b : ℂ) * Complex.I).re) = a := by simp
  have him : (((a : ℂ) + (b : ℂ) * Complex.I).im) = b := by simp
  simpa [hre, him] using norm_le_abs_re_add_abs_im (((a : ℂ) + (b : ℂ) * Complex.I))

private theorem trig_table_bound (m : Fin 16) :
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
  obtain ⟨hcosP, hsinP⟩ := exp_iq_enclosure q hq6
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



set_option maxHeartbeats 4000000 in
set_option Elab.async false in
private theorem grid_bound_third_quarter_F8864_generic (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 75)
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
  have hTabs : |T| ≤ 90000 := by
    dsimp [T]
    rw [abs_le]
    have hk1 : (50 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hk2 : (k : ℤ) < 75 := by exact_mod_cast hk'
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
  let Tk : Fin 25 → ℤ := fun i => 70431 + 600 * (i.val : ℤ)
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
      ![(819076, 135650), (446396, -178212), (238468, -233142), (109779, -227867), (23976, -203522), (-35988, -172802), (-79152, -140458), (-110769, -108430), (-134099, -77547), (-151299, -48123), (-163825, -20258), (-172721, 6062), (-178746, 30901), (-182463, 54341), (-184310, 76475), (-184614, 97397)],
      ![(821272, 136738), (447471, -179753), (238514, -234852), (109296, -229242), (23270, -204463), (-36722, -173331), (-79796, -140621), (-111246, -108285), (-134363, -77145), (-151317, -47510), (-163577, -19482), (-172200, 6968), (-177944, 31898), (-181380, 55406), (-182944, 77579), (-182969, 98517)],
      ![(823470, 137813), (448536, -181307), (238549, -236565), (108789, -230613), (22548, -205398), (-37474, -173849), (-80453, -140772), (-111734, -108131), (-134634, -76730), (-151340, -46892), (-163332, -18698), (-171679, 7874), (-177140, 32900), (-180295, 56469), (-181574, 78679), (-181322, 99627)],
      ![(825671, 138873), (449595, -182869), (238564, -238286), (108269, -231983), (21801, -206325), (-38240, -174358), (-81124, -140914), (-112229, -107960), (-134911, -76307), (-151364, -46264), (-163094, -17909), (-171159, 8789), (-176338, 33904), (-179207, 57533), (-180204, 79776), (-179666, 100735)],
      ![(827873, 139917), (450646, -184452), (238568, -240011), (107725, -233349), (21043, -207249), (-39022, -174855), (-81807, -141041), (-112738, -107778), (-135196, -75869), (-151397, -45621), (-162854, -17108), (-170642, 9709), (-175535, 34911), (-178119, 58593), (-178831, 80869), (-178014, 101833)],
      ![(830077, 140945), (451680, -186044), (238547, -241742), (107165, -234717), (20268, -208162), (-39818, -175342), (-82502, -141161), (-113256, -107583), (-135489, -75420), (-151436, -44972), (-162618, -16299), (-170124, 10633), (-174731, 35921), (-177024, 59656), (-177452, 81957), (-176358, 102925)],
      ![(832285, 141958), (452713, -187653), (238514, -243476), (106582, -236077), (19470, -209067), (-40629, -175820), (-83208, -141262), (-113782, -107375), (-135787, -74960), (-151476, -44310), (-162386, -15484), (-169604, 11567), (-173926, 36932), (-175931, 60717), (-176076, 83042), (-174701, 104008)],
      ![(834495, 142955), (453730, -189274), (238463, -245214), (105989, -237438), (18660, -209965), (-41457, -176286), (-83929, -141355), (-114319, -107156), (-136093, -74488), (-151521, -43637), (-162155, -14658), (-169090, 12506), (-173122, 37942), (-174836, 61775), (-174695, 84118), (-173033, 105082)],
      ![(836706, 143934), (454744, -190905), (238396, -246959), (105368, -238797), (17830, -210858), (-42300, -176742), (-84659, -141434), (-114865, -106924), (-136405, -74007), (-151574, -42956), (-161928, -13826), (-168572, 13446), (-172312, 38960), (-173740, 62837), (-173314, 85194), (-171371, 106147)],
      ![(838918, 144900), (455749, -192556), (238311, -248717), (104737, -240156), (16984, -211741), (-43157, -177188), (-85406, -141501), (-115418, -106680), (-136725, -73511), (-151624, -42266), (-161699, -12985), (-168054, 14392), (-171503, 39976), (-172642, 63892), (-171926, 86261), (-169702, 107205)],
      ![(841134, 145846), (456740, -194221), (238207, -250472), (104081, -241508), (16118, -212616), (-44029, -177619), (-86162, -141556), (-115982, -106424), (-137050, -73002), (-151683, -41568), (-161472, -12140), (-167537, 15345), (-170692, 40994), (-171539, 64949), (-170536, 87325), (-168030, 108251)],
      ![(843351, 146779), (457722, -195900), (238093, -252237), (103410, -242861), (15232, -213486), (-44920, -178039), (-86926, -141597), (-116555, -106152), (-137376, -72484), (-151743, -40855), (-161247, -11284), (-167021, 16297), (-169883, 42017), (-170436, 65998), (-169144, 88384), (-166360, 109293)],
      ![(845569, 147693), (458694, -197587), (237955, -254005), (102721, -244213), (14336, -214347), (-45819, -178451), (-87709, -141629), (-117133, -105873), (-137714, -71956), (-151806, -40132), (-161025, -10425), (-166505, 17261), (-169069, 43039), (-169331, 67050), (-167748, 89437), (-164685, 110322)],
      ![(847790, 148589), (459661, -199294), (237808, -255777), (102009, -245560), (13420, -215200), (-46737, -178856), (-88499, -141647), (-117722, -105576), (-138052, -71415), (-151872, -39402), (-160801, -9552), (-165986, 18225), (-168254, 44061), (-168220, 68101), (-166353, 90481), (-163004, 111343)],
      ![(850011, 149469), (460613, -201019), (237635, -257557), (101283, -246904), (12484, -216046), (-47666, -179241), (-89301, -141652), (-118322, -105268), (-138401, -70865), (-151940, -38664), (-160581, -8677), (-165467, 19195), (-167437, 45086), (-167111, 69148), (-164954, 91526), (-161321, 112356)],
      ![(852236, 150331), (461557, -202751), (237450, -259344), (100537, -248249), (11535, -216884), (-48610, -179624), (-90111, -141644), (-118927, -104953), (-138750, -70299), (-152013, -37913), (-160357, -7791), (-164947, 20169), (-166620, 46111), (-165997, 70190), (-163550, 92557), (-159638, 113355)],
      ![(854460, 151177), (462491, -204502), (237245, -261136), (99771, -249586), (10565, -217717), (-49568, -179992), (-90933, -141625), (-119535, -104620), (-139105, -69725), (-152086, -37155), (-160136, -6904), (-164426, 21145), (-165800, 47138), (-164879, 71236), (-162143, 93592), (-157952, 114345)],
      ![(856687, 152005), (463412, -206270), (237023, -262930), (98989, -250925), (9581, -218539), (-50539, -180346), (-91769, -141593), (-120155, -104276), (-139467, -69134), (-152162, -36387), (-159915, -6005), (-163905, 22126), (-164975, 48166), (-163764, 72274), (-160736, 94611), (-156260, 115332)],
      ![(858913, 152816), (464325, -208045), (236784, -264736), (98189, -252262), (8582, -219351), (-51527, -180696), (-92612, -141549), (-120784, -103919), (-139831, -68541), (-152241, -35609), (-159695, -5099), (-163379, 23114), (-164151, 49194), (-162637, 73311), (-159323, 95629), (-154564, 116301)],
      ![(861143, 153609), (465226, -209843), (236527, -266542), (97364, -253594), (7563, -220158), (-52528, -181029), (-93467, -141492), (-121417, -103550), (-140203, -67931), (-152318, -34823), (-159474, -4189), (-162853, 24103), (-163321, 50222), (-161512, 74346), (-157905, 96637), (-152869, 117261)],
      ![(863372, 154382), (466115, -211650), (236249, -268355), (96525, -254928), (6525, -220956), (-53542, -181353), (-94332, -141423), (-122057, -103171), (-140574, -67311), (-152402, -34026), (-159250, -3270), (-162326, 25096), (-162489, 51253), (-160386, 75375), (-156486, 97643), (-151172, 118214)],
      ![(865600, 155139), (466998, -213479), (235961, -270177), (95665, -256258), (5476, -221743), (-54568, -181664), (-95207, -141342), (-122703, -102777), (-140947, -66678), (-152484, -33221), (-159028, -2348), (-161796, 26092), (-161657, 52278), (-159252, 76405), (-155065, 98640), (-149471, 119155)],
      ![(867831, 155877), (467866, -215316), (235652, -271998), (94791, -257583), (4408, -222526), (-55607, -181963), (-96092, -141249), (-123356, -102369), (-141330, -66035), (-152567, -32403), (-158806, -1415), (-161265, 27091), (-160819, 53310), (-158116, 77428), (-153640, 99628), (-147762, 120083)],
      ![(870062, 156597), (468726, -217173), (235321, -273825), (93893, -258910), (3323, -223302), (-56662, -182257), (-96983, -141140), (-124017, -101952), (-141713, -65384), (-152653, -31583), (-158582, -478), (-160729, 28097), (-159977, 54339), (-156976, 78449), (-152211, 100612), (-146058, 121004)],
      ![(872296, 157297), (469570, -219039), (234970, -275665), (92979, -260229), (2224, -224065), (-57728, -182535), (-97887, -141018), (-124683, -101518), (-142101, -64714), (-152738, -30749), (-158355, 465), (-160192, 29106), (-159135, 55370), (-155833, 79467), (-150782, 101590), (-144348, 121912)]
    ]
  let AfixLit : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).2)
  -- table checks
  have hlogTabEq : ∀ i : Fin 33,
      logTab i = ⌊(10 : ℚ) ^ 6 * (((Nat.clog 2 (i.val + 1) : ℚ) * (69314718 / 100000000 : ℚ)) -
        ∑ j ∈ Finset.range 30, (1 - (((i.val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.clog 2 (i.val + 1)))) ^ (j + 1) / (j + 1))⌋ := by
    decide +kernel
  have hlogTabBound : ∀ i : Fin 33,
      |Real.log ((i.val + 1 : ℕ) : ℝ) - (logTab i : ℝ) / 1000000| ≤ 1 / 500000 := by
    intro i
    have h := logFormula_bound (i.val + 1) (by omega) (by omega)
    have heq := hlogTabEq i
    rw [← heq] at h
    norm_num at h
    simpa using h
  have hlogTab_nn : ∀ i : Fin 33, (0 : ℤ) ≤ logTab i := by decide +kernel
  have hlogTab_le : ∀ i : Fin 33, logTab i ≤ 4000000 := by decide +kernel
  -- power approximation bound
  have hPowBound : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hn33 : n ≤ 33) (TT : ℤ) (hTT : |TT| ≤ 90000),
      ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
        pairC (powFormula (logTab ⟨n - 1, by omega⟩) TT) / 1000000‖ ≤ 1 / 40000 := by
    intro n hn1 hn33 TT hTT
    let L : ℤ := logTab ⟨n - 1, by omega⟩
    have hLb := hlogTabBound ⟨n - 1, by omega⟩
    have hnsub : n - 1 + 1 = n := by omega
    have hlog : |Real.log n - (L : ℝ) / 1000000| ≤ 1 / 500000 := by
      dsimp only [L]
      simpa [hnsub] using hLb
    have hLnn : (0 : ℤ) ≤ L := by dsimp only [L]; exact hlogTab_nn ⟨n - 1, by omega⟩
    have hLle : L ≤ 4000000 := by dsimp only [L]; exact hlogTab_le ⟨n - 1, by omega⟩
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
    have htabs : |(TT : ℝ)| ≤ 90000 := by exact_mod_cast hTT
    have hnim : |((TT : ℝ) / 100000)| ≤ 9 / 10 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000)]
      have : |(TT : ℝ)| / 100000 ≤ 90000 / 100000 :=
        div_le_div_of_nonneg_right htabs (by norm_num)
      norm_num at this ⊢
      linarith
    have hsnorm : ‖s‖ ≤ 103 / 100 := by
      have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + ((TT : ℝ) / 100000) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have hsqle : ((TT : ℝ) / 100000) ^ 2 ≤ (9 / 10) ^ 2 := by
        nlinarith [sq_abs ((TT : ℝ) / 100000), hnim, abs_nonneg ((TT : ℝ) / 100000)]
      have hsq2 : ‖s‖ ^ 2 ≤ (103 / 100) ^ 2 := by rw [hsq]; nlinarith
      nlinarith [norm_nonneg s]
    have hz8 : ‖(-s) * (l : ℂ) / 8‖ ≤ 0.6 := by
      have hl : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      rw [norm_div, norm_mul, norm_neg, hl, Complex.norm_ofNat]
      have hnum : ‖s‖ * l ≤ (103 / 100) * 4 := by
        exact mul_le_mul hsnorm hl4 hl0 (by norm_num)
      nlinarith
    have hclose : ‖s‖ * (1 / 500000) < 1 := by nlinarith [norm_nonneg s, hsnorm]
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 1600000000000
    let Q : ℤ × ℤ := powQ L TT
    let Aint : ℤ × ℤ := ((1000000 * Q.1) / E, (1000000 * Q.2) / E)
    let A : ℂ := pairC Aint / 1000000
    let B : ℂ := pairC (powFormula (logTab ⟨n - 1, by omega⟩) TT) / 1000000
    have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
      apply Complex.ext <;> simp [pairC, gmul] <;> ring
    have hstepC (c : ℤ) (v : ℤ × ℤ) : pairC (c + v.1, v.2) = (c : ℂ) + pairC v := by
      apply Complex.ext <;> simp [pairC] <;> ring
    let Z0 : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z0 q9; (14400000000000 + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z0 q8; (184320000000000000000000000 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z0 q7; (2064384000000000000000000000000000000000 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z0 q6; (19818086400000000000000000000000000000000000000000000 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z0 q5; (158544691200000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z0 q4; (1014686023680000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z0 q3; (4870492913664000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z0 q2; (15585577323724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z0 q1; (24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)
    have hQeq : Q = q0 := by
      dsimp only [Q, powQ, gmul, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, Z0]
    have hQpair : pairC Q = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := by
      rw [hQeq]
      have hq9 : pairC q9 = 1 := by simp [q9, pairC]
      have hq8 : pairC q8 = (14400000000000 : ℂ) + pairC Z0 * pairC q9 := by
        rw [show pairC q8 = pairC (let v := gmul Z0 q9; (14400000000000 + v.1, v.2)) from rfl, hstepC, hgmulC]
        simp
      have hq7 : pairC q7 = (184320000000000000000000000 : ℂ) + pairC Z0 * pairC q8 := by
        rw [show pairC q7 = pairC (let v := gmul Z0 q8; (184320000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq8]
        simp
      have hq6 : pairC q6 = (2064384000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q7 := by
        rw [show pairC q6 = pairC (let v := gmul Z0 q7; (2064384000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq7]
        simp
      have hq5 : pairC q5 = (19818086400000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q6 := by
        rw [show pairC q5 = pairC (let v := gmul Z0 q6; (19818086400000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq6]
        simp
      have hq4 : pairC q4 = (158544691200000000000000000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q5 := by
        rw [show pairC q4 = pairC (let v := gmul Z0 q5; (158544691200000000000000000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq5]
        simp
      have hq3 : pairC q3 = (1014686023680000000000000000000000000000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q4 := by
        rw [show pairC q3 = pairC (let v := gmul Z0 q4; (1014686023680000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq4]
        simp
      have hq2 : pairC q2 = (4870492913664000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q3 := by
        rw [show pairC q2 = pairC (let v := gmul Z0 q3; (4870492913664000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq3]
        simp
      have hq1 : pairC q1 = (15585577323724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q2 := by
        rw [show pairC q1 = pairC (let v := gmul Z0 q2; (15585577323724800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq2]
        simp
      have hq0 : pairC q0 = (24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ) + pairC Z0 * pairC q1 := by
        rw [show pairC q0 = pairC (let v := gmul Z0 q1; (24936923717959680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + v.1, v.2)) from rfl, hstepC, hgmulC, hq1]
        simp
      rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]
      dsimp only [Z, Z0]
      have hDne : (D : ℂ) ≠ 0 := by norm_num [D]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial]
      field_simp [hDne] <;> ring
    have hzD : (-s) * (l : ℂ) / 8 = pairC Z / (D : ℂ) := by
      apply Complex.ext <;> simp [s, l, Z, pairC, D] <;> field_simp <;> ring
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
      refine (norm_le_abs_re_add_abs_im _).trans ?_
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
        apply Complex.ext <;> simp [pairC, Aint] <;> field_simp [hEne] <;> ring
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
      have hBeq : B = pairC (a8.1 / 1000000000000000000000000000000000000000000, a8.2 / 1000000000000000000000000000000000000000000) / 1000000 := by
        dsimp only [B, a8, a4, a2, a0]
      have hA8pow : A ^ 8 = pairC a8 / ((1000000 : ℂ) ^ 8) := by
        dsimp only [A]
        rw [div_pow, ← hA8]
      -- difference form
      have hdiff : A ^ 8 - B = ((pairC a8 / (1000000000000000000000000000000000000000000 : ℂ)) - pairC (a8.1 / 1000000000000000000000000000000000000000000, a8.2 / 1000000000000000000000000000000000000000000)) / 1000000 := by
        rw [hA8pow, hBeq]
        have hS7 : (1000000000000000000000000000000000000000000 : ℂ) = (1000000 : ℂ) ^ 7 := by norm_num
        rw [hS7]
        field_simp <;> ring
      rw [hdiff, norm_div, Complex.norm_ofNat]
      have hfe := hfloor_err a8.1 a8.2 (1000000000000000000000000000000000000000000 : ℤ) (by norm_num)
      linarith
    have hexp_z_bound : ‖Complex.exp z - (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ))‖ ≤ 2 / 1000000000 := by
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
        have hL0 : L = 0 := by dsimp only [L, logTab]; rfl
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
        have hP_norm : ‖pairC Q / (E : ℂ)‖ ≤ 32 / 33 + 2 / 1000000000 := by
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
    have hpowcert := nat_cpow_taylor_cert_F8864 (n := n) (K := 8) (by omega) (by decide) s A B l (1 / 500000) (2 / 1000000) (2 / 1000000)
      hl0 (by rw [show s.re = 1 / 2 by simp [s]]; norm_num) hlog hclose hz8 hA_le_one hTaylor_bound hPow_bound
    have hBeq : B = pairC (powFormula (logTab ⟨n - 1, by omega⟩) TT) / 1000000 := by
      rfl
    rw [hBeq] at hpowcert
    refine hpowcert.trans ?_
    have h1 : 2 * ‖s‖ * (1 / 500000 : ℝ) ≤ 2 * (103 / 100) * (1 / 500000) := by
      nlinarith [norm_nonneg s, hsnorm]
    have h2 : ((8 : ℕ) : ℝ) * ((2 / 1000000000 : ℝ) + 2 / 1000000) + 2 / 1000000 ≤ 18016 / 1000000000 := by norm_num
    linarith [h1, h2]

  -- extension helpers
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
    refine (norm_le_abs_re_add_abs_im _).trans ?_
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
    have hts := hTs
    have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
    have hk75 : (k : ℝ) < 75 := by exact_mod_cast hk'
    dsimp [s]
    nlinarith
  have hsim1 : s.im ≤ 84831 / 100000 := by
    have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
    have hk74 : (k : ℝ) ≤ 74 := by exact_mod_cast (show k ≤ 74 by omega)
    dsimp [s]
    nlinarith
  have hsn : ‖s‖ ≤ 1 := by
    have hsq : ‖s‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hsre]
      have hs2 : s.im * s.im ≤ (84831 / 100000 : ℝ)^2 := by nlinarith [hsim0, hsim1]
      have hnum : (1 / 2 : ℝ) * (1 / 2) + (84831 / 100000 : ℝ)^2 ≤ (1 : ℝ)^2 := by norm_num
      linarith [hs2, hnum]
    nlinarith [norm_nonneg s, hsq]
  let sT : ℤ → ℂ := fun TT => 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
  have hsT : s = sT T := hs_eq
  have hCoefBound : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr16 : r ≤ 16) (TT : ℤ),
      ‖(17 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (17 + (r : ℂ))) -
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
    have h := trig_table_bound mm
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
  have hchi_exp : ∀ ri : Fin 16,
      χ (((ri.val + 1 : ℕ) : ZMod 17)) =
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
  let kIdx : Fin 25 := ⟨k - 50, by omega⟩
  have haIdx : aIdx.val + 1 = a := by dsimp [aIdx]; omega
  have hkIdx : kIdx.val = k - 50 := rfl
  have hTk : Tk kIdx = T := by
    dsimp [Tk, T]
    rw [hkIdx]
    have hcast : ((k - 50 : ℕ) : ℤ) = (k : ℤ) - 50 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [hcast]
    ring
  have hTkabs : |Tk kIdx| ≤ 90000 := by rw [hTk]; exact hTabs
  have hchi_bound : ∀ ri : Fin 16,
      ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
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
    have hnorm := norm_ofReal_add_ofReal_mul_I_le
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
    have hterm3 : ‖17 * s / (12 * (17 + (r : ℂ)))‖ ≤ 17 / 216 := by
      rw [norm_div]
      have hnum : ‖17 * s‖ = 17 * ‖s‖ := by rw [norm_mul, hn17]
      have hden : ‖12 * (17 + (r : ℂ))‖ = 12 * ‖17 + (r : ℂ)‖ := by
        have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
        rw [norm_mul, h12]
      rw [hnum, hden]
      have hdenpos : (0 : ℝ) < 12 * ‖17 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      have hdenge : (216 : ℝ) ≤ 12 * ‖17 + (r : ℂ)‖ := by nlinarith [h17r_ge]
      calc 17 * ‖s‖ / (12 * ‖(17 + (r : ℂ))‖)
          ≤ 17 * 1 / 216 := by
            apply div_le_div₀ (by positivity) (by nlinarith [hsn]) (by norm_num : (0:ℝ) < 216) hdenge
        _ = 17 / 216 := by norm_num
    have htri := norm_add_le (((17 + (r : ℂ)) / (17 * (s - 1))) + 1 / 2) (17 * s / (12 * (17 + (r : ℂ))))
    have htri2 := norm_add_le ((17 + (r : ℂ)) / (17 * (s - 1))) (1 / 2)
    have hhalf : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    have : ‖(17 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (17 + (r : ℂ)))‖ ≤ 66 / 17 + 1 / 2 + 17 / 216 := by
      have h1 : ‖(17 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2‖ ≤ 66 / 17 + 1 / 2 := by
        have := htri2; rw [hhalf] at this; linarith [hterm1]
      linarith [htri, h1, hterm3]
    have hnum : 66 / 17 + 1 / 2 + 17 / 216 ≤ 5 := by norm_num
    linarith
  have hPbound : ∀ (i : Fin 33),
      ‖Pex (i.val + 1) - pairC (powFormula (logTab i) (Tk kIdx)) / 1000000‖ ≤ 1 / 40000 := by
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
  have hchiB : ∀ ri : Fin 16,
      ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000‖ ≤ 1 / 20000 := by
    intro ri
    simpa [aIdx] using hchi_bound ri
  -- per-term bound and sum
  have hterm : ∀ ri : Fin 16,
      ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * (Pex (ri.val + 1) + Cex (ri.val + 1) * Pex (ri.val + 18)) -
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
  have hcheck : ∀ ai : Fin 15, ∀ ki : Fin 25,
      240000 ^ 2 ≤ (AfixLit ai ki).1 ^ 2 + (AfixLit ai ki).2 ^ 2 := by
    decide +kernel
  have hAfix_ge : (24 / 100 : ℝ) ≤ ‖Aini‖ := by
    have hsqQ := hcheck aIdx kIdx
    have hAfix_val : Afix aIdx kIdx = AfixLit aIdx kIdx := hAfix_eq aIdx kIdx
    have hsqR : ((24 / 100 : ℝ) ^ 2) ≤ ‖Aini‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hAiniRe : Aini.re = ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_re (Afix aIdx kIdx), hAfix_val]
      have hAiniIm : Aini.im = ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 := by
        dsimp only [Aini]
        rw [hpairC_im (Afix aIdx kIdx), hAfix_val]
      rw [hAiniRe, hAiniIm]
      have hQ : ((240000:ℤ)^2 : ℝ) ≤ (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) := by
        exact_mod_cast hsqQ
      have hQ2 : (240000:ℝ)^2 ≤ ((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2 := by
        simpa using hQ
      have hdiv : ((AfixLit aIdx kIdx).1 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).1 : ℝ) / 1000000) +
          ((AfixLit aIdx kIdx).2 : ℝ) / 1000000 * (((AfixLit aIdx kIdx).2 : ℝ) / 1000000) =
          (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) / (1000000:ℝ)^2 := by ring
      rw [hdiv]
      have hden : (0:ℝ) < (1000000:ℝ)^2 := by norm_num
      rw [le_div_iff₀ hden]
      have hsq24 : (24 / 100 : ℝ)^2 * (1000000:ℝ)^2 = (240000:ℝ)^2 := by norm_num
      linarith [hQ2, hsq24]
    have hpos : (0 : ℝ) ≤ ‖Aini‖ := norm_nonneg _
    have h := Real.le_sqrt_of_sq_le hsqR
    rw [Real.sqrt_sq hpos] at h
    linarith [h]
  have hAex_ge : (23 / 100 : ℝ) ≤ ‖Aex‖ := by
    have h := norm_sub_norm_le Aini Aex
    rw [norm_sub_rev] at h
    linarith [h, hAfix_ge, hAapprox]
  -- EM2 bound
  let AEM : ℂ := (17 : ℂ) ^ (-s) * ∑ aa ∈ Finset.Icc 1 17,
      χ (((aa : ℕ) : ZMod 17)) *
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
      rw [sum_Icc1_eq_sum_range_gen (f := fun aa : ℕ => χ (((aa : ℕ) : ZMod 17)) *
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
  -- bound RHS
  have hEbound : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤ 213 / 1000 := by
    have h := hEM
    -- h has exact formula with sum over Icc 1 17; AEM matches
    have hformula : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤
        ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-s.re) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-s.re - 1)) / (s.re + 1) := by
      simpa [AEM, Finset.sum_range_one, Finset.range_one] using h
    refine hformula.trans ?_
    rw [hsre]
    have hden : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [hden]
    -- bound sum: a=17 term zero, others ≤ sum16_bound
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
      refine (Finset.sum_le_sum (fun aa haa => ?_)).trans sum16_bound
      have h1 := DirichletCharacter.norm_le_one χ (((aa : ℕ) : ZMod 17))
      have h2 : (0 : ℝ) ≤ ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by positivity
      calc ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)
          ≤ 1 * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
            exact mul_le_mul_of_nonneg_right h1 h2
        _ = ((1 : ℝ) + (aa : ℝ) / 17) ^ (-((3 : ℝ) / 2)) := by
            rw [one_mul]; congr 1; norm_num
    have hsprod : ‖s‖ * ‖s + 1‖ ≤ 849 / 500 := by
      have him2 : s.im ^ 2 ≤ (84831 / 100000 : ℝ) ^ 2 := by
        have h0 : 0 ≤ s.im := hsim0
        have h1 : s.im ≤ 84831 / 100000 := by
          dsimp [s]
          have hk1 : (k : ℝ) ≤ 74 := by exact_mod_cast (show k ≤ 74 by omega)
          nlinarith
        nlinarith [sq_nonneg (s.im - 84831 / 100000), h0, h1]
      have hsq : (‖s‖ * ‖s + 1‖) ^ 2 ≤ (849 / 500 : ℝ) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hsre, add_zero]
        have hA : (1 / 2 : ℝ) * (1 / 2) + s.im * s.im ≤ (1 / 2 : ℝ) * (1 / 2) + (84831 / 100000 : ℝ) ^ 2 := by
          nlinarith [him2]
        have hB : (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + s.im * s.im ≤ (1 / 2 + 1 : ℝ) * (1 / 2 + 1) + (84831 / 100000 : ℝ) ^ 2 := by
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
    have hcoef1 : ‖s‖ * ‖s + 1‖ / 12 ≤ (849 / 500) / 12 := by
      apply div_le_div_of_nonneg_right hsprod (by norm_num)
    have hstep1 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((849 / 500) / 12) * (100 / 412) := by
      exact mul_le_mul hcoef1 h17rpow (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hstep2 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤
        ((849 / 500) / 12) * (100 / 412) * (93 / 10) := by
      have hmul := mul_le_mul hstep1 hsum_le hpossum (by positivity)
      simpa [mul_assoc] using hmul
    calc ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((1 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) / (3 / 2)
        ≤ (((849 / 500) / 12) * (100 / 412) * (93 / 10)) / (3 / 2) := by
          apply div_le_div_of_nonneg_right hstep2 (by norm_num)
      _ ≤ 213 / 1000 := by norm_num
  have hLfinal : ‖DirichletCharacter.LFunction χ s‖ ≥ (23 / 100 : ℝ) - 213 / 1000 := by
    have h := norm_sub_norm_le Aex (DirichletCharacter.LFunction χ s)
    rw [norm_sub_rev] at h
    have hb := hEbound
    rw [hAEM_eq] at hb
    linarith [h, hb, hAex_ge]
  have hgoal : (8 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    linarith [hLfinal]
  exact hgoal

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `50 ≤ k < 55`. These are the first seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_50_55_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 55)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact grid_bound_third_quarter_F8864_generic a k ha1 ha2 (by omega) (by omega) χ hχval

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `55 ≤ k < 60`. These are the second seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_55_60_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 55 ≤ k) (hk' : k < 60)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact grid_bound_third_quarter_F8864_generic a k ha1 ha2 (by omega) (by omega) χ hχval

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `60 ≤ k < 65`. These are the third seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_60_65_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 60 ≤ k) (hk' : k < 65)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact grid_bound_third_quarter_F8864_generic a k ha1 ha2 (by omega) (by omega) χ hχval

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `65 ≤ k < 70`. These are the fourth seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_65_70_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 65 ≤ k) (hk' : k < 70)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact grid_bound_third_quarter_F8864_generic a k ha1 ha2 (by omega) (by omega) χ hχval

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `70 ≤ k < 75`. These are the last seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_70_75_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 70 ≤ k) (hk' : k < 75)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  exact grid_bound_third_quarter_F8864_generic a k ha1 ha2 (by omega) (by omega) χ hχval

/-- Assembly of the third-quarter grid bound by character and height index. The proof selects
one of five consecutive blocks of five height indices and applies its numerical leaf. -/
theorem lfunction_grid_bound_third_quarter_by_index_F8864 (a k : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 75) (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h55 : k < 55
  · exact lfunction_grid_bound_third_quarter_50_55_F8864 a k ha1 ha2 hk h55 χ hχval
  · by_cases h60 : k < 60
    · exact lfunction_grid_bound_third_quarter_55_60_F8864 a k ha1 ha2 (by omega) h60 χ hχval
    · by_cases h65 : k < 65
      · exact lfunction_grid_bound_third_quarter_60_65_F8864 a k ha1 ha2 (by omega) h65 χ hχval
      · by_cases h70 : k < 70
        · exact lfunction_grid_bound_third_quarter_65_70_F8864 a k ha1 ha2 (by omega) h70 χ hχval
        · exact lfunction_grid_bound_third_quarter_70_75_F8864 a k ha1 ha2 (by omega) hk' χ hχval

end LeanLab.HelfgottMajor.B1129S3_czh
