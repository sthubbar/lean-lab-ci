import LeanLab.HelfgottMajor.PVOddTrunc1122
import Mathlib

/-!
Helper lemmas for LEAF_q26_50, LEAF_q51_75 and LEAF_q76_100 in DecompF6553.lean, AGY task196.
Route: the proved bound `PVOddTrunc1122.odd_full_bound`, applied with M = 1 and N = n,
gives ‖S(n)‖ ≤ 1 + √q/π · Σ_{m ≤ (q-1)/2} |cos(2πm/q) - cos(2πm(n+1)/q)|/m.
Each cosine is written as 1 - 2 sin², every sine is reduced to sin(πj/q) with 2j ≤ q and
enclosed by rationals from `Real.sin_bound` and `Real.cos_bound`; the logarithms in the
target are bounded below with `Real.abs_log_sub_add_sum_range_le`. The remaining rational
inequalities are checked by the kernel.
Binary Goldbach is open. AI wrote this Lean code.
-/

namespace LeanLab.HelfgottMajor.DecompF6553Trig
open Real Finset

/-- Rational lower bound for π. -/
def pl : ℚ := 3141592 / 1000000
/-- Rational upper bound for π. -/
def pu : ℚ := 3141593 / 1000000

/-- Rational lower bound for sin(π j / q) when 2 j ≤ q. -/
def sLo (q j : ℕ) : ℚ :=
  if 4 * j ≤ q then (pl * j / q) - (pl * j / q) ^ 3 / 6 - 5 * (pl * j / q) ^ 4 / 96
  else 1 - (pu * ((q - 2 * j : ℕ) : ℚ) / (2 * q)) ^ 2 / 2
    - 5 * (pu * ((q - 2 * j : ℕ) : ℚ) / (2 * q)) ^ 4 / 96

/-- Rational upper bound for sin(π j / q) when 2 j ≤ q. -/
def sUp (q j : ℕ) : ℚ :=
  if 4 * j ≤ q then (pu * j / q) - (pu * j / q) ^ 3 / 6 + 5 * (pu * j / q) ^ 4 / 96
  else 1 - (pl * ((q - 2 * j : ℕ) : ℚ) / (2 * q)) ^ 2 / 2
    + 5 * (pl * ((q - 2 * j : ℕ) : ℚ) / (2 * q)) ^ 4 / 96

/-- Reduced residue: distance of k to the nearest multiple of q. -/
def rho (q k : ℕ) : ℕ := min (k % q) (q - k % q)

/-- Rational bound for |cos(2πm/q) - cos(2πm(n+1)/q)| / m. -/
def term (q n m : ℕ) : ℚ :=
  2 * max (sUp q (rho q (m * (n + 1))) ^ 2 - sLo q (rho q m) ^ 2)
    (sUp q (rho q m) ^ 2 - sLo q (rho q (m * (n + 1))) ^ 2) / m

/-- Rational bound for the cosine sum in `odd_full_bound`. -/
def Ksum (q n : ℕ) : ℚ := ∑ m ∈ Finset.Icc 1 ((q - 1) / 2), term q n m

/-- Series lower bound for log r, with 2^k ≤ r < 2^(k+1). -/
def logLo (r : ℚ) (k : ℕ) : ℚ :=
  k * (6931471803 / 10000000000) +
    (∑ i ∈ Finset.range 12, (1 - 2 ^ k / r) ^ (i + 1) / (i + 1)) -
    (1 - 2 ^ k / r) ^ 13 / (1 - (1 - 2 ^ k / r))

/-- Exponent used for log q. -/
def k1 (q : ℕ) : ℕ := if q < 32 then 4 else if q < 64 then 5 else 6

/-- Truncated lower bound for log q. -/
def Lr (q : ℕ) : ℚ := (⌊logLo q (k1 q) * 1000⌋ : ℚ) / 1000

/-- Exponent used for log log q. -/
def k2 (q : ℕ) : ℕ := if Lr q < 4 then 1 else 2

/-- Lower bound for 1/2 log q + log log q + 17/10. -/
def Bv (q : ℕ) : ℚ := logLo q (k1 q) / 2 + logLo (Lr q) (k2 q) + 17 / 10

/-- The per modulus conditions, as a boolean. -/
def condQb (q : ℕ) : Bool :=
  decide ((2 : ℚ) ^ k1 q ≤ q) && decide ((q : ℚ) < 2 ^ (k1 q + 1)) &&
  decide (1 ≤ Lr q) && decide (Lr q ≤ logLo q (k1 q)) &&
  decide ((2 : ℚ) ^ k2 q ≤ Lr q) && decide (Lr q < 2 ^ (k2 q + 1)) && decide (0 < Bv q)

/-- The per length condition, as a boolean: either n is below the threshold excluded by
`hbig`, or the rational bound closes. -/
def checkN (q n : ℕ) : Bool :=
  decide (((n : ℚ) * pu / Bv q) ^ 2 ≤ q) ||
    (decide (0 < Bv q - Ksum q n) && decide ((pu / (Bv q - Ksum q n)) ^ 2 ≤ q))

/-- All checks for one modulus. -/
def checkQ (q : ℕ) : Bool :=
  condQb q && (List.range ((q - 1) / 2 + 1)).all (fun n => checkN q n)

lemma polyA_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a - a ^ 3 / 6 - 5 * a ^ 4 / 96 ≤ b - b ^ 3 / 6 - 5 * b ^ 4 / 96 := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 := hab.trans hb
  have h1 : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith [mul_le_mul ha1 hb hb0 zero_le_one]
  have h2 : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 := by
    have : a ^ 2 + b ^ 2 ≤ 2 := by nlinarith
    nlinarith
  have e : (b - b ^ 3 / 6 - 5 * b ^ 4 / 96) - (a - a ^ 3 / 6 - 5 * a ^ 4 / 96) =
      (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 6 - 5 * ((a + b) * (a ^ 2 + b ^ 2)) / 96) := by
    ring
  have : 0 ≤ (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 6 - 5 * ((a + b) * (a ^ 2 + b ^ 2)) / 96) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma polyB_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a - a ^ 3 / 6 + 5 * a ^ 4 / 96 ≤ b - b ^ 3 / 6 + 5 * b ^ 4 / 96 := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 := hab.trans hb
  have h1 : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith [mul_le_mul ha1 hb hb0 zero_le_one]
  have h2 : 0 ≤ (a + b) * (a ^ 2 + b ^ 2) := by positivity
  have e : (b - b ^ 3 / 6 + 5 * b ^ 4 / 96) - (a - a ^ 3 / 6 + 5 * a ^ 4 / 96) =
      (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 6 + 5 * ((a + b) * (a ^ 2 + b ^ 2)) / 96) := by
    ring
  have : 0 ≤ (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 6 + 5 * ((a + b) * (a ^ 2 + b ^ 2)) / 96) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma cosLo_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 - b ^ 2 / 2 - 5 * b ^ 4 / 96 ≤ 1 - a ^ 2 / 2 - 5 * a ^ 4 / 96 := by
  have h2 := pow_le_pow_left₀ ha hab 2
  have h4 := pow_le_pow_left₀ ha hab 4
  linarith

lemma cosUp_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    1 - b ^ 2 / 2 + 5 * b ^ 4 / 96 ≤ 1 - a ^ 2 / 2 + 5 * a ^ 4 / 96 := by
  have hb0 : 0 ≤ b := ha.trans hab
  have h2 := pow_le_pow_left₀ ha hab 2
  have hs : a ^ 2 + b ^ 2 ≤ 2 := by nlinarith
  have e : (1 - a ^ 2 / 2 + 5 * a ^ 4 / 96) - (1 - b ^ 2 / 2 + 5 * b ^ 4 / 96) =
      (b ^ 2 - a ^ 2) * (1 / 2 - 5 * (a ^ 2 + b ^ 2) / 96) := by ring
  have : 0 ≤ (b ^ 2 - a ^ 2) * (1 / 2 - 5 * (a ^ 2 + b ^ 2) / 96) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma pl_cast : ((pl : ℚ) : ℝ) = 3141592 / 1000000 := by simp only [pl]; push_cast; ring
lemma pu_cast : ((pu : ℚ) : ℝ) = 3141593 / 1000000 := by simp only [pu]; push_cast; ring

lemma pi_gt_pl : (3141592 / 1000000 : ℝ) < π := by
  have := Real.pi_gt_d6; norm_num at this ⊢; linarith
lemma pi_lt_pu : π < (3141593 / 1000000 : ℝ) := by
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith

/-- Rational enclosure of sin(π j / q) for 2 j ≤ q. -/
lemma sin_encl {q j : ℕ} (hq : 0 < q) (hj : 2 * j ≤ q) :
    0 ≤ (sLo q j : ℝ) ∧ (sLo q j : ℝ) ≤ sin (π * j / q) ∧ sin (π * j / q) ≤ (sUp q j : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hπl := pi_gt_pl
  have hπu := pi_lt_pu
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  by_cases h4 : 4 * j ≤ q
  · simp only [sLo, sUp, if_pos h4]
    push_cast
    rw [pl_cast, pu_cast]
    have h4r : 4 * (j : ℝ) ≤ q := by exact_mod_cast h4
    have hxl : 3141592 / 1000000 * (j : ℝ) / q ≤ π * j / q := by
      apply div_le_div_of_nonneg_right _ hqr.le
      exact mul_le_mul_of_nonneg_right hπl.le hj0
    have hxu : π * j / q ≤ 3141593 / 1000000 * (j : ℝ) / q := by
      apply div_le_div_of_nonneg_right _ hqr.le
      exact mul_le_mul_of_nonneg_right hπu.le hj0
    have hxu1 : 3141593 / 1000000 * (j : ℝ) / q ≤ 1 := by
      rw [div_le_one hqr]; nlinarith
    have hxl0 : 0 ≤ 3141592 / 1000000 * (j : ℝ) / q := by positivity
    have hx0 : 0 ≤ π * j / q := by positivity
    have hx1 : |π * j / q| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
    have hb := Real.sin_bound hx1
    rw [abs_le, abs_of_nonneg hx0] at hb
    refine ⟨?_, ?_, ?_⟩
    · have := polyA_mono le_rfl hxl0 (by linarith)
      linarith
    · have := polyA_mono hxl0 hxl (by linarith)
      linarith [hb.1]
    · have := polyB_mono hx0 hxu hxu1
      linarith [hb.2]
  · simp only [sLo, sUp, if_neg h4]
    push_cast [Nat.cast_sub hj]
    rw [pl_cast, pu_cast]
    have h4r : (q : ℝ) + 1 ≤ 4 * j := by exact_mod_cast (by omega : q + 1 ≤ 4 * j)
    have hj2 : 2 * (j : ℝ) ≤ q := by exact_mod_cast hj
    have hd0 : (0 : ℝ) ≤ q - 2 * j := by linarith
    have hy : sin (π * j / q) = cos (π * (q - 2 * j) / (2 * q)) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; field_simp; ring
    rw [hy]
    have hyl : 3141592 / 1000000 * ((q : ℝ) - 2 * j) / (2 * q) ≤ π * (q - 2 * j) / (2 * q) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hπl.le hd0
    have hyu : π * (q - 2 * j) / (2 * q) ≤ 3141593 / 1000000 * ((q : ℝ) - 2 * j) / (2 * q) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hπu.le hd0
    have hyu1 : 3141593 / 1000000 * ((q : ℝ) - 2 * j) / (2 * q) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hyl0 : 0 ≤ 3141592 / 1000000 * ((q : ℝ) - 2 * j) / (2 * q) := by positivity
    have hy0 : 0 ≤ π * (q - 2 * j) / (2 * q) := by positivity
    have hy1 : |π * (q - 2 * j) / (2 * q)| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
    have hb := Real.cos_bound hy1
    rw [abs_le, abs_of_nonneg hy0] at hb
    refine ⟨?_, ?_, ?_⟩
    · set u := 3141593 / 1000000 * ((q : ℝ) - 2 * j) / (2 * q)
      have hu0 : 0 ≤ u := by positivity
      have h2 : u ^ 2 ≤ 1 := by nlinarith
      have h4' : u ^ 4 ≤ 1 := by nlinarith
      linarith
    · have := cosLo_anti hy0 hyu
      linarith [hb.1]
    · have := cosUp_anti hyl0 hyl (by linarith)
      linarith [hb.2]

/-- Reduction of sin(π k / q)^2 to the reduced residue. -/
lemma sin_sq_rho {q : ℕ} (hq : 0 < q) (k : ℕ) :
    sin (π * k / q) ^ 2 = sin (π * (rho q k) / q) ^ 2 ∧ 2 * rho q k ≤ q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmod : sin (π * k / q) ^ 2 = sin (π * (k % q : ℕ) / q) ^ 2 := by
    have hk : (k : ℝ) = (k % q : ℕ) + q * (k / q : ℕ) := by
      exact_mod_cast (Nat.mod_add_div k q).symm
    rw [hk, show π * (((k % q : ℕ) : ℝ) + q * (k / q : ℕ)) / q =
      π * (k % q : ℕ) / q + (k / q : ℕ) * π by field_simp; ring]
    rw [Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (k / q) 2, pow_mul, neg_one_sq,
      one_pow, one_mul]
  refine ⟨?_, by unfold rho; omega⟩
  rw [hmod]
  unfold rho
  rcases le_total (k % q) (q - k % q) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hlt : k % q ≤ q := (Nat.mod_lt k hq).le
    rw [show π * ((q - k % q : ℕ) : ℝ) / q = π - π * (k % q : ℕ) / q by
      push_cast [Nat.cast_sub hlt]; field_simp; ring, Real.sin_pi_sub]

lemma cos_eq (q : ℕ) (m : ℕ) (X : ℝ) :
    cos ((m : ℝ) * (2 * π * X / q)) = 1 - 2 * sin (π * (m * X) / q) ^ 2 := by
  rw [show (m : ℝ) * (2 * π * X / q) = 2 * (π * (m * X) / q) by ring, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (π * (m * X) / q)]

lemma term_bound {q : ℕ} (hq : 0 < q) (n m : ℕ) (hm : 1 ≤ m) :
    |cos ((m : ℝ) * (2 * π * ((1 : ℕ) : ℝ) / q)) - cos ((m : ℝ) * (2 * π * ((n : ℝ) + 1) / q))| /
      m ≤ (term q n m : ℝ) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [cos_eq, cos_eq]
  obtain ⟨ea, ha2⟩ := sin_sq_rho hq m
  obtain ⟨eb, hb2⟩ := sin_sq_rho hq (m * (n + 1))
  have ea' : sin (π * (m * ((1 : ℕ) : ℝ)) / q) ^ 2 = sin (π * m / q) ^ 2 := by
    push_cast; ring_nf
  have eb' : sin (π * (m * ((n : ℝ) + 1)) / q) ^ 2 = sin (π * ((m * (n + 1) : ℕ) : ℝ) / q) ^ 2 := by
    push_cast; ring_nf
  rw [ea', eb', ea, eb]
  obtain ⟨la0, la1, la2⟩ := sin_encl hq ha2
  obtain ⟨lb0, lb1, lb2⟩ := sin_encl hq hb2
  set A := sin (π * (rho q m : ℕ) / q)
  set B := sin (π * (rho q (m * (n + 1)) : ℕ) / q)
  have hA1 : (sLo q (rho q m) : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ la0 la1 2
  have hA2 : A ^ 2 ≤ (sUp q (rho q m) : ℝ) ^ 2 := pow_le_pow_left₀ (la0.trans la1) la2 2
  have hB1 : (sLo q (rho q (m * (n + 1))) : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ lb0 lb1 2
  have hB2 : B ^ 2 ≤ (sUp q (rho q (m * (n + 1))) : ℝ) ^ 2 := pow_le_pow_left₀ (lb0.trans lb1) lb2 2
  simp only [term]
  push_cast
  apply div_le_div_of_nonneg_right _ hmr.le
  rw [abs_le]
  constructor
  · have := le_max_right ((sUp q (rho q (m * (n + 1))) : ℝ) ^ 2 - (sLo q (rho q m) : ℝ) ^ 2)
      ((sUp q (rho q m) : ℝ) ^ 2 - (sLo q (rho q (m * (n + 1))) : ℝ) ^ 2)
    linarith
  · have := le_max_left ((sUp q (rho q (m * (n + 1))) : ℝ) ^ 2 - (sLo q (rho q m) : ℝ) ^ 2)
      ((sUp q (rho q m) : ℝ) ^ 2 - (sLo q (rho q (m * (n + 1))) : ℝ) ^ 2)
    linarith

lemma sum_bound {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ m ∈ Icc 1 ((q - 1) / 2),
      |cos ((m : ℝ) * (2 * π * ((1 : ℕ) : ℝ) / q)) - cos ((m : ℝ) * (2 * π * ((n : ℝ) + 1) / q))| /
        m ≤ (Ksum q n : ℝ) := by
  rw [Ksum, Rat.cast_sum]
  exact sum_le_sum fun m hm => term_bound hq n m (mem_Icc.1 hm).1

/-- Series lower bound for the logarithm. -/
lemma log_ge_logLo {r : ℚ} {k : ℕ} (h1 : (2 : ℚ) ^ k ≤ r) (h2 : r < 2 ^ (k + 1)) :
    (logLo r k : ℝ) ≤ Real.log r := by
  have h1r : (2 : ℝ) ^ k ≤ r := by exact_mod_cast h1
  have h2r : (r : ℝ) < 2 * 2 ^ k := by
    have : (r : ℝ) < 2 ^ (k + 1) := by exact_mod_cast h2
    rw [pow_succ] at this; linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hr : (0 : ℝ) < r := lt_of_lt_of_le h2k h1r
  have hx0 : 0 ≤ 1 - (2 : ℝ) ^ k / r := by
    rw [sub_nonneg, div_le_one hr]; exact h1r
  have hx1 : 1 - (2 : ℝ) ^ k / r < 1 / 2 := by
    have : (1 : ℝ) / 2 < 2 ^ k / r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  have habs : |1 - (2 : ℝ) ^ k / r| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have key := Real.abs_log_sub_add_sum_range_le habs 12
  rw [abs_of_nonneg hx0, abs_le] at key
  have hlog : Real.log r = k * Real.log 2 - Real.log (1 - (1 - (2 : ℝ) ^ k / r)) := by
    rw [show (1 : ℝ) - (1 - 2 ^ k / r) = 2 ^ k / r by ring, Real.log_div h2k.ne' hr.ne',
      Real.log_pow]
    ring
  have hl2 := Real.log_two_gt_d9
  have hk : (k : ℝ) * (6931471803 / 10000000000) ≤ k * Real.log 2 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    norm_num at hl2 ⊢; linarith
  rw [hlog]
  simp only [logLo]
  push_cast
  linarith [key.2]

/-- Assembly: a successful kernel check for q gives the sharp bound. -/
theorem leaf_of_check {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq7 : 7 ≤ q) (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n)
    (hc : checkQ q = true) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  simp only [checkQ, condQb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, hall⟩ := hc
  have hN := hall n (by omega)
  simp only [checkN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hN
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hA : (logLo q (k1 q) : ℝ) ≤ Real.log q := by
    have := log_ge_logLo c1 c2
    simpa using this
  have hLr : ((Lr q : ℚ) : ℝ) ≤ logLo q (k1 q) := by exact_mod_cast c4
  have hLr1 : (1 : ℝ) ≤ (Lr q : ℝ) := by exact_mod_cast c3
  have hB2 : (logLo (Lr q) (k2 q) : ℝ) ≤ Real.log (Lr q) := log_ge_logLo c5 c6
  have hll : Real.log (Lr q) ≤ Real.log (Real.log q) :=
    Real.log_le_log (by linarith) (by linarith)
  have hBr : (Bv q : ℝ) ≤ 1 / 2 * Real.log q + Real.log (Real.log q) + 17 / 10 := by
    simp only [Bv]; push_cast; linarith
  have hBv0 : (0 : ℝ) < Bv q := by exact_mod_cast c7
  have hπ := Real.pi_pos
  have hπu : π < (pu : ℝ) := by rw [pu_cast]; exact pi_lt_pu
  have hsq := Real.sqrt_nonneg (q : ℝ)
  have hR : sqrt (q : ℝ) / π * (Bv q : ℝ) ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) :=
    mul_le_mul_of_nonneg_left hBr (by positivity)
  rcases hN with h1 | ⟨h2, h3⟩
  · exfalso
    have h1' : ((n : ℝ) * pu / Bv q) ^ 2 ≤ q := by exact_mod_cast h1
    have hs : (n : ℝ) * pu / Bv q ≤ sqrt q := Real.le_sqrt_of_sq_le h1'
    rw [div_le_iff₀ hBv0] at hs
    have : (n : ℝ) ≤ sqrt q / π * (Bv q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · have h2' : (0 : ℝ) < Bv q - Ksum q n := by exact_mod_cast h2
    have h3' : ((pu : ℝ) / (Bv q - Ksum q n)) ^ 2 ≤ q := by exact_mod_cast h3
    have hs : (pu : ℝ) / (Bv q - Ksum q n) ≤ sqrt q := Real.le_sqrt_of_sq_le h3'
    rw [div_le_iff₀ h2'] at hs
    have hfull := PVOddTrunc1122.odd_full_bound χ hχ hq7 h_odd 1 n
    have hsum := sum_bound hq0 n
    have hstep : 1 + sqrt (q : ℝ) / π * (Ksum q n : ℝ) ≤ sqrt (q : ℝ) / π * (Bv q : ℝ) := by
      have : 1 ≤ sqrt (q : ℝ) / π * ((Bv q : ℝ) - Ksum q n) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
        linarith
      linarith
    have hmid : sqrt (q : ℝ) / π * ∑ m ∈ Icc 1 ((q - 1) / 2),
        |cos ((m : ℝ) * (2 * π * ((1 : ℕ) : ℝ) / q)) -
          cos ((m : ℝ) * (2 * π * ((n : ℝ) + 1) / q))| / m ≤
        sqrt (q : ℝ) / π * (Ksum q n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith

end LeanLab.HelfgottMajor.DecompF6553Trig
