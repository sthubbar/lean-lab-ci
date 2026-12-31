import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.ZeroCount1623
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000


lemma q_rpow_base_eq_N_k7q2 (N q a : ℕ) (hq : 0 < q) (ha : 1 ≤ a) (s : ℝ) :
    (q : ℝ) ^ (-s) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s - 1) =
      (q : ℝ) * ((N * q + a : ℕ) : ℝ) ^ (-s - 1) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hpos : (0 : ℝ) < (N : ℝ) + (a : ℝ) / (q : ℝ) := by positivity
  have h1 : ((N * q + a : ℕ) : ℝ) = (q : ℝ) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) := by
    push_cast; field_simp [hq0.ne']
  rw [h1, Real.mul_rpow hq0.le hpos.le, ← mul_assoc]
  congr 1
  rw [show (q : ℝ) * (q : ℝ) ^ (-s - 1) = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-s - 1) by rw [Real.rpow_one],
    ← Real.rpow_add hq0]
  congr 1; ring

lemma q_rpow_sum_eq_N_k7q2 {q : ℕ} [NeZero q] (N : ℕ) (χ : DirichletCharacter ℂ q) (sre : ℝ) :
    (q : ℝ) ^ (-sre) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-sre - 1)) =
    (q : ℝ) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N * q + a : ℕ) : ℝ) ^ (-sre - 1)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h := q_rpow_base_eq_N_k7q2 N q a (NeZero.pos q) (Finset.mem_Icc.mp ha).1 sre
  calc
    (q : ℝ) ^ (-sre) * (‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-sre - 1))
      = ‖χ a‖ * ((q : ℝ) ^ (-sre) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-sre - 1)) := by ring
    _ = ‖χ a‖ * ((q : ℝ) * ((N * q + a : ℕ) : ℝ) ^ (-sre - 1)) := by rw [h]
    _ = (q : ℝ) * (‖χ a‖ * ((N * q + a : ℕ) : ℝ) ^ (-sre - 1)) := by ring

lemma EM2_single_eq_N_k7q2 (N q : ℕ) (hq : 0 < q) (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) :
    (q : ℂ) ^ (-s) *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12) =
    (∑ n ∈ Finset.range N, (((q * n + a : ℕ) : ℂ)) ^ (-s)) +
      (((N * q + a : ℕ) : ℂ)) ^ (-s) *
        ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
          (q : ℂ) * s / (12 * ((N * q + a : ℕ) : ℂ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmul_cpow : ∀ (x : ℝ), 0 < x → ∀ (z : ℂ),
      ((q : ℂ) * (x : ℂ)) ^ z = (q : ℂ) ^ z * (x : ℂ) ^ z := by
    intro x hx z
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.mul_cpow_ofReal_nonneg hq0.le hx.le z
  have hterm : ∀ n : ℕ, (q : ℂ) ^ (-s) * ((n : ℂ) + (a : ℂ) / q) ^ (-s) =
      (((q * n + a : ℕ) : ℂ)) ^ (-s) := by
    intro n
    have hx : (0 : ℝ) < (n : ℝ) + (a : ℝ) / (q : ℝ) := by positivity
    have heq : ((q * n + a : ℕ) : ℂ) = (q : ℂ) * ((((n : ℝ) + (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [hqC]
    rw [heq, hmul_cpow _ hx (-s)]
    congr 2; push_cast; ring
  have hNpos : (0 : ℝ) < (N : ℝ) + (a : ℝ) / (q : ℝ) := by positivity
  have hMeq : ((N * q + a : ℕ) : ℂ) = (q : ℂ) * ((((N : ℝ) + (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
    push_cast; field_simp [hqC]
  have hMne : ((N * q + a : ℕ) : ℂ) ≠ 0 := by
    have : 0 < N * q + a := by omega
    exact_mod_cast this.ne'
  have hM1 : (q : ℂ) ^ (-s) * ((N : ℂ) + (a : ℂ) / q) ^ (-s) = (((N * q + a : ℕ) : ℂ)) ^ (-s) := by
    rw [hMeq, hmul_cpow _ hNpos (-s)]; congr 2; push_cast; ring
  have hM1s : ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) =
      ((N : ℂ) + (a : ℂ) / q) * ((N : ℂ) + (a : ℂ) / q) ^ (-s) := by
    have hne : ((N : ℂ) + (a : ℂ) / q) ≠ 0 := by
      rw [show ((N : ℂ) + (a : ℂ) / q) = ((((N : ℝ) + (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr hNpos.ne'
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
  have hMneg1 : ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) =
      ((N : ℂ) + (a : ℂ) / q) ^ (-s) / ((N : ℂ) + (a : ℂ) / q) := by
    have hne : ((N : ℂ) + (a : ℂ) / q) ≠ 0 := by
      rw [show ((N : ℂ) + (a : ℂ) / q) = ((((N : ℝ) + (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr hNpos.ne'
    rw [show (-s - 1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
    ring
  have hNa : ((N : ℂ) + (a : ℂ) / q) = ((N * q + a : ℕ) : ℂ) / (q : ℂ) := by
    push_cast; field_simp [hqC]
  have hsum : (q : ℂ) ^ (-s) * ∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s) =
      ∑ n ∈ Finset.range N, (((q * n + a : ℕ) : ℂ)) ^ (-s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => hterm n
  rw [mul_add, mul_add, mul_add, hsum, add_assoc, add_assoc]
  congr 1
  rw [hM1s, hMneg1]
  have hpart1 : (q : ℂ) ^ (-s) * (((N : ℂ) + (a : ℂ) / q) * ((N : ℂ) + (a : ℂ) / q) ^ (-s) / (s - 1)) =
      (((N * q + a : ℕ) : ℂ)) ^ (-s) * ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹) := by
    rw [← hM1, hNa, div_eq_mul_inv]; ring
  have hpart2 : (q : ℂ) ^ (-s) * (((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2) =
      (((N * q + a : ℕ) : ℂ)) ^ (-s) * (1 / 2) := by
    rw [← hM1]; ring
  have hpart3 : (q : ℂ) ^ (-s) * (s * (((N : ℂ) + (a : ℂ) / q) ^ (-s) / ((N : ℂ) + (a : ℂ) / q)) / 12) =
      (((N * q + a : ℕ) : ℂ)) ^ (-s) * ((q : ℂ) * s / (12 * ((N * q + a : ℕ) : ℂ))) := by
    rw [← hM1, hNa]
    field_simp [hqC, hMne]
  rw [hpart1, hpart2, hpart3]; ring

lemma sqrt3_div_2_approx_k7q2 :
    |Real.sqrt 3 / 2 - ((866025403 / 1000000000 : ℚ) : ℝ)| ≤ 1 / 100000000 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : (866025403 / 1000000000 : ℝ) ≤ Real.sqrt 3 / 2 := by nlinarith
  have hhi : Real.sqrt 3 / 2 ≤ (866025403 / 1000000000 : ℝ) + 1 / 100000000 := by nlinarith
  rw [abs_le]
  push_cast
  constructor <;> linarith

lemma sixth_root_cases_k7q2 (u : ℂ) (hu6 : u ^ 6 = 1) (hu1 : u ≠ 1) :
    u = 1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∨
    u = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∨
    u = -1 ∨
    u = -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∨
    u = 1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hfac : (u - 1) * (u + 1) * (u ^ 2 - u + 1) * (u ^ 2 + u + 1) = 0 := by
    linear_combination hu6
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hsq3 : (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = -3 / 4 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc
      (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
        = ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by push_cast; ring
      _ = 3 / 4 * (-1) := by rw [h3, Complex.I_sq]
      _ = -3 / 4 := by ring
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 hne
      · right; right; left; linear_combination h2
    · have hsq : (u - 1 / 2) ^ 2 = (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
        rw [hsq3]; linear_combination h3
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; linear_combination h
      · right; right; right; right; linear_combination h
  · have hsq : (u + 1 / 2) ^ 2 = (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [hsq3]; linear_combination h4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · right; left; linear_combination h
    · right; right; right; left; linear_combination h

lemma norm_sub_sqrt3_half_I_le_k7q2 (a b : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(((a : ℂ) + s * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) -
      ((a : ℂ) + s * (((866025403 / 1000000000 : ℚ) : ℝ) : ℂ) * Complex.I))‖ ≤ 1 / 100000000 := by
  have heq : (((a : ℂ) + s * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) -
      ((a : ℂ) + s * (((866025403 / 1000000000 : ℚ) : ℝ) : ℂ) * Complex.I)) =
      (s : ℂ) * (((Real.sqrt 3 / 2 - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hs1, one_mul]
  exact sqrt3_div_2_approx_k7q2

lemma norm_cell_le_gen_k7q2 (s : ℂ) (σ t dσ dt rc : ℚ)
    (hrc : 0 ≤ rc) (hsq : dσ ^ 2 + dt ^ 2 ≤ rc ^ 2)
    (hre0 : (σ : ℝ) - (dσ : ℝ) ≤ s.re) (hre1 : s.re ≤ (σ : ℝ) + (dσ : ℝ))
    (him0 : (t : ℝ) - (dt : ℝ) ≤ s.im) (him1 : s.im ≤ (t : ℝ) + (dt : ℝ)) :
    ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (rc : ℝ) := by
  let z : ℂ := s - ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hre : |z.re| ≤ (dσ : ℝ) := by
    have h : z.re = s.re - (σ : ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have him : |z.im| ≤ (dt : ℝ) := by
    have h : z.im = s.im - (t : ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have hsqR : (dσ : ℝ) ^ 2 + (dt : ℝ) ^ 2 ≤ (rc : ℝ) ^ 2 := by exact_mod_cast hsq
  have hrc0 : (0 : ℝ) ≤ (rc : ℝ) := by exact_mod_cast hrc
  have hzsq : ‖z‖ ^ 2 ≤ (rc : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : z.re ^ 2 ≤ (dσ : ℝ) ^ 2 := by nlinarith [abs_le.mp hre]
    have h2 : z.im ^ 2 ≤ (dt : ℝ) ^ 2 := by nlinarith [abs_le.mp him]
    nlinarith
  nlinarith [sq_nonneg (‖z‖ - (rc : ℝ)), hzsq, norm_nonneg z, hrc0]

lemma exp_poly_error_small_k7q2 (z : ℂ) (hz : ‖z‖ ≤ 190 / 1000) :
    ‖Complex.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ)‖ ≤ 1 / 1000000 := by
  have h := Complex.exp_bound (x := z) (by linarith) (n := 9) (by decide)
  refine h.trans ?_
  have hzpow : ‖z‖ ^ 9 ≤ (190 / 1000 : ℝ) ^ 9 := pow_le_pow_left₀ (norm_nonneg z) hz 9
  have hcoef : ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ))⁻¹))) ≤
      1 / 300000 := by norm_num [Nat.factorial]
  calc
    ‖z‖ ^ 9 * ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9 : ℕ) : ℝ))⁻¹)))
      ≤ (190 / 1000 : ℝ) ^ 9 * (1 / 300000) :=
        mul_le_mul hzpow hcoef (by positivity) (by positivity)
    _ ≤ 1 / 1000000 := by norm_num

lemma power_term_error_sharp_k7q2 (b : ℕ) (hb1 : 1 ≤ b) (s0 w : ℂ) (hs0 : 0 ≤ s0.re)
    (hw : ‖w‖ ≤ 72 / 1000) (B : ℂ) (hB : ‖(b : ℂ) ^ (-s0) - B‖ ≤ 1 / 50000)
    (l : ℝ) (hl : |Real.log b - l| ≤ 1 / 100000) (hl3 : |l| ≤ 5)
    (epow : ℝ) (hepow : ‖Complex.exp (-w * (l : ℂ)) -
      ∑ m ∈ Finset.range 9, (-w * (l : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤ epow) :
    ‖(b : ℂ) ^ (-(s0 + w)) - B * (∑ m ∈ Finset.range 9, (-w * (l : ℂ)) ^ m / (m.factorial : ℂ))‖ ≤
      1 / 100000 + epow + (1 / 50000) * (17 / 10) := by
  have hb : 0 < b := by omega
  have hbase_norm : ‖(b : ℂ) ^ (-s0)‖ ≤ 1 := nat_cpow_norm_le_one_z4q7 b hb1 s0 hs0
  set E : ℂ := Complex.exp (-w * (Real.log b : ℂ))
  set E0 : ℂ := Complex.exp (-w * (l : ℂ))
  set P : ℂ := ∑ m ∈ Finset.range 9, (-w * (l : ℂ)) ^ m / (m.factorial : ℂ)
  have hlip : ‖E - E0‖ ≤ 1 / 100000 := exp_lip_le_z4q7 w (Real.log b) l hw hl hl3
  have hPnorm : ‖P‖ ≤ 17 / 10 := E8_norm_le_z4q7 w hw l hl3
  have hsplit : (b : ℂ) ^ (-(s0 + w)) - B * P =
      (b : ℂ) ^ (-s0) * (E - E0) + (b : ℂ) ^ (-s0) * (E0 - P) + ((b : ℂ) ^ (-s0) - B) * P := by
    rw [nat_cpow_split_z4q7 b hb s0 w]; dsimp only [E, E0, P]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc
    ‖(b : ℂ) ^ (-s0) * (E - E0)‖ + ‖(b : ℂ) ^ (-s0) * (E0 - P)‖ + ‖((b : ℂ) ^ (-s0) - B) * P‖
      ≤ 1 * (1 / 100000) + 1 * epow + (1 / 50000) * (17 / 10) := by
        rw [norm_mul, norm_mul, norm_mul]
        have he0 : 0 ≤ epow := le_trans (norm_nonneg _) hepow
        gcongr
    _ = 1 / 100000 + epow + (1 / 50000) * (17 / 10) := by ring


lemma weight_approx_diff_le_k7q2 (N q : ℕ) (hN1 : 1 ≤ N) (hN8 : N ≤ 8) (hq2 : 2 ≤ q) (hq13 : q ≤ 13)
    (χ : DirichletCharacter ℂ q) (w : ℕ → ℚ × ℚ)
    (hrow : ∀ a ∈ (Finset.Icc 1 (q - 1) : Finset ℕ),
      ‖χ a - (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000)
    (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) :
    let Ta : ℕ → ℂ := fun a =>
      (Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s))) +
      (((N * q + a : ℕ) : ℂ) ^ (-s)) *
        ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
          (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))
    ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a) -
      (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a =>
        (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)‖ ≤ 1 / 100000 := by
  intro Ta
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [← Finset.sum_sub_distrib]
  have hTa : ∀ a ∈ Finset.Icc 1 (q - 1), ‖Ta a‖ ≤ 25 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hsre0' : 0 ≤ s.re := by linarith
    have hqpos : 0 < q := by omega
    have hsum_le : ‖(Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s)))‖ ≤ (N : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ n ∈ Finset.range N, ‖(((q * n + a : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => nat_cpow_norm_le_one_z4q7 (q * n + a) (by omega) s hsre0'
        _ = (N : ℝ) := by simp
    have hMnorm : ‖(((N * q + a : ℕ) : ℂ) ^ (-s))‖ ≤ 1 :=
      nat_cpow_norm_le_one_z4q7 (N * q + a) (by omega) s hsre0'
    have hAnorm : ‖(((N * q + a : ℕ) : ℂ) / (q : ℂ))‖ ≤ (N : ℝ) + 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ hq0]
      have hle : (N * q + a : ℕ) ≤ (N + 1) * q := by
        have haq' : a ≤ q := by omega
        calc N * q + a ≤ N * q + q := Nat.add_le_add_left haq' (N * q)
          _ = (N + 1) * q := by ring
      have hcast : ((N * q + a : ℕ) : ℝ) ≤ (((N + 1) * q : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hcast
      have hL : ((N * q + a : ℕ) : ℝ) = (N : ℝ) * (q : ℝ) + (a : ℝ) := by push_cast; ring
      push_cast at hcast
      linarith
    have hxnorm : (1 : ℝ) ≤ ‖s - 1‖ := by
      have h := Complex.im_le_norm (s - 1)
      have h' : s.im ≤ ‖s - 1‖ := by simpa using h
      linarith
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ hxnorm
    have hsnorm : ‖s‖ ≤ 6 := by
      have hsq : ‖s‖ ^ 2 ≤ 36 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : s.re ^ 2 ≤ 1 := by nlinarith
        have h2 : s.im ^ 2 ≤ (57 / 10) ^ 2 := by nlinarith [sq_nonneg (s.im - 57 / 10)]
        nlinarith
      nlinarith [norm_nonneg s]
    have hBnorm : ‖(q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ)))‖ ≤ 1 / 2 := by
      have hMge : (q : ℝ) ≤ ((N * q + a : ℕ) : ℝ) := by
        have : q ≤ N * q + a := by
          have hNq : q ≤ N * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        exact_mod_cast this
      have hden : ‖(12 : ℂ) * (((N * q + a : ℕ) : ℂ))‖ = 12 * ((N * q + a : ℕ) : ℝ) := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      rw [norm_div, norm_mul, Complex.norm_natCast, hden]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg s, hMge, hsnorm]
    have hR : ‖((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))‖ ≤ (N : ℝ) + 5 := by
      have h1 : ‖((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹)‖ ≤ (N : ℝ) + 1 := by
        rw [norm_mul]
        calc
          ‖(((N * q + a : ℕ) : ℂ) / (q : ℂ))‖ * ‖(s - 1)⁻¹‖
            ≤ ((N : ℝ) + 1) * 1 := mul_le_mul hAnorm hinv (norm_nonneg _) (by positivity)
          _ = (N : ℝ) + 1 := mul_one _
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc
        ‖((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))‖
          ≤ ‖((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2)‖ +
            ‖(q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ)))‖ := norm_add_le _ _
        _ ≤ (‖((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹)‖ + ‖(1 / 2 : ℂ)‖) +
            ‖(q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ)))‖ := by
              linarith [norm_add_le ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹) (1 / 2 : ℂ)]
        _ ≤ (N : ℝ) + 5 := by linarith
    have hN8R : (N : ℝ) ≤ 8 := by exact_mod_cast hN8
    calc
      ‖Ta a‖ ≤ ‖(Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s)))‖ +
          ‖(((N * q + a : ℕ) : ℂ) ^ (-s)) *
            ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
              (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))‖ := norm_add_le _ _
      _ ≤ (N : ℝ) + 1 * ((N : ℝ) + 5) := by
            rw [norm_mul]
            exact add_le_add hsum_le (mul_le_mul hMnorm hR (norm_nonneg _) (by positivity))
      _ ≤ 25 := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ a ∈ Finset.Icc 1 (q - 1),
        ‖χ a * Ta a - (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a‖
      ≤ ∑ _a ∈ Finset.Icc 1 (q - 1), (25 / 100000000 : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← sub_mul, norm_mul]
        calc
          ‖χ a - (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ * ‖Ta a‖
            ≤ (1 / 100000000 : ℝ) * 25 :=
              mul_le_mul (hrow a ha) (hTa a ha) (norm_nonneg _) (by norm_num)
          _ = 25 / 100000000 := by ring
    _ ≤ 1 / 100000 := by
        calc (∑ _a ∈ Finset.Icc 1 (q - 1), (25 / 100000000 : ℝ))
            = (((q - 1 : ℕ)) : ℝ) * (25 / 100000000) := by simp
          _ ≤ 12 * (25 / 100000000) := by
              apply mul_le_mul_of_nonneg_right _ (by norm_num)
              have : q - 1 ≤ 12 := by omega
              exact_mod_cast this
          _ ≤ 1 / 100000 := by norm_num


lemma R_taylor_tail_k7q2 (N q a : ℕ) (hN : N ≤ 8) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a ≤ q) (σ t : ℚ)
    (ht1 : 1 ≤ t) (w : ℂ) (hw : ‖w‖ ≤ 72 / 1000) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let M : ℕ := N * q + a
    let A : ℂ := (M : ℂ) / (q : ℂ)
    let B : ℂ := (q : ℂ) / (12 * (M : ℂ))
    let x : ℂ := s0 - 1
    let Rpoly : ℂ := A * (∑ j ∈ Finset.range 9, (-w) ^ j / x ^ (j + 1)) + 1 / 2 + B * (s0 + w)
    ‖(A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly‖ ≤ 1 / 1000000 := by
  intro s0 M A B x Rpoly
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqN : (0 : ℕ) < q := by omega
  have hx : x ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp [x, s0] at him
    have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hxge : (1 : ℝ) ≤ ‖x‖ := by
    have hsq : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : x.re = (σ : ℝ) - 1 := by simp [x, s0]
      have him : x.im = (t : ℝ) := by simp [x, s0]
      rw [hre, him]
      have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith [sq_nonneg ((σ : ℝ) - 1)]
    nlinarith [norm_nonneg x]
  have hxwge : (9 / 10 : ℝ) ≤ ‖x + w‖ := by
    have h := norm_add_le (x + w) (-w); rw [add_neg_cancel_right, norm_neg] at h; linarith
  have hxw : x + w ≠ 0 := by
    intro h; rw [h, norm_zero] at hxwge; norm_num at hxwge
  have hAnorm : ‖A‖ ≤ 9 := by
    simp only [A]; rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ hq0]
    have hle : (M : ℕ) ≤ 9 * q := by
      dsimp only [M]
      calc N * q + a ≤ N * q + q := Nat.add_le_add_left haq _
        _ = (N + 1) * q := by ring
        _ ≤ 9 * q := Nat.mul_le_mul_right q (by omega)
    have hcast : (M : ℝ) ≤ 9 * (q : ℝ) := by
      have : ((M : ℕ) : ℝ) ≤ ((9 * q : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this; exact this
    linarith
  have hdiff : (A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly =
      A * ((x + w)⁻¹ - ∑ j ∈ Finset.range 9, (-w) ^ j / x ^ (j + 1)) := by
    have hxw' : s0 + w - 1 = x + w := by simp [x, s0]; ring
    rw [hxw']; dsimp only [Rpoly]; ring
  rw [hdiff, geom_tail_z4q7 x w hx hxw 8]
  have hquotnorm : ‖(-w) ^ 9 / (x ^ 9 * (x + w))‖ = ‖w‖ ^ 9 / (‖x‖ ^ 9 * ‖x + w‖) := by
    simp only [norm_div, norm_pow, norm_mul, norm_neg]
  have hwpow : ‖w‖ ^ 9 ≤ (72 / 1000) ^ 9 := pow_le_pow_left₀ (norm_nonneg w) hw 9
  have hxpow : (1 : ℝ) ^ 9 ≤ ‖x‖ ^ 9 := pow_le_pow_left₀ (by norm_num) hxge 9
  have hden : (1 : ℝ) ^ 9 * (9 / 10) ≤ ‖x‖ ^ 9 * ‖x + w‖ :=
    mul_le_mul hxpow hxwge (by norm_num) (by positivity)
  have hnumden : ‖w‖ ^ 9 / (‖x‖ ^ 9 * ‖x + w‖) ≤
      (72 / 1000) ^ 9 / ((1 : ℝ) ^ 9 * (9 / 10)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul hwpow hden (by positivity) (by positivity)
  have hnum : ‖A * ((-w) ^ 9 / (x ^ 9 * (x + w)))‖ ≤
      (9 : ℝ) * ((72 / 1000) ^ 9 / ((1 : ℝ) ^ 9 * (9 / 10))) := by
    rw [norm_mul, hquotnorm]; exact mul_le_mul hAnorm hnumden (by positivity) (by norm_num)
  exact hnum.trans (by norm_num)


lemma Rcomplex_norm_le_k7q2 (N q a : ℕ) (hN1 : 1 ≤ N) (hN8 : N ≤ 8) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a ≤ q)
    {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) :
    ‖((N * q + a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
      (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ)))‖ ≤ 10 := by
  set M : ℕ := N * q + a
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hAnorm : ‖((M : ℂ) / (q : ℂ))‖ ≤ 9 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ hq0]
    have hle : M ≤ 9 * q := by
      change N * q + a ≤ 9 * q
      calc N * q + a ≤ N * q + q := Nat.add_le_add_left haq _
        _ = (N + 1) * q := by ring
        _ ≤ 9 * q := Nat.mul_le_mul_right q (by omega)
    have hcast : ((M : ℕ) : ℝ) ≤ ((9 * q : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hcast; linarith
  have hxnorm : (1 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.im_le_norm (s - 1); have h' : s.im ≤ ‖s - 1‖ := by simpa using h
    linarith
  have hsnorm : ‖s‖ ≤ 6 := by
    have hsq : ‖s‖ ^ 2 ≤ 36 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : s.re ^ 2 ≤ 1 := by nlinarith
      have h2 : s.im ^ 2 ≤ (57 / 10) ^ 2 := by nlinarith [sq_nonneg (s.im - 57 / 10)]
      nlinarith
    nlinarith [norm_nonneg s]
  have h1 : ‖((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹‖ ≤ 9 := by
    rw [norm_mul, norm_inv]
    have hinv : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxnorm
    calc
      ‖((M : ℂ) / (q : ℂ))‖ * ‖s - 1‖⁻¹ ≤ 9 * 1 := mul_le_mul hAnorm hinv (by positivity) (by norm_num)
      _ = 9 := mul_one 9
  have h2 : ‖(q : ℂ) * s / (12 * (M : ℂ))‖ ≤ 1 / 2 := by
    have hMge : (q : ℝ) ≤ (M : ℝ) := by
      have : q ≤ N * q + a := by
        have hNq : q ≤ N * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      exact_mod_cast this
    have hden : ‖(12 : ℂ) * (M : ℂ)‖ = 12 * (M : ℝ) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    rw [norm_div, norm_mul, Complex.norm_natCast, hden]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg s, hMge, hsnorm]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc
    ‖((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))‖
      ≤ ‖((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2‖ + ‖(q : ℂ) * s / (12 * (M : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖(q : ℂ) * s / (12 * (M : ℂ))‖ := by
        linarith [norm_add_le (((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹) (1 / 2 : ℂ)]
    _ ≤ 10 := by linarith


lemma Rcoef_spec_k7q2 (N q : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := N*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((N*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((N*q+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_z4q7 z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((N*q+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((N*q+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((N*q+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((N*q+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : ((((N * (q:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-(((N * (q:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring

lemma Tcoef_spec_k7q2 (N q : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := N*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.range N).sum f
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (N*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (N*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range N).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (N*q+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (N*q+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sum3 Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 r z
  have Hsum3 : ∀ f : ℕ → ℚ × ℚ, TC (sum3 f) = ∑ n ∈ Finset.range N, TC (f n) := by intro f; dsimp only [sum3]; exact pair_sum_toC_z4q7 (Finset.range N) f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by intro sf f; dsimp only [TC]; exact pair_sum_toC_z4q7 sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range N).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range N).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from Hsum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (N*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (N*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))


lemma R_poly2_k7q2 (N q a : ℕ) (hq : 0 < q) (s0 w : ℂ) (hx : s0 - 1 ≠ 0) :
    let A : ℂ := ((N * q + a : ℕ) : ℂ) / (q : ℂ)
    let B : ℂ := (q : ℂ) / (12 * ((N * q + a : ℕ) : ℂ))
    let g : ℕ → ℂ := fun j =>
      if j = 0 then A * (s0 - 1)⁻¹ + 1 / 2 + B * s0
      else if j = 1 then -A * ((s0 - 1) ^ 2)⁻¹ + B
      else ((-1 : ℂ) ^ j) * A * ((s0 - 1) ^ (j + 1))⁻¹
    A * ((Finset.range 9).sum (fun j => (-w) ^ j / ((s0 - 1) ^ (j + 1)))) + 1 / 2 + B * (s0 + w)
      = (Finset.range 9).sum (fun j => g j * w ^ j) := by
  intro A B g
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g]
  norm_num
  field_simp [hx]
  ring


lemma poly_extract_k7q2 (N q : ℕ) (hq : 0 < q) (σ t : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.range N).sum f
    let sumQ : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.Icc 1 (q - 1)).sum f
    let Rcoef : ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun σ t a j => let M := N*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let Tcoef : (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (N*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (N*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef σ t a j)))
    let Acoef : (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun w B σ t k => sumQ fun a => gmul (w a) (Tcoef B σ t k a)
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let wc : ℂ := s - s0
    (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * (
      (Finset.range N).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
      + TC (B (N*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (N*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
        * ((((N*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((N*q+a:ℕ):ℂ))) * s)))
    = (Finset.range 17).sum (fun k => TC (Acoef w B σ t k) * wc^k) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv logC sum3 sumQ Rcoef Tcoef Acoef s0 wc; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have HsumQ : ∀ (f : ℕ → ℚ × ℚ), TC (sumQ f) = (Finset.Icc 1 (q - 1)).sum (fun a => TC (f a)) := by
    intro f; dsimp only [TC, sumQ]; exact pair_sum_toC_z4q7 (Finset.Icc 1 (q - 1)) f
  have hRnz : s0 - 1 ≠ 0 := by simpa [s0] using hx
  let lC : ℕ → ℂ := fun n => ((logC n : ℚ) : ℂ); let e : ℕ → ℕ → ℂ := fun n m => ((-1:ℂ)^m * (lC n)^m) / ((m.factorial : ℕ) : ℂ); let g : ℕ → ℕ → ℂ := fun a j =>
    let A : ℂ := ((N*q+a:ℕ):ℂ)/(q:ℂ); let Bc : ℂ := (q:ℂ)/(12*((N*q+a:ℕ):ℂ))
    if j = 0 then A*(s0-1)⁻¹ + 1/2 + Bc*s0
    else if j = 1 then -(A)*((s0-1)^2)⁻¹ + Bc
    else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
  let E : ℕ → ℂ := fun n => (Finset.range 9).sum (fun m => e n m * wc^m); let Ra : ℕ → ℂ := fun a =>
    (((N*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1))))
      + 1/2 + ((q:ℂ)/(12*((N*q+a:ℕ):ℂ))) * s
  have hE : ∀ n : ℕ, (Finset.range 9).sum (fun m => (-wc * lC n)^m / (m.factorial : ℂ)) = E n := by
    intro n; dsimp only [E, e]; exact E_poly2_z4q7 (lC n) wc
  have hRa : ∀ a : ℕ, Ra a = (Finset.range 9).sum (fun j => g a j * wc^j) := by
    intro a; have hs_eq : s = s0 + wc := by simp [wc]
    dsimp only [Ra, g]; rw [hs_eq]; simpa [g] using R_poly2_k7q2 N q a (by omega) s0 wc hRnz
  have hRspec : ∀ a j : ℕ, j ≤ 8 → TC (Rcoef σ t a j) = g a j := by
    intro a j hj; have h := Rcoef_spec_k7q2 N q hq σ t hx a j; simpa [TC, g, s0, Rcoef, gadd, gsub, gmul, gscale, gpow, ginv, gdiv] using h
  have hTspec : ∀ k a : ℕ, TC (Tcoef B σ t k a) =
      (if k ≤ 8 then (Finset.range N).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0)
      + TC (B (N*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (N*q+a) (k-j) * TC (Rcoef σ t a j))) := by
    intro k a; have h := Tcoef_spec_k7q2 N q hq B σ t logC k a; simpa only [TC, e, lC] using h
  have hsingle : ∀ a ∈ Finset.Icc 1 (q - 1),
      ((Finset.range N).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (q*n+a))^m / (m.factorial : ℂ)))))
      + TC (B (N*q+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (N*q+a))^m / (m.factorial : ℂ))) * Ra a
      = (Finset.range 17).sum (fun k => TC (Tcoef B σ t k a) * wc^k) := by
    intro a ha; simp only [hE]; rw [hRa a]; have hsum1 : (Finset.range N).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
        = (Finset.range 9).sum (fun m => ((Finset.range N).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) * wc^m) := by
      calc (Finset.range N).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
          = (Finset.range N).sum (fun n => (Finset.range 9).sum (fun m => TC (B (q*n+a)) * e (q*n+a) m * wc^m)) := by
              refine Finset.sum_congr rfl ?_; intro n hn; dsimp only [E]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro m hm; ring
        _ = (Finset.range 9).sum (fun m => (Finset.range N).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m) * wc^m) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro m hm; rw [Finset.sum_mul]
    have hprod : E (N*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (N*q+a) (k-j) * g a j)) * wc^k) := by
      have hEdef : E (N*q+a) = (Finset.range 9).sum (fun m => e (N*q+a) m * wc^m) := rfl; rw [hEdef]; exact conv9_z4q7 (e (N*q+a)) (g a) wc
    have hL : ((Finset.range N).sum (fun n => TC (B (q*n+a)) * E (q*n+a)))
        + TC (B (N*q+a)) * E (N*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => (
            (if k ≤ 8 then (Finset.range N).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
            + TC (B (N*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (N*q+a) (k-j) * g a j))) * wc^k) := by
      rw [hsum1, sum9_17_z4q7 (fun m => (Finset.range N).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) wc]; rw [mul_assoc, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl ?_; intro k hk; ring
    rw [hL]; refine Finset.sum_congr rfl ?_; intro k hk; rw [hTspec k a]; have hfirst : (if k ≤ 8 then (Finset.range N).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
        = (if k ≤ 8 then (Finset.range N).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0) := by
      by_cases hk8 : k ≤ 8
      · simp only [hk8, if_true]
        refine Finset.sum_congr rfl ?_; intro n hn; ring
      · simp only [hk8, if_false]
    rw [← hfirst]; have hX : TC (B (N*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (N*q+a) (k-j) * g a j))
        = TC (B (N*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (N*q+a) (k-j) * TC (Rcoef σ t a j))) := by
      congr 1; refine Finset.sum_congr rfl ?_; intro j hj; rw [hRspec a j (by
        have hjI := Finset.mem_Icc.mp hj; exact le_trans hjI.2 (min_le_right _ _))]
    rw [hX]
  have hAcoef : ∀ k : ℕ, TC (Acoef w B σ t k) = (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TC (Tcoef B σ t k a)) := by
    intro k; dsimp only [Acoef]; rw [HsumQ (fun a => gmul (w a) (Tcoef B σ t k a))]; refine Finset.sum_congr rfl ?_; intro a ha; exact Hmul (w a) (Tcoef B σ t k a)
  calc (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * (
        (Finset.range N).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
        + TC (B (N*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (N*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
          * ((((N*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((N*q+a:ℕ):ℂ))) * s)))
      = (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * (Finset.range 17).sum (fun k => TC (Tcoef B σ t k a) * wc^k)) := by
        refine Finset.sum_congr rfl ?_; intro a ha; have h := hsingle a ha; dsimp only [lC] at h; rw [h]
    _ = (Finset.range 17).sum (fun k => (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TC (Tcoef B σ t k a)) * wc^k) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intro a ha; ring
    _ = (Finset.range 17).sum (fun k => TC (Acoef w B σ t k) * wc^k) := by
        refine Finset.sum_congr rfl ?_; intro k hk; rw [hAcoef k]

lemma EM2_error_le_Eb_k7q2 (N q : ℕ) (hq2 : 2 ≤ q) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im)
    (σ t dσ dt Tb Cσ sumU : ℚ) (hsimTb : s.im ≤ (Tb : ℝ))
    (hσc1 : s.re ≤ (σ : ℝ) + (dσ : ℝ)) (htc1 : s.im ≤ (t : ℝ) + (dt : ℝ))
    (hCσ : 1 / (s.re + 1) ≤ (Cσ : ℝ)) (hsumU0 : 0 ≤ (sumU : ℝ))
    (hsumU : (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) ≤
      (q : ℝ) * (sumU : ℝ)) :
    ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) / (s.re + 1) ≤
      ((((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
        (q : ℚ) * sumU * Cσ : ℚ) : ℝ) := by
  let smaxR : ℝ := ((min 1 (σ + dσ) : ℚ) : ℝ)
  let tmaxR : ℝ := ((min (t + dt) Tb : ℚ) : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hsmax : s.re ≤ smaxR := by
    dsimp only [smaxR]; rw [Rat.cast_min]; push_cast; exact le_min hsre1 hσc1
  have htmax : s.im ≤ tmaxR := by
    dsimp only [tmaxR]; rw [Rat.cast_min]; push_cast; exact le_min htc1 hsimTb
  have hnorm_s : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_sp1 : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsre_nonneg : 0 ≤ s.re := by linarith
  have hsim_nonneg : 0 ≤ s.im := by linarith
  have hre_sq : s.re ^ 2 ≤ smaxR ^ 2 := pow_le_pow_left₀ hsre_nonneg hsmax 2
  have him_sq : s.im ^ 2 ≤ tmaxR ^ 2 := pow_le_pow_left₀ hsim_nonneg htmax 2
  have hre1_le : s.re + 1 ≤ smaxR + 1 := by linarith
  have hre1_sq : (s.re + 1) ^ 2 ≤ (smaxR + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hre1_le 2
  have hprod : ‖s‖ * ‖s + 1‖ ≤ smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖), hnorm_s, hnorm_sp1, hre_sq, him_sq, hre1_sq,
      norm_nonneg s, norm_nonneg (s + 1)]
  have hA : ‖s‖ * ‖s + 1‖ / 12 ≤ (smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12 := by linarith
  have hB0 : 0 ≤ (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) := by
    apply mul_nonneg (Real.rpow_nonneg hqpos.le _)
    apply Finset.sum_nonneg; intro a _
    apply mul_nonneg (norm_nonneg _)
    apply Real.rpow_nonneg
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hqinv : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := div_nonneg ha0 hqpos.le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hC0 : 0 ≤ 1 / (s.re + 1) := by positivity
  have hstep : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) / (s.re + 1) =
      (‖s‖ * ‖s + 1‖ / 12) *
      ((q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1))) *
      (1 / (s.re + 1)) := by ring
  rw [hstep]
  have hAcoef0 : 0 ≤ (smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12 := by
    have hsmax0 : 0 ≤ smaxR := by linarith [hsmax, hsre0]
    have htmax0 : 0 ≤ tmaxR := by linarith [htmax, hsim0]
    nlinarith [sq_nonneg smaxR, sq_nonneg tmaxR]
  have hmul1 : (‖s‖ * ‖s + 1‖ / 12) *
      ((q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1))) ≤
      ((smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12) * ((q : ℝ) * (sumU : ℝ)) := by
    exact mul_le_mul hA hsumU hB0 hAcoef0
  have hmul2 : ((smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12) * ((q : ℝ) * (sumU : ℝ)) *
      (1 / (s.re + 1)) ≤
      ((smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12) * ((q : ℝ) * (sumU : ℝ)) * (Cσ : ℝ) := by
    apply mul_le_mul_of_nonneg_left hCσ
    exact mul_nonneg hAcoef0 (mul_nonneg hqpos.le hsumU0)
  have hfinal : ((((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
      (q : ℚ) * sumU * Cσ : ℚ) : ℝ) =
      ((smaxR ^ 2 + smaxR + 1 / 2 + tmaxR ^ 2) / 12) * ((q : ℝ) * (sumU : ℝ)) * (Cσ : ℝ) := by
    dsimp only [smaxR, tmaxR]; rw [Rat.cast_min, Rat.cast_min]; push_cast; ring
  rw [hfinal]
  exact (mul_le_mul_of_nonneg_right hmul1 hC0).trans hmul2

lemma grid_point_bound_k7q2 (N q : ℕ) (hN1 : 1 ≤ N) (hN8 : N ≤ 8) (hq2 : 2 ≤ q) (hq13 : q ≤ 13) (hNq : (N + 1) * q ≤ 65) (σ t dσ dt rc ep Tb Cσ sumU : ℚ)
    (B w : ℕ → ℚ × ℚ) (s : ℂ)
    (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 ≤ s.im) (hsimTb : s.im ≤ (Tb : ℝ)) (hsim57 : s.im ≤ 57 / 10)
    (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10)
    (hrc0 : 0 ≤ rc) (hrc72 : rc ≤ 72 / 1000)
    (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (rc : ℝ))
    (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hB1 : B 1 = (1, 0))
    (hwnorm : ∀ a ∈ Finset.Icc 1 (q - 1), ‖(((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1)
    (hep : (rc ≤ 38 / 1000 ∧ ep = 1 / 100) ∨ (rc ≤ 72 / 1000 ∧ ep = 1 / 10)) :
    let gadd := fun z w : ℚ × ℚ => (z.1 + w.1, z.2 + w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1 - w.1, z.2 - w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
    let gscale := fun (r : ℚ) (z : ℚ × ℚ) => (r * z.1, r * z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1, 0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let gnorm2 := fun z : ℚ × ℚ => z.1 ^ 2 + z.2 ^ 2
    let gabs1 := fun z : ℚ × ℚ => |z.1| + |z.2|
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum6 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.Icc 1 (q - 1)).sum f
    let Rcoef : ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun σ t a j =>
      let M := N * q + a; let s : ℚ × ℚ := (σ, t); let inv := gdiv (1, 0) (gsub s (1, 0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ) / (q : ℚ)) inv) ((1 / 2, 0) : ℚ × ℚ))
        (gscale (((q : ℚ) / (12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ) / (q : ℚ))) (gmul inv inv))
        ((((q : ℚ) / (12 * (M : ℚ))), 0) : ℚ × ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ) / (q : ℚ)) else -((M : ℚ) / (q : ℚ))))
        (gpow inv (j + 1))
    let Tcoef : (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun B σ t k a =>
      gadd (if k ≤ 8 then (Finset.range N).sum (fun n =>
          gscale (((-1 : ℚ) ^ k) * (logC (q * n + a)) ^ k / ((Nat.factorial k : ℚ))) (B (q * n + a)))
        else (0, 0))
        (gmul (B (N * q + a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j =>
          gscale ((((-1 : ℚ) ^ (k - j)) * (logC (N * q + a)) ^ (k - j)) / ((Nat.factorial (k - j) : ℚ)))
            (Rcoef σ t a j)))
    let Acoef : (ℕ → ℚ × ℚ) → (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℚ × ℚ := fun w B σ t k =>
      sum6 fun a => gmul (w a) (Tcoef B σ t k a)
    let smax := min 1 (σ + dσ)
    let tmax := min (t + dt) Tb
    let Eb := (smax ^ 2 + smax + 1 / 2 + tmax ^ 2) / 12 * (q : ℚ) * sumU * Cσ
    let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef w B σ t (j + 1)) * rc ^ (j + 1)
    let rhs := Eb + ep + derivsum + 1 / 10000
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    decide (gnorm2 (Acoef w B σ t 0) ≥ rhs ^ 2) = true →
    ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) *
      ((Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s)))
       + (((N * q + a : ℕ) : ℂ) ^ (-s)) *
          ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))))‖
      ≥ ((Eb + 1 / 10000 : ℚ) : ℝ) := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 logC sum6 Rcoef Tcoef Acoef
    smax tmax Eb derivsum rhs TC hcheck
  have hrat : gnorm2 (Acoef w B σ t 0) ≥ rhs ^ 2 := of_decide_eq_true hcheck
  set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs0def
  set wc : ℂ := s - s0 with hwcdef
  have hwc : ‖wc‖ ≤ (rc : ℝ) := by simpa [hwcdef, hs0def] using hcell
  have hrc72R : (rc : ℝ) ≤ (72 : ℝ) / 1000 := by
    have h : (rc : ℝ) ≤ (((72 : ℚ) / 1000 : ℚ) : ℝ) := by exact_mod_cast hrc72
    simpa using h
  have hwc72 : ‖wc‖ ≤ 72 / 1000 := hwc.trans hrc72R
  have hx : s0 - 1 ≠ 0 := by
    intro hzero; have h1 : s0 = 1 := sub_eq_zero.mp hzero
    have hnorm : ‖s - 1‖ ≤ 72 / 1000 := by rw [← h1]; exact hwc72
    have hge : (1 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.im_le_norm (s - 1); have him : (s - 1).im = s.im := by simp
      rw [him] at this; linarith
    linarith
  have hident := poly_extract_k7q2 N q (by omega) σ t B w s hx
  let Cc : ℕ → ℂ := fun k => TC (Acoef w B σ t k)
  let TpolyA : ℂ := (Finset.range 17).sum (fun k => Cc k * wc ^ k)
  have hnorm_sq : ‖Cc 0‖ ^ 2 = (gnorm2 (Acoef w B σ t 0) : ℝ) := TC_norm_sq_z4q7 _
  have hC0_ge : (rhs : ℝ) ≤ ‖Cc 0‖ := by
    by_cases hpos : (0 : ℝ) ≤ (rhs : ℝ)
    · have hsq : (rhs : ℝ) ^ 2 ≤ ‖Cc 0‖ ^ 2 := by rw [hnorm_sq]; exact_mod_cast hrat
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt
    · exact (le_of_not_ge hpos).trans (norm_nonneg _)
  have hderiv : ‖TpolyA - Cc 0‖ ≤ (derivsum : ℝ) := by
    have hsp : TpolyA = Cc 0 + (Finset.range 16).sum (fun j => Cc (j + 1) * wc ^ (j + 1)) := by
      dsimp only [TpolyA]
      rw [show (17 : ℕ) = 16 + 1 by decide, Finset.sum_range_succ']
      simp only [pow_zero, mul_one]; exact add_comm _ _
    rw [hsp, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ?_
    calc
      (Finset.range 16).sum (fun j => ‖Cc (j + 1) * wc ^ (j + 1)‖)
        ≤ (Finset.range 16).sum (fun j =>
            ((gabs1 (Acoef w B σ t (j + 1)) : ℚ) : ℝ) * (rc : ℝ) ^ (j + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul (TC_norm_le_gabs1_z4q7 _) (pow_le_pow_left₀ (norm_nonneg _) hwc _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (derivsum : ℝ) := by dsimp only [derivsum]; push_cast; ring
  have hTpoly_low : (rhs : ℝ) - (derivsum : ℝ) ≤ ‖TpolyA‖ := by
    have htri : ‖Cc 0‖ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := by
      calc ‖Cc 0‖ = ‖TpolyA + (Cc 0 - TpolyA)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at htri; linarith
  let Tactual : ℕ → ℂ := fun a =>
    (Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s))) +
    (((N * q + a : ℕ) : ℂ) ^ (-s)) *
      ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))
  let TpolyF : ℕ → ℂ := fun a =>
    (Finset.range N).sum (fun n => TC (B (q * n + a)) *
      ((Finset.range 9).sum (fun m => (-wc * ((logC (q * n + a) : ℚ) : ℂ)) ^ m / (m.factorial : ℂ)))) +
    TC (B (N * q + a)) * ((Finset.range 9).sum (fun m =>
        (-wc * ((logC (N * q + a) : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))) *
      ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * ((Finset.range 9).sum (fun j => (-wc) ^ j / ((s0 - 1) ^ (j + 1)))) +
        1 / 2 + ((q : ℂ) / (12 * ((N * q + a : ℕ) : ℂ))) * s)
  have hl1 : ((logC 1 : ℚ) : ℝ) = 0 := by dsimp [logC]; norm_num
  have hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |((logC n : ℚ) : ℝ)| ≤ 5 := by
    intro n hn2 hn64
    dsimp [logC]; interval_cases n <;> norm_num
  have hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log (n : ℝ) - ((logC n : ℚ) : ℝ)| ≤ 1 / 100000 :=
    fun n hn2 hn64 => logC_bound_z4q7 n hn2 hn64
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2) hσ0)
  have hs_eq : s = s0 + wc := by simp [wc]
  have hpolyerr : ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * Tactual a) -
      (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TpolyF a)‖ ≤ (ep : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (w a) * Tactual a - TC (w a) * TpolyF a‖ ≤ (ep : ℝ) / 12 := by
      intro a ha
      obtain ⟨ha1, ha6⟩ := Finset.mem_Icc.mp ha
      rw [← mul_sub, norm_mul]
      have hwa := hwnorm a ha
      have hsub : ∀ epow : ℝ, 0 ≤ epow →
          (∀ n : ℕ, 1 ≤ n → n ≤ 64 →
            ‖Complex.exp (-wc * (((logC n : ℚ) : ℝ) : ℂ)) -
              ∑ m ∈ Finset.range 9, (-wc * (((logC n : ℚ) : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤ epow) →
          ‖Tactual a - TpolyF a‖ ≤
            ((N : ℝ) + 10) * (1 / 100000 + epow + (1 / 50000) * (17 / 10)) + (187 / 100) * (1 / 1000000) := by
        intro epow hep0 hepow_all
        set M : ℕ := N * q + a
        have hNqid : N * q + q ≤ 65 := by
          simpa [Nat.add_mul] using hNq
        have hMle64 : M ≤ 64 := by dsimp only [M]; omega
        have hMge2 : 2 ≤ M := by
          dsimp only [M]
          calc 2 ≤ q := hq2
            _ ≤ N * q := Nat.le_mul_of_pos_left q hN1
            _ ≤ N * q + a := Nat.le_add_right _ _
        have hMge1 : 1 ≤ M := by omega
        have hpow_single : ∀ b : ℕ, 1 ≤ b → b ≤ 64 →
            ‖(b : ℂ) ^ (-s) - TC (B b) *
              (∑ m ∈ Finset.range 9, (-wc * ((logC b : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))‖ ≤
              1 / 100000 + epow + (1 / 50000) * (17 / 10) := by
          intro b hb1 hb64
          rw [hs_eq]
          have hBb : ‖(b : ℂ) ^ (-s0) - TC (B b)‖ ≤ 1 / 50000 := by
            by_cases hb : b = 1
            · subst hb; rw [hB1]; simp [TC]
            · exact hB b (by omega) hb64
          have hlb : |Real.log b - ((logC b : ℚ) : ℝ)| ≤ 1 / 100000 := by
            by_cases hb : b = 1
            · subst hb; rw [hl1]; simp
            · exact hl b (by omega) hb64
          have hl3b : |((logC b : ℚ) : ℝ)| ≤ 5 := by
            by_cases hb : b = 1
            · subst hb; rw [hl1]; simp
            · exact hl3 b (by omega) hb64
          simpa using power_term_error_sharp_k7q2 b hb1 s0 wc hs0re hwc72 (TC (B b)) hBb
            ((logC b : ℚ) : ℝ) hlb hl3b epow (hepow_all b hb1 hb64)
        have hpow_sum : ‖(Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s))) -
            (Finset.range N).sum (fun n => TC (B (q * n + a)) *
              ((Finset.range 9).sum (fun m => (-wc * ((logC (q * n + a) : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))))‖ ≤
            (N : ℝ) * (1 / 100000 + epow + (1 / 50000) * (17 / 10)) := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ n ∈ Finset.range N, ‖(((q * n + a : ℕ) : ℂ) ^ (-s)) - TC (B (q * n + a)) *
                ((Finset.range 9).sum (fun m => (-wc * ((logC (q * n + a) : ℚ) : ℂ)) ^ m / (m.factorial : ℂ)))‖
              ≤ ∑ _n ∈ Finset.range N, (1 / 100000 + epow + (1 / 50000) * (17 / 10)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnN : n < N := Finset.mem_range.mp hn
                have hNqid : N * q + q ≤ 65 := by
                  simpa [Nat.add_mul] using hNq
                have hNq64 : N * q ≤ 64 := by omega
                have hb64 : q * n + a ≤ 64 := by
                  have hn1 : n + 1 ≤ N := by omega
                  have hm : q * (n + 1) ≤ q * N := Nat.mul_le_mul_left q hn1
                  have hm2 : q * n + q ≤ q * N := by simpa [Nat.mul_add] using hm
                  have hqN64 : q * N ≤ 64 := by simpa [Nat.mul_comm] using hNq64
                  have haq' : a ≤ q := by omega
                  calc q * n + a ≤ q * n + q := Nat.add_le_add_left haq' (q * n)
                    _ ≤ q * N := hm2
                    _ ≤ 64 := hqN64
                exact hpow_single (q * n + a) (by omega) hb64
            _ = (N : ℝ) * (1 / 100000 + epow + (1 / 50000) * (17 / 10)) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpowM := hpow_single M hMge1 hMle64
        have hRle := Rcomplex_norm_le_k7q2 N q a hN1 hN8 (by omega) ha1 (by omega) hsre0 hsre1 hsim0 hsim57
        have hRtail := R_taylor_tail_k7q2 N q a hN8 (by omega) ha1 (by omega) σ t ht1 wc hwc72
        have hE8M : ‖∑ m ∈ Finset.range 9, (-wc * ((logC M : ℚ) : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤ 17 / 10 := by
          simpa using E8_norm_le_z4q7 wc hwc72 ((logC M : ℚ) : ℝ) (hl3 M hMge2 hMle64)
        have hBM : ‖TC (B M)‖ ≤ 11 / 10 := by
          have hbase : ‖(M : ℂ) ^ (-s0)‖ ≤ 1 := nat_cpow_norm_le_one_z4q7 M hMge1 s0 hs0re
          have hBM' := hB M hMge2 hMle64
          have htri : ‖TC (B M)‖ ≤ ‖(M : ℂ) ^ (-s0)‖ + ‖(M : ℂ) ^ (-s0) - TC (B M)‖ := by
            calc ‖TC (B M)‖ = ‖(M : ℂ) ^ (-s0) - ((M : ℂ) ^ (-s0) - TC (B M))‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          linarith
        have hBE8 : ‖TC (B M) * (∑ m ∈ Finset.range 9, (-wc * ((logC M : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))‖ ≤
            187 / 100 := by
          rw [norm_mul]; nlinarith [norm_nonneg (TC (B M)), norm_nonneg (∑ m ∈ Finset.range 9, (-wc * ((logC M : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))]
        set Ra_act : ℂ := ((M : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))
        set Ra_poly : ℂ := ((M : ℂ) / (q : ℂ)) * ((Finset.range 9).sum (fun j => (-wc) ^ j / ((s0 - 1) ^ (j + 1)))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s
        have hRtail' : ‖Ra_act - Ra_poly‖ ≤ 1 / 1000000 := by
          have heq : Ra_act - Ra_poly =
              (((M : ℂ) / (q : ℂ)) * (s0 + wc - 1)⁻¹ + 1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + wc)) -
              (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-wc) ^ j / (s0 - 1) ^ (j + 1)) +
                1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + wc)) := by
            dsimp only [Ra_act, Ra_poly]; rw [hs_eq]; ring
          rw [heq]; simpa [M, s0] using hRtail
        set E8M : ℂ := ∑ m ∈ Finset.range 9, (-wc * ((logC M : ℚ) : ℂ)) ^ m / (m.factorial : ℂ)
        have hcorr : ‖(M : ℂ) ^ (-s) * Ra_act - TC (B M) * E8M * Ra_poly‖ ≤
            (1 / 100000 + epow + (1 / 50000) * (17 / 10)) * 10 + (187 / 100) * (1 / 1000000) := by
          have hsp : (M : ℂ) ^ (-s) * Ra_act - TC (B M) * E8M * Ra_poly =
              ((M : ℂ) ^ (-s) - TC (B M) * E8M) * Ra_act + (TC (B M) * E8M) * (Ra_act - Ra_poly) := by ring
          rw [hsp]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          exact add_le_add
            (mul_le_mul hpowM hRle (norm_nonneg _) (by linarith))
            (mul_le_mul hBE8 hRtail' (norm_nonneg _) (by norm_num))
        have hTsp : Tactual a - TpolyF a =
            ((Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s))) -
             (Finset.range N).sum (fun n => TC (B (q * n + a)) *
              ((Finset.range 9).sum (fun m => (-wc * ((logC (q * n + a) : ℚ) : ℂ)) ^ m / (m.factorial : ℂ))))) +
            ((M : ℂ) ^ (-s) * Ra_act - TC (B M) * E8M * Ra_poly) := by
          dsimp only [Tactual, TpolyF, M, Ra_act, Ra_poly, E8M]; ring
        rw [hTsp]
        refine (norm_add_le _ _).trans ?_
        linarith [hpow_sum, hcorr]
      rcases hep with ⟨hrc38, rfl⟩ | ⟨_, rfl⟩
      · have hrc38R : (rc : ℝ) ≤ (38 : ℝ) / 1000 := by
          have h : (rc : ℝ) ≤ (((38 : ℚ) / 1000 : ℚ) : ℝ) := by exact_mod_cast hrc38
          simpa using h
        have hwc38 : ‖wc‖ ≤ 38 / 1000 := hwc.trans hrc38R
        have hsub1 := hsub (1 / 1000000) (by norm_num) (fun n hn1 hn64 => by
          have hl3n : |((logC n : ℚ) : ℝ)| ≤ 5 := by
            by_cases hn : n = 1
            · subst hn; rw [hl1]; simp
            · exact hl3 n (by omega) hn64
          have hzn : ‖-wc * (((logC n : ℚ) : ℝ) : ℂ)‖ ≤ 190 / 1000 := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            calc ‖wc‖ * |((logC n : ℚ) : ℝ)| ≤ (38 / 1000) * 5 :=
                  mul_le_mul hwc38 hl3n (abs_nonneg _) (by norm_num)
              _ = 190 / 1000 := by norm_num
          exact exp_poly_error_small_k7q2 _ hzn)
        have hnum : ‖Tactual a - TpolyF a‖ ≤ (((1 / 100 : ℚ) : ℝ)) / 12 := by
          have hNb : (N : ℝ) + 10 ≤ 18 := by exact_mod_cast (by omega : N + 10 ≤ 18)
          have hpos : (0 : ℝ) ≤ 1 / 100000 + (1 / 1000000 : ℝ) + (1 / 50000) * (17 / 10) := by norm_num
          have h := hsub1
          push_cast
          nlinarith [h, hNb, hpos]
        calc ‖TC (w a)‖ * ‖Tactual a - TpolyF a‖
            ≤ 1 * ((((1 / 100 : ℚ) : ℝ)) / 12) := mul_le_mul hwa hnum (norm_nonneg _) (by norm_num)
          _ = (((1 / 100 : ℚ) : ℝ)) / 12 := one_mul _
      · have hsub2 := hsub (1 / 3500) (by norm_num) (fun n hn1 hn64 => by
          have hl3n : |((logC n : ℚ) : ℝ)| ≤ 5 := by
            by_cases hn : n = 1
            · subst hn; rw [hl1]; simp
            · exact hl3 n (by omega) hn64
          have hzn : ‖-wc * (((logC n : ℚ) : ℝ) : ℂ)‖ ≤ 360 / 1000 := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            calc ‖wc‖ * |((logC n : ℚ) : ℝ)| ≤ (72 / 1000) * 5 :=
                  mul_le_mul hwc72 hl3n (abs_nonneg _) (by norm_num)
              _ = 360 / 1000 := by norm_num
          exact exp_poly_error_z4q7 _ hzn)
        have hnum : ‖Tactual a - TpolyF a‖ ≤ (((1 / 10 : ℚ) : ℝ)) / 12 := by
          have hNb : (N : ℝ) + 10 ≤ 18 := by exact_mod_cast (by omega : N + 10 ≤ 18)
          have hpos : (0 : ℝ) ≤ 1 / 100000 + (1 / 3500 : ℝ) + (1 / 50000) * (17 / 10) := by norm_num
          have h := hsub2
          push_cast
          nlinarith [h, hNb, hpos]
        calc ‖TC (w a)‖ * ‖Tactual a - TpolyF a‖
            ≤ 1 * ((((1 / 10 : ℚ) : ℝ)) / 12) := mul_le_mul hwa hnum (norm_nonneg _) (by norm_num)
          _ = (((1 / 10 : ℚ) : ℝ)) / 12 := one_mul _
    calc
      ∑ a ∈ Finset.Icc 1 (q - 1), ‖TC (w a) * Tactual a - TC (w a) * TpolyF a‖
        ≤ ∑ _a ∈ Finset.Icc 1 (q - 1), ((ep : ℝ) / 12) := Finset.sum_le_sum hterm
      _ = (((q - 1 : ℕ) : ℝ)) * ((ep : ℝ) / 12) := by simp
      _ ≤ (ep : ℝ) := by
          have hqle : (((q - 1 : ℕ) : ℝ)) ≤ 12 := by
            have : q - 1 ≤ 12 := by omega
            exact_mod_cast this
          have hep0 : 0 ≤ (ep : ℝ) := by rcases hep with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
          nlinarith
  have hpoly_eq : (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TpolyF a) = TpolyA := by
    simpa only [TC, TpolyA, Cc, s0, wc, logC, TpolyF] using hident
  have htri : ‖TpolyA‖ ≤ ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * Tactual a)‖ +
      ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * Tactual a) -
       (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TpolyF a)‖ := by
    rw [← hpoly_eq]
    calc
      ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TpolyF a)‖
        = ‖(Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * Tactual a) -
          ((Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * Tactual a) -
           (Finset.Icc 1 (q - 1)).sum (fun a => TC (w a) * TpolyF a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _

  have hfinal : (rhs : ℝ) - (derivsum : ℝ) - (ep : ℝ) = ((Eb + 1 / 10000 : ℚ) : ℝ) := by
    dsimp only [rhs]; push_cast; ring
  linarith


lemma LFunction_ne_zero_of_cell_k7q2 (N q : ℕ) (hN1 : 1 ≤ N) (hN8 : N ≤ 8) (hq2 : 2 ≤ q) (hq13 : q ≤ 13) (hNq : (N + 1) * q ≤ 65)
    (χ : DirichletCharacter ℂ q) [NeZero q] (w : ℕ → ℚ × ℚ)
    (hrow : ∀ a ∈ (Finset.Icc 1 q : Finset ℕ),
      ‖χ a - (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000)
    (hwq : w q = (0, 0)) (hchiq : χ (q : ZMod q) = 0)
    (hwnorm : ∀ a ∈ Finset.Icc 1 (q - 1), ‖(((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1)
    (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im)
    (σ t dσ dt rc ep Tb Cσ sumU : ℚ) (hsimTb : s.im ≤ (Tb : ℝ)) (hsim57 : s.im ≤ 57 / 10)
    (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10)
    (hrc0 : 0 ≤ rc) (hrc72 : rc ≤ 72 / 1000) (hsq : dσ ^ 2 + dt ^ 2 ≤ rc ^ 2)
    (hσc0 : (σ : ℝ) - (dσ : ℝ) ≤ s.re) (hσc1 : s.re ≤ (σ : ℝ) + (dσ : ℝ))
    (htc0 : (t : ℝ) - (dt : ℝ) ≤ s.im) (htc1 : s.im ≤ (t : ℝ) + (dt : ℝ))
    (hCσ : 1 / (s.re + 1) ≤ (Cσ : ℝ))
    (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hB1 : B 1 = (1, 0))
    (hep : (rc ≤ 38 / 1000 ∧ ep = 1 / 100) ∨ (rc ≤ 72 / 1000 ∧ ep = 1 / 10))
    (hcheck :
    let gadd := fun z w : ℚ × ℚ => (z.1 + w.1, z.2 + w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1 - w.1, z.2 - w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
    let gscale := fun (r : ℚ) (z : ℚ × ℚ) => (r * z.1, r * z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1, 0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let gnorm2 := fun z : ℚ × ℚ => z.1 ^ 2 + z.2 ^ 2
    let gabs1 := fun z : ℚ × ℚ => |z.1| + |z.2|
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum6 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.Icc 1 (q - 1)).sum f
    let Rcoef : ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun σ t a j =>
      let M := N * q + a; let s : ℚ × ℚ := (σ, t); let inv := gdiv (1, 0) (gsub s (1, 0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ) / (q : ℚ)) inv) ((1 / 2, 0) : ℚ × ℚ))
        (gscale (((q : ℚ) / (12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ) / (q : ℚ))) (gmul inv inv))
        ((((q : ℚ) / (12 * (M : ℚ))), 0) : ℚ × ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ) / (q : ℚ)) else -((M : ℚ) / (q : ℚ))))
        (gpow inv (j + 1))
    let Tcoef : (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun B σ t k a =>
      gadd (if k ≤ 8 then (Finset.range N).sum (fun n =>
          gscale (((-1 : ℚ) ^ k) * (logC (q * n + a)) ^ k / ((Nat.factorial k : ℚ))) (B (q * n + a)))
        else (0, 0))
        (gmul (B (N * q + a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j =>
          gscale ((((-1 : ℚ) ^ (k - j)) * (logC (N * q + a)) ^ (k - j)) / ((Nat.factorial (k - j) : ℚ)))
            (Rcoef σ t a j)))
    let Acoef : (ℕ → ℚ × ℚ) → (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℚ × ℚ := fun w B σ t k =>
      sum6 fun a => gmul (w a) (Tcoef B σ t k a)
    let smax := min 1 (σ + dσ)
    let tmax := min (t + dt) Tb
    let Eb := (smax ^ 2 + smax + 1 / 2 + tmax ^ 2) / 12 * (q : ℚ) * sumU * Cσ
    let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef w B σ t (j + 1)) * rc ^ (j + 1)
    let rhs := Eb + ep + derivsum + 1 / 10000
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    decide (gnorm2 (Acoef w B σ t 0) ≥ rhs ^ 2) = true
    )
    (hsumU0 : 0 ≤ (sumU : ℝ))
    (hsumU : (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) ≤
      (q : ℝ) * (sumU : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero
  have hs1 : s ≠ 1 := by intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (rc : ℝ) :=
    norm_cell_le_gen_k7q2 s σ t dσ dt rc hrc0 hsq hσc0 hσc1 htc0 htc1
  have hgrid := grid_point_bound_k7q2 N q hN1 hN8 hq2 hq13 hNq
    σ t dσ dt rc ep Tb Cσ sumU B w s hsre0 hsre1 (le_of_lt hsim0) hsimTb hsim57
    hσ0 hσ1 ht1 ht6 hrc0 hrc72 hcell hB hB1 hwnorm hep hcheck
  have hrow' : ∀ a ∈ (Finset.Icc 1 (q - 1) : Finset ℕ),
      ‖χ a - (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000 := by
    intro a ha
    exact hrow a (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by
      have := (Finset.mem_Icc.mp ha).2; omega⟩)
  have hdiff := weight_approx_diff_le_k7q2 N q hN1 hN8 hq2 hq13 χ w hrow'
    s hsre0 hsre1 (le_of_lt hsim0) hsim57
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range N).sum (fun n => (((q * n + a : ℕ) : ℂ) ^ (-s))) +
    (((N * q + a : ℕ) : ℂ) ^ (-s)) *
      ((((N * q + a : ℕ) : ℂ) / (q : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (q : ℂ) * s / (12 * (((N * q + a : ℕ) : ℂ))))
  have hEb := EM2_error_le_Eb_k7q2 N q hq2 χ s hsre0 hsre1 (le_of_lt hsim0)
    σ t dσ dt Tb Cσ sumU hsimTb hσc1 htc1 hCσ hsumU0 hsumU
  have hEM0 := LFunction_EM2_bound_z4q7 χ (by linarith) hs1 N
  have hmain_eq : (q : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 q : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (1 - s) / (s - 1) +
        ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s - 1) / 12) =
      (Finset.Icc 1 q : Finset ℕ).sum (fun a => χ a * Ta a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsingle := EM2_single_eq_N_k7q2 N q (by omega) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (q : ℂ) ^ (-s) * (χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (1 - s) / (s - 1) +
          ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s - 1) / 12))
        = χ a * ((q : ℂ) ^ (-s) * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (1 - s) / (s - 1) +
          ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := congrArg (fun z : ℂ => χ a * z) (by simpa [Ta] using hsingle)
  rw [hmain_eq] at hEM0
  have hsplit : (Finset.Icc 1 q : Finset ℕ) = insert q (Finset.Icc 1 (q - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hAeq : (Finset.Icc 1 q : Finset ℕ).sum (fun a => χ a * Ta a) =
      (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a) := by
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hchiq, zero_mul, zero_add]
  rw [hAeq] at hEM0
  have hWzero : (((w q).1 : ℂ) + ((w q).2 : ℂ) * Complex.I) = 0 := by rw [hwq]; simp
  have hWsplit : (Finset.Icc 1 q : Finset ℕ).sum (fun a => (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a) =
      (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a) := by
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hWzero, zero_mul, zero_add]
  have hdiff' : ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a) -
      (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a =>
        (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)‖ ≤ 1 / 100000 := by
    simpa [Ta] using hdiff
  have hWexpr : ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a =>
      (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)‖ ≥
      (( ((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
        (q : ℚ) * sumU * Cσ : ℚ) : ℝ) + 1 / 10000 := by
    simpa [Ta] using hgrid
  have hEb' : ‖DirichletCharacter.LFunction χ s - (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a)‖ ≤
      ((((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
        (q : ℚ) * sumU * Cσ : ℚ) : ℝ) := by
    simpa [Ta] using hEM0.trans hEb
  have htri2 : ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)‖ ≤
      ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a)‖ + 1 / 100000 := by
    let A : ℂ := (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a)
    let W : ℂ := (Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)
    have hW_eq : W = A - (A - W) := by ring
    have hWA : ‖W‖ ≤ ‖A‖ + ‖A - W‖ := by
      have := norm_sub_le A (A - W)
      have hsub : A - (A - W) = W := by ring
      rw [hsub] at this
      exact this
    have hAW : ‖A - W‖ ≤ 1 / 100000 := by simpa using hdiff'
    linarith [hWA, hAW]
  have hA_le : ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => χ a * Ta a)‖ ≤
      ((((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
        (q : ℚ) * sumU * Cσ : ℚ) : ℝ) := by
    have h := hEb'
    simp only [hLzero, zero_sub, norm_neg] at h
    exact h
  have hcombined : ‖(Finset.Icc 1 (q - 1) : Finset ℕ).sum (fun a => (((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I) * Ta a)‖ ≤
      ((((min 1 (σ + dσ)) ^ 2 + min 1 (σ + dσ) + 1 / 2 + (min (t + dt) Tb) ^ 2) / 12 *
        (q : ℚ) * sumU * Cσ : ℚ) : ℝ) + 1 / 100000 := by
    linarith [htri2, hA_le]
  linarith [hWexpr, hcombined]

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN
