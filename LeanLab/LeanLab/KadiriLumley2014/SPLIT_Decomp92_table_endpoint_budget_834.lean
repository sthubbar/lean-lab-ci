/-
P0059 arXiv 1407.7902v1, page 5 display 2.20, page 9 display 2.64 and page 13 Table 2.
Rational bounds for the elementary costs at the row endpoint.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.BudgetBase259
import LeanLab.KadiriLumley2014.TableCertificates259
import LeanLab.KadiriLumley2014.WeightMass

namespace LeanLab.KadiriLumley2014.Task92

open Task64

/-- The least admissible normalized X for a Table 2 row, uniformly in the cut a. -/
noncomputable def rowEndpointX (r : PrintedRow) : ℝ :=
  r.threshold / (Real.exp r.uQ * (1 + (r.deltaQ : ℝ)))

end LeanLab.KadiriLumley2014.Task92

namespace LeanLab.KadiriLumley2014.Task834

open Real Set MeasureTheory Finset
open Task64 Task92 Task301

/-- Lower exponential bound from the first twelve series terms and a bound for exp one. -/
private def expLowerQ (n : ℕ) (f : ℚ) : ℚ :=
  (2.7182818283 : ℚ) ^ n * ∑ k ∈ range 12, f ^ k / (k.factorial : ℚ)

/-- LEAF. Page 9 display 2.64 uses real logarithms. The exponential lower bound
certifies them by monotonicity. Class EASY. -/
private theorem expLowerQ_le (n : ℕ) {f : ℚ} (hf : 0 ≤ f) :
    (expLowerQ n f : ℝ) ≤ Real.exp ((n : ℝ) + (f : ℝ)) := by
  have hf' : (0 : ℝ) ≤ f := by exact_mod_cast hf
  rw [expLowerQ, Real.exp_add, ← Real.exp_one_pow]
  push_cast
  exact mul_le_mul
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)
    (Real.sum_le_exp_of_nonneg hf' 12)
    (Finset.sum_nonneg fun _ _ => by positivity)
    (by positivity)

/-- Upper bounds for the negative logarithm of u. The pairs use the
certificates in SPLIT_Decomp92_table_endpoint_budget.lean. -/
private def negLogU : ℕ → ℕ × ℚ
  | 0 => (18, 0.75477) | 43 => (18, 0.82147) | 44 => (19, 0.36659)
  | 45 => (19, 0.87925) | 46 => (20, 0.37439) | 47 => (20, 0.83111)
  | 48 => (21, 0.32942) | 49 => (21, 0.88761) | 50 => (22, 0.36086)
  | 51 => (22, 0.76763) | 52 => (23, 0.05105) | 53 => (23, 0.18643)
  | 54 => (23, 0.25109) | 55 => (23, 0.27021) | 56 => (23, 0.29496)
  | 57 => (23, 0.29541) | 58 => (23, 0.31027) | 59 => (23, 0.31049)
  | 60 => (23, 0.31071) | 150 => (23, 0.33780)
  | _ => (0, 0)

/-- Lower rational bound for the row threshold. -/
private def thresholdLowerQ (k : ℕ) : ℚ := if k = 0 then 4 * 10 ^ 18 else 2.718 ^ k

/-- Lower rational bound for the square root of the normalized endpoint. -/
private def sqrtLowerQ (k : ℕ) : ℚ :=
  if k = 0 then 1999000000 else (if k % 2 = 0 then 0.999 else 1.648) * 2.718 ^ (k / 2)

/-- Lower rational bound for the logarithm of the row threshold. -/
private def logThresholdLowerQ (k : ℕ) : ℚ := if k = 0 then 42.8328 else k

/-- Upper rational bound for the logarithm of the row threshold. -/
private def logThresholdUpperQ (k : ℕ) : ℚ := if k = 0 then 42.8329 else k

/-- Lower bound for the logarithm in the endpoint coefficient denominator. -/
private def logGapLowerQ (r : PrintedRow) : ℚ :=
  logThresholdLowerQ r.logIndex - r.uQ - r.deltaQ -
    ((negLogU r.logIndex).1 : ℚ) - (negLogU r.logIndex).2

/-- The exact rational endpoint mass divided by the full mass. The polynomial
primitive uses the binomial expansion from PROVE_table_numeric_env_high.lean. -/
private def tailRatioQ (m : ℕ) (a : ℚ) : ℚ :=
  2 * (∑ k ∈ range (m + 1), (-1 : ℚ) ^ k *
    ((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℚ) *
    (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℚ))) *
    ((2 * m + 1).factorial : ℚ) / (m.factorial : ℚ) ^ 2

/-- Rational upper bound for the three elementary endpoint costs in display 2.20. -/
def endpointCostQ (r : PrintedRow) : ℚ :=
  0.00205022 / (r.uQ * sqrtLowerQ r.logIndex) +
    2 * (1 + r.deltaQ) * tailRatioQ r.m (r.aQ + 1 / 10000) *
      logThresholdUpperQ r.logIndex / logGapLowerQ r +
    1 / (2 * (sqrtLowerQ r.logIndex) ^ 4)

/-- LEAF. Page 9 display 3.1 and page 13 Table 2. Integrate the binomial
expansion of the polynomial from zero to the cut. Class EASY. -/
private theorem weight_prefix_integral_eq (m : ℕ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, weight m t) =
      4 ^ m * ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (a ^ (m + k + 1) / ((m + k + 1 : ℕ) : ℝ)) := by
  have heq : (fun t : ℝ => weight m t) = fun t => ∑ k ∈ range (m + 1),
      (4 : ℝ) ^ m * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * t ^ (m + k)) := by
    ext t
    rw [← Finset.mul_sum]
    have hw : weight m t = 4 ^ m * (t ^ m * (-t + 1) ^ m) := by
      unfold weight
      rw [← mul_pow, ← mul_pow]
      ring_nf
    rw [hw, add_pow, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [neg_pow, pow_add]
    ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (by omega : m + k + 1 ≠ 0), sub_zero]
    push_cast
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- LEAF. Page 9 display 3.1. At a rational cut, symmetry and the mass
formula identify the exact rational endpoint fraction. Class EASY. -/
private theorem tailRatioQ_eq (m : ℕ) (a : ℚ) :
    (tailRatioQ m a : ℝ) = tailMass m (a : ℝ) / (∫ t in (0 : ℝ)..1, weight m t) := by
  rw [tailRatioQ, tailMass_eq_two, weight_prefix_integral_eq, weight_mass, pow_mul]
  push_cast
  have hsum :
      (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
        ((m.factorial / (k.factorial * (m - k).factorial) : ℕ) : ℝ) *
        ((a : ℝ) ^ (m + k + 1) / ((m : ℝ) + k + 1))) =
      ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) *
        ((a : ℝ) ^ (m + k + 1) / ((m : ℝ) + k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.choose_eq_factorial_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hsum]
  have hm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hm' : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := by positivity
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp

set_option maxHeartbeats 16000000 in
/-- LEAF. Page 9 display 2.64 and page 13 Table 2. All twenty rational
certificates validate their square root and logarithm bounds and leave
a positive allowance for the zero sum. Class MEDIUM. -/
private theorem row_arithmetic : ∀ r ∈ tableTwo,
    0 < sqrtLowerQ r.logIndex ∧
    (sqrtLowerQ r.logIndex) ^ 2 * (1 + r.deltaQ) ≤ thresholdLowerQ r.logIndex * (1 - r.uQ) ∧
    0 ≤ (negLogU r.logIndex).2 ∧
    1 / r.uQ ≤ expLowerQ (negLogU r.logIndex).1 (negLogU r.logIndex).2 ∧
    0 < logGapLowerQ r ∧
    0 ≤ tailRatioQ r.m (r.aQ + 1 / 10000) ∧
    endpointCostQ r + 1 / 10000 < 1 + r.deltaQ / 2 := by
  decide +kernel

/-- LEAF. Page 13 Table 2. Enclose the logarithm printed for the first
threshold between two adjacent four-place decimals. Class EASY. -/
private theorem log_first_threshold :
    (42.8328 : ℝ) ≤ Real.log (4 * 10 ^ 18) ∧ Real.log (4 * 10 ^ 18) ≤ 42.8329 := by
  have hN : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hN, show (42.8328 : ℝ) = (42 : ℕ) + 0.8328 by norm_num,
      Real.exp_add, ← Real.exp_one_pow]
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 42
    have hf := Real.exp_bound' (n := 12) (by norm_num : (0 : ℝ) ≤ 0.8328) (by norm_num) (by decide)
    exact (mul_le_mul he hf (Real.exp_pos _).le (by positivity)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [Real.log_le_iff_le_exp hN]
    have h := expLowerQ_le 42 (show (0 : ℚ) ≤ 0.8329 by norm_num)
    exact (by norm_num [expLowerQ, Finset.sum_range_succ, Nat.factorial] :
      (4 * 10 ^ 18 : ℝ) ≤ (expLowerQ 42 0.8329 : ℝ)).trans (by norm_num at h ⊢; exact h)

/-- LEAF. Page 2 display 2.1 and page 13 Table 2. The rational lower
threshold and both bounds for its logarithm hold. Class EASY. -/
private theorem row_threshold_bounds (r : PrintedRow) :
    0 < r.threshold ∧ (thresholdLowerQ r.logIndex : ℝ) ≤ r.threshold ∧
    (logThresholdLowerQ r.logIndex : ℝ) ≤ Real.log r.threshold ∧
    Real.log r.threshold ≤ (logThresholdUpperQ r.logIndex : ℝ) := by
  by_cases h : r.logIndex = 0
  · have hbase : (0 : ℝ) < 4 * 10 ^ 18 ∧ (4 * 10 ^ 18 : ℝ) ≤ 4 * 10 ^ 18 ∧
        (42.8328 : ℝ) ≤ Real.log (4 * 10 ^ 18) ∧ Real.log (4 * 10 ^ 18) ≤ 42.8329 :=
      ⟨by norm_num, le_rfl, log_first_threshold⟩
    simp only [PrintedRow.threshold, h, ite_true, thresholdLowerQ, logThresholdLowerQ, logThresholdUpperQ]
    norm_num [evenBase] at hbase ⊢
    exact hbase
  · simp only [PrintedRow.threshold, h, ite_false, thresholdLowerQ, logThresholdLowerQ,
      logThresholdUpperQ, Rat.cast_natCast, Real.log_exp, le_refl, and_true]
    rw [← Real.exp_one_pow]
    push_cast
    exact ⟨by positivity, pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _⟩

/-- LEAF. Page 2 display 2.1 and page 13 Table 2. Every printed row has
a positive step and a positive normalized endpoint. Class EASY. -/
theorem row_endpoint_pos {r : PrintedRow} (hr : r ∈ tableTwo) :
    0 < (r.uQ : ℝ) ∧ 0 < rowEndpointX r := by
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast (table_small_steps r hr).1
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr (table_small_steps r hr).2.2.1
    norm_num at h
    linarith
  exact ⟨hu, div_pos (row_threshold_bounds r).1 (by positivity)⟩

/-- LEAF. Page 9 display 2.64 and page 13 Table 2. The elementary
costs are bounded by the rational certificate for the selected row. Class MEDIUM. -/
theorem endpoint_cost_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    normalizedBudget r.m r.deltaQ r.uQ (rowEndpointX r) ((r.aQ : ℝ) + 1 / 10000) ≤
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) + (endpointCostQ r : ℝ) := by
  let X := rowEndpointX r
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let s : ℝ := sqrtLowerQ r.logIndex
  let ell : ℝ := logGapLowerQ r
  let E := Real.exp u - 1
  let R : ℝ := tailRatioQ r.m (r.aQ + 1 / 10000)
  let c := negLogU r.logIndex
  obtain ⟨hT, hTlow, hLlow, hLhi⟩ := row_threshold_bounds r
  obtain ⟨hu, hX⟩ := row_endpoint_pos hr
  obtain ⟨hs, hs2, hf, hc, hell, hR, _⟩ := row_arithmetic r hr
  have hδ : 0 < δ := by
    dsimp [δ]
    exact_mod_cast (table_small_steps r hr).1
  have hu1 : u < 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (table_small_steps r hr).2.2.2
    norm_num at h
    linarith
  have hs' : 0 < s := by
    dsimp [s]
    exact_mod_cast hs
  have hell' : 0 < ell := by
    dsimp [ell]
    exact_mod_cast hell
  have hR' : 0 ≤ R := by
    dsimp [R]
    exact_mod_cast hR
  have hE : u ≤ E := by linarith [Real.add_one_le_exp u]
  have hE0 : 0 < E := hu.trans_le hE
  have hs2' : s ^ 2 * (1 + δ) ≤ r.threshold * (1 - u) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs2
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hTlow (by linarith))
  have hExp := Real.exp_bound_div_one_sub_of_interval hu.le hu1
  have hXsq : s ^ 2 ≤ X := by
    apply (le_div_iff₀ (show 0 < Real.exp u * (1 + δ) by positivity)).mpr
    calc
      _ = (s ^ 2 * (1 + δ)) * Real.exp u := by ring
      _ ≤ (r.threshold * (1 - u)) * Real.exp u :=
        mul_le_mul_of_nonneg_right hs2' (by positivity)
      _ ≤ (r.threshold * (1 - u)) * (1 / (1 - u)) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by field_simp
  have hlogU : -((c.1 : ℝ) + (c.2 : ℝ)) ≤ Real.log u := by
    have hc' : 1 / u ≤ (expLowerQ c.1 c.2 : ℝ) := by
      dsimp [u, c]
      exact_mod_cast hc
    have h := hc'.trans (expLowerQ_le c.1 hf)
    rw [Real.le_log_iff_exp_le hu, Real.exp_neg]
    simpa only [one_div, inv_inv] using inv_anti₀ (by positivity : 0 < 1 / u) h
  have hlogX : Real.log X = Real.log r.threshold - u - Real.log (1 + δ) := by
    unfold X rowEndpointX
    rw [Real.log_div hT.ne' (by positivity), Real.log_mul (Real.exp_ne_zero _) (by positivity),
      Real.log_exp]
    ring
  have hlogGap : ell ≤ Real.log (X * E) := by
    rw [Real.log_mul hX.ne' hE0.ne', hlogX]
    have hδlog := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by positivity)
    have hlogE := Real.log_le_log hu hE
    dsimp [ell, logGapLowerQ]
    push_cast
    dsimp [c] at hlogU
    linarith
  have hlogTop : Real.log (Real.exp u * X * (1 + δ)) = Real.log r.threshold := by
    congr 1
    change Real.exp u * (r.threshold / (Real.exp u * (1 + δ))) * (1 + δ) = r.threshold
    field_simp
  have hL0 : 0 ≤ Real.log r.threshold :=
    (show (0 : ℝ) ≤ (logThresholdLowerQ r.logIndex : ℝ) by
      unfold logThresholdLowerQ
      split_ifs <;> positivity).trans hLlow
  have hmass : tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) = R := by
    have h := (tailRatioQ_eq r.m (r.aQ + 1 / 10000)).symm
    push_cast at h
    exact h
  have huTerm : u / (2 * E * X ^ 2) ≤ 1 / (2 * s ^ 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hX4 : s ^ 4 ≤ X ^ 2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg s) hXsq 2
    nlinarith only [mul_le_mul hE hX4 (by positivity : 0 ≤ s ^ 4) hE0.le]
  have hωTerm : (0.00205022 : ℝ) / (E * Real.sqrt X) ≤ 0.00205022 / (u * s) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul hE (Real.le_sqrt_of_sq_le hXsq) hs'.le hE0.le)
  have htailTerm : (2 * (1 + δ) * R) * (Real.log r.threshold / Real.log (X * E)) ≤
      2 * (1 + δ) * R * (logThresholdUpperQ r.logIndex : ℝ) / ell := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (div_le_div_of_nonneg_left hL0 hell' hlogGap).trans
      (div_le_div_of_nonneg_right hLhi hell'.le)
  have hsum := add_le_add (add_le_add huTerm hωTerm) htailTerm
  unfold normalizedBudget endpointCostQ
  push_cast
  change _ ≤ zeroError r.m δ u X +
    (0.00205022 / (u * s) + 2 * (1 + δ) * R * (logThresholdUpperQ r.logIndex : ℝ) / ell +
      1 / (2 * s ^ 4))
  change zeroError r.m δ u X + u / (2 * E * X ^ 2) +
    (2.05022 * 10 ^ (-3 : ℤ)) / (E * Real.sqrt X) +
    (2 * (1 + δ) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
      (∫ t in (0 : ℝ)..1, weight r.m t)) *
      (Real.log (Real.exp u * X * (1 + δ)) / Real.log (X * E)) ≤ _
  rw [show (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = 0.00205022 by norm_num,
    mul_div_assoc (2 * (1 + δ)), hmass, hlogTop]
  linarith only [hsum]

/-- LEAF. Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
The absolute zero sum fits the allowance left by the rational elementary
costs with a margin of at least one ten-thousandth. Class MEDIUM. -/
theorem endpoint_zero_sum_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  sorry

end LeanLab.KadiriLumley2014.Task834
