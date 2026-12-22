import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left

/-!
# Feed 1122 split of `Burst9Matrix.entry_1_0`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `1537386/10^7` be a lower bound for
`a_{2,1} = ∫ tableKernel 1` over the grid panel `[1, 11/5]`. The split cuts the panel at
its midpoint `8/5` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.153738679505, margin 7.950e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

set_option maxHeartbeats 4000000

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_0

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Functional
open LeanLab.ChenDoubleSieve.Wu04Integral
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit2

private theorem log_shift_series_abs {γ c σ r t : ℝ} (hσ : σ = c + γ) (hσ0 : 0 < σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |(t - c) / σ| ≤ r) (n : ℕ) :
    |log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1))| ≤
      r ^ (n + 1) / (1 - r) := by
  set u : ℝ := (t - c) / σ with hudef
  have hu1 : |u| < 1 := lt_of_le_of_lt ht hr1
  have hS := Real.abs_log_sub_add_sum_range_le (x := -u) (by rwa [abs_neg]) n
  have hsum : (∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) =
      -∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (-u : ℝ) = (-1) * u by ring, mul_pow]
    ring
  have hone : (1 : ℝ) - -u = 1 + u := by ring
  simp only [hsum, hone, abs_neg] at hS
  have hb : |u| ^ (n + 1) / (1 - |u|) ≤ r ^ (n + 1) / (1 - r) := by
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) ht _)
      (by linarith) (by linarith)
  have h1u : (0 : ℝ) < 1 + u := by
    have h3 := (abs_lt.mp hu1).1
    linarith
  have htγ : t + γ = σ * (1 + u) := by
    have h1 : t + γ = σ + (t - c) := by rw [hσ]; ring
    rw [h1, hudef]
    have hσne : σ ≠ 0 := hσ0.ne'
    field_simp
  have hlog : log (t + γ) = log σ + log (1 + u) := by
    rw [htγ, Real.log_mul hσ0.ne' h1u.ne']
  have he : log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) =
      -(∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) + log (1 + u) := by
    rw [hlog]; ring
  have he' : log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1)) =
      -(∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) + log (1 + u) := he
  rw [he']
  exact le_trans hS hb

private theorem log_dec_series_abs {A c σ r t : ℝ} (hσ : σ = A - c) (hσ0 : 0 < σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |(c - t) / σ| ≤ r) (n : ℕ) :
    |log (A - t) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * ((c - t) / σ) ^ (i + 1) / ((i : ℝ) + 1))| ≤
      r ^ (n + 1) / (1 - r) := by
  have hσ' : σ = c + (A - 2 * c) := by rw [hσ]; ring
  have h2 : (2 * c - t) - c = c - t := by ring
  have ht' : |((2 * c - t) - c) / σ| ≤ r := by rw [h2]; exact ht
  have h := log_shift_series_abs (γ := A - 2 * c) (c := c) (σ := σ) (r := r)
    (t := 2 * c - t) hσ' hσ0 hr0 hr1 ht' n
  have harg : 2 * c - t + (A - 2 * c) = A - t := by ring
  simp only [harg, h2] at h
  exact h

/-- Increasing-log series bound with the series written as a polynomial in `t - c`. -/
private theorem log_inc_series_poly {γ c σ r t : ℝ} (hσ : σ = c + γ) (hσ0 : 0 < σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |(t - c) / σ| ≤ r) (n : ℕ) :
    |log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
          (t - c) ^ (i + 1))| ≤
      r ^ (n + 1) / (1 - r) := by
  have h := log_shift_series_abs hσ hσ0 hr0 hr1 ht n
  have hsum : (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1)) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
        (t - c) ^ (i + 1) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hσne : σ ≠ 0 := hσ0.ne'
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow]
    field_simp [hσne, hi]
    try ring
  rwa [hsum] at h

/-- Decreasing-log series bound with the series written as a polynomial in `t - c`. -/
private theorem log_dec_series_poly {A c σ r t : ℝ} (hσ : σ = A - c) (hσ0 : 0 < σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |(c - t) / σ| ≤ r) (n : ℕ) :
    |log (A - t) - (log σ -
        ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * (t - c) ^ (i + 1))| ≤
      r ^ (n + 1) / (1 - r) := by
  have h := log_dec_series_abs hσ hσ0 hr0 hr1 ht n
  have hsum : (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((c - t) / σ) ^ (i + 1) / ((i : ℝ) + 1)) =
      - ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * (t - c) ^ (i + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hσne : σ ≠ 0 := hσ0.ne'
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1) = -1 := by
      rw [← pow_add]
      have : i + (i + 1) = 2 * i + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hstep : (-1 : ℝ) ^ i * ((c - t) / σ) ^ (i + 1) / ((i : ℝ) + 1) =
        ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1)) * (t - c) ^ (i + 1) /
          (((i : ℝ) + 1) * σ ^ (i + 1)) := by
      rw [div_pow, show c - t = (-1 : ℝ) * (t - c) by ring, mul_pow]
      field_simp [hσne, hi]
      try ring
    rw [hstep, hsign]
    field_simp [hσne, hi]
    try ring
  rw [hsum] at h
  simpa [sub_eq_add_neg] using h

/-- Integral of a polynomial in `t - c` divided by `t`. -/
private theorem integral_poly_shift_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ)
    (p : Fin (N + 1) → ℝ) :
    (∫ t in a..b, (∑ k : Fin (N + 1), p k * (t - c) ^ (k : ℕ)) / t) =
      ∑ k : Fin (N + 1), p k * (∫ t in a..b, (t - c) ^ (k : ℕ) / t) := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hterm : ∀ k : Fin (N + 1), IntervalIntegrable
      (fun t : ℝ => p k * ((t - c) ^ (k : ℕ) / t)) volume a b := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    exact ((continuousOn_id.sub continuousOn_const).pow (k : ℕ)).div continuousOn_id
      (fun t ht => (hmem t ht).ne')
  have hrew : ∀ t ∈ uIcc a b, (∑ k : Fin (N + 1), p k * (t - c) ^ (k : ℕ)) / t =
      ∑ k : Fin (N + 1), p k * ((t - c) ^ (k : ℕ) / t) := by
    intro t ht
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
  refine Finset.sum_congr rfl ?_
  intro k hk
  exact intervalIntegral.integral_const_mul (p k) (fun t : ℝ => (t - c) ^ (k : ℕ) / t)

/-- Integral of a polynomial in `t - c` divided by `sp - t`: substitution `u = sp - t`. -/
private theorem integral_poly_shift_sub {a b c sp : ℝ} (ha : 0 < a) (hab : a ≤ b) (hsp : b < sp)
    (N : ℕ) (p : Fin (N + 1) → ℝ) :
    (∫ t in a..b, (∑ k : Fin (N + 1), p k * (t - c) ^ (k : ℕ)) / (sp - t)) =
      ∫ u in (sp - b)..(sp - a), (∑ k : Fin (N + 1), p k * ((sp - c) - u) ^ (k : ℕ)) / u := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (d := sp)
    (f := fun u : ℝ => (∑ k : Fin (N + 1), p k * ((sp - c) - u) ^ (k : ℕ)) / u)
  have hfun : (fun x : ℝ => (∑ k : Fin (N + 1), p k * ((sp - c) - (sp - x)) ^ (k : ℕ)) / (sp - x)) =
      (fun x : ℝ => (∑ k : Fin (N + 1), p k * (x - c) ^ (k : ℕ)) / (sp - x)) := by
    funext x
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    congr 1
    ring
  rw [hfun] at h
  exact h

/-- `sigma0 t/(5t)` equals `(2/5)` times `sigma0 t/(2t)` pointwise. -/
private theorem sigma0_div_five_eq (t : ℝ) :
    Wu04Integral.sigma0 t / (5 * t) = (2 / 5) * (Wu04Integral.sigma0 t / (2 * t)) := by
  field_simp
  try ring

/-- `sigma0 t/(5t)` is interval integrable on any `[a,b] ⊆ [1, 11/5]`. -/
private theorem sigma0_div_five_int {a b : ℝ} (ha : (1 : ℝ) ≤ a) (hb : b ≤ 11 / 5) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume a b := by
  have h := (sigma0_div_two_integrable_Icc ha hb hab).const_mul (2 / 5)
  have heq : (fun t : ℝ => (2 / 5) * (Wu04Integral.sigma0 t / (2 * t))) =
      (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) := by
    funext t; rw [sigma0_div_five_eq]
  rwa [heq] at h

/-- Integrability of a polynomial in `t - c` divided by `t` on `[a,b]` with `0 < a`. -/
private theorem int_poly_shift_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ)
    (p : Fin (N + 1) → ℝ) :
    IntervalIntegrable (fun t : ℝ => (∑ k : Fin (N + 1), p k * (t - c) ^ (k : ℕ)) / t)
      volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (N + 1))) (fun k _ => ?_)
  exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow (k : ℕ))

/-- Integrability of a polynomial in `t - c` divided by `sp - t` on `[a,b]` with `b < sp`. -/
private theorem int_poly_shift_sub {a b c sp : ℝ} (ha : 0 < a) (hab : a ≤ b) (hsp : b < sp)
    (N : ℕ) (p : Fin (N + 1) → ℝ) :
    IntervalIntegrable (fun t : ℝ => (∑ k : Fin (N + 1), p k * (t - c) ^ (k : ℕ)) / (sp - t))
      volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
    (fun t ht => (by linarith [ht.2, hsp] : (0 : ℝ) < sp - t).ne')
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (N + 1))) (fun k _ => ?_)
  exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow (k : ℕ))


private theorem lgB1 :
    (631271776841857837/1000000000000000000 : ℝ) ≤ log (47/25 : ℝ) ∧ log (47/25 : ℝ) ≤ (315635888420928919/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (47/25 : ℝ)) (x := (11/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 37
  have hzlo : (631271776841857837/1000000000000000000 : ℝ) ≤ log (47/25 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (47/25 : ℝ) ≤ (315635888420928919/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (47/25 : ℝ) = (0 : ℝ) * log 2 + log (47/25 : ℝ) := by
    have hy : (47/25 : ℝ) = (2 : ℝ) ^ 0 * (47/25 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (631271776841857837/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (631271776841857837/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (315635888420928919/500000000000000000 : ℝ) ≤ (315635888420928919/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB2 :
    (44972010660813141/250000000000000000 : ℝ) ≤ log (2873/2400 : ℝ) ∧ log (2873/2400 : ℝ) ≤ (35977608528650513/200000000000000000 : ℝ) := by
  have h := log_enclosure (y := (2873/2400 : ℝ)) (x := (473/5273 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hzlo : (44972010660813141/250000000000000000 : ℝ) ≤ log (2873/2400 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (2873/2400 : ℝ) ≤ (35977608528650513/200000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (2873/2400 : ℝ) = (0 : ℝ) * log 2 + log (2873/2400 : ℝ) := by
    have hy : (2873/2400 : ℝ) = (2 : ℝ) ^ 0 * (2873/2400 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (44972010660813141/250000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (44972010660813141/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (35977608528650513/200000000000000000 : ℝ) ≤ (35977608528650513/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB3 :
    (170279318391232943/200000000000000000 : ℝ) ≤ log (5623/2400 : ℝ) ∧ log (5623/2400 : ℝ) ≤ (851396591956164717/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (5623/4800 : ℝ)) (x := (823/10423 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  have hzlo : (79124705698109703/500000000000000000 : ℝ) ≤ log (5623/4800 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (5623/4800 : ℝ) ≤ (158249411396219407/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (5623/2400 : ℝ) = (1 : ℝ) * log 2 + log (5623/4800 : ℝ) := by
    have hy : (5623/2400 : ℝ) = (2 : ℝ) ^ 1 * (5623/4800 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (170279318391232943/200000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (79124705698109703/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (158249411396219407/1000000000000000000 : ℝ) ≤ (851396591956164717/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB4 :
    (47790663836348469/1000000000000000000 : ℝ) ≤ log (150/143 : ℝ) ∧ log (150/143 : ℝ) ≤ (4779066383634847/100000000000000000 : ℝ) := by
  have h := log_enclosure (y := (150/143 : ℝ)) (x := (7/293 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 12
  have hzlo : (47790663836348469/1000000000000000000 : ℝ) ≤ log (150/143 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (150/143 : ℝ) ≤ (4779066383634847/100000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (150/143 : ℝ) = (0 : ℝ) * log 2 + log (150/143 : ℝ) := by
    have hy : (150/143 : ℝ) = (2 : ℝ) ^ 0 * (150/143 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (47790663836348469/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (47790663836348469/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (4779066383634847/100000000000000000 : ℝ) ≤ (4779066383634847/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB5 :
    (10162683230622881/500000000000000000 : ℝ) ≤ log (3827/3750 : ℝ) ∧ log (3827/3750 : ℝ) ≤ (20325366461245763/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (3827/3750 : ℝ)) (x := (77/7577 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hzlo : (10162683230622881/500000000000000000 : ℝ) ≤ log (3827/3750 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (3827/3750 : ℝ) ≤ (20325366461245763/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (3827/3750 : ℝ) = (0 : ℝ) * log 2 + log (3827/3750 : ℝ) := by
    have hy : (3827/3750 : ℝ) = (2 : ℝ) ^ 0 * (3827/3750 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (10162683230622881/500000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (10162683230622881/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (20325366461245763/1000000000000000000 : ℝ) ≤ (20325366461245763/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB6 :
    (446287102628419511/1000000000000000000 : ℝ) ≤ log (25/16 : ℝ) ∧ log (25/16 : ℝ) ≤ (55785887828552439/125000000000000000 : ℝ) := by
  have h := log_enclosure (y := (25/16 : ℝ)) (x := (9/41 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 29
  have hzlo : (446287102628419511/1000000000000000000 : ℝ) ≤ log (25/16 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (25/16 : ℝ) ≤ (55785887828552439/125000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (25/16 : ℝ) = (0 : ℝ) * log 2 + log (25/16 : ℝ) := by
    have hy : (25/16 : ℝ) = (2 : ℝ) ^ 0 * (25/16 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (446287102628419511/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (446287102628419511/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (55785887828552439/125000000000000000 : ℝ) ≤ (55785887828552439/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB7 :
    (75939398927580643/500000000000000000 : ℝ) ≤ log (741713/637200 : ℝ) ∧ log (741713/637200 : ℝ) ≤ (151878797855161287/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (741713/637200 : ℝ)) (x := (104513/1378913 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 17
  have hzlo : (75939398927580643/500000000000000000 : ℝ) ≤ log (741713/637200 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (741713/637200 : ℝ) ≤ (151878797855161287/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (741713/637200 : ℝ) = (0 : ℝ) * log 2 + log (741713/637200 : ℝ) := by
    have hy : (741713/637200 : ℝ) = (2 : ℝ) ^ 0 * (741713/637200 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (75939398927580643/500000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (75939398927580643/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (151878797855161287/1000000000000000000 : ℝ) ≤ (151878797855161287/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB8 :
    (44565915912269931/100000000000000000 : ℝ) ≤ log (4975/3186 : ℝ) ∧ log (4975/3186 : ℝ) ≤ (445659159122699311/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (4975/3186 : ℝ)) (x := (1789/8161 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 29
  have hzlo : (44565915912269931/100000000000000000 : ℝ) ≤ log (4975/3186 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (4975/3186 : ℝ) ≤ (445659159122699311/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (4975/3186 : ℝ) = (0 : ℝ) * log 2 + log (4975/3186 : ℝ) := by
    have hy : (4975/3186 : ℝ) = (2 : ℝ) ^ 0 * (4975/3186 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (44565915912269931/100000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (44565915912269931/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (445659159122699311/1000000000000000000 : ℝ) ≤ (445659159122699311/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB9 :
    (86541034327562933/100000000000000000 : ℝ) ≤ log (60559/25488 : ℝ) ∧ log (60559/25488 : ℝ) ≤ (216352585818907333/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (60559/50976 : ℝ)) (x := (9583/111535 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hzlo : (172263162715684021/1000000000000000000 : ℝ) ≤ log (60559/50976 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (60559/50976 : ℝ) ≤ (86131581357842011/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (60559/25488 : ℝ) = (1 : ℝ) * log 2 + log (60559/50976 : ℝ) := by
    have hy : (60559/25488 : ℝ) = (2 : ℝ) ^ 1 * (60559/50976 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (86541034327562933/100000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (172263162715684021/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (86131581357842011/500000000000000000 : ℝ) ≤ (216352585818907333/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB10 :
    (1425679577685527/1000000000000000000 : ℝ) ≤ log (17548/17523 : ℝ) ∧ log (17548/17523 : ℝ) ≤ (178209947210691/125000000000000000 : ℝ) := by
  have h := log_enclosure (y := (17548/17523 : ℝ)) (x := (25/35071 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  have hzlo : (1425679577685527/1000000000000000000 : ℝ) ≤ log (17548/17523 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (17548/17523 : ℝ) ≤ (178209947210691/125000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (17548/17523 : ℝ) = (0 : ℝ) * log 2 + log (17548/17523 : ℝ) := by
    have hy : (17548/17523 : ℝ) = (2 : ℝ) ^ 0 * (17548/17523 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (1425679577685527/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (1425679577685527/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (178209947210691/125000000000000000 : ℝ) ≤ (178209947210691/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB11 :
    (627943505720201/1000000000000000000 : ℝ) ≤ log (1593/1592 : ℝ) ∧ log (1593/1592 : ℝ) ≤ (313971752860101/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (1593/1592 : ℝ)) (x := (1/3185 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  have hzlo : (627943505720201/1000000000000000000 : ℝ) ≤ log (1593/1592 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (1593/1592 : ℝ) ≤ (313971752860101/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1593/1592 : ℝ) = (0 : ℝ) * log 2 + log (1593/1592 : ℝ) := by
    have hy : (1593/1592 : ℝ) = (2 : ℝ) ^ 0 * (1593/1592 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (627943505720201/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (627943505720201/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (313971752860101/500000000000000000 : ℝ) ≤ (313971752860101/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB12 :
    (856136809054407973/1000000000000000000 : ℝ) ≤ log (1250/531 : ℝ) ∧ log (1250/531 : ℝ) ≤ (34245472362176319/40000000000000000 : ℝ) := by
  have h := log_enclosure (y := (625/531 : ℝ)) (x := (47/578 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hzlo : (20373703561807833/125000000000000000 : ℝ) ≤ log (625/531 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (625/531 : ℝ) ≤ (32597925698892533/200000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1250/531 : ℝ) = (1 : ℝ) * log 2 + log (625/531 : ℝ) := by
    have hy : (1250/531 : ℝ) = (2 : ℝ) ^ 1 * (625/531 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (856136809054407973/1000000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (20373703561807833/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (32597925698892533/200000000000000000 : ℝ) ≤ (34245472362176319/40000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB13 :
    (78366669689232207/1000000000000000000 : ℝ) ≤ log (86143/79650 : ℝ) ∧ log (86143/79650 : ℝ) ≤ (4897916855577013/62500000000000000 : ℝ) := by
  have h := log_enclosure (y := (86143/79650 : ℝ)) (x := (6493/165793 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  have hzlo : (78366669689232207/1000000000000000000 : ℝ) ≤ log (86143/79650 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (86143/79650 : ℝ) ≤ (4897916855577013/62500000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (86143/79650 : ℝ) = (0 : ℝ) * log 2 + log (86143/79650 : ℝ) := by
    have hy : (86143/79650 : ℝ) = (2 : ℝ) ^ 0 * (86143/79650 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (78366669689232207/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (78366669689232207/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (4897916855577013/62500000000000000 : ℝ) ≤ (4897916855577013/62500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB14 :
    (173673683505555103/1000000000000000000 : ℝ) ≤ log (94757/79650 : ℝ) ∧ log (94757/79650 : ℝ) ≤ (5427302609548597/31250000000000000 : ℝ) := by
  have h := log_enclosure (y := (94757/79650 : ℝ)) (x := (15107/174407 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hzlo : (173673683505555103/1000000000000000000 : ℝ) ≤ log (94757/79650 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (94757/79650 : ℝ) ≤ (5427302609548597/31250000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (94757/79650 : ℝ) = (0 : ℝ) * log 2 + log (94757/79650 : ℝ) := by
    have hy : (94757/79650 : ℝ) = (2 : ℝ) ^ 0 * (94757/79650 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (173673683505555103/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (173673683505555103/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (5427302609548597/31250000000000000 : ℝ) ≤ (5427302609548597/31250000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB15 :
    (142791874544972519/250000000000000000 : ℝ) ≤ log (141007/79650 : ℝ) ∧ log (141007/79650 : ℝ) ≤ (571167498179890077/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (141007/79650 : ℝ)) (x := (61357/220657 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 34
  have hzlo : (142791874544972519/250000000000000000 : ℝ) ≤ log (141007/79650 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (141007/79650 : ℝ) ≤ (571167498179890077/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (141007/79650 : ℝ) = (0 : ℝ) * log 2 + log (141007/79650 : ℝ) := by
    have hy : (141007/79650 : ℝ) = (2 : ℝ) ^ 0 * (141007/79650 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (142791874544972519/250000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (142791874544972519/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (571167498179890077/1000000000000000000 : ℝ) ≤ (571167498179890077/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB16 :
    (391379129057250913/1000000000000000000 : ℝ) ≤ log (942431/637200 : ℝ) ∧ log (942431/637200 : ℝ) ≤ (195689564528625457/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (942431/637200 : ℝ)) (x := (305231/1579631 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 27
  have hzlo : (391379129057250913/1000000000000000000 : ℝ) ≤ log (942431/637200 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (942431/637200 : ℝ) ≤ (195689564528625457/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (942431/637200 : ℝ) = (0 : ℝ) * log 2 + log (942431/637200 : ℝ) := by
    have hy : (942431/637200 : ℝ) = (2 : ℝ) ^ 0 * (942431/637200 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (391379129057250913/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (391379129057250913/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (195689564528625457/500000000000000000 : ℝ) ≤ (195689564528625457/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB17 :
    (449771810028183979/500000000000000000 : ℝ) ≤ log (97909/39825 : ℝ) ∧ log (97909/39825 : ℝ) ≤ (22488590501409199/25000000000000000 : ℝ) := by
  have h := log_enclosure (y := (97909/79650 : ℝ)) (x := (18259/177559 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 19
  have hzlo : (206396439496422649/1000000000000000000 : ℝ) ≤ log (97909/79650 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (97909/79650 : ℝ) ≤ (4127928789928453/20000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (97909/39825 : ℝ) = (1 : ℝ) * log 2 + log (97909/79650 : ℝ) := by
    have hy : (97909/39825 : ℝ) = (2 : ℝ) ^ 1 * (97909/79650 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (449771810028183979/500000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (206396439496422649/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (4127928789928453/20000000000000000 : ℝ) ≤ (22488590501409199/25000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB18 :
    (111903005729317647/1000000000000000000 : ℝ) ≤ log (122661/109675 : ℝ) ∧ log (122661/109675 : ℝ) ≤ (6993937858082353/62500000000000000 : ℝ) := by
  have h := log_enclosure (y := (122661/109675 : ℝ)) (x := (6493/116168 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  have hzlo : (111903005729317647/1000000000000000000 : ℝ) ≤ log (122661/109675 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (122661/109675 : ℝ) ≤ (6993937858082353/62500000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (122661/109675 : ℝ) = (0 : ℝ) * log 2 + log (122661/109675 : ℝ) := by
    have hy : (122661/109675 : ℝ) = (2 : ℝ) ^ 0 * (122661/109675 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (111903005729317647/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (111903005729317647/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (6993937858082353/62500000000000000 : ℝ) ≤ (6993937858082353/62500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB19 :
    (10723414269335123/200000000000000000 : ℝ) ≤ log (124375/117882 : ℝ) ∧ log (124375/117882 : ℝ) ≤ (1675533479583613/31250000000000000 : ℝ) := by
  have h := log_enclosure (y := (124375/117882 : ℝ)) (x := (6493/242257 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 12
  have hzlo : (10723414269335123/200000000000000000 : ℝ) ≤ log (124375/117882 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (124375/117882 : ℝ) ≤ (1675533479583613/31250000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (124375/117882 : ℝ) = (0 : ℝ) * log 2 + log (124375/117882 : ℝ) := by
    have hy : (124375/117882 : ℝ) = (2 : ℝ) ^ 0 * (124375/117882 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (10723414269335123/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (10723414269335123/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (1675533479583613/31250000000000000 : ℝ) ≤ (1675533479583613/31250000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB20 :
    (1563435857872303051/1000000000000000000 : ℝ) ≤ log (5969/1250 : ℝ) ∧ log (5969/1250 : ℝ) ≤ (1563435857872303053/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (5969/5000 : ℝ)) (x := (969/10969 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 18
  have hzlo : (177141496752412433/1000000000000000000 : ℝ) ≤ log (5969/5000 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (5969/5000 : ℝ) ≤ (88570748376206217/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (5969/1250 : ℝ) = (2 : ℝ) * log 2 + log (5969/5000 : ℝ) := by
    have hy : (5969/1250 : ℝ) = (2 : ℝ) ^ 2 * (5969/5000 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (1563435857872303051/1000000000000000000 : ℝ) ≤ (2 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (177141496752412433/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (2 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (88570748376206217/500000000000000000 : ℝ) ≤ (1563435857872303053/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB21 :
    (808957214682767/8000000000000000 : ℝ) ≤ log (17177/15525 : ℝ) ∧ log (17177/15525 : ℝ) ≤ (25279912958836469/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (17177/15525 : ℝ)) (x := (826/16351 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 15
  have hzlo : (808957214682767/8000000000000000 : ℝ) ≤ log (17177/15525 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (17177/15525 : ℝ) ≤ (25279912958836469/250000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (17177/15525 : ℝ) = (0 : ℝ) * log 2 + log (17177/15525 : ℝ) := by
    have hy : (17177/15525 : ℝ) = (2 : ℝ) ^ 0 * (17177/15525 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (808957214682767/8000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (808957214682767/8000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (25279912958836469/250000000000000000 : ℝ) ≤ (25279912958836469/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB22 :
    (26149796083509659/50000000000000000 : ℝ) ≤ log (57234/33925 : ℝ) ∧ log (57234/33925 : ℝ) ≤ (522995921670193181/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (57234/33925 : ℝ)) (x := (23309/91159 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 32
  have hzlo : (26149796083509659/50000000000000000 : ℝ) ≤ log (57234/33925 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (57234/33925 : ℝ) ≤ (522995921670193181/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (57234/33925 : ℝ) = (0 : ℝ) * log 2 + log (57234/33925 : ℝ) := by
    have hy : (57234/33925 : ℝ) = (2 : ℝ) ^ 0 * (57234/33925 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (26149796083509659/50000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (26149796083509659/50000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (522995921670193181/1000000000000000000 : ℝ) ≤ (522995921670193181/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB23 :
    (166719846397071139/500000000000000000 : ℝ) ≤ log (12841/9200 : ℝ) ∧ log (12841/9200 : ℝ) ≤ (333439692794142279/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (12841/9200 : ℝ)) (x := (3641/22041 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 24
  have hzlo : (166719846397071139/500000000000000000 : ℝ) ≤ log (12841/9200 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (12841/9200 : ℝ) ≤ (333439692794142279/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (12841/9200 : ℝ) = (0 : ℝ) * log 2 + log (12841/9200 : ℝ) := by
    have hy : (12841/9200 : ℝ) = (2 : ℝ) ^ 0 * (12841/9200 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (166719846397071139/500000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (166719846397071139/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (333439692794142279/1000000000000000000 : ℝ) ≤ (333439692794142279/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB24 :
    (233212135938487547/250000000000000000 : ℝ) ≤ log (2923/1150 : ℝ) ∧ log (2923/1150 : ℝ) ≤ (93284854375395019/100000000000000000 : ℝ) := by
  have h := log_enclosure (y := (2923/2300 : ℝ)) (x := (623/5223 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  have hzlo : (239701363194004879/1000000000000000000 : ℝ) ≤ log (2923/2300 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (2923/2300 : ℝ) ≤ (2996267039925061/12500000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (2923/1150 : ℝ) = (1 : ℝ) * log 2 + log (2923/2300 : ℝ) := by
    have hy : (2923/1150 : ℝ) = (2 : ℝ) ^ 1 * (2923/2300 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (233212135938487547/250000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (239701363194004879/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (2996267039925061/12500000000000000 : ℝ) ≤ (93284854375395019/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB25 :
    (225606412668263/100000000000000000 : ℝ) ≤ log (1775/1771 : ℝ) ∧ log (1775/1771 : ℝ) ≤ (2256064126682631/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (1775/1771 : ℝ)) (x := (2/1773 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  have hzlo : (225606412668263/100000000000000000 : ℝ) ≤ log (1775/1771 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (1775/1771 : ℝ) ≤ (2256064126682631/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1775/1771 : ℝ) = (0 : ℝ) * log 2 + log (1775/1771 : ℝ) := by
    have hy : (1775/1771 : ℝ) = (2 : ℝ) ^ 0 * (1775/1771 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (225606412668263/100000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (225606412668263/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (2256064126682631/1000000000000000000 : ℝ) ≤ (2256064126682631/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB26 :
    (293944772252999/250000000000000000 : ℝ) ≤ log (851/850 : ℝ) ∧ log (851/850 : ℝ) ≤ (1175779089011997/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (851/850 : ℝ)) (x := (1/1701 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  have hzlo : (293944772252999/250000000000000000 : ℝ) ≤ log (851/850 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (851/850 : ℝ) ≤ (1175779089011997/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (851/850 : ℝ) = (0 : ℝ) * log 2 + log (851/850 : ℝ) := by
    have hy : (851/850 : ℝ) = (2 : ℝ) ^ 0 * (851/850 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (293944772252999/250000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (293944772252999/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (1175779089011997/1000000000000000000 : ℝ) ≤ (1175779089011997/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB27 :
    (65591066116872763/250000000000000000 : ℝ) ≤ log (13/10 : ℝ) ∧ log (13/10 : ℝ) ≤ (262364264467491053/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (13/10 : ℝ)) (x := (3/23 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  have hzlo : (65591066116872763/250000000000000000 : ℝ) ≤ log (13/10 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (13/10 : ℝ) ≤ (262364264467491053/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (13/10 : ℝ) = (0 : ℝ) * log 2 + log (13/10 : ℝ) := by
    have hy : (13/10 : ℝ) = (2 : ℝ) ^ 0 * (13/10 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (65591066116872763/250000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (65591066116872763/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (262364264467491053/1000000000000000000 : ℝ) ≤ (262364264467491053/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB28 :
    (73630517495652787/1000000000000000000 : ℝ) ≤ log (13369/12420 : ℝ) ∧ log (13369/12420 : ℝ) ≤ (18407629373913197/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (13369/12420 : ℝ)) (x := (949/25789 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hzlo : (73630517495652787/1000000000000000000 : ℝ) ≤ log (13369/12420 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (13369/12420 : ℝ) ≤ (18407629373913197/250000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (13369/12420 : ℝ) = (0 : ℝ) * log 2 + log (13369/12420 : ℝ) := by
    have hy : (13369/12420 : ℝ) = (2 : ℝ) ^ 0 * (13369/12420 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (73630517495652787/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (73630517495652787/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (18407629373913197/250000000000000000 : ℝ) ≤ (18407629373913197/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB29 :
    (505053655291564259/1000000000000000000 : ℝ) ≤ log (44973/27140 : ℝ) ∧ log (44973/27140 : ℝ) ≤ (25252682764578213/50000000000000000 : ℝ) := by
  have h := log_enclosure (y := (44973/27140 : ℝ)) (x := (17833/72113 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 32
  have hzlo : (505053655291564259/1000000000000000000 : ℝ) ≤ log (44973/27140 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (44973/27140 : ℝ) ≤ (25252682764578213/50000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (44973/27140 : ℝ) = (0 : ℝ) * log 2 + log (44973/27140 : ℝ) := by
    have hy : (44973/27140 : ℝ) = (2 : ℝ) ^ 0 * (44973/27140 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (505053655291564259/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (505053655291564259/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (25252682764578213/50000000000000000 : ℝ) ≤ (25252682764578213/50000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB30 :
    (2493693495524487/8000000000000000 : ℝ) ≤ log (2513/1840 : ℝ) ∧ log (2513/1840 : ℝ) ≤ (77927921735140219/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (2513/1840 : ℝ)) (x := (673/4353 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 24
  have hzlo : (2493693495524487/8000000000000000 : ℝ) ≤ log (2513/1840 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (2513/1840 : ℝ) ≤ (77927921735140219/250000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (2513/1840 : ℝ) = (0 : ℝ) * log 2 + log (2513/1840 : ℝ) := by
    have hy : (2513/1840 : ℝ) = (2 : ℝ) ^ 0 * (2513/1840 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (2493693495524487/8000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (2493693495524487/8000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (77927921735140219/250000000000000000 : ℝ) ≤ (77927921735140219/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB31 :
    (328309246413219403/500000000000000000 : ℝ) ≤ log (887/460 : ℝ) ∧ log (887/460 : ℝ) ≤ (656618492826438807/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (887/460 : ℝ)) (x := (427/1347 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 38
  have hzlo : (328309246413219403/500000000000000000 : ℝ) ≤ log (887/460 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (887/460 : ℝ) ≤ (656618492826438807/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (887/460 : ℝ) = (0 : ℝ) * log 2 + log (887/460 : ℝ) := by
    have hy : (887/460 : ℝ) = (2 : ℝ) ^ 0 * (887/460 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (328309246413219403/500000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (328309246413219403/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (656618492826438807/1000000000000000000 : ℝ) ≤ (656618492826438807/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB32 :
    (236145593623811523/250000000000000000 : ℝ) ≤ log (1183/460 : ℝ) ∧ log (1183/460 : ℝ) ≤ (472291187247623047/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (1183/920 : ℝ)) (x := (263/2103 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  have hzlo : (251435193935300783/1000000000000000000 : ℝ) ≤ log (1183/920 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (1183/920 : ℝ) ≤ (15714699620956299/62500000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1183/460 : ℝ) = (1 : ℝ) * log 2 + log (1183/920 : ℝ) := by
    have hy : (1183/460 : ℝ) = (2 : ℝ) ^ 1 * (1183/920 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (236145593623811523/250000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (251435193935300783/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (15714699620956299/62500000000000000 : ℝ) ≤ (472291187247623047/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB33 :
    (8991287173378783/250000000000000000 : ℝ) ≤ log (368/355 : ℝ) ∧ log (368/355 : ℝ) ≤ (35965148693515133/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (368/355 : ℝ)) (x := (13/723 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  have hzlo : (8991287173378783/250000000000000000 : ℝ) ≤ log (368/355 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (368/355 : ℝ) ≤ (35965148693515133/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (368/355 : ℝ) = (0 : ℝ) * log 2 + log (368/355 : ℝ) := by
    have hy : (368/355 : ℝ) = (2 : ℝ) ^ 0 * (368/355 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (8991287173378783/250000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (8991287173378783/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (35965148693515133/1000000000000000000 : ℝ) ≤ (35965148693515133/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB34 :
    (3860550450905733/200000000000000000 : ℝ) ≤ log (680/667 : ℝ) ∧ log (680/667 : ℝ) ≤ (9651376127264333/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (680/667 : ℝ)) (x := (13/1347 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hzlo : (3860550450905733/200000000000000000 : ℝ) ≤ log (680/667 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (680/667 : ℝ) ≤ (9651376127264333/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (680/667 : ℝ) = (0 : ℝ) * log 2 + log (680/667 : ℝ) := by
    have hy : (680/667 : ℝ) = (2 : ℝ) ^ 0 * (680/667 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (3860550450905733/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (3860550450905733/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (9651376127264333/500000000000000000 : ℝ) ≤ (9651376127264333/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB35 :
    (23788861964014731/1000000000000000000 : ℝ) ≤ log (553/540 : ℝ) ∧ log (553/540 : ℝ) ≤ (5947215491003683/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (553/540 : ℝ)) (x := (13/1093 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hzlo : (23788861964014731/1000000000000000000 : ℝ) ≤ log (553/540 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (553/540 : ℝ) ≤ (5947215491003683/250000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (553/540 : ℝ) = (0 : ℝ) * log 2 + log (553/540 : ℝ) := by
    have hy : (553/540 : ℝ) = (2 : ℝ) ^ 0 * (553/540 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (23788861964014731/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (23788861964014731/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (5947215491003683/250000000000000000 : ℝ) ≤ (5947215491003683/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB36 :
    (14780044653759523/31250000000000000 : ℝ) ≤ log (51127/31860 : ℝ) ∧ log (51127/31860 : ℝ) ≤ (472961428920304737/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (51127/31860 : ℝ)) (x := (19267/82987 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 30
  have hzlo : (14780044653759523/31250000000000000 : ℝ) ≤ log (51127/31860 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (51127/31860 : ℝ) ≤ (472961428920304737/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (51127/31860 : ℝ) = (0 : ℝ) * log 2 + log (51127/31860 : ℝ) := by
    have hy : (51127/31860 : ℝ) = (2 : ℝ) ^ 0 * (51127/31860 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (14780044653759523/31250000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (14780044653759523/31250000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (472961428920304737/1000000000000000000 : ℝ) ≤ (472961428920304737/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB37 :
    (272638934130640661/1000000000000000000 : ℝ) ≤ log (2837/2160 : ℝ) ∧ log (2837/2160 : ℝ) ≤ (136319467065320331/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (2837/2160 : ℝ)) (x := (677/4997 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  have hzlo : (272638934130640661/1000000000000000000 : ℝ) ≤ log (2837/2160 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (2837/2160 : ℝ) ≤ (136319467065320331/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (2837/2160 : ℝ) = (0 : ℝ) * log 2 + log (2837/2160 : ℝ) := by
    have hy : (2837/2160 : ℝ) = (2 : ℝ) ^ 0 * (2837/2160 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (272638934130640661/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (272638934130640661/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (136319467065320331/500000000000000000 : ℝ) ≤ (136319467065320331/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB38 :
    (39318897793147707/62500000000000000 : ℝ) ≤ log (1013/540 : ℝ) ∧ log (1013/540 : ℝ) ≤ (629102364690363313/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (1013/540 : ℝ)) (x := (473/1553 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 37
  have hzlo : (39318897793147707/62500000000000000 : ℝ) ≤ log (1013/540 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (1013/540 : ℝ) ≤ (629102364690363313/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1013/540 : ℝ) = (0 : ℝ) * log 2 + log (1013/540 : ℝ) := by
    have hy : (1013/540 : ℝ) = (2 : ℝ) ^ 0 * (1013/540 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (39318897793147707/62500000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (39318897793147707/62500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (629102364690363313/1000000000000000000 : ℝ) ≤ (629102364690363313/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB39 :
    (60295506258272523/62500000000000000 : ℝ) ≤ log (1417/540 : ℝ) ∧ log (1417/540 : ℝ) ≤ (96472810013236037/100000000000000000 : ℝ) := by
  have h := log_enclosure (y := (1417/1080 : ℝ)) (x := (337/2497 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  have hzlo : (271580919572415059/1000000000000000000 : ℝ) ≤ log (1417/1080 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (1417/1080 : ℝ) ≤ (13579045978620753/50000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (1417/540 : ℝ) = (1 : ℝ) * log 2 + log (1417/1080 : ℝ) := by
    have hy : (1417/540 : ℝ) = (2 : ℝ) ^ 1 * (1417/1080 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (60295506258272523/62500000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (271580919572415059/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (13579045978620753/50000000000000000 : ℝ) ≤ (96472810013236037/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB40 :
    (29648693922129901/1000000000000000000 : ℝ) ≤ log (445/432 : ℝ) ∧ log (445/432 : ℝ) ≤ (14824346961064951/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (445/432 : ℝ)) (x := (13/877 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hzlo : (29648693922129901/1000000000000000000 : ℝ) ≤ log (445/432 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (445/432 : ℝ) ≤ (14824346961064951/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (445/432 : ℝ) = (0 : ℝ) * log 2 + log (445/432 : ℝ) := by
    have hy : (445/432 : ℝ) = (2 : ℝ) ^ 0 * (445/432 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (29648693922129901/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (29648693922129901/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (14824346961064951/500000000000000000 : ℝ) ≤ (14824346961064951/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB41 :
    (523193160721049/31250000000000000 : ℝ) ≤ log (783/770 : ℝ) ∧ log (783/770 : ℝ) ≤ (16742181143073569/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (783/770 : ℝ)) (x := (13/1553 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  have hzlo : (523193160721049/31250000000000000 : ℝ) ≤ log (783/770 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (783/770 : ℝ) ≤ (16742181143073569/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (783/770 : ℝ) = (0 : ℝ) * log 2 + log (783/770 : ℝ) := by
    have hy : (783/770 : ℝ) = (2 : ℝ) ^ 0 * (783/770 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (523193160721049/31250000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (523193160721049/31250000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (16742181143073569/1000000000000000000 : ℝ) ≤ (16742181143073569/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB42 :
    (44709305533976989/125000000000000000 : ℝ) ≤ log (143/100 : ℝ) ∧ log (143/100 : ℝ) ≤ (357674444271815913/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (143/100 : ℝ)) (x := (43/243 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 25
  have hzlo : (44709305533976989/125000000000000000 : ℝ) ≤ log (143/100 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (143/100 : ℝ) ≤ (357674444271815913/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (143/100 : ℝ) = (0 : ℝ) * log 2 + log (143/100 : ℝ) := by
    have hy : (143/100 : ℝ) = (2 : ℝ) ^ 0 * (143/100 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (44709305533976989/125000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (44709305533976989/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (357674444271815913/1000000000000000000 : ℝ) ≤ (357674444271815913/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB43 :
    (239950669630590989/1000000000000000000 : ℝ) ≤ log (75/59 : ℝ) ∧ log (75/59 : ℝ) ≤ (23995066963059099/100000000000000000 : ℝ) := by
  have h := log_enclosure (y := (75/59 : ℝ)) (x := (8/67 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  have hzlo : (239950669630590989/1000000000000000000 : ℝ) ≤ log (75/59 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (75/59 : ℝ) ≤ (23995066963059099/100000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (75/59 : ℝ) = (0 : ℝ) * log 2 + log (75/59 : ℝ) := by
    have hy : (75/59 : ℝ) = (2 : ℝ) ^ 0 * (75/59 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (239950669630590989/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (239950669630590989/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (23995066963059099/100000000000000000 : ℝ) ≤ (23995066963059099/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB44 :
    (452083204306510621/1000000000000000000 : ℝ) ≤ log (80113/50976 : ℝ) ∧ log (80113/50976 : ℝ) ≤ (226041602153255311/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (80113/50976 : ℝ)) (x := (29137/131089 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 29
  have hzlo : (452083204306510621/1000000000000000000 : ℝ) ≤ log (80113/50976 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (80113/50976 : ℝ) ≤ (226041602153255311/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (80113/50976 : ℝ) = (0 : ℝ) * log 2 + log (80113/50976 : ℝ) := by
    have hy : (80113/50976 : ℝ) = (2 : ℝ) ^ 0 * (80113/50976 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (452083204306510621/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (452083204306510621/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (226041602153255311/500000000000000000 : ℝ) ≤ (226041602153255311/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB45 :
    (49414065269447743/200000000000000000 : ℝ) ≤ log (65263/50976 : ℝ) ∧ log (65263/50976 : ℝ) ≤ (61767581586809679/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (65263/50976 : ℝ)) (x := (14287/116239 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  have hzlo : (49414065269447743/200000000000000000 : ℝ) ≤ log (65263/50976 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (65263/50976 : ℝ) ≤ (61767581586809679/250000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (65263/50976 : ℝ) = (0 : ℝ) * log 2 + log (65263/50976 : ℝ) := by
    have hy : (65263/50976 : ℝ) = (2 : ℝ) ^ 0 * (65263/50976 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (49414065269447743/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (49414065269447743/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (61767581586809679/250000000000000000 : ℝ) ≤ (61767581586809679/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB46 :
    (30563470554171613/50000000000000000 : ℝ) ≤ log (93937/50976 : ℝ) ∧ log (93937/50976 : ℝ) ≤ (611269411083432261/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (93937/50976 : ℝ)) (x := (42961/144913 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 36
  have hzlo : (30563470554171613/50000000000000000 : ℝ) ≤ log (93937/50976 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (93937/50976 : ℝ) ≤ (611269411083432261/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (93937/50976 : ℝ) = (0 : ℝ) * log 2 + log (93937/50976 : ℝ) := by
    have hy : (93937/50976 : ℝ) = (2 : ℝ) ^ 0 * (93937/50976 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (30563470554171613/50000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (30563470554171613/50000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (611269411083432261/1000000000000000000 : ℝ) ≤ (611269411083432261/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB47 :
    (488642274056281941/500000000000000000 : ℝ) ≤ log (135455/50976 : ℝ) ∧ log (135455/50976 : ℝ) ≤ (244321137028140971/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (135455/101952 : ℝ)) (x := (33503/237407 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 23
  have hzlo : (284137367552618573/1000000000000000000 : ℝ) ≤ log (135455/101952 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (135455/101952 : ℝ) ≤ (142068683776309287/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (135455/50976 : ℝ) = (1 : ℝ) * log 2 + log (135455/101952 : ℝ) := by
    have hy : (135455/50976 : ℝ) = (2 : ℝ) ^ 1 * (135455/101952 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (488642274056281941/500000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (284137367552618573/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (142068683776309287/500000000000000000 : ℝ) ≤ (244321137028140971/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB48 :
    (10961413744911681/1000000000000000000 : ℝ) ≤ log (42471/42008 : ℝ) ∧ log (42471/42008 : ℝ) ≤ (5480706872455841/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (42471/42008 : ℝ)) (x := (463/84479 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  have hzlo : (10961413744911681/1000000000000000000 : ℝ) ≤ log (42471/42008 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (42471/42008 : ℝ) ≤ (5480706872455841/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (42471/42008 : ℝ) = (0 : ℝ) * log 2 + log (42471/42008 : ℝ) := by
    have hy : (42471/42008 : ℝ) = (2 : ℝ) ^ 0 * (42471/42008 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (10961413744911681/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (10961413744911681/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (5480706872455841/500000000000000000 : ℝ) ≤ (5480706872455841/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB49 :
    (319503133237427/50000000000000000 : ℝ) ≤ log (72688/72225 : ℝ) ∧ log (72688/72225 : ℝ) ≤ (6390062664748541/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (72688/72225 : ℝ)) (x := (463/144913 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  have hzlo : (319503133237427/50000000000000000 : ℝ) ≤ log (72688/72225 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (72688/72225 : ℝ) ≤ (6390062664748541/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (72688/72225 : ℝ) = (0 : ℝ) * log 2 + log (72688/72225 : ℝ) := by
    have hy : (72688/72225 : ℝ) = (2 : ℝ) ^ 0 * (72688/72225 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (319503133237427/50000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (319503133237427/50000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (6390062664748541/1000000000000000000 : ℝ) ≤ (6390062664748541/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB50 :
    (108097453503714641/200000000000000000 : ℝ) ≤ log (16207/9440 : ℝ) ∧ log (16207/9440 : ℝ) ≤ (270243633759286603/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (16207/9440 : ℝ)) (x := (6767/25647 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 33
  have hzlo : (108097453503714641/200000000000000000 : ℝ) ≤ log (16207/9440 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (16207/9440 : ℝ) ≤ (270243633759286603/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (16207/9440 : ℝ) = (0 : ℝ) * log 2 + log (16207/9440 : ℝ) := by
    have hy : (16207/9440 : ℝ) = (2 : ℝ) ^ 0 * (16207/9440 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (108097453503714641/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (108097453503714641/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (270243633759286603/500000000000000000 : ℝ) ≤ (270243633759286603/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB51 :
    (1023585815725611373/1000000000000000000 : ℝ) ≤ log (26273/9440 : ℝ) ∧ log (26273/9440 : ℝ) ≤ (8188686525804891/8000000000000000 : ℝ) := by
  have h := log_enclosure (y := (26273/18880 : ℝ)) (x := (7393/45153 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 24
  have hzlo : (20652414697854129/62500000000000000 : ℝ) ≤ log (26273/18880 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (26273/18880 : ℝ) ≤ (66087727033133213/200000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (26273/9440 : ℝ) = (1 : ℝ) * log 2 + log (26273/18880 : ℝ) := by
    have hy : (26273/9440 : ℝ) = (2 : ℝ) ^ 1 * (26273/18880 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (1023585815725611373/1000000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (20652414697854129/62500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (66087727033133213/200000000000000000 : ℝ) ≤ (8188686525804891/8000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB52 :
    (3281003731490441/25000000000000000 : ℝ) ≤ log (8968/7865 : ℝ) ∧ log (8968/7865 : ℝ) ≤ (131240149259617641/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (8968/7865 : ℝ)) (x := (1103/16833 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  have hzlo : (3281003731490441/25000000000000000 : ℝ) ≤ log (8968/7865 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (8968/7865 : ℝ) ≤ (131240149259617641/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (8968/7865 : ℝ) = (0 : ℝ) * log 2 + log (8968/7865 : ℝ) := by
    have hy : (8968/7865 : ℝ) = (2 : ℝ) ^ 0 * (8968/7865 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (3281003731490441/25000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (3281003731490441/25000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (131240149259617641/1000000000000000000 : ℝ) ≤ (131240149259617641/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB53 :
    (5379190509823117/62500000000000000 : ℝ) ≤ log (13375/12272 : ℝ) ∧ log (13375/12272 : ℝ) ≤ (86067048157169873/1000000000000000000 : ℝ) := by
  have h := log_enclosure (y := (13375/12272 : ℝ)) (x := (1103/25647 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  have hzlo : (5379190509823117/62500000000000000 : ℝ) ≤ log (13375/12272 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (13375/12272 : ℝ) ≤ (86067048157169873/1000000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (13375/12272 : ℝ) = (0 : ℝ) * log 2 + log (13375/12272 : ℝ) := by
    have hy : (13375/12272 : ℝ) = (2 : ℝ) ^ 0 * (13375/12272 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (5379190509823117/62500000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (5379190509823117/62500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (86067048157169873/1000000000000000000 : ℝ) ≤ (86067048157169873/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB54 :
    (84398882011874989/200000000000000000 : ℝ) ≤ log (61/40 : ℝ) ∧ log (61/40 : ℝ) ≤ (210997205029687473/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (61/40 : ℝ)) (x := (21/101 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 28
  have hzlo : (84398882011874989/200000000000000000 : ℝ) ≤ log (61/40 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (61/40 : ℝ) ≤ (210997205029687473/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (61/40 : ℝ) = (0 : ℝ) * log 2 + log (61/40 : ℝ) := by
    have hy : (61/40 : ℝ) = (2 : ℝ) ^ 0 * (61/40 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (84398882011874989/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (84398882011874989/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (210997205029687473/500000000000000000 : ℝ) ≤ (210997205029687473/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB55 :
    (545122019498796541/500000000000000000 : ℝ) ≤ log (119/40 : ℝ) ∧ log (119/40 : ℝ) ≤ (272561009749398271/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (119/80 : ℝ)) (x := (39/199 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 27
  have hzlo : (397096858437647773/1000000000000000000 : ℝ) ≤ log (119/80 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (119/80 : ℝ) ≤ (198548429218823887/500000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (119/40 : ℝ) = (1 : ℝ) * log 2 + log (119/80 : ℝ) := by
    have hy : (119/40 : ℝ) = (2 : ℝ) ^ 1 * (119/80 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (545122019498796541/500000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (397096858437647773/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (198548429218823887/500000000000000000 : ℝ) ≤ (272561009749398271/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB56 :
    (37992953488961017/500000000000000000 : ℝ) ≤ log (41/38 : ℝ) ∧ log (41/38 : ℝ) ≤ (15197181395584407/200000000000000000 : ℝ) := by
  have h := log_enclosure (y := (41/38 : ℝ)) (x := (3/79 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hzlo : (37992953488961017/500000000000000000 : ℝ) ≤ log (41/38 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (41/38 : ℝ) ≤ (15197181395584407/200000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (41/38 : ℝ) = (0 : ℝ) * log 2 + log (41/38 : ℝ) := by
    have hy : (41/38 : ℝ) = (2 : ℝ) ^ 0 * (41/38 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (37992953488961017/500000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (37992953488961017/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (15197181395584407/200000000000000000 : ℝ) ≤ (15197181395584407/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB57 :
    (7427927558850093/125000000000000000 : ℝ) ≤ log (52/49 : ℝ) ∧ log (52/49 : ℝ) ≤ (11884684094160149/200000000000000000 : ℝ) := by
  have h := log_enclosure (y := (52/49 : ℝ)) (x := (3/101 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hzlo : (7427927558850093/125000000000000000 : ℝ) ≤ log (52/49 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (52/49 : ℝ) ≤ (11884684094160149/200000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (52/49 : ℝ) = (0 : ℝ) * log 2 + log (52/49 : ℝ) := by
    have hy : (52/49 : ℝ) = (2 : ℝ) ^ 0 * (52/49 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (7427927558850093/125000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (7427927558850093/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (11884684094160149/200000000000000000 : ℝ) ≤ (11884684094160149/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB58 :
    (63690746223706923/200000000000000000 : ℝ) ≤ log (11/8 : ℝ) ∧ log (11/8 : ℝ) ≤ (39806716389816827/125000000000000000 : ℝ) := by
  have h := log_enclosure (y := (11/8 : ℝ)) (x := (3/19 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 24
  have hzlo : (63690746223706923/200000000000000000 : ℝ) ≤ log (11/8 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (11/8 : ℝ) ≤ (39806716389816827/125000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (11/8 : ℝ) = (0 : ℝ) * log 2 + log (11/8 : ℝ) := by
    have hy : (11/8 : ℝ) = (2 : ℝ) ^ 0 * (11/8 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (63690746223706923/200000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (63690746223706923/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (39806716389816827/125000000000000000 : ℝ) ≤ (39806716389816827/125000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB59 :
    (56971714159418241/50000000000000000 : ℝ) ≤ log (25/8 : ℝ) ∧ log (25/8 : ℝ) ≤ (569717141594182411/500000000000000000 : ℝ) := by
  have h := log_enclosure (y := (25/16 : ℝ)) (x := (9/41 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 29
  have hzlo : (446287102628419511/1000000000000000000 : ℝ) ≤ log (25/16 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (25/16 : ℝ) ≤ (55785887828552439/125000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (25/8 : ℝ) = (1 : ℝ) * log 2 + log (25/16 : ℝ) := by
    have hy : (25/8 : ℝ) = (2 : ℝ) ^ 1 * (25/16 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (56971714159418241/50000000000000000 : ℝ) ≤ (1 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (446287102628419511/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (1 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (55785887828552439/125000000000000000 : ℝ) ≤ (569717141594182411/500000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB60 :
    (70617567213953359/1000000000000000000 : ℝ) ≤ log (44/41 : ℝ) ∧ log (44/41 : ℝ) ≤ (882719590174417/12500000000000000 : ℝ) := by
  have h := log_enclosure (y := (44/41 : ℝ)) (x := (3/85 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hzlo : (70617567213953359/1000000000000000000 : ℝ) ≤ log (44/41 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (44/41 : ℝ) ≤ (882719590174417/12500000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (44/41 : ℝ) = (0 : ℝ) * log 2 + log (44/41 : ℝ) := by
    have hy : (44/41 : ℝ) = (2 : ℝ) ^ 0 * (44/41 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (70617567213953359/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (70617567213953359/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (882719590174417/12500000000000000 : ℝ) ≤ (882719590174417/12500000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB61 :
    (63178901621531609/1000000000000000000 : ℝ) ≤ log (49/46 : ℝ) ∧ log (49/46 : ℝ) ≤ (6317890162153161/100000000000000000 : ℝ) := by
  have h := log_enclosure (y := (49/46 : ℝ)) (x := (3/95 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 13
  have hzlo : (63178901621531609/1000000000000000000 : ℝ) ≤ log (49/46 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (49/46 : ℝ) ≤ (6317890162153161/100000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (49/46 : ℝ) = (0 : ℝ) * log 2 + log (49/46 : ℝ) := by
    have hy : (49/46 : ℝ) = (2 : ℝ) ^ 0 * (49/46 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (63178901621531609/1000000000000000000 : ℝ) ≤ (0 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (63178901621531609/1000000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (0 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (6317890162153161/100000000000000000 : ℝ) ≤ (6317890162153161/100000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]

private theorem lgB62 :
    (1747617135246237541/500000000000000000 : ℝ) ≤ log (2560000000/77674597 : ℝ) ∧ log (2560000000/77674597 : ℝ) ≤ (873808567623118771/250000000000000000 : ℝ) := by
  have h := log_enclosure (y := (80000000/77674597 : ℝ)) (x := (2325403/157674597 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  have hzlo : (5899673538549707/200000000000000000 : ℝ) ≤ log (80000000/77674597 : ℝ) := by
    refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  have hzhi : log (80000000/77674597 : ℝ) ≤ (3687295961593567/125000000000000000 : ℝ) := by
    refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]
  have hylog : log (2560000000/77674597 : ℝ) = (5 : ℝ) * log 2 + log (80000000/77674597 : ℝ) := by
    have hy : (2560000000/77674597 : ℝ) = (2 : ℝ) ^ 5 * (80000000/77674597 : ℝ) := by norm_num
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2lo := b9_log_two_tight.1
  have h2hi := b9_log_two_tight.2
  constructor
  · rw [hylog]
    have hnum : (1747617135246237541/500000000000000000 : ℝ) ≤ (5 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) + (5899673538549707/200000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]
  · rw [hylog]
    have hnum : (5 : ℝ) * (693147180559945309417232121459/1000000000000000000000000000000 : ℝ) + (3687295961593567/125000000000000000 : ℝ) ≤ (873808567623118771/250000000000000000 : ℝ) := by norm_num
    linarith [h2lo, h2hi, hzlo, hzhi, hnum]


/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 2 is interval integrable on the panel
`[1, 11/5]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 1) volume (1 : ℝ) (11/5 : ℝ) := by
  have h := LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 1
  exact h.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
    rw [Set.mem_uIcc]
    norm_num))


private theorem Xi2_eq_L1 {t : ℝ} (h1 : (1 : ℝ) < t) (h2 : t < (1573/1200 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * (((0 : ℝ)) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn4 : ¬ ((71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn5 : ¬ ((77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn8 : ¬ ((11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6, if_neg hn7, if_neg hn8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem panel_bound_L1 :
    (0 : ℝ) ≤ ∫ t in (1 : ℝ)..(1573/1200 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (1 : ℝ) ≤ (1573/1200 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (1 : ℝ) (1573/1200 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) = 0 := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L1 ht.1 ht.2]
    ring
  have hz : (∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (fun t ht => hpt t ht)]
    simp
  rw [hz]

private theorem Xi2_eq_L2 {t : ℝ} (h1 : (1573/1200 : ℝ) < t) (h2 : t < (11/8 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp2 : (1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ) := ⟨by linarith, by linarith⟩
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn4 : ¬ ((71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn5 : ¬ ((77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn8 : ¬ ((11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_pos hp2, if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6, if_neg hn7, if_neg hn8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW2 : log ((t + 1) / ((47/25 : ℝ) * ((127/50 : ℝ) - t))) = log (t + 1) - log (47/25 : ℝ) - log ((127/50 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((127/50 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (47/25 : ℝ) * ((127/50 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (47/25 : ℝ) ≠ 0) hd.ne']
    ring
  rw [hW2]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_L2_A {t : ℝ} (ht : t ∈ Set.Icc (1573/1200 : ℝ) (11/8 : ℝ)) :
    (∑ k : Fin 8, ((![(40236772470689211/1000000000000000000 : ℝ), (20390400/16154879 : ℝ), (67288320000000/260980115504641 : ℝ), (928525141942272000000/4216102187383499293439 : ℝ), (7726859295628492800000000000/68110620688815757682092538881 : ℝ), (92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ), (988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ), (458647142400000000000000/11309604608465676977124479 : ℝ)] : Fin 8 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) ≤ ((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 8, ((![(40236772470689211/1000000000000000000 : ℝ), (20390400/16154879 : ℝ), (67288320000000/260980115504641 : ℝ), (928525141942272000000/4216102187383499293439 : ℝ), (7726859295628492800000000000/68110620688815757682092538881 : ℝ), (92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ), (988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ), (458647142400000000000000/11309604608465676977124479 : ℝ)] : Fin 8 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) = ((40236772470689211/1000000000000000000 : ℝ) + ((20390400/16154879 : ℝ) * (t - (3223/2400 : ℝ)) ^ 1) + ((67288320000000/260980115504641 : ℝ) * (t - (3223/2400 : ℝ)) ^ 2) + ((928525141942272000000/4216102187383499293439 : ℝ) * (t - (3223/2400 : ℝ)) ^ 3) + ((7726859295628492800000000000/68110620688815757682092538881 : ℝ) * (t - (3223/2400 : ℝ)) ^ 4) + ((92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ) * (t - (3223/2400 : ℝ)) ^ 5) + ((988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ) * (t - (3223/2400 : ℝ)) ^ 6) + ((458647142400000000000000/11309604608465676977124479 : ℝ) * (t - (3223/2400 : ℝ)) ^ 7)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB1 := lgB1
  have hsig_lgB2 := lgB2
  have hx_dec_m1_127_50 : |((3223/2400 : ℝ) - t) / (2873/2400 : ℝ)| ≤ (77/2873 : ℝ) := by
    have h1 : |t - (3223/2400 : ℝ)| ≤ (77/2400 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(3223/2400 : ℝ) - t| = |t - (3223/2400 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (2873/2400 : ℝ))]
    have h2 : |t - (3223/2400 : ℝ)| / (2873/2400 : ℝ) ≤ (77/2400 : ℝ) / (2873/2400 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((77/2400 : ℝ)) / (2873/2400 : ℝ) = (77/2873 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_127_50 := log_dec_series_poly (A := (127/50 : ℝ)) (c := (3223/2400 : ℝ)) (σ := (2873/2400 : ℝ)) (r := (77/2873 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_127_50 7
  have hsum_dec_m1_127_50 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (2873/2400 : ℝ) ^ (i + 1))) * (t - (3223/2400 : ℝ)) ^ (i + 1)) = (((2400/2873 : ℝ) * (t - (3223/2400 : ℝ)) ^ 1) + ((2880000/8254129 : ℝ) * (t - (3223/2400 : ℝ)) ^ 2) + ((4608000000/23714112617 : ℝ) * (t - (3223/2400 : ℝ)) ^ 3) + ((8294400000000/68130645548641 : ℝ) * (t - (3223/2400 : ℝ)) ^ 4) + ((15925248000000000/195739344661245593 : ℝ) * (t - (3223/2400 : ℝ)) ^ 5) + ((31850496000000000000/562359137211758588689 : ℝ) * (t - (3223/2400 : ℝ)) ^ 6) + ((458647142400000000000000/11309604608465676977124479 : ℝ) * (t - (3223/2400 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_127_50] at hlg_dec_m1_127_50
  have hlo_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).1
  have hup_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).2
  have hsig_lgB3 := lgB3
  have hx_inc_1 : |(t - (3223/2400 : ℝ)) / (5623/2400 : ℝ)| ≤ (77/5623 : ℝ) := by
    have h1 : |t - (3223/2400 : ℝ)| ≤ (77/2400 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (5623/2400 : ℝ))]
    have h2 : |t - (3223/2400 : ℝ)| / (5623/2400 : ℝ) ≤ (77/2400 : ℝ) / (5623/2400 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((77/2400 : ℝ)) / (5623/2400 : ℝ) = (77/5623 : ℝ) := by norm_num
    linarith
  have hlg_inc_1 := log_inc_series_poly (γ := (1 : ℝ)) (c := (3223/2400 : ℝ)) (σ := (5623/2400 : ℝ)) (r := (77/5623 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_1 6
  have hsum_inc_1 : (∑ i ∈ Finset.range 6, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (5623/2400 : ℝ) ^ (i + 1))) * (t - (3223/2400 : ℝ)) ^ (i + 1)) = (((2400/5623 : ℝ) * (t - (3223/2400 : ℝ)) ^ 1) + ((-2880000/31618129 : ℝ) * (t - (3223/2400 : ℝ)) ^ 2) + ((4608000000/177788739367 : ℝ) * (t - (3223/2400 : ℝ)) ^ 3) + ((-8294400000000/999706081460641 : ℝ) * (t - (3223/2400 : ℝ)) ^ 4) + ((15925248000000000/5621347296053184343 : ℝ) * (t - (3223/2400 : ℝ)) ^ 5) + ((-31850496000000000000/31608835845707055560689 : ℝ) * (t - (3223/2400 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_1] at hlg_inc_1
  have hlo_inc_1 := (abs_le.mp hlg_inc_1).1
  have hup_inc_1 := (abs_le.mp hlg_inc_1).2
  linarith [hc_lgB1.1, hc_lgB1.2, hlo_dec_m1_127_50, hup_dec_m1_127_50, hsig_lgB2.1, hsig_lgB2.2, hlo_inc_1, hup_inc_1, hsig_lgB3.1, hsig_lgB3.2]

private theorem panel_bound_L2 :
    (191175582498141/500000000000000000 : ℝ) ≤ ∫ t in (1573/1200 : ℝ)..(11/8 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (1573/1200 : ℝ) ≤ (11/8 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (1573/1200 : ℝ) (11/8 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L2 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (1 / 5) * ((((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/1200 : ℝ) (11/8 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    sigma0_div_five_int (a := (1573/1200 : ℝ)) (b := (11/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 8, ((![(40236772470689211/1000000000000000000 : ℝ), (20390400/16154879 : ℝ), (67288320000000/260980115504641 : ℝ), (928525141942272000000/4216102187383499293439 : ℝ), (7726859295628492800000000000/68110620688815757682092538881 : ℝ), (92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ), (988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ), (458647142400000000000000/11309604608465676977124479 : ℝ)] : Fin 8 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 1, ((![(0 : ℝ)] : Fin 1 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (1573/1200 : ℝ) (11/8 : ℝ), PA t ≤ ((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1))) := by
    intro t ht
    simpa only [hPA] using pt_L2_A ht
  have hBineq : ∀ t ∈ Set.Icc (1573/1200 : ℝ) (11/8 : ℝ), PB t ≤ (0 : ℝ) := by
    intro t ht; simp [hPB]
  have hpoint : ∀ t ∈ Set.Icc (1573/1200 : ℝ) (11/8 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ ((0 : ℝ)) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (1573/1200 : ℝ) (11/8 : ℝ) := by
    have h := int_poly_shift_div (a := (1573/1200 : ℝ)) (b := (11/8 : ℝ)) (c := (3223/2400 : ℝ)) (by norm_num) (by norm_num) 7 ((![(40236772470689211/1000000000000000000 : ℝ), (20390400/16154879 : ℝ), (67288320000000/260980115504641 : ℝ), (928525141942272000000/4216102187383499293439 : ℝ), (7726859295628492800000000000/68110620688815757682092538881 : ℝ), (92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ), (988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ), (458647142400000000000000/11309604608465676977124479 : ℝ)] : Fin 8 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (1573/1200 : ℝ) (11/8 : ℝ) := by
    simp only [hPB]
    have h0 : (fun t : ℝ => (∑ k : Fin 1, ((![(0 : ℝ)] : Fin 1 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) / ((9/2 : ℝ) - t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [Fin.sum_univ_one]
    rw [h0]
    exact intervalIntegrable_const
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (log (t + 1)))) / t + ((0 : ℝ)) / ((9/2 : ℝ) - t))) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), PA t / t) + ∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), PA t / t) = (-613106455974817128485436261568562868752535818563606261393661368459/357483435548843599714333074393222462126292006031000000000000000000 : ℝ) * log ((11/8 : ℝ) / (1573/1200 : ℝ)) + (57133048398730348931030707326011707250110528/681163020913169634373491033751471879766060325 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (1573/1200 : ℝ)) (b := (11/8 : ℝ)) (c := (3223/2400 : ℝ)) (by norm_num) (by norm_num) 7 ((![(40236772470689211/1000000000000000000 : ℝ), (20390400/16154879 : ℝ), (67288320000000/260980115504641 : ℝ), (928525141942272000000/4216102187383499293439 : ℝ), (7726859295628492800000000000/68110620688815757682092538881 : ℝ), (92638547390864193909424128000000000/1100318835842715218647525432425350399 : ℝ), (988845682218022622225498112000000000000000/17775517654459927388709317010254212228446721 : ℝ), (458647142400000000000000/11309604608465676977124479 : ℝ)] : Fin 8 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (1573/1200 : ℝ)) (b := (11/8 : ℝ)) (m := (3223/2400 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), PB t / ((9/2 : ℝ) - t)) = 0 := by
    simp only [hPB]
    have h0 : (fun t : ℝ => (∑ k : Fin 1, ((![(0 : ℝ)] : Fin 1 → ℝ)) k * (t - (3223/2400 : ℝ)) ^ (k : ℕ)) / ((9/2 : ℝ) - t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [Fin.sum_univ_one]
    rw [h0]; simp
  have hlrA0 := lgB4
  have hlrB0 := lgB5
  have hlrA : (47790663836348469/1000000000000000000 : ℝ) ≤ log ((11/8 : ℝ) / (1573/1200 : ℝ)) ∧ log ((11/8 : ℝ) / (1573/1200 : ℝ)) ≤ (4779066383634847/100000000000000000 : ℝ) := by
    have he : log ((11/8 : ℝ) / (1573/1200 : ℝ)) = log (150/143 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (10162683230622881/500000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (1573/1200 : ℝ)) / ((9/2 : ℝ) - (11/8 : ℝ))) ∧ log (((9/2 : ℝ) - (1573/1200 : ℝ)) / ((9/2 : ℝ) - (11/8 : ℝ))) ≤ (20325366461245763/1000000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (1573/1200 : ℝ)) / ((9/2 : ℝ) - (11/8 : ℝ))) = log (3827/3750 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-2930076453338746827573584872319107410025302508039659137882407519515165152579090773/35748343554884359971433307439322246212629200603100000000000000000000000000000000000 : ℝ) ≤ (-613106455974817128485436261568562868752535818563606261393661368459/357483435548843599714333074393222462126292006031000000000000000000 : ℝ) * log ((11/8 : ℝ) / (1573/1200 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (0 : ℝ) ≤ (0 : ℝ) * log (((9/2 : ℝ) - (1573/1200 : ℝ)) / ((9/2 : ℝ) - (11/8 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (191175582498141/500000000000000000 : ℝ) ≤ (1 / 5) * (((-2930076453338746827573584872319107410025302508039659137882407519515165152579090773/35748343554884359971433307439322246212629200603100000000000000000000000000000000000 : ℝ) + (57133048398730348931030707326011707250110528/681163020913169634373491033751471879766060325 : ℝ)) + ((0 : ℝ) + (0 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_L3 {t : ℝ} (h1 : (11/8 : ℝ) < t) (h2 : t < (4387/3186 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp2 : (1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ) := ⟨by linarith, by linarith⟩
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn4 : ¬ ((71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn5 : ¬ ((77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_pos hp2, if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6, if_neg hn7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW2 : log ((t + 1) / ((47/25 : ℝ) * ((127/50 : ℝ) - t))) = log (t + 1) - log (47/25 : ℝ) - log ((127/50 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((127/50 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (47/25 : ℝ) * ((127/50 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (47/25 : ℝ) ≠ 0) hd.ne']
    ring
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW2, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_L3_A {t : ℝ} (ht : t ∈ Set.Icc (11/8 : ℝ) (4387/3186 : ℝ)) :
    (∑ k : Fin 4, ((![(41443856041820489/500000000000000000 : ℝ), (429134382974862/223464052895825 : ℝ), (24244404033899942693951002722/49936182936628073568302430625 : ℝ), (3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) ≤ ((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 4, ((![(41443856041820489/500000000000000000 : ℝ), (429134382974862/223464052895825 : ℝ), (24244404033899942693951002722/49936182936628073568302430625 : ℝ), (3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) = ((41443856041820489/500000000000000000 : ℝ) + ((429134382974862/223464052895825 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((24244404033899942693951002722/49936182936628073568302430625 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB6 := lgB6
  have hc_lgB1 := lgB1
  have hsig_lgB7 := lgB7
  have hx_dec_m1_127_50 : |((35071/25488 : ℝ) - t) / (741713/637200 : ℝ)| ≤ (625/741713 : ℝ) := by
    have h1 : |t - (35071/25488 : ℝ)| ≤ (25/25488 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(35071/25488 : ℝ) - t| = |t - (35071/25488 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (741713/637200 : ℝ))]
    have h2 : |t - (35071/25488 : ℝ)| / (741713/637200 : ℝ) ≤ (25/25488 : ℝ) / (741713/637200 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((25/25488 : ℝ)) / (741713/637200 : ℝ) = (625/741713 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_127_50 := log_dec_series_poly (A := (127/50 : ℝ)) (c := (35071/25488 : ℝ)) (σ := (741713/637200 : ℝ)) (r := (625/741713 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_127_50 3
  have hsum_dec_m1_127_50 : (∑ i ∈ Finset.range 3, (1 / ((i : ℝ) + 1) * (1 / (741713/637200 : ℝ) ^ (i + 1))) * (t - (35071/25488 : ℝ)) ^ (i + 1)) = (((637200/741713 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((203011920000/550138174369 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((86239463616000000/408044635725754097 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_127_50] at hlg_dec_m1_127_50
  have hlo_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).1
  have hup_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).2
  have hsig_lgB8 := lgB8
  have hx_dec_m1_47_16 : |((35071/25488 : ℝ) - t) / (4975/3186 : ℝ)| ≤ (1/1592 : ℝ) := by
    have h1 : |t - (35071/25488 : ℝ)| ≤ (25/25488 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(35071/25488 : ℝ) - t| = |t - (35071/25488 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (4975/3186 : ℝ))]
    have h2 : |t - (35071/25488 : ℝ)| / (4975/3186 : ℝ) ≤ (25/25488 : ℝ) / (4975/3186 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((25/25488 : ℝ)) / (4975/3186 : ℝ) = (1/1592 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (35071/25488 : ℝ)) (σ := (4975/3186 : ℝ)) (r := (1/1592 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 3
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 3, (1 / ((i : ℝ) + 1) * (1 / (4975/3186 : ℝ) ^ (i + 1))) * (t - (35071/25488 : ℝ)) ^ (i + 1)) = (((3186/4975 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((5075298/24750625 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((10779932952/123134359375 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB9 := lgB9
  have hx_inc_1 : |(t - (35071/25488 : ℝ)) / (60559/25488 : ℝ)| ≤ (25/60559 : ℝ) := by
    have h1 : |t - (35071/25488 : ℝ)| ≤ (25/25488 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (60559/25488 : ℝ))]
    have h2 : |t - (35071/25488 : ℝ)| / (60559/25488 : ℝ) ≤ (25/25488 : ℝ) / (60559/25488 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((25/25488 : ℝ)) / (60559/25488 : ℝ) = (25/60559 : ℝ) := by norm_num
    linarith
  have hlg_inc_1 := log_inc_series_poly (γ := (1 : ℝ)) (c := (35071/25488 : ℝ)) (σ := (60559/25488 : ℝ)) (r := (25/60559 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_1 3
  have hsum_inc_1 : (∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (60559/25488 : ℝ) ^ (i + 1))) * (t - (35071/25488 : ℝ)) ^ (i + 1)) = (((25488/60559 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((-324819072/3667392481 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((5519325671424/222093621256879 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_1] at hlg_inc_1
  have hlo_inc_1 := (abs_le.mp hlg_inc_1).1
  have hup_inc_1 := (abs_le.mp hlg_inc_1).2
  linarith [hc_lgB6.1, hc_lgB6.2, hc_lgB1.1, hc_lgB1.2, hlo_dec_m1_127_50, hup_dec_m1_127_50, hsig_lgB7.1, hsig_lgB7.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB8.1, hsig_lgB8.2, hlo_inc_1, hup_inc_1, hsig_lgB9.1, hsig_lgB9.2]

private theorem pt_L3_B {t : ℝ} (ht : t ∈ Set.Icc (11/8 : ℝ) (4387/3186 : ℝ)) :
    (∑ k : Fin 4, ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) ≤ ((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 4, ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) = ((313971752782211/500000000000000000 : ℝ) + ((3186/4975 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((5075298/24750625 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((10779932952/123134359375 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB6 := lgB6
  have hsig_lgB8 := lgB8
  have hx_dec_m1_47_16 : |((35071/25488 : ℝ) - t) / (4975/3186 : ℝ)| ≤ (1/1592 : ℝ) := by
    have h1 : |t - (35071/25488 : ℝ)| ≤ (25/25488 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(35071/25488 : ℝ) - t| = |t - (35071/25488 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (4975/3186 : ℝ))]
    have h2 : |t - (35071/25488 : ℝ)| / (4975/3186 : ℝ) ≤ (25/25488 : ℝ) / (4975/3186 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((25/25488 : ℝ)) / (4975/3186 : ℝ) = (1/1592 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (35071/25488 : ℝ)) (σ := (4975/3186 : ℝ)) (r := (1/1592 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 3
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 3, (1 / ((i : ℝ) + 1) * (1 / (4975/3186 : ℝ) ^ (i + 1))) * (t - (35071/25488 : ℝ)) ^ (i + 1)) = (((3186/4975 : ℝ) * (t - (35071/25488 : ℝ)) ^ 1) + ((5075298/24750625 : ℝ) * (t - (35071/25488 : ℝ)) ^ 2) + ((10779932952/123134359375 : ℝ) * (t - (35071/25488 : ℝ)) ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  linarith [hc_lgB6.1, hc_lgB6.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB8.1, hsig_lgB8.2]

private theorem panel_bound_L3 :
    (23713059572829/1000000000000000000 : ℝ) ≤ ∫ t in (11/8 : ℝ)..(4387/3186 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (11/8 : ℝ) ≤ (4387/3186 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (11/8 : ℝ) (4387/3186 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L3 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (1 / 5) * ((((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (11/8 : ℝ) (4387/3186 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    sigma0_div_five_int (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 4, ((![(41443856041820489/500000000000000000 : ℝ), (429134382974862/223464052895825 : ℝ), (24244404033899942693951002722/49936182936628073568302430625 : ℝ), (3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 4, ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ)) k * (t - (35071/25488 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (11/8 : ℝ) (4387/3186 : ℝ), PA t ≤ ((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1))) := by
    intro t ht
    simpa only [hPA] using pt_L3_A ht
  have hBineq : ∀ t ∈ Set.Icc (11/8 : ℝ) (4387/3186 : ℝ), PB t ≤ ((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t)))) := by
    intro t ht
    simpa only [hPB] using pt_L3_B ht
  have hpoint : ∀ t ∈ Set.Icc (11/8 : ℝ) (4387/3186 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (11/8 : ℝ) (4387/3186 : ℝ) := by
    have h := int_poly_shift_div (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (c := (35071/25488 : ℝ)) (by norm_num) (by norm_num) 3 ((![(41443856041820489/500000000000000000 : ℝ), (429134382974862/223464052895825 : ℝ), (24244404033899942693951002722/49936182936628073568302430625 : ℝ), (3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ)] : Fin 4 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (11/8 : ℝ) (4387/3186 : ℝ) := by
    have h := int_poly_shift_sub (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (c := (35071/25488 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 3 ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (25/16 : ℝ)) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t))) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), PA t / t) + ∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), PA t / t) = (-2660684834413139922595455771533891578506317428676873754221/1071258415215959963110253175670648071805500000000000000000 : ℝ) * log ((4387/3186 : ℝ) / (11/8 : ℝ)) + (235192536272548433270012286671025184181339/64275504912957597786615190540238884308330000 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (c := (35071/25488 : ℝ)) (by norm_num) (by norm_num) 3 ((![(41443856041820489/500000000000000000 : ℝ), (429134382974862/223464052895825 : ℝ), (24244404033899942693951002722/49936182936628073568302430625 : ℝ), (3612657868012219410461219367597026072582376/11158941825166249615731803913235917414640625 : ℝ)] : Fin 4 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (m := (35071/25488 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), PB t / ((9/2 : ℝ) - t)) = (78865400830075823717673167/11820898500000000000000000 : ℝ) * log (((9/2 : ℝ) - (11/8 : ℝ)) / ((9/2 : ℝ) - (4387/3186 : ℝ))) + (-2376881/567403128 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (c := (35071/25488 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 3 ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (4387/3186 : ℝ)) ((9/2 : ℝ) - (11/8 : ℝ)),
        (∑ k : Fin 4, ((![(313971752782211/500000000000000000 : ℝ), (3186/4975 : ℝ), (5075298/24750625 : ℝ), (10779932952/123134359375 : ℝ)] : Fin 4 → ℝ)) k * (((9/2 : ℝ) - (35071/25488 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 4, ((![(78865400830075823717673167/11820898500000000000000000 : ℝ), (-28274489937/6304479200 : ℝ), (10102380669/9850748750 : ℝ), (-10779932952/123134359375 : ℝ)] : Fin 4 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (4387/3186 : ℝ)) (b := (9/2 : ℝ) - (11/8 : ℝ)) (c := 0) (by norm_num) (by norm_num) 3 ((![(78865400830075823717673167/11820898500000000000000000 : ℝ), (-28274489937/6304479200 : ℝ), (10102380669/9850748750 : ℝ), (-10779932952/123134359375 : ℝ)] : Fin 4 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (4387/3186 : ℝ)) (b := (9/2 : ℝ) - (11/8 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB10
  have hlrB0 := lgB11
  have hlrA : (1425679577685527/1000000000000000000 : ℝ) ≤ log ((4387/3186 : ℝ) / (11/8 : ℝ)) ∧ log ((4387/3186 : ℝ) / (11/8 : ℝ)) ≤ (178209947210691/125000000000000000 : ℝ) := by
    have he : log ((4387/3186 : ℝ) / (11/8 : ℝ)) = log (17548/17523 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (627943505720201/1000000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (11/8 : ℝ)) / ((9/2 : ℝ) - (4387/3186 : ℝ))) ∧ log (((9/2 : ℝ) - (11/8 : ℝ)) / ((9/2 : ℝ) - (4387/3186 : ℝ))) ≤ (313971752860101/500000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (11/8 : ℝ)) / ((9/2 : ℝ) - (4387/3186 : ℝ))) = log (1593/1592 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-158053501295017263385553046305819366289868106232252159076924881479192237/44635767300664998462927215652943669658562500000000000000000000000000000000 : ℝ) ≤ (-2660684834413139922595455771533891578506317428676873754221/1071258415215959963110253175670648071805500000000000000000 : ℝ) * log ((4387/3186 : ℝ) / (11/8 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (49523016277266662704259257247722267546567/11820898500000000000000000000000000000000000 : ℝ) ≤ (78865400830075823717673167/11820898500000000000000000 : ℝ) * log (((9/2 : ℝ) - (11/8 : ℝ)) / ((9/2 : ℝ) - (4387/3186 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (23713059572829/1000000000000000000 : ℝ) ≤ (1 / 5) * (((-158053501295017263385553046305819366289868106232252159076924881479192237/44635767300664998462927215652943669658562500000000000000000000000000000000 : ℝ) + (235192536272548433270012286671025184181339/64275504912957597786615190540238884308330000 : ℝ)) + ((49523016277266662704259257247722267546567/11820898500000000000000000000000000000000000 : ℝ) + (-2376881/567403128 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_L4 {t : ℝ} (h1 : (4387/3186 : ℝ) < t) (h2 : t < (77/50 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp2 : (1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ) := ⟨by linarith, by linarith⟩
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn4 : ¬ ((71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn5 : ¬ ((77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp6 : (4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ) := ⟨by linarith, by linarith⟩
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_pos hp2, if_neg hn3, if_neg hn4, if_neg hn5, if_pos hp6, if_neg hn7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW2 : log ((t + 1) / ((47/25 : ℝ) * ((127/50 : ℝ) - t))) = log (t + 1) - log (47/25 : ℝ) - log ((127/50 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((127/50 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (47/25 : ℝ) * ((127/50 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (47/25 : ℝ) ≠ 0) hd.ne']
    ring
  have hW6 : log ((81/4 : ℝ) / (((1143/100 : ℝ) - (177/50 : ℝ) * t) * ((1287/200 : ℝ) - (243/100 : ℝ) * t))) =
      log (1250/531 : ℝ) - log ((381/118 : ℝ) - t) - log ((143/54 : ℝ) - t) := by
    have hf1 : ((1143/100 : ℝ) - (177/50 : ℝ) * t) = ((177/50 : ℝ)) * ((381/118 : ℝ) - t) := by ring
    have hf2 : ((1287/200 : ℝ) - (243/100 : ℝ) * t) = ((243/100 : ℝ)) * ((143/54 : ℝ) - t) := by ring
    have hfac : ((177/50 : ℝ)) * ((243/100 : ℝ)) * (1250/531 : ℝ) = (81/4 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (381/118 : ℝ) - t := by linarith
    have hd2 : (0 : ℝ) < (143/54 : ℝ) - t := by linarith
    rw [hf1, hf2, Real.log_div (by norm_num) (mul_pos (mul_pos (by norm_num) hd1) (mul_pos (by norm_num) hd2)).ne',
      Real.log_mul (mul_pos (by norm_num) hd1).ne' (mul_pos (by norm_num) hd2).ne',
      Real.log_mul (by norm_num) hd1.ne', Real.log_mul (by norm_num) hd2.ne']
    have hc : log (81/4 : ℝ) = log (177/50 : ℝ) + log (243/100 : ℝ) + log (1250/531 : ℝ) := by
      rw [← hfac, Real.log_mul (mul_pos (by norm_num) (by norm_num)).ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hc]; ring
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW2, hW6, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_L4_A {t : ℝ} (ht : t ∈ Set.Icc (4387/3186 : ℝ) (77/50 : ℝ)) :
    (∑ k : Fin 11, ((![(71221754892691851/200000000000000000 : ℝ), (7104065311930128000075/2081508341281978497161 : ℝ), (1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ), (5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ), (4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ), (10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ), (4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ), (162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ), (42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ), (7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ), (83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 11, ((![(71221754892691851/200000000000000000 : ℝ), (7104065311930128000075/2081508341281978497161 : ℝ), (1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ), (5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ), (4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ), (10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ), (4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ), (162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ), (42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ), (7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ), (83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) = ((71221754892691851/200000000000000000 : ℝ) + ((7104065311930128000075/2081508341281978497161 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9) + ((83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ) * (t - (58084/39825 : ℝ)) ^ 10)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hc_lgB1 := lgB1
  have hsig_lgB13 := lgB13
  have hx_dec_m1_127_50 : |((58084/39825 : ℝ) - t) / (86143/79650 : ℝ)| ≤ (6493/86143 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (86143/79650 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (86143/79650 : ℝ) ≤ (6493/79650 : ℝ) / (86143/79650 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (86143/79650 : ℝ) = (6493/86143 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_127_50 := log_dec_series_poly (A := (127/50 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (86143/79650 : ℝ)) (r := (6493/86143 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_127_50 10
  have hsum_dec_m1_127_50 : (∑ i ∈ Finset.range 10, (1 / ((i : ℝ) + 1) * (1 / (86143/79650 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((79650/86143 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((3172061250/7420616449 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((168436452375000/639234162766207 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((10061972573751562500/55065548483169369601 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((641148892399449562500000/4743511542985659005538943 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((42556257733013464710937500000/408620314847413623714141166849 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((20337635570607134785357031250000000/246398458473305262513250837751113849 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((202486584149857285706710942382812500000/3032214629752276461239852416627742899201 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((14336050157809895828035134720703125000000000/261204064850750351200584606725563656565871743 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9) + ((1027679755562602382432698632453603515625000000000/22500901758438187503471959777160230067553889557249 : ℝ) * (t - (58084/39825 : ℝ)) ^ 10)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_127_50] at hlg_dec_m1_127_50
  have hlo_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).1
  have hup_dec_m1_127_50 := (abs_le.mp hlg_dec_m1_127_50).2
  have hsig_lgB14 := lgB14
  have hx_dec_m1_143_54 : |((58084/39825 : ℝ) - t) / (94757/79650 : ℝ)| ≤ (6493/94757 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (94757/79650 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (94757/79650 : ℝ) ≤ (6493/79650 : ℝ) / (94757/79650 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (94757/79650 : ℝ) = (6493/94757 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (94757/79650 : ℝ)) (r := (6493/94757 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 10
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 10, (1 / ((i : ℝ) + 1) * (1 / (94757/79650 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((79650/94757 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((3172061250/8978889049 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((168436452375000/850812589616093 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((10061972573751562500/80620448554252124401 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((641148892399449562500000/7639351843655268551865557 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((42556257733013464710937500000/723882062649242282169124584649 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((20337635570607134785357031250000000/480150248273179756520498167873097051 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((202486584149857285706710942382812500000/6499656725088813455516120699021579608801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((14336050157809895828035134720703125000000000/615887972299240696604341049077187818991156357 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9) + ((1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ) * (t - (58084/39825 : ℝ)) ^ 10)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB15 := lgB15
  have hx_dec_m1_381_118 : |((58084/39825 : ℝ) - t) / (141007/79650 : ℝ)| ≤ (6493/141007 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (141007/79650 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (141007/79650 : ℝ) ≤ (6493/79650 : ℝ) / (141007/79650 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (141007/79650 : ℝ) = (6493/141007 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (141007/79650 : ℝ)) (r := (6493/141007 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 8
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) * (1 / (141007/79650 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((79650/141007 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((3172061250/19882974049 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((168436452375000/2803638521727343 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((10061972573751562500/395332657033207454401 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((641148892399449562500000/55744671970281483522721807 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((42556257733013464710937500000/7860388960513481147088433839649 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((20337635570607134785357031250000000/7758589063085871052752491532991705801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((202486584149857285706710942382812500000/156287909716935631362210081941794494268801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB16 := lgB16
  have hx_dec_m1_47_16 : |((58084/39825 : ℝ) - t) / (942431/637200 : ℝ)| ≤ (1208/21917 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (942431/637200 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (942431/637200 : ℝ) ≤ (6493/79650 : ℝ) / (942431/637200 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (942431/637200 : ℝ) = (1208/21917 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (942431/637200 : ℝ)) (r := (1208/21917 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 9
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (942431/637200 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((637200/942431 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((203011920000/888176189761 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((86239463616000000/837044774692648991 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((41213839662086400000000/788856944058367881237121 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((21009166906145163264000000000/743443238645871700682181181151 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((11155867627163081693184000000000000/700643954840267512745608692733318081 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((42651113112169893929381068800000000000000/4622160081028477066130497221309475846764377 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((3397161159384332051475202129920000000000000000/622295278189106952844347232396558661677428368641 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((1924152080675285673955554486386688000000000000000000/586470361319038254676051006574721176083320494886706271 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB17 := lgB17
  have hx_inc_1 : |(t - (58084/39825 : ℝ)) / (97909/39825 : ℝ)| ≤ (6493/195818 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (97909/39825 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (97909/39825 : ℝ) ≤ (6493/79650 : ℝ) / (97909/39825 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (97909/39825 : ℝ) = (6493/195818 : ℝ) := by norm_num
    linarith
  have hlg_inc_1 := log_inc_series_poly (γ := (1 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (97909/39825 : ℝ)) (r := (6493/195818 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_1 8
  have hsum_inc_1 : (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (97909/39825 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((39825/97909 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((-1586030625/19172344562 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((21054556546875/938572541860429 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((-2515493143437890625/367578796004050971844 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((20035902887482798828125/8997318084490156650568549 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((-1329883054156670772216796875/1761836832668693495001032128082 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((158887777895368240510601806640625/603748888574156889907196191199331883 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((-6327705754683040178334716949462890625/67557085635893859353055625010440440380168 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_1] at hlg_inc_1
  have hlo_inc_1 := (abs_le.mp hlg_inc_1).1
  have hup_inc_1 := (abs_le.mp hlg_inc_1).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hc_lgB1.1, hc_lgB1.2, hlo_dec_m1_127_50, hup_dec_m1_127_50, hsig_lgB13.1, hsig_lgB13.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB14.1, hsig_lgB14.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB15.1, hsig_lgB15.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB16.1, hsig_lgB16.2, hlo_inc_1, hup_inc_1, hsig_lgB17.1, hsig_lgB17.2]

private theorem pt_L4_B {t : ℝ} (ht : t ∈ Set.Icc (4387/3186 : ℝ) (77/50 : ℝ)) :
    (∑ k : Fin 11, ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 11, ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) = ((83101800469356989/500000000000000000 : ℝ) + ((708416797228200/340329671491537 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((85870753653731800030882852500/115824285297537492230262622369 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9) + ((1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ) * (t - (58084/39825 : ℝ)) ^ 10)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hsig_lgB14 := lgB14
  have hx_dec_m1_143_54 : |((58084/39825 : ℝ) - t) / (94757/79650 : ℝ)| ≤ (6493/94757 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (94757/79650 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (94757/79650 : ℝ) ≤ (6493/79650 : ℝ) / (94757/79650 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (94757/79650 : ℝ) = (6493/94757 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (94757/79650 : ℝ)) (r := (6493/94757 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 10
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 10, (1 / ((i : ℝ) + 1) * (1 / (94757/79650 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((79650/94757 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((3172061250/8978889049 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((168436452375000/850812589616093 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((10061972573751562500/80620448554252124401 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((641148892399449562500000/7639351843655268551865557 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((42556257733013464710937500000/723882062649242282169124584649 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((20337635570607134785357031250000000/480150248273179756520498167873097051 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((202486584149857285706710942382812500000/6499656725088813455516120699021579608801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((14336050157809895828035134720703125000000000/615887972299240696604341049077187818991156357 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9) + ((1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ) * (t - (58084/39825 : ℝ)) ^ 10)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB15 := lgB15
  have hx_dec_m1_381_118 : |((58084/39825 : ℝ) - t) / (141007/79650 : ℝ)| ≤ (6493/141007 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (141007/79650 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (141007/79650 : ℝ) ≤ (6493/79650 : ℝ) / (141007/79650 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (141007/79650 : ℝ) = (6493/141007 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (141007/79650 : ℝ)) (r := (6493/141007 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 8
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) * (1 / (141007/79650 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((79650/141007 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((3172061250/19882974049 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((168436452375000/2803638521727343 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((10061972573751562500/395332657033207454401 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((641148892399449562500000/55744671970281483522721807 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((42556257733013464710937500000/7860388960513481147088433839649 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((20337635570607134785357031250000000/7758589063085871052752491532991705801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((202486584149857285706710942382812500000/156287909716935631362210081941794494268801 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB16 := lgB16
  have hx_dec_m1_47_16 : |((58084/39825 : ℝ) - t) / (942431/637200 : ℝ)| ≤ (1208/21917 : ℝ) := by
    have h1 : |t - (58084/39825 : ℝ)| ≤ (6493/79650 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(58084/39825 : ℝ) - t| = |t - (58084/39825 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (942431/637200 : ℝ))]
    have h2 : |t - (58084/39825 : ℝ)| / (942431/637200 : ℝ) ≤ (6493/79650 : ℝ) / (942431/637200 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((6493/79650 : ℝ)) / (942431/637200 : ℝ) = (1208/21917 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (58084/39825 : ℝ)) (σ := (942431/637200 : ℝ)) (r := (1208/21917 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 9
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (942431/637200 : ℝ) ^ (i + 1))) * (t - (58084/39825 : ℝ)) ^ (i + 1)) = (((637200/942431 : ℝ) * (t - (58084/39825 : ℝ)) ^ 1) + ((203011920000/888176189761 : ℝ) * (t - (58084/39825 : ℝ)) ^ 2) + ((86239463616000000/837044774692648991 : ℝ) * (t - (58084/39825 : ℝ)) ^ 3) + ((41213839662086400000000/788856944058367881237121 : ℝ) * (t - (58084/39825 : ℝ)) ^ 4) + ((21009166906145163264000000000/743443238645871700682181181151 : ℝ) * (t - (58084/39825 : ℝ)) ^ 5) + ((11155867627163081693184000000000000/700643954840267512745608692733318081 : ℝ) * (t - (58084/39825 : ℝ)) ^ 6) + ((42651113112169893929381068800000000000000/4622160081028477066130497221309475846764377 : ℝ) * (t - (58084/39825 : ℝ)) ^ 7) + ((3397161159384332051475202129920000000000000000/622295278189106952844347232396558661677428368641 : ℝ) * (t - (58084/39825 : ℝ)) ^ 8) + ((1924152080675285673955554486386688000000000000000000/586470361319038254676051006574721176083320494886706271 : ℝ) * (t - (58084/39825 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB14.1, hsig_lgB14.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB15.1, hsig_lgB15.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB16.1, hsig_lgB16.2]

private theorem panel_bound_L4 :
    (9723873101609249/1000000000000000000 : ℝ) ≤ ∫ t in (4387/3186 : ℝ)..(77/50 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (4387/3186 : ℝ) ≤ (77/50 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (4387/3186 : ℝ) (77/50 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L4 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (4387/3186 : ℝ) (77/50 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    sigma0_div_five_int (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 11, ((![(71221754892691851/200000000000000000 : ℝ), (7104065311930128000075/2081508341281978497161 : ℝ), (1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ), (5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ), (4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ), (10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ), (4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ), (162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ), (42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ), (7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ), (83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 11, ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ)) k * (t - (58084/39825 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (4387/3186 : ℝ) (77/50 : ℝ), PA t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1))) := by
    intro t ht
    simpa only [hPA] using pt_L4_A ht
  have hBineq : ∀ t ∈ Set.Icc (4387/3186 : ℝ) (77/50 : ℝ), PB t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
    intro t ht
    simpa only [hPB] using pt_L4_B ht
  have hpoint : ∀ t ∈ Set.Icc (4387/3186 : ℝ) (77/50 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (4387/3186 : ℝ) (77/50 : ℝ) := by
    have h := int_poly_shift_div (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (c := (58084/39825 : ℝ)) (by norm_num) (by norm_num) 10 ((![(71221754892691851/200000000000000000 : ℝ), (7104065311930128000075/2081508341281978497161 : ℝ), (1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ), (5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ), (4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ), (10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ), (4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ), (162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ), (42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ), (7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ), (83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ)] : Fin 11 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (4387/3186 : ℝ) (77/50 : ℝ) := by
    have h := int_poly_shift_sub (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (c := (58084/39825 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10 ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (47/25 : ℝ))) + (-(log ((127/50 : ℝ) - t))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log (t + 1)))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t))) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), PA t / t) + ∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), PA t / t) = (-426466363093779680773655238348557200040172942923134184936932174319726518921461821014917678242247574569661997662055395347960375350844508781624426942556857285426581052753292453232447775964480359566049771/211043962062428991569875295449663232170045007001411224435244936659083678875310712302126704611315463215914144871521308296738803026972415655716780917530633097321874064117119550524478815800000000000000000 : ℝ) * log ((77/50 : ℝ) / (4387/3186 : ℝ)) + (13937707116843856846677948058113334532579551449482291576854296318005136218727523912593575772172400309922387288655053061717247827021412236976428391125368731644246120560074149170562506244019923336571/52463248555195249771707976165916666199936345855285393189670394129811604839229486514846295670283466201985884693376137451721339193522183250712063697729679513859386148466322691178597684713704780310400 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (c := (58084/39825 : ℝ)) (by norm_num) (by norm_num) 10 ((![(71221754892691851/200000000000000000 : ℝ), (7104065311930128000075/2081508341281978497161 : ℝ), (1344527762042764838808769543058651031163125/1237907707093272419636012717903764595731406 : ℝ), (5835038066151176638468261151793158809236712699696199359277484375/9018503263181631664647275474944546689504704072551373028213384281 : ℝ), (4058927006633748441688602719304953563255440691647183940726156536868029318396191015625/10726908438966462002712314105256514238997722554897877860026662963544290041932663157852 : ℝ), (10201436126268154195825937548584900773739457576705157246234989901983399561815898421130793743676868150390625/39074261435784290797740151291941476198003722158698042469108816129670425620348272229123613427297694084501801 : ℝ), (4264580768606370242962074245514128949814850368008698153954770690733056520179559382946890189330942941571588094743729674560546875/23238114602290782482744040368942022418939470071615269354976029820107481785427248882432143261020267227795480549237336739250824846 : ℝ), (162365013048181839429028417440620742406919314069615683236077214009815631540851581824133196322115391767012888017858168235686041671543558279034423828125/1185073069818202846902607589885810925262824824340779519379320612241812883678753182424903586224945193932195718490030588161093084619815464829065621924047 : ℝ), (42123006719248328225363516350655414529698986471823576537678931130796395650752881449442412577299500273252121906168632174746596290295839263945939284583443365504302978515625/402732976302894645340576878244681098842711947329077327173754092848390029074240706900185134421952083987225698539767647254724661669249085795039608013861693844574626342388664 : ℝ), (7683842150049388238829882929356852872876746214788029055862355000991654657572378690296540252486430384973636905298291374614689367187500000000000/94346919102296209744865735667680848517098510503865267452948140874443823887063540382939477857024673676745495960104781312914547884606745306794021 : ℝ), (83098799946559962137822400239295878581134497876489733020611981460834220076947959003906250000000000/1313145799649932030729162060766709674860921070717597057100392394953218612426283162332815530666835001 : ℝ)] : Fin 11 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (m := (58084/39825 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), PB t / ((9/2 : ℝ) - t)) = (3886589013730805674118325325511242477655818819305972803573874825126164776854530906134449446635926393160200137774705136492313583381449464531722153498857/1668624036703022647898320787848219119304000681508058786281585665891548859646294936190094720394216440766380640647888451010686461006500000000000000000 : ℝ) * log (((9/2 : ℝ) - (4387/3186 : ℝ)) / ((9/2 : ℝ) - (77/50 : ℝ))) + (-164134273276668536576549955524318655732020682814769769087476738714534930944086813435351874898318558667462023345565436480605867918083/1314370021408982580865143906407074325033158826394194842907475580784790924702632920479819547197244758293098029017466521801365929525 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (c := (58084/39825 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10 ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (77/50 : ℝ)) ((9/2 : ℝ) - (4387/3186 : ℝ)),
        (∑ k : Fin 11, ((![(83101800469356989/500000000000000000 : ℝ), (708416797228200/340329671491537 : ℝ), (85870753653731800030882852500/115824285297537492230262622369 : ℝ), (14233115105108341092748489140777758521500000/39418440966052993563186020832825609210391153 : ℝ), (2716639870422918101651186659622312072319375404841028125000/13415265064685359685055006478902452705051592356248699172161 : ℝ), (564711213240496757639079476328090868251007680239235961894591812750000000/4565612752436261324231681615380622889823543359911179135452942334017501457 : ℝ), (124499707463934032135802709406331725914080361823074074738563412204580143674484375000000/1553813488194204860440055114468104014048060993128001216891425559221281295138791260669409 : ℝ), (200650985869476922159196541100965204787698707477749386058811919224925993680146646393267090625000000000/3701661837973770613646758227704443849265450931126293699879917862065512271331927711349518712410688041431 : ℝ), (6822297336565819670815410105609518367611951905219867768902308031803629204158045499736956330753315292666015625000000/179969336755767487774854660567326151347091960484749592666075744551664908273564770730435202979525922480865566717409921 : ℝ), (9592730639301091690183258541574523915686962846445647308247770593344847738896660466796875000000000/361200041646385515121761170199975419937557115400218511626101769327684804343502763440751593293414747 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ)) k * (((9/2 : ℝ) - (58084/39825 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 11, ((![(3886589013730805674118325325511242477655818819305972803573874825126164776854530906134449446635926393160200137774705136492313583381449464531722153498857/1668624036703022647898320787848219119304000681508058786281585665891548859646294936190094720394216440766380640647888451010686461006500000000000000000 : ℝ), (-7699080408757544711370107644755676235735914619807639927076807458528208015783004797314608364732455114344885627751363905280175656842900/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (10451198569388544681662052478340078088349340335198606941886096512400837512640096895518537028024000498433660955080262585950934981548750/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (-1212298800782211113745798958066203827431954427664624757340258102694159259512020798017809597252667211189792497984195550388173092500000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (650324706364577366466979248116956009279873940861079229140554593930822443946314052873387567283837263071306200312057098146266512500000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (-240481913025333901897803181100935268956237195824628841190858157924739393926823597129969020001902231956723156320209803960321750000000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (62023193630965627028425856180629338591818748874347673361632263140230457824085085025815188435864994625881221510351610672046875000000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (-77065359432996797739200308426728805390919669953919339229164279671224826693270354393017626429924902316047101670147952076562500000000/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (9005539026052274215633997307921834956497010075710763172380115382882157086583103303309897861225475676263352859905764306640625000000/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (-19240327342179944828231552090094510619651723519898338711949680952131050083144341880387566406250000000000/34226232346286552256392723204639070867023099583978505506154525356183429005177291355355298725704101181479 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (77/50 : ℝ)) (b := (9/2 : ℝ) - (4387/3186 : ℝ)) (c := 0) (by norm_num) (by norm_num) 10 ((![(3886589013730805674118325325511242477655818819305972803573874825126164776854530906134449446635926393160200137774705136492313583381449464531722153498857/1668624036703022647898320787848219119304000681508058786281585665891548859646294936190094720394216440766380640647888451010686461006500000000000000000 : ℝ), (-7699080408757544711370107644755676235735914619807639927076807458528208015783004797314608364732455114344885627751363905280175656842900/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (10451198569388544681662052478340078088349340335198606941886096512400837512640096895518537028024000498433660955080262585950934981548750/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (-1212298800782211113745798958066203827431954427664624757340258102694159259512020798017809597252667211189792497984195550388173092500000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (650324706364577366466979248116956009279873940861079229140554593930822443946314052873387567283837263071306200312057098146266512500000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (-240481913025333901897803181100935268956237195824628841190858157924739393926823597129969020001902231956723156320209803960321750000000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (62023193630965627028425856180629338591818748874347673361632263140230457824085085025815188435864994625881221510351610672046875000000/158916574924097395037935313128401820886095303000767503455389111037290367585361422494294735275639661025369584823608423905779662953 : ℝ), (-77065359432996797739200308426728805390919669953919339229164279671224826693270354393017626429924902316047101670147952076562500000000/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (9005539026052274215633997307921834956497010075710763172380115382882157086583103303309897861225475676263352859905764306640625000000/1112416024468681765265547191898812746202667121005372524187723777261032573097529957460063146929477627177587093765258967340457640671 : ℝ), (-19240327342179944828231552090094510619651723519898338711949680952131050083144341880387566406250000000000/34226232346286552256392723204639070867023099583978505506154525356183429005177291355355298725704101181479 : ℝ), (1027679755562602382432698632453603515625000000000/58359696591159150688137544787407086164145002920249 : ℝ)] : Fin 11 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (77/50 : ℝ)) (b := (9/2 : ℝ) - (4387/3186 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB18
  have hlrB0 := lgB19
  have hlrA : (111903005729317647/1000000000000000000 : ℝ) ≤ log ((77/50 : ℝ) / (4387/3186 : ℝ)) ∧ log ((77/50 : ℝ) / (4387/3186 : ℝ)) ≤ (6993937858082353/62500000000000000 : ℝ) := by
    have he : log ((77/50 : ℝ) / (4387/3186 : ℝ)) = log (122661/109675 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (10723414269335123/200000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (4387/3186 : ℝ)) / ((9/2 : ℝ) - (77/50 : ℝ))) ∧ log (((9/2 : ℝ) - (4387/3186 : ℝ)) / ((9/2 : ℝ) - (77/50 : ℝ))) ≤ (1675533479583613/31250000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (4387/3186 : ℝ)) / ((9/2 : ℝ) - (77/50 : ℝ))) = log (124375/117882 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-2982679242040280498073884138576740430883163397472289722412932145885101872243117596710591877957959722347720918221092094110720400223252023030484632162796711918048461772383482452245502867726933421760450795960473414791163/13190247628901811973117205965603952010627812937588201527202808541192729929706919518882919038207216450994634054470081768546175189185775978482298807345664568582617129007319971907779925987500000000000000000000000000000000 : ℝ) ≤ (-426466363093779680773655238348557200040172942923134184936932174319726518921461821014917678242247574569661997662055395347960375350844508781624426942556857285426581052753292453232447775964480359566049771/211043962062428991569875295449663232170045007001411224435244936659083678875310712302126704611315463215914144871521308296738803026972415655716780917530633097321874064117119550524478815800000000000000000 : ℝ) * log ((77/50 : ℝ) / (4387/3186 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (41677504088882043860755122579898882842874625310663852408952299019229882746387833374657475789371342234352765720964064718700740598311870062865420232875315752237530454411/333724807340604529579664157569643823860800136301611757256317133178309771929258987238018944078843288153276128129577690202137292201300000000000000000000000000000000000 : ℝ) ≤ (3886589013730805674118325325511242477655818819305972803573874825126164776854530906134449446635926393160200137774705136492313583381449464531722153498857/1668624036703022647898320787848219119304000681508058786281585665891548859646294936190094720394216440766380640647888451010686461006500000000000000000 : ℝ) * log (((9/2 : ℝ) - (4387/3186 : ℝ)) / ((9/2 : ℝ) - (77/50 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (9723873101609249/1000000000000000000 : ℝ) ≤ (1 / 5) * (((-2982679242040280498073884138576740430883163397472289722412932145885101872243117596710591877957959722347720918221092094110720400223252023030484632162796711918048461772383482452245502867726933421760450795960473414791163/13190247628901811973117205965603952010627812937588201527202808541192729929706919518882919038207216450994634054470081768546175189185775978482298807345664568582617129007319971907779925987500000000000000000000000000000000 : ℝ) + (13937707116843856846677948058113334532579551449482291576854296318005136218727523912593575772172400309922387288655053061717247827021412236976428391125368731644246120560074149170562506244019923336571/52463248555195249771707976165916666199936345855285393189670394129811604839229486514846295670283466201985884693376137451721339193522183250712063697729679513859386148466322691178597684713704780310400 : ℝ)) + ((41677504088882043860755122579898882842874625310663852408952299019229882746387833374657475789371342234352765720964064718700740598311870062865420232875315752237530454411/333724807340604529579664157569643823860800136301611757256317133178309771929258987238018944078843288153276128129577690202137292201300000000000000000000000000000000000 : ℝ) + (-164134273276668536576549955524318655732020682814769769087476738714534930944086813435351874898318558667462023345565436480605867918083/1314370021408982580865143906407074325033158826394194842907475580784790924702632920479819547197244758293098029017466521801365929525 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_L5 {t : ℝ} (h1 : (77/50 : ℝ) < t) (h2 : t < (71/46 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn4 : ¬ ((71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp6 : (4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ) := ⟨by linarith, by linarith⟩
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_pos hp5, if_pos hp6, if_neg hn7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  have hW6 : log ((81/4 : ℝ) / (((1143/100 : ℝ) - (177/50 : ℝ) * t) * ((1287/200 : ℝ) - (243/100 : ℝ) * t))) =
      log (1250/531 : ℝ) - log ((381/118 : ℝ) - t) - log ((143/54 : ℝ) - t) := by
    have hf1 : ((1143/100 : ℝ) - (177/50 : ℝ) * t) = ((177/50 : ℝ)) * ((381/118 : ℝ) - t) := by ring
    have hf2 : ((1287/200 : ℝ) - (243/100 : ℝ) * t) = ((243/100 : ℝ)) * ((143/54 : ℝ) - t) := by ring
    have hfac : ((177/50 : ℝ)) * ((243/100 : ℝ)) * (1250/531 : ℝ) = (81/4 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (381/118 : ℝ) - t := by linarith
    have hd2 : (0 : ℝ) < (143/54 : ℝ) - t := by linarith
    rw [hf1, hf2, Real.log_div (by norm_num) (mul_pos (mul_pos (by norm_num) hd1) (mul_pos (by norm_num) hd2)).ne',
      Real.log_mul (mul_pos (by norm_num) hd1).ne' (mul_pos (by norm_num) hd2).ne',
      Real.log_mul (by norm_num) hd1.ne', Real.log_mul (by norm_num) hd2.ne']
    have hc : log (81/4 : ℝ) = log (177/50 : ℝ) + log (243/100 : ℝ) + log (1250/531 : ℝ) := by
      rw [← hfac, Real.log_mul (mul_pos (by norm_num) (by norm_num)).ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hc]; ring
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW5, hW6, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_L5_A {t : ℝ} (ht : t ∈ Set.Icc (77/50 : ℝ) (71/46 : ℝ)) :
    (∑ k : Fin 5, ((![(323564937509145511/500000000000000000 : ℝ), (110696442646156925/36900230256557574 : ℝ), (1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ), (72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 5, ((![(323564937509145511/500000000000000000 : ℝ), (110696442646156925/36900230256557574 : ℝ), (1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ), (72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) = ((323564937509145511/500000000000000000 : ℝ) + ((110696442646156925/36900230256557574 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hc_lgB20 := lgB20
  have hsig_lgB21 := lgB21
  have hx_dec_m1_143_54 : |((1773/1150 : ℝ) - t) / (17177/15525 : ℝ)| ≤ (27/17177 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (17177/15525 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (17177/15525 : ℝ) ≤ (1/575 : ℝ) / (17177/15525 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (17177/15525 : ℝ) = (27/17177 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (17177/15525 : ℝ)) (r := (27/17177 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 4
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (17177/15525 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((15525/17177 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((241025625/590098658 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((1247307609375/5068062324233 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((58093351906640625/348216426173400964 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB22 := lgB22
  have hx_dec_m1_381_118 : |((1773/1150 : ℝ) - t) / (57234/33925 : ℝ)| ≤ (59/57234 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (57234/33925 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (57234/33925 : ℝ) ≤ (1/575 : ℝ) / (57234/33925 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (57234/33925 : ℝ) = (59/57234 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (57234/33925 : ℝ)) (r := (59/57234 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 4
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (57234/33925 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((33925/57234 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((1150905625/6551461512 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((39044473328125/562449522266712 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((1324583757656640625/42921647943217326144 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB23 := lgB23
  have hx_dec_m1_47_16 : |((1773/1150 : ℝ) - t) / (12841/9200 : ℝ)| ≤ (16/12841 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (12841/9200 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (12841/9200 : ℝ) ≤ (1/575 : ℝ) / (12841/9200 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (12841/9200 : ℝ) = (16/12841 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (12841/9200 : ℝ)) (r := (16/12841 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 4
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (12841/9200 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((9200/12841 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((42320000/164891281 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((778688000000/6352106817963 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((1790982400000000/27189134549820961 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB24 := lgB24
  have hx_inc_2 : |(t - (1773/1150 : ℝ)) / (2923/1150 : ℝ)| ≤ (2/2923 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (2923/1150 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (2923/1150 : ℝ) ≤ (1/575 : ℝ) / (2923/1150 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (2923/1150 : ℝ) = (2/2923 : ℝ) := by norm_num
    linarith
  have hlg_inc_2 := log_inc_series_poly (γ := (1 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (2923/1150 : ℝ)) (r := (2/2923 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_2 3
  have hsum_inc_2 : (∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (2923/1150 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((1150/2923 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((-661250/8543929 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((1520875000/74921713401 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_2] at hlg_inc_2
  have hlo_inc_2 := (abs_le.mp hlg_inc_2).1
  have hup_inc_2 := (abs_le.mp hlg_inc_2).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB21.1, hsig_lgB21.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB22.1, hsig_lgB22.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB23.1, hsig_lgB23.2, hlo_inc_2, hup_inc_2, hsig_lgB24.1, hsig_lgB24.2]

private theorem pt_L5_B {t : ℝ} (ht : t ∈ Set.Icc (77/50 : ℝ) (71/46 : ℝ)) :
    (∑ k : Fin 5, ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 5, ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) = ((344868645383132363/1000000000000000000 : ℝ) + ((27937401196175/12624095195538 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((267984969910400298839408125/318735559012011228910218888 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hsig_lgB21 := lgB21
  have hx_dec_m1_143_54 : |((1773/1150 : ℝ) - t) / (17177/15525 : ℝ)| ≤ (27/17177 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (17177/15525 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (17177/15525 : ℝ) ≤ (1/575 : ℝ) / (17177/15525 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (17177/15525 : ℝ) = (27/17177 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (17177/15525 : ℝ)) (r := (27/17177 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 4
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (17177/15525 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((15525/17177 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((241025625/590098658 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((1247307609375/5068062324233 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((58093351906640625/348216426173400964 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB22 := lgB22
  have hx_dec_m1_381_118 : |((1773/1150 : ℝ) - t) / (57234/33925 : ℝ)| ≤ (59/57234 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (57234/33925 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (57234/33925 : ℝ) ≤ (1/575 : ℝ) / (57234/33925 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (57234/33925 : ℝ) = (59/57234 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (57234/33925 : ℝ)) (r := (59/57234 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 4
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (57234/33925 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((33925/57234 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((1150905625/6551461512 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((39044473328125/562449522266712 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((1324583757656640625/42921647943217326144 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB23 := lgB23
  have hx_dec_m1_47_16 : |((1773/1150 : ℝ) - t) / (12841/9200 : ℝ)| ≤ (16/12841 : ℝ) := by
    have h1 : |t - (1773/1150 : ℝ)| ≤ (1/575 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(1773/1150 : ℝ) - t| = |t - (1773/1150 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (12841/9200 : ℝ))]
    have h2 : |t - (1773/1150 : ℝ)| / (12841/9200 : ℝ) ≤ (1/575 : ℝ) / (12841/9200 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/575 : ℝ)) / (12841/9200 : ℝ) = (16/12841 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (1773/1150 : ℝ)) (σ := (12841/9200 : ℝ)) (r := (16/12841 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 4
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 4, (1 / ((i : ℝ) + 1) * (1 / (12841/9200 : ℝ) ^ (i + 1))) * (t - (1773/1150 : ℝ)) ^ (i + 1)) = (((9200/12841 : ℝ) * (t - (1773/1150 : ℝ)) ^ 1) + ((42320000/164891281 : ℝ) * (t - (1773/1150 : ℝ)) ^ 2) + ((778688000000/6352106817963 : ℝ) * (t - (1773/1150 : ℝ)) ^ 3) + ((1790982400000000/27189134549820961 : ℝ) * (t - (1773/1150 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB21.1, hsig_lgB21.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB22.1, hsig_lgB22.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB23.1, hsig_lgB23.2]

private theorem panel_bound_L5 :
    (186545485602369/500000000000000000 : ℝ) ≤ ∫ t in (77/50 : ℝ)..(71/46 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (77/50 : ℝ) ≤ (71/46 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (77/50 : ℝ) (71/46 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L5 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (77/50 : ℝ)..(71/46 : ℝ), (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (77/50 : ℝ) (71/46 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (77/50 : ℝ) (71/46 : ℝ) :=
    sigma0_div_five_int (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (77/50 : ℝ) (71/46 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 5, ((![(323564937509145511/500000000000000000 : ℝ), (110696442646156925/36900230256557574 : ℝ), (1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ), (72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 5, ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (t - (1773/1150 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (77/50 : ℝ) (71/46 : ℝ), PA t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_L5_A ht
  have hBineq : ∀ t ∈ Set.Icc (77/50 : ℝ) (71/46 : ℝ), PB t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
    intro t ht
    simpa only [hPB] using pt_L5_B ht
  have hpoint : ∀ t ∈ Set.Icc (77/50 : ℝ) (71/46 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (77/50 : ℝ) (71/46 : ℝ) := by
    have h := int_poly_shift_div (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (c := (1773/1150 : ℝ)) (by norm_num) (by norm_num) 4 ((![(323564937509145511/500000000000000000 : ℝ), (110696442646156925/36900230256557574 : ℝ), (1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ), (72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (77/50 : ℝ) (71/46 : ℝ) := by
    have h := int_poly_shift_sub (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (c := (1773/1150 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 4 ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (77/50 : ℝ) (71/46 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + ((2 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t))) volume (77/50 : ℝ) (71/46 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (77/50 : ℝ)..(71/46 : ℝ), PA t / t) + ∫ t in (77/50 : ℝ)..(71/46 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (77/50 : ℝ)..(71/46 : ℝ), PA t / t) = (-639321083055697928522247930499848337295474983801841799536197321735759769479883/244710436706581317377247169178021067487490741772758221415073500000000000000000 : ℝ) * log ((71/46 : ℝ) / (77/50 : ℝ)) + (223901235589201449640240949010678453912601854529758229029207367/30445893693286021182807583800452669132523648128399486875577784576 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (c := (1773/1150 : ℝ)) (by norm_num) (by norm_num) 4 ((![(323564937509145511/500000000000000000 : ℝ), (110696442646156925/36900230256557574 : ℝ), (1868116779188211664628920942643125/2723253985973934087011657553530952 : ℝ), (72158377974829546029237975319280664645011284109375/150733048694289566764309099509217818857454268545672 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (m := (1773/1150 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (77/50 : ℝ)..(71/46 : ℝ), PB t / ((9/2 : ℝ) - t)) = (897100898199933700654276758682546341082671244615882708386339609709883/19597291006693536366144950960264363814785368841041000000000000000000 : ℝ) * log (((9/2 : ℝ) - (77/50 : ℝ)) / ((9/2 : ℝ) - (71/46 : ℝ))) + (-2035068521546341005801054441504248083755281334256613/38097133717012234695785784666753923255942757026983704 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (c := (1773/1150 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 4 ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (71/46 : ℝ)) ((9/2 : ℝ) - (77/50 : ℝ)),
        (∑ k : Fin 5, ((![(344868645383132363/1000000000000000000 : ℝ), (27937401196175/12624095195538 : ℝ), (267984969910400298839408125/318735559012011228910218888 : ℝ), (2644310594805795541396501338786949953125/6035622058755974449380002087329111382616 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) k * (((9/2 : ℝ) - (1773/1150 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 5, ((![(897100898199933700654276758682546341082671244615882708386339609709883/19597291006693536366144950960264363814785368841041000000000000000000 : ℝ), (-43254769458719307820086850792329041338787138743561075/940669968321289745574957646092689463109697704369968 : ℝ), (104798680589459151138141895275079518675909338292851875/5644019809927738473449745876556136778658186226219808 : ℝ), (-90337672693734382428271327176353010789020892291765625/25398089144674823130523856444502615503961838017989136 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (71/46 : ℝ)) (b := (9/2 : ℝ) - (77/50 : ℝ)) (c := 0) (by norm_num) (by norm_num) 4 ((![(897100898199933700654276758682546341082671244615882708386339609709883/19597291006693536366144950960264363814785368841041000000000000000000 : ℝ), (-43254769458719307820086850792329041338787138743561075/940669968321289745574957646092689463109697704369968 : ℝ), (104798680589459151138141895275079518675909338292851875/5644019809927738473449745876556136778658186226219808 : ℝ), (-90337672693734382428271327176353010789020892291765625/25398089144674823130523856444502615503961838017989136 : ℝ), (26775978622053285679246456740647242750055965762890625/101592356578699292522095425778010462015847352071956544 : ℝ)] : Fin 5 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (71/46 : ℝ)) (b := (9/2 : ℝ) - (77/50 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB25
  have hlrB0 := lgB26
  have hlrA : (225606412668263/100000000000000000 : ℝ) ≤ log ((71/46 : ℝ) / (77/50 : ℝ)) ∧ log ((71/46 : ℝ) / (77/50 : ℝ)) ≤ (2256064126682631/1000000000000000000 : ℝ) := by
    have he : log ((71/46 : ℝ) / (77/50 : ℝ)) = log (1775/1771 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (293944772252999/250000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (77/50 : ℝ)) / ((9/2 : ℝ) - (71/46 : ℝ))) ∧ log (((9/2 : ℝ) - (77/50 : ℝ)) / ((9/2 : ℝ) - (71/46 : ℝ))) ≤ (1175779089011997/1000000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (77/50 : ℝ)) / ((9/2 : ℝ) - (71/46 : ℝ))) = log (851/850 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-1442349360913846946678949881523519709258110943422113760328533285484521581211397142177080012173/244710436706581317377247169178021067487490741772758221415073500000000000000000000000000000000000 : ℝ) ≤ (-639321083055697928522247930499848337295474983801841799536197321735759769479883/244710436706581317377247169178021067487490741772758221415073500000000000000000 : ℝ) * log ((71/46 : ℝ) / (77/50 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (263698119209340352197622658987671470278905573897146612511938793829776079498666689117/4899322751673384091536237740066090953696342210260250000000000000000000000000000000000 : ℝ) ≤ (897100898199933700654276758682546341082671244615882708386339609709883/19597291006693536366144950960264363814785368841041000000000000000000 : ℝ) * log (((9/2 : ℝ) - (77/50 : ℝ)) / ((9/2 : ℝ) - (71/46 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (186545485602369/500000000000000000 : ℝ) ≤ (1 / 5) * (((-1442349360913846946678949881523519709258110943422113760328533285484521581211397142177080012173/244710436706581317377247169178021067487490741772758221415073500000000000000000000000000000000000 : ℝ) + (223901235589201449640240949010678453912601854529758229029207367/30445893693286021182807583800452669132523648128399486875577784576 : ℝ)) + ((263698119209340352197622658987671470278905573897146612511938793829776079498666689117/4899322751673384091536237740066090953696342210260250000000000000000000000000000000000 : ℝ) + (-2035068521546341005801054441504248083755281334256613/38097133717012234695785784666753923255942757026983704 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_L6 {t : ℝ} (h1 : (71/46 : ℝ) < t) (h2 : t < (8/5 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp6 : (4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ) := ⟨by linarith, by linarith⟩
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_neg hn3, if_pos hp4, if_pos hp5, if_pos hp6, if_neg hn7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  have hW6 : log ((81/4 : ℝ) / (((1143/100 : ℝ) - (177/50 : ℝ) * t) * ((1287/200 : ℝ) - (243/100 : ℝ) * t))) =
      log (1250/531 : ℝ) - log ((381/118 : ℝ) - t) - log ((143/54 : ℝ) - t) := by
    have hf1 : ((1143/100 : ℝ) - (177/50 : ℝ) * t) = ((177/50 : ℝ)) * ((381/118 : ℝ) - t) := by ring
    have hf2 : ((1287/200 : ℝ) - (243/100 : ℝ) * t) = ((243/100 : ℝ)) * ((143/54 : ℝ) - t) := by ring
    have hfac : ((177/50 : ℝ)) * ((243/100 : ℝ)) * (1250/531 : ℝ) = (81/4 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (381/118 : ℝ) - t := by linarith
    have hd2 : (0 : ℝ) < (143/54 : ℝ) - t := by linarith
    rw [hf1, hf2, Real.log_div (by norm_num) (mul_pos (mul_pos (by norm_num) hd1) (mul_pos (by norm_num) hd2)).ne',
      Real.log_mul (mul_pos (by norm_num) hd1).ne' (mul_pos (by norm_num) hd2).ne',
      Real.log_mul (by norm_num) hd1.ne', Real.log_mul (by norm_num) hd2.ne']
    have hc : log (81/4 : ℝ) = log (177/50 : ℝ) + log (243/100 : ℝ) + log (1250/531 : ℝ) := by
      rw [← hfac, Real.log_mul (mul_pos (by norm_num) (by norm_num)).ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hc]; ring
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW4, hW5, hW6, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_L6_A {t : ℝ} (ht : t ∈ Set.Icc (71/46 : ℝ) (8/5 : ℝ)) :
    (∑ k : Fin 8, ((![(381678280136827839/500000000000000000 : ℝ), (894601525029205640/226492379899446843 : ℝ), (40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ), (20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ), (768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ), (17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ), (57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 8, ((![(381678280136827839/500000000000000000 : ℝ), (894601525029205640/226492379899446843 : ℝ), (40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ), (20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ), (768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ), (17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ), (57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) = ((381678280136827839/500000000000000000 : ℝ) + ((894601525029205640/226492379899446843 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB27 := lgB27
  have hc_lgB6 := lgB6
  have hc_lgB20 := lgB20
  have hsig_lgB28 := lgB28
  have hx_dec_m1_143_54 : |((723/460 : ℝ) - t) / (13369/12420 : ℝ)| ≤ (351/13369 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (13369/12420 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (13369/12420 : ℝ) ≤ (13/460 : ℝ) / (13369/12420 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (13369/12420 : ℝ) = (351/13369 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (723/460 : ℝ)) (σ := (13369/12420 : ℝ)) (r := (351/13369 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 7
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (13369/12420 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((12420/13369 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((77128200/178730161 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((638621496000/2389443522409 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((5948759235240000/31944470451085921 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((59106871761344640000/427065625460567677849 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((611756122729917024000000/5709440346782329285163281 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((45588066265833416628480000000/534306555972930721493435325823 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB29 := lgB29
  have hx_dec_m1_381_118 : |((723/460 : ℝ) - t) / (44973/27140 : ℝ)| ≤ (767/44973 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (44973/27140 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (44973/27140 : ℝ) ≤ (13/460 : ℝ) / (44973/27140 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (44973/27140 : ℝ) = (767/44973 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (723/460 : ℝ)) (σ := (44973/27140 : ℝ)) (r := (767/44973 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 6
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (44973/27140 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((27140/44973 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((368289800/2022570729 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((19990770344000/272883220185951 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((135637376784040000/4090792353807591441 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((2944958724735076480000/183975204527788809876093 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((199815449473274939168000000/24821750619684738439672591467 : ℝ) * (t - (723/460 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB30 := lgB30
  have hx_dec_m1_47_16 : |((723/460 : ℝ) - t) / (2513/1840 : ℝ)| ≤ (52/2513 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (2513/1840 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (2513/1840 : ℝ) ≤ (13/460 : ℝ) / (2513/1840 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (2513/1840 : ℝ) = (52/2513 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (723/460 : ℝ)) (σ := (2513/1840 : ℝ)) (r := (52/2513 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 7
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (2513/1840 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((1840/2513 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((1692800/6315169 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((6229504000/47610059091 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((2865571840000/39881359498561 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((4218121748480000/100221856419883793 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((19403360043008000000/755572575549503915427 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((71404364958269440000000/4430425725497107792092119 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB31 := lgB31
  have hx_dec_m1_7_2 : |((723/460 : ℝ) - t) / (887/460 : ℝ)| ≤ (13/887 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (887/460 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (887/460 : ℝ) ≤ (13/460 : ℝ) / (887/460 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (887/460 : ℝ) = (13/887 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (723/460 : ℝ)) (σ := (887/460 : ℝ)) (r := (13/887 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 6
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (887/460 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((460/887 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((105800/786769 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((97336000/2093592309 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((11193640000/619005459361 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((4119259520000/549057842453207 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((4737148448000000/1461042918767983827 : ℝ) * (t - (723/460 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB32 := lgB32
  have hx_inc_3 : |(t - (723/460 : ℝ)) / (1183/460 : ℝ)| ≤ (1/91 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (1183/460 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (1183/460 : ℝ) ≤ (13/460 : ℝ) / (1183/460 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (1183/460 : ℝ) = (1/91 : ℝ) := by norm_num
    linarith
  have hlg_inc_3 := log_inc_series_poly (γ := (1 : ℝ)) (c := (723/460 : ℝ)) (σ := (1183/460 : ℝ)) (r := (1/91 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_3 6
  have hsum_inc_3 : (∑ i ∈ Finset.range 6, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (1183/460 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((460/1183 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((-105800/1399489 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((97336000/4966786461 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((-11193640000/1958569461121 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((4119259520000/2316987672506143 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((-4737148448000000/8222989249724301507 : ℝ) * (t - (723/460 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_3] at hlg_inc_3
  have hlo_inc_3 := (abs_le.mp hlg_inc_3).1
  have hup_inc_3 := (abs_le.mp hlg_inc_3).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB27.1, hc_lgB27.2, hc_lgB6.1, hc_lgB6.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB28.1, hsig_lgB28.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB29.1, hsig_lgB29.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB30.1, hsig_lgB30.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB31.1, hsig_lgB31.2, hlo_inc_3, hup_inc_3, hsig_lgB32.1, hsig_lgB32.2]

private theorem pt_L6_B {t : ℝ} (ht : t ∈ Set.Icc (71/46 : ℝ) (8/5 : ℝ)) :
    (∑ k : Fin 8, ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 8, ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) = ((25751753247147277/62500000000000000 : ℝ) + ((3421765519240/1510926264981 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((2012779450901966928779600/2282898178209435026930361 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hsig_lgB28 := lgB28
  have hx_dec_m1_143_54 : |((723/460 : ℝ) - t) / (13369/12420 : ℝ)| ≤ (351/13369 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (13369/12420 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (13369/12420 : ℝ) ≤ (13/460 : ℝ) / (13369/12420 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (13369/12420 : ℝ) = (351/13369 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (723/460 : ℝ)) (σ := (13369/12420 : ℝ)) (r := (351/13369 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 7
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (13369/12420 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((12420/13369 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((77128200/178730161 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((638621496000/2389443522409 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((5948759235240000/31944470451085921 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((59106871761344640000/427065625460567677849 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((611756122729917024000000/5709440346782329285163281 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((45588066265833416628480000000/534306555972930721493435325823 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB29 := lgB29
  have hx_dec_m1_381_118 : |((723/460 : ℝ) - t) / (44973/27140 : ℝ)| ≤ (767/44973 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (44973/27140 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (44973/27140 : ℝ) ≤ (13/460 : ℝ) / (44973/27140 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (44973/27140 : ℝ) = (767/44973 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (723/460 : ℝ)) (σ := (44973/27140 : ℝ)) (r := (767/44973 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 6
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (44973/27140 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((27140/44973 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((368289800/2022570729 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((19990770344000/272883220185951 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((135637376784040000/4090792353807591441 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((2944958724735076480000/183975204527788809876093 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((199815449473274939168000000/24821750619684738439672591467 : ℝ) * (t - (723/460 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB30 := lgB30
  have hx_dec_m1_47_16 : |((723/460 : ℝ) - t) / (2513/1840 : ℝ)| ≤ (52/2513 : ℝ) := by
    have h1 : |t - (723/460 : ℝ)| ≤ (13/460 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(723/460 : ℝ) - t| = |t - (723/460 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (2513/1840 : ℝ))]
    have h2 : |t - (723/460 : ℝ)| / (2513/1840 : ℝ) ≤ (13/460 : ℝ) / (2513/1840 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/460 : ℝ)) / (2513/1840 : ℝ) = (52/2513 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (723/460 : ℝ)) (σ := (2513/1840 : ℝ)) (r := (52/2513 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 7
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (2513/1840 : ℝ) ^ (i + 1))) * (t - (723/460 : ℝ)) ^ (i + 1)) = (((1840/2513 : ℝ) * (t - (723/460 : ℝ)) ^ 1) + ((1692800/6315169 : ℝ) * (t - (723/460 : ℝ)) ^ 2) + ((6229504000/47610059091 : ℝ) * (t - (723/460 : ℝ)) ^ 3) + ((2865571840000/39881359498561 : ℝ) * (t - (723/460 : ℝ)) ^ 4) + ((4218121748480000/100221856419883793 : ℝ) * (t - (723/460 : ℝ)) ^ 5) + ((19403360043008000000/755572575549503915427 : ℝ) * (t - (723/460 : ℝ)) ^ 6) + ((71404364958269440000000/4430425725497107792092119 : ℝ) * (t - (723/460 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB28.1, hsig_lgB28.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB29.1, hsig_lgB29.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB30.1, hsig_lgB30.2]

private theorem panel_bound_L6 :
    (3539950854713549/500000000000000000 : ℝ) ≤ ∫ t in (71/46 : ℝ)..(8/5 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (71/46 : ℝ) ≤ (8/5 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (71/46 : ℝ) (8/5 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_L6 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (71/46 : ℝ)..(8/5 : ℝ), (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (71/46 : ℝ) (8/5 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (71/46 : ℝ) (8/5 : ℝ) :=
    sigma0_div_five_int (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (71/46 : ℝ) (8/5 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 8, ((![(381678280136827839/500000000000000000 : ℝ), (894601525029205640/226492379899446843 : ℝ), (40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ), (20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ), (768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ), (17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ), (57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 8, ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (t - (723/460 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (71/46 : ℝ) (8/5 : ℝ), PA t ≤ ((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_L6_A ht
  have hBineq : ∀ t ∈ Set.Icc (71/46 : ℝ) (8/5 : ℝ), PB t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
    intro t ht
    simpa only [hPB] using pt_L6_B ht
  have hpoint : ∀ t ∈ Set.Icc (71/46 : ℝ) (8/5 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (71/46 : ℝ) (8/5 : ℝ) := by
    have h := int_poly_shift_div (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (c := (723/460 : ℝ)) (by norm_num) (by norm_num) 7 ((![(381678280136827839/500000000000000000 : ℝ), (894601525029205640/226492379899446843 : ℝ), (40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ), (20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ), (768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ), (17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ), (57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (71/46 : ℝ) (8/5 : ℝ) := by
    have h := int_poly_shift_sub (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (c := (723/460 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7 ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (71/46 : ℝ) (8/5 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t))) volume (71/46 : ℝ) (8/5 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (71/46 : ℝ)..(8/5 : ℝ), PA t / t) + ∫ t in (71/46 : ℝ)..(8/5 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (71/46 : ℝ)..(8/5 : ℝ), PA t / t) = (-406026160042127430542226973393472521709740812937324242761433277846317932031396416170787766674291066390473186735491420780174983917/65324298384307742970677667150493770222084520656062578895797144495587826946889503635855220398580275202113738198500000000000000000 : ℝ) * log ((8/5 : ℝ) / (71/46 : ℝ)) + (107262060091889595111249265205308146301221865048906823539548927270987830683607792804734061981238106813122650772512/427371659814259503050471968549961165952945267830624795006734395334595744756380944940729730376865569687674879521725 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (c := (723/460 : ℝ)) (by norm_num) (by norm_num) 7 ((![(381678280136827839/500000000000000000 : ℝ), (894601525029205640/226492379899446843 : ℝ), (40492924003199145350724273507204800/51298798152515352319223617382666649 : ℝ), (20100068043965465498169634802709827230993345484144000/34856360638633647086334872059633000685542234093317321 : ℝ), (768861330008316243236411717950347664626019206469481339671586343040000/2631566691892512524306300422942319102340967236666048744532630256889201 : ℝ), (17824143119871774545913681658241272825115881974124864600345127749794820668239376640000/85147114701549932440586198972310673384483403756103757037838579794886295563492834320349 : ℝ), (57667374702222896881867739616438283655543666884250049065168868701568668516372453575002937234074368000000/404988625656829676587137984307445366816124455265919166329858303280809496392520777347561809059450132872347 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (m := (723/460 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (71/46 : ℝ)..(8/5 : ℝ), PB t / ((9/2 : ℝ) - t)) = (263571940246966391728578810808658711203264104034931653205599299138564644600558720610460607144030761/719652469830391791496628223299026907786228381891725343990758610366423274883880812500000000000000 : ℝ) * log (((9/2 : ℝ) - (71/46 : ℝ)) / ((9/2 : ℝ) - (8/5 : ℝ))) + (-3457747994167460030356748512439142453656940271135570637174214513829501135316981840252/489651540472598574934305843132657908057749791039129924051312158493314396230992504825 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (c := (723/460 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7 ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (8/5 : ℝ)) ((9/2 : ℝ) - (71/46 : ℝ)),
        (∑ k : Fin 8, ((![(25751753247147277/62500000000000000 : ℝ), (3421765519240/1510926264981 : ℝ), (2012779450901966928779600/2282898178209435026930361 : ℝ), (4877674159625581668168187697596336000/10347872453201732962842256485959964423 : ℝ), (1517786689542977614760036464145478707502208720000/5211624092071957366821267150069837037314343590321 : ℝ), (1547296140446288409957319189833482917047432835863448206080000/7874379723919277797741124907652609288096699888141426152848901 : ℝ), (5028352223572287274872446985666234442760677978015504263378249770816000000/35692821435910417049051871046382836487768568433024816533067866001141907643 : ℝ), (34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) k * (((9/2 : ℝ) - (723/460 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 8, ((![(263571940246966391728578810808658711203264104034931653205599299138564644600558720610460607144030761/719652469830391791496628223299026907786228381891725343990758610366423274883880812500000000000000 : ℝ), (-1234847062493924055091280113241814345661562577225120414199014141739197925248403900/1644919931040895523420864510397775789225664872895372214836019680837538914020299 : ℝ), (3372204409395752775818334515299120941873282392428135118551179601857700381771944800/4934759793122686570262593531193327367676994618686116644508059042512616742060897 : ℝ), (-15656430699065841159517744479059129133014707609752457036048533525129078163799080000/44412838138104179132363341780739946309092951568175049800572531382613550678548073 : ℝ), (4904686040262578924860276086280485683206074878999599504600954295662585456245200000/44412838138104179132363341780739946309092951568175049800572531382613550678548073 : ℝ), (-2789700101350325413274312381219307301082525541313262104404277239408910296776320000/133238514414312537397090025342219838927278854704525149401717594147840652035644219 : ℝ), (2662288187699387492354205909265953272493155103114432855512632989091818165760000000/1199146629728812836573810228079978550345509692340726344615458347330565868320797971 : ℝ), (-34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (8/5 : ℝ)) (b := (9/2 : ℝ) - (71/46 : ℝ)) (c := 0) (by norm_num) (by norm_num) 7 ((![(263571940246966391728578810808658711203264104034931653205599299138564644600558720610460607144030761/719652469830391791496628223299026907786228381891725343990758610366423274883880812500000000000000 : ℝ), (-1234847062493924055091280113241814345661562577225120414199014141739197925248403900/1644919931040895523420864510397775789225664872895372214836019680837538914020299 : ℝ), (3372204409395752775818334515299120941873282392428135118551179601857700381771944800/4934759793122686570262593531193327367676994618686116644508059042512616742060897 : ℝ), (-15656430699065841159517744479059129133014707609752457036048533525129078163799080000/44412838138104179132363341780739946309092951568175049800572531382613550678548073 : ℝ), (4904686040262578924860276086280485683206074878999599504600954295662585456245200000/44412838138104179132363341780739946309092951568175049800572531382613550678548073 : ℝ), (-2789700101350325413274312381219307301082525541313262104404277239408910296776320000/133238514414312537397090025342219838927278854704525149401717594147840652035644219 : ℝ), (2662288187699387492354205909265953272493155103114432855512632989091818165760000000/1199146629728812836573810228079978550345509692340726344615458347330565868320797971 : ℝ), (-34303765983157486303918154109168058649597528320000000/338172215840604660641053439215744997017560840227926991 : ℝ)] : Fin 8 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (8/5 : ℝ)) (b := (9/2 : ℝ) - (71/46 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB33
  have hlrB0 := lgB34
  have hlrA : (8991287173378783/250000000000000000 : ℝ) ≤ log ((8/5 : ℝ) / (71/46 : ℝ)) ∧ log ((8/5 : ℝ) / (71/46 : ℝ)) ≤ (35965148693515133/1000000000000000000 : ℝ) := by
    have he : log ((8/5 : ℝ) / (71/46 : ℝ)) = log (368/355 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (3860550450905733/200000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (71/46 : ℝ)) / ((9/2 : ℝ) - (8/5 : ℝ))) ∧ log (((9/2 : ℝ) - (71/46 : ℝ)) / ((9/2 : ℝ) - (8/5 : ℝ))) ≤ (9651376127264333/500000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (71/46 : ℝ)) / ((9/2 : ℝ) - (8/5 : ℝ))) = log (680/667 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-14602791219372085657406203943129103046385598604307468394659419412687632636778246947290821041437574717705130539474427832887437265194542450471115961/65324298384307742970677667150493770222084520656062578895797144495587826946889503635855220398580275202113738198500000000000000000000000000000000000 : ℝ) ≤ (-406026160042127430542226973393472521709740812937324242761433277846317932031396416170787766674291066390473186735491420780174983917/65324298384307742970677667150493770222084520656062578895797144495587826946889503635855220398580275202113738198500000000000000000 : ℝ) * log ((8/5 : ℝ) / (71/46 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (3898592999105459842445773244472540702997471872701793931961651601003591651622400805946880549087492284608340472233/551457831287656545208144232413047438916650101066456202291769050089213237458912500000000000000000000000000000000 : ℝ) ≤ (263571940246966391728578810808658711203264104034931653205599299138564644600558720610460607144030761/719652469830391791496628223299026907786228381891725343990758610366423274883880812500000000000000 : ℝ) * log (((9/2 : ℝ) - (71/46 : ℝ)) / ((9/2 : ℝ) - (8/5 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (3539950854713549/500000000000000000 : ℝ) ≤ (1 / 5) * (((-14602791219372085657406203943129103046385598604307468394659419412687632636778246947290821041437574717705130539474427832887437265194542450471115961/65324298384307742970677667150493770222084520656062578895797144495587826946889503635855220398580275202113738198500000000000000000000000000000000000 : ℝ) + (107262060091889595111249265205308146301221865048906823539548927270987830683607792804734061981238106813122650772512/427371659814259503050471968549961165952945267830624795006734395334595744756380944940729730376865569687674879521725 : ℝ)) + ((3898592999105459842445773244472540702997471872701793931961651601003591651622400805946880549087492284608340472233/551457831287656545208144232413047438916650101066456202291769050089213237458912500000000000000000000000000000000 : ℝ) + (-3457747994167460030356748512439142453656940271135570637174214513829501135316981840252/489651540472598574934305843132657908057749791039129924051312158493314396230992504825 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_R1 {t : ℝ} (h1 : (8/5 : ℝ) < t) (h2 : t < (89/54 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn3 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp6 : (4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ) := ⟨by linarith, by linarith⟩
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_neg hn3, if_pos hp4, if_pos hp5, if_pos hp6, if_neg hn7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  have hW6 : log ((81/4 : ℝ) / (((1143/100 : ℝ) - (177/50 : ℝ) * t) * ((1287/200 : ℝ) - (243/100 : ℝ) * t))) =
      log (1250/531 : ℝ) - log ((381/118 : ℝ) - t) - log ((143/54 : ℝ) - t) := by
    have hf1 : ((1143/100 : ℝ) - (177/50 : ℝ) * t) = ((177/50 : ℝ)) * ((381/118 : ℝ) - t) := by ring
    have hf2 : ((1287/200 : ℝ) - (243/100 : ℝ) * t) = ((243/100 : ℝ)) * ((143/54 : ℝ) - t) := by ring
    have hfac : ((177/50 : ℝ)) * ((243/100 : ℝ)) * (1250/531 : ℝ) = (81/4 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (381/118 : ℝ) - t := by linarith
    have hd2 : (0 : ℝ) < (143/54 : ℝ) - t := by linarith
    rw [hf1, hf2, Real.log_div (by norm_num) (mul_pos (mul_pos (by norm_num) hd1) (mul_pos (by norm_num) hd2)).ne',
      Real.log_mul (mul_pos (by norm_num) hd1).ne' (mul_pos (by norm_num) hd2).ne',
      Real.log_mul (by norm_num) hd1.ne', Real.log_mul (by norm_num) hd2.ne']
    have hc : log (81/4 : ℝ) = log (177/50 : ℝ) + log (243/100 : ℝ) + log (1250/531 : ℝ) := by
      rw [← hfac, Real.log_mul (mul_pos (by norm_num) (by norm_num)).ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hc]; ring
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW4, hW5, hW6, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_R1_A {t : ℝ} (ht : t ∈ Set.Icc (8/5 : ℝ) (89/54 : ℝ)) :
    (∑ k : Fin 8, ((![(972316500031950459/1000000000000000000 : ℝ), (464846793421226760/115136778254767087 : ℝ), (11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ), (982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ), (62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ), (5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ), (54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 8, ((![(972316500031950459/1000000000000000000 : ℝ), (464846793421226760/115136778254767087 : ℝ), (11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ), (982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ), (62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ), (5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ), (54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) = ((972316500031950459/1000000000000000000 : ℝ) + ((464846793421226760/115136778254767087 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ) * (t - (877/540 : ℝ)) ^ 6) + ((13389252099840000000/110706713727318389359 : ℝ) * (t - (877/540 : ℝ)) ^ 7)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB27 := lgB27
  have hc_lgB6 := lgB6
  have hc_lgB20 := lgB20
  have hsig_lgB35 := lgB35
  have hx_dec_m1_143_54 : |((877/540 : ℝ) - t) / (553/540 : ℝ)| ≤ (13/553 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (553/540 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (553/540 : ℝ) ≤ (13/540 : ℝ) / (553/540 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (553/540 : ℝ) = (13/553 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (877/540 : ℝ)) (σ := (553/540 : ℝ)) (r := (13/553 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 7
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (553/540 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((540/553 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((145800/305809 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((52488000/169112377 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((21257640000/93519144481 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9183300480000/51716086897993 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((4132485216000000/28598996054590129 : ℝ) * (t - (877/540 : ℝ)) ^ 6) + ((13389252099840000000/110706713727318389359 : ℝ) * (t - (877/540 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB36 := lgB36
  have hx_dec_m1_381_118 : |((877/540 : ℝ) - t) / (51127/31860 : ℝ)| ≤ (767/51127 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (51127/31860 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (51127/31860 : ℝ) ≤ (13/540 : ℝ) / (51127/31860 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (51127/31860 : ℝ) = (767/51127 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (877/540 : ℝ)) (σ := (51127/31860 : ℝ)) (r := (767/51127 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 6
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (51127/31860 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((31860/51127 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((507529800/2613970129 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((10779932952000/133644450785383 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((257586497888040000/6832839835304276641 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((6565364658170363520000/349342602259601751824407 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((174310431674423151456000000/17860839225726658765526456689 : ℝ) * (t - (877/540 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB37 := lgB37
  have hx_dec_m1_47_16 : |((877/540 : ℝ) - t) / (2837/2160 : ℝ)| ≤ (52/2837 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (2837/2160 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (2837/2160 : ℝ) ≤ (13/540 : ℝ) / (2837/2160 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (2837/2160 : ℝ) = (52/2837 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (877/540 : ℝ)) (σ := (2837/2160 : ℝ)) (r := (52/2837 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 6
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (2837/2160 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((2160/2837 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((2332800/8048569 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((3359232000/22833790253 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((5441955840000/64779462947761 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9403699691520000/183779336382797957 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((16926659444736000000/521381977317997804009 : ℝ) * (t - (877/540 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB38 := lgB38
  have hx_dec_m1_7_2 : |((877/540 : ℝ) - t) / (1013/540 : ℝ)| ≤ (13/1013 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (1013/540 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (1013/540 : ℝ) ≤ (13/540 : ℝ) / (1013/540 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (1013/540 : ℝ) = (13/1013 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (877/540 : ℝ)) (σ := (1013/540 : ℝ)) (r := (13/1013 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 6
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (1013/540 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((540/1013 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((145800/1026169 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((52488000/1039509197 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((21257640000/1053022816561 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9183300480000/1066712113176293 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((4132485216000000/1080579370647584809 : ℝ) * (t - (877/540 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB39 := lgB39
  have hx_inc_3 : |(t - (877/540 : ℝ)) / (1417/540 : ℝ)| ≤ (1/109 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (1417/540 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (1417/540 : ℝ) ≤ (13/540 : ℝ) / (1417/540 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (1417/540 : ℝ) = (1/109 : ℝ) := by norm_num
    linarith
  have hlg_inc_3 := log_inc_series_poly (γ := (1 : ℝ)) (c := (877/540 : ℝ)) (σ := (1417/540 : ℝ)) (r := (1/109 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_3 5
  have hsum_inc_3 : (∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (1417/540 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((540/1417 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((-145800/2007889 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((52488000/2845178713 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((-21257640000/4031618236321 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9183300480000/5712803040866857 : ℝ) * (t - (877/540 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_3] at hlg_inc_3
  have hlo_inc_3 := (abs_le.mp hlg_inc_3).1
  have hup_inc_3 := (abs_le.mp hlg_inc_3).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB27.1, hc_lgB27.2, hc_lgB6.1, hc_lgB6.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB35.1, hsig_lgB35.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB36.1, hsig_lgB36.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB37.1, hsig_lgB37.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB38.1, hsig_lgB38.2, hlo_inc_3, hup_inc_3, hsig_lgB39.1, hsig_lgB39.2]

private theorem pt_R1_B {t : ℝ} (ht : t ∈ Set.Icc (8/5 : ℝ) (89/54 : ℝ)) :
    (∑ k : Fin 8, ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 8, ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) = ((533034686666890209/1000000000000000000 : ℝ) + ((189379631880/80211156347 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((6181424304024862472400/6433829602522878384409 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((277721100013837688600931341136000/516064912157919463736297066193923 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ) * (t - (877/540 : ℝ)) ^ 6) + ((13389252099840000000/110706713727318389359 : ℝ) * (t - (877/540 : ℝ)) ^ 7)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB12 := lgB12
  have hc_lgB6 := lgB6
  have hsig_lgB35 := lgB35
  have hx_dec_m1_143_54 : |((877/540 : ℝ) - t) / (553/540 : ℝ)| ≤ (13/553 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (553/540 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (553/540 : ℝ) ≤ (13/540 : ℝ) / (553/540 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (553/540 : ℝ) = (13/553 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_143_54 := log_dec_series_poly (A := (143/54 : ℝ)) (c := (877/540 : ℝ)) (σ := (553/540 : ℝ)) (r := (13/553 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_143_54 7
  have hsum_dec_m1_143_54 : (∑ i ∈ Finset.range 7, (1 / ((i : ℝ) + 1) * (1 / (553/540 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((540/553 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((145800/305809 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((52488000/169112377 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((21257640000/93519144481 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9183300480000/51716086897993 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((4132485216000000/28598996054590129 : ℝ) * (t - (877/540 : ℝ)) ^ 6) + ((13389252099840000000/110706713727318389359 : ℝ) * (t - (877/540 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_143_54] at hlg_dec_m1_143_54
  have hlo_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).1
  have hup_dec_m1_143_54 := (abs_le.mp hlg_dec_m1_143_54).2
  have hsig_lgB36 := lgB36
  have hx_dec_m1_381_118 : |((877/540 : ℝ) - t) / (51127/31860 : ℝ)| ≤ (767/51127 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (51127/31860 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (51127/31860 : ℝ) ≤ (13/540 : ℝ) / (51127/31860 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (51127/31860 : ℝ) = (767/51127 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (877/540 : ℝ)) (σ := (51127/31860 : ℝ)) (r := (767/51127 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 6
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (51127/31860 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((31860/51127 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((507529800/2613970129 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((10779932952000/133644450785383 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((257586497888040000/6832839835304276641 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((6565364658170363520000/349342602259601751824407 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((174310431674423151456000000/17860839225726658765526456689 : ℝ) * (t - (877/540 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB37 := lgB37
  have hx_dec_m1_47_16 : |((877/540 : ℝ) - t) / (2837/2160 : ℝ)| ≤ (52/2837 : ℝ) := by
    have h1 : |t - (877/540 : ℝ)| ≤ (13/540 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(877/540 : ℝ) - t| = |t - (877/540 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (2837/2160 : ℝ))]
    have h2 : |t - (877/540 : ℝ)| / (2837/2160 : ℝ) ≤ (13/540 : ℝ) / (2837/2160 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/540 : ℝ)) / (2837/2160 : ℝ) = (52/2837 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (877/540 : ℝ)) (σ := (2837/2160 : ℝ)) (r := (52/2837 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 6
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 6, (1 / ((i : ℝ) + 1) * (1 / (2837/2160 : ℝ) ^ (i + 1))) * (t - (877/540 : ℝ)) ^ (i + 1)) = (((2160/2837 : ℝ) * (t - (877/540 : ℝ)) ^ 1) + ((2332800/8048569 : ℝ) * (t - (877/540 : ℝ)) ^ 2) + ((3359232000/22833790253 : ℝ) * (t - (877/540 : ℝ)) ^ 3) + ((5441955840000/64779462947761 : ℝ) * (t - (877/540 : ℝ)) ^ 4) + ((9403699691520000/183779336382797957 : ℝ) * (t - (877/540 : ℝ)) ^ 5) + ((16926659444736000000/521381977317997804009 : ℝ) * (t - (877/540 : ℝ)) ^ 6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  linarith [hc_lgB12.1, hc_lgB12.2, hc_lgB6.1, hc_lgB6.2, hlo_dec_m1_143_54, hup_dec_m1_143_54, hsig_lgB35.1, hsig_lgB35.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB36.1, hsig_lgB36.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB37.1, hsig_lgB37.2]

private theorem panel_bound_R1 :
    (7549734149704183/1000000000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(89/54 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (8/5 : ℝ) ≤ (89/54 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (8/5 : ℝ) (89/54 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_R1 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (8/5 : ℝ)..(89/54 : ℝ), (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (8/5 : ℝ) (89/54 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (8/5 : ℝ) (89/54 : ℝ) :=
    sigma0_div_five_int (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (8/5 : ℝ) (89/54 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 8, ((![(972316500031950459/1000000000000000000 : ℝ), (464846793421226760/115136778254767087 : ℝ), (11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ), (982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ), (62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ), (5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ), (54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 8, ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (t - (877/540 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (8/5 : ℝ) (89/54 : ℝ), PA t ≤ ((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_R1_A ht
  have hBineq : ∀ t ∈ Set.Icc (8/5 : ℝ) (89/54 : ℝ), PB t ≤ ((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t)))) := by
    intro t ht
    simpa only [hPB] using pt_R1_B ht
  have hpoint : ∀ t ∈ Set.Icc (8/5 : ℝ) (89/54 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (8/5 : ℝ) (89/54 : ℝ) := by
    have h := int_poly_shift_div (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (c := (877/540 : ℝ)) (by norm_num) (by norm_num) 7 ((![(972316500031950459/1000000000000000000 : ℝ), (464846793421226760/115136778254767087 : ℝ), (11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ), (982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ), (62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ), (5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ), (54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (8/5 : ℝ) (89/54 : ℝ) := by
    have h := int_poly_shift_sub (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (c := (877/540 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7 ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (8/5 : ℝ) (89/54 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((log (1250/531 : ℝ)) + (-(log (13/10 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((3 : ℝ) * (log (t + 1))))) / t + (((log (1250/531 : ℝ)) + (log (25/16 : ℝ)) + (-(log ((143/54 : ℝ) - t))) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))))) / ((9/2 : ℝ) - t))) volume (8/5 : ℝ) (89/54 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (8/5 : ℝ)..(89/54 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), PA t / t) + ∫ t in (8/5 : ℝ)..(89/54 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (8/5 : ℝ)..(89/54 : ℝ), PA t / t) = (-126139942532201087221208970746474443888077216544043762887681729753818118430805559500422105504179383702980333445337556740841/19092333558255532012567433515077998186802447799073630151568124977186632505269438030320531622776085569301000000000000000000 : ℝ) * log ((89/54 : ℝ) / (8/5 : ℝ)) + (173254103904611280269560631270683850787813790521042117155406899868485993086140595690461358580926169648059/771036547544934946661377122724303772928560391885665833044097354847921697328188843532175315535188071067925 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (c := (877/540 : ℝ)) (by norm_num) (by norm_num) 7 ((![(972316500031950459/1000000000000000000 : ℝ), (464846793421226760/115136778254767087 : ℝ), (11732117650274024887296855622348800/13256477706887407140157640618465569 : ℝ), (982925187969367619752128824253841922014226984592000/1526308134177158676156089706973015739756033423927503 : ℝ), (62101424591515633691263186718435124164575594878465556877340061440000/175734201193202808376077451800900497174995002114115527093980038493761 : ℝ), (5280223836506329313752353478738443177007036441845004046450853860120374480712267520000/20233469754560417381237173768998433625025350351647656037544619247690484285261357644207 : ℝ), (54835993205809813392798215229711775023915813676541025289097624506596859627296000000/287783132770651930144704256337751975365331485210948986714120772510142498028624648561 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (m := (877/540 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (8/5 : ℝ)..(89/54 : ℝ), PB t / ((9/2 : ℝ) - t)) = (1246691994681162690965293037754233189193297650020799328514120904724826347169586510023414693/3092808924218796429832568216277632710681838269627246434572995454865477000000000000000000 : ℝ) * log (((9/2 : ℝ) - (8/5 : ℝ)) / ((9/2 : ℝ) - (89/54 : ℝ))) + (-10943480439886533281594541662505056451382733958741510956988255081183029452/1623724685214868125662098313545757173107965091554304378150822613804375425 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (c := (877/540 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7 ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (89/54 : ℝ)) ((9/2 : ℝ) - (8/5 : ℝ)),
        (∑ k : Fin 8, ((![(533034686666890209/1000000000000000000 : ℝ), (189379631880/80211156347 : ℝ), (6181424304024862472400/6433829602522878384409 : ℝ), (277721100013837688600931341136000/516064912157919463736297066193923 : ℝ), (14447127146970352403497736803752634003920000/41394163354299699259986520755318165974279281 : ℝ), (821878509681242065510134488264523039963923533858560000/3320273708664991132037859017417385942692210988933746507 : ℝ), (49728339103898137840874357475549081020248823453025751885248000000/266322993560561132337257230369209740005324917732476227897442129929 : ℝ), (13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) k * (((9/2 : ℝ) - (877/540 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 8, ((![(1246691994681162690965293037754233189193297650020799328514120904724826347169586510023414693/3092808924218796429832568216277632710681838269627246434572995454865477000000000000000000 : ℝ), (-123497170008311976094967652417644562711025160052235850852527137099786540/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (113856963954334946808442193570262186006693263883181964354597719060754400/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-59415993395802018768458853605815783388398590791883531621092959224600000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (18816547157431658516388940336553055859846996270847968081955312293200000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-3604769781368794240305430969092160491846797060279039255860183186560000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (386084583299979891062989278064763266151105915549184602867730432000000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (89/54 : ℝ)) (b := (9/2 : ℝ) - (8/5 : ℝ)) (c := 0) (by norm_num) (by norm_num) 7 ((![(1246691994681162690965293037754233189193297650020799328514120904724826347169586510023414693/3092808924218796429832568216277632710681838269627246434572995454865477000000000000000000 : ℝ), (-123497170008311976094967652417644562711025160052235850852527137099786540/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (113856963954334946808442193570262186006693263883181964354597719060754400/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-59415993395802018768458853605815783388398590791883531621092959224600000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (18816547157431658516388940336553055859846996270847968081955312293200000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-3604769781368794240305430969092160491846797060279039255860183186560000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (386084583299979891062989278064763266151105915549184602867730432000000/147276615438990306182503248394172986222944679506059354027285497850737 : ℝ), (-13389252099840000000/110706713727318389359 : ℝ)] : Fin 8 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (89/54 : ℝ)) (b := (9/2 : ℝ) - (8/5 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB40
  have hlrB0 := lgB41
  have hlrA : (29648693922129901/1000000000000000000 : ℝ) ≤ log ((89/54 : ℝ) / (8/5 : ℝ)) ∧ log ((89/54 : ℝ) / (8/5 : ℝ)) ≤ (14824346961064951/500000000000000000 : ℝ) := by
    have he : log ((89/54 : ℝ) / (8/5 : ℝ)) = log (445/432 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (523193160721049/31250000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (8/5 : ℝ)) / ((9/2 : ℝ) - (89/54 : ℝ))) ∧ log (((9/2 : ℝ) - (8/5 : ℝ)) / ((9/2 : ℝ) - (89/54 : ℝ))) ≤ (16742181143073569/1000000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (8/5 : ℝ)) / ((9/2 : ℝ) - (89/54 : ℝ))) = log (783/770 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-1869942273746142747396034133047541067575336770813008582306761421254554718135690725372186369843214935770731387904048744527859462582075363791/9546166779127766006283716757538999093401223899536815075784062488593316252634719015160265811388042784650500000000000000000000000000000000000 : ℝ) ≤ (-126139942532201087221208970746474443888077216544043762887681729753818118430805559500422105504179383702980333445337556740841/19092333558255532012567433515077998186802447799073630151568124977186632505269438030320531622776085569301000000000000000000 : ℝ) * log ((89/54 : ℝ) / (8/5 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (93180103591838102404727541700924306458653047881370591951575479398688455893977762124686455812424717281851/13807182697405341204609679536953717458401063703693064440058015423506593750000000000000000000000000000000 : ℝ) ≤ (1246691994681162690965293037754233189193297650020799328514120904724826347169586510023414693/3092808924218796429832568216277632710681838269627246434572995454865477000000000000000000 : ℝ) * log (((9/2 : ℝ) - (8/5 : ℝ)) / ((9/2 : ℝ) - (89/54 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (7549734149704183/1000000000000000000 : ℝ) ≤ (1 / 5) * (((-1869942273746142747396034133047541067575336770813008582306761421254554718135690725372186369843214935770731387904048744527859462582075363791/9546166779127766006283716757538999093401223899536815075784062488593316252634719015160265811388042784650500000000000000000000000000000000000 : ℝ) + (173254103904611280269560631270683850787813790521042117155406899868485993086140595690461358580926169648059/771036547544934946661377122724303772928560391885665833044097354847921697328188843532175315535188071067925 : ℝ)) + ((93180103591838102404727541700924306458653047881370591951575479398688455893977762124686455812424717281851/13807182697405341204609679536953717458401063703693064440058015423506593750000000000000000000000000000000 : ℝ) + (-10943480439886533281594541662505056451382733958741510956988255081183029452/1623724685214868125662098313545757173107965091554304378150822613804375425 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_R2 {t : ℝ} (h1 : (89/54 : ℝ) < t) (h2 : t < (1573/944 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp3 : (89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp7 : (89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hp8 : (11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ) := ⟨by linarith, by linarith⟩
  have hn9 : ¬ ((1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ)) := by intro hc; linarith [hc.1, h2]
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_pos hp3, if_pos hp4, if_pos hp5, if_neg hn6, if_pos hp7, if_pos hp8, if_neg hn9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW3 : log ((t + 1) / ((143/100 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (143/100 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (143/100 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (143/100 : ℝ) ≠ 0) hd.ne']
    ring
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  have hW7 : log ((9/2 : ℝ) * ((7/2 : ℝ) - t) / ((1143/100 : ℝ) - (177/50 : ℝ) * t)) =
      log (75/59 : ℝ) + log ((7/2 : ℝ) - t) - log ((381/118 : ℝ) - t) := by
    have hf1 : ((1143/100 : ℝ) - (177/50 : ℝ) * t) = ((177/50 : ℝ)) * ((381/118 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((177/50 : ℝ)) = (75/59 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (7/2 : ℝ) - t := by linarith
    have hd2 : (0 : ℝ) < (381/118 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd2).ne',
      Real.log_mul (by norm_num) hd1.ne', Real.log_mul (by norm_num) hd2.ne']
    have hc : log (9/2 : ℝ) - log (177/50 : ℝ) = log (75/59 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((177/50 : ℝ)) ≠ 0)
      rw [show (75/59 : ℝ) = ((9/2 : ℝ)) / ((177/50 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  have hW8 : log ((9/2 : ℝ) / ((423/50 : ℝ) - (72/25 : ℝ) * t)) = log (25/16 : ℝ) - log ((47/16 : ℝ) - t) := by
    have hf1 : ((423/50 : ℝ) - (72/25 : ℝ) * t) = ((72/25 : ℝ)) * ((47/16 : ℝ) - t) := by ring
    have hratio : ((9/2 : ℝ)) / ((72/25 : ℝ)) = (25/16 : ℝ) := by norm_num
    have hd1 : (0 : ℝ) < (47/16 : ℝ) - t := by linarith
    rw [hf1, Real.log_div (by positivity) (mul_pos (by norm_num) hd1).ne',
      Real.log_mul (by norm_num) hd1.ne']
    have hc : log (9/2 : ℝ) - log (72/25 : ℝ) = log (25/16 : ℝ) := by
      have h := Real.log_div (by norm_num : ((9/2 : ℝ)) ≠ 0) (by norm_num : ((72/25 : ℝ)) ≠ 0)
      rw [show (25/16 : ℝ) = ((9/2 : ℝ)) / ((72/25 : ℝ)) by norm_num]
      exact h.symm
    linarith [hc]
  rw [hW3, hW4, hW5, hW7, hW8]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_R2_A {t : ℝ} (ht : t ∈ Set.Icc (89/54 : ℝ) (1573/944 : ℝ)) :
    (∑ k : Fin 6, ((![(1101478456358421381/1000000000000000000 : ℝ), (20958457409620450272/6047962231086237715 : ℝ), (13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ), (81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ), (181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ), (78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 6, ((![(1101478456358421381/1000000000000000000 : ℝ), (20958457409620450272/6047962231086237715 : ℝ), (13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ), (81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ), (181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ), (78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) = ((1101478456358421381/1000000000000000000 : ℝ) + ((20958457409620450272/6047962231086237715 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB27 := lgB27
  have hc_lgB42 := lgB42
  have hc_lgB6 := lgB6
  have hc_lgB20 := lgB20
  have hc_lgB43 := lgB43
  have hsig_lgB44 := lgB44
  have hx_dec_m1_381_118 : |((84479/50976 : ℝ) - t) / (80113/50976 : ℝ)| ≤ (463/80113 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (80113/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (80113/50976 : ℝ) ≤ (463/50976 : ℝ) / (80113/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (80113/50976 : ℝ) = (463/80113 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (80113/50976 : ℝ)) (r := (463/80113 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 5
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (80113/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/80113 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/6418092769 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/514172666002897 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/41191914791490087361 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/16500039348453226843758965 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB45 := lgB45
  have hx_dec_m1_47_16 : |((84479/50976 : ℝ) - t) / (65263/50976 : ℝ)| ≤ (463/65263 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (65263/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (65263/50976 : ℝ) ≤ (463/50976 : ℝ) / (65263/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (65263/50976 : ℝ) = (463/65263 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (65263/50976 : ℝ)) (r := (463/65263 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 5
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (65263/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/65263 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/4259259169 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/277972031146447 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/18141288668710570561 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/5919774611930289832612715 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB46 := lgB46
  have hx_dec_m1_7_2 : |((84479/50976 : ℝ) - t) / (93937/50976 : ℝ)| ≤ (463/93937 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (93937/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (93937/50976 : ℝ) ≤ (463/50976 : ℝ) / (93937/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (93937/50976 : ℝ) = (463/93937 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (93937/50976 : ℝ)) (r := (463/93937 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 5
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (93937/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/93937 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/8824159969 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/828915115007953 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/77865799158502080961 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/36572397877761049896167285 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB47 := lgB47
  have hx_inc_4 : |(t - (84479/50976 : ℝ)) / (135455/50976 : ℝ)| ≤ (463/135455 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (135455/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (135455/50976 : ℝ) ≤ (463/50976 : ℝ) / (135455/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (135455/50976 : ℝ) = (463/135455 : ℝ) := by norm_num
    linarith
  have hlg_inc_4 := log_inc_series_poly (γ := (1 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (135455/50976 : ℝ)) (r := (463/135455 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_4 4
  have hsum_inc_4 : (∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (135455/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/135455 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((-1299276288/18348057025 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/2485336064321375 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((-1688118872559058944/336651196592651850625 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_4] at hlg_inc_4
  have hlo_inc_4 := (abs_le.mp hlg_inc_4).1
  have hup_inc_4 := (abs_le.mp hlg_inc_4).2
  linarith [hc_lgB27.1, hc_lgB27.2, hc_lgB42.1, hc_lgB42.2, hc_lgB6.1, hc_lgB6.2, hc_lgB20.1, hc_lgB20.2, hc_lgB43.1, hc_lgB43.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB44.1, hsig_lgB44.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB45.1, hsig_lgB45.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB46.1, hsig_lgB46.2, hlo_inc_4, hup_inc_4, hsig_lgB47.1, hsig_lgB47.2]

private theorem pt_R2_B {t : ℝ} (ht : t ∈ Set.Icc (89/54 : ℝ) (1573/944 : ℝ)) :
    (∑ k : Fin 6, ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) ≤ ((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 6, ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) = ((59835365268851313/100000000000000000 : ℝ) + ((39055821249888/44649235768973 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((718170577200468193611575808/1993554254753337962629474729 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB6 := lgB6
  have hc_lgB43 := lgB43
  have hsig_lgB44 := lgB44
  have hx_dec_m1_381_118 : |((84479/50976 : ℝ) - t) / (80113/50976 : ℝ)| ≤ (463/80113 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (80113/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (80113/50976 : ℝ) ≤ (463/50976 : ℝ) / (80113/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (80113/50976 : ℝ) = (463/80113 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_381_118 := log_dec_series_poly (A := (381/118 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (80113/50976 : ℝ)) (r := (463/80113 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_381_118 5
  have hsum_dec_m1_381_118 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (80113/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/80113 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/6418092769 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/514172666002897 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/41191914791490087361 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/16500039348453226843758965 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_381_118] at hlg_dec_m1_381_118
  have hlo_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).1
  have hup_dec_m1_381_118 := (abs_le.mp hlg_dec_m1_381_118).2
  have hsig_lgB45 := lgB45
  have hx_dec_m1_47_16 : |((84479/50976 : ℝ) - t) / (65263/50976 : ℝ)| ≤ (463/65263 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (65263/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (65263/50976 : ℝ) ≤ (463/50976 : ℝ) / (65263/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (65263/50976 : ℝ) = (463/65263 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_47_16 := log_dec_series_poly (A := (47/16 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (65263/50976 : ℝ)) (r := (463/65263 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_47_16 5
  have hsum_dec_m1_47_16 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (65263/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/65263 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/4259259169 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/277972031146447 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/18141288668710570561 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/5919774611930289832612715 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_47_16] at hlg_dec_m1_47_16
  have hlo_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).1
  have hup_dec_m1_47_16 := (abs_le.mp hlg_dec_m1_47_16).2
  have hsig_lgB46 := lgB46
  have hx_dec_1_7_2 : |((84479/50976 : ℝ) - t) / (93937/50976 : ℝ)| ≤ (463/93937 : ℝ) := by
    have h1 : |t - (84479/50976 : ℝ)| ≤ (463/50976 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(84479/50976 : ℝ) - t| = |t - (84479/50976 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (93937/50976 : ℝ))]
    have h2 : |t - (84479/50976 : ℝ)| / (93937/50976 : ℝ) ≤ (463/50976 : ℝ) / (93937/50976 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((463/50976 : ℝ)) / (93937/50976 : ℝ) = (463/93937 : ℝ) := by norm_num
    linarith
  have hlg_dec_1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (84479/50976 : ℝ)) (σ := (93937/50976 : ℝ)) (r := (463/93937 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_1_7_2 5
  have hsum_dec_1_7_2 : (∑ i ∈ Finset.range 5, (1 / ((i : ℝ) + 1) * (1 / (93937/50976 : ℝ) ^ (i + 1))) * (t - (84479/50976 : ℝ)) ^ (i + 1)) = (((50976/93937 : ℝ) * (t - (84479/50976 : ℝ)) ^ 1) + ((1299276288/8824159969 : ℝ) * (t - (84479/50976 : ℝ)) ^ 2) + ((44154605371392/828915115007953 : ℝ) * (t - (84479/50976 : ℝ)) ^ 3) + ((1688118872559058944/77865799158502080961 : ℝ) * (t - (84479/50976 : ℝ)) ^ 4) + ((344214190590282354917376/36572397877761049896167285 : ℝ) * (t - (84479/50976 : ℝ)) ^ 5)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_1_7_2] at hlg_dec_1_7_2
  have hlo_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).1
  have hup_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).2
  linarith [hc_lgB6.1, hc_lgB6.2, hc_lgB43.1, hc_lgB43.2, hlo_dec_m1_381_118, hup_dec_m1_381_118, hsig_lgB44.1, hsig_lgB44.2, hlo_dec_m1_47_16, hup_dec_m1_47_16, hsig_lgB45.1, hsig_lgB45.2, hlo_dec_1_7_2, hup_dec_1_7_2, hsig_lgB46.1, hsig_lgB46.2]

private theorem panel_bound_R2 :
    (3179375494359387/1000000000000000000 : ℝ) ≤ ∫ t in (89/54 : ℝ)..(1573/944 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (89/54 : ℝ) ≤ (1573/944 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (89/54 : ℝ) (1573/944 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_R2 ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (89/54 : ℝ) (1573/944 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    sigma0_div_five_int (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 6, ((![(1101478456358421381/1000000000000000000 : ℝ), (20958457409620450272/6047962231086237715 : ℝ), (13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ), (81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ), (181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ), (78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 6, ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (t - (84479/50976 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (89/54 : ℝ) (1573/944 : ℝ), PA t ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_R2_A ht
  have hBineq : ∀ t ∈ Set.Icc (89/54 : ℝ) (1573/944 : ℝ), PB t ≤ ((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t))) := by
    intro t ht
    simpa only [hPB] using pt_R2_B ht
  have hpoint : ∀ t ∈ Set.Icc (89/54 : ℝ) (1573/944 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (89/54 : ℝ) (1573/944 : ℝ) := by
    have h := int_poly_shift_div (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (c := (84479/50976 : ℝ)) (by norm_num) (by norm_num) 5 ((![(1101478456358421381/1000000000000000000 : ℝ), (20958457409620450272/6047962231086237715 : ℝ), (13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ), (81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ), (181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ), (78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (89/54 : ℝ) (1573/944 : ℝ) := by
    have h := int_poly_shift_sub (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (c := (84479/50976 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5 ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (log (25/16 : ℝ)) + (-(log (5969/1250 : ℝ))) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log (25/16 : ℝ)) + (log (75/59 : ℝ)) + (-(log ((381/118 : ℝ) - t))) + (-(log ((47/16 : ℝ) - t))) + (log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t))) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (89/54 : ℝ)..(1573/944 : ℝ), PA t / t) + ∫ t in (89/54 : ℝ)..(1573/944 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), PA t / t) = (-1543522122262685033349314844387067760769455810609063976637211769417969459229296651124999957948357743181661/286742157509780016773185974157849445206893411977554337400241648818712937662664952154119000000000000000000 : ℝ) * log ((1573/944 : ℝ) / (89/54 : ℝ)) + (38214548033822023022379498700147987950214730731978155915439671144323216045320855868194967/537641545330837531449723701545967709762925147457914382625453091535086758117496785288973125 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (c := (84479/50976 : ℝ)) (by norm_num) (by norm_num) 5 ((![(1101478456358421381/1000000000000000000 : ℝ), (20958457409620450272/6047962231086237715 : ℝ), (13587825862831263220400284087818849792/36577847148645622247422921273488421225 : ℝ), (81642368406347073768490728724952477638187027281658413056/221221438049454156113625628753115310553869284500401500875 : ℝ), (181501900111938150783024675977310288938962616494312190258734442334731894784/1337938902029682677667584530592961376406744087083103053131712994143030500625 : ℝ), (78449388988198175431353212888258366358178977526544081318076770942976/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (m := (84479/50976 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), PB t / ((9/2 : ℝ) - t)) = (1631801960313154441617762857076591323201176120165905682535268090892956961479872794460327/53234282324699821092859112452332494782406782591619278527796776388827900000000000000000 : ℝ) * log (((9/2 : ℝ) - (89/54 : ℝ)) / ((9/2 : ℝ) - (1573/944 : ℝ))) + (-7667826249971416764677819728508062317084298391024447289048233356619977/39925711743524865819644334339249371086805086943714458895847582291620925 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (c := (84479/50976 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5 ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (1573/944 : ℝ)) ((9/2 : ℝ) - (89/54 : ℝ)),
        (∑ k : Fin 6, ((![(59835365268851313/100000000000000000 : ℝ), (39055821249888/44649235768973 : ℝ), (718170577200468193611575808/1993554254753337962629474729 : ℝ), (17041325384416572592319538308725767438336/89010673938721049668303188238757385783317 : ℝ), (446531468979203676761663091389045103678192483534372864/3974258566645136716766882829505622195346963030449623441 : ℝ), (61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) k * (((9/2 : ℝ) - (84479/50976 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 6, ((![(1631801960313154441617762857076591323201176120165905682535268090892956961479872794460327/53234282324699821092859112452332494782406782591619278527796776388827900000000000000000 : ℝ), (-7207065428346208632511502157229660587491356000179527217916467358483296/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (4157507351211949067331069813341480499012119264621690636202748631534592/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (-1258698385178871368821113660412056224763844093851303344315144344829952/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (195473375103631625670783581566918633570777896361448268385015291969536/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (-61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (1573/944 : ℝ)) (b := (9/2 : ℝ) - (89/54 : ℝ)) (c := 0) (by norm_num) (by norm_num) 5 ((![(1631801960313154441617762857076591323201176120165905682535268090892956961479872794460327/53234282324699821092859112452332494782406782591619278527796776388827900000000000000000 : ℝ), (-7207065428346208632511502157229660587491356000179527217916467358483296/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (4157507351211949067331069813341480499012119264621690636202748631534592/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (-1258698385178871368821113660412056224763844093851303344315144344829952/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (195473375103631625670783581566918633570777896361448268385015291969536/177447607748999403642863708174441649274689275305397595092655921296093 : ℝ), (-61748273333256317603429737453440033915763301246536664675266150268928/887238038744997018214318540872208246373446376526987975463279606480465 : ℝ)] : Fin 6 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (1573/944 : ℝ)) (b := (9/2 : ℝ) - (89/54 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB48
  have hlrB0 := lgB49
  have hlrA : (10961413744911681/1000000000000000000 : ℝ) ≤ log ((1573/944 : ℝ) / (89/54 : ℝ)) ∧ log ((1573/944 : ℝ) / (89/54 : ℝ)) ≤ (5480706872455841/500000000000000000 : ℝ) := by
    have he : log ((1573/944 : ℝ) / (89/54 : ℝ)) = log (42471/42008 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (319503133237427/50000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (89/54 : ℝ)) / ((9/2 : ℝ) - (1573/944 : ℝ))) ∧ log (((9/2 : ℝ) - (89/54 : ℝ)) / ((9/2 : ℝ) - (1573/944 : ℝ))) ≤ (6390062664748541/1000000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (89/54 : ℝ)) / ((9/2 : ℝ) - (1573/944 : ℝ))) = log (72688/72225 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-8459592303272722719183483652410797932359053824042336948407060327742627905667386595811915615272746410001277929084063531901/143371078754890008386592987078924722603446705988777168700120824409356468831332476077059500000000000000000000000000000000000 : ℝ) ≤ (-1543522122262685033349314844387067760769455810609063976637211769417969459229296651124999957948357743181661/286742157509780016773185974157849445206893411977554337400241648818712937662664952154119000000000000000000 : ℝ) * log ((1573/944 : ℝ) / (89/54 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (521365839143028349241012140896982730590515207771476988035152026522529613843421766764821278674823058629/2661714116234991054642955622616624739120339129580963926389838819441395000000000000000000000000000000000 : ℝ) ≤ (1631801960313154441617762857076591323201176120165905682535268090892956961479872794460327/53234282324699821092859112452332494782406782591619278527796776388827900000000000000000 : ℝ) * log (((9/2 : ℝ) - (89/54 : ℝ)) / ((9/2 : ℝ) - (1573/944 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (3179375494359387/1000000000000000000 : ℝ) ≤ (1 / 5) * (((-8459592303272722719183483652410797932359053824042336948407060327742627905667386595811915615272746410001277929084063531901/143371078754890008386592987078924722603446705988777168700120824409356468831332476077059500000000000000000000000000000000000 : ℝ) + (38214548033822023022379498700147987950214730731978155915439671144323216045320855868194967/537641545330837531449723701545967709762925147457914382625453091535086758117496785288973125 : ℝ)) + ((521365839143028349241012140896982730590515207771476988035152026522529613843421766764821278674823058629/2661714116234991054642955622616624739120339129580963926389838819441395000000000000000000000000000000000 : ℝ) + (-7667826249971416764677819728508062317084298391024447289048233356619977/39925711743524865819644334339249371086805086943714458895847582291620925 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_R3a {t : ℝ} (h1 : (1573/944 : ℝ) < t) (h2 : t < (19/10 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp3 : (89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn8 : ¬ ((11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp9 : (1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_pos hp3, if_pos hp4, if_pos hp5, if_neg hn6, if_neg hn7, if_neg hn8, if_pos hp9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW3 : log ((t + 1) / ((143/100 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (143/100 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (143/100 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (143/100 : ℝ) ≠ 0) hd.ne']
    ring
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hW3, hW4, hW5]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_R3a_A {t : ℝ} (ht : t ∈ Set.Icc (1573/944 : ℝ) (19/10 : ℝ)) :
    (∑ k : Fin 11, ((![(274076285754083013/200000000000000000 : ℝ), (859993440/425806511 : ℝ), (-16058131123545600/181311184809993121 : ℝ), (9860265384163870625792000/77203483009219368787010831 : ℝ), (398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ), (254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ), (30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ), (65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ), (1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ), (595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 11, ((![(274076285754083013/200000000000000000 : ℝ), (859993440/425806511 : ℝ), (-16058131123545600/181311184809993121 : ℝ), (9860265384163870625792000/77203483009219368787010831 : ℝ), (398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ), (254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ), (30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ), (65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ), (1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ), (595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) = ((274076285754083013/200000000000000000 : ℝ) + ((859993440/425806511 : ℝ) * (t - (16833/9440 : ℝ)) ^ 1) + ((-16058131123545600/181311184809993121 : ℝ) * (t - (16833/9440 : ℝ)) ^ 2) + ((9860265384163870625792000/77203483009219368787010831 : ℝ) * (t - (16833/9440 : ℝ)) ^ 3) + ((398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ) * (t - (16833/9440 : ℝ)) ^ 4) + ((254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ) * (t - (16833/9440 : ℝ)) ^ 5) + ((30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ) * (t - (16833/9440 : ℝ)) ^ 6) + ((65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ) * (t - (16833/9440 : ℝ)) ^ 7) + ((1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ) * (t - (16833/9440 : ℝ)) ^ 8) + ((595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ) * (t - (16833/9440 : ℝ)) ^ 9) + ((561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ) * (t - (16833/9440 : ℝ)) ^ 10)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB27 := lgB27
  have hc_lgB42 := lgB42
  have hc_lgB20 := lgB20
  have hsig_lgB50 := lgB50
  have hx_dec_m1_7_2 : |((16833/9440 : ℝ) - t) / (16207/9440 : ℝ)| ≤ (1103/16207 : ℝ) := by
    have h1 : |t - (16833/9440 : ℝ)| ≤ (1103/9440 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(16833/9440 : ℝ) - t| = |t - (16833/9440 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (16207/9440 : ℝ))]
    have h2 : |t - (16833/9440 : ℝ)| / (16207/9440 : ℝ) ≤ (1103/9440 : ℝ) / (16207/9440 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1103/9440 : ℝ)) / (16207/9440 : ℝ) = (1103/16207 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (16833/9440 : ℝ)) (σ := (16207/9440 : ℝ)) (r := (1103/16207 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 10
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 10, (1 / ((i : ℝ) + 1) * (1 / (16207/9440 : ℝ) ^ (i + 1))) * (t - (16833/9440 : ℝ)) ^ (i + 1)) = (((9440/16207 : ℝ) * (t - (16833/9440 : ℝ)) ^ 1) + ((44556800/262666849 : ℝ) * (t - (16833/9440 : ℝ)) ^ 2) + ((841232384000/12771124865229 : ℝ) * (t - (16833/9440 : ℝ)) ^ 3) + ((1985308426240000/68993873563588801 : ℝ) * (t - (16833/9440 : ℝ)) ^ 4) + ((14993049234964480000/1118183708845083697807 : ℝ) * (t - (16833/9440 : ℝ)) ^ 5) + ((353835961945161728000000/54367210107756814471074147 : ℝ) * (t - (16833/9440 : ℝ)) ^ 6) + ((6680422961524653424640000000/2055968539838300948309630301001 : ℝ) * (t - (16833/9440 : ℝ)) ^ 7) + ((7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ) * (t - (16833/9440 : ℝ)) ^ 8) + ((595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ) * (t - (16833/9440 : ℝ)) ^ 9) + ((561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ) * (t - (16833/9440 : ℝ)) ^ 10)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB51 := lgB51
  have hx_inc_4 : |(t - (16833/9440 : ℝ)) / (26273/9440 : ℝ)| ≤ (1103/26273 : ℝ) := by
    have h1 : |t - (16833/9440 : ℝ)| ≤ (1103/9440 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (26273/9440 : ℝ))]
    have h2 : |t - (16833/9440 : ℝ)| / (26273/9440 : ℝ) ≤ (1103/9440 : ℝ) / (26273/9440 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1103/9440 : ℝ)) / (26273/9440 : ℝ) = (1103/26273 : ℝ) := by norm_num
    linarith
  have hlg_inc_4 := log_inc_series_poly (γ := (1 : ℝ)) (c := (16833/9440 : ℝ)) (σ := (26273/9440 : ℝ)) (r := (1103/26273 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_4 8
  have hsum_inc_4 : (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (26273/9440 : ℝ) ^ (i + 1))) * (t - (16833/9440 : ℝ)) ^ (i + 1)) = (((9440/26273 : ℝ) * (t - (16833/9440 : ℝ)) ^ 1) + ((-44556800/690270529 : ℝ) * (t - (16833/9440 : ℝ)) ^ 2) + ((841232384000/54406432825251 : ℝ) * (t - (16833/9440 : ℝ)) ^ 3) + ((-1985308426240000/476473403205939841 : ℝ) * (t - (16833/9440 : ℝ)) ^ 4) + ((14993049234964480000/12518385722429657442593 : ℝ) * (t - (16833/9440 : ℝ)) ^ 5) + ((-353835961945161728000000/986686644256183169967737667 : ℝ) * (t - (16833/9440 : ℝ)) ^ 6) + ((6680422961524653424640000000/60487509143932967657312200691879 : ℝ) * (t - (16833/9440 : ℝ)) ^ 7) + ((-7882899094599091041075200000000/227026903962650122751509064111105281 : ℝ) * (t - (16833/9440 : ℝ)) ^ 8)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_4] at hlg_inc_4
  have hlo_inc_4 := (abs_le.mp hlg_inc_4).1
  have hup_inc_4 := (abs_le.mp hlg_inc_4).2
  linarith [hc_lgB27.1, hc_lgB27.2, hc_lgB42.1, hc_lgB42.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB50.1, hsig_lgB50.2, hlo_inc_4, hup_inc_4, hsig_lgB51.1, hsig_lgB51.2]

private theorem pt_R3a_B {t : ℝ} (ht : t ∈ Set.Icc (1573/944 : ℝ) (19/10 : ℝ)) :
    (∑ k : Fin 11, ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) ≤ ((log ((7/2 : ℝ) - t))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 11, ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) = ((540487267518417531/1000000000000000000 : ℝ) + ((-9440/16207 : ℝ) * (t - (16833/9440 : ℝ)) ^ 1) + ((-44556800/262666849 : ℝ) * (t - (16833/9440 : ℝ)) ^ 2) + ((-841232384000/12771124865229 : ℝ) * (t - (16833/9440 : ℝ)) ^ 3) + ((-1985308426240000/68993873563588801 : ℝ) * (t - (16833/9440 : ℝ)) ^ 4) + ((-14993049234964480000/1118183708845083697807 : ℝ) * (t - (16833/9440 : ℝ)) ^ 5) + ((-353835961945161728000000/54367210107756814471074147 : ℝ) * (t - (16833/9440 : ℝ)) ^ 6) + ((-6680422961524653424640000000/2055968539838300948309630301001 : ℝ) * (t - (16833/9440 : ℝ)) ^ 7) + ((-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ) * (t - (16833/9440 : ℝ)) ^ 8) + ((-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ) * (t - (16833/9440 : ℝ)) ^ 9) + ((-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ) * (t - (16833/9440 : ℝ)) ^ 10)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hsig_lgB50 := lgB50
  have hx_dec_1_7_2 : |((16833/9440 : ℝ) - t) / (16207/9440 : ℝ)| ≤ (1103/16207 : ℝ) := by
    have h1 : |t - (16833/9440 : ℝ)| ≤ (1103/9440 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(16833/9440 : ℝ) - t| = |t - (16833/9440 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (16207/9440 : ℝ))]
    have h2 : |t - (16833/9440 : ℝ)| / (16207/9440 : ℝ) ≤ (1103/9440 : ℝ) / (16207/9440 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1103/9440 : ℝ)) / (16207/9440 : ℝ) = (1103/16207 : ℝ) := by norm_num
    linarith
  have hlg_dec_1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (16833/9440 : ℝ)) (σ := (16207/9440 : ℝ)) (r := (1103/16207 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_1_7_2 10
  have hsum_dec_1_7_2 : (∑ i ∈ Finset.range 10, (1 / ((i : ℝ) + 1) * (1 / (16207/9440 : ℝ) ^ (i + 1))) * (t - (16833/9440 : ℝ)) ^ (i + 1)) = (((9440/16207 : ℝ) * (t - (16833/9440 : ℝ)) ^ 1) + ((44556800/262666849 : ℝ) * (t - (16833/9440 : ℝ)) ^ 2) + ((841232384000/12771124865229 : ℝ) * (t - (16833/9440 : ℝ)) ^ 3) + ((1985308426240000/68993873563588801 : ℝ) * (t - (16833/9440 : ℝ)) ^ 4) + ((14993049234964480000/1118183708845083697807 : ℝ) * (t - (16833/9440 : ℝ)) ^ 5) + ((353835961945161728000000/54367210107756814471074147 : ℝ) * (t - (16833/9440 : ℝ)) ^ 6) + ((6680422961524653424640000000/2055968539838300948309630301001 : ℝ) * (t - (16833/9440 : ℝ)) ^ 7) + ((7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ) * (t - (16833/9440 : ℝ)) ^ 8) + ((595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ) * (t - (16833/9440 : ℝ)) ^ 9) + ((561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ) * (t - (16833/9440 : ℝ)) ^ 10)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_1_7_2] at hlg_dec_1_7_2
  have hlo_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).1
  have hup_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).2
  linarith [hlo_dec_1_7_2, hup_dec_1_7_2, hsig_lgB50.1, hsig_lgB50.2]

private theorem panel_bound_R3a :
    (22548606054472613/500000000000000000 : ℝ) ≤ ∫ t in (1573/944 : ℝ)..(19/10 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (1573/944 : ℝ) ≤ (19/10 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (1573/944 : ℝ) (19/10 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_R3a ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/944 : ℝ) (19/10 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    sigma0_div_five_int (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 11, ((![(274076285754083013/200000000000000000 : ℝ), (859993440/425806511 : ℝ), (-16058131123545600/181311184809993121 : ℝ), (9860265384163870625792000/77203483009219368787010831 : ℝ), (398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ), (254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ), (30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ), (65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ), (1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ), (595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 11, ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (t - (16833/9440 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (1573/944 : ℝ) (19/10 : ℝ), PA t ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_R3a_A ht
  have hBineq : ∀ t ∈ Set.Icc (1573/944 : ℝ) (19/10 : ℝ), PB t ≤ ((log ((7/2 : ℝ) - t))) := by
    intro t ht
    simpa only [hPB] using pt_R3a_B ht
  have hpoint : ∀ t ∈ Set.Icc (1573/944 : ℝ) (19/10 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (1573/944 : ℝ) (19/10 : ℝ) := by
    have h := int_poly_shift_div (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (c := (16833/9440 : ℝ)) (by norm_num) (by norm_num) 10 ((![(274076285754083013/200000000000000000 : ℝ), (859993440/425806511 : ℝ), (-16058131123545600/181311184809993121 : ℝ), (9860265384163870625792000/77203483009219368787010831 : ℝ), (398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ), (254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ), (30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ), (65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ), (1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ), (595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (1573/944 : ℝ) (19/10 : ℝ) := by
    have h := int_poly_shift_sub (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (c := (16833/9440 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10 ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t))) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (1573/944 : ℝ)..(19/10 : ℝ), PA t / t) + ∫ t in (1573/944 : ℝ)..(19/10 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), PA t / t) = (-1329730008919062155837070974854865961063012319149110315483212802263085914867375936553539053709821/397403496123013055342039547244555547509591120243620316119317263822538780281556600000000000000000 : ℝ) * log ((19/10 : ℝ) / (1573/944 : ℝ)) + (3482745220148175241583926897395783708885127274908450640492845515780313483884423917/5633194557543710059473410582191574885948454129453317980991322214684487210491064805 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (c := (16833/9440 : ℝ)) (by norm_num) (by norm_num) 10 ((![(274076285754083013/200000000000000000 : ℝ), (859993440/425806511 : ℝ), (-16058131123545600/181311184809993121 : ℝ), (9860265384163870625792000/77203483009219368787010831 : ℝ), (398050188085081304036631674880000/32873745737203480256819384067320641 : ℝ), (254748707080462352734432474252789678080000/13997854975859736825213645886874791262493551 : ℝ), (30241880173535416310958362012115907712647168000000/5960377788754823762922439384679655561335664111310561 : ℝ), (65574443248199232724837503466552553889466035638108160000000/17765773693301105786369265545996016910778599445735459318038697 : ℝ), (1639534902487963420998475940304235231399278972114116699750400000000/1080683158794303989619401188539010568667947674779307108742356704650881 : ℝ), (595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (m := (16833/9440 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), PB t / ((9/2 : ℝ) - t)) = (-306444531781972881062381498576880157794439656991606963031590467/8752343647085828371977723391078070276264743000000000000000000 : ℝ) * log (((9/2 : ℝ) - (1573/944 : ℝ)) / ((9/2 : ℝ) - (19/10 : ℝ))) + (379615011558931367069038233574043300782068356377/124064471197441617172784229068531646166052732025 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (c := (16833/9440 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10 ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (19/10 : ℝ)) ((9/2 : ℝ) - (1573/944 : ℝ)),
        (∑ k : Fin 11, ((![(540487267518417531/1000000000000000000 : ℝ), (-9440/16207 : ℝ), (-44556800/262666849 : ℝ), (-841232384000/12771124865229 : ℝ), (-1985308426240000/68993873563588801 : ℝ), (-14993049234964480000/1118183708845083697807 : ℝ), (-353835961945161728000000/54367210107756814471074147 : ℝ), (-6680422961524653424640000000/2055968539838300948309630301001 : ℝ), (-7882899094599091041075200000000/4760154589308477638464882612617601 : ℝ), (-595316539624123355421999104000000000/694330428860302473779403172524241134663 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) k * (((9/2 : ℝ) - (16833/9440 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 11, ((![(-306444531781972881062381498576880157794439656991606963031590467/8752343647085828371977723391078070276264743000000000000000000 : ℝ), (121880186451531739862006413639817644610772800/1250334806726546910282531913011152896609249 : ℝ), (-165665771140038751882543727717991097464896000/1250334806726546910282531913011152896609249 : ℝ), (419338486827372126572922742963049940746240000/3751004420179640730847595739033458689827747 : ℝ), (-79366911280103447097383974138544083763200000/1250334806726546910282531913011152896609249 : ℝ), (31426245606692173621502628657539810590720000/1250334806726546910282531913011152896609249 : ℝ), (-26246957338342130160353685371176878080000000/3751004420179640730847595739033458689827747 : ℝ), (11804097669911508266989749533042278400000000/8752343647085828371977723391078070276264743 : ℝ), (-214947930157462759642620772745216000000000/1250334806726546910282531913011152896609249 : ℝ), (147061044783347192489896438661120000000000/11253013260538922192542787217100376069483241 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (19/10 : ℝ)) (b := (9/2 : ℝ) - (1573/944 : ℝ)) (c := 0) (by norm_num) (by norm_num) 10 ((![(-306444531781972881062381498576880157794439656991606963031590467/8752343647085828371977723391078070276264743000000000000000000 : ℝ), (121880186451531739862006413639817644610772800/1250334806726546910282531913011152896609249 : ℝ), (-165665771140038751882543727717991097464896000/1250334806726546910282531913011152896609249 : ℝ), (419338486827372126572922742963049940746240000/3751004420179640730847595739033458689827747 : ℝ), (-79366911280103447097383974138544083763200000/1250334806726546910282531913011152896609249 : ℝ), (31426245606692173621502628657539810590720000/1250334806726546910282531913011152896609249 : ℝ), (-26246957338342130160353685371176878080000000/3751004420179640730847595739033458689827747 : ℝ), (11804097669911508266989749533042278400000000/8752343647085828371977723391078070276264743 : ℝ), (-214947930157462759642620772745216000000000/1250334806726546910282531913011152896609249 : ℝ), (147061044783347192489896438661120000000000/11253013260538922192542787217100376069483241 : ℝ), (-561978813405172447518367154176000000000/1250334806726546910282531913011152896609249 : ℝ)] : Fin 11 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (19/10 : ℝ)) (b := (9/2 : ℝ) - (1573/944 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB52
  have hlrB0 := lgB53
  have hlrA : (3281003731490441/25000000000000000 : ℝ) ≤ log ((19/10 : ℝ) / (1573/944 : ℝ)) ∧ log ((19/10 : ℝ) / (1573/944 : ℝ)) ≤ (131240149259617641/1000000000000000000 : ℝ) := by
    have he : log ((19/10 : ℝ) / (1573/944 : ℝ)) = log (8968/7865 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (5379190509823117/62500000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (1573/944 : ℝ)) / ((9/2 : ℝ) - (19/10 : ℝ))) ∧ log (((9/2 : ℝ) - (1573/944 : ℝ)) / ((9/2 : ℝ) - (19/10 : ℝ))) ≤ (86067048157169873/1000000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (1573/944 : ℝ)) / ((9/2 : ℝ) - (19/10 : ℝ))) = log (13375/12272 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-174513964845530414354794291294322608946328553336341901672885002522232415491537559750495980394391390128845026552261/397403496123013055342039547244555547509591120243620316119317263822538780281556600000000000000000000000000000000000 : ℝ) ≤ (-1329730008919062155837070974854865961063012319149110315483212802263085914867375936553539053709821/397403496123013055342039547244555547509591120243620316119317263822538780281556600000000000000000 : ℝ) * log ((19/10 : ℝ) / (1573/944 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (-26374776274380433630811420838346881440019547228172213079908550685222184686400691/8752343647085828371977723391078070276264743000000000000000000000000000000000000 : ℝ) ≤ (-306444531781972881062381498576880157794439656991606963031590467/8752343647085828371977723391078070276264743000000000000000000 : ℝ) * log (((9/2 : ℝ) - (1573/944 : ℝ)) / ((9/2 : ℝ) - (19/10 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (22548606054472613/500000000000000000 : ℝ) ≤ (1 / 5) * (((-174513964845530414354794291294322608946328553336341901672885002522232415491537559750495980394391390128845026552261/397403496123013055342039547244555547509591120243620316119317263822538780281556600000000000000000000000000000000000 : ℝ) + (3482745220148175241583926897395783708885127274908450640492845515780313483884423917/5633194557543710059473410582191574885948454129453317980991322214684487210491064805 : ℝ)) + ((-26374776274380433630811420838346881440019547228172213079908550685222184686400691/8752343647085828371977723391078070276264743000000000000000000000000000000000000 : ℝ) + (379615011558931367069038233574043300782068356377/124064471197441617172784229068531646166052732025 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_R3b {t : ℝ} (h1 : (19/10 : ℝ) < t) (h2 : t < (41/20 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp3 : (89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn8 : ¬ ((11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp9 : (1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_pos hp3, if_pos hp4, if_pos hp5, if_neg hn6, if_neg hn7, if_neg hn8, if_pos hp9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW3 : log ((t + 1) / ((143/100 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (143/100 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (143/100 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (143/100 : ℝ) ≠ 0) hd.ne']
    ring
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hW3, hW4, hW5]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_R3b_A {t : ℝ} (ht : t ∈ Set.Icc (19/10 : ℝ) (41/20 : ℝ)) :
    (∑ k : Fin 10, ((![(1755507179318630813/1000000000000000000 : ℝ), (14520/7259 : ℝ), (-578400/52693081 : ℝ), (55319104000/382499074979 : ℝ), (92896356480000/2776560785272561 : ℝ), (557914558525440000/20155054740293520299 : ℝ), (1797925108283392000000/146305542359790663850441 : ℝ), (57426331749994168320000000/7434223523928043002232458533 : ℝ), (819200000000/191707312997281 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 10, ((![(1755507179318630813/1000000000000000000 : ℝ), (14520/7259 : ℝ), (-578400/52693081 : ℝ), (55319104000/382499074979 : ℝ), (92896356480000/2776560785272561 : ℝ), (557914558525440000/20155054740293520299 : ℝ), (1797925108283392000000/146305542359790663850441 : ℝ), (57426331749994168320000000/7434223523928043002232458533 : ℝ), (819200000000/191707312997281 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) = ((1755507179318630813/1000000000000000000 : ℝ) + ((14520/7259 : ℝ) * (t - (79/40 : ℝ)) ^ 1) + ((-578400/52693081 : ℝ) * (t - (79/40 : ℝ)) ^ 2) + ((55319104000/382499074979 : ℝ) * (t - (79/40 : ℝ)) ^ 3) + ((92896356480000/2776560785272561 : ℝ) * (t - (79/40 : ℝ)) ^ 4) + ((557914558525440000/20155054740293520299 : ℝ) * (t - (79/40 : ℝ)) ^ 5) + ((1797925108283392000000/146305542359790663850441 : ℝ) * (t - (79/40 : ℝ)) ^ 6) + ((57426331749994168320000000/7434223523928043002232458533 : ℝ) * (t - (79/40 : ℝ)) ^ 7) + ((819200000000/191707312997281 : ℝ) * (t - (79/40 : ℝ)) ^ 8) + ((262144000000000/105247314835507269 : ℝ) * (t - (79/40 : ℝ)) ^ 9)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB27 := lgB27
  have hc_lgB42 := lgB42
  have hc_lgB20 := lgB20
  have hsig_lgB54 := lgB54
  have hx_dec_m1_7_2 : |((79/40 : ℝ) - t) / (61/40 : ℝ)| ≤ (3/61 : ℝ) := by
    have h1 : |t - (79/40 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(79/40 : ℝ) - t| = |t - (79/40 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (61/40 : ℝ))]
    have h2 : |t - (79/40 : ℝ)| / (61/40 : ℝ) ≤ (3/40 : ℝ) / (61/40 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (61/40 : ℝ) = (3/61 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (79/40 : ℝ)) (σ := (61/40 : ℝ)) (r := (3/61 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 9
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (61/40 : ℝ) ^ (i + 1))) * (t - (79/40 : ℝ)) ^ (i + 1)) = (((40/61 : ℝ) * (t - (79/40 : ℝ)) ^ 1) + ((800/3721 : ℝ) * (t - (79/40 : ℝ)) ^ 2) + ((64000/680943 : ℝ) * (t - (79/40 : ℝ)) ^ 3) + ((640000/13845841 : ℝ) * (t - (79/40 : ℝ)) ^ 4) + ((20480000/844596301 : ℝ) * (t - (79/40 : ℝ)) ^ 5) + ((2048000000/154561123083 : ℝ) * (t - (79/40 : ℝ)) ^ 6) + ((163840000000/21999199852147 : ℝ) * (t - (79/40 : ℝ)) ^ 7) + ((819200000000/191707312997281 : ℝ) * (t - (79/40 : ℝ)) ^ 8) + ((262144000000000/105247314835507269 : ℝ) * (t - (79/40 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB55 := lgB55
  have hx_inc_4 : |(t - (79/40 : ℝ)) / (119/40 : ℝ)| ≤ (3/119 : ℝ) := by
    have h1 : |t - (79/40 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (119/40 : ℝ))]
    have h2 : |t - (79/40 : ℝ)| / (119/40 : ℝ) ≤ (3/40 : ℝ) / (119/40 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (119/40 : ℝ) = (3/119 : ℝ) := by norm_num
    linarith
  have hlg_inc_4 := log_inc_series_poly (γ := (1 : ℝ)) (c := (79/40 : ℝ)) (σ := (119/40 : ℝ)) (r := (3/119 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_4 7
  have hsum_inc_4 : (∑ i ∈ Finset.range 7, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (119/40 : ℝ) ^ (i + 1))) * (t - (79/40 : ℝ)) ^ (i + 1)) = (((40/119 : ℝ) * (t - (79/40 : ℝ)) ^ 1) + ((-800/14161 : ℝ) * (t - (79/40 : ℝ)) ^ 2) + ((64000/5055477 : ℝ) * (t - (79/40 : ℝ)) ^ 3) + ((-640000/200533921 : ℝ) * (t - (79/40 : ℝ)) ^ 4) + ((20480000/23863536599 : ℝ) * (t - (79/40 : ℝ)) ^ 5) + ((-2048000000/8519282565843 : ℝ) * (t - (79/40 : ℝ)) ^ 6) + ((163840000000/2365520792449073 : ℝ) * (t - (79/40 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_4] at hlg_inc_4
  have hlo_inc_4 := (abs_le.mp hlg_inc_4).1
  have hup_inc_4 := (abs_le.mp hlg_inc_4).2
  linarith [hc_lgB27.1, hc_lgB27.2, hc_lgB42.1, hc_lgB42.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB54.1, hsig_lgB54.2, hlo_inc_4, hup_inc_4, hsig_lgB55.1, hsig_lgB55.2]

private theorem pt_R3b_B {t : ℝ} (ht : t ∈ Set.Icc (19/10 : ℝ) (41/20 : ℝ)) :
    (∑ k : Fin 10, ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) ≤ ((log ((7/2 : ℝ) - t))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 10, ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) = ((105498602514821971/250000000000000000 : ℝ) + ((-40/61 : ℝ) * (t - (79/40 : ℝ)) ^ 1) + ((-800/3721 : ℝ) * (t - (79/40 : ℝ)) ^ 2) + ((-64000/680943 : ℝ) * (t - (79/40 : ℝ)) ^ 3) + ((-640000/13845841 : ℝ) * (t - (79/40 : ℝ)) ^ 4) + ((-20480000/844596301 : ℝ) * (t - (79/40 : ℝ)) ^ 5) + ((-2048000000/154561123083 : ℝ) * (t - (79/40 : ℝ)) ^ 6) + ((-163840000000/21999199852147 : ℝ) * (t - (79/40 : ℝ)) ^ 7) + ((-819200000000/191707312997281 : ℝ) * (t - (79/40 : ℝ)) ^ 8) + ((-262144000000000/105247314835507269 : ℝ) * (t - (79/40 : ℝ)) ^ 9)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hsig_lgB54 := lgB54
  have hx_dec_1_7_2 : |((79/40 : ℝ) - t) / (61/40 : ℝ)| ≤ (3/61 : ℝ) := by
    have h1 : |t - (79/40 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(79/40 : ℝ) - t| = |t - (79/40 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (61/40 : ℝ))]
    have h2 : |t - (79/40 : ℝ)| / (61/40 : ℝ) ≤ (3/40 : ℝ) / (61/40 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (61/40 : ℝ) = (3/61 : ℝ) := by norm_num
    linarith
  have hlg_dec_1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (79/40 : ℝ)) (σ := (61/40 : ℝ)) (r := (3/61 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_1_7_2 9
  have hsum_dec_1_7_2 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (61/40 : ℝ) ^ (i + 1))) * (t - (79/40 : ℝ)) ^ (i + 1)) = (((40/61 : ℝ) * (t - (79/40 : ℝ)) ^ 1) + ((800/3721 : ℝ) * (t - (79/40 : ℝ)) ^ 2) + ((64000/680943 : ℝ) * (t - (79/40 : ℝ)) ^ 3) + ((640000/13845841 : ℝ) * (t - (79/40 : ℝ)) ^ 4) + ((20480000/844596301 : ℝ) * (t - (79/40 : ℝ)) ^ 5) + ((2048000000/154561123083 : ℝ) * (t - (79/40 : ℝ)) ^ 6) + ((163840000000/21999199852147 : ℝ) * (t - (79/40 : ℝ)) ^ 7) + ((819200000000/191707312997281 : ℝ) * (t - (79/40 : ℝ)) ^ 8) + ((262144000000000/105247314835507269 : ℝ) * (t - (79/40 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_1_7_2] at hlg_dec_1_7_2
  have hlo_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).1
  have hup_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).2
  linarith [hlo_dec_1_7_2, hup_dec_1_7_2, hsig_lgB54.1, hsig_lgB54.2]

private theorem panel_bound_R3b :
    (15827128663575901/500000000000000000 : ℝ) ≤ ∫ t in (19/10 : ℝ)..(41/20 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (19/10 : ℝ) ≤ (41/20 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (19/10 : ℝ) (41/20 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_R3b ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (19/10 : ℝ)..(41/20 : ℝ), (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (19/10 : ℝ) (41/20 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (19/10 : ℝ) (41/20 : ℝ) :=
    sigma0_div_five_int (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (19/10 : ℝ) (41/20 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 10, ((![(1755507179318630813/1000000000000000000 : ℝ), (14520/7259 : ℝ), (-578400/52693081 : ℝ), (55319104000/382499074979 : ℝ), (92896356480000/2776560785272561 : ℝ), (557914558525440000/20155054740293520299 : ℝ), (1797925108283392000000/146305542359790663850441 : ℝ), (57426331749994168320000000/7434223523928043002232458533 : ℝ), (819200000000/191707312997281 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 10, ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (t - (79/40 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (19/10 : ℝ) (41/20 : ℝ), PA t ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_R3b_A ht
  have hBineq : ∀ t ∈ Set.Icc (19/10 : ℝ) (41/20 : ℝ), PB t ≤ ((log ((7/2 : ℝ) - t))) := by
    intro t ht
    simpa only [hPB] using pt_R3b_B ht
  have hpoint : ∀ t ∈ Set.Icc (19/10 : ℝ) (41/20 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (19/10 : ℝ) (41/20 : ℝ) := by
    have h := int_poly_shift_div (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (c := (79/40 : ℝ)) (by norm_num) (by norm_num) 9 ((![(1755507179318630813/1000000000000000000 : ℝ), (14520/7259 : ℝ), (-578400/52693081 : ℝ), (55319104000/382499074979 : ℝ), (92896356480000/2776560785272561 : ℝ), (557914558525440000/20155054740293520299 : ℝ), (1797925108283392000000/146305542359790663850441 : ℝ), (57426331749994168320000000/7434223523928043002232458533 : ℝ), (819200000000/191707312997281 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (19/10 : ℝ) (41/20 : ℝ) := by
    have h := int_poly_shift_sub (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (c := (79/40 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9 ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (19/10 : ℝ) (41/20 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t))) volume (19/10 : ℝ) (41/20 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (19/10 : ℝ)..(41/20 : ℝ), PA t / t) + ∫ t in (19/10 : ℝ)..(41/20 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (19/10 : ℝ)..(41/20 : ℝ), PA t / t) = (-995961109581686484580126696092708626846315603829119/248964711592826232101762803811637000000000000000000 : ℝ) * log ((41/20 : ℝ) / (19/10 : ℝ)) + (6349759823015026522569633967622956/14522941509581530205936163555678825 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (c := (79/40 : ℝ)) (by norm_num) (by norm_num) 9 ((![(1755507179318630813/1000000000000000000 : ℝ), (14520/7259 : ℝ), (-578400/52693081 : ℝ), (55319104000/382499074979 : ℝ), (92896356480000/2776560785272561 : ℝ), (557914558525440000/20155054740293520299 : ℝ), (1797925108283392000000/146305542359790663850441 : ℝ), (57426331749994168320000000/7434223523928043002232458533 : ℝ), (819200000000/191707312997281 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (m := (79/40 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (19/10 : ℝ)..(41/20 : ℝ), PB t / ((9/2 : ℝ) - t)) = (-6307323824307369516586370682920149607/184182800962137720750000000000000000 : ℝ) * log (((9/2 : ℝ) - (19/10 : ℝ)) / ((9/2 : ℝ) - (41/20 : ℝ))) + (88529382382258522412/42975986891165468175 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (c := (79/40 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9 ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (41/20 : ℝ)) ((9/2 : ℝ) - (19/10 : ℝ)),
        (∑ k : Fin 10, ((![(105498602514821971/250000000000000000 : ℝ), (-40/61 : ℝ), (-800/3721 : ℝ), (-64000/680943 : ℝ), (-640000/13845841 : ℝ), (-20480000/844596301 : ℝ), (-2048000000/154561123083 : ℝ), (-163840000000/21999199852147 : ℝ), (-819200000000/191707312997281 : ℝ), (-262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) k * (((9/2 : ℝ) - (79/40 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 10, ((![(-6307323824307369516586370682920149607/184182800962137720750000000000000000 : ℝ), (1081991126591526760/11694146092834141 : ℝ), (-1408146506834780800/11694146092834141 : ℝ), (3359206614466816000/35082438278502423 : ℝ), (-586881428791040000/11694146092834141 : ℝ), (208522460487680000/11694146092834141 : ℝ), (-150008307712000000/35082438278502423 : ℝ), (54472867840000000/81859022649838987 : ℝ), (-711884800000000/11694146092834141 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (41/20 : ℝ)) (b := (9/2 : ℝ) - (19/10 : ℝ)) (c := 0) (by norm_num) (by norm_num) 9 ((![(-6307323824307369516586370682920149607/184182800962137720750000000000000000 : ℝ), (1081991126591526760/11694146092834141 : ℝ), (-1408146506834780800/11694146092834141 : ℝ), (3359206614466816000/35082438278502423 : ℝ), (-586881428791040000/11694146092834141 : ℝ), (208522460487680000/11694146092834141 : ℝ), (-150008307712000000/35082438278502423 : ℝ), (54472867840000000/81859022649838987 : ℝ), (-711884800000000/11694146092834141 : ℝ), (262144000000000/105247314835507269 : ℝ)] : Fin 10 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (41/20 : ℝ)) (b := (9/2 : ℝ) - (19/10 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB56
  have hlrB0 := lgB57
  have hlrA : (37992953488961017/500000000000000000 : ℝ) ≤ log ((41/20 : ℝ) / (19/10 : ℝ)) ∧ log ((41/20 : ℝ) / (19/10 : ℝ)) ≤ (15197181395584407/200000000000000000 : ℝ) := by
    have he : log ((41/20 : ℝ) / (19/10 : ℝ)) = log (41/38 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (7427927558850093/125000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (19/10 : ℝ)) / ((9/2 : ℝ) - (41/20 : ℝ))) ∧ log (((9/2 : ℝ) - (19/10 : ℝ)) / ((9/2 : ℝ) - (41/20 : ℝ))) ≤ (11884684094160149/200000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (19/10 : ℝ)) / ((9/2 : ℝ) - (41/20 : ℝ))) = log (52/49 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-5045267215086802906783786821998982947049425529766484263042656315811/16597647439521748806784186920775800000000000000000000000000000000000 : ℝ) ≤ (-995961109581686484580126696092708626846315603829119/248964711592826232101762803811637000000000000000000 : ℝ) * log ((41/20 : ℝ) / (19/10 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (-74960551131463156663893509753200810184912230097411443/36836560192427544150000000000000000000000000000000000 : ℝ) ≤ (-6307323824307369516586370682920149607/184182800962137720750000000000000000 : ℝ) * log (((9/2 : ℝ) - (19/10 : ℝ)) / ((9/2 : ℝ) - (41/20 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (15827128663575901/500000000000000000 : ℝ) ≤ (1 / 5) * (((-5045267215086802906783786821998982947049425529766484263042656315811/16597647439521748806784186920775800000000000000000000000000000000000 : ℝ) + (6349759823015026522569633967622956/14522941509581530205936163555678825 : ℝ)) + ((-74960551131463156663893509753200810184912230097411443/36836560192427544150000000000000000000000000000000000 : ℝ) + (88529382382258522412/42975986891165468175 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

private theorem Xi2_eq_R3c {t : ℝ} (h1 : (41/20 : ℝ) < t) (h2 : t < (11/5 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) +
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
  have hn1 : ¬ ((5/2 : ℝ) ≤ t ∧ t ≤ (3 : ℝ)) := by intro hc; linarith [hc.1, h2]
  have hn2 : ¬ ((1573/1200 : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp3 : (89/54 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp4 : (71/46 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hp5 : (77/50 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  have hn6 : ¬ ((4387/3186 : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn7 : ¬ ((89/54 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hn8 : ¬ ((11/8 : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by intro hc; linarith [hc.2, h1]
  have hp9 : (1573/944 : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := ⟨by linarith, by linarith⟩
  unfold Xi2 alpha tableParams ind
  norm_num
  simp only [if_neg hn1, if_neg hn2, if_pos hp3, if_pos hp4, if_pos hp5, if_neg hn6, if_neg hn7, if_neg hn8, if_pos hp9]
  have ht0 : (0 : ℝ) < t := by linarith
  have ht11 : t < 11 / 5 := by linarith
  have hp_t1 : (0 : ℝ) < t + 1 := by linarith
  have hW3 : log ((t + 1) / ((143/100 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (143/100 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (143/100 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (143/100 : ℝ) ≠ 0) hd.ne']
    ring
  have hW4 : log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) = log (t + 1) - log (13/10 : ℝ) - log ((7/2 : ℝ) - t) := by
    have hd : (0 : ℝ) < ((7/2 : ℝ) - t) := by linarith
    have hprod : (0 : ℝ) < (13/10 : ℝ) * ((7/2 : ℝ) - t) := mul_pos (by norm_num) hd
    rw [Real.log_div hp_t1.ne' hprod.ne', Real.log_mul (by norm_num : (13/10 : ℝ) ≠ 0) hd.ne']
    ring
  have hW5 : log ((t + 1) ^ 2 / (5969/1250 : ℝ)) = (2 : ℝ) * log (t + 1) - log (5969/1250 : ℝ) := by
    have hnum : (0 : ℝ) < (t + 1) ^ 2 := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hW3, hW4, hW5]
  have htsp : (9/2 : ℝ) - t ≠ 0 := by linarith
  have h9 : (9 : ℝ) - t * 2 ≠ 0 := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne, htsp, h9]
  ring

private theorem pt_R3c_A {t : ℝ} (ht : t ∈ Set.Icc (41/20 : ℝ) (11/5 : ℝ)) :
    (∑ k : Fin 10, ((![(1027904417511308471/500000000000000000 : ℝ), (552/275 : ℝ), (4512/75625 : ℝ), (3575296/20796875 : ℝ), (340030464/5719140625 : ℝ), (341109276672/7863818359375 : ℝ), (10357063942144/432510009765625 : ℝ), (12963470238547968/832581768798828125 : ℝ), (2097152/214358881 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 10, ((![(1027904417511308471/500000000000000000 : ℝ), (552/275 : ℝ), (4512/75625 : ℝ), (3575296/20796875 : ℝ), (340030464/5719140625 : ℝ), (341109276672/7863818359375 : ℝ), (10357063942144/432510009765625 : ℝ), (12963470238547968/832581768798828125 : ℝ), (2097152/214358881 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) = ((1027904417511308471/500000000000000000 : ℝ) + ((552/275 : ℝ) * (t - (17/8 : ℝ)) ^ 1) + ((4512/75625 : ℝ) * (t - (17/8 : ℝ)) ^ 2) + ((3575296/20796875 : ℝ) * (t - (17/8 : ℝ)) ^ 3) + ((340030464/5719140625 : ℝ) * (t - (17/8 : ℝ)) ^ 4) + ((341109276672/7863818359375 : ℝ) * (t - (17/8 : ℝ)) ^ 5) + ((10357063942144/432510009765625 : ℝ) * (t - (17/8 : ℝ)) ^ 6) + ((12963470238547968/832581768798828125 : ℝ) * (t - (17/8 : ℝ)) ^ 7) + ((2097152/214358881 : ℝ) * (t - (17/8 : ℝ)) ^ 8) + ((134217728/21221529219 : ℝ) * (t - (17/8 : ℝ)) ^ 9)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hc_lgB27 := lgB27
  have hc_lgB42 := lgB42
  have hc_lgB20 := lgB20
  have hsig_lgB58 := lgB58
  have hx_dec_m1_7_2 : |((17/8 : ℝ) - t) / (11/8 : ℝ)| ≤ (3/55 : ℝ) := by
    have h1 : |t - (17/8 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(17/8 : ℝ) - t| = |t - (17/8 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (11/8 : ℝ))]
    have h2 : |t - (17/8 : ℝ)| / (11/8 : ℝ) ≤ (3/40 : ℝ) / (11/8 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (11/8 : ℝ) = (3/55 : ℝ) := by norm_num
    linarith
  have hlg_dec_m1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (17/8 : ℝ)) (σ := (11/8 : ℝ)) (r := (3/55 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_m1_7_2 9
  have hsum_dec_m1_7_2 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (11/8 : ℝ) ^ (i + 1))) * (t - (17/8 : ℝ)) ^ (i + 1)) = (((8/11 : ℝ) * (t - (17/8 : ℝ)) ^ 1) + ((32/121 : ℝ) * (t - (17/8 : ℝ)) ^ 2) + ((512/3993 : ℝ) * (t - (17/8 : ℝ)) ^ 3) + ((1024/14641 : ℝ) * (t - (17/8 : ℝ)) ^ 4) + ((32768/805255 : ℝ) * (t - (17/8 : ℝ)) ^ 5) + ((131072/5314683 : ℝ) * (t - (17/8 : ℝ)) ^ 6) + ((2097152/136410197 : ℝ) * (t - (17/8 : ℝ)) ^ 7) + ((2097152/214358881 : ℝ) * (t - (17/8 : ℝ)) ^ 8) + ((134217728/21221529219 : ℝ) * (t - (17/8 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_m1_7_2] at hlg_dec_m1_7_2
  have hlo_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).1
  have hup_dec_m1_7_2 := (abs_le.mp hlg_dec_m1_7_2).2
  have hsig_lgB59 := lgB59
  have hx_inc_4 : |(t - (17/8 : ℝ)) / (25/8 : ℝ)| ≤ (3/125 : ℝ) := by
    have h1 : |t - (17/8 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (25/8 : ℝ))]
    have h2 : |t - (17/8 : ℝ)| / (25/8 : ℝ) ≤ (3/40 : ℝ) / (25/8 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (25/8 : ℝ) = (3/125 : ℝ) := by norm_num
    linarith
  have hlg_inc_4 := log_inc_series_poly (γ := (1 : ℝ)) (c := (17/8 : ℝ)) (σ := (25/8 : ℝ)) (r := (3/125 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_inc_4 7
  have hsum_inc_4 : (∑ i ∈ Finset.range 7, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1) * (1 / (25/8 : ℝ) ^ (i + 1))) * (t - (17/8 : ℝ)) ^ (i + 1)) = (((8/25 : ℝ) * (t - (17/8 : ℝ)) ^ 1) + ((-32/625 : ℝ) * (t - (17/8 : ℝ)) ^ 2) + ((512/46875 : ℝ) * (t - (17/8 : ℝ)) ^ 3) + ((-1024/390625 : ℝ) * (t - (17/8 : ℝ)) ^ 4) + ((32768/48828125 : ℝ) * (t - (17/8 : ℝ)) ^ 5) + ((-131072/732421875 : ℝ) * (t - (17/8 : ℝ)) ^ 6) + ((2097152/42724609375 : ℝ) * (t - (17/8 : ℝ)) ^ 7)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_inc_4] at hlg_inc_4
  have hlo_inc_4 := (abs_le.mp hlg_inc_4).1
  have hup_inc_4 := (abs_le.mp hlg_inc_4).2
  linarith [hc_lgB27.1, hc_lgB27.2, hc_lgB42.1, hc_lgB42.2, hc_lgB20.1, hc_lgB20.2, hlo_dec_m1_7_2, hup_dec_m1_7_2, hsig_lgB58.1, hsig_lgB58.2, hlo_inc_4, hup_inc_4, hsig_lgB59.1, hsig_lgB59.2]

private theorem pt_R3c_B {t : ℝ} (ht : t ∈ Set.Icc (41/20 : ℝ) (11/5 : ℝ)) :
    (∑ k : Fin 10, ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) ≤ ((log ((7/2 : ℝ) - t))) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hPexp : (∑ k : Fin 10, ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) = ((318453731118288041/1000000000000000000 : ℝ) + ((-8/11 : ℝ) * (t - (17/8 : ℝ)) ^ 1) + ((-32/121 : ℝ) * (t - (17/8 : ℝ)) ^ 2) + ((-512/3993 : ℝ) * (t - (17/8 : ℝ)) ^ 3) + ((-1024/14641 : ℝ) * (t - (17/8 : ℝ)) ^ 4) + ((-32768/805255 : ℝ) * (t - (17/8 : ℝ)) ^ 5) + ((-131072/5314683 : ℝ) * (t - (17/8 : ℝ)) ^ 6) + ((-2097152/136410197 : ℝ) * (t - (17/8 : ℝ)) ^ 7) + ((-2097152/214358881 : ℝ) * (t - (17/8 : ℝ)) ^ 8) + ((-134217728/21221529219 : ℝ) * (t - (17/8 : ℝ)) ^ 9)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
    try ring
  rw [hPexp]
  have hsig_lgB58 := lgB58
  have hx_dec_1_7_2 : |((17/8 : ℝ) - t) / (11/8 : ℝ)| ≤ (3/55 : ℝ) := by
    have h1 : |t - (17/8 : ℝ)| ≤ (3/40 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1' : |(17/8 : ℝ) - t| = |t - (17/8 : ℝ)| := abs_sub_comm _ _
    rw [abs_div, h1', abs_of_pos (by norm_num : (0 : ℝ) < (11/8 : ℝ))]
    have h2 : |t - (17/8 : ℝ)| / (11/8 : ℝ) ≤ (3/40 : ℝ) / (11/8 : ℝ) := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/40 : ℝ)) / (11/8 : ℝ) = (3/55 : ℝ) := by norm_num
    linarith
  have hlg_dec_1_7_2 := log_dec_series_poly (A := (7/2 : ℝ)) (c := (17/8 : ℝ)) (σ := (11/8 : ℝ)) (r := (3/55 : ℝ)) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_dec_1_7_2 9
  have hsum_dec_1_7_2 : (∑ i ∈ Finset.range 9, (1 / ((i : ℝ) + 1) * (1 / (11/8 : ℝ) ^ (i + 1))) * (t - (17/8 : ℝ)) ^ (i + 1)) = (((8/11 : ℝ) * (t - (17/8 : ℝ)) ^ 1) + ((32/121 : ℝ) * (t - (17/8 : ℝ)) ^ 2) + ((512/3993 : ℝ) * (t - (17/8 : ℝ)) ^ 3) + ((1024/14641 : ℝ) * (t - (17/8 : ℝ)) ^ 4) + ((32768/805255 : ℝ) * (t - (17/8 : ℝ)) ^ 5) + ((131072/5314683 : ℝ) * (t - (17/8 : ℝ)) ^ 6) + ((2097152/136410197 : ℝ) * (t - (17/8 : ℝ)) ^ 7) + ((2097152/214358881 : ℝ) * (t - (17/8 : ℝ)) ^ 8) + ((134217728/21221529219 : ℝ) * (t - (17/8 : ℝ)) ^ 9)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    try ring
  rw [hsum_dec_1_7_2] at hlg_dec_1_7_2
  have hlo_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).1
  have hup_dec_1_7_2 := (abs_le.mp hlg_dec_1_7_2).2
  linarith [hlo_dec_1_7_2, hup_dec_1_7_2, hsig_lgB58.1, hsig_lgB58.2]

private theorem panel_bound_R3c :
    (2063886043363629/62500000000000000 : ℝ) ≤ ∫ t in (41/20 : ℝ)..(11/5 : ℝ),
      (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
  have hrt : (41/20 : ℝ) ≤ (11/5 : ℝ) := by norm_num
  have hpt : ∀ t ∈ Set.uIoo (41/20 : ℝ) (11/5 : ℝ),
      Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)) =
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    rw [Set.uIoo_of_le hrt] at ht
    rw [Xi2_eq_R3c ht.1 ht.2]
    ring
  have hIntEq : (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) =
      ∫ t in (41/20 : ℝ)..(11/5 : ℝ), (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    exact hpt t ht
  have hXi_int : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (41/20 : ℝ) (11/5 : ℝ) := by
    have h := leaf_integrable
    exact h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hS_int : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (41/20 : ℝ) (11/5 : ℝ) :=
    sigma0_div_five_int (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hDiffInt : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (41/20 : ℝ) (11/5 : ℝ) :=
    hXi_int.sub (hS_int.const_mul _)
  set PA : ℝ → ℝ := fun t => (∑ k : Fin 10, ((![(1027904417511308471/500000000000000000 : ℝ), (552/275 : ℝ), (4512/75625 : ℝ), (3575296/20796875 : ℝ), (340030464/5719140625 : ℝ), (341109276672/7863818359375 : ℝ), (10357063942144/432510009765625 : ℝ), (12963470238547968/832581768798828125 : ℝ), (2097152/214358881 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) with hPA
  set PB : ℝ → ℝ := fun t => (∑ k : Fin 10, ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (t - (17/8 : ℝ)) ^ (k : ℕ)) with hPB
  have hAineq : ∀ t ∈ Set.Icc (41/20 : ℝ) (11/5 : ℝ), PA t ≤ ((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1)))) := by
    intro t ht
    simpa only [hPA] using pt_R3c_A ht
  have hBineq : ∀ t ∈ Set.Icc (41/20 : ℝ) (11/5 : ℝ), PB t ≤ ((log ((7/2 : ℝ) - t))) := by
    intro t ht
    simpa only [hPB] using pt_R3c_B ht
  have hpoint : ∀ t ∈ Set.Icc (41/20 : ℝ) (11/5 : ℝ),
      (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t)) ≤
        (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := by linarith [ht.1]
    have htsp : (0 : ℝ) < (9/2 : ℝ) - t := by linarith [ht.2]
    have hA1 := hAineq t ht
    have hB1 := hBineq t ht
    have hdivA : PA t / t ≤ (((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t := div_le_div_of_nonneg_right hA1 ht1.le
    have hdivB : PB t / ((9/2 : ℝ) - t) ≤ (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t) := div_le_div_of_nonneg_right hB1 htsp.le
    exact mul_le_mul_of_nonneg_left (add_le_add hdivA hdivB) (by norm_num)
  have hPAint : IntervalIntegrable (fun t : ℝ => PA t / t) volume (41/20 : ℝ) (11/5 : ℝ) := by
    have h := int_poly_shift_div (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (c := (17/8 : ℝ)) (by norm_num) (by norm_num) 9 ((![(1027904417511308471/500000000000000000 : ℝ), (552/275 : ℝ), (4512/75625 : ℝ), (3575296/20796875 : ℝ), (340030464/5719140625 : ℝ), (341109276672/7863818359375 : ℝ), (10357063942144/432510009765625 : ℝ), (12963470238547968/832581768798828125 : ℝ), (2097152/214358881 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ))
    simpa only [hPA] using h
  have hPBint : IntervalIntegrable (fun t : ℝ => PB t / ((9/2 : ℝ) - t)) volume (41/20 : ℝ) (11/5 : ℝ) := by
    have h := int_poly_shift_sub (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (c := (17/8 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9 ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ))
    simpa only [hPB] using h
  have hH_int : IntervalIntegrable (fun t : ℝ => (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) volume (41/20 : ℝ) (11/5 : ℝ) :=
    (hPAint.add hPBint).const_mul (1 / 5)
  have hOrigInt : IntervalIntegrable (fun t : ℝ => (1 / 5) * ((((-(log (13/10 : ℝ))) + (-(log (143/100 : ℝ))) + (-(log (5969/1250 : ℝ))) + (-(log ((7/2 : ℝ) - t))) + ((4 : ℝ) * (log (t + 1))))) / t + (((log ((7/2 : ℝ) - t)))) / ((9/2 : ℝ) - t))) volume (41/20 : ℝ) (11/5 : ℝ) :=
    hDiffInt.congr_uIoo (fun t ht => hpt t ht)
  have hmono := intervalIntegral.integral_mono_on hrt hH_int hOrigInt hpoint
  have hSurrEq : (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (1 / 5) * (PA t / t + PB t / ((9/2 : ℝ) - t))) =
      (1 / 5) * ((∫ t in (41/20 : ℝ)..(11/5 : ℝ), PA t / t) + ∫ t in (41/20 : ℝ)..(11/5 : ℝ), PB t / ((9/2 : ℝ) - t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPAint hPBint]
  have hPAval : (∫ t in (41/20 : ℝ)..(11/5 : ℝ), PA t / t) = (-491628464203995785048175160957/74275352266500000000000000000 : ℝ) * log ((11/5 : ℝ) / (41/20 : ℝ)) + (101230430530528042548764588/165280490196704864501953125 : ℝ) := by
    simp only [hPA]
    rw [integral_poly_shift_div (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (c := (17/8 : ℝ)) (by norm_num) (by norm_num) 9 ((![(1027904417511308471/500000000000000000 : ℝ), (552/275 : ℝ), (4512/75625 : ℝ), (3575296/20796875 : ℝ), (340030464/5719140625 : ℝ), (341109276672/7863818359375 : ℝ), (10357063942144/432510009765625 : ℝ), (12963470238547968/832581768798828125 : ℝ), (2097152/214358881 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (m := (17/8 : ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hPBval : (∫ t in (41/20 : ℝ)..(11/5 : ℝ), PB t / ((9/2 : ℝ) - t)) = (-6834332841786490765548621610147/148550704533000000000000000000 : ℝ) * log (((9/2 : ℝ) - (41/20 : ℝ)) / ((9/2 : ℝ) - (11/5 : ℝ))) + (1981348013246873492/676988887845703125 : ℝ) := by
    simp only [hPB]
    rw [integral_poly_shift_sub (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (c := (17/8 : ℝ)) (sp := (9/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9 ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ))]
    have hqfun : ∀ u ∈ Set.uIcc ((9/2 : ℝ) - (11/5 : ℝ)) ((9/2 : ℝ) - (41/20 : ℝ)),
        (∑ k : Fin 10, ((![(318453731118288041/1000000000000000000 : ℝ), (-8/11 : ℝ), (-32/121 : ℝ), (-512/3993 : ℝ), (-1024/14641 : ℝ), (-32768/805255 : ℝ), (-131072/5314683 : ℝ), (-2097152/136410197 : ℝ), (-2097152/214358881 : ℝ), (-134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) k * (((9/2 : ℝ) - (17/8 : ℝ)) - u) ^ (k : ℕ)) / u =
          (∑ j : Fin 10, ((![(-6834332841786490765548621610147/148550704533000000000000000000 : ℝ), (320329750088/2357947691 : ℝ), (-451243394432/2357947691 : ℝ), (1156993697792/7073843073 : ℝ), (-216588888064/2357947691 : ℝ), (411549237248/11789738455 : ℝ), (-63257968640/7073843073 : ℝ), (24519901184/16505633837 : ℝ), (-341835776/2357947691 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ)) j * (u - 0) ^ (j : ℕ)) / u := by
      intro u hu
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero]
      ring
    rw [intervalIntegral.integral_congr hqfun]
    rw [integral_poly_shift_div (a := (9/2 : ℝ) - (11/5 : ℝ)) (b := (9/2 : ℝ) - (41/20 : ℝ)) (c := 0) (by norm_num) (by norm_num) 9 ((![(-6834332841786490765548621610147/148550704533000000000000000000 : ℝ), (320329750088/2357947691 : ℝ), (-451243394432/2357947691 : ℝ), (1156993697792/7073843073 : ℝ), (-216588888064/2357947691 : ℝ), (411549237248/11789738455 : ℝ), (-63257968640/7073843073 : ℝ), (24519901184/16505633837 : ℝ), (-341835776/2357947691 : ℝ), (134217728/21221529219 : ℝ)] : Fin 10 → ℝ))]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ]
    simp only [integral_pow_sub_div (a := (9/2 : ℝ) - (11/5 : ℝ)) (b := (9/2 : ℝ) - (41/20 : ℝ)) (m := 0) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    try ring
  have hlrA0 := lgB60
  have hlrB0 := lgB61
  have hlrA : (70617567213953359/1000000000000000000 : ℝ) ≤ log ((11/5 : ℝ) / (41/20 : ℝ)) ∧ log ((11/5 : ℝ) / (41/20 : ℝ)) ≤ (882719590174417/12500000000000000 : ℝ) := by
    have he : log ((11/5 : ℝ) / (41/20 : ℝ)) = log (44/41 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrA0.1; exact hlrA0.2]
  have hlrB : (63178901621531609/1000000000000000000 : ℝ) ≤ log (((9/2 : ℝ) - (41/20 : ℝ)) / ((9/2 : ℝ) - (11/5 : ℝ))) ∧ log (((9/2 : ℝ) - (41/20 : ℝ)) / ((9/2 : ℝ) - (11/5 : ℝ))) ≤ (6317890162153161/100000000000000000 : ℝ) := by
    have he : log (((9/2 : ℝ) - (41/20 : ℝ)) / ((9/2 : ℝ) - (11/5 : ℝ))) = log (49/46 : ℝ) := by congr 1; norm_num
    constructor <;> rw [he] <;> [exact hlrB0.1; exact hlrB0.2]
  have hbA : (-433970076440229197580521641168894614678637069/928441903331250000000000000000000000000000000 : ℝ) ≤ (-491628464203995785048175160957/74275352266500000000000000000 : ℝ) * log ((11/5 : ℝ) / (41/20 : ℝ)) := by linarith [hlrA.1, hlrA.2]
  have hbB : (-14392854742001041921514781905183507702748574889/4951690151100000000000000000000000000000000000 : ℝ) ≤ (-6834332841786490765548621610147/148550704533000000000000000000 : ℝ) * log (((9/2 : ℝ) - (41/20 : ℝ)) / ((9/2 : ℝ) - (11/5 : ℝ))) := by linarith [hlrB.1, hlrB.2]
  have hnum : (2063886043363629/62500000000000000 : ℝ) ≤ (1 / 5) * (((-433970076440229197580521641168894614678637069/928441903331250000000000000000000000000000000 : ℝ) + (101230430530528042548764588/165280490196704864501953125 : ℝ)) + ((-14392854742001041921514781905183507702748574889/4951690151100000000000000000000000000000000000 : ℝ) + (1981348013246873492/676988887845703125 : ℝ))) := by norm_num
  rw [hIntEq]
  rw [hSurrEq, hPAval, hPBval] at hmono
  linarith [hmono, hbA, hbB, hnum]

theorem leaf_left :
    (20524389491/1000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 1 t := by
  have hX : ∀ t : ℝ, tableKernel 1 t = Xi2 (tableParams ⟨1, by norm_num⟩) t := by
    intro t
    simp only [Wu04Table.tableKernel]
    norm_num
  simp only [hX]
  have hm : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1 : ℝ) (8/5 : ℝ) := by
    have h := leaf_integrable
    have h2 : IntervalIntegrable (fun t : ℝ => tableKernel 1 t) volume (1 : ℝ) (8/5 : ℝ) :=
      h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
    exact h2.congr_uIoo (fun t _ => hX t)
  have hI0 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1 : ℝ) (1573/1200 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI0 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1 : ℝ) (1573/1200 : ℝ) :=
    (sigma0_div_five_int (a := (1 : ℝ)) (b := (1573/1200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI1 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI1 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
    (sigma0_div_five_int (a := (1573/1200 : ℝ)) (b := (11/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI2 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI2 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
    (sigma0_div_five_int (a := (11/8 : ℝ)) (b := (4387/3186 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI3 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI3 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
    (sigma0_div_five_int (a := (4387/3186 : ℝ)) (b := (77/50 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI4 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (77/50 : ℝ) (71/46 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI4 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (77/50 : ℝ) (71/46 : ℝ) :=
    (sigma0_div_five_int (a := (77/50 : ℝ)) (b := (71/46 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI5 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (71/46 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI5 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (71/46 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR1 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/1200 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR1 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/1200 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (1573/1200 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR2 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (11/8 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR2 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (11/8 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (11/8 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR3 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (4387/3186 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR3 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (4387/3186 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (4387/3186 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR4 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (77/50 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR4 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (77/50 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (77/50 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR5 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (71/46 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR5 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (71/46 : ℝ) (8/5 : ℝ) :=
    (sigma0_div_five_int (a := (71/46 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have x0 : (∫ t in (1 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/1200 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI0 hR1).symm
  have s0 : (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/1200 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI0 gR1).symm
  have x1 : (∫ t in (1573/1200 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (11/8 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hR2).symm
  have s1 : (∫ t in (1573/1200 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (11/8 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI1 gR2).symm
  have x2 : (∫ t in (11/8 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (4387/3186 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI2 hR3).symm
  have s2 : (∫ t in (11/8 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (4387/3186 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI2 gR3).symm
  have x3 : (∫ t in (4387/3186 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (77/50 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI3 hR4).symm
  have s3 : (∫ t in (4387/3186 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (77/50 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI3 gR4).symm
  have x4 : (∫ t in (77/50 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI4 hR5).symm
  have s4 : (∫ t in (77/50 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI4 gR5).symm
  have hEq0 : (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (1 : ℝ) (1573/1200 : ℝ) :=
      (gI0).const_mul _
    have hsub := intervalIntegral.integral_sub hI0 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq1 : (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (1573/1200 : ℝ) (11/8 : ℝ) :=
      (gI1).const_mul _
    have hsub := intervalIntegral.integral_sub hI1 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq2 : (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (11/8 : ℝ) (4387/3186 : ℝ) :=
      (gI2).const_mul _
    have hsub := intervalIntegral.integral_sub hI2 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq3 : (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (4387/3186 : ℝ) (77/50 : ℝ) :=
      (gI3).const_mul _
    have hsub := intervalIntegral.integral_sub hI3 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq4 : (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (77/50 : ℝ) (71/46 : ℝ) :=
      (gI4).const_mul _
    have hsub := intervalIntegral.integral_sub hI4 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq5 : (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (71/46 : ℝ) (8/5 : ℝ) :=
      (gI5).const_mul _
    have hsub := intervalIntegral.integral_sub hI5 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hsumXi : (∫ t in (1 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) := by
    linarith [x0, x1, x2, x3, x4]
  have hsumS : (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) =
      (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) := by
    linarith [s0, s1, s2, s3, s4]
  have htotal : (∫ t in (1 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
    rw [hsumXi]
    calc
      ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t)) = (log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(1573/1200 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
        rw [hEq0, hEq1, hEq2, hEq3, hEq4, hEq5]
        ring_nf
      _ = log (2560000000/77674597 : ℝ) * ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t))) + ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by ring_nf
      _ = log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
        rw [hsumS]
  have hSint_eq : (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) =
      (2 / 5) * ∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact sigma0_div_five_eq t
  have hSbound : (2 / 5) * (0.0021039266 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t) := by
    rw [hSint_eq]
    have h := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left.leaf_sigma_left
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hC0 := lgB62
  have hC0pos : (0 : ℝ) < log (2560000000/77674597 : ℝ) := by linarith [hC0.1, show (0 : ℝ) < (1747617135246237541/500000000000000000 : ℝ) from by norm_num]
  have hSlow : (0 : ℝ) ≤ (2 / 5) * (0.0021039266 : ℝ) := by norm_num
  have hprod : (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (0.0021039266 : ℝ)) ≤ log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    mul_le_mul hC0.1 hSbound hSlow hC0pos.le
  have hp_L1 := panel_bound_L1
  have hp_L2 := panel_bound_L2
  have hp_L3 := panel_bound_L3
  have hp_L4 := panel_bound_L4
  have hp_L5 := panel_bound_L5
  have hp_L6 := panel_bound_L6
  have hnum : ((20524389491/1000000000000 : ℝ) : ℝ) ≤ (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (0.0021039266 : ℝ)) + ((0 : ℝ) + (191175582498141/500000000000000000 : ℝ) + (23713059572829/1000000000000000000 : ℝ) + (9723873101609249/1000000000000000000 : ℝ) + (186545485602369/500000000000000000 : ℝ) + (3539950854713549/500000000000000000 : ℝ)) := by norm_num
  have hsumR : ((0 : ℝ) + (191175582498141/500000000000000000 : ℝ) + (23713059572829/1000000000000000000 : ℝ) + (9723873101609249/1000000000000000000 : ℝ) + (186545485602369/500000000000000000 : ℝ) + (3539950854713549/500000000000000000 : ℝ)) ≤ ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
    linarith [hp_L1, hp_L2, hp_L3, hp_L4, hp_L5, hp_L6]
  have hcomb : (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (0.0021039266 : ℝ)) + ((0 : ℝ) + (191175582498141/500000000000000000 : ℝ) + (23713059572829/1000000000000000000 : ℝ) + (9723873101609249/1000000000000000000 : ℝ) + (186545485602369/500000000000000000 : ℝ) + (3539950854713549/500000000000000000 : ℝ)) ≤
      log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) :=
    add_le_add hprod hsumR
  calc
    ((20524389491/1000000000000 : ℝ) : ℝ) ≤ (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (0.0021039266 : ℝ)) + ((0 : ℝ) + (191175582498141/500000000000000000 : ℝ) + (23713059572829/1000000000000000000 : ℝ) + (9723873101609249/1000000000000000000 : ℝ) + (186545485602369/500000000000000000 : ℝ) + (3539950854713549/500000000000000000 : ℝ)) := hnum
    _ ≤ log (2560000000/77674597 : ℝ) * (∫ t in (1 : ℝ)..(8/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (1 : ℝ)..(1573/1200 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/1200 : ℝ)..(11/8 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (11/8 : ℝ)..(4387/3186 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (4387/3186 : ℝ)..(77/50 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (77/50 : ℝ)..(71/46 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (71/46 : ℝ)..(8/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := hcomb
    _ = ∫ t in (1 : ℝ)..(8/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t := by rw [htotal]

theorem leaf_right :
    (133214210511/1000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 1 t := by
  have hX : ∀ t : ℝ, tableKernel 1 t = Xi2 (tableParams ⟨1, by norm_num⟩) t := by
    intro t
    simp only [Wu04Table.tableKernel]
    norm_num
  simp only [hX]
  have hm : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (8/5 : ℝ) (11/5 : ℝ) := by
    have h := leaf_integrable
    have h2 : IntervalIntegrable (fun t : ℝ => tableKernel 1 t) volume (8/5 : ℝ) (11/5 : ℝ) :=
      h.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
    exact h2.congr_uIoo (fun t _ => hX t)
  have hI0 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (8/5 : ℝ) (89/54 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI0 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (8/5 : ℝ) (89/54 : ℝ) :=
    (sigma0_div_five_int (a := (8/5 : ℝ)) (b := (89/54 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI1 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI1 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (89/54 : ℝ) (1573/944 : ℝ) :=
    (sigma0_div_five_int (a := (89/54 : ℝ)) (b := (1573/944 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI2 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI2 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/944 : ℝ) (19/10 : ℝ) :=
    (sigma0_div_five_int (a := (1573/944 : ℝ)) (b := (19/10 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI3 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (19/10 : ℝ) (41/20 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI3 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (19/10 : ℝ) (41/20 : ℝ) :=
    (sigma0_div_five_int (a := (19/10 : ℝ)) (b := (41/20 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI4 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (41/20 : ℝ) (11/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI4 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (41/20 : ℝ) (11/5 : ℝ) :=
    (sigma0_div_five_int (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR1 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (89/54 : ℝ) (11/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR1 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (89/54 : ℝ) (11/5 : ℝ) :=
    (sigma0_div_five_int (a := (89/54 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR2 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (1573/944 : ℝ) (11/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR2 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (1573/944 : ℝ) (11/5 : ℝ) :=
    (sigma0_div_five_int (a := (1573/944 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR3 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (19/10 : ℝ) (11/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR3 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (19/10 : ℝ) (11/5 : ℝ) :=
    (sigma0_div_five_int (a := (19/10 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR4 : IntervalIntegrable (fun t : ℝ => Xi2 (tableParams ⟨1, by norm_num⟩) t) volume (41/20 : ℝ) (11/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR4 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5 * t)) volume (41/20 : ℝ) (11/5 : ℝ) :=
    (sigma0_div_five_int (a := (41/20 : ℝ)) (b := (11/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have x0 : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (89/54 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI0 hR1).symm
  have s0 : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (89/54 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI0 gR1).symm
  have x1 : (∫ t in (89/54 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/944 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hR2).symm
  have s1 : (∫ t in (89/54 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/944 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI1 gR2).symm
  have x2 : (∫ t in (1573/944 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (19/10 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI2 hR3).symm
  have s2 : (∫ t in (1573/944 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (19/10 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI2 gR3).symm
  have x3 : (∫ t in (19/10 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) = (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI3 hR4).symm
  have s3 : (∫ t in (19/10 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) = (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI3 gR4).symm
  have hEq0 : (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (8/5 : ℝ) (89/54 : ℝ) :=
      (gI0).const_mul _
    have hsub := intervalIntegral.integral_sub hI0 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq1 : (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (89/54 : ℝ) (1573/944 : ℝ) :=
      (gI1).const_mul _
    have hsub := intervalIntegral.integral_sub hI1 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq2 : (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (1573/944 : ℝ) (19/10 : ℝ) :=
      (gI2).const_mul _
    have hsub := intervalIntegral.integral_sub hI2 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq3 : (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (19/10 : ℝ) (41/20 : ℝ) :=
      (gI3).const_mul _
    have hsub := intervalIntegral.integral_sub hI3 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hEq4 : (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))) volume (41/20 : ℝ) (11/5 : ℝ) :=
      (gI4).const_mul _
    have hsub := intervalIntegral.integral_sub hI4 hi1
    rw [intervalIntegral.integral_const_mul] at hsub
    linarith
  have hsumXi : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) := by
    linarith [x0, x1, x2, x3]
  have hsumS : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) =
      (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) := by
    linarith [s0, s1, s2, s3]
  have htotal : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) =
      log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) +
      ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
    rw [hsumXi]
    calc
      ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t)) = (log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(89/54 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + log (2560000000/77674597 : ℝ) * (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
        rw [hEq0, hEq1, hEq2, hEq3, hEq4]
        ring_nf
      _ = log (2560000000/77674597 : ℝ) * ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t))) + ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by ring_nf
      _ = log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
        rw [hsumS]
  have hSint_eq : (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) =
      (2 / 5) * ∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact sigma0_div_five_eq t
  have hSbound : (2 / 5) * (909201015164161089/100000000000000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t) := by
    rw [hSint_eq]
    have h := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right.r5_I_sigma_right
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hC0 := lgB62
  have hC0pos : (0 : ℝ) < log (2560000000/77674597 : ℝ) := by linarith [hC0.1, show (0 : ℝ) < (1747617135246237541/500000000000000000 : ℝ) from by norm_num]
  have hSlow : (0 : ℝ) ≤ (2 / 5) * (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  have hprod : (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (909201015164161089/100000000000000000000 : ℝ)) ≤ log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) :=
    mul_le_mul hC0.1 hSbound hSlow hC0pos.le
  have hp_R1 := panel_bound_R1
  have hp_R2 := panel_bound_R2
  have hp_R3a := panel_bound_R3a
  have hp_R3b := panel_bound_R3b
  have hp_R3c := panel_bound_R3c
  have hnum : ((133214210511/1000000000000 : ℝ) : ℝ) ≤ (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (909201015164161089/100000000000000000000 : ℝ)) + ((7549734149704183/1000000000000000000 : ℝ) + (3179375494359387/1000000000000000000 : ℝ) + (22548606054472613/500000000000000000 : ℝ) + (15827128663575901/500000000000000000 : ℝ) + (2063886043363629/62500000000000000 : ℝ)) := by norm_num
  have hsumR : ((7549734149704183/1000000000000000000 : ℝ) + (3179375494359387/1000000000000000000 : ℝ) + (22548606054472613/500000000000000000 : ℝ) + (15827128663575901/500000000000000000 : ℝ) + (2063886043363629/62500000000000000 : ℝ)) ≤ ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := by
    linarith [hp_R1, hp_R2, hp_R3a, hp_R3b, hp_R3c]
  have hcomb : (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (909201015164161089/100000000000000000000 : ℝ)) + ((7549734149704183/1000000000000000000 : ℝ) + (3179375494359387/1000000000000000000 : ℝ) + (22548606054472613/500000000000000000 : ℝ) + (15827128663575901/500000000000000000 : ℝ) + (2063886043363629/62500000000000000 : ℝ)) ≤
      log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) :=
    add_le_add hprod hsumR
  calc
    ((133214210511/1000000000000 : ℝ) : ℝ) ≤ (1747617135246237541/500000000000000000 : ℝ) * ((2 / 5) * (909201015164161089/100000000000000000000 : ℝ)) + ((7549734149704183/1000000000000000000 : ℝ) + (3179375494359387/1000000000000000000 : ℝ) + (22548606054472613/500000000000000000 : ℝ) + (15827128663575901/500000000000000000 : ℝ) + (2063886043363629/62500000000000000 : ℝ)) := hnum
    _ ≤ log (2560000000/77674597 : ℝ) * (∫ t in (8/5 : ℝ)..(11/5 : ℝ), Wu04Integral.sigma0 t / (5 * t)) + ((∫ t in (8/5 : ℝ)..(89/54 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (89/54 : ℝ)..(1573/944 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (1573/944 : ℝ)..(19/10 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (19/10 : ℝ)..(41/20 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t)))) + (∫ t in (41/20 : ℝ)..(11/5 : ℝ), (Xi2 (tableParams ⟨1, by norm_num⟩) t - log (2560000000/77674597 : ℝ) * (Wu04Integral.sigma0 t / (5 * t))))) := hcomb
    _ = ∫ t in (8/5 : ℝ)..(11/5 : ℝ), Xi2 (tableParams ⟨1, by norm_num⟩) t := by rw [htotal]

/-- `Burst9Matrix.entry_1_0` from the three leaves: additivity of the integral at `8/5`. -/
theorem entry_1_0_of_leaves : (candidateMatrixQ 1 0 : ℝ) ≤ integralMatrix 1 0 := by
  have hc : (candidateMatrixQ 1 0 : ℝ) = (768693/5000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 1 0 = ∫ t in (1 : ℝ)..(11/5 : ℝ), tableKernel 1 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 1) volume (1 : ℝ) (8/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 1) volume (8/5 : ℝ) (11/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (768693/5000000 : ℝ) ≤ (20524389491/1000000000000 : ℝ) + (133214210511/1000000000000 : ℝ) := by norm_num
  linarith


end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_0
