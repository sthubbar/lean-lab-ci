import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit2
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right

/-!
# Feed 1122 split of `Burst9Matrix.entry_3_0`: toolkit

Work in progress file (results/).  `p2_kit2` transitively provides `p2_kit`; both are sorry free
and import only `Table1Algebra`, so no cycle arises.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_3_0

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit2

/-- Pointwise alternating-series bound with an absolute remainder, for `log (t + γ)` expanded
around a rational centre `c` (so `σ = c + γ` is the value of the argument at the centre).  Both
the increasing and the decreasing case are covered: the only hypothesis on the sign is that `σ` is
positive and `|(t - c)/σ| ≤ r`. -/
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

/-- The integral form of the alternating-series bound: `∫ log (t + γ)/t` against its series
expansion around a rational centre `c`, with the absolute remainder integrated against `1/t`. -/
private theorem integral_log_shift_abs {a b γ c σ r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσ : σ = c + γ) (hσ0 : 0 < σ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxr : ∀ t ∈ Set.Icc a b, |(t - c) / σ| ≤ r) (n : ℕ) :
    |(∫ t in a..b, log (t + γ) / t) -
      (log σ * log (b / a) +
        ∑ i ∈ Finset.range n, (-1) ^ i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
          (∫ t in a..b, (t - c) ^ (i + 1) / t))| ≤
      r ^ (n + 1) / (1 - r) * log (b / a) := by
  set E : ℝ := r ^ (n + 1) / (1 - r) with hEdef
  set S : ℝ → ℝ := fun t => log σ +
    ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1) with hSdef
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hmem' : ∀ t ∈ Set.Icc a b, (0 : ℝ) < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hxr' : ∀ t ∈ uIcc a b, |(t - c) / σ| ≤ r := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hxr t ht
  have hlogb : 0 ≤ log (b / a) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ ha]
    linarith
  have hpt : ∀ t ∈ Set.Icc a b, |log (t + γ) / t - S t / t| ≤ E / t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := hmem' t ht
    rw [← sub_div, abs_div, abs_of_pos ht0, hEdef]
    exact div_le_div_of_nonneg_right (log_shift_series_abs hσ hσ0 hr0 hr1 (hxr t ht) n) ht0.le
  have hle1 : ∀ t ∈ Set.Icc a b, S t / t - E / t ≤ log (t + γ) / t := by
    intro t ht
    have h := (abs_le.mp (hpt t ht)).1
    linarith
  have hle2 : ∀ t ∈ Set.Icc a b, log (t + γ) / t ≤ S t / t + E / t := by
    intro t ht
    have h := (abs_le.mp (hpt t ht)).2
    linarith
  have hScont : ContinuousOn S (uIcc a b) := by
    rw [hSdef]
    refine ContinuousOn.add continuousOn_const ?_
    refine continuousOn_finsetSum (Finset.range n) (fun i _ => ?_)
    exact (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).div_const σ).pow (i + 1))).div_const _
  have hinvcont : ContinuousOn (fun t : ℝ => 1 / t) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne')
  have h1 : ContinuousOn (fun t : ℝ => S t / t - E / t) (uIcc a b) :=
    (hScont.div continuousOn_id (fun t ht => (hmem t ht).ne')).sub
      (continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne'))
  have h2 : ContinuousOn (fun t : ℝ => log (t + γ) / t) (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (hmem t ht).ne')
    refine ContinuousOn.log (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    have h3 : (t - c) / σ < 1 := (abs_lt.mp (lt_of_le_of_lt (hxr' t ht) hr1)).2
    have h6 : t - c < σ := (div_lt_one hσ0).mp h3
    have h3b : -1 < (t - c) / σ := (abs_lt.mp (lt_of_le_of_lt (hxr' t ht) hr1)).1
    have h6b : -σ < t - c := by
      have := (lt_div_iff₀ hσ0).mp h3b
      linarith
    have h7 : (0 : ℝ) < t + γ := by
      have hh : t + γ = σ + (t - c) := by rw [hσ]; ring
      rw [hh]; linarith
    exact h7.ne'
  have h3 : ContinuousOn (fun t : ℝ => S t / t + E / t) (uIcc a b) :=
    (hScont.div continuousOn_id (fun t ht => (hmem t ht).ne')).add
      (continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne'))
  have m1 := intervalIntegral.integral_mono_on (μ := volume) hab h1.intervalIntegrable
    h2.intervalIntegrable hle1
  have m2 := intervalIntegral.integral_mono_on (μ := volume) hab h2.intervalIntegrable
    h3.intervalIntegrable hle2
  -- evaluate `∫ S / t`
  have hterm : ∀ i ∈ Finset.range n, IntervalIntegrable
      (fun t : ℝ => (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t))
      volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    exact ((continuousOn_id.sub continuousOn_const).pow _).div continuousOn_id
      (fun t ht => (hmem t ht).ne')
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) volume a b :=
    hinvcont.intervalIntegrable
  have hsplit : ∀ t ∈ uIcc a b, S t / t = log σ * (1 / t) +
      ∑ i ∈ Finset.range n, ((-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t)) := by
    intro t ht
    have ht0 : t ≠ 0 := (hmem t ht).ne'
    rw [hSdef]
    simp only []
    rw [add_div, Finset.sum_div]
    congr 1
    · rw [div_eq_mul_one_div]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hσne : σ ≠ 0 := hσ0.ne'
      have h1i : ((i : ℝ) + 1) ≠ 0 := by positivity
      rw [div_pow]
      field_simp
      try ring
  have hSumInt : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range n,
      (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum (Finset.range n) (fun i _ => ?_)
    exact continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow (i + 1)).div
      continuousOn_id (fun t ht => (hmem t ht).ne'))
  have hval : (∫ t in a..b, S t / t) = log σ * log (b / a) +
      ∑ i ∈ Finset.range n, (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
        (∫ t in a..b, (t - c) ^ (i + 1) / t) := by
    rw [intervalIntegral.integral_congr hsplit]
    rw [intervalIntegral.integral_add (hinv.const_mul _) hSumInt]
    rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]
    rw [intervalIntegral.integral_finsetSum hterm]
    simp only [intervalIntegral.integral_const_mul]
  have hEint : (∫ t in a..b, E / t) = E * log (b / a) := by
    rw [show (∫ t in a..b, E / t) = ∫ t in a..b, E * (1 / t) from by
      refine intervalIntegral.integral_congr (fun t _ => by ring)]
    rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]
  have m1' : (∫ t in a..b, S t / t) - E * log (b / a) ≤ ∫ t in a..b, log (t + γ) / t := by
    have h : (∫ t in a..b, (S t / t - E / t)) = (∫ t in a..b, S t / t) - ∫ t in a..b, E / t :=
      intervalIntegral.integral_sub ((hScont.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable) ((continuousOn_const.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable)
    rw [h, hEint] at m1
    exact m1
  have m2' : (∫ t in a..b, log (t + γ) / t) ≤ (∫ t in a..b, S t / t) + E * log (b / a) := by
    have h : (∫ t in a..b, (S t / t + E / t)) = (∫ t in a..b, S t / t) + ∫ t in a..b, E / t :=
      intervalIntegral.integral_add ((hScont.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable) ((continuousOn_const.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable)
    rw [h, hEint] at m2
    exact m2
  rw [hval] at m1' m2'
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : E * log (b / a) = r ^ (n + 1) / (1 - r) * log (b / a) := by rw [hEdef]
    linarith
  · have : E * log (b / a) = r ^ (n + 1) / (1 - r) * log (b / a) := by rw [hEdef]
    linarith


/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 4 is interval integrable on the panel
`[1, 11/5]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 3) volume (1 : ℝ) (11/5 : ℝ) := by
  have h := LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 3
  apply h.mono_set
  exact Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num)



/-- The same absolute alternating-series remainder in the decreasing case: `log (A - t)` with the
series in `(c - t)/(A - c)`. -/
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



/-- The alternating logarithm series with its exact integral remainder:
`log (1+y)` minus its `n`-term Taylor sum equals `(-1)^n ∫_0^y u^n/(1+u)`. -/
private theorem log_one_add_sub_sum_eq_integral {y : ℝ} (hy : -1 < y) (n : ℕ) :
    log (1 + y) - (∑ k ∈ Finset.range n, (-1) ^ k * y ^ (k + 1) / ((k : ℝ) + 1)) =
      (-1) ^ n * ∫ u in (0 : ℝ)..y, u ^ n / (1 + u) := by
  have huIcc : ∀ u ∈ uIcc (0 : ℝ) y, -1 < u := by
    intro u hu
    rcases le_total 0 y with h | h
    · rw [uIcc_of_le h] at hu
      linarith [hu.1]
    · rw [uIcc_of_ge h] at hu
      linarith [hu.1]
  have hderivF : ∀ x : ℝ, -1 < x → HasDerivAt
      (fun x : ℝ => log (1 + x) - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1))
      ((1 + x)⁻¹ - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ k) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => log (1 + x)) ((1 + x)⁻¹) x := by
      have h0 : (1 + x) ≠ 0 := by linarith
      have h := ((hasDerivAt_id x).const_add (1 : ℝ)).log h0
      simpa using h
    have h2 : HasDerivAt
        (fun x : ℝ => ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1))
        (∑ k ∈ Finset.range n, (-1) ^ k * x ^ k) x := by
      refine HasDerivAt.fun_sum (fun k hk => ?_)
      have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
        have h := hasDerivAt_pow (k + 1) x
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at h
        rw [show k + 1 - 1 = k by omega] at h
        simpa using h
      have h3 := (hp.const_mul ((-1) ^ k)).div_const (((k : ℝ) + 1))
      convert h3 using 1
      field_simp
    exact h1.sub h2
  have hkey : ∀ x : ℝ, -1 < x →
      (1 + x)⁻¹ - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ k = (-1) ^ n * (x ^ n / (1 + x)) := by
    intro x hx
    have hS : (∑ k ∈ Finset.range n, (-x) ^ k) * (1 + x) = 1 - (-x) ^ n := by
      have h := geom_sum_mul_neg (-x) n
      rwa [show (1 : ℝ) - -x = 1 + x by ring] at h
    have hs : (∑ k ∈ Finset.range n, (-1) ^ k * x ^ k) = ∑ k ∈ Finset.range n, (-x) ^ k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [show (-x : ℝ) = (-1) * x by ring, mul_pow]
    have hx1 : (1 + x) ≠ 0 := by linarith
    rw [hs]
    have e1 : (1 + x)⁻¹ - (∑ k ∈ Finset.range n, (-x) ^ k) = (-x) ^ n / (1 + x) := by
      field_simp
      linarith [hS]
    rw [e1, show (-x : ℝ) = (-1) * x by ring, mul_pow]
    ring
  have hint : IntervalIntegrable (fun u : ℝ => (-1) ^ n * (u ^ n / (1 + u))) volume (0 : ℝ) y := by
    apply ContinuousOn.intervalIntegrable
    have hcont : ContinuousOn (fun u : ℝ => u ^ n / (1 + u)) (uIcc (0 : ℝ) y) := by
      refine ContinuousOn.div (continuousOn_id.pow n) ?_ ?_
      · exact continuousOn_const.add continuousOn_id
      · intro u hu
        have := huIcc u hu
        linarith
    exact hcont.const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := y)
    (f := fun x : ℝ => log (1 + x) - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1))
    (f' := fun u : ℝ => (-1) ^ n * (u ^ n / (1 + u)))
    (fun x hx => by
      have hd := hderivF x (huIcc x hx)
      rw [hkey x (huIcc x hx)] at hd
      exact hd) hint
  have hzero : (∑ k ∈ Finset.range n, (-1) ^ k * (0:ℝ) ^ (k + 1) / ((k : ℝ) + 1)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [show ((0:ℝ) ^ (k+1)) = 0 by exact zero_pow (by omega)]
    simp
  rw [intervalIntegral.integral_const_mul] at hFTC
  simp only [hzero, add_zero, log_one, sub_zero] at hFTC
  exact hFTC.symm

/-- Lower bound for `log (1+y)` from an even number of alternating terms. -/
private theorem log_one_add_series_le {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n % 2 = 0) :
    (∑ k ∈ Finset.range n, (-1) ^ k * y ^ (k + 1) / ((k : ℝ) + 1)) ≤ log (1 + y) := by
  have h := log_one_add_sub_sum_eq_integral (y := y) (by linarith) n
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..y, u ^ n / (1 + u) := by
    refine intervalIntegral.integral_nonneg hy (fun u hu => ?_)
    have hu0 : (0:ℝ) ≤ u := hu.1
    have hu1 : -1 < u := by linarith [hu.1]
    have hn0 : 0 ≤ u ^ n := pow_nonneg hu0 n
    have hp : 0 < 1 + u := by linarith
    exact div_nonneg hn0 hp.le
  have he : (-1:ℝ) ^ n = 1 := by
    have h2 : (-1:ℝ) ^ n = ((-1:ℝ)^2) ^ (n/2) := by
      rw [← pow_mul]; congr 1; omega
    rw [h2]; norm_num
  rw [he, one_mul] at h
  linarith [h, hnn]




/-- The polynomial `Q` of the twelve-term series division of `log ((t+2)/3)`: with
`PL t = Σ_{i=1}^{12} (-1)^{i-1} ((t-1)/3)^i / i` one has `PL = (t+1)Q + κ`. -/
private theorem PL_div (t : ℝ) :
    (∑ i ∈ Finset.range 12, (-1)^i * ((t - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) = 
      (t + 1) * ((336849806/613814355 : ℝ) * 1 + (-132245021/1227628710 : ℝ) * (t - 1)^1 + (32021713/1227628710 : ℝ) * (t - 1)^2 + (-16865803/2455257420 : ℝ) * (t - 1)^3 + (1160981/613814355 : ℝ) * (t - 1)^4 + (-327892/613814355 : ℝ) * (t - 1)^5 + (375119/2455257420 : ℝ) * (t - 1)^6 + (-30677/701502120 : ℝ) * (t - 1)^7 + (1082/87687765 : ℝ) * (t - 1)^8 + (-587/175375530 : ℝ) * (t - 1)^9 + (29/35075106 : ℝ) * (t - 1)^10 + (-1/6377292 : ℝ) * (t - 1)^11) + (-673699612/613814355 : ℝ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring_nf



set_option maxHeartbeats 2000000 in
/-- The derivative of the polynomial part of `Lam`, together with its exact value. -/
private theorem Lam_deriv_eq {x : ℝ} (hx : 0 < x + 1) :
    ((336849806/613814355 : ℝ) * ((1 : ℝ) * (x - 1)^0) + (-132245021/2455257420 : ℝ) * ((2 : ℝ) * (x - 1)^1) + (32021713/3682886130 : ℝ) * ((3 : ℝ) * (x - 1)^2) + (-16865803/9821029680 : ℝ) * ((4 : ℝ) * (x - 1)^3) + (1160981/3069071775 : ℝ) * ((5 : ℝ) * (x - 1)^4) + (-163946/1841443065 : ℝ) * ((6 : ℝ) * (x - 1)^5) + (375119/17186801940 : ℝ) * ((7 : ℝ) * (x - 1)^6) + (-30677/5612016960 : ℝ) * ((8 : ℝ) * (x - 1)^7) + (1082/789189885 : ℝ) * ((9 : ℝ) * (x - 1)^8) + (-587/1753755300 : ℝ) * ((10 : ℝ) * (x - 1)^9) + (29/385826166 : ℝ) * ((11 : ℝ) * (x - 1)^10) + (-1/76527504 : ℝ) * ((12 : ℝ) * (x - 1)^11)) + (-673699612/613814355 : ℝ) * (1/(x + 1)) = (∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1) := by
  have hx1 : x + 1 ≠ 0 := by linarith
  rw [eq_div_iff hx1, PL_div x]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- `Lam` is the antiderivative of `PL x/(x+1)`. -/
private theorem Lam_hasDeriv {x : ℝ} (hx : 0 < x + 1) :
    HasDerivAt (fun t : ℝ => ((336849806/613814355 : ℝ) * (t - 1)^1 + (-132245021/2455257420 : ℝ) * (t - 1)^2 + (32021713/3682886130 : ℝ) * (t - 1)^3 + (-16865803/9821029680 : ℝ) * (t - 1)^4 + (1160981/3069071775 : ℝ) * (t - 1)^5 + (-163946/1841443065 : ℝ) * (t - 1)^6 + (375119/17186801940 : ℝ) * (t - 1)^7 + (-30677/5612016960 : ℝ) * (t - 1)^8 + (1082/789189885 : ℝ) * (t - 1)^9 + (-587/1753755300 : ℝ) * (t - 1)^10 + (29/385826166 : ℝ) * (t - 1)^11 + (-1/76527504 : ℝ) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))) ((∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1)) x := by
  have h0 : HasDerivAt (fun t : ℝ => (336849806/613814355 : ℝ) * (t - 1)^1) ((336849806/613814355 : ℝ) * ((1 : ℝ) * (x - 1)^0)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 1
    simpa using this.const_mul (336849806/613814355 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => (-132245021/2455257420 : ℝ) * (t - 1)^2) ((-132245021/2455257420 : ℝ) * ((2 : ℝ) * (x - 1)^1)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 2
    simpa using this.const_mul (-132245021/2455257420 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => (32021713/3682886130 : ℝ) * (t - 1)^3) ((32021713/3682886130 : ℝ) * ((3 : ℝ) * (x - 1)^2)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 3
    simpa using this.const_mul (32021713/3682886130 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => (-16865803/9821029680 : ℝ) * (t - 1)^4) ((-16865803/9821029680 : ℝ) * ((4 : ℝ) * (x - 1)^3)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 4
    simpa using this.const_mul (-16865803/9821029680 : ℝ)
  have h4 : HasDerivAt (fun t : ℝ => (1160981/3069071775 : ℝ) * (t - 1)^5) ((1160981/3069071775 : ℝ) * ((5 : ℝ) * (x - 1)^4)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 5
    simpa using this.const_mul (1160981/3069071775 : ℝ)
  have h5 : HasDerivAt (fun t : ℝ => (-163946/1841443065 : ℝ) * (t - 1)^6) ((-163946/1841443065 : ℝ) * ((6 : ℝ) * (x - 1)^5)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 6
    simpa using this.const_mul (-163946/1841443065 : ℝ)
  have h6 : HasDerivAt (fun t : ℝ => (375119/17186801940 : ℝ) * (t - 1)^7) ((375119/17186801940 : ℝ) * ((7 : ℝ) * (x - 1)^6)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 7
    simpa using this.const_mul (375119/17186801940 : ℝ)
  have h7 : HasDerivAt (fun t : ℝ => (-30677/5612016960 : ℝ) * (t - 1)^8) ((-30677/5612016960 : ℝ) * ((8 : ℝ) * (x - 1)^7)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 8
    simpa using this.const_mul (-30677/5612016960 : ℝ)
  have h8 : HasDerivAt (fun t : ℝ => (1082/789189885 : ℝ) * (t - 1)^9) ((1082/789189885 : ℝ) * ((9 : ℝ) * (x - 1)^8)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 9
    simpa using this.const_mul (1082/789189885 : ℝ)
  have h9 : HasDerivAt (fun t : ℝ => (-587/1753755300 : ℝ) * (t - 1)^10) ((-587/1753755300 : ℝ) * ((10 : ℝ) * (x - 1)^9)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 10
    simpa using this.const_mul (-587/1753755300 : ℝ)
  have h10 : HasDerivAt (fun t : ℝ => (29/385826166 : ℝ) * (t - 1)^11) ((29/385826166 : ℝ) * ((11 : ℝ) * (x - 1)^10)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 11
    simpa using this.const_mul (29/385826166 : ℝ)
  have h11 : HasDerivAt (fun t : ℝ => (-1/76527504 : ℝ) * (t - 1)^12) ((-1/76527504 : ℝ) * ((12 : ℝ) * (x - 1)^11)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 12
    simpa using this.const_mul (-1/76527504 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ => (-673699612/613814355 : ℝ) * log ((t + 1)/2)) ((-673699612/613814355 : ℝ) * (1/(x+1))) x := by
    have h : HasDerivAt (fun t : ℝ => (t + 1)/2) (1/2) x := by
      simpa using ((hasDerivAt_id x).add_const 1).div_const 2
    have h0 : ((x + 1)/2) ≠ 0 := by linarith
    have := h.log h0
    have he : (1/2) / ((x+1)/2) = 1/(x+1) := by field_simp
    rw [he] at this
    exact this.const_mul (-673699612/613814355 : ℝ)
  have htot : HasDerivAt (fun t : ℝ => ((336849806/613814355 : ℝ) * (t - 1)^1 + (-132245021/2455257420 : ℝ) * (t - 1)^2 + (32021713/3682886130 : ℝ) * (t - 1)^3 + (-16865803/9821029680 : ℝ) * (t - 1)^4 + (1160981/3069071775 : ℝ) * (t - 1)^5 + (-163946/1841443065 : ℝ) * (t - 1)^6 + (375119/17186801940 : ℝ) * (t - 1)^7 + (-30677/5612016960 : ℝ) * (t - 1)^8 + (1082/789189885 : ℝ) * (t - 1)^9 + (-587/1753755300 : ℝ) * (t - 1)^10 + (29/385826166 : ℝ) * (t - 1)^11 + (-1/76527504 : ℝ) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))) (((336849806/613814355 : ℝ) * ((1 : ℝ) * (x - 1)^0) + (-132245021/2455257420 : ℝ) * ((2 : ℝ) * (x - 1)^1) + (32021713/3682886130 : ℝ) * ((3 : ℝ) * (x - 1)^2) + (-16865803/9821029680 : ℝ) * ((4 : ℝ) * (x - 1)^3) + (1160981/3069071775 : ℝ) * ((5 : ℝ) * (x - 1)^4) + (-163946/1841443065 : ℝ) * ((6 : ℝ) * (x - 1)^5) + (375119/17186801940 : ℝ) * ((7 : ℝ) * (x - 1)^6) + (-30677/5612016960 : ℝ) * ((8 : ℝ) * (x - 1)^7) + (1082/789189885 : ℝ) * ((9 : ℝ) * (x - 1)^8) + (-587/1753755300 : ℝ) * ((10 : ℝ) * (x - 1)^9) + (29/385826166 : ℝ) * ((11 : ℝ) * (x - 1)^10) + (-1/76527504 : ℝ) * ((12 : ℝ) * (x - 1)^11)) + (-673699612/613814355 : ℝ) * (1/(x+1))) x := by
    have h := ((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11)).add hlog
    simpa only [Pi.add_def] using h
  rw [Lam_deriv_eq hx] at htot
  exact htot



set_option maxHeartbeats 2000000 in
/-- `Lam` is the primitive of `PL x/(x+1)` vanishing at `1`. -/
private theorem Lam_eq_int {t : ℝ} (ht : (1:ℝ) ≤ t) :
    ((336849806/613814355 : ℝ) * (t - 1)^1 + (-132245021/2455257420 : ℝ) * (t - 1)^2 + (32021713/3682886130 : ℝ) * (t - 1)^3 + (-16865803/9821029680 : ℝ) * (t - 1)^4 + (1160981/3069071775 : ℝ) * (t - 1)^5 + (-163946/1841443065 : ℝ) * (t - 1)^6 + (375119/17186801940 : ℝ) * (t - 1)^7 + (-30677/5612016960 : ℝ) * (t - 1)^8 + (1082/789189885 : ℝ) * (t - 1)^9 + (-587/1753755300 : ℝ) * (t - 1)^10 + (29/385826166 : ℝ) * (t - 1)^11 + (-1/76527504 : ℝ) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2)) = ∫ x in (1:ℝ)..t, (∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1) := by
  have hden : ∀ x ∈ Set.Icc (1:ℝ) t, x + 1 ≠ 0 := by
    intro x hx
    exact (by linarith [hx.1] : (0:ℝ) < x + 1).ne'
  have hcont : ContinuousOn (fun s : ℝ => ((336849806/613814355 : ℝ) * (s - 1)^1 + (-132245021/2455257420 : ℝ) * (s - 1)^2 + (32021713/3682886130 : ℝ) * (s - 1)^3 + (-16865803/9821029680 : ℝ) * (s - 1)^4 + (1160981/3069071775 : ℝ) * (s - 1)^5 + (-163946/1841443065 : ℝ) * (s - 1)^6 + (375119/17186801940 : ℝ) * (s - 1)^7 + (-30677/5612016960 : ℝ) * (s - 1)^8 + (1082/789189885 : ℝ) * (s - 1)^9 + (-587/1753755300 : ℝ) * (s - 1)^10 + (29/385826166 : ℝ) * (s - 1)^11 + (-1/76527504 : ℝ) * (s - 1)^12 + (-673699612/613814355 : ℝ) * log ((s + 1)/2))) (Set.Icc (1:ℝ) t) := by
    have hp : ContinuousOn (fun s : ℝ => ((336849806/613814355 : ℝ) * (s - 1)^1 + (-132245021/2455257420 : ℝ) * (s - 1)^2 + (32021713/3682886130 : ℝ) * (s - 1)^3 + (-16865803/9821029680 : ℝ) * (s - 1)^4 + (1160981/3069071775 : ℝ) * (s - 1)^5 + (-163946/1841443065 : ℝ) * (s - 1)^6 + (375119/17186801940 : ℝ) * (s - 1)^7 + (-30677/5612016960 : ℝ) * (s - 1)^8 + (1082/789189885 : ℝ) * (s - 1)^9 + (-587/1753755300 : ℝ) * (s - 1)^10 + (29/385826166 : ℝ) * (s - 1)^11 + (-1/76527504 : ℝ) * (s - 1)^12)) (Set.Icc (1:ℝ) t) := by fun_prop
    have hl0 : ContinuousOn (fun s : ℝ => log ((s + 1)/2)) (Set.Icc (1:ℝ) t) := by
      refine ContinuousOn.log ?_ ?_
      · fun_prop
      · intro s hs
        exact (by linarith [hs.1] : (0:ℝ) < (s + 1)/2).ne'
    have hl : ContinuousOn (fun s : ℝ => (-673699612/613814355 : ℝ) * log ((s + 1)/2)) (Set.Icc (1:ℝ) t) :=
      ContinuousOn.const_mul hl0 ((-673699612/613814355 : ℝ) : ℝ)
    exact hp.add hl
  have hderiv : ∀ x ∈ Set.Ioo (1:ℝ) t, HasDerivAt (fun s : ℝ => ((336849806/613814355 : ℝ) * (s - 1)^1 + (-132245021/2455257420 : ℝ) * (s - 1)^2 + (32021713/3682886130 : ℝ) * (s - 1)^3 + (-16865803/9821029680 : ℝ) * (s - 1)^4 + (1160981/3069071775 : ℝ) * (s - 1)^5 + (-163946/1841443065 : ℝ) * (s - 1)^6 + (375119/17186801940 : ℝ) * (s - 1)^7 + (-30677/5612016960 : ℝ) * (s - 1)^8 + (1082/789189885 : ℝ) * (s - 1)^9 + (-587/1753755300 : ℝ) * (s - 1)^10 + (29/385826166 : ℝ) * (s - 1)^11 + (-1/76527504 : ℝ) * (s - 1)^12 + (-673699612/613814355 : ℝ) * log ((s + 1)/2))) ((∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1)) x := by
    intro x hx
    exact Lam_hasDeriv (by linarith [hx.1])
  have hint : IntervalIntegrable (fun x : ℝ => (∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1)) volume (1:ℝ) t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    refine ContinuousOn.div ?_ ?_ hden
    · fun_prop
    · fun_prop
  have h1 : ((336849806/613814355 : ℝ) * (1 - 1)^1 + (-132245021/2455257420 : ℝ) * (1 - 1)^2 + (32021713/3682886130 : ℝ) * (1 - 1)^3 + (-16865803/9821029680 : ℝ) * (1 - 1)^4 + (1160981/3069071775 : ℝ) * (1 - 1)^5 + (-163946/1841443065 : ℝ) * (1 - 1)^6 + (375119/17186801940 : ℝ) * (1 - 1)^7 + (-30677/5612016960 : ℝ) * (1 - 1)^8 + (1082/789189885 : ℝ) * (1 - 1)^9 + (-587/1753755300 : ℝ) * (1 - 1)^10 + (29/385826166 : ℝ) * (1 - 1)^11 + (-1/76527504 : ℝ) * (1 - 1)^12 + (-673699612/613814355 : ℝ) * log ((1 + 1)/2)) = 0 := by simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
  rw [h1, sub_zero] at h
  linarith [h]

/-- On `[1, 8/5]` the primitive `Lam` is a lower bound for `∫_1^t log ((x+2)/3)/(x+1)`. -/
private theorem Lam_le_M {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) (8/5)) :
    ((336849806/613814355 : ℝ) * (t - 1)^1 + (-132245021/2455257420 : ℝ) * (t - 1)^2 + (32021713/3682886130 : ℝ) * (t - 1)^3 + (-16865803/9821029680 : ℝ) * (t - 1)^4 + (1160981/3069071775 : ℝ) * (t - 1)^5 + (-163946/1841443065 : ℝ) * (t - 1)^6 + (375119/17186801940 : ℝ) * (t - 1)^7 + (-30677/5612016960 : ℝ) * (t - 1)^8 + (1082/789189885 : ℝ) * (t - 1)^9 + (-587/1753755300 : ℝ) * (t - 1)^10 + (29/385826166 : ℝ) * (t - 1)^11 + (-1/76527504 : ℝ) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2)) ≤ ∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1) := by
  have hden : ∀ x ∈ Set.uIcc (1:ℝ) t, x + 1 ≠ 0 := by
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact (by linarith [hx.1] : (0:ℝ) < x + 1).ne'
  have hPLc : ContinuousOn (fun x : ℝ => (∑ i ∈ Finset.range 12, (-1)^i * ((x - 1) / 3) ^ (i + 1) / ((i : ℝ) + 1)) / (x + 1)) (Set.uIcc (1:ℝ) t) := by
    refine ContinuousOn.div ?_ ?_ hden
    · fun_prop
    · fun_prop
  have hfc : ContinuousOn (fun x : ℝ => log ((x + 2)/3)/(x + 1)) (Set.uIcc (1:ℝ) t) := by
    refine ContinuousOn.div ?_ ?_ hden
    · refine ContinuousOn.log ?_ ?_
      · fun_prop
      · intro x hx
        rw [uIcc_of_le ht.1] at hx
        exact (by linarith [hx.1] : (0:ℝ) < (x + 2)/3).ne'
    · fun_prop
  rw [Lam_eq_int ht.1]
  refine intervalIntegral.integral_mono_on ht.1 hPLc.intervalIntegrable hfc.intervalIntegrable ?_
  intro x hx
  have hx1 : (0:ℝ) < x + 1 := by linarith [hx.1]
  have hy : (0:ℝ) ≤ (x - 1)/3 := by linarith [hx.1]
  have hser := log_one_add_series_le (y := (x - 1)/3) hy (n := 12) (by norm_num)
  have harg : (1 : ℝ) + (x - 1)/3 = (x + 2)/3 := by field_simp; ring
  rw [harg] at hser
  exact div_le_div_of_nonneg_right hser hx1.le



/-! ### Panel atom toolkit: integrability and the `sp - t` substitution -/

/-- `log (A - t)/t` is interval integrable on `[a, b]` for `0 < a ≤ b < A`. -/
private theorem int_logdec_div_int {a b A : ℝ} (ha : 0 < a) (hab : a ≤ b) (hAb : b < A) :
    IntervalIntegrable (fun t : ℝ => log (A - t) / t) volume a b := by
  have hmem : ∀ t ∈ Set.uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpos : ∀ t ∈ Set.uIcc a b, (0 : ℝ) < A - t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    linarith [ht.2]
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (hmem t ht).ne')
  exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) (fun t ht => (hpos t ht).ne')

/-- `1/(sp - t)` is interval integrable on `[a, b]` for `b < sp`. -/
private theorem int_inv_sub_int {a b : ℝ} (hab : a ≤ b) (hb : b < 103/25) :
    IntervalIntegrable (fun t : ℝ => 1 / (103/25 - t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div continuousOn_const ?_ (fun t ht => ?_)
  · exact continuousOn_const.sub continuousOn_id
  · rw [uIcc_of_le hab] at ht
    have : (0:ℝ) < 103/25 - t := by linarith [ht.2]
    exact this.ne'

/-- `log (A - t)/(sp - t)` is interval integrable on `[a, b]` for `b < sp` and `a < A`. -/
private theorem int_logdec_sub_int {a b A : ℝ} (hab : a ≤ b) (hb : b < 103/25) (hA : b < A) :
    IntervalIntegrable (fun t : ℝ => log (A - t) / (103/25 - t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div ?_ ?_ (fun t ht => ?_)
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    rw [uIcc_of_le hab] at ht
    have : (0:ℝ) < A - t := by linarith [ht.2]
    exact this.ne'
  · exact continuousOn_const.sub continuousOn_id
  · rw [uIcc_of_le hab] at ht
    have : (0:ℝ) < 103/25 - t := by linarith [ht.2]
    exact this.ne'

/-- `∫ log (A - t)/(sp - t)` is `∫ log (u + (A - sp))/u` on the reflected interval. -/
private theorem int_dec_div_sub {a b A : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, log (A - t) / (103/25 - t)) =
      ∫ u in (103/25 - b)..(103/25 - a), log (u + (A - 103/25)) / u := by
  have h1 : (∫ t in a..b, log (A - t) / (103/25 - t)) =
      ∫ t in a..b, (fun u : ℝ => log (u + (A - 103/25)) / u) ((103/25) - t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    show log (A - t) / (103/25 - t) = log ((103/25 - t) + (A - 103/25)) / ((103/25) - t)
    rw [show (103/25 - t) + (A - 103/25) = A - t by ring]
  rw [h1, intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => log (u + (A - 103/25)) / u) (d := (103/25 : ℝ))]

/-- `∫ 1/(sp - t)` on `[a, b]`. -/
private theorem int_inv_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 103/25) :
    (∫ t in a..b, 1 / (103/25 - t)) = log ((103/25 - a)/(103/25 - b)) := by
  have h1 : (∫ t in a..b, 1 / (103/25 - t)) =
      ∫ t in a..b, (fun u : ℝ => 1 / u) ((103/25) - t) := by
    refine intervalIntegral.integral_congr (fun t _ => rfl)
  rw [h1, intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => 1 / u) (d := (103/25 : ℝ))]
  rw [integral_one_div_exp (by linarith) (by linarith)]

/-- The three simple integrals of the `sigma0` panel split. -/
private theorem int_shift_pow {m : ℕ} (hm : 0 < m) :
    (∫ t in (1:ℝ)..(8/5), (t - 1)^m / t) =
      (-1) ^ m * ((1:ℝ) ^ m * log ((8/5)/1) +
        ∑ j ∈ Finset.range m, (-1) ^ (j + m) * (1:ℝ) ^ j * (m.choose j : ℝ) *
          (((8/5) ^ (m - j) - (1:ℝ) ^ (m - j)) / ((m : ℝ) - j))) := by
  have h := integral_pow_sub_div (a := (1:ℝ)) (b := (8/5)) (m := (1:ℝ)) (by norm_num) (by norm_num) m
  simpa using h



/-! ### Log splitting for the row-4 windows on `[1, 8/5]` -/

private theorem LW8 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log ((t + 1) / (191/100 * (64/25 - t))) = log (t + 1) - log (191/100) - log (64/25 - t) := by
  have ht1 : (0:ℝ) < t + 1 := by linarith
  have h2 : (0:ℝ) < 64/25 - t := by linarith
  have hA : log (191/100 * (64/25 - t)) = log (191/100) + log (64/25 - t) :=
    Real.log_mul (by norm_num) h2.ne'
  have hB : log ((t + 1) / (191/100 * (64/25 - t))) =
      log (t + 1) - log (191/100 * (64/25 - t)) :=
    Real.log_div ht1.ne' (by positivity)
  linarith [hA, hB]

private theorem LW4 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log ((t + 1) / (3/2 * (78/25 - t))) = log (t + 1) - log (3/2) - log (78/25 - t) := by
  have ht1 : (0:ℝ) < t + 1 := by linarith
  have h2 : (0:ℝ) < 78/25 - t := by linarith
  have hA : log (3/2 * (78/25 - t)) = log (3/2) + log (78/25 - t) :=
    Real.log_mul (by norm_num) h2.ne'
  have hB : log ((t + 1) / (3/2 * (78/25 - t))) = log (t + 1) - log (3/2 * (78/25 - t)) :=
    Real.log_div ht1.ne' (by positivity)
  linarith [hA, hB]

private theorem LW0 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log ((t + 1)^2 / (3056/625)) = 2 * log (t + 1) - log (3056/625) := by
  have ht1 : (0:ℝ) < t + 1 := by linarith
  have hA : log ((t + 1)^2) = 2 * log (t + 1) := by
    rw [Real.log_pow]; push_cast; ring
  have hB : log ((t + 1)^2 / (3056/625)) = log ((t + 1)^2) - log (3056/625) :=
    Real.log_div (by positivity) (by norm_num)
  linarith [hA, hB]

private theorem LW6 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) =
      log (21218/11125) - log (6592/2225 - t) - log (309/125 - t) := by
  have hp1 : (0:ℝ) < 6592/2225 - t := by linarith
  have hp2 : (0:ℝ) < 309/125 - t := by linarith
  have hP : (6592/625 - 89/25*t) = (89/25)*(6592/2225 - t) := by ring
  have hQ : (309/50 - 5/2*t) = (5/2)*(309/125 - t) := by ring
  have hC : (21218/11125 : ℝ) = 10609/625 / ((89/25)*(5/2)) := by norm_num
  have h1' : (0:ℝ) < 6592/625 - 89/25*t := by rw [hP]; positivity
  have h2' : (0:ℝ) < 309/50 - 5/2*t := by rw [hQ]; positivity
  have hA : log ((6592/625 - 89/25*t) * (309/50 - 5/2*t)) =
      log (89/25) + log (5/2) + log (6592/2225 - t) + log (309/125 - t) := by
    rw [Real.log_mul h1'.ne' h2'.ne', hP, hQ,
      Real.log_mul (by norm_num) hp1.ne', Real.log_mul (by norm_num) hp2.ne']
    ring
  have hB : log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) =
      log (10609/625) - log ((6592/625 - 89/25*t) * (309/50 - 5/2*t)) :=
    Real.log_div (by norm_num) (by positivity)
  have hD : log (21218/11125) = log (10609/625) - log (89/25) - log (5/2) := by
    rw [hC, Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  linarith [hA, hB, hD]

private theorem LW47 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log (103/25 * (78/25 - t) / (6592/625 - 89/25*t)) =
      log (103/89) + log (78/25 - t) - log (6592/2225 - t) := by
  have hp0 : (0:ℝ) < 78/25 - t := by linarith
  have hp1 : (0:ℝ) < 6592/2225 - t := by linarith
  have hP : (6592/625 - 89/25*t) = (89/25)*(6592/2225 - t) := by ring
  have h1' : (0:ℝ) < 6592/625 - 89/25*t := by rw [hP]; positivity
  have hC : (103/89 : ℝ) = (103/25)/(89/25) := by norm_num
  have hA : log (103/25 * (78/25 - t)) = log (103/25) + log (78/25 - t) :=
    Real.log_mul (by norm_num) hp0.ne'
  have hB : log (103/25 * (78/25 - t) / (6592/625 - 89/25*t)) =
      log (103/25 * (78/25 - t)) - log (6592/625 - 89/25*t) :=
    Real.log_div (by positivity) h1'.ne'
  have hD : log (6592/625 - 89/25*t) = log (89/25) + log (6592/2225 - t) := by
    rw [hP, Real.log_mul (by norm_num) hp1.ne']
  have hE : log (103/89) = log (103/25) - log (89/25) := by
    rw [hC, Real.log_div (by norm_num) (by norm_num)]
  linarith [hA, hB, hD, hE]

private theorem LW5 {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    log (103/25 / (19673/2500 - 291/100*t)) = log (412/291) - log (19673/7275 - t) := by
  have hp1 : (0:ℝ) < 19673/7275 - t := by linarith
  have hP : (19673/2500 - 291/100*t) = (291/100)*(19673/7275 - t) := by ring
  have h1' : (0:ℝ) < 19673/2500 - 291/100*t := by rw [hP]; positivity
  have hA : log (19673/2500 - 291/100*t) = log (291/100) + log (19673/7275 - t) := by
    rw [hP, Real.log_mul (by norm_num) hp1.ne']
  have hB : log (103/25 / (19673/2500 - 291/100*t)) =
      log (103/25) - log (19673/2500 - 291/100*t) := Real.log_div (by norm_num) h1'.ne'
  have hC : (412/291 : ℝ) = (103/25)/(291/100) := by norm_num
  have hD : log (412/291) = log (103/25) - log (291/100) := by
    rw [hC, Real.log_div (by norm_num) (by norm_num)]
  linarith [hA, hB, hD]

private theorem LQ {t : ℝ} (h0 : 0 < t) (h1 : t < 8/5) :
    (1:ℝ) / (5*t*(1 - t/(103/25))) = 1/(5*t) + 1/(5*(103/25 - t)) := by
  have ht : t ≠ 0 := h0.ne'
  have h2 : (103/25 - t) ≠ 0 := by
    have : (0:ℝ) < 103/25 - t := by linarith
    exact this.ne'
  have e1 : (1:ℝ)/(5*t*(1 - t/(103/25))) = (103/25)/(5*t*(103/25 - t)) := by
    field_simp
  have e2 : (1/(5*t) + 1/(5*(103/25 - t))) = (103/25)/(5*t*(103/25 - t)) := by
    have hco : (1 + t * 25/(103 - t*25)) = 103/(103 - t*25) := by
      have hh : (103 - t*25 : ℝ) ≠ 0 := by
        have hh2 : (0:ℝ) < 103 - t*25 := by linarith
        exact hh2.ne'
      field_simp
      ring
    field_simp
    exact hco
  rw [e1, e2]


/-- `sigma0/(5t)` is interval integrable on `[a, b] ⊆ [1, 11/5]`. -/
private theorem sig5_int {a b : ℝ} (ha : (1:ℝ) ≤ a) (hb : b ≤ 11/5) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))
      volume a b := by
  have h := (sigma0_div_two_integrable_Icc ha hb hab).const_mul (2/5)
  refine h.congr_uIoo (fun t _ => ?_)
  show (2/5) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (2 * t)) =
    LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5 * t)
  field_simp


set_option maxHeartbeats 4000000 in
private theorem lg1 : ((676729012289237273/2000000000000000000 : ℝ)) ≤ log ((31209/22250 : ℝ)) ∧ log ((31209/22250 : ℝ)) ≤ ((33836450614461874181/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((31209/22250 : ℝ))) (x := ((8959/53459 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg2 : ((1010826804483149509/50000000000000000000 : ℝ)) ≤ log ((((14626/11125 : ℝ)) / ((9373/7275 : ℝ)))) ∧ log ((((14626/11125 : ℝ)) / ((9373/7275 : ℝ)))) ≤ ((2021653608966299019/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((14626/11125 : ℝ)) / ((9373/7275 : ℝ))))) (x := ((827/81817 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg3 : ((466778801670761729/50000000000000000000 : ℝ)) ≤ log ((((824/291 : ℝ)) / ((31209/11125 : ℝ)))) ∧ log ((((824/291 : ℝ)) / ((31209/11125 : ℝ)))) ≤ ((933557603341523459/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((824/291 : ℝ)) / ((31209/11125 : ℝ))))) (x := ((827/177173 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg4 : ((1971539783874933109/4000000000000000000 : ℝ)) ≤ log ((5299687/3237375 : ℝ)) ∧ log ((5299687/3237375 : ℝ)) ≤ ((49288494596873407763/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((5299687/3237375 : ℝ))) (x := ((1031156/4268531 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg5 : ((1654730459986517709/100000000000000000000 : ℝ)) ≤ log ((((9724/7275 : ℝ)) / ((14626/11125 : ℝ)))) ∧ log ((((9724/7275 : ℝ)) / ((14626/11125 : ℝ)))) ≤ ((165473045998651771/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((9724/7275 : ℝ)) / ((14626/11125 : ℝ))))) (x := ((35507/4291673 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg6 : ((13657036269047822867/100000000000000000000 : ℝ)) ≤ log ((3711118/3237375 : ℝ)) ∧ log ((3711118/3237375 : ℝ)) ≤ ((13657036269047822871/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3711118/3237375 : ℝ))) (x := ((473743/6948493 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg7 : ((32101624438647738409/100000000000000000000 : ℝ)) ≤ log ((1487604/1079125 : ℝ)) ∧ log ((1487604/1079125 : ℝ)) ≤ ((32101624438647741957/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1487604/1079125 : ℝ))) (x := ((408479/2566729 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg8 : ((12265765851543537/1562500000000000000 : ℝ)) ≤ log ((((31209/11125 : ℝ)) / ((20249/7275 : ℝ)))) ∧ log ((((31209/11125 : ℝ)) / ((20249/7275 : ℝ)))) ≤ ((785009014498786369/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((31209/11125 : ℝ)) / ((20249/7275 : ℝ))))) (x := ((35507/9046312 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg9 : ((87726551850988824923/100000000000000000000 : ℝ)) ≤ log ((87457/36375 : ℝ)) ∧ log ((87457/36375 : ℝ)) ≤ ((43863275925494433061/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((87457/36375 : ℝ))) (x := ((25541/61916 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg10 : ((9646877691036377877/100000000000000000000 : ℝ)) ≤ log ((((184/125 : ℝ)) / ((9724/7275 : ℝ)))) ∧ log ((((184/125 : ℝ)) / ((9724/7275 : ℝ)))) ≤ ((4823438845518188939/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((184/125 : ℝ)) / ((9724/7275 : ℝ))))) (x := ((1231/25541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg11 : ((3617306141153291383/25000000000000000000 : ℝ)) ≤ log ((42038/36375 : ℝ)) ∧ log ((42038/36375 : ℝ)) ≤ ((14469224564613165541/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((42038/36375 : ℝ))) (x := ((5663/78413 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg12 : ((44364712688383993427/100000000000000000000 : ℝ)) ≤ log ((5045062/3237375 : ℝ)) ∧ log ((5045062/3237375 : ℝ)) ≤ ((8872942537676799937/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((5045062/3237375 : ℝ))) (x := ((1807687/8282437 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg13 : ((1637291874737574741/25000000000000000000 : ℝ)) ≤ log ((38837/36375 : ℝ)) ∧ log ((38837/36375 : ℝ)) ≤ ((1309833499790059793/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((38837/36375 : ℝ))) (x := ((1231/37606 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg14 : ((1311345486849285443/5000000000000000000 : ℝ)) ≤ log ((15761/12125 : ℝ)) ∧ log ((15761/12125 : ℝ)) ≤ ((26226909736985712009/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((15761/12125 : ℝ))) (x := ((1818/13943 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg15 : ((2492847924240715513/50000000000000000000 : ℝ)) ≤ log ((((20249/7275 : ℝ)) / ((331/125 : ℝ)))) ∧ log ((((20249/7275 : ℝ)) / ((331/125 : ℝ)))) ≤ ((4985695848481431027/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((20249/7275 : ℝ)) / ((331/125 : ℝ))))) (x := ((2462/98783 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg16 : ((1150076784590182341/1250000000000000000 : ℝ)) ≤ log ((8124013/3237375 : ℝ)) ∧ log ((8124013/3237375 : ℝ)) ≤ ((9200614276721463031/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((8124013/3237375 : ℝ))) (x := ((2443319/5680694 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg17 : ((620298019839151921/12500000000000000000 : ℝ)) ≤ log ((((1001572/647475 : ℝ)) / ((184/125 : ℝ)))) ∧ log ((((1001572/647475 : ℝ)) / ((184/125 : ℝ)))) ≤ ((4962384158713215369/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((1001572/647475 : ℝ)) / ((184/125 : ℝ))))) (x := ((60611/2443319 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg18 : ((4931903901617370049/100000000000000000000 : ℝ)) ≤ log ((3401042/3237375 : ℝ)) ∧ log ((3401042/3237375 : ℝ)) ≤ ((98638078032347401/2000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3401042/3237375 : ℝ))) (x := ((163667/6638417 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg19 : ((47657912909796236371/100000000000000000000 : ℝ)) ≤ log ((5213972/3237375 : ℝ)) ∧ log ((5213972/3237375 : ℝ)) ≤ ((15250532131134807/32000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((5213972/3237375 : ℝ))) (x := ((1976597/8451347 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg20 : ((37380386897139269457/100000000000000000000 : ℝ)) ≤ log ((4704722/3237375 : ℝ)) ∧ log ((4704722/3237375 : ℝ)) ≤ ((37380386897139351619/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((4704722/3237375 : ℝ))) (x := ((1467347/7942097 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg21 : ((3558704104826125029/20000000000000000000 : ℝ)) ≤ log ((3867847/3237375 : ℝ)) ∧ log ((3867847/3237375 : ℝ)) ≤ ((1779352052413062541/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3867847/3237375 : ℝ))) (x := ((315236/3552611 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg22 : ((1434449612392889669/50000000000000000000 : ℝ)) ≤ log ((((331/125 : ℝ)) / ((66641/25899 : ℝ)))) ∧ log ((((331/125 : ℝ)) / ((66641/25899 : ℝ)))) ≤ ((2868899224785779339/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((331/125 : ℝ)) / ((66641/25899 : ℝ))))) (x := ((121222/8451347 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg23 : ((93744324552170095609/100000000000000000000 : ℝ)) ≤ log ((3306583/1294950 : ℝ)) ∧ log ((3306583/1294950 : ℝ)) ≤ ((93744324552170182893/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3306583/1294950 : ℝ))) (x := ((2011633/4601533 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg24 : ((843995936762902931/100000000000000000000 : ℝ)) ≤ log ((((39/25 : ℝ)) / ((1001572/647475 : ℝ)))) ∧ log ((((39/25 : ℝ)) / ((1001572/647475 : ℝ)))) ≤ ((210998984190725733/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((39/25 : ℝ)) / ((1001572/647475 : ℝ))))) (x := ((653/154741 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg25 : ((653407184412555937/100000000000000000000 : ℝ)) ≤ log ((1303439/1294950 : ℝ)) ∧ log ((1303439/1294950 : ℝ)) ≤ ((326703592206277969/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1303439/1294950 : ℝ))) (x := ((8489/2598389 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg26 : ((22443961901819553931/50000000000000000000 : ℝ)) ≤ log ((2028611/1294950 : ℝ)) ∧ log ((2028611/1294950 : ℝ)) ≤ ((44887923803639116181/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((2028611/1294950 : ℝ))) (x := ((733661/3323561 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg27 : ((510838733543287629/100000000000000000000 : ℝ)) ≤ log ((((66641/25899 : ℝ)) / ((64/25 : ℝ)))) ∧ log ((((66641/25899 : ℝ)) / ((64/25 : ℝ)))) ≤ ((51083873354328763/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((66641/25899 : ℝ)) / ((64/25 : ℝ))))) (x := ((8489/3323561 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg28 : ((94778939893352605059/100000000000000000000 : ℝ)) ≤ log ((129/50 : ℝ)) ∧ log ((129/50 : ℝ)) ≤ ((94778939893352630761/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((129/50 : ℝ))) (x := ((79/179 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg29 : ((126589039921449377/5000000000000000000 : ℝ)) ≤ log ((((8/5 : ℝ)) / ((39/25 : ℝ)))) ∧ log ((((8/5 : ℝ)) / ((39/25 : ℝ)))) ≤ ((2531780798428987541/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((8/5 : ℝ)) / ((39/25 : ℝ))))) (x := ((1/79 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg30 : ((2698640102659610997/6250000000000000000 : ℝ)) ≤ log ((77/50 : ℝ)) ∧ log ((77/50 : ℝ)) ≤ ((43178241642553847567/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((77/50 : ℝ))) (x := ((27/127 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg31 : ((78741784840695843/5000000000000000000 : ℝ)) ≤ log ((((64/25 : ℝ)) / ((63/25 : ℝ)))) ∧ log ((((64/25 : ℝ)) / ((63/25 : ℝ)))) ≤ ((1574835696813916861/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((64/25 : ℝ)) / ((63/25 : ℝ))))) (x := ((1/127 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg32 : ((34770008217803386731/100000000000000000000 : ℝ)) ≤ log ((412/291 : ℝ)) ∧ log ((412/291 : ℝ)) ≤ ((6954001643560681041/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((412/291 : ℝ))) (x := ((121/703 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg33 : ((1010826804483149509/50000000000000000000 : ℝ)) ≤ log ((41322/40495 : ℝ)) ∧ log ((41322/40495 : ℝ)) ≤ ((2021653608966299019/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((41322/40495 : ℝ))) (x := ((827/81817 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg34 : ((466778801670761729/50000000000000000000 : ℝ)) ≤ log ((89000/88173 : ℝ)) ∧ log ((89000/88173 : ℝ)) ≤ ((933557603341523459/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((89000/88173 : ℝ))) (x := ((827/177173 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg35 : ((32282752499238793697/50000000000000000000 : ℝ)) ≤ log ((21218/11125 : ℝ)) ∧ log ((21218/11125 : ℝ)) ≤ ((64565504998477633843/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((21218/11125 : ℝ))) (x := ((10093/32343 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg36 : ((1654730459986517709/100000000000000000000 : ℝ)) ≤ log ((2163590/2128083 : ℝ)) ∧ log ((2163590/2128083 : ℝ)) ≤ ((165473045998651771/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((2163590/2128083 : ℝ))) (x := ((35507/4291673 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg37 : ((12265765851543537/1562500000000000000 : ℝ)) ≤ log ((9081819/9010805 : ℝ)) ∧ log ((9081819/9010805 : ℝ)) ≤ ((785009014498786369/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((9081819/9010805 : ℝ))) (x := ((35507/9046312 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg38 : ((16177581051463462223/25000000000000000000 : ℝ)) ≤ log ((191/100 : ℝ)) ∧ log ((191/100 : ℝ)) ≤ ((2588412968234155939/4000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((191/100 : ℝ))) (x := ((91/291 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg39 : ((9646877691036377877/100000000000000000000 : ℝ)) ≤ log ((13386/12155 : ℝ)) ∧ log ((13386/12155 : ℝ)) ≤ ((4823438845518188939/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((13386/12155 : ℝ))) (x := ((1231/25541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg40 : ((2492847924240715513/50000000000000000000 : ℝ)) ≤ log ((101245/96321 : ℝ)) ∧ log ((101245/96321 : ℝ)) ≤ ((4985695848481431027/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((101245/96321 : ℝ))) (x := ((2462/98783 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg41 : ((126707846283801367/312500000000000000 : ℝ)) ≤ log ((3/2 : ℝ)) ∧ log ((3/2 : ℝ)) ≤ ((40546510810816454917/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3/2 : ℝ))) (x := ((1/5 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg42 : ((3652315462437398311/25000000000000000000 : ℝ)) ≤ log ((103/89 : ℝ)) ∧ log ((103/89 : ℝ)) ≤ ((7304630924874796627/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((103/89 : ℝ))) (x := ((7/96 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg43 : ((620298019839151921/12500000000000000000 : ℝ)) ≤ log ((1251965/1191354 : ℝ)) ∧ log ((1251965/1191354 : ℝ)) ≤ ((4962384158713215369/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1251965/1191354 : ℝ))) (x := ((60611/2443319 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg44 : ((1434449612392889669/50000000000000000000 : ℝ)) ≤ log ((8572569/8330125 : ℝ)) ∧ log ((8572569/8330125 : ℝ)) ≤ ((2868899224785779339/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((8572569/8330125 : ℝ))) (x := ((121222/8451347 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg45 : ((843995936762902931/100000000000000000000 : ℝ)) ≤ log ((77697/77044 : ℝ)) ∧ log ((77697/77044 : ℝ)) ≤ ((210998984190725733/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((77697/77044 : ℝ))) (x := ((653/154741 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg46 : ((31742210011000192073/20000000000000000000 : ℝ)) ≤ log ((3056/625 : ℝ)) ∧ log ((3056/625 : ℝ)) ≤ ((79355525027500517603/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3056/625 : ℝ))) (x := ((2431/3681 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg47 : ((126589039921449377/5000000000000000000 : ℝ)) ≤ log ((40/39 : ℝ)) ∧ log ((40/39 : ℝ)) ≤ ((2531780798428987541/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((40/39 : ℝ))) (x := ((1/79 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg48 : ((20822728073377599919/25000000000000000000 : ℝ)) ≤ log ((23/10 : ℝ)) ∧ log ((23/10 : ℝ)) ≤ ((20822728073377609781/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((23/10 : ℝ))) (x := ((13/33 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg49 : ((23500181462286777177/50000000000000000000 : ℝ)) ≤ log ((((8/5 : ℝ)) / ((1 : ℝ)))) ∧ log ((((8/5 : ℝ)) / ((1 : ℝ)))) ≤ ((47000362924573579721/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((8/5 : ℝ)) / ((1 : ℝ))))) (x := ((3/13 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg50 : ((69314718055994529723/100000000000000000000 : ℝ)) ≤ log ((2 : ℝ)) ∧ log ((2 : ℝ)) ≤ ((69314718055994570199/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((2 : ℝ))) (x := ((1/3 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg51 : ((23500181462286777177/50000000000000000000 : ℝ)) ≤ log ((8/5 : ℝ)) ∧ log ((8/5 : ℝ)) ≤ ((47000362924573579721/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((8/5 : ℝ))) (x := ((3/13 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lg52 : ((-3506890789400140833/50000000000000000000 : ℝ)) ≤ log ((62500/67041 : ℝ)) ∧ log ((62500/67041 : ℝ)) ≤ ((-1402756315760056333/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1:ℝ) / ((62500/67041 : ℝ)))) (x := ((4541/129541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 50
  have h1 : log ((62500/67041 : ℝ)) = -log ((1:ℝ) / ((62500/67041 : ℝ))) := by
    rw [show ((1:ℝ) / ((62500/67041 : ℝ))) = ((62500/67041 : ℝ))⁻¹ by field_simp]
    rw [Real.log_inv]
    ring
  constructor <;> rw [h1] <;> linarith [h.1, h.2]


set_option maxHeartbeats 2000000 in
/-- `∫ log (((19673/7275 : ℝ)) - t) / t` on `[(9373/7275 : ℝ), (14626/11125 : ℝ)]`, upper bound: 6 series terms about `(8427151/6474750 : ℝ)`,
ratio `(2/213 : ℝ)`, margin 1.33e-16. -/
private theorem xa1 :
    ∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t ≤ ((342045036407750003/50000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((9373/7275 : ℝ)) ((14626/11125 : ℝ)), |(t - ((8427151/6474750 : ℝ))) / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ)))| ≤ ((2/213 : ℝ)) := by
    intro t ht
    have h1 : |t - ((8427151/6474750 : ℝ))| ≤ ((85181/6474750 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ)))]
    have h2 : |t - ((8427151/6474750 : ℝ))| / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) ≤ ((85181/6474750 : ℝ)) / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((85181/6474750 : ℝ)) / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) ≤ ((2/213 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((9373/7275 : ℝ))) (b := ((14626/11125 : ℝ))) (al := ((19673/7275 : ℝ))) (m := ((8427151/6474750 : ℝ)))
    (r := ((2/213 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have h2 : (∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((2/213 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((2/213 : ℝ)))) = ((128/19704257572444299 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) + ((128/19704257572444299 : ℝ))) * log (((14626/11125 : ℝ)) / ((9373/7275 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), (t - ((8427151/6474750 : ℝ))) ^ (i + 1) / t) =
      (log (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) + ((464542110900805782608923394548989884946691607/762074628291345914271674680744293522364107540 : ℝ))) * log (((14626/11125 : ℝ)) / ((9373/7275 : ℝ))) + ((-1302922203524169244552731257458/105729510864947161541926148120025 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9373/7275 : ℝ))) (b := ((14626/11125 : ℝ))) (m := ((8427151/6474750 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t)) ≤
      (log (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) + ((128/19704257572444299 : ℝ))) * log (((14626/11125 : ℝ)) / ((9373/7275 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), (t - ((8427151/6474750 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((9373/7275 : ℝ))..((14626/11125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((14626/11125 : ℝ)) / ((9373/7275 : ℝ))) := le_trans (by norm_num) lg2.1
  have hmono : (log (((19673/7275 : ℝ)) - ((8427151/6474750 : ℝ))) + ((464542110900805782608923394548989884946691607/762074628291345914271674680744293522364107540 : ℝ))) * log (((14626/11125 : ℝ)) / ((9373/7275 : ℝ))) ≤
      ((3612005580739754704376974119625970949056479852223027845691671237/3810373141456729571358373403721467611820537700000000000000000000 : ℝ)) * ((2021653608966299019/100000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg2.2 (by linarith [lg1.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg1.2]
  have hnum : ((3612005580739754704376974119625970949056479852223027845691671237/3810373141456729571358373403721467611820537700000000000000000000 : ℝ)) * ((2021653608966299019/100000000000000000000 : ℝ)) + ((-1302922203524169244552731257458/105729510864947161541926148120025 : ℝ)) ≤ ((342045036407750003/50000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-412/291 : ℝ))) / t` on `[(31209/11125 : ℝ), (824/291 : ℝ)]`, upper bound: 6 series terms about `(18248819/6474750 : ℝ)`,
ratio `(2/213 : ℝ)`, margin 6.16e-17. -/
private theorem xa2 :
    ((315855445195192721/100000000000000000000 : ℝ)) ≥ ∫ t in ((31209/11125 : ℝ))..((824/291 : ℝ)), log (t + ((-412/291 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((31209/11125 : ℝ)) ((824/291 : ℝ)), |(t - ((18248819/6474750 : ℝ))) / ((31209/22250 : ℝ))| ≤ ((2/213 : ℝ)) := by
    intro t ht
    have h1 : |t - ((18248819/6474750 : ℝ))| ≤ ((85181/6474750 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((31209/22250 : ℝ)))]
    have h2 : |t - ((18248819/6474750 : ℝ))| / ((31209/22250 : ℝ)) ≤ ((85181/6474750 : ℝ)) / ((31209/22250 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((85181/6474750 : ℝ)) / ((31209/22250 : ℝ)) ≤ ((2/213 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((31209/11125 : ℝ))) (b := ((824/291 : ℝ))) (γ := ((-412/291 : ℝ)))
    (c := ((18248819/6474750 : ℝ))) (σ := ((31209/22250 : ℝ))) (r := ((2/213 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((31209/22250 : ℝ)) * log (((824/291 : ℝ)) / ((31209/11125 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((31209/22250 : ℝ)) ^ (i + 1))) *
        (∫ t in ((31209/11125 : ℝ))..((824/291 : ℝ)), (t - ((18248819/6474750 : ℝ))) ^ (i + 1) / t) =
      (log ((31209/22250 : ℝ)) + ((-798749329768537837774088459825083/28194536230652576411180306165340 : ℝ))) * log (((824/291 : ℝ)) / ((31209/11125 : ℝ))) + ((27962915246777700041040963748258/105729510864947161541926148120025 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((31209/11125 : ℝ))) (b := ((824/291 : ℝ))) (m := ((18248819/6474750 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((2/213 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((2/213 : ℝ)))) = ((128/19704257572444299 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-3946046497204382591717493735483495977416389716845673/140972681153262882055901530826700000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((31209/22250 : ℝ)) + ((-798749329768537837774088459825083/28194536230652576411180306165340 : ℝ))) * log (((824/291 : ℝ)) / ((31209/11125 : ℝ))) ≤ ((-3946046497204382591717493735483495977416389716845673/140972681153262882055901530826700000000000000000000 : ℝ)) * ((466778801670761729/50000000000000000000 : ℝ)) := by
    have h1 : (log ((31209/22250 : ℝ)) + ((-798749329768537837774088459825083/28194536230652576411180306165340 : ℝ))) * log (((824/291 : ℝ)) / ((31209/11125 : ℝ))) ≤ (log ((31209/22250 : ℝ)) + ((-798749329768537837774088459825083/28194536230652576411180306165340 : ℝ))) * ((466778801670761729/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg3.1 (by linarith [lg1.2])
    have h2 : (log ((31209/22250 : ℝ)) + ((-798749329768537837774088459825083/28194536230652576411180306165340 : ℝ))) * ((466778801670761729/50000000000000000000 : ℝ)) ≤ ((-3946046497204382591717493735483495977416389716845673/140972681153262882055901530826700000000000000000000 : ℝ)) * ((466778801670761729/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg1.2]) (by norm_num)
    linarith
  have hE : ((128/19704257572444299 : ℝ)) * log (((824/291 : ℝ)) / ((31209/11125 : ℝ))) ≤ ((128/19704257572444299 : ℝ)) * ((933557603341523459/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg3.2 (by norm_num)
  have hnum : ((-3946046497204382591717493735483495977416389716845673/140972681153262882055901530826700000000000000000000 : ℝ)) * ((466778801670761729/50000000000000000000 : ℝ)) + ((27962915246777700041040963748258/105729510864947161541926148120025 : ℝ)) + ((128/19704257572444299 : ℝ)) * ((933557603341523459/100000000000000000000 : ℝ)) ≤ ((315855445195192721/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((6592/2225 : ℝ)) - t) / t` on `[(14626/11125 : ℝ), (9724/7275 : ℝ)]`, upper bound: 5 series terms about `(4291673/3237375 : ℝ)`,
ratio `(1/149 : ℝ)`, margin 1.57e-15. -/
private theorem xa3 :
    ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / t ≤ ((50975620539588899/6250000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((14626/11125 : ℝ)) ((9724/7275 : ℝ)), |(t - ((4291673/3237375 : ℝ))) / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ)))| ≤ ((1/149 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4291673/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ)))]
    have h2 : |t - ((4291673/3237375 : ℝ))| / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((35507/3237375 : ℝ)) / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((1/149 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (al := ((6592/2225 : ℝ))) (m := ((4291673/3237375 : ℝ)))
    (r := ((1/149 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have h2 : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/149 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((1/149 : ℝ)))) = ((1/10869086810852 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) + ((1/10869086810852 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) + ((211661788809875951714883603654606211053066923569/340804582161709471488755964919433882742455777730 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) + ((-9666966900415450619765655134444941/940662048502843826245809146097121575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (m := ((4291673/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t)) ≤
      (log (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) + ((1/10869086810852 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) := le_trans (by norm_num) lg5.1
  have hmono : (log (((6592/2225 : ℝ)) - ((4291673/3237375 : ℝ))) + ((211661788809875951714883603654606211053066923569/340804582161709471488755964919433882742455777730 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) ≤
      ((3796392368745471182280993319090381023721071084006657475303358451799/3408045821617094714887559649194338827424557777300000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg5.2 (by linarith [lg4.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg4.2]
  have hnum : ((3796392368745471182280993319090381023721071084006657475303358451799/3408045821617094714887559649194338827424557777300000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) + ((-9666966900415450619765655134444941/940662048502843826245809146097121575 : ℝ)) ≤ ((50975620539588899/6250000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((309/125 : ℝ)) - t) / t` on `[(14626/11125 : ℝ), (9724/7275 : ℝ)]`, upper bound: 6 series terms about `(4291673/3237375 : ℝ)`,
ratio `(2/209 : ℝ)`, margin 1.23e-16. -/
private theorem xa4 :
    ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / t ≤ ((113002777651972233/50000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((14626/11125 : ℝ)) ((9724/7275 : ℝ)), |(t - ((4291673/3237375 : ℝ))) / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ)))| ≤ ((2/209 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4291673/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((309/125 : ℝ)) - ((4291673/3237375 : ℝ)))]
    have h2 : |t - ((4291673/3237375 : ℝ))| / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((35507/3237375 : ℝ)) / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((2/209 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (al := ((309/125 : ℝ))) (m := ((4291673/3237375 : ℝ)))
    (r := ((2/209 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have h2 : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((2/209 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((2/209 : ℝ)))) = ((128/17252342133979887 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) + ((128/17252342133979887 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) + ((5471731925423081523423440840134637892088392970541/9579769016829040822586686022733842546082857220480 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) + ((-617244406869982576758361162629289367947/65308331714213770308982462623528081025600 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (m := ((4291673/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t)) ≤
      (log (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) + ((128/17252342133979887 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) := le_trans (by norm_num) lg5.1
  have hmono : (log (((309/125 : ℝ)) - ((4291673/3237375 : ℝ))) + ((5471731925423081523423440840134637892088392970541/9579769016829040822586686022733842546082857220480 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) ≤
      ((1059381946022254634823115096048074269322517008769936752539510052497/1496838908879537628529169691052162897825446440700000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg5.2 (by linarith [lg6.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg6.2]
  have hnum : ((1059381946022254634823115096048074269322517008769936752539510052497/1496838908879537628529169691052162897825446440700000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) + ((-617244406869982576758361162629289367947/65308331714213770308982462623528081025600 : ℝ)) ≤ ((113002777651972233/50000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((19673/7275 : ℝ)) - t) / t` on `[(14626/11125 : ℝ), (9724/7275 : ℝ)]`, upper bound: 6 series terms about `(4291673/3237375 : ℝ)`,
ratio `(3/377 : ℝ)`, margin 3.43e-17. -/
private theorem xa5 :
    ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / t ≤ ((531214208219678491/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((14626/11125 : ℝ)) ((9724/7275 : ℝ)), |(t - ((4291673/3237375 : ℝ))) / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ)))| ≤ ((3/377 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4291673/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ)))]
    have h2 : |t - ((4291673/3237375 : ℝ))| / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((35507/3237375 : ℝ)) / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) ≤ ((3/377 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (al := ((19673/7275 : ℝ))) (m := ((4291673/3237375 : ℝ)))
    (r := ((3/377 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have h2 : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((3/377 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((3/377 : ℝ)))) = ((2187/1073790861145545686 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) + ((2187/1073790861145545686 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) + ((78204870908868640942055838625928451484555947683004942719113/127251384318037289044716250750735532745460647666257307279360 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) + ((-18076925583645069488199997235339241665327/1777600121064764125066146950798169288806400 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((14626/11125 : ℝ))) (b := ((9724/7275 : ℝ))) (m := ((4291673/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t)) ≤
      (log (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) + ((2187/1073790861145545686 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), (t - ((4291673/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((14626/11125 : ℝ))..((9724/7275 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) := le_trans (by norm_num) lg5.1
  have hmono : (log (((19673/7275 : ℝ)) - ((4291673/3237375 : ℝ))) + ((78204870908868640942055838625928451484555947683004942719113/127251384318037289044716250750735532745460647666257307279360 : ℝ))) * log (((9724/7275 : ℝ)) / ((14626/11125 : ℝ))) ≤
      ((290660723622131981374703157140458787541093937552756586378230157716854565237/310672324995208225206826784059412921741847284341448504100000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg5.2 (by linarith [lg7.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg7.2]
  have hnum : ((290660723622131981374703157140458787541093937552756586378230157716854565237/310672324995208225206826784059412921741847284341448504100000000000000000000 : ℝ)) * ((165473045998651771/10000000000000000000 : ℝ)) + ((-18076925583645069488199997235339241665327/1777600121064764125066146950798169288806400 : ℝ)) ≤ ((531214208219678491/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-103/89 : ℝ))) / t` on `[(20249/7275 : ℝ), (31209/11125 : ℝ)]`, upper bound: 5 series terms about `(9046312/3237375 : ℝ)`,
ratio `(1/149 : ℝ)`, margin 7.45e-16. -/
private theorem xa6 :
    ((386906371499032369/100000000000000000000 : ℝ)) ≥ ∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), log (t + ((-103/89 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((20249/7275 : ℝ)) ((31209/11125 : ℝ)), |(t - ((9046312/3237375 : ℝ))) / ((5299687/3237375 : ℝ))| ≤ ((1/149 : ℝ)) := by
    intro t ht
    have h1 : |t - ((9046312/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((5299687/3237375 : ℝ)))]
    have h2 : |t - ((9046312/3237375 : ℝ))| / ((5299687/3237375 : ℝ)) ≤ ((35507/3237375 : ℝ)) / ((5299687/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / ((5299687/3237375 : ℝ)) ≤ ((1/149 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (γ := ((-103/89 : ℝ)))
    (c := ((9046312/3237375 : ℝ))) (σ := ((5299687/3237375 : ℝ))) (r := ((1/149 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have hclosed : log ((5299687/3237375 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) +
      ∑ i ∈ Finset.range 5, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((5299687/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), (t - ((9046312/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((5299687/3237375 : ℝ)) + ((-617217417263197905166765110675109496/62710803233522921749720609739808105 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) + ((72678065494697320482258882264375766/940662048502843826245809146097121575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (m := ((9046312/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/149 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((1/149 : ℝ)))) = ((1/10869086810852 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-11726164127995740911921030301629189065400531522192536177/1254216064670458434994412194796162100000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((5299687/3237375 : ℝ)) + ((-617217417263197905166765110675109496/62710803233522921749720609739808105 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((-11726164127995740911921030301629189065400531522192536177/1254216064670458434994412194796162100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) := by
    have h1 : (log ((5299687/3237375 : ℝ)) + ((-617217417263197905166765110675109496/62710803233522921749720609739808105 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ (log ((5299687/3237375 : ℝ)) + ((-617217417263197905166765110675109496/62710803233522921749720609739808105 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg8.1 (by linarith [lg4.2])
    have h2 : (log ((5299687/3237375 : ℝ)) + ((-617217417263197905166765110675109496/62710803233522921749720609739808105 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) ≤ ((-11726164127995740911921030301629189065400531522192536177/1254216064670458434994412194796162100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg4.2]) (by norm_num)
    linarith
  have hE : ((1/10869086810852 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((1/10869086810852 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg8.2 (by norm_num)
  have hnum : ((-11726164127995740911921030301629189065400531522192536177/1254216064670458434994412194796162100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) + ((72678065494697320482258882264375766/940662048502843826245809146097121575 : ℝ)) + ((1/10869086810852 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) ≤ ((386906371499032369/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-206/125 : ℝ))) / t` on `[(20249/7275 : ℝ), (31209/11125 : ℝ)]`, upper bound: 6 series terms about `(9046312/3237375 : ℝ)`,
ratio `(2/209 : ℝ)`, margin 5.83e-17. -/
private theorem xa7 :
    ((53593580879545891/50000000000000000000 : ℝ)) ≥ ∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), log (t + ((-206/125 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((20249/7275 : ℝ)) ((31209/11125 : ℝ)), |(t - ((9046312/3237375 : ℝ))) / ((3711118/3237375 : ℝ))| ≤ ((2/209 : ℝ)) := by
    intro t ht
    have h1 : |t - ((9046312/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((3711118/3237375 : ℝ)))]
    have h2 : |t - ((9046312/3237375 : ℝ))| / ((3711118/3237375 : ℝ)) ≤ ((35507/3237375 : ℝ)) / ((3711118/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / ((3711118/3237375 : ℝ)) ≤ ((2/209 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (γ := ((-206/125 : ℝ)))
    (c := ((9046312/3237375 : ℝ))) (σ := ((3711118/3237375 : ℝ))) (r := ((2/209 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((3711118/3237375 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((3711118/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), (t - ((9046312/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((3711118/3237375 : ℝ)) + ((-14539925651830336236980328765447773525284/204088536606918032215570195698525253205 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) + ((9131174605495177067912182056903386952543/16327082928553442577245615655882020256400 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (m := ((9046312/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((2/209 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((2/209 : ℝ)))) = ((128/17252342133979887 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-290241064127299209967199198507368989259581314235956146989689/4081770732138360644311403913970505064100000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((3711118/3237375 : ℝ)) + ((-14539925651830336236980328765447773525284/204088536606918032215570195698525253205 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((-290241064127299209967199198507368989259581314235956146989689/4081770732138360644311403913970505064100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) := by
    have h1 : (log ((3711118/3237375 : ℝ)) + ((-14539925651830336236980328765447773525284/204088536606918032215570195698525253205 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ (log ((3711118/3237375 : ℝ)) + ((-14539925651830336236980328765447773525284/204088536606918032215570195698525253205 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg8.1 (by linarith [lg6.2])
    have h2 : (log ((3711118/3237375 : ℝ)) + ((-14539925651830336236980328765447773525284/204088536606918032215570195698525253205 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) ≤ ((-290241064127299209967199198507368989259581314235956146989689/4081770732138360644311403913970505064100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg6.2]) (by norm_num)
    linarith
  have hE : ((128/17252342133979887 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((128/17252342133979887 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg8.2 (by norm_num)
  have hnum : ((-290241064127299209967199198507368989259581314235956146989689/4081770732138360644311403913970505064100000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) + ((9131174605495177067912182056903386952543/16327082928553442577245615655882020256400 : ℝ)) + ((128/17252342133979887 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) ≤ ((53593580879545891/50000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-412/291 : ℝ))) / t` on `[(20249/7275 : ℝ), (31209/11125 : ℝ)]`, upper bound: 6 series terms about `(9046312/3237375 : ℝ)`,
ratio `(3/377 : ℝ)`, margin 1.63e-17. -/
private theorem xa8 :
    ((31498023980855973/12500000000000000000 : ℝ)) ≥ ∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), log (t + ((-412/291 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((20249/7275 : ℝ)) ((31209/11125 : ℝ)), |(t - ((9046312/3237375 : ℝ))) / ((1487604/1079125 : ℝ))| ≤ ((3/377 : ℝ)) := by
    intro t ht
    have h1 : |t - ((9046312/3237375 : ℝ))| ≤ ((35507/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((1487604/1079125 : ℝ)))]
    have h2 : |t - ((9046312/3237375 : ℝ))| / ((1487604/1079125 : ℝ)) ≤ ((35507/3237375 : ℝ)) / ((1487604/1079125 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((35507/3237375 : ℝ)) / ((1487604/1079125 : ℝ)) ≤ ((3/377 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (γ := ((-412/291 : ℝ)))
    (c := ((9046312/3237375 : ℝ))) (σ := ((1487604/1079125 : ℝ))) (r := ((3/377 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((1487604/1079125 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((1487604/1079125 : ℝ)) ^ (i + 1))) *
        (∫ t in ((20249/7275 : ℝ))..((31209/11125 : ℝ)), (t - ((9046312/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((1487604/1079125 : ℝ)) + ((-853067337542720950926508523120910793372/28932293637121811931415152193980619935 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) + ((25715138837737967428845987577633282710947/111100007566547757816634184424885580550400 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((20249/7275 : ℝ))) (b := ((31209/11125 : ℝ))) (m := ((9046312/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((3/377 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((3/377 : ℝ)))) = ((2187/1073790861145545686 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-16875592025956906594053897550437892190266926435618645977441/578645872742436238628303043879612398700000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((1487604/1079125 : ℝ)) + ((-853067337542720950926508523120910793372/28932293637121811931415152193980619935 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((-16875592025956906594053897550437892190266926435618645977441/578645872742436238628303043879612398700000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) := by
    have h1 : (log ((1487604/1079125 : ℝ)) + ((-853067337542720950926508523120910793372/28932293637121811931415152193980619935 : ℝ))) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ (log ((1487604/1079125 : ℝ)) + ((-853067337542720950926508523120910793372/28932293637121811931415152193980619935 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg8.1 (by linarith [lg7.2])
    have h2 : (log ((1487604/1079125 : ℝ)) + ((-853067337542720950926508523120910793372/28932293637121811931415152193980619935 : ℝ))) * ((12265765851543537/1562500000000000000 : ℝ)) ≤ ((-16875592025956906594053897550437892190266926435618645977441/578645872742436238628303043879612398700000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg7.2]) (by norm_num)
    linarith
  have hE : ((2187/1073790861145545686 : ℝ)) * log (((31209/11125 : ℝ)) / ((20249/7275 : ℝ))) ≤ ((2187/1073790861145545686 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg8.2 (by norm_num)
  have hnum : ((-16875592025956906594053897550437892190266926435618645977441/578645872742436238628303043879612398700000000000000000000 : ℝ)) * ((12265765851543537/1562500000000000000 : ℝ)) + ((25715138837737967428845987577633282710947/111100007566547757816634184424885580550400 : ℝ)) + ((2187/1073790861145545686 : ℝ)) * ((785009014498786369/100000000000000000000 : ℝ)) ≤ ((31498023980855973/12500000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(9724/7275 : ℝ), (184/125 : ℝ)]`, lower bound: 8 series terms about `(51082/36375 : ℝ)`,
ratio `(2/71 : ℝ)`, margin 1.11e-15. -/
private theorem xa9 :
    ((2114307893285175541/25000000000000000000 : ℝ)) ≤ ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((9724/7275 : ℝ)) ((184/125 : ℝ)), |(t - ((51082/36375 : ℝ))) / ((87457/36375 : ℝ))| ≤ ((2/71 : ℝ)) := by
    intro t ht
    have h1 : |t - ((51082/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((87457/36375 : ℝ)))]
    have h2 : |t - ((51082/36375 : ℝ))| / ((87457/36375 : ℝ)) ≤ ((2462/36375 : ℝ)) / ((87457/36375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / ((87457/36375 : ℝ)) ≤ ((2/71 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((51082/36375 : ℝ))) (σ := ((87457/36375 : ℝ))) (r := ((2/71 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have hclosed : log ((87457/36375 : ℝ)) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) +
      ∑ i ∈ Finset.range 8, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((87457/36375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) =
      (log ((87457/36375 : ℝ)) + ((-104864177087307185047246546221819768243592/119791127091185961814404890167643013216035 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) + ((353827627484971206624180076401282463006408/4192689448191508663504171155867505462561225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (m := ((51082/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((2/71 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((2/71 : ℝ)))) = ((512/44556993655957509 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((4488962664519780880176244934624604527674547709916758248061/2395822541823719236288097803352860264320700000000000000000000 : ℝ)) := by norm_num
  have hmono : ((4488962664519780880176244934624604527674547709916758248061/2395822541823719236288097803352860264320700000000000000000000 : ℝ)) * ((9646877691036377877/100000000000000000000 : ℝ)) ≤ (log ((87457/36375 : ℝ)) + ((-104864177087307185047246546221819768243592/119791127091185961814404890167643013216035 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) := by
    have h1 : ((4488962664519780880176244934624604527674547709916758248061/2395822541823719236288097803352860264320700000000000000000000 : ℝ)) ≤ log ((87457/36375 : ℝ)) + ((-104864177087307185047246546221819768243592/119791127091185961814404890167643013216035 : ℝ)) := by linarith [lg9.1]
    exact mul_le_mul h1 lg10.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((512/44556993655957509 : ℝ)) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) ≤ ((512/44556993655957509 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg10.2 (by norm_num)
  have hnum : ((2114307893285175541/25000000000000000000 : ℝ)) ≤ ((4488962664519780880176244934624604527674547709916758248061/2395822541823719236288097803352860264320700000000000000000000 : ℝ)) * ((9646877691036377877/100000000000000000000 : ℝ)) + ((353827627484971206624180076401282463006408/4192689448191508663504171155867505462561225 : ℝ)) - ((512/44556993655957509 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((64/25 : ℝ)) - t) / t` on `[(9724/7275 : ℝ), (184/125 : ℝ)]`, upper bound: 10 series terms about `(51082/36375 : ℝ)`,
ratio `(14/239 : ℝ)`, margin 2.86e-15. -/
private theorem xa10 :
    ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / t ≤ ((139939316377239377/10000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((9724/7275 : ℝ)) ((184/125 : ℝ)), |(t - ((51082/36375 : ℝ))) / (((64/25 : ℝ)) - ((51082/36375 : ℝ)))| ≤ ((14/239 : ℝ)) := by
    intro t ht
    have h1 : |t - ((51082/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((64/25 : ℝ)) - ((51082/36375 : ℝ)))]
    have h2 : |t - ((51082/36375 : ℝ))| / (((64/25 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((2462/36375 : ℝ)) / (((64/25 : ℝ)) - ((51082/36375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / (((64/25 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((14/239 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (al := ((64/25 : ℝ))) (m := ((51082/36375 : ℝ)))
    (r := ((14/239 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 10
  have h2 : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((14/239 : ℝ) : ℝ) ^ (10 + 1) / (1 - ((14/239 : ℝ)))) = ((4049565169664/136823762099534649414660225 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((64/25 : ℝ)) - ((51082/36375 : ℝ))) + ((4049565169664/136823762099534649414660225 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) =
      (log (((64/25 : ℝ)) - ((51082/36375 : ℝ))) + ((55165703490359598828132846002497264655469486653733014569426837184652479/128964463706153015041320780369743772971101584177347641851805222191252600 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) + ((-68857642992965089627001296089908276035334572373/1670096667588392922782939060836542327895023054225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (m := ((51082/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((64/25 : ℝ)) - ((51082/36375 : ℝ))) + ((4049565169664/136823762099534649414660225 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) := le_trans (by norm_num) lg10.1
  have hmono : (log (((64/25 : ℝ)) - ((51082/36375 : ℝ))) + ((55165703490359598828132846002497264655469486653733014569426837184652479/128964463706153015041320780369743772971101584177347641851805222191252600 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) ≤
      ((36912930676275960655749914445379323307282035449383501845101793469497671583701955029733283/64482231853076507520660390184871886485550792088673820925902611095626300000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg10.2 (by linarith [lg11.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg11.2]
  have hnum : ((36912930676275960655749914445379323307282035449383501845101793469497671583701955029733283/64482231853076507520660390184871886485550792088673820925902611095626300000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) + ((-68857642992965089627001296089908276035334572373/1670096667588392922782939060836542327895023054225 : ℝ)) ≤ ((139939316377239377/10000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((6592/2225 : ℝ)) - t) / t` on `[(9724/7275 : ℝ), (184/125 : ℝ)]`, upper bound: 9 series terms about `(51082/36375 : ℝ)`,
ratio `(1/23 : ℝ)`, margin 2.46e-15. -/
private theorem xa11 :
    ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / t ≤ ((4283511058786846047/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((9724/7275 : ℝ)) ((184/125 : ℝ)), |(t - ((51082/36375 : ℝ))) / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ)))| ≤ ((1/23 : ℝ)) := by
    intro t ht
    have h1 : |t - ((51082/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((6592/2225 : ℝ)) - ((51082/36375 : ℝ)))]
    have h2 : |t - ((51082/36375 : ℝ))| / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((2462/36375 : ℝ)) / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((1/23 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (al := ((6592/2225 : ℝ))) (m := ((51082/36375 : ℝ)))
    (r := ((1/23 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 9
  have h2 : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/23 : ℝ) : ℝ) ^ (9 + 1) / (1 - ((1/23 : ℝ)))) = ((1/39625358552186 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) + ((1/39625358552186 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 9, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) =
      (log (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) + ((12424268846062715756747472390031695456217388642161659063167688897800409743/18770665642299966045376519593794271472771920219794725638377119456207515960 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) + ((-26186401642045876359715950493180718272886939397830535949408732/410345538986809502032436360798087511023519977494305005183142475 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (m := ((51082/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t)) ≤
      (log (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) + ((1/39625358552186 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 9, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) := le_trans (by norm_num) lg10.1
  have hmono : (log (((6592/2225 : ℝ)) - ((51082/36375 : ℝ))) + ((12424268846062715756747472390031695456217388642161659063167688897800409743/18770665642299966045376519593794271472771920219794725638377119456207515960 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) ≤
      ((10375910363983152392419578056000950732609765239608828115212017432287702278769827789516362363/9385332821149983022688259796897135736385960109897362819188559728103757980000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg10.2 (by linarith [lg12.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg12.2]
  have hnum : ((10375910363983152392419578056000950732609765239608828115212017432287702278769827789516362363/9385332821149983022688259796897135736385960109897362819188559728103757980000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) + ((-26186401642045876359715950493180718272886939397830535949408732/410345538986809502032436360798087511023519977494305005183142475 : ℝ)) ≤ ((4283511058786846047/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((309/125 : ℝ)) - t) / t` on `[(9724/7275 : ℝ), (184/125 : ℝ)]`, upper bound: 10 series terms about `(51082/36375 : ℝ)`,
ratio `(22/347 : ℝ)`, margin 6.85e-15. -/
private theorem xa12 :
    ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / t ≤ ((635155962689049543/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((9724/7275 : ℝ)) ((184/125 : ℝ)), |(t - ((51082/36375 : ℝ))) / (((309/125 : ℝ)) - ((51082/36375 : ℝ)))| ≤ ((22/347 : ℝ)) := by
    intro t ht
    have h1 : |t - ((51082/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((309/125 : ℝ)) - ((51082/36375 : ℝ)))]
    have h2 : |t - ((51082/36375 : ℝ))| / (((309/125 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((2462/36375 : ℝ)) / (((309/125 : ℝ)) - ((51082/36375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / (((309/125 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((22/347 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (al := ((309/125 : ℝ))) (m := ((51082/36375 : ℝ)))
    (r := ((22/347 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 10
  have h2 : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((22/347 : ℝ) : ℝ) ^ (10 + 1) / (1 - ((22/347 : ℝ)))) = ((584318301411328/8225799297515468758758840925 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((309/125 : ℝ)) - ((51082/36375 : ℝ))) + ((584318301411328/8225799297515468758758840925 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((309/125 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) =
      (log (((309/125 : ℝ)) - ((51082/36375 : ℝ))) + ((-9816916860558677348569545165718795623405151327565744536206359847142466404/4045529839732793772808648401003061096722759700827409668160316303206429130475 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) + ((207399162834680094405741570833840697795801737824/774600651817953996409940777068063864029668487167025 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (m := ((51082/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t)) ≤
      (log (((309/125 : ℝ)) - ((51082/36375 : ℝ))) + ((584318301411328/8225799297515468758758840925 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((309/125 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((309/125 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) := le_trans (by norm_num) lg10.1
  have hmono : (log (((309/125 : ℝ)) - ((51082/36375 : ℝ))) + ((-9816916860558677348569545165718795623405151327565744536206359847142466404/4045529839732793772808648401003061096722759700827409668160316303206429130475 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) ≤
      ((204105286850846056530663452507564339914772247510511232706126960423428433940455736684689939667/3236423871786235018246918720802448877378207760661927734528253042565143304380000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg10.2 (by linarith [lg13.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg13.2]
  have hnum : ((204105286850846056530663452507564339914772247510511232706126960423428433940455736684689939667/3236423871786235018246918720802448877378207760661927734528253042565143304380000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) + ((207399162834680094405741570833840697795801737824/774600651817953996409940777068063864029668487167025 : ℝ)) ≤ ((635155962689049543/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((19673/7275 : ℝ)) - t) / t` on `[(9724/7275 : ℝ), (184/125 : ℝ)]`, upper bound: 10 series terms about `(51082/36375 : ℝ)`,
ratio `(5/96 : ℝ)`, margin 7.81e-16. -/
private theorem xa13 :
    ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t ≤ ((2533791799996067737/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((9724/7275 : ℝ)) ((184/125 : ℝ)), |(t - ((51082/36375 : ℝ))) / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ)))| ≤ ((5/96 : ℝ)) := by
    intro t ht
    have h1 : |t - ((51082/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((19673/7275 : ℝ)) - ((51082/36375 : ℝ)))]
    have h2 : |t - ((51082/36375 : ℝ))| / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((2462/36375 : ℝ)) / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) ≤ ((5/96 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (al := ((19673/7275 : ℝ))) (m := ((51082/36375 : ℝ)))
    (r := ((5/96 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 10
  have h2 : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((5/96 : ℝ) : ℝ) ^ (10 + 1) / (1 - ((5/96 : ℝ)))) = ((48828125/6049976987522659516416 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) + ((48828125/6049976987522659516416 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) =
      (log (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) + ((53688604957146064949925579837190231654874085870357469177233326803/85838609154805016203385423478384098168879417197067616116791050240 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) + ((-111395823906086920321644037305674387460824473691384/1847353851687461372517600602729263323344260757025675 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((9724/7275 : ℝ))) (b := ((184/125 : ℝ))) (m := ((51082/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t)) ≤
      (log (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) + ((48828125/6049976987522659516416 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) -
      ∑ i ∈ Finset.range 10, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), (t - ((51082/36375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((9724/7275 : ℝ))..((184/125 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) := le_trans (by norm_num) lg10.1
  have hmono : (log (((19673/7275 : ℝ)) - ((51082/36375 : ℝ))) + ((53688604957146064949925579837190231654874085870357469177233326803/85838609154805016203385423478384098168879417197067616116791050240 : ℝ))) * log (((184/125 : ℝ)) / ((9724/7275 : ℝ))) ≤
      ((1453426733010496721938803395734759264693940296861882164213405810872734836846407/1637241538139438938205440969054872477891529411259987184844800000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg10.2 (by linarith [lg14.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg14.2]
  have hnum : ((1453426733010496721938803395734759264693940296861882164213405810872734836846407/1637241538139438938205440969054872477891529411259987184844800000000000000000000 : ℝ)) * ((4823438845518188939/50000000000000000000 : ℝ)) + ((-111395823906086920321644037305674387460824473691384/1847353851687461372517600602729263323344260757025675 : ℝ)) ≤ ((2533791799996067737/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-103/89 : ℝ))) / t` on `[(331/125 : ℝ), (20249/7275 : ℝ)]`, upper bound: 9 series terms about `(98783/36375 : ℝ)`,
ratio `(1/23 : ℝ)`, margin 1.27e-15. -/
private theorem xa14 :
    ((2208521087573607581/100000000000000000000 : ℝ)) ≥ ∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), log (t + ((-103/89 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((331/125 : ℝ)) ((20249/7275 : ℝ)), |(t - ((98783/36375 : ℝ))) / ((5045062/3237375 : ℝ))| ≤ ((1/23 : ℝ)) := by
    intro t ht
    have h1 : |t - ((98783/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((5045062/3237375 : ℝ)))]
    have h2 : |t - ((98783/36375 : ℝ))| / ((5045062/3237375 : ℝ)) ≤ ((2462/36375 : ℝ)) / ((5045062/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / ((5045062/3237375 : ℝ)) ≤ ((1/23 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (γ := ((-103/89 : ℝ)))
    (c := ((98783/36375 : ℝ))) (σ := ((5045062/3237375 : ℝ))) (r := ((1/23 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 9
  have hclosed : log ((5045062/3237375 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) +
      ∑ i ∈ Finset.range 9, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((5045062/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), (t - ((98783/36375 : ℝ))) ^ (i + 1) / t) =
      (log ((5045062/3237375 : ℝ)) + ((-131477077685446930911195025220657729496049880413515217378981984229/2667897345539637651309300529887248325638631472724878255920875520 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) + ((516202890082587757000687510185055913158020531602149104557268808859/210096915961246465040607416728620805644042228477084162653768947200 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (m := ((98783/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/23 : ℝ) : ℝ) ^ (9 + 1) / (1 - ((1/23 : ℝ)))) = ((1/39625358552186 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-254479438854057123762953881250428947448478008896640745970608062622106453840925699/5210737003007104787713477597436031886012952095165777843595460000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((5045062/3237375 : ℝ)) + ((-131477077685446930911195025220657729496049880413515217378981984229/2667897345539637651309300529887248325638631472724878255920875520 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((-254479438854057123762953881250428947448478008896640745970608062622106453840925699/5210737003007104787713477597436031886012952095165777843595460000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) := by
    have h1 : (log ((5045062/3237375 : ℝ)) + ((-131477077685446930911195025220657729496049880413515217378981984229/2667897345539637651309300529887248325638631472724878255920875520 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ (log ((5045062/3237375 : ℝ)) + ((-131477077685446930911195025220657729496049880413515217378981984229/2667897345539637651309300529887248325638631472724878255920875520 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg15.1 (by linarith [lg12.2])
    have h2 : (log ((5045062/3237375 : ℝ)) + ((-131477077685446930911195025220657729496049880413515217378981984229/2667897345539637651309300529887248325638631472724878255920875520 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) ≤ ((-254479438854057123762953881250428947448478008896640745970608062622106453840925699/5210737003007104787713477597436031886012952095165777843595460000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg12.2]) (by norm_num)
    linarith
  have hE : ((1/39625358552186 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((1/39625358552186 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg15.2 (by norm_num)
  have hnum : ((-254479438854057123762953881250428947448478008896640745970608062622106453840925699/5210737003007104787713477597436031886012952095165777843595460000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) + ((516202890082587757000687510185055913158020531602149104557268808859/210096915961246465040607416728620805644042228477084162653768947200 : ℝ)) + ((1/39625358552186 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) ≤ ((2208521087573607581/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-206/125 : ℝ))) / t` on `[(331/125 : ℝ), (20249/7275 : ℝ)]`, upper bound: 10 series terms about `(98783/36375 : ℝ)`,
ratio `(22/347 : ℝ)`, margin 3.55e-15. -/
private theorem xa15 :
    ((8013733971606547/2500000000000000000 : ℝ)) ≥ ∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), log (t + ((-206/125 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((331/125 : ℝ)) ((20249/7275 : ℝ)), |(t - ((98783/36375 : ℝ))) / ((38837/36375 : ℝ))| ≤ ((22/347 : ℝ)) := by
    intro t ht
    have h1 : |t - ((98783/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((38837/36375 : ℝ)))]
    have h2 : |t - ((98783/36375 : ℝ))| / ((38837/36375 : ℝ)) ≤ ((2462/36375 : ℝ)) / ((38837/36375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / ((38837/36375 : ℝ)) ≤ ((22/347 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (γ := ((-206/125 : ℝ)))
    (c := ((98783/36375 : ℝ))) (σ := ((38837/36375 : ℝ))) (r := ((22/347 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 10
  have hclosed : log ((38837/36375 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) +
      ∑ i ∈ Finset.range 10, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((38837/36375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), (t - ((98783/36375 : ℝ))) ^ (i + 1) / t) =
      (log ((38837/36375 : ℝ)) + ((-40012979715747727363149678875335032866605869147227677/19672397506487720543744527671569875911864596499480 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) + ((157100288126057543146822226722277034474008451362517427/1549201303635907992819881554136127728059336974334050 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (m := ((98783/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((22/347 : ℝ) : ℝ) ^ (10 + 1) / (1 - ((22/347 : ℝ)))) = ((584318301411328/8225799297515468758758840925 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-20005845668741984080162286025620216749743791656408960988264126807664809/9836198753243860271872263835784937955932298249740000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((38837/36375 : ℝ)) + ((-40012979715747727363149678875335032866605869147227677/19672397506487720543744527671569875911864596499480 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((-20005845668741984080162286025620216749743791656408960988264126807664809/9836198753243860271872263835784937955932298249740000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) := by
    have h1 : (log ((38837/36375 : ℝ)) + ((-40012979715747727363149678875335032866605869147227677/19672397506487720543744527671569875911864596499480 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ (log ((38837/36375 : ℝ)) + ((-40012979715747727363149678875335032866605869147227677/19672397506487720543744527671569875911864596499480 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg15.1 (by linarith [lg13.2])
    have h2 : (log ((38837/36375 : ℝ)) + ((-40012979715747727363149678875335032866605869147227677/19672397506487720543744527671569875911864596499480 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) ≤ ((-20005845668741984080162286025620216749743791656408960988264126807664809/9836198753243860271872263835784937955932298249740000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg13.2]) (by norm_num)
    linarith
  have hE : ((584318301411328/8225799297515468758758840925 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((584318301411328/8225799297515468758758840925 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg15.2 (by norm_num)
  have hnum : ((-20005845668741984080162286025620216749743791656408960988264126807664809/9836198753243860271872263835784937955932298249740000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) + ((157100288126057543146822226722277034474008451362517427/1549201303635907992819881554136127728059336974334050 : ℝ)) + ((584318301411328/8225799297515468758758840925 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) ≤ ((8013733971606547/2500000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-412/291 : ℝ))) / t` on `[(331/125 : ℝ), (20249/7275 : ℝ)]`, upper bound: 10 series terms about `(98783/36375 : ℝ)`,
ratio `(5/96 : ℝ)`, margin 4.06e-16. -/
private theorem xa16 :
    ((162897575215530371/12500000000000000000 : ℝ)) ≥ ∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), log (t + ((-412/291 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((331/125 : ℝ)) ((20249/7275 : ℝ)), |(t - ((98783/36375 : ℝ))) / ((15761/12125 : ℝ))| ≤ ((5/96 : ℝ)) := by
    intro t ht
    have h1 : |t - ((98783/36375 : ℝ))| ≤ ((2462/36375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((15761/12125 : ℝ)))]
    have h2 : |t - ((98783/36375 : ℝ))| / ((15761/12125 : ℝ)) ≤ ((2462/36375 : ℝ)) / ((15761/12125 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((2462/36375 : ℝ)) / ((15761/12125 : ℝ)) ≤ ((5/96 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (γ := ((-412/291 : ℝ)))
    (c := ((98783/36375 : ℝ))) (σ := ((15761/12125 : ℝ))) (r := ((5/96 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 10
  have hclosed : log ((15761/12125 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) +
      ∑ i ∈ Finset.range 10, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((15761/12125 : ℝ)) ^ (i + 1))) *
        (∫ t in ((331/125 : ℝ))..((20249/7275 : ℝ)), (t - ((98783/36375 : ℝ))) ^ (i + 1) / t) =
      (log ((15761/12125 : ℝ)) + ((-16267368642109676072443066453962210802754399068601023/46916923217459336444891443878838433608743130337160 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) + ((63869356879621465550563711318084581896212533692631793/3694707703374922745035201205458526646688521514051350 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((331/125 : ℝ))) (b := ((20249/7275 : ℝ))) (m := ((98783/36375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((5/96 : ℝ) : ℝ) ^ (10 + 1) / (1 - ((5/96 : ℝ)))) = ((48828125/6049976987522659516416 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-40637659457515155298836881044322229352343076286384015853061016229226139/117292308043648341112228609697096084021857825842900000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((15761/12125 : ℝ)) + ((-16267368642109676072443066453962210802754399068601023/46916923217459336444891443878838433608743130337160 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((-40637659457515155298836881044322229352343076286384015853061016229226139/117292308043648341112228609697096084021857825842900000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) := by
    have h1 : (log ((15761/12125 : ℝ)) + ((-16267368642109676072443066453962210802754399068601023/46916923217459336444891443878838433608743130337160 : ℝ))) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ (log ((15761/12125 : ℝ)) + ((-16267368642109676072443066453962210802754399068601023/46916923217459336444891443878838433608743130337160 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg15.1 (by linarith [lg14.2])
    have h2 : (log ((15761/12125 : ℝ)) + ((-16267368642109676072443066453962210802754399068601023/46916923217459336444891443878838433608743130337160 : ℝ))) * ((2492847924240715513/50000000000000000000 : ℝ)) ≤ ((-40637659457515155298836881044322229352343076286384015853061016229226139/117292308043648341112228609697096084021857825842900000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg14.2]) (by norm_num)
    linarith
  have hE : ((48828125/6049976987522659516416 : ℝ)) * log (((20249/7275 : ℝ)) / ((331/125 : ℝ))) ≤ ((48828125/6049976987522659516416 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg15.2 (by norm_num)
  have hnum : ((-40637659457515155298836881044322229352343076286384015853061016229226139/117292308043648341112228609697096084021857825842900000000000000000000 : ℝ)) * ((2492847924240715513/50000000000000000000 : ℝ)) + ((63869356879621465550563711318084581896212533692631793/3694707703374922745035201205458526646688521514051350 : ℝ)) + ((48828125/6049976987522659516416 : ℝ)) * ((4985695848481431027/100000000000000000000 : ℝ)) ≤ ((162897575215530371/12500000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(184/125 : ℝ), (1001572/647475 : ℝ)]`, lower bound: 7 series terms about `(4886638/3237375 : ℝ)`,
ratio `(1/67 : ℝ)`, margin 1.23e-16. -/
private theorem xa17 :
    ((4564901656395610251/100000000000000000000 : ℝ)) ≤ ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((184/125 : ℝ)) ((1001572/647475 : ℝ)), |(t - ((4886638/3237375 : ℝ))) / ((8124013/3237375 : ℝ))| ≤ ((1/67 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4886638/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((8124013/3237375 : ℝ)))]
    have h2 : |t - ((4886638/3237375 : ℝ))| / ((8124013/3237375 : ℝ)) ≤ ((121222/3237375 : ℝ)) / ((8124013/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / ((8124013/3237375 : ℝ)) ≤ ((1/67 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((4886638/3237375 : ℝ))) (σ := ((8124013/3237375 : ℝ))) (r := ((1/67 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7
  have hclosed : log ((8124013/3237375 : ℝ)) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) +
      ∑ i ∈ Finset.range 7, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((8124013/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((8124013/3237375 : ℝ)) + ((-74828853266880486502191221534329643707170099243324/81745209683910701480612241088654787225764773618095 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) + ((389827617953189829007194720011535089563049919093872/8583247016810623655464285314308752658705301229899975 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (m := ((4886638/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/67 : ℝ) : ℝ) ^ (7 + 1) / (1 - ((1/67 : ℝ)))) = ((1/400006965951318 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((95440265064329438210765099828120100761575918958098283148469412079/20436302420977675370153060272163696806441193404523750000000000000000 : ℝ)) := by norm_num
  have hmono : ((95440265064329438210765099828120100761575918958098283148469412079/20436302420977675370153060272163696806441193404523750000000000000000 : ℝ)) * ((620298019839151921/12500000000000000000 : ℝ)) ≤ (log ((8124013/3237375 : ℝ)) + ((-74828853266880486502191221534329643707170099243324/81745209683910701480612241088654787225764773618095 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) := by
    have h1 : ((95440265064329438210765099828120100761575918958098283148469412079/20436302420977675370153060272163696806441193404523750000000000000000 : ℝ)) ≤ log ((8124013/3237375 : ℝ)) + ((-74828853266880486502191221534329643707170099243324/81745209683910701480612241088654787225764773618095 : ℝ)) := by linarith [lg16.1]
    exact mul_le_mul h1 lg17.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/400006965951318 : ℝ)) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤ ((1/400006965951318 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg17.2 (by norm_num)
  have hnum : ((4564901656395610251/100000000000000000000 : ℝ)) ≤ ((95440265064329438210765099828120100761575918958098283148469412079/20436302420977675370153060272163696806441193404523750000000000000000 : ℝ)) * ((620298019839151921/12500000000000000000 : ℝ)) + ((389827617953189829007194720011535089563049919093872/8583247016810623655464285314308752658705301229899975 : ℝ)) - ((1/400006965951318 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((64/25 : ℝ)) - t) / t` on `[(184/125 : ℝ), (1001572/647475 : ℝ)]`, upper bound: 8 series terms about `(4886638/3237375 : ℝ)`,
ratio `(1/28 : ℝ)`, margin 4.87e-15. -/
private theorem xa18 :
    ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / t ≤ ((245151905431837337/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((184/125 : ℝ)) ((1001572/647475 : ℝ)), |(t - ((4886638/3237375 : ℝ))) / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ)))| ≤ ((1/28 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4886638/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((64/25 : ℝ)) - ((4886638/3237375 : ℝ)))]
    have h2 : |t - ((4886638/3237375 : ℝ))| / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((121222/3237375 : ℝ)) / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((1/28 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (al := ((64/25 : ℝ))) (m := ((4886638/3237375 : ℝ)))
    (r := ((1/28 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have h2 : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/28 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((1/28 : ℝ)))) = ((1/10200653955072 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1/10200653955072 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((-1349196469725627291603286394098516705144155765673030975047375547/3566596795326461263987299983975162523286437482258299006598184960 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) + ((1608418011576428027750733708141121960161331526396362/85662764240767276439930291917273438885824207488617225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (m := ((4886638/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1/10200653955072 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hmono : (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((-1349196469725627291603286394098516705144155765673030975047375547/3566596795326461263987299983975162523286437482258299006598184960 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤
      ((-7161226460094979629033431802219020165297756770166094987288077477150756790853/21768779268349983300703735253754654072793197523549188272694000000000000000000 : ℝ)) * ((620298019839151921/12500000000000000000 : ℝ)) := by
    have h1 : (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((-1349196469725627291603286394098516705144155765673030975047375547/3566596795326461263987299983975162523286437482258299006598184960 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤
        (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((-1349196469725627291603286394098516705144155765673030975047375547/3566596795326461263987299983975162523286437482258299006598184960 : ℝ))) * ((620298019839151921/12500000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg17.1 (by linarith [lg18.2])
    have h2 : (log (((64/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((-1349196469725627291603286394098516705144155765673030975047375547/3566596795326461263987299983975162523286437482258299006598184960 : ℝ))) * ((620298019839151921/12500000000000000000 : ℝ)) ≤ ((-7161226460094979629033431802219020165297756770166094987288077477150756790853/21768779268349983300703735253754654072793197523549188272694000000000000000000 : ℝ)) * ((620298019839151921/12500000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg18.2]) (by norm_num)
    linarith
  have hnum : ((-7161226460094979629033431802219020165297756770166094987288077477150756790853/21768779268349983300703735253754654072793197523549188272694000000000000000000 : ℝ)) * ((620298019839151921/12500000000000000000 : ℝ)) + ((1608418011576428027750733708141121960161331526396362/85662764240767276439930291917273438885824207488617225 : ℝ)) ≤ ((245151905431837337/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((78/25 : ℝ)) - t) / t` on `[(184/125 : ℝ), (1001572/647475 : ℝ)]`, upper bound: 7 series terms about `(4886638/3237375 : ℝ)`,
ratio `(1/43 : ℝ)`, margin 4.42e-15. -/
private theorem xa19 :
    ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / t ≤ ((73921118318634217/3125000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((184/125 : ℝ)) ((1001572/647475 : ℝ)), |(t - ((4886638/3237375 : ℝ))) / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ)))| ≤ ((1/43 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4886638/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((78/25 : ℝ)) - ((4886638/3237375 : ℝ)))]
    have h2 : |t - ((4886638/3237375 : ℝ))| / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((121222/3237375 : ℝ)) / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((1/43 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (al := ((78/25 : ℝ))) (m := ((4886638/3237375 : ℝ)))
    (r := ((1/43 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7
  have h2 : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/43 : ℝ) : ℝ) ^ (7 + 1) / (1 - ((1/43 : ℝ)))) = ((1/11416381666494 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1/11416381666494 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 7, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((585591542463880555094687503680880051925052183624972389071/834221443890134684185562755762368082346530296648725471520 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) + ((-52376786001525038773266810493767275966333118107/1503828254590177315010180732685264961318180286400 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (m := ((4886638/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1/11416381666494 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 7, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) := le_trans (by norm_num) lg17.1
  have hmono : (log (((78/25 : ℝ)) - ((4886638/3237375 : ℝ))) + ((585591542463880555094687503680880051925052183624972389071/834221443890134684185562755762368082346530296648725471520 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤
      ((196632814333577183051912249232687904128077134971764716147413813398494979/166844288778026936837112551152473616469306059329745094304000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg17.2 (by linarith [lg19.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg19.2]
  have hnum : ((196632814333577183051912249232687904128077134971764716147413813398494979/166844288778026936837112551152473616469306059329745094304000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) + ((-52376786001525038773266810493767275966333118107/1503828254590177315010180732685264961318180286400 : ℝ)) ≤ ((73921118318634217/3125000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((6592/2225 : ℝ)) - t) / t` on `[(184/125 : ℝ), (1001572/647475 : ℝ)]`, upper bound: 8 series terms about `(4886638/3237375 : ℝ)`,
ratio `(5/194 : ℝ)`, margin 2.94e-16. -/
private theorem xa20 :
    ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / t ≤ ((37109334181118507/2000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((184/125 : ℝ)) ((1001572/647475 : ℝ)), |(t - ((4886638/3237375 : ℝ))) / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ)))| ≤ ((5/194 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4886638/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ)))]
    have h2 : |t - ((4886638/3237375 : ℝ))| / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((121222/3237375 : ℝ)) / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((5/194 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (al := ((6592/2225 : ℝ))) (m := ((4886638/3237375 : ℝ)))
    (r := ((5/194 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have h2 : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((5/194 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((5/194 : ℝ)))) = ((1953125/379206387030334881024 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1953125/379206387030334881024 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1122292504774208765226509714859257396670859271320136625629561896220051161/1777777529714797574073983402125721080126909559731561571234017259853246720 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) + ((-3270572085110625475911327584684594641248467545195618/104417951345721888623449290332129064368400330048364475 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (m := ((4886638/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t)) ≤
      (log (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1953125/379206387030334881024 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((6592/2225 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) := le_trans (by norm_num) lg17.1
  have hmono : (log (((6592/2225 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1122292504774208765226509714859257396670859271320136625629561896220051161/1777777529714797574073983402125721080126909559731561571234017259853246720 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤
      ((139596298715000515691063332194957818664221790320129280570528242838472584428305251150655031/138888869508968560474529953291071959384914809354028247752657598426034900000000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg17.2 (by linarith [lg20.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg20.2]
  have hnum : ((139596298715000515691063332194957818664221790320129280570528242838472584428305251150655031/138888869508968560474529953291071959384914809354028247752657598426034900000000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) + ((-3270572085110625475911327584684594641248467545195618/104417951345721888623449290332129064368400330048364475 : ℝ)) ≤ ((37109334181118507/2000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((19673/7275 : ℝ)) - t) / t` on `[(184/125 : ℝ), (1001572/647475 : ℝ)]`, upper bound: 8 series terms about `(4886638/3237375 : ℝ)`,
ratio `(10/319 : ℝ)`, margin 1.50e-15. -/
private theorem xa21 :
    ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / t ≤ ((176691316238888209/20000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((184/125 : ℝ)) ((1001572/647475 : ℝ)), |(t - ((4886638/3237375 : ℝ))) / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ)))| ≤ ((10/319 : ℝ)) := by
    intro t ht
    have h1 : |t - ((4886638/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ)))]
    have h2 : |t - ((4886638/3237375 : ℝ))| / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((121222/3237375 : ℝ)) / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) ≤ ((10/319 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (al := ((19673/7275 : ℝ))) (m := ((4886638/3237375 : ℝ)))
    (r := ((10/319 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have h2 : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((10/319 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((10/319 : ℝ)))) = ((1000000000/33134768743734411702069 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1000000000/33134768743734411702069 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) =
      (log (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) + ((7535079444553554210345628122856707028602906557150778891959055282919270052324/19363551940519924400929661565745636881442557408718394592156654758548279323605 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) + ((-10661529795039551711775328271339309541123242086758522592/552246394876423488188395198685933301060511736659179395025 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((184/125 : ℝ))) (b := ((1001572/647475 : ℝ))) (m := ((4886638/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t)) ≤
      (log (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) + ((1000000000/33134768743734411702069 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) -
      ∑ i ∈ Finset.range 8, (1 / ((i:ℝ) + 1) * (1 / (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) ^ (i + 1))) *
        (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), (t - ((4886638/3237375 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / t) =
      2 * ∫ t in ((184/125 : ℝ))..((1001572/647475 : ℝ)), log (((19673/7275 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) := le_trans (by norm_num) lg17.1
  have hmono : (log (((19673/7275 : ℝ)) - ((4886638/3237375 : ℝ))) + ((7535079444553554210345628122856707028602906557150778891959055282919270052324/19363551940519924400929661565745636881442557408718394592156654758548279323605 : ℝ))) * log (((1001572/647475 : ℝ)) / ((184/125 : ℝ))) ≤
      ((21961074066581321900094397215483602189937538429350129107214759040589606472678284503209208516061/38727103881039848801859323131491273762885114817436789184313309517096558647210000000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg17.2 (by linarith [lg21.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg21.2]
  have hnum : ((21961074066581321900094397215483602189937538429350129107214759040589606472678284503209208516061/38727103881039848801859323131491273762885114817436789184313309517096558647210000000000000000000 : ℝ)) * ((4962384158713215369/100000000000000000000 : ℝ)) + ((-10661529795039551711775328271339309541123242086758522592/552246394876423488188395198685933301060511736659179395025 : ℝ)) ≤ ((176691316238888209/20000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-1 : ℝ))) / t` on `[(66641/25899 : ℝ), (331/125 : ℝ)]`, lower bound: 7 series terms about `(8451347/3237375 : ℝ)`,
ratio `(1/43 : ℝ)`, margin 2.48e-15. -/
private theorem xa22 :
    ((1366680022471728179/100000000000000000000 : ℝ)) ≤ ∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), log (t + ((-1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((66641/25899 : ℝ)) ((331/125 : ℝ)), |(t - ((8451347/3237375 : ℝ))) / ((5213972/3237375 : ℝ))| ≤ ((1/43 : ℝ)) := by
    intro t ht
    have h1 : |t - ((8451347/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((5213972/3237375 : ℝ)))]
    have h2 : |t - ((8451347/3237375 : ℝ))| / ((5213972/3237375 : ℝ)) ≤ ((121222/3237375 : ℝ)) / ((5213972/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / ((5213972/3237375 : ℝ)) ≤ ((1/43 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (γ := ((-1 : ℝ)))
    (c := ((8451347/3237375 : ℝ))) (σ := ((5213972/3237375 : ℝ))) (r := ((1/43 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 7
  have hclosed : log ((5213972/3237375 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) +
      ∑ i ∈ Finset.range 7, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((5213972/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), (t - ((8451347/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((5213972/3237375 : ℝ)) + ((-56976439461562205752887744750342685565547011392161/3666476506429384691834345405404074572356706222080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) + ((42907605750573966737355183618910081617898496809973/96245008293771348160651566891856957524363538329600 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (m := ((8451347/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/43 : ℝ) : ℝ) ^ (7 + 1) / (1 - ((1/43 : ℝ)))) = ((1/11416381666494 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-21573856750496073706892411963065756411039941709413057224753907/1432217385323978395247791173985966629826838368000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : ((-67418302345300231923083976401534518311924125379345779620233128671/4475679329137432485149347418706145718208869900000000000000000000 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) ≤ (log ((5213972/3237375 : ℝ)) + ((-56976439461562205752887744750342685565547011392161/3666476506429384691834345405404074572356706222080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) := by
    have h1 : (log ((5213972/3237375 : ℝ)) + ((-56976439461562205752887744750342685565547011392161/3666476506429384691834345405404074572356706222080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≥ (log ((5213972/3237375 : ℝ)) + ((-56976439461562205752887744750342685565547011392161/3666476506429384691834345405404074572356706222080 : ℝ))) * ((2868899224785779339/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg22.2 (by linarith [lg19.2])
    have h2 : (log ((5213972/3237375 : ℝ)) + ((-56976439461562205752887744750342685565547011392161/3666476506429384691834345405404074572356706222080 : ℝ))) * ((2868899224785779339/100000000000000000000 : ℝ)) ≥ ((-67418302345300231923083976401534518311924125379345779620233128671/4475679329137432485149347418706145718208869900000000000000000000 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg19.1]) (by norm_num)
    linarith
  have hE : ((1/11416381666494 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ ((1/11416381666494 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg22.2 (by norm_num)
  have hnum : ((1366680022471728179/100000000000000000000 : ℝ)) ≤ ((-67418302345300231923083976401534518311924125379345779620233128671/4475679329137432485149347418706145718208869900000000000000000000 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) + ((42907605750573966737355183618910081617898496809973/96245008293771348160651566891856957524363538329600 : ℝ)) - ((1/11416381666494 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-103/89 : ℝ))) / t` on `[(66641/25899 : ℝ), (331/125 : ℝ)]`, upper bound: 8 series terms about `(8451347/3237375 : ℝ)`,
ratio `(5/194 : ℝ)`, margin 1.71e-16. -/
private theorem xa23 :
    ((133966827505418299/12500000000000000000 : ℝ)) ≥ ∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), log (t + ((-103/89 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((66641/25899 : ℝ)) ((331/125 : ℝ)), |(t - ((8451347/3237375 : ℝ))) / ((4704722/3237375 : ℝ))| ≤ ((5/194 : ℝ)) := by
    intro t ht
    have h1 : |t - ((8451347/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((4704722/3237375 : ℝ)))]
    have h2 : |t - ((8451347/3237375 : ℝ))| / ((4704722/3237375 : ℝ)) ≤ ((121222/3237375 : ℝ)) / ((4704722/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / ((4704722/3237375 : ℝ)) ≤ ((5/194 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (γ := ((-103/89 : ℝ)))
    (c := ((8451347/3237375 : ℝ))) (σ := ((4704722/3237375 : ℝ))) (r := ((5/194 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have hclosed : log ((4704722/3237375 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) +
      ∑ i ∈ Finset.range 8, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((4704722/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), (t - ((8451347/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((4704722/3237375 : ℝ)) + ((-2652246839210644999007916938054373518320970156868471409571/67209360226183505911687588931491530345466361009415854080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) + ((665786082745686250574209172327516618663887808699568210101/588081901979105676727266403150550890522830658832388723200 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (m := ((8451347/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((5/194 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((5/194 : ℝ)))) = ((1953125/379206387030334881024 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-25655505081318413211614594935473165416402837618904108643057344085618133227/656341408458823299918824110659096976029944931732576700000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((4704722/3237375 : ℝ)) + ((-2652246839210644999007916938054373518320970156868471409571/67209360226183505911687588931491530345466361009415854080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ ((-25655505081318413211614594935473165416402837618904108643057344085618133227/656341408458823299918824110659096976029944931732576700000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) := by
    have h1 : (log ((4704722/3237375 : ℝ)) + ((-2652246839210644999007916938054373518320970156868471409571/67209360226183505911687588931491530345466361009415854080 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ (log ((4704722/3237375 : ℝ)) + ((-2652246839210644999007916938054373518320970156868471409571/67209360226183505911687588931491530345466361009415854080 : ℝ))) * ((1434449612392889669/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg22.1 (by linarith [lg20.2])
    have h2 : (log ((4704722/3237375 : ℝ)) + ((-2652246839210644999007916938054373518320970156868471409571/67209360226183505911687588931491530345466361009415854080 : ℝ))) * ((1434449612392889669/50000000000000000000 : ℝ)) ≤ ((-25655505081318413211614594935473165416402837618904108643057344085618133227/656341408458823299918824110659096976029944931732576700000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg20.2]) (by norm_num)
    linarith
  have hE : ((1953125/379206387030334881024 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ ((1953125/379206387030334881024 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg22.2 (by norm_num)
  have hnum : ((-25655505081318413211614594935473165416402837618904108643057344085618133227/656341408458823299918824110659096976029944931732576700000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) + ((665786082745686250574209172327516618663887808699568210101/588081901979105676727266403150550890522830658832388723200 : ℝ)) + ((1953125/379206387030334881024 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) ≤ ((133966827505418299/12500000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-412/291 : ℝ))) / t` on `[(66641/25899 : ℝ), (331/125 : ℝ)]`, upper bound: 8 series terms about `(8451347/3237375 : ℝ)`,
ratio `(10/319 : ℝ)`, margin 8.67e-16. -/
private theorem xa24 :
    ((509578340553388967/100000000000000000000 : ℝ)) ≥ ∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), log (t + ((-412/291 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((66641/25899 : ℝ)) ((331/125 : ℝ)), |(t - ((8451347/3237375 : ℝ))) / ((3867847/3237375 : ℝ))| ≤ ((10/319 : ℝ)) := by
    intro t ht
    have h1 : |t - ((8451347/3237375 : ℝ))| ≤ ((121222/3237375 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((3867847/3237375 : ℝ)))]
    have h2 : |t - ((8451347/3237375 : ℝ))| / ((3867847/3237375 : ℝ)) ≤ ((121222/3237375 : ℝ)) / ((3867847/3237375 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((121222/3237375 : ℝ)) / ((3867847/3237375 : ℝ)) ≤ ((10/319 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (γ := ((-412/291 : ℝ)))
    (c := ((8451347/3237375 : ℝ))) (σ := ((3867847/3237375 : ℝ))) (r := ((10/319 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 8
  have hclosed : log ((3867847/3237375 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) +
      ∑ i ∈ Finset.range 8, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((3867847/3237375 : ℝ)) ^ (i + 1))) *
        (∫ t in ((66641/25899 : ℝ))..((331/125 : ℝ)), (t - ((8451347/3237375 : ℝ))) ^ (i + 1) / t) =
      (log ((3867847/3237375 : ℝ)) + ((-5922823617870993204507198391288979212314820811578438129963/42075915800108456242925348471309203890324703745461287240 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) + ((4460385883958778377625251030160960564442887456977709107159/1104492789752846976376790397371866602121023473318358790050 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((66641/25899 : ℝ))) (b := ((331/125 : ℝ))) (m := ((8451347/3237375 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((10/319 : ℝ) : ℝ) ^ (8 + 1) / (1 - ((10/319 : ℝ)))) = ((1000000000/33134768743734411702069 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-1478834207789346246423457190914831574259165075646824451626219303174887868079/10518978950027114060731337117827300972581175936365321810000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : (log ((3867847/3237375 : ℝ)) + ((-5922823617870993204507198391288979212314820811578438129963/42075915800108456242925348471309203890324703745461287240 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ ((-1478834207789346246423457190914831574259165075646824451626219303174887868079/10518978950027114060731337117827300972581175936365321810000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) := by
    have h1 : (log ((3867847/3237375 : ℝ)) + ((-5922823617870993204507198391288979212314820811578438129963/42075915800108456242925348471309203890324703745461287240 : ℝ))) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ (log ((3867847/3237375 : ℝ)) + ((-5922823617870993204507198391288979212314820811578438129963/42075915800108456242925348471309203890324703745461287240 : ℝ))) * ((1434449612392889669/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg22.1 (by linarith [lg21.2])
    have h2 : (log ((3867847/3237375 : ℝ)) + ((-5922823617870993204507198391288979212314820811578438129963/42075915800108456242925348471309203890324703745461287240 : ℝ))) * ((1434449612392889669/50000000000000000000 : ℝ)) ≤ ((-1478834207789346246423457190914831574259165075646824451626219303174887868079/10518978950027114060731337117827300972581175936365321810000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg21.2]) (by norm_num)
    linarith
  have hE : ((1000000000/33134768743734411702069 : ℝ)) * log (((331/125 : ℝ)) / ((66641/25899 : ℝ))) ≤ ((1000000000/33134768743734411702069 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg22.2 (by norm_num)
  have hnum : ((-1478834207789346246423457190914831574259165075646824451626219303174887868079/10518978950027114060731337117827300972581175936365321810000000000000000000 : ℝ)) * ((1434449612392889669/50000000000000000000 : ℝ)) + ((4460385883958778377625251030160960564442887456977709107159/1104492789752846976376790397371866602121023473318358790050 : ℝ)) + ((1000000000/33134768743734411702069 : ℝ)) * ((2868899224785779339/100000000000000000000 : ℝ)) ≤ ((509578340553388967/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(1001572/647475 : ℝ), (39/25 : ℝ)]`, lower bound: 5 series terms about `(2011633/1294950 : ℝ)`,
ratio `(1/389 : ℝ)`, margin 2.57e-18. -/
private theorem xa25 :
    ((79119431508271247/10000000000000000000 : ℝ)) ≤ ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((1001572/647475 : ℝ)) ((39/25 : ℝ)), |(t - ((2011633/1294950 : ℝ))) / ((3306583/1294950 : ℝ))| ≤ ((1/389 : ℝ)) := by
    intro t ht
    have h1 : |t - ((2011633/1294950 : ℝ))| ≤ ((8489/1294950 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((3306583/1294950 : ℝ)))]
    have h2 : |t - ((2011633/1294950 : ℝ))| / ((3306583/1294950 : ℝ)) ≤ ((8489/1294950 : ℝ)) / ((3306583/1294950 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((8489/1294950 : ℝ)) / ((3306583/1294950 : ℝ)) ≤ ((1/389 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((2011633/1294950 : ℝ))) (σ := ((3306583/1294950 : ℝ))) (r := ((1/389 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have hclosed : log ((3306583/1294950 : ℝ)) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) +
      ∑ i ∈ Finset.range 5, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((3306583/1294950 : ℝ)) ^ (i + 1))) *
        (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), (t - ((2011633/1294950 : ℝ))) ^ (i + 1) / t) =
      (log ((3306583/1294950 : ℝ)) + ((-21804863843430928080378758088635591/23716379621276304568077923308388580 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) + ((690117082910113327202895160133797/88936423579786142130292212406457175 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (m := ((2011633/1294950 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/389 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((1/389 : ℝ)))) = ((1/3456047734128212 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((2139480203815299194708869748348111198750590516187261/118581898106381522840389616541942900000000000000000000 : ℝ)) := by norm_num
  have hmono : ((2139480203815299194708869748348111198750590516187261/118581898106381522840389616541942900000000000000000000 : ℝ)) * ((843995936762902931/100000000000000000000 : ℝ)) ≤ (log ((3306583/1294950 : ℝ)) + ((-21804863843430928080378758088635591/23716379621276304568077923308388580 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) := by
    have h1 : ((2139480203815299194708869748348111198750590516187261/118581898106381522840389616541942900000000000000000000 : ℝ)) ≤ log ((3306583/1294950 : ℝ)) + ((-21804863843430928080378758088635591/23716379621276304568077923308388580 : ℝ)) := by linarith [lg23.1]
    exact mul_le_mul h1 lg24.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/3456047734128212 : ℝ)) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) ≤ ((1/3456047734128212 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg24.2 (by norm_num)
  have hnum : ((79119431508271247/10000000000000000000 : ℝ)) ≤ ((2139480203815299194708869748348111198750590516187261/118581898106381522840389616541942900000000000000000000 : ℝ)) * ((843995936762902931/100000000000000000000 : ℝ)) + ((690117082910113327202895160133797/88936423579786142130292212406457175 : ℝ)) - ((1/3456047734128212 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((64/25 : ℝ)) - t) / t` on `[(1001572/647475 : ℝ), (39/25 : ℝ)]`, upper bound: 5 series terms about `(2011633/1294950 : ℝ)`,
ratio `(2/307 : ℝ)`, margin 6.65e-16. -/
private theorem xa26 :
    ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / t ≤ ((1379123896302859/25000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((1001572/647475 : ℝ)) ((39/25 : ℝ)), |(t - ((2011633/1294950 : ℝ))) / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ)))| ≤ ((2/307 : ℝ)) := by
    intro t ht
    have h1 : |t - ((2011633/1294950 : ℝ))| ≤ ((8489/1294950 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((64/25 : ℝ)) - ((2011633/1294950 : ℝ)))]
    have h2 : |t - ((2011633/1294950 : ℝ))| / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) ≤ ((8489/1294950 : ℝ)) / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((8489/1294950 : ℝ)) / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) ≤ ((2/307 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (al := ((64/25 : ℝ))) (m := ((2011633/1294950 : ℝ)))
    (r := ((2/307 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have h2 : (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((2/307 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((2/307 : ℝ)))) = ((64/831747907083635 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((64/831747907083635 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) ^ (i + 1))) *
        (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), (t - ((2011633/1294950 : ℝ))) ^ (i + 1) / t) =
      (log (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((71743934739876279530052274721511430577670938399/37551433396048177128362987409878510382983740380 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) + ((-13650062100057024210586788182347/846517761186388904492887864769775 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (m := ((2011633/1294950 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((64/831747907083635 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) ^ (i + 1))) *
        (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), (t - ((2011633/1294950 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((64/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) := le_trans (by norm_num) lg24.1
  have hmono : (log (((64/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((71743934739876279530052274721511430577670938399/37551433396048177128362987409878510382983740380 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) ≤
      ((179973246258839885399473887987321029192347965663414437154280484411/93878583490120442820907468524696275957459350950000000000000000000 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg24.2 (by linarith [lg25.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg25.2]
  have hnum : ((179973246258839885399473887987321029192347965663414437154280484411/93878583490120442820907468524696275957459350950000000000000000000 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) + ((-13650062100057024210586788182347/846517761186388904492887864769775 : ℝ)) ≤ ((1379123896302859/25000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (((78/25 : ℝ)) - t) / t` on `[(1001572/647475 : ℝ), (39/25 : ℝ)]`, upper bound: 5 series terms about `(2011633/1294950 : ℝ)`,
ratio `(1/238 : ℝ)`, margin 4.84e-17. -/
private theorem xa27 :
    ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / t ≤ ((189427378911593699/50000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((1001572/647475 : ℝ)) ((39/25 : ℝ)), |(t - ((2011633/1294950 : ℝ))) / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ)))| ≤ ((1/238 : ℝ)) := by
    intro t ht
    have h1 : |t - ((2011633/1294950 : ℝ))| ≤ ((8489/1294950 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((78/25 : ℝ)) - ((2011633/1294950 : ℝ)))]
    have h2 : |t - ((2011633/1294950 : ℝ))| / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) ≤ ((8489/1294950 : ℝ)) / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((8489/1294950 : ℝ)) / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) ≤ ((1/238 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (al := ((78/25 : ℝ))) (m := ((2011633/1294950 : ℝ)))
    (r := ((1/238 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have h2 : (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/238 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((1/238 : ℝ)))) = ((1/180981061566816 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((1/180981061566816 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) ^ (i + 1))) *
        (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), (t - ((2011633/1294950 : ℝ))) ^ (i + 1) / t) =
      (log (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((21631138476638758830632531217158267145137/27909946230757091768818750044774282279520 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) + ((-136181686273192949922953779/20818989061798412623618126575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((1001572/647475 : ℝ))) (b := ((39/25 : ℝ))) (m := ((2011633/1294950 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((1/180981061566816 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) -
      ∑ i ∈ Finset.range 5, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) ^ (i + 1))) *
        (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), (t - ((2011633/1294950 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((1001572/647475 : ℝ))..((39/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) := le_trans (by norm_num) lg24.1
  have hmono : (log (((78/25 : ℝ)) - ((2011633/1294950 : ℝ))) + ((21631138476638758830632531217158267145137/27909946230757091768818750044774282279520 : ℝ))) * log (((39/25 : ℝ)) / ((1001572/647475 : ℝ))) ≤
      ((21349583671461031072692403014208196938878853910700392480707/17443716394223182355511718777983926424700000000000000000000 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg24.2 (by linarith [lg26.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg26.2]
  have hnum : ((21349583671461031072692403014208196938878853910700392480707/17443716394223182355511718777983926424700000000000000000000 : ℝ)) * ((210998984190725733/25000000000000000000 : ℝ)) + ((-136181686273192949922953779/20818989061798412623618126575 : ℝ)) ≤ ((189427378911593699/50000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-1 : ℝ))) / t` on `[(64/25 : ℝ), (66641/25899 : ℝ)]`, lower bound: 5 series terms about `(3323561/1294950 : ℝ)`,
ratio `(1/238 : ℝ)`, margin 2.77e-17. -/
private theorem xa28 :
    ((114650795273146987/50000000000000000000 : ℝ)) ≤ ∫ t in ((64/25 : ℝ))..((66641/25899 : ℝ)), log (t + ((-1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((64/25 : ℝ)) ((66641/25899 : ℝ)), |(t - ((3323561/1294950 : ℝ))) / ((2028611/1294950 : ℝ))| ≤ ((1/238 : ℝ)) := by
    intro t ht
    have h1 : |t - ((3323561/1294950 : ℝ))| ≤ ((8489/1294950 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((2028611/1294950 : ℝ)))]
    have h2 : |t - ((3323561/1294950 : ℝ))| / ((2028611/1294950 : ℝ)) ≤ ((8489/1294950 : ℝ)) / ((2028611/1294950 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((8489/1294950 : ℝ)) / ((2028611/1294950 : ℝ)) ≤ ((1/238 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((64/25 : ℝ))) (b := ((66641/25899 : ℝ))) (γ := ((-1 : ℝ)))
    (c := ((3323561/1294950 : ℝ))) (σ := ((2028611/1294950 : ℝ))) (r := ((1/238 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 5
  have hclosed : log ((2028611/1294950 : ℝ)) * log (((66641/25899 : ℝ)) / ((64/25 : ℝ))) +
      ∑ i ∈ Finset.range 5, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((2028611/1294950 : ℝ)) ^ (i + 1))) *
        (∫ t in ((64/25 : ℝ))..((66641/25899 : ℝ)), (t - ((3323561/1294950 : ℝ))) ^ (i + 1) / t) =
      (log ((2028611/1294950 : ℝ)) + ((-17744354821625477693158285607479987/2061318641525951471536278685443060 : ℝ))) * log (((66641/25899 : ℝ)) / ((64/25 : ℝ))) + ((26147587268504481319615821662149/594611146594024462943157313108575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((64/25 : ℝ))) (b := ((66641/25899 : ℝ))) (m := ((3323561/1294950 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/238 : ℝ) : ℝ) ^ (5 + 1) / (1 - ((1/238 : ℝ)))) = ((1/180981061566816 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-84095358402335498295821809282438901039422537559992307/10306593207629757357681393427215300000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : ((-42047679201167749576613649112579207812468828385016557/5153296603814878678840696713607650000000000000000000 : ℝ)) * ((51083873354328763/10000000000000000000 : ℝ)) ≤ (log ((2028611/1294950 : ℝ)) + ((-17744354821625477693158285607479987/2061318641525951471536278685443060 : ℝ))) * log (((66641/25899 : ℝ)) / ((64/25 : ℝ))) := by
    have h1 : (log ((2028611/1294950 : ℝ)) + ((-17744354821625477693158285607479987/2061318641525951471536278685443060 : ℝ))) * log (((66641/25899 : ℝ)) / ((64/25 : ℝ))) ≥ (log ((2028611/1294950 : ℝ)) + ((-17744354821625477693158285607479987/2061318641525951471536278685443060 : ℝ))) * ((51083873354328763/10000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg27.2 (by linarith [lg26.2])
    have h2 : (log ((2028611/1294950 : ℝ)) + ((-17744354821625477693158285607479987/2061318641525951471536278685443060 : ℝ))) * ((51083873354328763/10000000000000000000 : ℝ)) ≥ ((-42047679201167749576613649112579207812468828385016557/5153296603814878678840696713607650000000000000000000 : ℝ)) * ((51083873354328763/10000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg26.1]) (by norm_num)
    linarith
  have hE : ((1/180981061566816 : ℝ)) * log (((66641/25899 : ℝ)) / ((64/25 : ℝ))) ≤ ((1/180981061566816 : ℝ)) * ((51083873354328763/10000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg27.2 (by norm_num)
  have hnum : ((114650795273146987/50000000000000000000 : ℝ)) ≤ ((-42047679201167749576613649112579207812468828385016557/5153296603814878678840696713607650000000000000000000 : ℝ)) * ((51083873354328763/10000000000000000000 : ℝ)) + ((26147587268504481319615821662149/594611146594024462943157313108575 : ℝ)) - ((1/180981061566816 : ℝ)) * ((51083873354328763/10000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(39/25 : ℝ), (8/5 : ℝ)]`, lower bound: 6 series terms about `(79/50 : ℝ)`,
ratio `(1/129 : ℝ)`, margin 4.31e-17. -/
private theorem xa29 :
    ((1199743413619528633/50000000000000000000 : ℝ)) ≤ ∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((39/25 : ℝ)) ((8/5 : ℝ)), |(t - ((79/50 : ℝ))) / ((129/50 : ℝ))| ≤ ((1/129 : ℝ)) := by
    intro t ht
    have h1 : |t - ((79/50 : ℝ))| ≤ ((1/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((129/50 : ℝ)))]
    have h2 : |t - ((79/50 : ℝ))| / ((129/50 : ℝ)) ≤ ((1/50 : ℝ)) / ((129/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/50 : ℝ)) / ((129/50 : ℝ)) ≤ ((1/129 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((39/25 : ℝ))) (b := ((8/5 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((79/50 : ℝ))) (σ := ((129/50 : ℝ))) (r := ((1/129 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((129/50 : ℝ)) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((129/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), (t - ((79/50 : ℝ))) ^ (i + 1) / t) =
      (log ((129/50 : ℝ)) + ((-259260246112987/276496419763260 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) + ((24613507619962/1036861574112225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((39/25 : ℝ))) (b := ((8/5 : ℝ))) (m := ((79/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/129 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((1/129 : ℝ)))) = ((1/589859028828288 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((14000646908525543306754652916617/1382482098816300000000000000000000 : ℝ)) := by norm_num
  have hmono : ((14000646908525543306754652916617/1382482098816300000000000000000000 : ℝ)) * ((126589039921449377/5000000000000000000 : ℝ)) ≤ (log ((129/50 : ℝ)) + ((-259260246112987/276496419763260 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) := by
    have h1 : ((14000646908525543306754652916617/1382482098816300000000000000000000 : ℝ)) ≤ log ((129/50 : ℝ)) + ((-259260246112987/276496419763260 : ℝ)) := by linarith [lg28.1]
    exact mul_le_mul h1 lg29.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/589859028828288 : ℝ)) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) ≤ ((1/589859028828288 : ℝ)) * ((2531780798428987541/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg29.2 (by norm_num)
  have hnum : ((1199743413619528633/50000000000000000000 : ℝ)) ≤ ((14000646908525543306754652916617/1382482098816300000000000000000000 : ℝ)) * ((126589039921449377/5000000000000000000 : ℝ)) + ((24613507619962/1036861574112225 : ℝ)) - ((1/589859028828288 : ℝ)) * ((2531780798428987541/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((78/25 : ℝ)) - t) / t` on `[(39/25 : ℝ), (8/5 : ℝ)]`, upper bound: 6 series terms about `(79/50 : ℝ)`,
ratio `(1/77 : ℝ)`, margin 1.62e-15. -/
private theorem xa30 :
    ∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / t ≤ ((1093246000872835351/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((39/25 : ℝ)) ((8/5 : ℝ)), |(t - ((79/50 : ℝ))) / (((78/25 : ℝ)) - ((79/50 : ℝ)))| ≤ ((1/77 : ℝ)) := by
    intro t ht
    have h1 : |t - ((79/50 : ℝ))| ≤ ((1/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((78/25 : ℝ)) - ((79/50 : ℝ)))]
    have h2 : |t - ((79/50 : ℝ))| / (((78/25 : ℝ)) - ((79/50 : ℝ))) ≤ ((1/50 : ℝ)) / (((78/25 : ℝ)) - ((79/50 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/50 : ℝ)) / (((78/25 : ℝ)) - ((79/50 : ℝ))) ≤ ((1/77 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((39/25 : ℝ))) (b := ((8/5 : ℝ))) (al := ((78/25 : ℝ))) (m := ((79/50 : ℝ)))
    (r := ((1/77 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have h2 : (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((1/77 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((1/77 : ℝ)))) = ((1/15840100886764 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((78/25 : ℝ)) - ((79/50 : ℝ))) + ((1/15840100886764 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((79/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), (t - ((79/50 : ℝ))) ^ (i + 1) / t) =
      (log (((78/25 : ℝ)) - ((79/50 : ℝ))) + ((3482665898267/5657178888130 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) + ((-81208882574/5210559502225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((39/25 : ℝ))) (b := ((8/5 : ℝ))) (m := ((79/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((78/25 : ℝ)) - ((79/50 : ℝ))) + ((1/15840100886764 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) -
      ∑ i ∈ Finset.range 6, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((79/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), (t - ((79/50 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((39/25 : ℝ))..((8/5 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hy0 : (0:ℝ) ≤ log (((8/5 : ℝ)) / ((39/25 : ℝ))) := le_trans (by norm_num) lg29.1
  have hmono : (log (((78/25 : ℝ)) - ((79/50 : ℝ))) + ((3482665898267/5657178888130 : ℝ))) * log (((8/5 : ℝ)) / ((39/25 : ℝ))) ≤
      ((59253362687353124027273456567971/56571788881300000000000000000000 : ℝ)) * ((2531780798428987541/100000000000000000000 : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lg29.2 (by linarith [lg30.1])) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith [lg30.2]
  have hnum : ((59253362687353124027273456567971/56571788881300000000000000000000 : ℝ)) * ((2531780798428987541/100000000000000000000 : ℝ)) + ((-81208882574/5210559502225 : ℝ)) ≤ ((1093246000872835351/100000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-1 : ℝ))) / t` on `[(63/25 : ℝ), (64/25 : ℝ)]`, lower bound: 6 series terms about `(127/50 : ℝ)`,
ratio `(1/77 : ℝ)`, margin 9.94e-16. -/
private theorem xa31 :
    ((169972101703249977/25000000000000000000 : ℝ)) ≤ ∫ t in ((63/25 : ℝ))..((64/25 : ℝ)), log (t + ((-1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((63/25 : ℝ)) ((64/25 : ℝ)), |(t - ((127/50 : ℝ))) / ((77/50 : ℝ))| ≤ ((1/77 : ℝ)) := by
    intro t ht
    have h1 : |t - ((127/50 : ℝ))| ≤ ((1/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((77/50 : ℝ)))]
    have h2 : |t - ((127/50 : ℝ))| / ((77/50 : ℝ)) ≤ ((1/50 : ℝ)) / ((77/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/50 : ℝ)) / ((77/50 : ℝ)) ≤ ((1/77 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((63/25 : ℝ))) (b := ((64/25 : ℝ))) (γ := ((-1 : ℝ)))
    (c := ((127/50 : ℝ))) (σ := ((77/50 : ℝ))) (r := ((1/77 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((77/50 : ℝ)) * log (((64/25 : ℝ)) / ((63/25 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((77/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((63/25 : ℝ))..((64/25 : ℝ)), (t - ((127/50 : ℝ))) ^ (i + 1) / t) =
      (log ((77/50 : ℝ)) + ((-151960432074083/12505342805340 : ℝ))) * log (((64/25 : ℝ)) / ((63/25 : ℝ))) + ((8974180798586/46895035520025 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((63/25 : ℝ))) (b := ((64/25 : ℝ))) (m := ((127/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/77 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((1/77 : ℝ)))) = ((1/15840100886764 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-732804224696817862917224074319611/62526714026700000000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : ((-45800264043551119230983145283801/3907919626668750000000000000000 : ℝ)) * ((1574835696813916861/100000000000000000000 : ℝ)) ≤ (log ((77/50 : ℝ)) + ((-151960432074083/12505342805340 : ℝ))) * log (((64/25 : ℝ)) / ((63/25 : ℝ))) := by
    have h1 : (log ((77/50 : ℝ)) + ((-151960432074083/12505342805340 : ℝ))) * log (((64/25 : ℝ)) / ((63/25 : ℝ))) ≥ (log ((77/50 : ℝ)) + ((-151960432074083/12505342805340 : ℝ))) * ((1574835696813916861/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lg31.2 (by linarith [lg30.2])
    have h2 : (log ((77/50 : ℝ)) + ((-151960432074083/12505342805340 : ℝ))) * ((1574835696813916861/100000000000000000000 : ℝ)) ≥ ((-45800264043551119230983145283801/3907919626668750000000000000000 : ℝ)) * ((1574835696813916861/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lg30.1]) (by norm_num)
    linarith
  have hE : ((1/15840100886764 : ℝ)) * log (((64/25 : ℝ)) / ((63/25 : ℝ))) ≤ ((1/15840100886764 : ℝ)) * ((1574835696813916861/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg31.2 (by norm_num)
  have hnum : ((169972101703249977/25000000000000000000 : ℝ)) ≤ ((-45800264043551119230983145283801/3907919626668750000000000000000 : ℝ)) * ((1574835696813916861/100000000000000000000 : ℝ)) + ((8974180798586/46895035520025 : ℝ)) - ((1/15840100886764 : ℝ)) * ((1574835696813916861/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]


set_option maxHeartbeats 4000000 in
/-- On `((1 : ℝ), (9373/7275 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp0 : ∀ t ∈ Set.uIoo (1 : ℝ) (9373/7275 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + ((0:ℝ)) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (1 : ℝ) ≤ (9373/7275 : ℝ)), max_eq_right (by norm_num : (1 : ℝ) ≤ (9373/7275 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  ring

set_option maxHeartbeats 4000000 in
/-- On `((9373/7275 : ℝ), (14626/11125 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp1 : ∀ t ∈ Set.uIoo (9373/7275 : ℝ) (14626/11125 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (9373/7275 : ℝ) ≤ (14626/11125 : ℝ)), max_eq_right (by norm_num : (9373/7275 : ℝ) ≤ (14626/11125 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- On `((14626/11125 : ℝ), (9724/7275 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp2 : ∀ t ∈ Set.uIoo (14626/11125 : ℝ) (9724/7275 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (14626/11125 : ℝ) ≤ (9724/7275 : ℝ)), max_eq_right (by norm_num : (14626/11125 : ℝ) ≤ (9724/7275 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- On `((9724/7275 : ℝ), (184/125 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp3 : ∀ t ∈ Set.uIoo (9724/7275 : ℝ) (184/125 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t)))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (9724/7275 : ℝ) ≤ (184/125 : ℝ)), max_eq_right (by norm_num : (9724/7275 : ℝ) ≤ (184/125 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- On `((184/125 : ℝ), (1001572/647475 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp4 : ∀ t ∈ Set.uIoo (184/125 : ℝ) (1001572/647475 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t))))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (184/125 : ℝ) ≤ (1001572/647475 : ℝ)), max_eq_right (by norm_num : (184/125 : ℝ) ≤ (1001572/647475 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- On `((1001572/647475 : ℝ), (39/25 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp5 : ∀ t ∈ Set.uIoo (1001572/647475 : ℝ) (39/25 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (1001572/647475 : ℝ) ≤ (39/25 : ℝ)), max_eq_right (by norm_num : (1001572/647475 : ℝ) ≤ (39/25 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- On `((39/25 : ℝ), (8/5 : ℝ))` the row-4 kernel is the `sigma0` term plus its active windows. -/
private theorem hsp6 : ∀ t ∈ Set.uIoo (39/25 : ℝ) (8/5 : ℝ),
    LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t =
      log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625)))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (39/25 : ℝ) ≤ (8/5 : ℝ)), max_eq_right (by norm_num : (39/25 : ℝ) ≤ (8/5 : ℝ))] at ht
  have i0 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i1 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i2 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i4 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (39/25) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i5 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i6 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i7 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, h2⟩; linarith [ht.1, ht.2])
  have i8 : LeanLab.ChenDoubleSieve.Wu04Functional.ind (1001572/647475) (53/25) t = 1 := by
    unfold LeanLab.ChenDoubleSieve.Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [LeanLab.ChenDoubleSieve.Wu04Functional.Xi2, LeanLab.ChenDoubleSieve.Wu04Functional.alpha,
    LeanLab.ChenDoubleSieve.Wu04Functional.tableParams]
  norm_num
  rw [i0, i1, i2, i4, i5, i6, i7, i8]
  rw [LQ (by linarith [ht.1]) (by linarith [ht.2])]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have htq : (103/25 - t) ≠ 0 := by linarith [ht.2]
  have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

private theorem hW0 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1 : ℝ) (9373/7275 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => (0:ℝ)) volume (1 : ℝ) (9373/7275 : ℝ) := intervalIntegrable_const

set_option maxHeartbeats 4000000 in
private theorem hW1 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9373/7275 : ℝ) (14626/11125 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t))) volume (9373/7275 : ℝ) (14626/11125 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
    (sig5_int (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp1 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem hW2 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (14626/11125 : ℝ) (9724/7275 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
    (sig5_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp2 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem hW3 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9724/7275 : ℝ) (184/125 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t)))))) volume (9724/7275 : ℝ) (184/125 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
    (sig5_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp3 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem hW4 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (184/125 : ℝ) (1001572/647475 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t))))))) volume (184/125 : ℝ) (1001572/647475 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
    (sig5_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp4 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem hW5 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1001572/647475 : ℝ) (39/25 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => 1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t))))) volume (1001572/647475 : ℝ) (39/25 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
    (sig5_int (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp5 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem hW6 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (39/25 : ℝ) (8/5 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => 1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625)))))) volume (39/25 : ℝ) (8/5 : ℝ) := by
  have h1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (39/25 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun t : ℝ => log (2000000/67041) * (LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t))) volume (39/25 : ℝ) (8/5 : ℝ) :=
    (sig5_int (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul _
  refine (h1.sub h2).congr_uIoo (fun t ht => ?_)
  have hh := hsp6 t ht
  simp only [Pi.sub_apply]
  linarith [hh]

set_option maxHeartbeats 4000000 in
private theorem e0 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1 : ℝ) (9373/7275 : ℝ)) :
    (∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (1 : ℝ)..(9373/7275 : ℝ), (0:ℝ)) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp0)]
  have hS := sig5_int (a := (1 : ℝ)) (b := (9373/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul]
  try simp

set_option maxHeartbeats 4000000 in
private theorem e1 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9373/7275 : ℝ) (14626/11125 : ℝ)) :
    (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp1)]
  have hS := sig5_int (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW1 hm), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 4000000 in
private theorem e2 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (14626/11125 : ℝ) (9724/7275 : ℝ)) :
    (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp2)]
  have hS := sig5_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW2 hm), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 4000000 in
private theorem e3 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9724/7275 : ℝ) (184/125 : ℝ)) :
    (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t)))))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp3)]
  have hS := sig5_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW3 hm), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 4000000 in
private theorem e4 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (184/125 : ℝ) (1001572/647475 : ℝ)) :
    (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t))))))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp4)]
  have hS := sig5_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW4 hm), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 4000000 in
private theorem e5 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1001572/647475 : ℝ) (39/25 : ℝ)) :
    (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), 1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t))))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp5)]
  have hS := sig5_int (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW5 hm), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 4000000 in
private theorem e6 (hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (39/25 : ℝ) (8/5 : ℝ)) :
    (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
    = log (2000000/67041) * (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t / (5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), 1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625)))))) := by
  rw [intervalIntegral.integral_congr_uIoo (hsp6)]
  have hS := sig5_int (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (hS.const_mul _) (hW6 hm), intervalIntegral.integral_const_mul]

/-- Panel lower bound over `[(1 : ℝ), (9373/7275 : ℝ)]`: the integrand vanishes. -/
private theorem pw0 : (0:ℝ) ≤ ∫ t in (1 : ℝ)..(9373/7275 : ℝ), (0:ℝ) := by
  simp

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(9373/7275 : ℝ), (14626/11125 : ℝ)]`. -/
private theorem pw1 : (689541584054605949791953439180491489/12500000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) := by
  have hconv : (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t))) = ∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (9373/7275 : ℝ) ≤ (14626/11125 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := by linarith [ht.2]
    rw [LW5 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t)) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
  (int_logdec_div_int (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t)) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
  (inv_integrable_exp (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hI2 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t))) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
  (int_logdec_sub_int (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
  (int_inv_sub_int (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hIvT : (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1:ℝ)/t) = log (((14626/11125 : ℝ))/((9373/7275 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hIvS : (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1:ℝ)/(103/25 - t)) = log ((103/25 - (9373/7275 : ℝ))/(103/25 - (14626/11125 : ℝ))) := by
    exact int_inv_sub (by norm_num) (by norm_num) (by norm_num)
  have hsplit : (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t)))))) = (-1/5 : ℝ) * (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((41322/40495 : ℝ)) + ((-1/5 : ℝ) * (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((89000/88173 : ℝ))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add hI3)), intervalIntegral.integral_add hI1 (hI2.add hI3), intervalIntegral.integral_add hI2 hI3, intervalIntegral.integral_const_mul, hIvT, hIvS]
    try ring
  rw [hsplit]
  rw [show (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) = ∫ u in (31209/11125 : ℝ)..(824/291 : ℝ), log (u + ((-412/291 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (9373/7275 : ℝ)) (b := (14626/11125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), log ((19673/7275 : ℝ) - t)/t ≤ ((342045036407750003/50000000000000000000 : ℝ) : ℝ) := xa1
  have hc1 : (34770008217803386731/500000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg32.1]
  have hl1 : (1010826804483149509/50000000000000000000 : ℝ) ≤ log ((41322/40495 : ℝ)) := by linarith [lg33.1]
  have hp1 : (34770008217803386731/500000000000000000000 : ℝ) * (1010826804483149509/50000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((41322/40495 : ℝ)) := by
    have h1 : (34770008217803386731/500000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc1
    have h2 : (1010826804483149509/50000000000000000000 : ℝ) ≤ log ((41322/40495 : ℝ)) := hl1
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (34770008217803386731/500000000000000000000 : ℝ) from by norm_num])
  have ha2 := xa2
  have hc3 : (34770008217803386731/500000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg32.1]
  have hl3 : (466778801670761729/50000000000000000000 : ℝ) ≤ log ((89000/88173 : ℝ)) := by linarith [lg34.1]
  have hp3 : (34770008217803386731/500000000000000000000 : ℝ) * (466778801670761729/50000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((89000/88173 : ℝ)) := by
    have h1 : (34770008217803386731/500000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc3
    have h2 : (466778801670761729/50000000000000000000 : ℝ) ≤ log ((89000/88173 : ℝ)) := hl3
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (34770008217803386731/500000000000000000000 : ℝ) from by norm_num])
  nlinarith [ha0, hp1, ha2, hp3]

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(14626/11125 : ℝ), (9724/7275 : ℝ)]`. -/
private theorem pw2 : (83696248686524752021469198163152061/400000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t)))) := by
  have hconv : (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))))) = ∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))))))))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (14626/11125 : ℝ) ≤ (9724/7275 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := by linarith [ht.2]
    rw [LW6 h0 h1, LW5 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t)) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_div_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t)) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_div_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (309/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t)) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_div_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t)) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (inv_integrable_exp (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hI4 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_sub_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI5 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_sub_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (309/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI6 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_logdec_sub_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI7 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
  (int_inv_sub_int (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hIvT : (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1:ℝ)/t) = log (((9724/7275 : ℝ))/((14626/11125 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hIvS : (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1:ℝ)/(103/25 - t)) = log ((103/25 - (14626/11125 : ℝ))/(103/25 - (9724/7275 : ℝ))) := by
    exact int_inv_sub (by norm_num) (by norm_num) (by norm_num)
  have hsplit : (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t)))))))))) = (-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((19673/7275 : ℝ) - t)/t) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((2163590/2128083 : ℝ)) + ((-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((9081819/9010805 : ℝ))))))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add hI7)))))), intervalIntegral.integral_add hI1 (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add hI7))))), intervalIntegral.integral_add hI2 (hI3.add (hI4.add (hI5.add (hI6.add hI7)))), intervalIntegral.integral_add hI3 (hI4.add (hI5.add (hI6.add hI7))), intervalIntegral.integral_add hI4 (hI5.add (hI6.add hI7)), intervalIntegral.integral_add hI5 (hI6.add hI7), intervalIntegral.integral_add hI6 hI7, intervalIntegral.integral_const_mul, hIvT, hIvS]
    try ring
  rw [hsplit]
  rw [show (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) = ∫ u in (20249/7275 : ℝ)..(31209/11125 : ℝ), log (u + ((-103/89 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((309/125 : ℝ) - t)/(103/25 - t)) = ∫ u in (20249/7275 : ℝ)..(31209/11125 : ℝ), log (u + ((-206/125 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (309/125 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) = ∫ u in (20249/7275 : ℝ)..(31209/11125 : ℝ), log (u + ((-412/291 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (14626/11125 : ℝ)) (b := (9724/7275 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((6592/2225 : ℝ) - t)/t ≤ ((50975620539588899/6250000000000000000 : ℝ) : ℝ) := xa3
  have ha1 : ∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((309/125 : ℝ) - t)/t ≤ ((113002777651972233/50000000000000000000 : ℝ) : ℝ) := xa4
  have ha2 : ∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), log ((19673/7275 : ℝ) - t)/t ≤ ((531214208219678491/100000000000000000000 : ℝ) : ℝ) := xa5
  have hc3 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg35.1, lg32.1]
  have hl3 : (1654730459986517709/100000000000000000000 : ℝ) ≤ log ((2163590/2128083 : ℝ)) := by linarith [lg36.1]
  have hp3 : (794684105730247793/4000000000000000000 : ℝ) * (1654730459986517709/100000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((2163590/2128083 : ℝ)) := by
    have h1 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc3
    have h2 : (1654730459986517709/100000000000000000000 : ℝ) ≤ log ((2163590/2128083 : ℝ)) := hl3
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (794684105730247793/4000000000000000000 : ℝ) from by norm_num])
  have ha4 := xa6
  have ha5 := xa7
  have ha6 := xa8
  have hc7 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg35.1, lg32.1]
  have hl7 : (12265765851543537/1562500000000000000 : ℝ) ≤ log ((9081819/9010805 : ℝ)) := by linarith [lg37.1]
  have hp7 : (794684105730247793/4000000000000000000 : ℝ) * (12265765851543537/1562500000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((9081819/9010805 : ℝ)) := by
    have h1 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc7
    have h2 : (12265765851543537/1562500000000000000 : ℝ) ≤ log ((9081819/9010805 : ℝ)) := hl7
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (794684105730247793/4000000000000000000 : ℝ) from by norm_num])
  nlinarith [ha0, ha1, ha2, hp3, ha4, ha5, ha6, hp7]

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(9724/7275 : ℝ), (184/125 : ℝ)]`. -/
private theorem pw3 : (4065944732352145538796360343027435973/500000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))))) := by
  have hconv : (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t)))))) = ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))))))))))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (9724/7275 : ℝ) ≤ (184/125 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := by linarith [ht.2]
    rw [LW6 h0 h1, LW8 h0 h1, LW5 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (1/5 : ℝ) * (log (t + 1)/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (log_succ_div_integrable_exp (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (by norm_num) (by norm_num)).const_mul (1/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_div_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (64/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_div_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_div_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (309/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI4 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_div_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI5 : IntervalIntegrable (fun t : ℝ => (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (inv_integrable_exp (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (by norm_num) (by norm_num)).const_mul (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hI6 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t))) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_sub_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI7 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t))) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_sub_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (309/125 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI8 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t))) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_logdec_sub_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI9 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
  (int_inv_sub_int (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hIvT : (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1:ℝ)/t) = log (((184/125 : ℝ))/((9724/7275 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hIvS : (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1:ℝ)/(103/25 - t)) = log ((103/25 - (9724/7275 : ℝ))/(103/25 - (184/125 : ℝ))) := by
    exact int_inv_sub (by norm_num) (by norm_num) (by norm_num)
  have hsplit : (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t)))))))))))) = (1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log (t + 1)/t) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((309/125 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((13386/12155 : ℝ)) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((309/125 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((101245/96321 : ℝ))))))))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9)))))))), intervalIntegral.integral_add hI1 (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9))))))), intervalIntegral.integral_add hI2 (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9)))))), intervalIntegral.integral_add hI3 (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9))))), intervalIntegral.integral_add hI4 (hI5.add (hI6.add (hI7.add (hI8.add hI9)))), intervalIntegral.integral_add hI5 (hI6.add (hI7.add (hI8.add hI9))), intervalIntegral.integral_add hI6 (hI7.add (hI8.add hI9)), intervalIntegral.integral_add hI7 (hI8.add hI9), intervalIntegral.integral_add hI8 hI9, intervalIntegral.integral_const_mul, hIvT, hIvS]
    try ring
  rw [hsplit]
  rw [show (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) = ∫ u in (331/125 : ℝ)..(20249/7275 : ℝ), log (u + ((-103/89 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((309/125 : ℝ) - t)/(103/25 - t)) = ∫ u in (331/125 : ℝ)..(20249/7275 : ℝ), log (u + ((-206/125 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (309/125 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) = ∫ u in (331/125 : ℝ)..(20249/7275 : ℝ), log (u + ((-412/291 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (9724/7275 : ℝ)) (b := (184/125 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ((2114307893285175541/25000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log (t + 1)/t := xa9
  have ha1 : ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((64/25 : ℝ) - t)/t ≤ ((139939316377239377/10000000000000000000 : ℝ) : ℝ) := xa10
  have ha2 : ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((6592/2225 : ℝ) - t)/t ≤ ((4283511058786846047/100000000000000000000 : ℝ) : ℝ) := xa11
  have ha3 : ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((309/125 : ℝ) - t)/t ≤ ((635155962689049543/100000000000000000000 : ℝ) : ℝ) := xa12
  have ha4 : ∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), log ((19673/7275 : ℝ) - t)/t ≤ ((2533791799996067737/100000000000000000000 : ℝ) : ℝ) := xa13
  have hc5 : (692503780208541513/10000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg38.2, lg35.1, lg32.1]
  have hl5 : (9646877691036377877/100000000000000000000 : ℝ) ≤ log ((13386/12155 : ℝ)) := by linarith [lg39.1]
  have hp5 : (692503780208541513/10000000000000000000 : ℝ) * (9646877691036377877/100000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((13386/12155 : ℝ)) := by
    have h1 : (692503780208541513/10000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc5
    have h2 : (9646877691036377877/100000000000000000000 : ℝ) ≤ log ((13386/12155 : ℝ)) := hl5
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (692503780208541513/10000000000000000000 : ℝ) from by norm_num])
  have ha6 := xa14
  have ha7 := xa15
  have ha8 := xa16
  have hc9 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg35.1, lg32.1]
  have hl9 : (2492847924240715513/50000000000000000000 : ℝ) ≤ log ((101245/96321 : ℝ)) := by linarith [lg40.1]
  have hp9 : (794684105730247793/4000000000000000000 : ℝ) * (2492847924240715513/50000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((101245/96321 : ℝ)) := by
    have h1 : (794684105730247793/4000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((21218/11125 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc9
    have h2 : (2492847924240715513/50000000000000000000 : ℝ) ≤ log ((101245/96321 : ℝ)) := hl9
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (794684105730247793/4000000000000000000 : ℝ) from by norm_num])
  nlinarith [ha0, ha1, ha2, ha3, ha4, hp5, ha6, ha7, ha8, hp9]

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(184/125 : ℝ), (1001572/647475 : ℝ)]`. -/
private theorem pw4 : (59527868558245537255903967715233286413/6250000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t)))))) := by
  have hconv : (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t))))))) = ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (3/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))))))))))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (184/125 : ℝ) ≤ (1001572/647475 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := by linarith [ht.2]
    rw [LW4 h0 h1, LW47 h0 h1, LW8 h0 h1, LW5 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (3/5 : ℝ) * (log (t + 1)/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (log_succ_div_integrable_exp (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (by norm_num) (by norm_num)).const_mul (3/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_div_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (64/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_div_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_div_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI4 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_div_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI5 : IntervalIntegrable (fun t : ℝ => (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (inv_integrable_exp (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (by norm_num) (by norm_num)).const_mul (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hI6 : IntervalIntegrable (fun t : ℝ => (1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t))) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_sub_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (1/5 : ℝ)
  have hI7 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t))) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_sub_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI8 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t))) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_logdec_sub_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI9 : IntervalIntegrable (fun t : ℝ => (((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t))) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
  (int_inv_sub_int (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (by norm_num) (by norm_num)).const_mul (((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ)))
  have hIvT : (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1:ℝ)/t) = log (((1001572/647475 : ℝ))/((184/125 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hIvS : (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1:ℝ)/(103/25 - t)) = log ((103/25 - (184/125 : ℝ))/(103/25 - (1001572/647475 : ℝ))) := by
    exact int_inv_sub (by norm_num) (by norm_num) (by norm_num)
  have hsplit : (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (3/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (1/(103/25 - t)))))))))))) = (3/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log (t + 1)/t) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((78/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((6592/2225 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((19673/7275 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((1251965/1191354 : ℝ)) + ((1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) + ((-1/5 : ℝ) * (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) + ((((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((8572569/8330125 : ℝ))))))))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9)))))))), intervalIntegral.integral_add hI1 (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9))))))), intervalIntegral.integral_add hI2 (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9)))))), intervalIntegral.integral_add hI3 (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add hI9))))), intervalIntegral.integral_add hI4 (hI5.add (hI6.add (hI7.add (hI8.add hI9)))), intervalIntegral.integral_add hI5 (hI6.add (hI7.add (hI8.add hI9))), intervalIntegral.integral_add hI6 (hI7.add (hI8.add hI9)), intervalIntegral.integral_add hI7 (hI8.add hI9), intervalIntegral.integral_add hI8 hI9, intervalIntegral.integral_const_mul, hIvT, hIvS]
    try ring
  rw [hsplit]
  rw [show (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t)) = ∫ u in (66641/25899 : ℝ)..(331/125 : ℝ), log (u + ((-1 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (78/25 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((6592/2225 : ℝ) - t)/(103/25 - t)) = ∫ u in (66641/25899 : ℝ)..(331/125 : ℝ), log (u + ((-103/89 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (6592/2225 : ℝ)) (by norm_num)]
    norm_num]
  rw [show (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((19673/7275 : ℝ) - t)/(103/25 - t)) = ∫ u in (66641/25899 : ℝ)..(331/125 : ℝ), log (u + ((-412/291 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (184/125 : ℝ)) (b := (1001572/647475 : ℝ)) (A := (19673/7275 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ((4564901656395610251/100000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log (t + 1)/t := xa17
  have ha1 : ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((64/25 : ℝ) - t)/t ≤ ((245151905431837337/100000000000000000000 : ℝ) : ℝ) := xa18
  have ha2 : ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((78/25 : ℝ) - t)/t ≤ ((73921118318634217/3125000000000000000 : ℝ) : ℝ) := xa19
  have ha3 : ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((6592/2225 : ℝ) - t)/t ≤ ((37109334181118507/2000000000000000000 : ℝ) : ℝ) := xa20
  have ha4 : ∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), log ((19673/7275 : ℝ) - t)/t ≤ ((176691316238888209/20000000000000000000 : ℝ) : ℝ) := xa21
  have hc5 : (-48212037879966914167/250000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg38.2, lg41.2, lg42.1, lg32.1]
  have hl5 : log ((1251965/1191354 : ℝ)) ≤ (4962384158713215369/100000000000000000000 : ℝ) := by linarith [lg43.2]
  have hp5 : (-48212037879966914167/250000000000000000000 : ℝ) * (4962384158713215369/100000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((1251965/1191354 : ℝ)) := by
    have h1 : (-48212037879966914167/250000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc5
    have h2 : log ((1251965/1191354 : ℝ)) ≤ (4962384158713215369/100000000000000000000 : ℝ) := hl5
    have h3 : (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) ≤ 0 := by linarith [lg38.1, lg41.1, lg42.2, lg32.2]
    have h4 : (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (4962384158713215369/100000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((1251965/1191354 : ℝ)) := mul_le_mul_of_nonpos_left h2 h3
    have h5 : (-48212037879966914167/250000000000000000000 : ℝ) * (4962384158713215369/100000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * (4962384158713215369/100000000000000000000 : ℝ) := mul_le_mul_of_nonneg_right h1 (by norm_num)
    linarith [h4, h5]
  have ha6 := xa22
  have ha7 := xa23
  have ha8 := xa24
  have hc9 : (1975170802702119199/20000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := by
    linarith [lg42.1, lg32.1]
  have hl9 : (1434449612392889669/50000000000000000000 : ℝ) ≤ log ((8572569/8330125 : ℝ)) := by linarith [lg44.1]
  have hp9 : (1975170802702119199/20000000000000000000 : ℝ) * (1434449612392889669/50000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) * log ((8572569/8330125 : ℝ)) := by
    have h1 : (1975170802702119199/20000000000000000000 : ℝ) ≤ (((1/5 : ℝ)) * log ((103/89 : ℝ)) + ((1/5 : ℝ)) * log ((412/291 : ℝ))) := hc9
    have h2 : (1434449612392889669/50000000000000000000 : ℝ) ≤ log ((8572569/8330125 : ℝ)) := hl9
    exact mul_le_mul h1 h2 (by norm_num) (by linarith [h1, show (0:ℝ) < (1975170802702119199/20000000000000000000 : ℝ) from by norm_num])
  nlinarith [ha0, ha1, ha2, ha3, ha4, hp5, ha6, ha7, ha8, hp9]

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(1001572/647475 : ℝ), (39/25 : ℝ)]`. -/
private theorem pw5 : (24698474198442007916598328881435484503/12500000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), 1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t)))) := by
  have hconv : (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), 1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t))))) = ∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), (3/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t)))))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (1001572/647475 : ℝ) ≤ (39/25 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := by linarith [ht.2]
    rw [LW8 h0 h1, LW4 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (3/5 : ℝ) * (log (t + 1)/t)) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
  (log_succ_div_integrable_exp (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (by norm_num) (by norm_num)).const_mul (3/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t)) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
  (int_logdec_div_int (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (A := (64/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t)) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
  (int_logdec_div_int (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * (1/t)) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
  (inv_integrable_exp (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (by norm_num) (by norm_num)).const_mul (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ)))
  have hI4 : IntervalIntegrable (fun t : ℝ => (1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t))) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
  (int_logdec_sub_int (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (1/5 : ℝ)
  have hIvT : (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), (1:ℝ)/t) = log (((39/25 : ℝ))/((1001572/647475 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hsplit : (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), (3/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t))))))) = (3/5 : ℝ) * (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log (t + 1)/t) + ((-1/5 : ℝ) * (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((64/25 : ℝ) - t)/t) + ((-1/5 : ℝ) * (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((78/25 : ℝ) - t)/t) + ((((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * log ((77697/77044 : ℝ)) + ((1/5 : ℝ) * (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t)))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add (hI3.add hI4))), intervalIntegral.integral_add hI1 (hI2.add (hI3.add hI4)), intervalIntegral.integral_add hI2 (hI3.add hI4), intervalIntegral.integral_add hI3 hI4, intervalIntegral.integral_const_mul, hIvT]
    try ring
  rw [hsplit]
  rw [show (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t)) = ∫ u in (64/25 : ℝ)..(66641/25899 : ℝ), log (u + ((-1 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (1001572/647475 : ℝ)) (b := (39/25 : ℝ)) (A := (78/25 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ((79119431508271247/10000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log (t + 1)/t := xa25
  have ha1 : ∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((64/25 : ℝ) - t)/t ≤ ((1379123896302859/25000000000000000000 : ℝ) : ℝ) := xa26
  have ha2 : ∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), log ((78/25 : ℝ) - t)/t ≤ ((189427378911593699/50000000000000000000 : ℝ) : ℝ) := xa27
  have hc3 : (-145803345827486808309/500000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) := by
    linarith [lg38.2, lg41.2]
  have hl3 : log ((77697/77044 : ℝ)) ≤ (210998984190725733/25000000000000000000 : ℝ) := by linarith [lg45.2]
  have hp3 : (-145803345827486808309/500000000000000000000 : ℝ) * (210998984190725733/25000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * log ((77697/77044 : ℝ)) := by
    have h1 : (-145803345827486808309/500000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) := hc3
    have h2 : log ((77697/77044 : ℝ)) ≤ (210998984190725733/25000000000000000000 : ℝ) := hl3
    have h3 : (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) ≤ 0 := by linarith [lg38.1, lg41.1]
    have h4 : (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * (210998984190725733/25000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * log ((77697/77044 : ℝ)) := mul_le_mul_of_nonpos_left h2 h3
    have h5 : (-145803345827486808309/500000000000000000000 : ℝ) * (210998984190725733/25000000000000000000 : ℝ) ≤ (((-1/5 : ℝ)) * log ((191/100 : ℝ)) + ((-2/5 : ℝ)) * log ((3/2 : ℝ))) * (210998984190725733/25000000000000000000 : ℝ) := mul_le_mul_of_nonneg_right h1 (by norm_num)
    linarith [h4, h5]
  have ha4 := xa28
  nlinarith [ha0, ha1, ha2, hp3, ha4]

set_option maxHeartbeats 4000000 in
/-- Panel lower bound over `[(39/25 : ℝ), (8/5 : ℝ)]`. -/
private theorem pw6 : (3891595342920611446779921435502015667/625000000000000000000000000000000000000 : ℝ) ≤ ∫ t in (39/25 : ℝ)..(8/5 : ℝ), 1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625))))) := by
  have hconv : (∫ t in (39/25 : ℝ)..(8/5 : ℝ), 1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625)))))) = ∫ t in (39/25 : ℝ)..(8/5 : ℝ), (4/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t))))) := by
    refine intervalIntegral.integral_congr_uIoo (fun t ht => ?_)
    rw [Set.uIoo_of_le (by norm_num : (39/25 : ℝ) ≤ (8/5 : ℝ))] at ht
    have h0 : (0:ℝ) < t := by linarith [ht.1]
    have h1 : t < 8/5 := ht.2
    rw [LW0 h0 h1, LW4 h0 h1]
    have ht0 : t ≠ 0 := by linarith [h0]
    have htq : (103/25 - t) ≠ 0 := by linarith [h1]
    have htq2 : (103 - t*25 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 103 - t*25 := by linarith [h1]
      exact hh.ne'
    field_simp
    ring
  rw [hconv]
  have hI0 : IntervalIntegrable (fun t : ℝ => (4/5 : ℝ) * (log (t + 1)/t)) volume (39/25 : ℝ) (8/5 : ℝ) :=
  (log_succ_div_integrable_exp (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num)).const_mul (4/5 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => (-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t)) volume (39/25 : ℝ) (8/5 : ℝ) :=
  (int_logdec_div_int (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (-1/5 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * (1/t)) volume (39/25 : ℝ) (8/5 : ℝ) :=
  (inv_integrable_exp (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num)).const_mul (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ)))
  have hI3 : IntervalIntegrable (fun t : ℝ => (1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t))) volume (39/25 : ℝ) (8/5 : ℝ) :=
  (int_logdec_sub_int (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (A := (78/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (1/5 : ℝ)
  have hIvT : (∫ t in (39/25 : ℝ)..(8/5 : ℝ), (1:ℝ)/t) = log (((8/5 : ℝ))/((39/25 : ℝ))) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
  have hsplit : (∫ t in (39/25 : ℝ)..(8/5 : ℝ), (4/5 : ℝ) * (log (t + 1)/t) + ((-1/5 : ℝ) * (log ((78/25 : ℝ) - t)/t) + ((((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * (1/t) + ((1/5 : ℝ) * (log ((78/25 : ℝ) - t)/(103/25 - t)))))) = (4/5 : ℝ) * (∫ t in (39/25 : ℝ)..(8/5 : ℝ), log (t + 1)/t) + ((-1/5 : ℝ) * (∫ t in (39/25 : ℝ)..(8/5 : ℝ), log ((78/25 : ℝ) - t)/t) + ((((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * log ((40/39 : ℝ)) + ((1/5 : ℝ) * (∫ t in (39/25 : ℝ)..(8/5 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t))))) := by
    simp only [intervalIntegral.integral_add hI0 (hI1.add (hI2.add hI3)), intervalIntegral.integral_add hI1 (hI2.add hI3), intervalIntegral.integral_add hI2 hI3, intervalIntegral.integral_const_mul, hIvT]
    try ring
  rw [hsplit]
  rw [show (∫ t in (39/25 : ℝ)..(8/5 : ℝ), log ((78/25 : ℝ) - t)/(103/25 - t)) = ∫ u in (63/25 : ℝ)..(64/25 : ℝ), log (u + ((-1 : ℝ)))/u from by
    rw [int_dec_div_sub (a := (39/25 : ℝ)) (b := (8/5 : ℝ)) (A := (78/25 : ℝ)) (by norm_num)]
    norm_num]
  have ha0 : ((1199743413619528633/50000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (39/25 : ℝ)..(8/5 : ℝ), log (t + 1)/t := xa29
  have ha1 : ∫ t in (39/25 : ℝ)..(8/5 : ℝ), log ((78/25 : ℝ) - t)/t ≤ ((1093246000872835351/100000000000000000000 : ℝ) : ℝ) := xa30
  have hc2 : (-2997550895957924313/6250000000000000000 : ℝ) ≤ (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) := by
    linarith [lg41.2, lg46.2]
  have hl2 : log ((40/39 : ℝ)) ≤ (2531780798428987541/100000000000000000000 : ℝ) := by linarith [lg47.2]
  have hp2 : (-2997550895957924313/6250000000000000000 : ℝ) * (2531780798428987541/100000000000000000000 : ℝ) ≤ (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * log ((40/39 : ℝ)) := by
    have h1 : (-2997550895957924313/6250000000000000000 : ℝ) ≤ (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) := hc2
    have h2 : log ((40/39 : ℝ)) ≤ (2531780798428987541/100000000000000000000 : ℝ) := hl2
    have h3 : (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) ≤ 0 := by linarith [lg41.1, lg46.1]
    have h4 : (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * (2531780798428987541/100000000000000000000 : ℝ) ≤ (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * log ((40/39 : ℝ)) := mul_le_mul_of_nonpos_left h2 h3
    have h5 : (-2997550895957924313/6250000000000000000 : ℝ) * (2531780798428987541/100000000000000000000 : ℝ) ≤ (((-2/5 : ℝ)) * log ((3/2 : ℝ)) + ((-1/5 : ℝ)) * log ((3056/625 : ℝ))) * (2531780798428987541/100000000000000000000 : ℝ) := mul_le_mul_of_nonneg_right h1 (by norm_num)
    linarith [h4, h5]
  have ha3 := xa31
  nlinarith [ha0, ha1, hp2, ha3]

set_option maxHeartbeats 2000000 in
/-- `sigma0 t` is the primitive of `log ((x+2)/3)/(x+1)`, scaled by the Wu constant. -/
private theorem sigma0_as_M {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) (8/5)) :
    LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t =
      (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1)) / (1 - Wu04Integral.sigma 3 5 4) := by
  have hK : (0:ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hcont : ContinuousOn Wu04Integral.sigma0 (Set.Icc (1:ℝ) t) :=
    continuousOn_sigma0_Icc.mono (fun x hx => ⟨hx.1, le_trans hx.2 (le_trans ht.2 (by norm_num : (8/5 : ℝ) ≤ 11/5))⟩)
  have hderiv : ∀ x ∈ Set.Ioo (1:ℝ) t,
      HasDerivAt Wu04Integral.sigma0
        (log ((x + 2)/3)/(x + 1)/(1 - Wu04Integral.sigma 3 5 4)) x := by
    intro x hx
    exact sigma0_hasDerivAt hx.1 hK
  have hint : IntervalIntegrable
      (fun x : ℝ => log ((x + 2)/3)/(x + 1)/(1 - Wu04Integral.sigma 3 5 4)) volume (1:ℝ) t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    refine ContinuousOn.div ?_ continuousOn_const (fun x hx => hK.ne')
    refine ContinuousOn.div ?_ (continuousOn_id.add continuousOn_const) (fun x hx => ?_)
    · refine ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const 3) ?_
      intro x hx
      exact (by linarith [hx.1] : (0:ℝ) < (x + 2)/3).ne'
    · have : (0:ℝ) < x + 1 := by linarith [hx.1]
      exact this.ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint
  rw [sigma0_one, sub_zero, intervalIntegral.integral_div] at h
  rw [← h]



set_option maxHeartbeats 4000000 in
/-- `log 2` two-sided from the `atanh` series, `x = 1/3`. -/
private theorem lg2b : ((69314718055994530941/100000000000000000000 : ℝ)) ≤ log 2 ∧ log 2 ≤ ((34657359027997265477/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := (2:ℝ)) (x := ((1/3 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 20
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
/-- `log (8/5)` two-sided, `x = 3/13`. -/
private theorem lg85b : ((11750090731143388841/25000000000000000000 : ℝ)) ≤ log (8/5) ∧ log (8/5) ≤ ((47000362924573555373/100000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := (8/5:ℝ)) (x := ((3/13 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 15
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
/-- `log (23/10)` two-sided, `x = 13/33`. -/
private theorem lg2310b : ((41645456146755200339/50000000000000000000 : ℝ)) ≤ log (23/10) ∧ log (23/10) ≤ ((41645456146755200343/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := (23/10:ℝ)) (x := ((13/33 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 24
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]


set_option maxHeartbeats 2000000 in
/-- `∫_1^{8/5} log (t + 1)/t`, upper bound: 17 series terms about `13/10`, ratio `3/23`. -/
private theorem xilog1 :
    (∫ t in (1:ℝ)..(8/5), log (t + (1:ℝ)) / t) ≤ ((38530995894502504061/100000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc (1:ℝ) (8/5), |(t - (13/10)) / (23/10)| ≤ (3/23) := by
    intro t ht
    have h1 : |t - (13/10)| ≤ (3/10 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < (23/10))]
    have h2 : |t - (13/10)| / (23/10) ≤ (3/10 : ℝ) / (23/10) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : (3/10 : ℝ) / (23/10) ≤ (3/23) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := (1:ℝ)) (b := (8/5)) (γ := (1:ℝ))
    (c := (13/10)) (σ := (23/10)) (r := (3/23)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 17
  have hclosed : log ((23/10)) * log (((8/5)) / ((1:ℝ))) +
      ∑ i ∈ Finset.range 17, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((23/10)) ^ (i + 1))) *
        (∫ t in ((1:ℝ))..((8/5)), (t - ((13/10))) ^ (i + 1) / t) =
      (log ((23/10)) + ((-110723754906267688297077394013/132936841285133634953473555440 : ℝ))) * log (((8/5)) / ((1:ℝ))) + ((47213749915426060335540185828222/122535087358077282741843222533301 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((1:ℝ))) (b := ((8/5))) (m := ((13/10))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((3/23 : ℝ)) ^ (17 + 1) / (1 - ((3/23 : ℝ)))) = ((387420489/2821000791213259378522060 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have h1 : log ((23/10)) + ((-110723754906267688297077394013/132936841285133634953473555440 : ℝ)) ≤ ((345608935057618580693558936496904371468949/83085525803208521845920972150000000000000000000 : ℝ)) := by linarith [lg2310b.2]
  have hKhi : (0:ℝ) < ((345608935057618580693558936496904371468949/83085525803208521845920972150000000000000000000 : ℝ)) := by linarith [h1, show (0:ℝ) < ((-110723754906267688297077394013/132936841285133634953473555440 : ℝ)) + ((41645456146755200339/50000000000000000000 : ℝ)) from by norm_num]
  have hq : (0:ℝ) ≤ log (((8/5)) / ((1:ℝ))) := by
    have h := lg85b.1
    have h2 : ((8/5 : ℝ) / (1:ℝ)) = 8/5 := by norm_num
    rw [h2]; linarith
  have hmono : (log ((23/10)) + ((-110723754906267688297077394013/132936841285133634953473555440 : ℝ))) * log (((8/5)) / ((1:ℝ))) ≤ ((345608935057618580693558936496904371468949/83085525803208521845920972150000000000000000000 : ℝ)) * ((47000362924573555373/100000000000000000000 : ℝ)) :=
    mul_le_mul h1 (by simpa using lg85b.2) hq (by linarith [h1, hKhi])
  have hE : ((387420489/2821000791213259378522060 : ℝ)) * log (((8/5)) / ((1:ℝ))) ≤ ((387420489/2821000791213259378522060 : ℝ)) * ((47000362924573555373/100000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by simpa using lg85b.2) (by norm_num)
  have hnum : ((345608935057618580693558936496904371468949/83085525803208521845920972150000000000000000000 : ℝ)) * ((47000362924573555373/100000000000000000000 : ℝ)) + ((47213749915426060335540185828222/122535087358077282741843222533301 : ℝ)) + ((387420489/2821000791213259378522060 : ℝ)) * ((47000362924573555373/100000000000000000000 : ℝ)) ≤ ((38530995894502504061/100000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).2
  nlinarith [hle, hmono, hE, hnum]


set_option maxHeartbeats 8000000 in
/-- The polynomial part of the `Lam` integral, exactly: twelve shifted power integrals. -/
private theorem int_poly_eq :
    (∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12)/(5*t)) = ((487475277551936246231297/6823697457740625000000000 : ℝ)) + ((-83516329409459/680597356824000 : ℝ)) * log (8/5) := by
  have hJ : ∀ m : ℕ, 0 < m → IntervalIntegrable (fun t : ℝ => (t - 1)^m/t) volume (1:ℝ) (8/5) := by
    intro m hm
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ?_)
    · fun_prop
    · have : (0:ℝ) < t := by linarith [ht.1]
      exact this.ne'
  have hne : ∀ t ∈ Set.uIcc (1:ℝ) (8/5), t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    exact (by linarith [ht.1] : (0:ℝ) < t).ne'
  have hI0 : IntervalIntegrable (fun t : ℝ => ((336849806/3069071775 : ℝ)) * ((t - 1)^1/t)) volume (1:ℝ) (8/5) :=
    (hJ 1 (by norm_num)).const_mul (336849806/3069071775 : ℝ)
  have hI1 : IntervalIntegrable (fun t : ℝ => ((-132245021/12276287100 : ℝ)) * ((t - 1)^2/t)) volume (1:ℝ) (8/5) :=
    (hJ 2 (by norm_num)).const_mul (-132245021/12276287100 : ℝ)
  have hI2 : IntervalIntegrable (fun t : ℝ => ((32021713/18414430650 : ℝ)) * ((t - 1)^3/t)) volume (1:ℝ) (8/5) :=
    (hJ 3 (by norm_num)).const_mul (32021713/18414430650 : ℝ)
  have hI3 : IntervalIntegrable (fun t : ℝ => ((-16865803/49105148400 : ℝ)) * ((t - 1)^4/t)) volume (1:ℝ) (8/5) :=
    (hJ 4 (by norm_num)).const_mul (-16865803/49105148400 : ℝ)
  have hI4 : IntervalIntegrable (fun t : ℝ => ((1160981/15345358875 : ℝ)) * ((t - 1)^5/t)) volume (1:ℝ) (8/5) :=
    (hJ 5 (by norm_num)).const_mul (1160981/15345358875 : ℝ)
  have hI5 : IntervalIntegrable (fun t : ℝ => ((-163946/9207215325 : ℝ)) * ((t - 1)^6/t)) volume (1:ℝ) (8/5) :=
    (hJ 6 (by norm_num)).const_mul (-163946/9207215325 : ℝ)
  have hI6 : IntervalIntegrable (fun t : ℝ => ((375119/85934009700 : ℝ)) * ((t - 1)^7/t)) volume (1:ℝ) (8/5) :=
    (hJ 7 (by norm_num)).const_mul (375119/85934009700 : ℝ)
  have hI7 : IntervalIntegrable (fun t : ℝ => ((-30677/28060084800 : ℝ)) * ((t - 1)^8/t)) volume (1:ℝ) (8/5) :=
    (hJ 8 (by norm_num)).const_mul (-30677/28060084800 : ℝ)
  have hI8 : IntervalIntegrable (fun t : ℝ => ((1082/3945949425 : ℝ)) * ((t - 1)^9/t)) volume (1:ℝ) (8/5) :=
    (hJ 9 (by norm_num)).const_mul (1082/3945949425 : ℝ)
  have hI9 : IntervalIntegrable (fun t : ℝ => ((-587/8768776500 : ℝ)) * ((t - 1)^10/t)) volume (1:ℝ) (8/5) :=
    (hJ 10 (by norm_num)).const_mul (-587/8768776500 : ℝ)
  have hI10 : IntervalIntegrable (fun t : ℝ => ((29/1929130830 : ℝ)) * ((t - 1)^11/t)) volume (1:ℝ) (8/5) :=
    (hJ 11 (by norm_num)).const_mul (29/1929130830 : ℝ)
  have hI11 : IntervalIntegrable (fun t : ℝ => ((-1/382637520 : ℝ)) * ((t - 1)^12/t)) volume (1:ℝ) (8/5) :=
    (hJ 12 (by norm_num)).const_mul (-1/382637520 : ℝ)
  have hpt : ∀ t ∈ Set.uIcc (1:ℝ) (8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12)/(5*t) = ((336849806/3069071775 : ℝ)) * ((t - 1)^1/t) + (((-132245021/12276287100 : ℝ)) * ((t - 1)^2/t) + (((32021713/18414430650 : ℝ)) * ((t - 1)^3/t) + (((-16865803/49105148400 : ℝ)) * ((t - 1)^4/t) + (((1160981/15345358875 : ℝ)) * ((t - 1)^5/t) + (((-163946/9207215325 : ℝ)) * ((t - 1)^6/t) + (((375119/85934009700 : ℝ)) * ((t - 1)^7/t) + (((-30677/28060084800 : ℝ)) * ((t - 1)^8/t) + (((1082/3945949425 : ℝ)) * ((t - 1)^9/t) + (((-587/8768776500 : ℝ)) * ((t - 1)^10/t) + (((29/1929130830 : ℝ)) * ((t - 1)^11/t) + (((-1/382637520 : ℝ)) * ((t - 1)^12/t)))))))))))) := by
    intro t ht
    have ht0 : t ≠ 0 := hne t ht
    field_simp
    ring
  rw [intervalIntegral.integral_congr hpt]
  rw [intervalIntegral.integral_add hI0 (hI1.add (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11))))))))))]
  rw [intervalIntegral.integral_add hI1 (hI2.add (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11)))))))))]
  rw [intervalIntegral.integral_add hI2 (hI3.add (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11))))))))]
  rw [intervalIntegral.integral_add hI3 (hI4.add (hI5.add (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11)))))))]
  rw [intervalIntegral.integral_add hI4 (hI5.add (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11))))))]
  rw [intervalIntegral.integral_add hI5 (hI6.add (hI7.add (hI8.add (hI9.add (hI10.add hI11)))))]
  rw [intervalIntegral.integral_add hI6 (hI7.add (hI8.add (hI9.add (hI10.add hI11))))]
  rw [intervalIntegral.integral_add hI7 (hI8.add (hI9.add (hI10.add hI11)))]
  rw [intervalIntegral.integral_add hI8 (hI9.add (hI10.add hI11))]
  rw [intervalIntegral.integral_add hI9 (hI10.add hI11)]
  rw [intervalIntegral.integral_add hI10 hI11]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_shift_pow (m := 1) (by norm_num)]
  rw [int_shift_pow (m := 2) (by norm_num)]
  rw [int_shift_pow (m := 3) (by norm_num)]
  rw [int_shift_pow (m := 4) (by norm_num)]
  rw [int_shift_pow (m := 5) (by norm_num)]
  rw [int_shift_pow (m := 6) (by norm_num)]
  rw [int_shift_pow (m := 7) (by norm_num)]
  rw [int_shift_pow (m := 8) (by norm_num)]
  rw [int_shift_pow (m := 9) (by norm_num)]
  rw [int_shift_pow (m := 10) (by norm_num)]
  rw [int_shift_pow (m := 11) (by norm_num)]
  rw [int_shift_pow (m := 12) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring

set_option maxHeartbeats 8000000 in
/-- Lower bound for `∫_1^{8/5} Lam t/(5t)`: twelve power atoms and the `log (t+1)` atom. -/
private theorem int_Lam_lower :
    ((69708150737487243/100000000000000000000 : ℝ)) ≤ ∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t) := by
  have hlog : ∀ t ∈ Set.uIcc (1:ℝ) (8/5), log ((t + 1)/2) = log (t + 1) - log 2 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    rw [Real.log_div (by linarith [ht.1]) (by norm_num)]
  have hpt : ∀ t ∈ Set.uIcc (1:ℝ) (8/5),
      (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t) = ((336849806/3069071775 : ℝ)) * ((t - 1)^1/t) + (((-132245021/12276287100 : ℝ)) * ((t - 1)^2/t) + (((32021713/18414430650 : ℝ)) * ((t - 1)^3/t) + (((-16865803/49105148400 : ℝ)) * ((t - 1)^4/t) + (((1160981/15345358875 : ℝ)) * ((t - 1)^5/t) + (((-163946/9207215325 : ℝ)) * ((t - 1)^6/t) + (((375119/85934009700 : ℝ)) * ((t - 1)^7/t) + (((-30677/28060084800 : ℝ)) * ((t - 1)^8/t) + (((1082/3945949425 : ℝ)) * ((t - 1)^9/t) + (((-587/8768776500 : ℝ)) * ((t - 1)^10/t) + (((29/1929130830 : ℝ)) * ((t - 1)^11/t) + (((-1/382637520 : ℝ)) * ((t - 1)^12/t)))))))))))) + (-673699612/3069071775 : ℝ) * (log ((t + 1)/2)/t) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  have hJ : ∀ m : ℕ, 0 < m → IntervalIntegrable (fun t : ℝ => (t - 1)^m/t) volume (1:ℝ) (8/5) := by
    intro m hm
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ?_)
    · fun_prop
    · have : (0:ℝ) < t := by linarith [ht.1]
      exact this.ne'
  have hPint : IntervalIntegrable (fun t : ℝ => ((336849806/3069071775 : ℝ)) * ((t - 1)^1/t) + (((-132245021/12276287100 : ℝ)) * ((t - 1)^2/t) + (((32021713/18414430650 : ℝ)) * ((t - 1)^3/t) + (((-16865803/49105148400 : ℝ)) * ((t - 1)^4/t) + (((1160981/15345358875 : ℝ)) * ((t - 1)^5/t) + (((-163946/9207215325 : ℝ)) * ((t - 1)^6/t) + (((375119/85934009700 : ℝ)) * ((t - 1)^7/t) + (((-30677/28060084800 : ℝ)) * ((t - 1)^8/t) + (((1082/3945949425 : ℝ)) * ((t - 1)^9/t) + (((-587/8768776500 : ℝ)) * ((t - 1)^10/t) + (((29/1929130830 : ℝ)) * ((t - 1)^11/t) + (((-1/382637520 : ℝ)) * ((t - 1)^12/t))))))))))))) volume (1:ℝ) (8/5) :=
    (((hJ 1 (by norm_num)).const_mul (336849806/3069071775 : ℝ)).add (((hJ 2 (by norm_num)).const_mul (-132245021/12276287100 : ℝ)).add (((hJ 3 (by norm_num)).const_mul (32021713/18414430650 : ℝ)).add (((hJ 4 (by norm_num)).const_mul (-16865803/49105148400 : ℝ)).add (((hJ 5 (by norm_num)).const_mul (1160981/15345358875 : ℝ)).add (((hJ 6 (by norm_num)).const_mul (-163946/9207215325 : ℝ)).add (((hJ 7 (by norm_num)).const_mul (375119/85934009700 : ℝ)).add (((hJ 8 (by norm_num)).const_mul (-30677/28060084800 : ℝ)).add (((hJ 9 (by norm_num)).const_mul (1082/3945949425 : ℝ)).add (((hJ 10 (by norm_num)).const_mul (-587/8768776500 : ℝ)).add (((hJ 11 (by norm_num)).const_mul (29/1929130830 : ℝ)).add ((hJ 12 (by norm_num)).const_mul (-1/382637520 : ℝ)))))))))))))
  have hLint : IntervalIntegrable (fun t : ℝ => (-673699612/3069071775 : ℝ) * (log ((t + 1)/2)/t)) volume (1:ℝ) (8/5) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)]
    refine ContinuousOn.const_mul ?_ (-673699612/3069071775 : ℝ)
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ?_)
    · refine ContinuousOn.log ?_ ?_
      · fun_prop
      · intro t ht
        have : (0:ℝ) < (t + 1)/2 := by linarith [ht.1]
        exact this.ne'
    · have : (0:ℝ) < t := by linarith [ht.1]
      exact this.ne'
  have hsum_eq : (∫ t in (1:ℝ)..(8/5), (((336849806/3069071775 : ℝ)) * ((t - 1)^1/t) + (((-132245021/12276287100 : ℝ)) * ((t - 1)^2/t) + (((32021713/18414430650 : ℝ)) * ((t - 1)^3/t) + (((-16865803/49105148400 : ℝ)) * ((t - 1)^4/t) + (((1160981/15345358875 : ℝ)) * ((t - 1)^5/t) + (((-163946/9207215325 : ℝ)) * ((t - 1)^6/t) + (((375119/85934009700 : ℝ)) * ((t - 1)^7/t) + (((-30677/28060084800 : ℝ)) * ((t - 1)^8/t) + (((1082/3945949425 : ℝ)) * ((t - 1)^9/t) + (((-587/8768776500 : ℝ)) * ((t - 1)^10/t) + (((29/1929130830 : ℝ)) * ((t - 1)^11/t) + (((-1/382637520 : ℝ)) * ((t - 1)^12/t)))))))))))))) = (∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12)/(5*t)) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hPint hLint,
    intervalIntegral.integral_const_mul, hsum_eq, int_poly_eq]
  have hI1 : IntervalIntegrable (fun t : ℝ => log (t + 1)/t) volume (1:ℝ) (8/5) :=
    log_succ_div_integrable_exp (by norm_num) (by norm_num)
  have hI2 : IntervalIntegrable (fun t : ℝ => log 2 * ((1:ℝ)/t)) volume (1:ℝ) (8/5) :=
    (inv_integrable_exp (by norm_num) (by norm_num)).const_mul (log 2)
  have hpt2 : ∀ t ∈ Set.uIcc (1:ℝ) (8/5), log ((t + 1)/2)/t = log (t + 1)/t - log 2 * ((1:ℝ)/t) := by
    intro t ht
    rw [hlog t ht]
    have ht0 : t ≠ 0 := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
      linarith [ht.1]
    field_simp
  rw [intervalIntegral.integral_congr hpt2, intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_const_mul, integral_one_div_exp (by norm_num) (by norm_num)]
  have hI : (∫ t in (1:ℝ)..(8/5), log (t + 1)/t) ≤ ((38530995894502504061/100000000000000000000 : ℝ)) := xilog1
  have hl2 : ((69314718055994530941/100000000000000000000 : ℝ)) ≤ log 2 := lg2b.1
  have hl85 : ((11750090731143388841/25000000000000000000 : ℝ)) ≤ log (8/5) := lg85b.1
  have hu85 : log (8/5) ≤ ((47000362924573555373/100000000000000000000 : ℝ)) := lg85b.2
  have hprod : ((69314718055994530941/100000000000000000000 : ℝ)) * ((11750090731143388841/25000000000000000000 : ℝ)) ≤ log 2 * log (8/5) :=
    mul_le_mul hl2 hl85 (by norm_num) (by linarith [hl2, show (0:ℝ) < ((69314718055994530941/100000000000000000000 : ℝ)) from by norm_num])
  have h85pos : (0:ℝ) < log (8/5) := by linarith [hl85, show (0:ℝ) < ((11750090731143388841/25000000000000000000 : ℝ)) from by norm_num]
  nlinarith [hprod, hI, hu85, show ((-673699612/3069071775 : ℝ)) < 0 from by norm_num, show ((-83516329409459/680597356824000 : ℝ)) < 0 from by norm_num]


set_option maxHeartbeats 8000000 in
/-- The certified `sigma0` bound on `[1, 8/5]`, from the `Lam` primitive. -/
private theorem sig_left_lower :
    (841574267304418568639/1000000000000000000000000 : ℝ) ≤ ∫ t in (1:ℝ)..(8/5), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t) := by
  have hK : (0:ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKle : 1 - Wu04Integral.sigma 3 5 4 ≤ (828306585/10^9 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hgi : IntervalIntegrable (fun x : ℝ => log ((x + 2)/3)/(x + 1)) volume (1:ℝ) (8/5) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)]
    refine ContinuousOn.div ?_ (continuousOn_id.add continuousOn_const) (fun x hx => ?_)
    · refine ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const 3) ?_
      intro x hx
      exact (by linarith [hx.1] : (0:ℝ) < (x + 2)/3).ne'
    · have : (0:ℝ) < x + 1 := by linarith [hx.1]
      exact this.ne'
  have hcont1 : ContinuousOn (fun t : ℝ => (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))/(5*t))
      (Set.uIcc (1:ℝ) (8/5)) := by
    have hprim : ContinuousOn (fun t : ℝ => ∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))
        (Set.uIcc (1:ℝ) (8/5)) :=
      continuousOn_primitive_interval' hgi (by rw [Set.mem_uIcc]; norm_num)
    refine ContinuousOn.div hprim ?_ (fun t ht => ?_)
    · fun_prop
    · rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
      have : (0:ℝ) < 5*t := by linarith [ht.1]
      exact this.ne'
  have hcont2 : ContinuousOn (fun t : ℝ => (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t)) (Set.uIcc (1:ℝ) (8/5)) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => ?_)
    · have hp : ContinuousOn (fun t : ℝ => (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12)) (Set.uIcc (1:ℝ) (8/5)) := by fun_prop
      have hl0 : ContinuousOn (fun t : ℝ => log ((t + 1)/2)) (Set.uIcc (1:ℝ) (8/5)) := by
        refine ContinuousOn.log ?_ ?_
        · fun_prop
        · intro t ht
          rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
          exact (by linarith [ht.1] : (0:ℝ) < (t + 1)/2).ne'
      simpa only [Pi.add_def] using hp.add (ContinuousOn.const_mul hl0 ((-673699612/613814355 : ℝ) : ℝ))
    · fun_prop
    · rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
      have : (0:ℝ) < 5*t := by linarith [ht.1]
      exact this.ne'
  have hmono : (∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t)) ≤
      ∫ t in (1:ℝ)..(8/5), (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))/(5*t) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 8/5)
      hcont2.intervalIntegrable hcont1.intervalIntegrable (fun t ht => ?_)
    have hL := Lam_le_M ⟨ht.1, ht.2⟩
    have ht0 : (0:ℝ) < 5*t := by linarith [ht.1]
    exact div_le_div_of_nonneg_right hL ht0.le
  have e : (∫ t in (1:ℝ)..(8/5), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) =
      (1/(1 - Wu04Integral.sigma 3 5 4)) *
        (∫ t in (1:ℝ)..(8/5), (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))/(5*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    rw [sigma0_as_M ⟨ht.1, by linarith [ht.2]⟩]
    field_simp
  rw [e]
  have hnonneg : (0:ℝ) ≤ ∫ t in (1:ℝ)..(8/5), (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))/(5*t) :=
    le_trans (by norm_num : (0:ℝ) ≤ (69708150737487243/100000000000000000000 : ℝ)) (le_trans int_Lam_lower hmono)
  have h1 : (841574267304418568639/1000000000000000000000000 : ℝ) ≤ (1/(828306585/10^9 : ℝ)) * (69708150737487243/100000000000000000000 : ℝ) := by norm_num
  have h2 : (1/(828306585/10^9 : ℝ)) * (69708150737487243/100000000000000000000 : ℝ) ≤
      (1/(828306585/10^9 : ℝ)) * (∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t)) :=
    mul_le_mul_of_nonneg_left int_Lam_lower (by norm_num)
  have h3 : (1/(828306585/10^9 : ℝ)) * (∫ t in (1:ℝ)..(8/5), (((336849806/613814355 : ℝ)) * (t - 1)^1 + ((-132245021/2455257420 : ℝ)) * (t - 1)^2 + ((32021713/3682886130 : ℝ)) * (t - 1)^3 + ((-16865803/9821029680 : ℝ)) * (t - 1)^4 + ((1160981/3069071775 : ℝ)) * (t - 1)^5 + ((-163946/1841443065 : ℝ)) * (t - 1)^6 + ((375119/17186801940 : ℝ)) * (t - 1)^7 + ((-30677/5612016960 : ℝ)) * (t - 1)^8 + ((1082/789189885 : ℝ)) * (t - 1)^9 + ((-587/1753755300 : ℝ)) * (t - 1)^10 + ((29/385826166 : ℝ)) * (t - 1)^11 + ((-1/76527504 : ℝ)) * (t - 1)^12 + (-673699612/613814355 : ℝ) * log ((t + 1)/2))/(5*t)) ≤
      (1/(1 - Wu04Integral.sigma 3 5 4)) *
        (∫ t in (1:ℝ)..(8/5), (∫ x in (1:ℝ)..t, log ((x + 2)/3)/(x + 1))/(5*t)) := by
    refine mul_le_mul (one_div_le_one_div_of_le hK hKle) hmono ?_ ?_
    · exact le_trans (by norm_num : (0:ℝ) ≤ (69708150737487243/100000000000000000000 : ℝ)) int_Lam_lower
    · exact le_of_lt (one_div_pos.mpr hK)
  linarith [h1, h2, h3]


set_option maxHeartbeats 8000000 in
/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[1, 8/5]` of `a_{4,1}`:
quadrature value 0.028980830855, stated bound leaves 2.37e-08. HARD. -/
theorem leaf_left :
    (28980807159/1000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 3 t := by
  have hX : ∀ t : ℝ, tableKernel 3 t = LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t := by
    intro t
    simp only [Wu04Table.tableKernel]
    norm_num
  simp only [hX]
  have hm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1:ℝ) (8/5) := by
    have h := leaf_integrable
    have h2 : IntervalIntegrable (fun t : ℝ => tableKernel 3 t) volume (1:ℝ) (8/5) :=
      h.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
    exact h2.congr_uIoo (fun t _ => hX t)
  have hI0 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1 : ℝ) (9373/7275 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI2 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI3 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI4 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI5 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hI6 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (39/25 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gm : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (1:ℝ) (8/5) :=
    sig5_int (a := (1:ℝ)) (b := (8/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have gI0 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (1 : ℝ) (9373/7275 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (9373/7275 : ℝ) (14626/11125 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI2 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (14626/11125 : ℝ) (9724/7275 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI3 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (9724/7275 : ℝ) (184/125 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI4 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (184/125 : ℝ) (1001572/647475 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI5 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (1001572/647475 : ℝ) (39/25 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gI6 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (39/25 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9373/7275 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR2 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (14626/11125 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR3 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (9724/7275 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR4 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (184/125 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR5 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (1001572/647475 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR6 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (39/25 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have hR7 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) volume (8/5 : ℝ) (8/5 : ℝ) :=
    hm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR1 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (9373/7275 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR2 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (14626/11125 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR3 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (9724/7275 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR4 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (184/125 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR5 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (1001572/647475 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR6 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (39/25 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have gR7 : IntervalIntegrable (fun t : ℝ => LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) volume (8/5 : ℝ) (8/5 : ℝ) :=
    gm.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num))
  have x0 : (∫ t in (1 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (9373/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI0 hR1).symm
  have s0 : (∫ t in (1 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (9373/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI0 gR1).symm
  have x1 : (∫ t in (9373/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (14626/11125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hR2).symm
  have s1 : (∫ t in (9373/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (14626/11125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI1 gR2).symm
  have x2 : (∫ t in (14626/11125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (9724/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI2 hR3).symm
  have s2 : (∫ t in (14626/11125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (9724/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI2 gR3).symm
  have x3 : (∫ t in (9724/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (184/125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI3 hR4).symm
  have s3 : (∫ t in (9724/7275 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (184/125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI3 gR4).symm
  have x4 : (∫ t in (184/125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (1001572/647475 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI4 hR5).symm
  have s4 : (∫ t in (184/125 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (1001572/647475 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI4 gR5).symm
  have x5 : (∫ t in (1001572/647475 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI5 hR6).symm
  have s5 : (∫ t in (1001572/647475 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = (∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) :=
    (intervalIntegral.integral_add_adjacent_intervals gI5 gR6).symm
  have hsub : (∫ t in (1:ℝ)..(8/5), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) = ((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)))))))) := by
    linarith [s0, s1, s2, s3, s4, s5]
  have hGnonneg : (0:ℝ) ≤ ((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)))))))) :=
    le_trans (by norm_num : (0:ℝ) ≤ (841574267304418568639/1000000000000000000000000 : ℝ)) (by linarith [hsub, sig_left_lower])
  have hc0 : ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) ≤ log (2000000/67041) := by
    rw [show log (2000000/67041 : ℝ) = 5 * log 2 + log (62500/67041) from by
      rw [show (2000000/67041 : ℝ) = 32 * (62500/67041) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
      push_cast
      ring]
    linarith [lg50.1, lg52.1]
  have hmul : ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) * ((841574267304418568639/1000000000000000000000000 : ℝ) : ℝ) ≤ log (2000000/67041) * ((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)))))))) := by
    have hstep1 : ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) * ((841574267304418568639/1000000000000000000000000 : ℝ) : ℝ) ≤ ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) * (((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t))))))))) :=
      mul_le_mul_of_nonneg_left (by linarith [hsub, sig_left_lower]) (by norm_num)
    have hstep2 : ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) * (((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t))))))))) ≤ log (2000000/67041) * (((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t))))))))) :=
      mul_le_mul_of_nonneg_right hc0 hGnonneg
    exact le_trans hstep1 hstep2
  have ee : (∫ t in (1:ℝ)..(8/5), LeanLab.ChenDoubleSieve.Wu04Functional.Xi2 (LeanLab.ChenDoubleSieve.Wu04Functional.tableParams ⟨3, by norm_num⟩) t) = log (2000000/67041) * ((∫ t in (1 : ℝ)..(9373/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), LeanLab.ChenDoubleSieve.Wu04Integral.sigma0 t/(5*t)))))))) + ((∫ t in (1 : ℝ)..(9373/7275 : ℝ), (0:ℝ)) + ((∫ t in (9373/7275 : ℝ)..(14626/11125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t))) + ((∫ t in (14626/11125 : ℝ)..(9724/7275 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))))) + ((∫ t in (9724/7275 : ℝ)..(184/125 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (10609/625 / ((6592/625 - 89/25*t) * (309/50 - 5/2*t))) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t)))))) + ((∫ t in (184/125 : ℝ)..(1001572/647475 : ℝ), (1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 / (19673/2500 - 291/100*t)) + (1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (103/25 * (78/25 - t) / (6592/625 - 89/25*t))))))) + ((∫ t in (1001572/647475 : ℝ)..(39/25 : ℝ), 1 / (5*t) * log ((t + 1) / (191/100 * (64/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t))))) + (∫ t in (39/25 : ℝ)..(8/5 : ℝ), 1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + (1 / (5*t) * log ((t + 1) / (3/2 * (78/25 - t))) + ((1/(5*t) + 1/(5*(103/25 - t))) * log (78/25 - t) + (1 / (5*t) * log ((t + 1)^2 / (3056/625)))))))))))) := by
    linarith [x0, x1, x2, x3, x4, x5, e0 hI0, e1 hI1, e2 hI2, e3 hI3, e4 hI4, e5 hI5, e6 hI6]
  have hnum : (28980807159/1000000000000 : ℝ) ≤ ((339559808701172366949/100000000000000000000 : ℝ) : ℝ) * ((841574267304418568639/1000000000000000000000000 : ℝ) : ℝ) + ((0 : ℝ) + (689541584054605949791953439180491489/12500000000000000000000000000000000000000 : ℝ) + (83696248686524752021469198163152061/400000000000000000000000000000000000000 : ℝ) + (4065944732352145538796360343027435973/500000000000000000000000000000000000000 : ℝ) + (59527868558245537255903967715233286413/6250000000000000000000000000000000000000 : ℝ) + (24698474198442007916598328881435484503/12500000000000000000000000000000000000000 : ℝ) + (3891595342920611446779921435502015667/625000000000000000000000000000000000000 : ℝ)) := by norm_num
  nlinarith [ee, hmul, pw0, pw1, pw2, pw3, pw4, pw5, pw6, hnum]





set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a : ((69314718055994530941/100000000000000000000 : ℝ)) ≤ log ((2 : ℝ)) ∧ log ((2 : ℝ)) ≤ ((34657359027997265471/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((2 : ℝ))) (x := ((1/3 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx0941c354 : ((-3506890789400140833/50000000000000000000 : ℝ)) ≤ log ((62500/67041 : ℝ)) ∧ log ((62500/67041 : ℝ)) ≤ ((-1402756315760056333/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1:ℝ) / ((62500/67041 : ℝ)))) (x := ((4541/129541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 50
  have h1 : log ((62500/67041 : ℝ)) = -log ((1:ℝ) / ((62500/67041 : ℝ))) := by
    rw [show ((1:ℝ) / ((62500/67041 : ℝ))) = ((62500/67041 : ℝ))⁻¹ by field_simp]
    rw [Real.log_inv]
    ring
  constructor <;> rw [h1] <;> linarith [h.1, h.2]

set_option maxHeartbeats 4000000 in
private theorem lgx59b05e09 : ((28141245943818553129/100000000000000000000 : ℝ)) ≤ log ((53/40 : ℝ)) ∧ log ((53/40 : ℝ)) ≤ ((2814124594381855313/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((53/40 : ℝ))) (x := ((13/93 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx0674e18e : ((3704127168034908451/100000000000000000000 : ℝ)) ≤ log ((55/53 : ℝ)) ∧ log ((55/53 : ℝ)) ≤ ((926031792008727113/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((55/53 : ℝ))) (x := ((1/54 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx33eed911 : ((40546510810816438197/100000000000000000000 : ℝ)) ≤ log ((3/2 : ℝ)) ∧ log ((3/2 : ℝ)) ≤ ((20273255405408219099/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3/2 : ℝ))) (x := ((1/5 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxf0b830ac : ((158711050055000961211/100000000000000000000 : ℝ)) ≤ log ((3056/625 : ℝ)) ∧ log ((3056/625 : ℝ)) ≤ ((39677762513750240303/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3056/625 : ℝ))) (x := ((2431/3681 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx171b6d42 : ((1402756315760056333/20000000000000000000 : ℝ)) ≤ log ((67041/62500 : ℝ)) ∧ log ((67041/62500 : ℝ)) ≤ ((3506890789400140833/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((67041/62500 : ℝ))) (x := ((4541/129541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxbdd432a4 : ((105082162483176122149/100000000000000000000 : ℝ)) ≤ log ((143/50 : ℝ)) ∧ log ((143/50 : ℝ)) ≤ ((2101643249663522443/2000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((143/50 : ℝ))) (x := ((93/193 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxa47e4dd1 : ((28141245943818553129/100000000000000000000 : ℝ)) ≤ log ((((53/25 : ℝ)) / ((8/5 : ℝ)))) ∧ log ((((53/25 : ℝ)) / ((8/5 : ℝ)))) ≤ ((2814124594381855313/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((53/25 : ℝ)) / ((8/5 : ℝ))))) (x := ((13/93 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a0 : ((23111172096338662927/100000000000000000000 : ℝ)) ≤ log ((63/50 : ℝ)) ∧ log ((63/50 : ℝ)) ≤ ((1444448256021166433/6250000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((63/50 : ℝ))) (x := ((13/113 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a1 : ((23111172096338662927/100000000000000000000 : ℝ)) ≤ log ((((63/25 : ℝ)) / ((2 : ℝ)))) ∧ log ((((63/25 : ℝ)) / ((2 : ℝ)))) ≤ ((1444448256021166433/6250000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((63/25 : ℝ)) / ((2 : ℝ))))) (x := ((13/113 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a2 : ((115057202759882074497/100000000000000000000 : ℝ)) ≤ log ((79/25 : ℝ)) ∧ log ((79/25 : ℝ)) ≤ ((57528601379941037249/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((79/25 : ℝ))) (x := ((27/52 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a3 : ((3704127168034908451/100000000000000000000 : ℝ)) ≤ log ((((11/5 : ℝ)) / ((53/25 : ℝ)))) ∧ log ((((11/5 : ℝ)) / ((53/25 : ℝ)))) ≤ ((926031792008727113/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((11/5 : ℝ)) / ((53/25 : ℝ))))) (x := ((1/54 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(8/5 : ℝ), (53/25 : ℝ)]`, lower bound: 12 series terms about `(93/50 : ℝ)`,
ratio `(1/11 : ℝ)`, margin 8.96e-15. -/
private theorem iI1 :
    ((1838270997538449701/6250000000000000000 : ℝ)) ≤ ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((8/5 : ℝ)) ((53/25 : ℝ)), |(t - ((93/50 : ℝ))) / ((143/50 : ℝ))| ≤ ((1/11 : ℝ)) := by
    intro t ht
    have h1 : |t - ((93/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((143/50 : ℝ)))]
    have h2 : |t - ((93/50 : ℝ))| / ((143/50 : ℝ)) ≤ ((13/50 : ℝ)) / ((143/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / ((143/50 : ℝ)) ≤ ((1/11 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((93/50 : ℝ))) (σ := ((143/50 : ℝ))) (r := ((1/11 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 12
  have hclosed : log ((143/50 : ℝ)) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) +
      ∑ i ∈ Finset.range 12, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((143/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) =
      (log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) + ((1804382959597672675486775185889/6139074305925033289649886628575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (m := ((93/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/11 : ℝ) : ℝ) ^ (12 + 1) / (1 - ((1/11 : ℝ)))) = ((1/31384283767210 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) := by norm_num
  have hmono : ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) ≤ (log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) := by
    have h1 : ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) ≤ log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ)) := by linarith [lgxbdd432a4.1]
    exact mul_le_mul h1 lgxa47e4dd1.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/31384283767210 : ℝ)) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤ ((1/31384283767210 : ℝ)) * ((2814124594381855313/10000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxa47e4dd1.2 (by norm_num)
  have hnum : ((1838270997538449701/6250000000000000000 : ℝ)) ≤ ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) + ((1804382959597672675486775185889/6139074305925033289649886628575 : ℝ)) - ((1/31384283767210 : ℝ)) * ((2814124594381855313/10000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((78/25 : ℝ)) - t) / t` on `[(8/5 : ℝ), (53/25 : ℝ)]`, upper bound: 16 series terms about `(93/50 : ℝ)`,
ratio `(13/63 : ℝ)`, margin 7.91e-13. -/
private theorem iI3 :
    ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t ≤ ((3287375271475468149/50000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((8/5 : ℝ)) ((53/25 : ℝ)), |(t - ((93/50 : ℝ))) / (((78/25 : ℝ)) - ((93/50 : ℝ)))| ≤ ((13/63 : ℝ)) := by
    intro t ht
    have h1 : |t - ((93/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((78/25 : ℝ)) - ((93/50 : ℝ)))]
    have h2 : |t - ((93/50 : ℝ))| / (((78/25 : ℝ)) - ((93/50 : ℝ))) ≤ ((13/50 : ℝ)) / (((78/25 : ℝ)) - ((93/50 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / (((78/25 : ℝ)) - ((93/50 : ℝ))) ≤ ((13/63 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (al := ((78/25 : ℝ))) (m := ((93/50 : ℝ)))
    (r := ((13/63 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 16
  have h2 : (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((13/63 : ℝ) : ℝ) ^ (16 + 1) / (1 - ((13/63 : ℝ)))) = ((8650415919381337933/3079064564009108245716374272050 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((8650415919381337933/3079064564009108245716374272050 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) -
      ∑ i ∈ Finset.range 16, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((93/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) =
      (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) + ((6443286795791157800689299086900204/1303983842857857342060884504213175 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (m := ((93/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((8650415919381337933/3079064564009108245716374272050 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) -
      ∑ i ∈ Finset.range 16, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((93/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hmono : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤
      ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) := by
    have h1 : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤
        (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * ((28141245943818553129/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lgxa47e4dd1.1 (by linarith [lgxca9a4b7a0.2])
    have h2 : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * ((28141245943818553129/100000000000000000000 : ℝ)) ≤ ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lgxca9a4b7a0.2]) (by norm_num)
    linarith
  have hnum : ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) + ((6443286795791157800689299086900204/1303983842857857342060884504213175 : ℝ)) ≤ ((3287375271475468149/50000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-1 : ℝ))) / t` on `[(2 : ℝ), (63/25 : ℝ)]`, lower bound: 16 series terms about `(113/50 : ℝ)`,
ratio `(13/63 : ℝ)`, margin 6.49e-13. -/
private theorem iI4 :
    ((4989392499258575117/100000000000000000000 : ℝ)) ≤ ∫ t in ((2 : ℝ))..((63/25 : ℝ)), log (t + ((-1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((2 : ℝ)) ((63/25 : ℝ)), |(t - ((113/50 : ℝ))) / ((63/50 : ℝ))| ≤ ((13/63 : ℝ)) := by
    intro t ht
    have h1 : |t - ((113/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((63/50 : ℝ)))]
    have h2 : |t - ((113/50 : ℝ))| / ((63/50 : ℝ)) ≤ ((13/50 : ℝ)) / ((63/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / ((63/50 : ℝ)) ≤ ((13/63 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((2 : ℝ))) (b := ((63/25 : ℝ))) (γ := ((-1 : ℝ)))
    (c := ((113/50 : ℝ))) (σ := ((63/50 : ℝ))) (r := ((13/63 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 16
  have hclosed : log ((63/50 : ℝ)) * log (((63/25 : ℝ)) / ((2 : ℝ))) +
      ∑ i ∈ Finset.range 16, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((63/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((2 : ℝ))..((63/25 : ℝ)), (t - ((113/50 : ℝ))) ^ (i + 1) / t) =
      (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) + ((973777413881920566059237995152508556/2347170917144143215709592107583715 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((2 : ℝ))) (b := ((63/25 : ℝ))) (m := ((113/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((13/63 : ℝ) : ℝ) ^ (16 + 1) / (1 - ((13/63 : ℝ)))) = ((8650415919381337933/3079064564009108245716374272050 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-98788325389599642511384813127474530045801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) ≤ (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) := by
    have h1 : (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) ≥ (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lgxca9a4b7a1.2 (by linarith [lgxca9a4b7a0.2])
    have h2 : (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * ((1444448256021166433/6250000000000000000 : ℝ)) ≥ ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lgxca9a4b7a0.1]) (by norm_num)
    linarith
  have hE : ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * log (((63/25 : ℝ)) / ((2 : ℝ))) ≤ ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxca9a4b7a1.2 (by norm_num)
  have hnum : ((4989392499258575117/100000000000000000000 : ℝ)) ≤ ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) + ((973777413881920566059237995152508556/2347170917144143215709592107583715 : ℝ)) - ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(53/25 : ℝ), (11/5 : ℝ)]`, lower bound: 6 series terms about `(54/25 : ℝ)`,
ratio `(1/79 : ℝ)`, margin 1.95e-15. -/
private theorem iI6 :
    ((2130738353664707391/50000000000000000000 : ℝ)) ≤ ∫ t in ((53/25 : ℝ))..((11/5 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((53/25 : ℝ)) ((11/5 : ℝ)), |(t - ((54/25 : ℝ))) / ((79/25 : ℝ))| ≤ ((1/79 : ℝ)) := by
    intro t ht
    have h1 : |t - ((54/25 : ℝ))| ≤ ((1/25 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((79/25 : ℝ)))]
    have h2 : |t - ((54/25 : ℝ))| / ((79/25 : ℝ)) ≤ ((1/25 : ℝ)) / ((79/25 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/25 : ℝ)) / ((79/25 : ℝ)) ≤ ((1/79 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((53/25 : ℝ))) (b := ((11/5 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((54/25 : ℝ))) (σ := ((79/25 : ℝ))) (r := ((1/79 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((79/25 : ℝ)) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((79/25 : ℝ)) ^ (i + 1))) *
        (∫ t in ((53/25 : ℝ))..((11/5 : ℝ)), (t - ((54/25 : ℝ))) ^ (i + 1) / t) =
      (log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ))) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) + ((2279073809687/54694677492225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((53/25 : ℝ))) (b := ((11/5 : ℝ))) (m := ((54/25 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/79 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((1/79 : ℝ)))) = ((1/18960821530638 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) := by norm_num
  have hmono : ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) * ((3704127168034908451/100000000000000000000 : ℝ)) ≤ (log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ))) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) := by
    have h1 : ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) ≤ log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ)) := by linarith [lgxca9a4b7a2.1]
    exact mul_le_mul h1 lgxca9a4b7a3.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/18960821530638 : ℝ)) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) ≤ ((1/18960821530638 : ℝ)) * ((926031792008727113/25000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxca9a4b7a3.2 (by norm_num)
  have hnum : ((2130738353664707391/50000000000000000000 : ℝ)) ≤ ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) * ((3704127168034908451/100000000000000000000 : ℝ)) + ((2279073809687/54694677492225 : ℝ)) - ((1/18960821530638 : ℝ)) * ((926031792008727113/25000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]


/-! ## The two smooth representatives of `Xi2 (tableParams 3)` on `[8/5, 11/5]` -/

set_option maxHeartbeats 2000000 in
/-- On `(8/5, 53/25)` the row-4 kernel is the `sigma0` term plus four window terms; the windows
`[a1,3]`, `[a8,a0]`, `[a6,a4]`, `[a4,a7]`, `[a5,a7]` are disjoint from the piece. -/
private theorem hs1 : ∀ t ∈ Set.uIoo (8/5:ℝ) (53/25),
    Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t = (log (1024 / (536328/15625:ℝ)) * (Wu04Integral.sigma0 t / (5*t)) + ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (8/5:ℝ) ≤ 53/25),
    max_eq_right (by norm_num : (8/5:ℝ) ≤ 53/25)] at ht
  have i1 : Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, -⟩; linarith [ht.2])
  have i2 : Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i3 : Wu04Functional.ind (184/125) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have i5 : Wu04Functional.ind (39/25) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have i6 : Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i7 : Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i8 : Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i9 : Wu04Functional.ind (1001572/647475) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have hA : log ((t + 1) / (3/2 * (78/25 - t))) = log (t+1) - log (3/2) - log (78/25 - t) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    have h2 : (0:ℝ) < 78/25 - t := by linarith [ht.2]
    rw [Real.log_div ht1.ne' (by positivity), Real.log_mul (by norm_num) h2.ne']
    ring
  have hB : log ((t + 1)^2 / (3056/625)) = 2 * log (t+1) - log (3056/625) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hC : (1:ℝ)/(5*t*(1 - t/(103/25))) * log (78/25 - t) =
      (1/5)*(1/t + 1/(103/25 - t))*log (78/25 - t) := by
    have ht0 : t ≠ 0 := by
      have hh : (0:ℝ) < t := by linarith [ht.1]
      exact hh.ne'
    have hsp : (103/25 : ℝ) - t ≠ 0 := by
      have hh : (0:ℝ) < 103/25 - t := by linarith [ht.2]
      exact hh.ne'
    have e1 : (1:ℝ)/(5*t*(1 - t/(103/25))) = (103/25)/(5*t*((103/25:ℝ) - t)) := by
      field_simp
    have e2 : (1/5)*(1/t + 1/(103/25 - t)) = (103/25)/(5*t*((103/25:ℝ) - t)) := by
      have hco' : 1 + t * 25 / (103 - t*25) = 103 / (103 - t*25) := by
        have hh : (103 - t*25 : ℝ) ≠ 0 := by
          have hh2 : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
          exact hh2.ne'
        field_simp
        ring
      field_simp
      exact hco'
    rw [e1, e2]
  rw [Wu04Functional.Xi2, Wu04Functional.alpha, Wu04Functional.tableParams]
  norm_num
  rw [i1, i2, i3, i5, i6, i7, i8, i9]
  rw [hA, hB, hC]
  have ht0 : t ≠ 0 := by
    have hh : (0:ℝ) < t := by linarith [ht.1]
    exact hh.ne'
  have hsp2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- On `(53/25, 11/5)` only the `(t+1)^5` window survives. -/
private theorem hs2 : ∀ t ∈ Set.uIoo (53/25:ℝ) (11/5),
    Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t = (log (1024 / (536328/15625:ℝ)) * (Wu04Integral.sigma0 t / (5*t)) + (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (53/25:ℝ) ≤ 11/5),
    max_eq_right (by norm_num : (53/25:ℝ) ≤ 11/5)] at ht
  have i1 : Wu04Functional.ind (53/25) 3 t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨le_of_lt ht.1, by linarith [ht.2]⟩
  have i2 : Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i3 : Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i5 : Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i6 : Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i7 : Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i8 : Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i9 : Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have hA : log ((t + 1)^5 / (536328/15625)) = 5*log (t+1) - log (536328/15625) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [Wu04Functional.Xi2, Wu04Functional.alpha, Wu04Functional.tableParams]
  norm_num
  rw [i1, i2, i3, i5, i6, i7, i8, i9]
  rw [hA]
  ring_nf


/-! ## The two pieces -/

/-- `log (c - t)/t` is interval integrable on `[8/5, 53/25]` for `c > 53/25`. -/
private theorem int_log_dec_div {c : ℝ} (hc : (53/25:ℝ) < c) :
    IntervalIntegrable (fun t : ℝ => log (c - t) / t) volume (8/5:ℝ) (53/25) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  refine ContinuousOn.div ?_ continuousOn_id ?_
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    have h1 : (0:ℝ) < c - t := by linarith [ht.2]
    exact h1.ne'
  · intro t ht
    have h1 : (0:ℝ) < t := by linarith [ht.1]
    exact h1.ne'

/-- `(1/5) log (78/25 - t)/(103/25 - t)` is interval integrable on `[8/5, 53/25]`. -/
private theorem int_log_dec_div_sub :
    IntervalIntegrable (fun t : ℝ => (1/5) * (log (78/25 - t) / ((103/25:ℝ) - t)))
      volume (8/5:ℝ) (53/25) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    exact (show (0:ℝ) < 78/25 - t by linarith [ht.2]).ne'
  · intro t ht
    exact (show (0:ℝ) < 103/25 - t by linarith [ht.2]).ne'

/-- `sigma0/(5t)` is interval integrable on any `[a,b] ⊆ [1, 11/5]`. -/
private theorem sigma0_div_five_int {a b : ℝ} (ha : (1:ℝ) ≤ a) (hb : b ≤ 11/5) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5*t)) volume a b := by
  have h := (sigma0_div_two_integrable_Icc ha hb hab).const_mul (2/5)
  refine h.congr_uIoo (fun t _ => ?_)
  show (2/5) * (Wu04Integral.sigma0 t / (2 * t)) = Wu04Integral.sigma0 t / (5 * t)
  field_simp
  try ring

set_option maxHeartbeats 2000000 in
/-- The first piece's non-`sigma0` part over `[8/5, 53/25]`. -/
private theorem int_G1 : IntervalIntegrable (fun t : ℝ => ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) volume (8/5:ℝ) (53/25) := by
  have hB : IntervalIntegrable (fun t : ℝ => (4/5) * (log (t + 1) / t)) volume (8/5:ℝ) (53/25) := by
    have h := (log_succ_div_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (4/5)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((2*log (3/2) + log (3056/625))/5)) * (1/t)) volume (8/5:ℝ) (53/25) := by
    have h := (inv_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (-((2*log (3/2) + log (3056/625))/5))
    convert h using 1
    try ext t
    try ring
  have hD : IntervalIntegrable (fun t : ℝ => (-((1:ℝ)/5)) * (log (78/25 - t) / t)) volume (8/5:ℝ) (53/25) :=
    (int_log_dec_div (c := 78/25) (by norm_num)).const_mul (-((1:ℝ)/5))
  have hE := int_log_dec_div_sub
  exact hB.add (hC1.add (hD.add hE))

set_option maxHeartbeats 2000000 in
/-- The second piece's non-`sigma0` part over `[53/25, 11/5]`. -/
private theorem int_G2 : IntervalIntegrable (fun t : ℝ => (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) volume (53/25:ℝ) (11/5) := by
  have hB : IntervalIntegrable (fun t : ℝ => log (t + 1) / t) volume (53/25:ℝ) (11/5) := by
    have h := log_succ_div_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((log (536328/15625))/5)) * (1/t)) volume (53/25:ℝ) (11/5) := by
    have h := (inv_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)).const_mul (-((log (536328/15625))/5))
    convert h using 1
    try ext t
    try ring
  exact hB.add hC1

set_option maxHeartbeats 4000000 in
/-- The first piece's non-`sigma0` integral from below (margin 1e-12). -/
private theorem p1 : ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t)))))) := by
  have hB : IntervalIntegrable (fun t : ℝ => (4/5) * (log (t + 1) / t)) volume (8/5:ℝ) (53/25) := by
    have h := (log_succ_div_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (4/5)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((2*log (3/2) + log (3056/625))/5)) * (1/t)) volume (8/5:ℝ) (53/25) := by
    have h := (inv_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (-((2*log (3/2) + log (3056/625))/5))
    convert h using 1
    try ext t
    try ring
  have hD : IntervalIntegrable (fun t : ℝ => (-((1:ℝ)/5)) * (log (78/25 - t) / t)) volume (8/5:ℝ) (53/25) :=
    (int_log_dec_div (c := 78/25) (by norm_num)).const_mul (-((1:ℝ)/5))
  have hE := int_log_dec_div_sub
  have e : (∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) =
      (4/5) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (t + 1) / t) +
        ((-((2*log (3/2) + log (3056/625))/5)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), (1:ℝ)/t) +
          (((-((1:ℝ)/5))) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / t) +
            ((1/5) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t))))) := by
    simp only [intervalIntegral.integral_add hB (hC1.add (hD.add hE)),
      intervalIntegral.integral_add hC1 (hD.add hE),
      intervalIntegral.integral_add hD hE,
      intervalIntegral.integral_const_mul]
    try ring
  rw [e]
  have hsub : (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t)) =
      ∫ u in (2:ℝ)..(63/25:ℝ), log (u - 1)/u := by
    have h1 : (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t)) =
        ∫ t in (8/5:ℝ)..(53/25:ℝ), (fun u : ℝ => log (u - 1)/u) ((103/25:ℝ) - t) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      show log (78/25 - t) / ((103/25:ℝ) - t) = log (((103/25:ℝ) - t) - 1) / ((103/25:ℝ) - t)
      rw [show ((103/25:ℝ) - t) - 1 = 78/25 - t by ring]
    rw [h1, intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => log (u - 1)/u) (d := (103/25:ℝ))]
    norm_num
  rw [hsub]
  have h2 : (∫ t in (8/5:ℝ)..(53/25:ℝ), (1:ℝ)/t) = log (53/40) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    norm_num
  rw [h2]
  have h1 := iI1
  have h3 := iI3
  have h4 := iI4
  have h2u : log (53/40 : ℝ) ≤ ((2814124594381855313/10000000000000000000 : ℝ) : ℝ) := lgx59b05e09.2
  have hcl : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5) : ℝ) ≤ (-((2*log (3/2) + log (3056/625))/5)) := by
    linarith [lgx33eed911.2, lgxf0b830ac.2]
  have hc2 : (-((2*log (3/2) + log (3056/625))/5) : ℝ) ≤ 0 := by
    linarith [lgx33eed911.1, lgxf0b830ac.1]
  have hmul : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
      (-((2*log (3/2) + log (3056/625))/5)) * log (53/40 : ℝ) := by
    have hA1 : (-((2*log (3/2) + log (3056/625))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
        (-((2*log (3/2) + log (3056/625))/5)) * log (53/40 : ℝ) :=
      mul_le_mul_of_nonpos_left h2u hc2
    have hA2 : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
        (-((2*log (3/2) + log (3056/625))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcl (by norm_num : (0:ℝ) ≤ ((2814124594381855313/10000000000000000000 : ℝ)))
    linarith
  have hD' : (-((1:ℝ)/5)) * ((3287375271475468149/50000000000000000000 : ℝ)) ≤ ((-((1:ℝ)/5))) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / t) :=
    mul_le_mul_of_nonpos_left h3 (by norm_num : (-((1:ℝ)/5)) ≤ 0)
  have hE' : (1/5) * ((4989392499258575117/100000000000000000000 : ℝ)) ≤ (1/5) * (∫ u in (2:ℝ)..(63/25:ℝ), log (u - 1)/u) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 1/5)
  have hnum : ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) ≤ (4/5) * ((1838270997538449701/6250000000000000000 : ℝ)) + ((-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) +
      ((-((1:ℝ)/5)) * ((3287375271475468149/50000000000000000000 : ℝ)) + (1/5) * ((4989392499258575117/100000000000000000000 : ℝ)))) := by norm_num
  nlinarith [h1, hmul, hD', hE', hnum]

set_option maxHeartbeats 4000000 in
/-- The second piece's non-`sigma0` integral from below (margin 1e-12). -/
private theorem p2 : ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t))) := by
  have hB : IntervalIntegrable (fun t : ℝ => log (t + 1) / t) volume (53/25:ℝ) (11/5) := by
    have h := log_succ_div_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((log (536328/15625))/5)) * (1/t)) volume (53/25:ℝ) (11/5) := by
    have h := (inv_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)).const_mul (-((log (536328/15625))/5))
    convert h using 1
    try ext t
    try ring
  have e : (∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) =
      (∫ t in (53/25:ℝ)..(11/5:ℝ), log (t + 1) / t) +
        ((-((log (536328/15625))/5)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), (1:ℝ)/t)) := by
    simp only [intervalIntegral.integral_add hB hC1, intervalIntegral.integral_const_mul]
    try ring
  rw [e]
  have h2 : (∫ t in (53/25:ℝ)..(11/5:ℝ), (1:ℝ)/t) = log (55/53) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    norm_num
  rw [h2]
  have h1 := iI6
  have h2u : log (55/53 : ℝ) ≤ ((926031792008727113/25000000000000000000 : ℝ) : ℝ) := lgx0674e18e.2
  have hP : log ((536328/15625):ℝ) = 5 * log 2 + log ((536328/500000):ℝ) := by
    rw [show ((536328/15625):ℝ) = 32 * ((536328/500000):ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    push_cast
    ring
  have hcl : (-(((44198421482346617047/12500000000000000000 : ℝ))/5) : ℝ) ≤ (-((log (536328/15625))/5)) := by
    rw [hP]
    linarith [lgxca9a4b7a.2, lgx171b6d42.2]
  have hc2 : (-((log (536328/15625))/5) : ℝ) ≤ 0 := by
    rw [hP]
    linarith [lgxca9a4b7a.1, lgx171b6d42.1]
  have hmul : (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
      (-((log (536328/15625))/5)) * log (55/53 : ℝ) := by
    have hA1 : (-((log (536328/15625))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
        (-((log (536328/15625))/5)) * log (55/53 : ℝ) :=
      mul_le_mul_of_nonpos_left h2u hc2
    have hA2 : (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
        (-((log (536328/15625))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcl (by norm_num : (0:ℝ) ≤ ((926031792008727113/25000000000000000000 : ℝ)))
    linarith
  have hnum : ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) ≤ ((2130738353664707391/50000000000000000000 : ℝ)) + (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) := by norm_num
  nlinarith [h1, hmul, hnum]
set_option maxHeartbeats 2000000 in
/-- The certified `sigma0` quadrature over `[8/5, 11/5]`, from the public
`r5_I_sigma_right` of `…entry_5_0_p2_right`. -/
private theorem hsig : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t) := by
  have h := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right.r5_I_sigma_right
  have he : (∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) =
      (2/5) * ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (2*t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    field_simp
    try ring
  rw [he]
  have h2 : (2/5) * (909201015164161089/100000000000000000000 : ℝ) ≤
      (2/5) * ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (2*t) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hnum : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ (2/5) * (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  linarith



set_option maxHeartbeats 4000000 in
theorem leaf_right :
    (62964746421/500000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 3 t := by
  have hX : ∀ t : ℝ, tableKernel 3 t =
      Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t := by
    intro t
    simp only [Wu04Table.tableKernel]
    norm_num
  simp only [hX]
  -- integrability of the kernel and of its two pieces
  have hm : IntervalIntegrable
      (fun t : ℝ => Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
      volume (8/5:ℝ) (11/5) := by
    have h := leaf_integrable
    have h2 : IntervalIntegrable (fun t : ℝ => tableKernel 3 t) volume (8/5:ℝ) (11/5) :=
      h.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.mem_uIcc]; norm_num : (8/5:ℝ) ∈ Set.uIcc (1:ℝ) (11/5))
        (by rw [Set.mem_uIcc]; norm_num : (11/5:ℝ) ∈ Set.uIcc (1:ℝ) (11/5)))
    exact h2.congr_uIoo (fun t _ => hX t)
  have hIa := hm.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (by rw [Set.mem_uIcc]; norm_num : (53/25:ℝ) ∈ Set.uIcc (8/5:ℝ) (11/5)))
  have hIb := hm.mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.mem_uIcc]; norm_num : (53/25:ℝ) ∈ Set.uIcc (8/5:ℝ) (11/5))
    Set.right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIa hIb
  rw [← hsplit]
  -- the sigma0 pieces
  have hS0a := sigma0_div_five_int (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hS0b := sigma0_div_five_int (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (∫ t in (8/5:ℝ)..(53/25:ℝ),
        Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t) =
      log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        (∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) := by
    simp only [intervalIntegral.integral_congr_uIoo hs1,
      intervalIntegral.integral_add (hS0a.const_mul _) int_G1,
      intervalIntegral.integral_const_mul]
  have e2 : (∫ t in (53/25:ℝ)..(11/5:ℝ),
        Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t) =
      log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        (∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) := by
    simp only [intervalIntegral.integral_congr_uIoo hs2,
      intervalIntegral.integral_add (hS0b.const_mul _) int_G2,
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hS0add := intervalIntegral.integral_add_adjacent_intervals hS0a hS0b
  have hc0 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) ≤ log (1024/(536328/15625:ℝ)) := by
    rw [show log (1024/(536328/15625:ℝ)) = 5 * log 2 + log (62500/67041) from by
      rw [show (1024/(536328/15625:ℝ)) = 32 * (62500/67041) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
      push_cast
      ring]
    linarith [lgxca9a4b7a.1, lgx0941c354.1]
  have hc0nn : (0:ℝ) ≤ log (1024/(536328/15625:ℝ)) :=
    le_trans (by norm_num : (0:ℝ) ≤ ((339559808701172373039/100000000000000000000 : ℝ) : ℝ)) hc0
  have hSIG : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
      (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
    linarith [hS0add, hsig]
  have hmul : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤
      log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
    have h1 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤
        ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) :=
      mul_le_mul_of_nonneg_left hSIG (by norm_num)
    have h2 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) ≤
        log (1024/(536328/15625:ℝ)) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) :=
      mul_le_mul_of_nonneg_right hc0 (by
        have h3 := hSIG
        linarith [hSIG, show (0:ℝ) < ((909201015164161089/250000000000000000000 : ℝ) : ℝ) by norm_num])
    have h3 : log (1024/(536328/15625:ℝ)) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) =
        log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
      ring
    linarith [h1, h2, h3]
  have hnum : (62964746421/500000000000 : ℝ) ≤ ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) + ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) + ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) := by norm_num
  linarith [hmul, p1, p2, hnum]


/-- `Burst9Matrix.entry_3_0` from the three leaves: additivity of the integral at `8/5`. -/
theorem entry_3_0_of_leaves : (candidateMatrixQ 3 0 : ℝ) ≤ integralMatrix 3 0 := by
  have hc : (candidateMatrixQ 3 0 : ℝ) = (1549103/10000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 3 0 = ∫ t in (1 : ℝ)..(11/5 : ℝ), tableKernel 3 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 3) volume (1 : ℝ) (8/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 3) volume (8/5 : ℝ) (11/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (1549103/10000000 : ℝ) ≤ (28980807159/1000000000000 : ℝ) + (62964746421/500000000000 : ℝ) := by norm_num
  linarith



end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_3_0
