import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability

/-!
# Feed 1122 split of `Burst9Matrix.entry_2_2`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `254743/10^7` be a lower bound for
`a_{3,3} = ∫ tableKernel 2` over the grid panel `[23/10, 12/5]`. The split cuts the panel at
its midpoint `47/20` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.025474335265, margin 3.526e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_2

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Integral LeanLab.ChenDoubleSieve.Wu04Functional
open scoped Topology



/-! ### Toolkit

The lemmas below are verbatim copies of the shared quadrature toolkit
`LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit` (itself a copy of the toolkit of
`Burst9MatrixCol0`), with `private` and a new namespace, because this file may add no import whose
closure has a `sorry`.  The proofs are unchanged. -/

/-- `∫ 1/x dx = log (b/a)` on a positive interval, from the fundamental theorem of calculus. -/
private theorem integral_one_div_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1 : ℝ) / x) = log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ Real.log x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.differentiableAt_log (ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hint : IntervalIntegrable (deriv Real.log) volume a b := by
    have hd : deriv Real.log = fun x : ℝ => x⁻¹ := funext fun x => Real.deriv_log x
    rw [hd]
    exact hcont.intervalIntegrable
  calc (∫ x in a..b, (1 : ℝ) / x) = ∫ x in a..b, deriv Real.log x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [Real.deriv_log, one_div]
    _ = Real.log b - Real.log a := intervalIntegral.integral_deriv_eq_sub hderiv hint
    _ = log (b / a) := by rw [log_div (ne_of_gt hb) (ne_of_gt ha)]

/-- `sigma 3 (t+2) (t+1)`, with the constant `t+1` of the integrand taken out of the integral. -/
private theorem sigma_diagonal_eq {t : ℝ} (ht : 1 < t) :
    Wu04Integral.sigma 3 (t + 2) (t + 1) =
      log (t + 1) * log ((t + 2) / 3) -
        ∫ u in (3 : ℝ)..(t + 2), log (u - 1) / u := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have hb : (3 : ℝ) ≤ t + 2 := by linarith
  have hpos : ∀ u ∈ uIcc (3 : ℝ) (t + 2), (0 : ℝ) < u := by
    intro u hu
    rw [uIcc_of_le hb] at hu
    linarith [hu.1]
  have hu1 : ∀ u ∈ uIcc (3 : ℝ) (t + 2), (0 : ℝ) < u - 1 := by
    intro u hu
    rw [uIcc_of_le hb] at hu
    linarith [hu.1]
  have hc1 : ContinuousOn (fun u : ℝ => log (t + 1) * (1 / u)) (uIcc (3 : ℝ) (t + 2)) :=
    (continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (hpos u hu))).const_mul _
  have hc2 : ContinuousOn (fun u : ℝ => log (u - 1) / u) (uIcc (3 : ℝ) (t + 2)) :=
    (continuousOn_id.sub continuousOn_const).log (fun u hu => ne_of_gt (hu1 u hu)) |>.div
      continuousOn_id (fun u hu => ne_of_gt (hpos u hu))
  have hcongr : ∀ u ∈ uIcc (3 : ℝ) (t + 2),
      log ((t + 1) / (u - 1)) / u = log (t + 1) * (1 / u) - log (u - 1) / u := by
    intro u hu
    rw [log_div (ne_of_gt ht1) (ne_of_gt (hu1 u hu)), sub_div]
    ring
  unfold Wu04Integral.sigma
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_sub
    (f := fun u : ℝ => log (t + 1) * (1 / u)) (g := fun u : ℝ => log (u - 1) / u)
    hc1.intervalIntegrable hc2.intervalIntegrable]
  rw [intervalIntegral.integral_const_mul, integral_one_div_exp (by norm_num) hb]

/-- Derivative of `t ↦ sigma 3 (t+2) (t+1)`. -/
private theorem hasDerivAt_sigma_diagonal {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => Wu04Integral.sigma 3 (s + 2) (s + 1))
      (log ((t + 2) / 3) / (t + 1)) t := by
  have ht2 : (0 : ℝ) < t + 2 := by linarith
  have hcontOn : ContinuousOn (fun u : ℝ => log (u - 1) / u) (Ioi (1 : ℝ)) := by
    have h1 : ContinuousOn (fun u : ℝ => u - 1) (Ioi (1 : ℝ)) :=
      continuousOn_id.sub continuousOn_const
    have h2 : ContinuousOn (fun u : ℝ => log (u - 1)) (Ioi (1 : ℝ)) :=
      h1.log (fun u hu => by
        have hu' : (1 : ℝ) < u := hu
        exact ne_of_gt (by linarith : (0 : ℝ) < u - 1))
    exact h2.div continuousOn_id (fun u hu => by
      have hu' : (1 : ℝ) < u := hu
      exact ne_of_gt (by linarith : (0 : ℝ) < u))
  have hmem : t + 2 ∈ Ioi (1 : ℝ) := by
    show (1 : ℝ) < t + 2
    linarith
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => log (u - 1) / u) (𝓝 (t + 2)) :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioi (t + 2) hmem
  have hcont : ContinuousAt (fun u : ℝ => log (u - 1) / u) (t + 2) :=
    hcontOn.continuousAt (isOpen_Ioi.mem_nhds hmem)
  have hint : IntervalIntegrable (fun u : ℝ => log (u - 1) / u) volume 3 (t + 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : (3 : ℝ) ≤ t + 2)]
    have h1 : ContinuousOn (fun u : ℝ => u - 1) (Icc (3 : ℝ) (t + 2)) :=
      continuousOn_id.sub continuousOn_const
    have h2 : ContinuousOn (fun u : ℝ => log (u - 1)) (Icc (3 : ℝ) (t + 2)) :=
      h1.log (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u - 1))
    exact h2.div continuousOn_id (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
  have hFTC : HasDerivAt (fun s : ℝ => ∫ u in (3 : ℝ)..s, log (u - 1) / u)
      (log (t + 1) / (t + 2)) (t + 2) := by
    have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
    have hb : ((t + 2) - 1) = t + 1 := by ring
    simpa only [hb] using h
  have hB : HasDerivAt (fun s : ℝ => ∫ u in (3 : ℝ)..(s + 2), log (u - 1) / u)
      (log (t + 1) / (t + 2)) t := by
    have h := hFTC.comp t ((hasDerivAt_id t).add_const 2)
    simpa [Function.comp_def] using h
  have hA : HasDerivAt (fun s : ℝ => log (s + 1) * log ((s + 2) / 3))
      (1 / (t + 1) * log ((t + 2) / 3) + log (t + 1) * ((1 / 3) / ((t + 2) / 3))) t := by
    have h1 : HasDerivAt (fun s : ℝ => log (s + 1)) (1 / (t + 1)) t := by
      have h := ((hasDerivAt_id (x := t)).add_const 1).log (by show t + 1 ≠ 0; linarith)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun s : ℝ => log ((s + 2) / 3)) ((1 / 3) / ((t + 2) / 3)) t := by
      have hid : HasDerivAt (fun s : ℝ => (s + 2) / 3) (1 / 3) t := by
        have h := ((hasDerivAt_id (x := t)).add_const 2).div_const 3
        simpa using h
      have h := hid.log (by positivity : ((t + 2) / 3) ≠ 0)
      simpa [Function.comp_def] using h
    exact h1.mul h2
  have hfun : (fun s : ℝ => Wu04Integral.sigma 3 (s + 2) (s + 1))
      =ᶠ[𝓝 t] (fun s : ℝ => log (s + 1) * log ((s + 2) / 3) -
        ∫ u in (3 : ℝ)..(s + 2), log (u - 1) / u) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact sigma_diagonal_eq hs
  have hmain : HasDerivAt (fun s : ℝ => log (s + 1) * log ((s + 2) / 3) -
      ∫ u in (3 : ℝ)..(s + 2), log (u - 1) / u)
      (1 / (t + 1) * log ((t + 2) / 3) + log (t + 1) * ((1 / 3) / ((t + 2) / 3))
        - log (t + 1) / (t + 2)) t := hA.sub hB
  have hval : 1 / (t + 1) * log ((t + 2) / 3) + log (t + 1) * ((1 / 3) / ((t + 2) / 3))
      - log (t + 1) / (t + 2) = log ((t + 2) / 3) / (t + 1) := by
    have h3 : (1 / 3 : ℝ) / ((t + 2) / 3) = 1 / (t + 2) := by
      field_simp
    rw [h3]
    have h1' : (t + 1) ≠ 0 := by linarith
    have h2' : (t + 2) ≠ 0 := by linarith
    field_simp
    ring
  simpa only [hval] using hmain.congr_of_eventuallyEq hfun

/-- `σ₀` has the explicit derivative `log((t+2)/3) / ((t+1)(1-σ(3,5,4)))` on `(1,∞)`. -/
private theorem sigma0_hasDerivAt {t : ℝ} (ht : 1 < t) (_hD : 0 < 1 - Wu04Integral.sigma 3 5 4) :
    HasDerivAt Wu04Integral.sigma0
      ((log ((t + 2) / 3) / (t + 1)) / (1 - Wu04Integral.sigma 3 5 4)) t := by
  have h := (hasDerivAt_sigma_diagonal ht).div_const (1 - Wu04Integral.sigma 3 5 4)
  exact h

/-- Exact value of `∫ (c-t)^m / t`: expand the binomial and divide by `t`. -/
private theorem integral_sub_pow_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    (∫ t in a..b, (c - t) ^ m / t) =
      c ^ m * log (b / a) + ∑ j ∈ Finset.range m,
        (-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) *
          ((b ^ (m - j) - a ^ (m - j)) / ((m : ℝ) - j)) := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpt : ∀ t ∈ uIcc a b, (c - t) ^ m / t =
      c ^ m * (1 / t) + ∑ j ∈ Finset.range m,
        ((-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) * t ^ (m - 1 - j)) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    rw [sub_pow c t m, Finset.sum_range_succ]
    have hlast : (-1) ^ (m + m) * c ^ m * t ^ (m - m) * (m.choose m : ℝ) = c ^ m := by
      simp
    rw [hlast, add_div]
    have : (∑ j ∈ Finset.range m, (-1) ^ (j + m) * c ^ j * t ^ (m - j) * (m.choose j : ℝ)) / t =
        ∑ j ∈ Finset.range m, ((-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) * t ^ (m - 1 - j)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have h1 : m - 1 - j + 1 = m - j := by omega
      rw [← h1, pow_succ]
      field_simp
    rw [this]
    field_simp
    ring
  calc (∫ t in a..b, (c - t) ^ m / t)
      = ∫ t in a..b, (c ^ m * (1 / t) + ∑ j ∈ Finset.range m,
          ((-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) * t ^ (m - 1 - j))) :=
        intervalIntegral.integral_congr hpt
    _ = (∫ t in a..b, c ^ m * (1 / t)) +
          ∫ t in a..b, ∑ j ∈ Finset.range m,
            ((-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) * t ^ (m - 1 - j)) := by
        rw [intervalIntegral.integral_add]
        · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
            (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hmem t ht)))))
        · refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_finsetSum _ (fun j hj => ?_)
          exact (continuousOn_const.mul (continuousOn_id.pow _))
    _ = c ^ m * log (b / a) + ∑ j ∈ Finset.range m,
        ((-1) ^ (j + m) * c ^ j * (m.choose j : ℝ) *
          ((b ^ (m - j) - a ^ (m - j)) / ((m : ℝ) - j))) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab,
          intervalIntegral.integral_finsetSum]
        · congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [intervalIntegral.integral_const_mul, integral_pow]
          have hj' : j < m := Finset.mem_range.mp hj
          have hsub : m - 1 - j + 1 = m - j := by omega
          have hcast : ((m - 1 - j : ℕ) : ℝ) + 1 = (m : ℝ) - j := by
            have hle : j + 1 ≤ m := by omega
            have h1 : m - 1 - j = m - (j + 1) := by omega
            rw [h1, Nat.cast_sub hle]
            push_cast
            ring
          rw [hsub, hcast]
        · intro j hj
          exact ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_id.pow _))

/-- Exact value of `∫ log v · v^j` on a positive interval. -/
private theorem integral_log_mul_pow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    (∫ v in a..b, log v * v ^ j) =
      b ^ (j + 1) * (log b / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1) ^ 2) -
        a ^ (j + 1) * (log a / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1) ^ 2) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun v : ℝ => v ^ (j + 1) * (log v / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1) ^ 2))
      (log x * x ^ j) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
    have hp : HasDerivAt (fun v : ℝ => v ^ (j + 1)) (((j : ℝ) + 1) * x ^ j) x := by
      simpa using hasDerivAt_pow (j + 1) x
    have hq : HasDerivAt (fun v : ℝ => log v / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1) ^ 2)
        (1 / x / ((j : ℝ) + 1)) x := by
      have hl : HasDerivAt (fun v : ℝ => log v) (1 / x) x := by
        simpa using Real.hasDerivAt_log (ne_of_gt hx0)
      exact (hl.div_const ((j : ℝ) + 1)).sub_const _
    have hmul := hp.mul hq
    refine hmul.congr_deriv ?_
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring
  have hint : IntervalIntegrable (fun v : ℝ => log v * v ^ j) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hsub : uIcc a b ⊆ {0}ᶜ := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact (Real.continuousOn_log.mono hsub).mul (continuousOn_id.pow j)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Pointwise lower bound for `log (t+1)` from the logarithm's power series. -/
private theorem log_succ_lower_pointwise {a b c r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c + 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxr : ∀ t ∈ uIcc a b, |(c - t) / (c + 1)| ≤ r) (n : ℕ) :
    ∀ t ∈ uIcc a b, log (c + 1) -
      (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) -
      r ^ (n + 1) / (1 - r) ≤ log (t + 1) := by
  intro t ht
  have hxr' : |(c - t) / (c + 1)| ≤ r := hxr t ht
  have hx1 : |(c - t) / (c + 1)| < 1 := lt_of_le_of_lt hxr' hr1
  have hS := Real.abs_log_sub_add_sum_range_le hx1 n
  have hbound : |(c - t) / (c + 1)| ^ (n + 1) / (1 - |(c - t) / (c + 1)|) ≤
      r ^ (n + 1) / (1 - r) := by
    refine div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (abs_nonneg _) hxr' _) (by linarith) (by linarith)
  have harg : 1 - (c - t) / (c + 1) = (t + 1) / (c + 1) := by
    field_simp
    ring
  have ht1 : (0 : ℝ) < t + 1 := by
    rw [uIcc_of_le hab] at ht
    linarith [ht.1]
  have hlog1mx : log (1 - (c - t) / (c + 1)) = log (t + 1) - log (c + 1) := by
    rw [harg, log_div (ne_of_gt ht1) (ne_of_gt hc)]
  have := (abs_le.mp (le_trans hS hbound)).1
  linarith [hlog1mx]

/-- The integral of the series lower bound, in closed form. -/
private theorem integral_log_series_lower {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ)
    (E : ℝ) :
    (∫ t in a..b, (log (c + 1) -
        (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) - E) / t) =
      (log (c + 1) * log (b / a) - E * log (b / a)) -
        ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
          (c ^ (i + 1) * log (b / a) + ∑ j ∈ Finset.range (i + 1),
            (-1) ^ (j + (i + 1)) * c ^ j * ((i + 1).choose j : ℝ) *
              ((b ^ (i + 1 - j) - a ^ (i + 1 - j)) / (((i : ℝ) + 1) - j))) := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (hmem t ht)))
  have hterm : ∀ i ∈ Finset.range n, IntervalIntegrable
      (fun t : ℝ => (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
        ((c - t) ^ (i + 1) / t)) volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    have hbase : ContinuousOn (fun t : ℝ => c - t) (uIcc a b) :=
      continuousOn_const.sub continuousOn_id
    exact (hbase.pow (i + 1)).div continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
  have hsum_eq : ∀ t ∈ uIcc a b,
      (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) / t =
      ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
        ((c - t) ^ (i + 1) / t) := by
    intro t _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_pow]
    field_simp
  have hcongr : ∀ t ∈ uIcc a b, (log (c + 1) -
      (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) - E) / t =
      (log (c + 1) * (1 / t) - E * (1 / t)) -
        ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
          ((c - t) ^ (i + 1) / t) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    rw [sub_div, sub_div, hsum_eq t ht]
    field_simp
    ring
  have hA : IntervalIntegrable (fun t : ℝ => log (c + 1) * (1 / t)) volume a b :=
    hinv.const_mul _
  have hE : IntervalIntegrable (fun t : ℝ => E * (1 / t)) volume a b := hinv.const_mul _
  have hS : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range n,
      (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) * ((c - t) ^ (i + 1) / t)) volume a b := by
    have h := IntervalIntegrable.sum (Finset.range n) hterm
    convert h using 1
    ext t
    simp
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_sub (hA.sub hE) hS]
  rw [intervalIntegral.integral_sub hA hE]
  rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]
  have hsum : (∑ i ∈ Finset.range n, (∫ x in a..b,
      (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) * ((c - x) ^ (i + 1) / x))) =
      ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
        (c ^ (i + 1) * log (b / a) + ∑ j ∈ Finset.range (i + 1),
          (-1) ^ (j + (i + 1)) * c ^ j * ((i + 1).choose j : ℝ) *
            ((b ^ (i + 1 - j) - a ^ (i + 1 - j)) / (((i : ℝ) + 1) - j))) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_sub_pow_div ha hab (i + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [intervalIntegral.integral_finsetSum hterm, hsum,
    intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]

/-- Lower bound for `∫ log (t+1)/t` from the logarithm series, with all error terms. -/
private theorem log_succ_integral_lower {a b c r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c + 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxr : ∀ t ∈ uIcc a b, |(c - t) / (c + 1)| ≤ r) (n : ℕ) :
    (log (c + 1) * log (b / a) - (r ^ (n + 1) / (1 - r)) * log (b / a)) -
      ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) * (1 / (c + 1) ^ (i + 1))) *
        (c ^ (i + 1) * log (b / a) + ∑ j ∈ Finset.range (i + 1),
          (-1) ^ (j + (i + 1)) * c ^ j * ((i + 1).choose j : ℝ) *
            ((b ^ (i + 1 - j) - a ^ (i + 1 - j)) / (((i : ℝ) + 1) - j)))
      ≤ ∫ t in a..b, log (t + 1) / t := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpt := log_succ_lower_pointwise ha hab hc hr0 hr1 hxr n
  have hdiv : ∀ t ∈ Icc a b, (log (c + 1) -
      (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) -
      r ^ (n + 1) / (1 - r)) / t ≤ log (t + 1) / t := by
    intro t ht
    have htu : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ht
    exact div_le_div_of_nonneg_right (hpt t htu) (hmem t htu).le
  have hcont1 : ContinuousOn (fun t : ℝ => (log (c + 1) -
      (∑ i ∈ Finset.range n, ((c - t) / (c + 1)) ^ (i + 1) / ((i : ℝ) + 1)) -
      r ^ (n + 1) / (1 - r)) / t) (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
    refine (continuousOn_const.sub ?_).sub continuousOn_const
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    exact (((continuousOn_const.sub continuousOn_id).div_const (c + 1)).pow (i + 1)).div_const
      ((i : ℝ) + 1)
  have hcont2 : ContinuousOn (fun t : ℝ => log (t + 1) / t) (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
    have h1 : ContinuousOn (fun t : ℝ => t + 1) (uIcc a b) :=
      continuousOn_id.add continuousOn_const
    exact Real.continuousOn_log.comp h1 (fun t ht => by
      have := hmem t ht
      exact ne_of_gt (by linarith : (0:ℝ) < t + 1))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    hcont1.intervalIntegrable hcont2.intervalIntegrable hdiv
  rw [← integral_log_series_lower ha hab n (r ^ (n + 1) / (1 - r))]
  exact hmono

/-- Exact geometric remainder for `1/(M+s)`. -/
private theorem inv_series_exact {M s : ℝ} (hM : 0 < M) (hM1 : M + s ≠ 0) (n : ℕ) :
    1 / (M + s) - ∑ k ∈ Finset.range n, (-1) ^ k * s ^ k / M ^ (k + 1) =
      (-1) ^ n * s ^ n / (M ^ n * (M + s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hMne : M ≠ 0 := ne_of_gt hM
    have hMn : M ^ n ≠ 0 := pow_ne_zero n hMne
    field_simp
    ring

/-- Remainder bound for the geometric expansion of `1/(M+s)`. -/
private theorem inv_series_remainder {M s : ℝ} (hM : 0 < M) (hs : |s| < M) (n : ℕ) :
    |1 / (M + s) - ∑ k ∈ Finset.range n, (-1) ^ k * s ^ k / M ^ (k + 1)| ≤
      |s| ^ n / (M ^ n * (M - |s|)) := by
  have hMs : 0 < M + s := by
    have := neg_abs_le s
    linarith
  rw [inv_series_exact hM (ne_of_gt hMs) n]
  have hM0 : (0 : ℝ) < M ^ n := pow_pos hM n
  have hpos : 0 < M ^ n * (M - |s|) := mul_pos hM0 (by linarith)
  have hMn0 : (0 : ℝ) < M ^ n := hM0
  have hkey : M - |s| ≤ |M + s| := by
    have h1 : M + s ≤ |M + s| := le_abs_self _
    have h2 : -|s| ≤ s := neg_abs_le s
    linarith
  have hstep : |(-1) ^ n * s ^ n / (M ^ n * (M + s))| = |s| ^ n / (M ^ n * |M + s|) := by
    rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, abs_mul, abs_of_pos hMn0]
    simp only [one_pow, one_mul]
  rw [hstep]
  exact div_le_div_of_nonneg_left (by positivity) hpos (mul_le_mul_of_nonneg_left hkey hMn0.le)

/-- `∫ log v * (v-m)^k` in closed form. -/
private theorem integral_log_mul_sub_pow {a b m : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (∫ v in a..b, log v * (v - m) ^ k) =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * (-m) ^ (k - i)) *
        (b ^ (i + 1) * (log b / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 1) ^ 2) -
          a ^ (i + 1) * (log a / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 1) ^ 2)) := by
  have hmem : ∀ v ∈ uIcc a b, (0 : ℝ) < v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    exact lt_of_lt_of_le (by linarith) hv.1
  have hterm : ∀ i ∈ Finset.range (k + 1), IntervalIntegrable
      (fun v : ℝ => ((k.choose i : ℝ) * (-m) ^ (k - i)) * (log v * v ^ i)) volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    have hsub : uIcc a b ⊆ {0}ᶜ := by
      intro v hv
      exact ne_of_gt (hmem v hv)
    exact (Real.continuousOn_log.mono hsub).mul (continuousOn_id.pow i)
  have hpt : ∀ v ∈ uIcc a b, log v * (v - m) ^ k =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * (-m) ^ (k - i)) * (log v * v ^ i) := by
    intro v _
    rw [sub_pow v m k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    have hpar : (-1 : ℝ) ^ (i + k) = (-1) ^ (k - i) := by
      rw [show i + k = 2 * i + (k - i) by omega, pow_add, pow_mul]
      norm_num
    rw [hpar]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum hterm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_log_mul_pow (by linarith) hab i]


/-- `sigma a b c` in terms of a `log v / (v+1)` integral over `[a-1, b-1]`. -/
private theorem sigma_eq_log_sub {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    Wu04Integral.sigma a b c =
      log c * log (b / a) - ∫ v in (a - 1)..(b - 1), log v / (v + 1) := by
  have hmem : ∀ t ∈ uIcc a b, (1 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    linarith [ht.1]
  have hpt : ∀ t ∈ uIcc a b, log (c / (t - 1)) / t = log c * (1 / t) - log (t - 1) / t := by
    intro t ht
    have ht1 : 0 < t - 1 := by linarith [hmem t ht]
    rw [log_div (ne_of_gt hc) (ne_of_gt ht1), sub_div]
    ring
  have hsub : (∫ v in (a - 1)..(b - 1), log v / (v + 1)) = ∫ t in a..b, log (t - 1) / t := by
    have h := intervalIntegral.integral_comp_add_right (a := a - 1) (b := b - 1)
      (f := fun u : ℝ => log (u - 1) / u) 1
    simpa only [sub_add_cancel, add_sub_cancel_right] using h
  have hcont1 : ContinuousOn (fun t : ℝ => log c * (1 / t)) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (by linarith [hmem t ht])))
  have hcont2 : ContinuousOn (fun t : ℝ => log (t - 1) / t) (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (by linarith [hmem t ht]))
    have h2 : ContinuousOn (fun t : ℝ => t - 1) (uIcc a b) :=
      continuousOn_id.sub continuousOn_const
    exact Real.continuousOn_log.comp h2 (fun t ht => ne_of_gt (by linarith [hmem t ht]))
  unfold Wu04Integral.sigma
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
    intervalIntegral.integral_const_mul, integral_one_div_exp (by linarith) hab, ← hsub]

/-- Two-sided bounds for `∫ log v/(v+1)` over `[a-1,b-1]` from the geometric expansion. -/
private theorem integral_log_div_one_add_bounds {a b m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hm : m = (a + b) / 2 - 1) (n : ℕ) :
    (∫ v in (a - 1)..(b - 1), log v / (v + 1)) ≤
      (∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
        (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k)) +
      (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * (∫ v in (a - 1)..(b - 1), log v) ∧
    (∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
        (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k)) -
      (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * (∫ v in (a - 1)..(b - 1), log v)
      ≤ (∫ v in (a - 1)..(b - 1), log v / (v + 1)) := by
  have hab' : a - 1 ≤ b - 1 := by linarith
  have hM0 : (0 : ℝ) < m + 1 := by
    rw [hm]; linarith
  have hrM : (b - a) / 2 < m + 1 := by
    rw [hm]; linarith
  have hMrho : m + 1 - (b - a) / 2 = a := by
    rw [hm]; ring
  have hmem : ∀ v ∈ Icc (a - 1) (b - 1), (0 : ℝ) < v := by
    intro v hv
    linarith [hv.1]
  have hdist : ∀ v ∈ Icc (a - 1) (b - 1), |v - m| ≤ (b - a) / 2 := by
    intro v hv
    rw [abs_le]
    constructor <;> [linarith [hv.1, hm]; linarith [hv.2, hm]]
  have htail : ∀ v ∈ Icc (a - 1) (b - 1),
      |1 / (v + 1) - ∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)| ≤
        ((b - a) / 2) ^ n / ((m + 1) ^ n * a) := by
    intro v hv
    have hlt : |v - m| < m + 1 := lt_of_le_of_lt (hdist v hv) hrM
    have h := inv_series_remainder hM0 hlt n
    have hvs : (m + 1) + (v - m) = v + 1 := by ring
    rw [hvs] at h
    refine le_trans h ?_
    have hnum : |v - m| ^ n ≤ ((b - a) / 2) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (hdist v hv) n
    have hD1 : (0 : ℝ) < (m + 1) ^ n * (m + 1 - |v - m|) := by
      have h1 : 0 < m + 1 - |v - m| := by linarith [hdist v hv, hMrho, ha]
      exact mul_pos (pow_pos hM0 n) h1
    have hD2 : (0 : ℝ) < (m + 1) ^ n * a := mul_pos (pow_pos hM0 n) (by linarith)
    have hden : (m + 1) ^ n * a ≤ (m + 1) ^ n * (m + 1 - |v - m|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hdist v hv, hMrho]
    refine le_trans (div_le_div_of_nonneg_right hnum hD1.le) ?_
    exact div_le_div_of_nonneg_left (by positivity) hD2 hden
  have hlog : ∀ v ∈ Icc (a - 1) (b - 1), (0 : ℝ) ≤ log v := by
    intro v hv
    exact Real.log_nonneg (by linarith [hmem v hv, hv.1, ha])
  have hmemu : ∀ v ∈ uIcc (a - 1) (b - 1), (0 : ℝ) < v := by
    intro v hv
    rw [uIcc_of_le hab'] at hv
    exact hmem v hv
  have hsub : uIcc (a - 1) (b - 1) ⊆ {0}ᶜ := fun v hv => ne_of_gt (hmemu v hv)
  have hinvint : IntervalIntegrable (fun v : ℝ => log v / (v + 1)) volume (a - 1) (b - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).div (continuousOn_id.add continuousOn_const) ?_
    intro v hv
    have := hmemu v hv
    linarith
  have hlogint : IntervalIntegrable (fun v : ℝ => log v) volume (a - 1) (b - 1) :=
    ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono hsub)
  have hpart : ∀ k : ℕ, IntervalIntegrable
      (fun v : ℝ => log v * ((-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)))
      volume (a - 1) (b - 1) := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc (a - 1) (b - 1)) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact (continuousOn_const.mul hb).div_const ((m + 1) ^ (k + 1))
  have hlin : IntervalIntegrable
      (fun v : ℝ => log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)))
      volume (a - 1) (b - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc (a - 1) (b - 1)) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact (continuousOn_const.mul hb).div_const ((m + 1) ^ (k + 1))
  have key : ∀ v : ℝ,
      log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) =
      ∑ k ∈ Finset.range n, log v * ((-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) := by
    intro v
    rw [Finset.mul_sum]
  have key2 : ∀ (v : ℝ),
      log v * (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) =
      ((b - a) / 2) ^ n / ((m + 1) ^ n * a) * log v := by
    intro v; ring
  constructor
  · have hpt2 : ∀ v ∈ Icc (a - 1) (b - 1), log v / (v + 1) ≤
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
          (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * log v := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).2
      have h2 := hlog v hv
      have h3 : (1 : ℝ) / (v + 1) ≤
          (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
            ((b - a) / 2) ^ n / ((m + 1) ^ n * a) := by linarith
      calc log v / (v + 1) = log v * (1 / (v + 1)) := by ring
        _ ≤ log v * ((∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
              ((b - a) / 2) ^ n / ((m + 1) ^ n * a)) :=
            mul_le_mul_of_nonneg_left h3 h2
        _ = log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
              (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * log v := by ring
    have hmono := integral_mono_on hab' hinvint (hlin.add (hlogint.const_mul _)) hpt2
    rw [intervalIntegral.integral_add hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have e1 : (∫ v in (a - 1)..(b - 1),
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1))) =
        ∑ k ∈ Finset.range n, ((-1) ^ k / (m + 1) ^ (k + 1)) *
          (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k) := by
      rw [intervalIntegral.integral_congr (fun v _ => key v),
        intervalIntegral.integral_finsetSum (fun k _ => hpart k)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hcw : (∫ x in (a - 1)..(b - 1), log x * ((-1) ^ k * (x - m) ^ k / (m + 1) ^ (k + 1)))
          = ∫ x in (a - 1)..(b - 1),
              ((-1) ^ k / (m + 1) ^ (k + 1)) * (log x * (x - m) ^ k) :=
        intervalIntegral.integral_congr (fun x _ => by ring)
      rw [hcw, intervalIntegral.integral_const_mul]
    rw [e1] at hmono
    simpa using hmono
  · have hpt2 : ∀ v ∈ Icc (a - 1) (b - 1),
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
          (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * log v ≤ log v / (v + 1) := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).1
      have h2 := hlog v hv
      have h3 : (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
            ((b - a) / 2) ^ n / ((m + 1) ^ n * a) ≤ (1 : ℝ) / (v + 1) := by linarith
      calc log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
            (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * log v
          = log v * ((∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
              ((b - a) / 2) ^ n / ((m + 1) ^ n * a)) := by ring
        _ ≤ log v * (1 / (v + 1)) := mul_le_mul_of_nonneg_left h3 h2
        _ = log v / (v + 1) := by ring
    have hmono := integral_mono_on hab' (hlin.sub (hlogint.const_mul _)) hinvint hpt2
    rw [intervalIntegral.integral_sub hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have e1 : (∫ v in (a - 1)..(b - 1),
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1))) =
        ∑ k ∈ Finset.range n, ((-1) ^ k / (m + 1) ^ (k + 1)) *
          (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k) := by
      rw [intervalIntegral.integral_congr (fun v _ => key v),
        intervalIntegral.integral_finsetSum (fun k _ => hpart k)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hcw : (∫ x in (a - 1)..(b - 1), log x * ((-1) ^ k * (x - m) ^ k / (m + 1) ^ (k + 1)))
          = ∫ x in (a - 1)..(b - 1),
              ((-1) ^ k / (m + 1) ^ (k + 1)) * (log x * (x - m) ^ k) :=
        intervalIntegral.integral_congr (fun x _ => by ring)
      rw [hcw, intervalIntegral.integral_const_mul]
    rw [e1] at hmono
    simpa using hmono

/-- `sigma` lower bound: subtract the *upper* bound of the `log v/(v+1)` integral. -/
private theorem sigma_lower_bound {a b c m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hm : m = (a + b) / 2 - 1) (n : ℕ) :
    log c * log (b / a) -
      ((∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
          (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k)) +
        (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * (∫ v in (a - 1)..(b - 1), log v))
      ≤ Wu04Integral.sigma a b c := by
  have h := (integral_log_div_one_add_bounds ha hab hm n).1
  rw [sigma_eq_log_sub ha hab hc]
  linarith

/-- `sigma` upper bound: subtract the *lower* bound of the `log v/(v+1)` integral. -/
private theorem sigma_upper_bound {a b c m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hm : m = (a + b) / 2 - 1) (n : ℕ) :
    Wu04Integral.sigma a b c ≤
      log c * log (b / a) -
        ((∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
            (∫ v in (a - 1)..(b - 1), log v * (v - m) ^ k)) -
          (((b - a) / 2) ^ n / ((m + 1) ^ n * a)) * (∫ v in (a - 1)..(b - 1), log v)) := by
  have h := (integral_log_div_one_add_bounds ha hab hm n).2
  rw [sigma_eq_log_sub ha hab hc]
  linarith


/-- Two-sided rational enclosure of `log y` from the atanh series, with `x = (y-1)/(y+1)`. -/
private theorem log_enclosure {y x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy : y = (1 + x) / (1 - x)) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ log y ∧
      log y ≤ 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        2 * (x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := (abs_le.mp (Real.sum_range_sub_log_div_le hxabs n)).2
  rw [abs_of_nonneg hx0] at hhi
  have hlog : (1 / 2 : ℝ) * log ((1 + x) / (1 - x)) = 1 / 2 * log y := by rw [hy]
  constructor
  · linarith
  · linarith

private theorem log_2_2_bounds : (0.78845736036 : ℝ) ≤ log (11/5) ∧ log (11/5) ≤ (0.78845736037 : ℝ) := by
  have h := log_enclosure (y := 11/5) (x := (3/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 16
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

private theorem log_three_bounds : (1.09861228866 : ℝ) ≤ log 3 ∧ log 3 ≤ (1.09861228867 : ℝ) := by
  have h := log_enclosure (y := 3) (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 21
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

private theorem log_two_bounds : (0.69314718055 : ℝ) ≤ log 2 ∧ log 2 ≤ (0.69314718056 : ℝ) := by
  have h := log_enclosure (y := 2) (x := (1/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 14
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

private theorem log_four_bounds : (1.3862943611 : ℝ) ≤ log 4 ∧ log 4 ≤ (1.3862943615 : ℝ) := by
  have h := log_enclosure (y := 4) (x := (3/5 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 22
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

private theorem log_five_bounds : (1.6094379124 : ℝ) ≤ log 5 ∧ log 5 ≤ (1.6094379125 : ℝ) := by
  have h := log_enclosure (y := 5) (x := (2/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 30
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
/-- `sigma 3 5 4`, the normalising constant of `sigma0`, to `1e-8`. -/
private theorem sigma_3_5_4_bounds_exact :
    (0.171693415 : ℝ) ≤ Wu04Integral.sigma 3 5 4 ∧
      Wu04Integral.sigma 3 5 4 ≤ (0.171693425 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := 5) (c := 4) (m := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 14
  have hupp := sigma_upper_bound (a := 3) (b := 5) (c := 4) (m := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 14
  rw [log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)] at hlow hupp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow hupp
  simp only [show (3 : ℝ) - 1 = 2 by norm_num, show ((5 : ℝ) - 1) = 4 by norm_num] at hlow hupp
  simp only [integral_log_mul_sub_pow (a := 2) (b := 4) (m := 3) (by norm_num) (by norm_num),
    integral_log_mul_pow (a := 2) (b := 4) (by norm_num) (by norm_num)] at hlow hupp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow hupp
  norm_num [Nat.choose] at hlow hupp
  have hdiff_lo : (0.51082562373 : ℝ) ≤ log 5 - log 3 := by
    linarith [log_five_bounds.1, log_three_bounds.2]
  have hdiff_hi : log 5 - log 3 ≤ (0.51082562384 : ℝ) := by
    linarith [log_five_bounds.2, log_three_bounds.1]
  have hq : (0 : ℝ) ≤ log 4 := by linarith [log_four_bounds.1]
  have hp : (0 : ℝ) ≤ (0.51082562373 : ℝ) := by norm_num
  have hlo : (0.70815468168 : ℝ) ≤ log 4 * (log 5 - log 3) := by
    have hm := mul_le_mul log_four_bounds.1 hdiff_lo hp hq
    have hc : (0.70815468168 : ℝ) ≤ (1.3862943611 : ℝ) * (0.51082562373 : ℝ) := by norm_num
    linarith [hm, hc]
  have hhi : log 4 * (log 5 - log 3) ≤ (0.70815468204 : ℝ) := by
    have h0 : (0 : ℝ) ≤ log 5 - log 3 := by linarith [hdiff_lo]
    have hm := mul_le_mul log_four_bounds.2 hdiff_hi h0 (by norm_num)
    have hc : (1.3862943615 : ℝ) * (0.51082562384 : ℝ) ≤ (0.70815468204 : ℝ) := by norm_num
    linarith [hm, hc]
  constructor
  · linarith [hlow, hlo, log_four_bounds.1, log_four_bounds.2,
      log_two_bounds.1, log_two_bounds.2]
  · linarith [hupp, hhi, log_four_bounds.1, log_four_bounds.2,
      log_two_bounds.1, log_two_bounds.2]

/-- The derivative of `sigma0'` (i.e. `sigma0''`), in closed form. -/
private theorem hasDerivAt_sigma0' {t : ℝ} (ht : 1 < t) (hK : 0 < 1 - Wu04Integral.sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => (log ((s + 2) / 3) / (s + 1)) / (1 - Wu04Integral.sigma 3 5 4))
      (((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4)) t := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have ht2 : (0 : ℝ) < t + 2 := by linarith
  have hn : HasDerivAt (fun s : ℝ => log ((s + 2) / 3)) (1 / (t + 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s + 2) / 3) (1 / 3) t := by
      have h := ((hasDerivAt_id (x := t)).add_const 2).div_const 3
      simpa using h
    have h := h1.log (by positivity : ((t + 2) / 3) ≠ 0)
    have hval : (1 / 3) / ((t + 2) / 3) = 1 / (t + 2) := by
      field_simp
    rw [← hval]
    exact h
  have hd : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have hq := hn.div hd (ne_of_gt ht1)
  have hq' : HasDerivAt (fun s : ℝ => log ((s + 2) / 3) / (s + 1))
      ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) t := by
    refine hq.congr_deriv ?_
    field_simp
  exact hq'.div_const _

/-- `∫ 1/t` is interval integrable on `[a,b]` with `0 < a`. -/
private theorem inv_integrable_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / t) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))

/-- `log (t+1)/t` is interval integrable on `[a,b]` with `0 < a`. -/
private theorem log_succ_div_integrable_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => log (t + 1) / t) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))
  exact Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) (fun t ht => by
    have := lt_of_lt_of_le ha ht.1
    exact ne_of_gt (by linarith : (0 : ℝ) < t + 1))

/-- Derivative of `C (s - a)^2`. -/
private theorem hasDerivAt_const_mul_sq_sub {a C x : ℝ} :
    HasDerivAt (fun s : ℝ => C * (s - a) ^ 2) (2 * C * (x - a)) x := by
  have h2 : HasDerivAt (fun s : ℝ => (s - a) ^ 2) (2 * (x - a)) x := by
    have hlin : HasDerivAt (fun y : ℝ => y ^ 2) (2 * (x - a)) (x - a) := by
      simpa using hasDerivAt_pow 2 (x - a)
    have hcomp := hlin.comp x ((hasDerivAt_id x).sub_const a)
    have hval : 2 * (x - a) * 1 = 2 * (x - a) := by ring
    rw [hval] at hcomp
    simpa [Function.comp_def] using hcomp
  have h3 : HasDerivAt (fun s : ℝ => C * (s - a) ^ 2) (C * (2 * (x - a))) x := h2.const_mul C
  rw [show C * (2 * (x - a)) = 2 * C * (x - a) by ring] at h3
  exact h3

/-- Derivative of `s ↦ 2 * C * (s - a)`. -/
private theorem hasDerivAt_two_mul_const_sub {a C x : ℝ} :
    HasDerivAt (fun s : ℝ => 2 * C * (s - a)) (2 * C) x := by
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 x := (hasDerivAt_id x).sub_const a
  have h2 := h1.const_mul (2 * C)
  simpa using h2

/-! ### The `j = 0` column: a midpoint quadratic sandwich for `∫ sigma0 t / (2 t)` on `[1, 11/5]`

All nine open entries live on the panel `[1, 11/5]`, and every `sigma0` bound in the file starts
at `11/5`, so that panel needs its own `sigma0` quadrature.  The `sigma0` coefficient is common to
the whole panel, so one quadrature serves all nine rows.

The first-order tangent sandwich is hopeless on `[1, 11/5]` (`sigma0'` vanishes at `t = 1`); the
second-order one taken from the *left* node of a panel loses `O(h^2)`, which needs ~800 panels.
Expanding at the *midpoint* makes the linear term integrate to zero and the loss `O(h^3)`: against
`mpmath` at 35 digits, 100 panels lose `2.0e-9` on `∫ sigma0 t/(2t) = 0.011195954628881546283`,
and 40 panels lose `2.9e-8`.
-/


/-- `∫ (X + B(t-m) + C(t-m)^2)/t` in closed form. -/
private theorem integral_quad_shift_div {a b m X B C : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (X + B * (t - m) + C * (t - m) ^ 2) / t) =
      (X - B * m + C * m ^ 2) * log (b / a) + (B - 2 * C * m) * (b - a) +
        C * (b ^ 2 - a ^ 2) / 2 := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpt : ∀ t ∈ uIcc a b, (X + B * (t - m) + C * (t - m) ^ 2) / t =
      (X - B * m + C * m ^ 2) * (1 / t) + (B - 2 * C * m) + C * t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (X - B * m + C * m ^ 2) * (1 / t)) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (hmem t ht)))
  have hi1 : IntervalIntegrable (fun t : ℝ => (X - B * m + C * m ^ 2) * (1 / t)) volume a b :=
    hcont.intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ => (B - 2 * C * m)) volume a b :=
    intervalIntegrable_const
  have hi3 : IntervalIntegrable (fun t : ℝ => C * t) volume a b := by
    have hc : ContinuousOn (fun t : ℝ => C * t) (uIcc a b) :=
      continuousOn_const.mul continuousOn_id
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_div_exp ha hab,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring


/-- Tight two-sided bound for `log 2`. -/
private theorem b9_log_two_tight :
    ((346573590279972654708616060729/500000000000000000000000000000 : ℝ) : ℝ) ≤ log 2 ∧ log 2 ≤ ((693147180559945309417232121459/1000000000000000000000000000000 : ℝ) : ℝ) := by
  have h := log_enclosure (y := 2) (x := (1/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 40
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]




/-! ### Generalized `sigma0` bounds on `[a,b] ⊆ [1, 17/5]` -/

/-- `sigma0` is continuous on any `[a,b] ⊆ (1,∞)`. -/
private theorem continuousOn_sigma0_gen {a b : ℝ} (ha : (1 : ℝ) < a) (hab : a ≤ b) :
    ContinuousOn Wu04Integral.sigma0 (Set.Icc a b) := by
  have hK : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  exact fun t ht =>
    ((sigma0_hasDerivAt (lt_of_lt_of_le ha ht.1) hK).continuousAt).continuousWithinAt

/-- `log ((t+2)/3) ≤ (t+1)/(t+2)` on `[1, 17/5]`. -/
private theorem log_shift_le_gen {t : ℝ} (h1 : (1 : ℝ) ≤ t) (h2 : t ≤ 17/5) :
    log ((t + 2) / 3) ≤ (t + 1) / (t + 2) := by
  have hu : (0 : ℝ) < (t + 2) / 3 := by linarith
  have htp : (0 : ℝ) < t + 2 := by linarith
  have hlog : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 := Real.log_le_sub_one_of_pos hu
  have hstep : (t + 2) / 3 - 1 ≤ (t + 1) / (t + 2) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hsplit : (t + 2) / 3 - 1 = (t - 1) / 3 := by
      field_simp
      ring
    rw [hsplit]
    have hkey : (t - 1) * (t + 2) ≤ (t + 1) * 3 := by nlinarith [h1, h2, sq_nonneg (t - 17/5)]
    rw [div_le_div_iff₀ h3 htp]
    exact hkey
  linarith

/-- `sigma0'' ≥ 0` on `[1, 17/5]`. -/
private theorem sigma0_second_deriv_nonneg_gen {t : ℝ} (h1 : (1 : ℝ) < t) (h2 : t < 17/5) :
    0 ≤ ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have hK : 0 < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hle := log_shift_le_gen h1.le h2.le
  have hnum : 0 ≤ 1 / (t + 2) * (t + 1) - log ((t + 2) / 3) := by
    have h1' : 1 / (t + 2) * (t + 1) = (t + 1) / (t + 2) := by field_simp
    rw [h1']
    linarith
  exact div_nonneg (div_nonneg hnum (by positivity)) hK.le

/-- `sigma0` is convex on any `[a,b] ⊆ [1, 17/5]`. -/
private theorem convexOn_sigma0_gen {a b : ℝ} (ha : (1 : ℝ) < a) (hab : a ≤ b) (hb : b ≤ 17/5) :
    ConvexOn ℝ (Set.Icc a b) Wu04Integral.sigma0 := by
  have hK : 0 < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Icc a b)
    (f := Wu04Integral.sigma0)
    (f' := fun s : ℝ => (log ((s + 2) / 3) / (s + 1)) / (1 - Wu04Integral.sigma 3 5 4))
    (f'' := fun s : ℝ => ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
      (1 - Wu04Integral.sigma 3 5 4))
    (convex_Icc _ _) ?_ ?_ ?_ ?_
  · exact continuousOn_sigma0_gen ha hab
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
    exact (sigma0_hasDerivAt (lt_trans ha hxi.1) hK).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
    exact (hasDerivAt_sigma0' (lt_trans ha hxi.1) hK).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
    exact sigma0_second_deriv_nonneg_gen (lt_trans ha hxi.1) (lt_of_lt_of_le hxi.2 hb)


/-- Second-order Taylor expansion of `sigma0` at the midpoint of `[a,b] ⊆ [1, 17/5]`. -/
private theorem sigma0_mid_taylor_gen {a b m C t : ℝ} (ha : (1 : ℝ) < a) (hb : b ≤ 17/5)
    (hab : a < b) (hm : m = (a + b) / 2) (ht : t ∈ Set.Icc a b)
    (hC : ∀ s ∈ Set.Icc a b,
      2 * C ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4)) :
    Wu04Integral.sigma0 m +
        ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4)) * (t - m) +
        C * (t - m) ^ 2 ≤ Wu04Integral.sigma0 t := by
  have hK : 0 < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have h3 : a ≤ m := by rw [hm]; linarith
  have h4 : m ≤ b := by rw [hm]; linarith
  have hmgt : a < m := by rw [hm]; linarith
  have hconv : ConvexOn ℝ (Set.Icc a b)
      (fun s : ℝ => Wu04Integral.sigma0 s - C * (s - m) ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Icc a b)
      (f := fun s : ℝ => Wu04Integral.sigma0 s - C * (s - m) ^ 2)
      (f' := fun s : ℝ => ((log ((s + 2) / 3) / (s + 1)) / (1 - Wu04Integral.sigma 3 5 4))
        - 2 * C * (s - m))
      (f'' := fun s : ℝ => ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) - 2 * C)
      (convex_Icc _ _) ?_ ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_sigma0_gen ha (le_of_lt hab)
      · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
    · intro x hx
      have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
      have hx1 : (1 : ℝ) < x := lt_trans ha hxi.1
      exact ((sigma0_hasDerivAt hx1 hK).sub
        (hasDerivAt_const_mul_sq_sub (a := m) (C := C) (x := x))).hasDerivWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
      have hx1 : (1 : ℝ) < x := lt_trans ha hxi.1
      exact ((hasDerivAt_sigma0' hx1 hK).sub
        (hasDerivAt_two_mul_const_sub (a := m) (C := C) (x := x))).hasDerivWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo a b := by rwa [interior_Icc] at hx
      have hmem : x ∈ Set.Icc a b := ⟨le_of_lt hxi.1, le_of_lt hxi.2⟩
      have hcx := hC x hmem
      linarith
  have hm1 : (1 : ℝ) < m := lt_trans ha hmgt
  have hgm : HasDerivAt (fun s : ℝ => Wu04Integral.sigma0 s - C * (s - m) ^ 2)
      ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4)) m := by
    have h := (sigma0_hasDerivAt hm1 hK).sub
      (hasDerivAt_const_mul_sq_sub (a := m) (C := C) (x := m))
    have hzero : 2 * C * (m - m) = 0 := by ring
    rw [hzero, sub_zero] at h
    exact h
  have hmD : m ∈ Set.Icc a b := ⟨h3, h4⟩
  rcases lt_trichotomy t m with hlt | heq | hgt
  · have htD : t ∈ Set.Icc a b := ht
    have hslope := hconv.slope_le_of_hasDerivAt htD hmD hlt hgm
    rw [slope_def_field] at hslope
    have hpos : (0 : ℝ) < m - t := by linarith
    rw [div_le_iff₀ hpos] at hslope
    have hgt' : t - m = -(m - t) := by ring
    rw [hgt']
    linarith
  · subst heq
    simp
  · have htD : t ∈ Set.Icc a b := ht
    have hslope := hconv.le_slope_of_hasDerivAt hmD htD hgt hgm
    rw [slope_def_field] at hslope
    have hpos : (0 : ℝ) < t - m := by linarith
    rw [le_div_iff₀ hpos] at hslope
    linarith

/-- `∫ (X + B(t-m) + C(t-m)^2)/t` in closed form, factored at the midpoint. -/
private theorem integral_quad_shift_div_form {a b m X B C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hm : m = (a + b) / 2) :
    (∫ t in a..b, (X + B * (t - m) + C * (t - m) ^ 2) / t) =
      X * log (b / a) + B * ((b - a) - m * log (b / a)) +
        C * (m ^ 2 * log (b / a) - m * (b - a)) := by
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpt : ∀ t ∈ uIcc a b, (X + B * (t - m) + C * (t - m) ^ 2) / t =
      (X - B * m + C * m ^ 2) * (1 / t) + (B - 2 * C * m) + C * t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (X - B * m + C * m ^ 2) * (1 / t)) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (hmem t ht)))
  have hi1 : IntervalIntegrable (fun t : ℝ => (X - B * m + C * m ^ 2) * (1 / t)) volume a b :=
    hcont.intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ => (B - 2 * C * m)) volume a b :=
    intervalIntegrable_const
  have hi3 : IntervalIntegrable (fun t : ℝ => C * t) volume a b := by
    have hc : ContinuousOn (fun t : ℝ => C * t) (uIcc a b) :=
      continuousOn_const.mul continuousOn_id
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_div_exp ha hab,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  rw [hm]
  ring

/-- The midpoint quadratic panel bound for `∫ sigma0 t / t` on `[a,b] ⊆ [1, 17/5]`. -/
private theorem sigma0_mid_panel_div {a b m A B C : ℝ} (ha : (1 : ℝ) < a) (hb : b ≤ 17/5)
    (hab : a < b) (hm : m = (a + b) / 2)
    (hA : A ≤ Wu04Integral.sigma0 m)
    (hB : ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4)) ≤ B)
    (hC : ∀ s ∈ Set.Icc a b,
      2 * C ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4))
    (hL0 : b - a ≤ m * log (b / a)) :
    A * log (b / a) + B * ((b - a) - m * log (b / a)) +
        C * (m ^ 2 * log (b / a) - m * (b - a)) ≤
      ∫ t in a..b, Wu04Integral.sigma0 t / t := by
  have hK : 0 < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have ha0 : (0 : ℝ) < a := by linarith
  have h3 : a ≤ m := by rw [hm]; linarith
  have h4 : m ≤ b := by rw [hm]; linarith
  have hlogb : 0 ≤ log (b / a) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ ha0]
    linarith
  have hpt : ∀ t ∈ Set.Icc a b,
      (Wu04Integral.sigma0 m + ((log ((m + 2) / 3) / (m + 1)) /
          (1 - Wu04Integral.sigma 3 5 4)) * (t - m) + C * (t - m) ^ 2) / t ≤
        Wu04Integral.sigma0 t / t := by
    intro t ht
    have htan := sigma0_mid_taylor_gen ha hb hab hm ht hC
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    exact div_le_div_of_nonneg_right htan ht0.le
  have hc1 : ContinuousOn (fun t : ℝ => (Wu04Integral.sigma0 m + ((log ((m + 2) / 3) / (m + 1)) /
          (1 - Wu04Integral.sigma 3 5 4)) * (t - m) + C * (t - m) ^ 2) / t) (Set.Icc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).add
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      positivity
  have hc2 : ContinuousOn (fun t : ℝ => Wu04Integral.sigma0 t / t) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_sigma0_gen ha (le_of_lt hab)) continuousOn_id ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    positivity
  have hc1' : ContinuousOn (fun t : ℝ => (Wu04Integral.sigma0 m + ((log ((m + 2) / 3) / (m + 1)) /
          (1 - Wu04Integral.sigma 3 5 4)) * (t - m) + C * (t - m) ^ 2) / t) (uIcc a b) := by
    rw [uIcc_of_le (le_of_lt hab)]
    exact hc1
  have hc2' : ContinuousOn (fun t : ℝ => Wu04Integral.sigma0 t / t) (uIcc a b) := by
    rw [uIcc_of_le (le_of_lt hab)]
    exact hc2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hab)
    hc1'.intervalIntegrable hc2'.intervalIntegrable hpt
  rw [integral_quad_shift_div_form (a := a) (b := b) (m := m) (X := Wu04Integral.sigma0 m)
    (B := ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4))) (C := C)
    (by linarith) (le_of_lt hab) hm] at hmono
  have hLneg : (b - a) - m * log (b / a) ≤ 0 := by linarith [hL0]
  have hstep : A * log (b / a) + B * ((b - a) - m * log (b / a)) +
      C * (m ^ 2 * log (b / a) - m * (b - a)) ≤
      Wu04Integral.sigma0 m * log (b / a) +
        ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4)) *
          ((b - a) - m * log (b / a)) + C * (m ^ 2 * log (b / a) - m * (b - a)) := by
    have h1 : A * log (b / a) ≤ Wu04Integral.sigma0 m * log (b / a) :=
      mul_le_mul_of_nonneg_right hA hlogb
    have h2 : B * ((b - a) - m * log (b / a)) ≤
        ((log ((m + 2) / 3) / (m + 1)) / (1 - Wu04Integral.sigma 3 5 4)) *
          ((b - a) - m * log (b / a)) :=
      mul_le_mul_of_nonpos_right hB hLneg
    linarith
  exact le_trans hstep hmono


/-- The numerator `(t+1)/(t+2) - log ((t+2)/3)` is antitone on `[1,∞)`, so its `b`-endpoint value
bounds `sigma0''/2` from below on all of `[a,b]`. -/
private theorem sigma0_numer_b_le {s b : ℝ} (hs1 : (1 : ℝ) ≤ s) (hsb : s ≤ b) :
    (1 / (b + 2) * (b + 1) - log ((b + 2) / 3)) ≤
      (1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) := by
  have hs2 : (0 : ℝ) < s + 2 := by linarith
  have hb2 : (0 : ℝ) < b + 2 := by linarith
  have hinv : log ((b + 2) / (s + 2)) = -log ((s + 2) / (b + 2)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  have hlog1 : log ((s + 2) / (b + 2)) ≤ (s + 2) / (b + 2) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hs2 hb2)
  have hstep : (b - s) / ((b + 2) * (s + 2)) ≤ log ((b + 2) / (s + 2)) := by
    rw [hinv]
    have hbs : (0 : ℝ) ≤ b - s := by linarith
    have hle : (b - s) / ((b + 2) * (s + 2)) ≤ (b - s) / (b + 2) := by
      rw [div_le_div_iff₀ (by positivity) hb2]
      have h1 : (0 : ℝ) ≤ (b - s) * (b + 2) := mul_nonneg hbs hb2.le
      have h2 : (0 : ℝ) ≤ s + 1 := by linarith
      nlinarith [mul_nonneg h1 h2]
    have h2 : 1 - (s + 2) / (b + 2) = (b - s) / (b + 2) := by
      field_simp
      ring
    linarith
  have hdiff : (s + 1) / (s + 2) - (b + 1) / (b + 2) = (s - b) / ((s + 2) * (b + 2)) := by
    field_simp
    ring
  have hneg : (s - b) / ((s + 2) * (b + 2)) = -((b - s) / ((b + 2) * (s + 2))) := by
    field_simp
    ring
  have hlogdiff : log ((s + 2) / 3) - log ((b + 2) / 3) = -log ((b + 2) / (s + 2)) := by
    have hsp : (0 : ℝ) < (s + 2) / 3 := by positivity
    have hbp : (0 : ℝ) < (b + 2) / 3 := by positivity
    rw [← Real.log_div hsp.ne' hbp.ne', hinv]
    congr 1
    field_simp
  have e1 : (1 : ℝ) / (b + 2) * (b + 1) = (b + 1) / (b + 2) := by ring
  have e2 : (1 : ℝ) / (s + 2) * (s + 1) = (s + 1) / (s + 2) := by ring
  rw [e1, e2]
  linarith [hstep, hdiff, hlogdiff, hneg]

/-- The `(b+1)`-endpoint lower bound for `sigma0''` on `[a,b]` implies the pointwise one. -/
private theorem sigma0_second_lower_b {a b C : ℝ} (ha : (1 : ℝ) ≤ a) (hab : a ≤ b)
    (hX : 0 < 1 / (b + 2) * (b + 1) - log ((b + 2) / 3))
    (hC : 2 * C ≤ ((1 / (b + 2) * (b + 1) - log ((b + 2) / 3)) / (b + 1) ^ 2) /
      (1 - Wu04Integral.sigma 3 5 4)) :
    ∀ s ∈ Set.Icc a b,
      2 * C ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
  have hK : 0 < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  intro s hs
  have hs1 : (1 : ℝ) ≤ s := le_trans ha hs.1
  have hNB := sigma0_numer_b_le hs1 hs.2
  have hden : (0 : ℝ) < (b + 1) ^ 2 := by nlinarith [ha, hab]
  have hden2 : (s + 1) ^ 2 ≤ (b + 1) ^ 2 := by nlinarith [hs.2, hs1]
  have hstep : (1 / (b + 2) * (b + 1) - log ((b + 2) / 3)) / (b + 1) ^ 2 ≤
      (1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2 := by
    rw [div_le_div_iff₀ hden (by nlinarith [hs1])]
    nlinarith [hNB, hX.le, hden2]
  exact le_trans hC (div_le_div_of_nonneg_right hstep hK.le)

/-- `sigma0 t / t` is interval integrable on any `[a,b]` with `1 < a`. -/
private theorem sigma0_div_integrable {a b : ℝ} (ha : (1 : ℝ) < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / t) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.div (continuousOn_sigma0_gen ha hab) continuousOn_id ?_
  intro t ht
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  positivity


/-- Two-sided bounds for `∫ log v/(v+1)` over `[a,b]` with `1 ≤ a`, from the geometric
expansion of `1/(v+1)` at the midpoint. -/
private theorem int_log_div_one_add_bdd {a b m : ℝ} (ha : (1 : ℝ) ≤ a) (hab : a ≤ b)
    (hm : m = (a + b) / 2) (n : ℕ) :
    (∫ v in a..b, log v / (v + 1)) ≤
      (∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
        (∫ v in a..b, log v * (v - m) ^ k)) +
      (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * (∫ v in a..b, log v) ∧
    (∑ k ∈ Finset.range n, (-1) ^ k / (m + 1) ^ (k + 1) *
        (∫ v in a..b, log v * (v - m) ^ k)) -
      (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * (∫ v in a..b, log v)
      ≤ (∫ v in a..b, log v / (v + 1)) := by
  have hM0 : (0 : ℝ) < m + 1 := by rw [hm]; linarith
  have hrM : (b - a) / 2 < m + 1 := by rw [hm]; linarith
  have hMrho : m + 1 - (b - a) / 2 = a + 1 := by rw [hm]; ring
  have hmem : ∀ v ∈ Icc a b, (0 : ℝ) < v := by
    intro v hv
    linarith [hv.1, ha]
  have hdist : ∀ v ∈ Icc a b, |v - m| ≤ (b - a) / 2 := by
    intro v hv
    rw [abs_le]
    constructor <;> [linarith [hv.1, hm]; linarith [hv.2, hm]]
  have htail : ∀ v ∈ Icc a b,
      |1 / (v + 1) - ∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)| ≤
        ((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1)) := by
    intro v hv
    have hlt : |v - m| < m + 1 := lt_of_le_of_lt (hdist v hv) hrM
    have h := inv_series_remainder hM0 hlt n
    have hvs : (m + 1) + (v - m) = v + 1 := by ring
    rw [hvs] at h
    refine le_trans h ?_
    have hnum : |v - m| ^ n ≤ ((b - a) / 2) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (hdist v hv) n
    have hD1 : (0 : ℝ) < (m + 1) ^ n * (m + 1 - |v - m|) := by
      have h1 : 0 < m + 1 - |v - m| := by linarith [hdist v hv, hMrho, ha]
      exact mul_pos (pow_pos hM0 n) h1
    have hD2 : (0 : ℝ) < (m + 1) ^ n * (a + 1) := mul_pos (pow_pos hM0 n) (by linarith)
    have hden : (m + 1) ^ n * (a + 1) ≤ (m + 1) ^ n * (m + 1 - |v - m|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hdist v hv, hMrho]
    refine le_trans (div_le_div_of_nonneg_right hnum hD1.le) ?_
    exact div_le_div_of_nonneg_left (by positivity) hD2 hden
  have hlog : ∀ v ∈ Icc a b, (0 : ℝ) ≤ log v := by
    intro v hv
    exact Real.log_nonneg (by linarith [hv.1, ha])
  have hmemu : ∀ v ∈ uIcc a b, (0 : ℝ) < v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    exact hmem v hv
  have hsub : uIcc a b ⊆ {0}ᶜ := fun v hv => ne_of_gt (hmemu v hv)
  have hinvint : IntervalIntegrable (fun v : ℝ => log v / (v + 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).div (continuousOn_id.add continuousOn_const) ?_
    intro v hv
    have := hmemu v hv
    linarith
  have hlogint : IntervalIntegrable (fun v : ℝ => log v) volume a b :=
    ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono hsub)
  have hpart : ∀ k : ℕ, IntervalIntegrable
      (fun v : ℝ => log v * ((-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1))) volume a b := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact (continuousOn_const.mul hb).div_const ((m + 1) ^ (k + 1))
  have hlin : IntervalIntegrable
      (fun v : ℝ => log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact (continuousOn_const.mul hb).div_const ((m + 1) ^ (k + 1))
  have key : ∀ v : ℝ,
      log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) =
      ∑ k ∈ Finset.range n, log v * ((-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) := by
    intro v
    rw [Finset.mul_sum]
  have e1 : (∫ v in a..b,
      log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1))) =
      ∑ k ∈ Finset.range n, ((-1) ^ k / (m + 1) ^ (k + 1)) *
        (∫ v in a..b, log v * (v - m) ^ k) := by
    rw [intervalIntegral.integral_congr (fun v _ => key v),
      intervalIntegral.integral_finsetSum (fun k _ => hpart k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hcw : (∫ x in a..b, log x * ((-1) ^ k * (x - m) ^ k / (m + 1) ^ (k + 1)))
        = ∫ x in a..b, ((-1) ^ k / (m + 1) ^ (k + 1)) * (log x * (x - m) ^ k) :=
      intervalIntegral.integral_congr (fun x _ => by ring)
    rw [hcw, intervalIntegral.integral_const_mul]
  constructor
  · have hpt2 : ∀ v ∈ Icc a b, log v / (v + 1) ≤
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
          (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * log v := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).2
      have h2 := hlog v hv
      have h3 : (1 : ℝ) / (v + 1) ≤
          (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
            ((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1)) := by linarith
      calc log v / (v + 1) = log v * (1 / (v + 1)) := by ring
        _ ≤ log v * ((∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
              ((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) := mul_le_mul_of_nonneg_left h3 h2
        _ = log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) +
              (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * log v := by ring
    have hmono := integral_mono_on hab hinvint (hlin.add (hlogint.const_mul _)) hpt2
    rw [intervalIntegral.integral_add hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [e1] at hmono
    simpa using hmono
  · have hpt2 : ∀ v ∈ Icc a b,
        log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
          (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * log v ≤ log v / (v + 1) := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).1
      have h2 := hlog v hv
      have h3 : (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
            ((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1)) ≤ (1 : ℝ) / (v + 1) := by linarith
      calc log v * (∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
            (((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) * log v
          = log v * ((∑ k ∈ Finset.range n, (-1) ^ k * (v - m) ^ k / (m + 1) ^ (k + 1)) -
              ((b - a) / 2) ^ n / ((m + 1) ^ n * (a + 1))) := by ring
        _ ≤ log v * (1 / (v + 1)) := mul_le_mul_of_nonneg_left h3 h2
        _ = log v / (v + 1) := by ring
    have hmono := integral_mono_on hab (hlin.sub (hlogint.const_mul _)) hinvint hpt2
    rw [intervalIntegral.integral_sub hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [e1] at hmono
    simpa using hmono


/-- Two-sided bounds for `∫ log v/(c-v)` over `[a,b]` with `1 ≤ a` and `b < c`, from the geometric
expansion of `1/(c-v)` at the midpoint. -/
private theorem int_log_div_affine_bdd {a b c m : ℝ} (ha : (1 : ℝ) ≤ a) (hab : a ≤ b)
    (hc : b < c) (hm : m = (a + b) / 2) (n : ℕ) :
    (∫ v in a..b, log v / (c - v)) ≤
      (∑ k ∈ Finset.range n, (1 / (c - m) ^ (k + 1)) *
        (∫ v in a..b, log v * (v - m) ^ k)) +
      (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * (∫ v in a..b, log v) ∧
    (∑ k ∈ Finset.range n, (1 / (c - m) ^ (k + 1)) *
        (∫ v in a..b, log v * (v - m) ^ k)) -
      (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * (∫ v in a..b, log v)
      ≤ (∫ v in a..b, log v / (c - v)) := by
  have hM0 : (0 : ℝ) < c - m := by rw [hm]; linarith
  have hrM : (b - a) / 2 < c - m := by rw [hm]; linarith
  have hMb : c - m - (b - a) / 2 = c - b := by rw [hm]; ring
  have hcb : (0 : ℝ) < c - b := by linarith
  have hmem : ∀ v ∈ Icc a b, (0 : ℝ) < v := by
    intro v hv
    linarith [hv.1, ha]
  have hdist : ∀ v ∈ Icc a b, |v - m| ≤ (b - a) / 2 := by
    intro v hv
    rw [abs_le]
    constructor <;> [linarith [hv.1, hm]; linarith [hv.2, hm]]
  have htail : ∀ v ∈ Icc a b,
      |1 / (c - v) - ∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)| ≤
        ((b - a) / 2) ^ n / ((c - m) ^ n * (c - b)) := by
    intro v hv
    have hlt : |m - v| < c - m := by
      rw [abs_sub_comm]
      exact lt_of_le_of_lt (hdist v hv) hrM
    have h := inv_series_remainder hM0 hlt n
    have hvs : (c - m) + (m - v) = c - v := by ring
    rw [hvs] at h
    have hkey : ∀ k : ℕ, (-1 : ℝ) ^ k * (m - v) ^ k = (v - m) ^ k := by
      intro k
      rw [← mul_pow]
      norm_num
    have hterm : ∀ k ∈ Finset.range n,
        (-1) ^ k * (m - v) ^ k / (c - m) ^ (k + 1) = (v - m) ^ k / (c - m) ^ (k + 1) := by
      intro k _
      rw [hkey k]
    rw [Finset.sum_congr rfl hterm] at h
    refine le_trans h ?_
    have hnum : |m - v| ^ n ≤ ((b - a) / 2) ^ n := by
      rw [abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdist v hv) n
    have hD1 : (0 : ℝ) < (c - m) ^ n * (c - m - |m - v|) := by
      have h1 : 0 < c - m - |m - v| := by linarith [hdist v hv, hMb, hcb]
      exact mul_pos (pow_pos hM0 n) h1
    have hD2 : (0 : ℝ) < (c - m) ^ n * (c - b) := mul_pos (pow_pos hM0 n) hcb
    have hden : (c - m) ^ n * (c - b) ≤ (c - m) ^ n * (c - m - |m - v|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_sub_comm]
      linarith [hdist v hv, hMb]
    refine le_trans (div_le_div_of_nonneg_right hnum hD1.le) ?_
    exact div_le_div_of_nonneg_left (by positivity) hD2 hden
  have hlog : ∀ v ∈ Icc a b, (0 : ℝ) ≤ log v := by
    intro v hv
    exact Real.log_nonneg (by linarith [hv.1, ha])
  have hmemu : ∀ v ∈ uIcc a b, (0 : ℝ) < v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    exact hmem v hv
  have hsub : uIcc a b ⊆ {0}ᶜ := fun v hv => ne_of_gt (hmemu v hv)
  have hcvu : ∀ v ∈ uIcc a b, (0 : ℝ) < c - v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    linarith [hv.2]
  have hinvint : IntervalIntegrable (fun v : ℝ => log v / (c - v)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).div (continuousOn_const.sub continuousOn_id) ?_
    intro v hv
    exact ne_of_gt (hcvu v hv)
  have hlogint : IntervalIntegrable (fun v : ℝ => log v) volume a b :=
    ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono hsub)
  have hpart : ∀ k : ℕ, IntervalIntegrable
      (fun v : ℝ => log v * ((v - m) ^ k / (c - m) ^ (k + 1))) volume a b := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact hb.div_const ((c - m) ^ (k + 1))
  have hlin : IntervalIntegrable
      (fun v : ℝ => log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.mono hsub).mul ?_
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    have hb : ContinuousOn (fun v : ℝ => (v - m) ^ k) (uIcc a b) :=
      (continuousOn_id.sub continuousOn_const).pow k
    exact hb.div_const ((c - m) ^ (k + 1))
  have key : ∀ v : ℝ,
      log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) =
      ∑ k ∈ Finset.range n, log v * ((v - m) ^ k / (c - m) ^ (k + 1)) := by
    intro v
    rw [Finset.mul_sum]
  have e1 : (∫ v in a..b,
      log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1))) =
      ∑ k ∈ Finset.range n, (1 / (c - m) ^ (k + 1)) *
        (∫ v in a..b, log v * (v - m) ^ k) := by
    rw [intervalIntegral.integral_congr (fun v _ => key v),
      intervalIntegral.integral_finsetSum (fun k _ => hpart k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hcw : (∫ x in a..b, log x * ((x - m) ^ k / (c - m) ^ (k + 1)))
        = ∫ x in a..b, (1 / (c - m) ^ (k + 1)) * (log x * (x - m) ^ k) :=
      intervalIntegral.integral_congr (fun x _ => by ring)
    rw [hcw, intervalIntegral.integral_const_mul]
  constructor
  · have hpt2 : ∀ v ∈ Icc a b, log v / (c - v) ≤
        log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) +
          (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * log v := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).2
      have h2 := hlog v hv
      have h3 : (1 : ℝ) / (c - v) ≤
          (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) +
            ((b - a) / 2) ^ n / ((c - m) ^ n * (c - b)) := by linarith
      calc log v / (c - v) = log v * (1 / (c - v)) := by ring
        _ ≤ log v * ((∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) +
              ((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) := mul_le_mul_of_nonneg_left h3 h2
        _ = log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) +
              (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * log v := by ring
    have hmono := integral_mono_on hab hinvint (hlin.add (hlogint.const_mul _)) hpt2
    rw [intervalIntegral.integral_add hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [e1] at hmono
    simpa using hmono
  · have hpt2 : ∀ v ∈ Icc a b,
        log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) -
          (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * log v ≤ log v / (c - v) := by
      intro v hv
      have h1 := (abs_le.mp (htail v hv)).1
      have h2 := hlog v hv
      have h3 : (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) -
            ((b - a) / 2) ^ n / ((c - m) ^ n * (c - b)) ≤ (1 : ℝ) / (c - v) := by linarith
      calc log v * (∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) -
            (((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) * log v
          = log v * ((∑ k ∈ Finset.range n, (v - m) ^ k / (c - m) ^ (k + 1)) -
              ((b - a) / 2) ^ n / ((c - m) ^ n * (c - b))) := by ring
        _ ≤ log v * (1 / (c - v)) := mul_le_mul_of_nonneg_left h3 h2
        _ = log v / (c - v) := by ring
    have hmono := integral_mono_on hab (hlin.sub (hlogint.const_mul _)) hinvint hpt2
    rw [intervalIntegral.integral_sub hlin (hlogint.const_mul _)] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [e1] at hmono
    simpa using hmono


/-! ### The five active terms of the row-3 kernel on `[23/10, 12/5]` -/

/-- On `(23/10, 12/5)` the four windows of the row-3 kernel other than the four listed are inactive,
so `Xi2` is `sigma0` times `log (1024/P)`, the `(t+1)` windows with weights `4 log (t+1)`, the two
endpoint constants, and `log (173/50 - t)` against `1/(223/50 - t) - 1/t`. -/
private theorem xi2_panel_eq {t : ℝ} (ht : t ∈ Set.Ioo (23/10 : ℝ) (12/5)) :
    Wu04Functional.Xi2 (Wu04Functional.tableParams 2) t =
      (1/5) * (log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t) +
        4 * (log (t + 1) / t) +
        (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t) +
        log (173/50 - t) / (223/50 - t) - log (173/50 - t) / t) := by
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  have ht1 : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hst : (0 : ℝ) < 173/50 - t := by linarith [ht.2]
  have hss : (0 : ℝ) < 223/50 - t := by linarith [ht.2]
  have hp : (Wu04Functional.tableParams 2 : Wu04Functional.Params) =
      ⟨2.4, 4.46, 3.57, 2.87, 2.40⟩ := by
    simp [Wu04Functional.tableParams]
  rw [hp]
  simp only [Wu04Functional.Xi2, Wu04Functional.alpha]
  norm_num
  have e1 : Wu04Functional.ind (123/50) 3 t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, -⟩; linarith [ht.2])
  have e2 : Wu04Functional.ind (5437/4100) (157/100) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have e3 : Wu04Functional.ind (961/600) (123/50) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e4 : Wu04Functional.ind (157/100) (123/50) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e5 : Wu04Functional.ind (96559/71400) (961/600) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have e6 : Wu04Functional.ind (961/600) (1212451/731850) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have e7 : Wu04Functional.ind (19401/14350) (1212451/731850) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have e8 : Wu04Functional.ind (1212451/731850) (123/50) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  have h3 : log ((t + 1) / (7 / 5 * (173 / 50 - t))) =
      log (t + 1) - log (7/5) - log (173/50 - t) := by
    rw [Real.log_div (ne_of_gt ht1) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hst)]
    ring
  have h5 : log ((t + 1) ^ 2 / (48059 / 10000)) =
      2 * log (t + 1) - log (257/100) - log (187/100) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (48059 / 10000 : ℝ) = 257/100 * (187/100) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [h3, h5]
  have htne : t ≠ 0 := ne_of_gt ht0
  have hqne : (1 - t / (223/50)) ≠ 0 := by
    have h : (0:ℝ) < 1 - t / (223/50) := by
      rw [show (1 : ℝ) - t / (223/50) = (223/50 - t) / (223/50) by field_simp; try ring]
      positivity
    exact ne_of_gt h
  have hz : (223 - t * 50) ≠ 0 := by
    have h : (0:ℝ) < 223 - t * 50 := by linarith [ht.2]
    exact ne_of_gt h
  field_simp
  ring

/-- Substitution `u = 173/50 - t` in the `(223/50 - t)` denominator. -/
private theorem int_log_ssub_one_add {a b : ℝ} :
    (∫ t in a..b, log (173/50 - t) / (223/50 - t)) =
      ∫ u in (173/50 - b)..(173/50 - a), log u / (u + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (f := fun u : ℝ => log u / (u + 1)) (d := 173/50)
  rw [← h]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have h1 : (173/50 : ℝ) - t + 1 = 223/50 - t := by ring
  simp only [h1]

/-- Substitution `u = 173/50 - t` in the `/t` denominator. -/
private theorem int_log_ssub {a b : ℝ} :
    (∫ t in a..b, log (173/50 - t) / t) =
      ∫ u in (173/50 - b)..(173/50 - a), log u / (173/50 - u) := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (f := fun u : ℝ => log u / (173/50 - u)) (d := 173/50)
  rw [← h]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have h1 : (173/50 : ℝ) - ((173/50 : ℝ) - t) = t := by ring
  simp only [h1]

/-- Splitting an integral of five summands into five integrals. -/
private theorem integral_five {a b : ℝ} (F1 F2 F3 F4 F5 : ℝ → ℝ)
    (h1 : IntervalIntegrable F1 volume a b) (h2 : IntervalIntegrable F2 volume a b)
    (h3 : IntervalIntegrable F3 volume a b) (h4 : IntervalIntegrable F4 volume a b)
    (h5 : IntervalIntegrable F5 volume a b) :
    (∫ t in a..b, (F1 t + F2 t + F3 t + F4 t - F5 t)) =
      ((∫ t in a..b, F1 t) + (∫ t in a..b, F2 t) + (∫ t in a..b, F3 t) +
        (∫ t in a..b, F4 t)) - (∫ t in a..b, F5 t) := by
  rw [intervalIntegral.integral_sub (f := fun t => F1 t + F2 t + F3 t + F4 t) (g := F5)
    (((h1.add h2).add h3).add h4) h5]
  rw [intervalIntegral.integral_add (f := fun t => F1 t + F2 t + F3 t) (g := F4)
    ((h1.add h2).add h3) h4]
  rw [intervalIntegral.integral_add (f := fun t => F1 t + F2 t) (g := F3) (h1.add h2) h3]
  rw [intervalIntegral.integral_add (f := F1) (g := F2) h1 h2]

/-- `log (7/5)` two-sided, `x = 1/6`, 10 terms. -/
private theorem log_seven_five : (0.336472236621212 : ℝ) ≤ log (7/5 : ℝ) ∧ log (7/5 : ℝ) ≤ (0.336472236621214 : ℝ) := by
  have h := log_enclosure (y := (7/5 : ℝ)) (x := (1/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (257/250)` two-sided, `x = 7/507`, 6 terms. -/
private theorem log_257_250 : (0.027615167032973 : ℝ) ≤ log (257/250 : ℝ) ∧ log (257/250 : ℝ) ≤ (0.027615167032974 : ℝ) := by
  have h := log_enclosure (y := (257/250 : ℝ)) (x := (7/507 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (5/4)` two-sided, `x = 1/9`, 8 terms. -/
private theorem log_five_four : (0.223143551314209 : ℝ) ≤ log (5/4 : ℝ) ∧ log (5/4 : ℝ) ≤ (0.22314355131421 : ℝ) := by
  have h := log_enclosure (y := (5/4 : ℝ)) (x := (1/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (200/187)` two-sided, `x = 13/387`, 6 terms. -/
private theorem log_200_187 : (0.06720874969345 : ℝ) ≤ log (200/187 : ℝ) ∧ log (200/187 : ℝ) ≤ (0.067208749693451 : ℝ) := by
  have h := log_enclosure (y := (200/187 : ℝ)) (x := (13/387 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (111/100)` two-sided, `x = 11/211`, 8 terms. -/
private theorem log_111_100 : (0.104360015324242 : ℝ) ≤ log (111/100 : ℝ) ∧ log (111/100 : ℝ) ≤ (0.104360015324243 : ℝ) := by
  have h := log_enclosure (y := (111/100 : ℝ)) (x := (11/211 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (29/25)` two-sided, `x = 2/27`, 9 terms. -/
private theorem log_29_25 : (0.148420005118273 : ℝ) ≤ log (29/25 : ℝ) ∧ log (29/25 : ℝ) ≤ (0.148420005118274 : ℝ) := by
  have h := log_enclosure (y := (29/25 : ℝ)) (x := (2/27 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 9
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (53/50)` two-sided, `x = 3/103`, 7 terms. -/
private theorem log_53_50 : (0.058268908123975 : ℝ) ≤ log (53/50 : ℝ) ∧ log (53/50 : ℝ) ≤ (0.058268908123976 : ℝ) := by
  have h := log_enclosure (y := (53/50 : ℝ)) (x := (3/103 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (140/133)` two-sided, `x = 1/39`, 6 terms. -/
private theorem log_140_133 : (0.05129329438755 : ℝ) ≤ log (140/133 : ℝ) ∧ log (140/133 : ℝ) ≤ (0.051293294387551 : ℝ) := by
  have h := log_enclosure (y := (140/133 : ℝ)) (x := (1/39 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (28/27)` two-sided, `x = 1/55`, 6 terms. -/
private theorem log_28_27 : (0.036367644170874 : ℝ) ≤ log (28/27 : ℝ) ∧ log (28/27 : ℝ) ≤ (0.036367644170875 : ℝ) := by
  have h := log_enclosure (y := (28/27 : ℝ)) (x := (1/55 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (29/20)` two-sided, `x = 9/49`, 10 terms. -/
private theorem log_29_20 : (0.371563556432482 : ℝ) ≤ log (29/20 : ℝ) ∧ log (29/20 : ℝ) ≤ (0.371563556432484 : ℝ) := by
  have h := log_enclosure (y := (29/20 : ℝ)) (x := (9/49 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (22/15)` two-sided, `x = 7/37`, 11 terms. -/
private theorem log_22_15 : (0.382992252256105 : ℝ) ≤ log (22/15 : ℝ) ∧ log (22/15 : ℝ) ≤ (0.382992252256106 : ℝ) := by
  have h := log_enclosure (y := (22/15 : ℝ)) (x := (7/37 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 11
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (47/46)` two-sided, `x = 1/93`, 5 terms. -/
private theorem log_47_46 : (0.021506205220963 : ℝ) ≤ log (47/46 : ℝ) ∧ log (47/46 : ℝ) ≤ (0.021506205220964 : ℝ) := by
  have h := log_enclosure (y := (47/46 : ℝ)) (x := (1/93 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (48/47)` two-sided, `x = 1/95`, 5 terms. -/
private theorem log_48_47 : (0.021053409197832 : ℝ) ≤ log (48/47 : ℝ) ∧ log (48/47 : ℝ) ≤ (0.021053409197833 : ℝ) := by
  have h := log_enclosure (y := (48/47 : ℝ)) (x := (1/95 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]


/-! ### The panel constants -/

/-- `log (407396143/400000000)` two-sided. -/
private theorem log_P32 :
    (0.018321489285955 : ℝ) ≤ log (407396143/400000000 : ℝ) ∧
      log (407396143/400000000 : ℝ) ≤ (0.018321489285956 : ℝ) := by
  have h := log_enclosure (y := (407396143/400000000 : ℝ)) (x := (7396143/807396143 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (133/40)` two-sided. -/
private theorem log_133_40_bounds :
    (1.201469674107815 : ℝ) ≤ log (133/40 : ℝ) ∧ log (133/40 : ℝ) ≤ (1.20146967410782 : ℝ) := by
  have he : log (133/40 : ℝ) = log (7/5) + log (5/4) + log 2 - log (140/133) := by
    rw [show (133/40 : ℝ) = 7/5 * (5/4) * 2 / (140/133) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log_seven_five
  have h2 := log_five_four
  have h3 := b9_log_two_tight
  have h4 := log_140_133
  constructor <;> rw [he] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `log (27/8)` two-sided. -/
private theorem log_27_8_bounds :
    (1.216395324324491 : ℝ) ≤ log (27/8 : ℝ) ∧ log (27/8 : ℝ) ≤ (1.216395324324496 : ℝ) := by
  have he : log (27/8 : ℝ) = log (7/5) + log (5/4) + log 2 - log (28/27) := by
    rw [show (27/8 : ℝ) = 7/5 * (5/4) * 2 / (28/27) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log_seven_five
  have h2 := log_five_four
  have h3 := b9_log_two_tight
  have h4 := log_28_27
  constructor <;> rw [he] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `log (173/120)` two-sided. -/
private theorem log_173_120_bounds :
    (0.365799851715732 : ℝ) ≤ log (173/120 : ℝ) ∧ log (173/120 : ℝ) ≤ (0.365799851715734 : ℝ) := by
  have h := log_enclosure (y := (173/120 : ℝ)) (x := (53/293 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) 10
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (35/24)` two-sided. -/
private theorem log_35_24_bounds :
    (0.377294231141468 : ℝ) ≤ log (35/24 : ℝ) ∧ log (35/24 : ℝ) ≤ (0.377294231141470 : ℝ) := by
  have h := log_enclosure (y := (35/24 : ℝ)) (x := (11/59 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) 10
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

/-- `log (1024/P)`, the weight of the `sigma0` term of the row-3 kernel. -/
private theorem A_lower : (3.447414413513769 : ℝ) ≤ log (12800000000 / 407396143) := by
  have h5 : log (12800000000 / 407396143 : ℝ) = 5 * log 2 - log (407396143/400000000) := by
    rw [show (12800000000 / 407396143 : ℝ) = 32 / (407396143/400000000) by norm_num,
      Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      Real.log_pow]
    push_cast
    ring
  rw [h5]
  have h2 := b9_log_two_tight
  have hp := log_P32
  linarith [h2.1, hp.2]

/-- The `log (257/100)` enclosure. -/
private theorem log_257_100_bounds :
    (0.943905898907127 : ℝ) ≤ log (257/100 : ℝ) ∧ log (257/100 : ℝ) ≤ (0.943905898907130 : ℝ) := by
  have e1 : log (257/100 : ℝ) = log (257/250) + log (5/4) + log 2 := by
    rw [show (257/100 : ℝ) = 257/250 * (5/4) * 2 by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hq := log_257_250
  have hr := log_five_four
  have h2 := b9_log_two_tight
  constructor <;> rw [e1] <;> linarith [hq.1, hq.2, hr.1, hr.2, h2.1, h2.2]

/-- The `log (187/100)` enclosure. -/
private theorem log_187_100_bounds :
    (0.625938430866494 : ℝ) ≤ log (187/100 : ℝ) ∧ log (187/100 : ℝ) ≤ (0.625938430866496 : ℝ) := by
  have e2 : log (187/100 : ℝ) = log 2 - log (200/187) := by
    rw [show (187/100 : ℝ) = 2 / (200/187) by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hs := log_200_187
  have h2 := b9_log_two_tight
  constructor <;> rw [e2] <;> linarith [hs.1, hs.2, h2.1, h2.2]

/-- The two endpoint constants of the row-3 kernel, from below. -/
private theorem K0_lower :
    (-2.242788803016054 : ℝ) ≤ -2 * log (7/5) - log (257/100) - log (187/100) := by
  have h1 := log_seven_five
  have h2 := log_257_100_bounds
  have h3 := log_187_100_bounds
  linarith [h1.2, h2.2, h3.2]

/-- The two endpoint constants of the row-3 kernel are negative. -/
private theorem K0_nonpos : -2 * log (7/5) - log (257/100) - log (187/100) ≤ 0 := by
  have h1 := log_seven_five
  have h2 := log_257_100_bounds
  have h3 := log_187_100_bounds
  linarith [h1.1, h2.1, h3.1]


set_option maxHeartbeats 2000000 in
/-- `∫ log (t+1)/t` over `(23/10, 47/20)` from below. -/
private theorem IL_lo_left :
    (0.025838271138714 : ℝ) ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), log (t + 1) / t := by
  have hxr : ∀ t ∈ uIcc (23/10 : ℝ) (47/20), |(93/40 - t) / (93/40 + 1)| ≤ 1/133 := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have h1 : |(93/40 : ℝ) - t| ≤ 1/40 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hden : (93/40 : ℝ) + 1 = 133/40 := by norm_num
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 93/40 + 1), hden]
    have h3 : |(93/40 : ℝ) - t| / (133/40) ≤ (1/40) / (133/40) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h4 : (1/40 : ℝ) / (133/40) = 1/133 := by norm_num
    linarith [h3, h4]
  have h := log_succ_integral_lower (a := (23/10 : ℝ)) (b := (47/20 : ℝ))
    (c := (93/40 : ℝ)) (r := 1/133) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hxr 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  have h1 := log_133_40_bounds
  have h2 := log_47_46
  have hprod : (1.201469674107815 : ℝ) * (0.021506205220963 : ℝ) ≤ log (133/40) * log (47/46) :=
    mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1])
  have hQ : (1/133 : ℝ) ^ 6 / (1 - 1/133) * log (47/46) ≤
      (1/133 : ℝ) ^ 6 / (1 - 1/133) * (0.021506205220964 : ℝ) :=
    mul_le_mul_of_nonneg_left h2.2 (by norm_num)
  have hS : (1/133 : ℝ) ^ 6 / (1 - 1/133) * log (47/46) ≤
      (1/133 : ℝ) ^ 6 / (1 - 1/133) * (0.021506205220964 : ℝ) := hQ
  linarith [h, hprod, hQ, h1.1, h2.1, h2.2]


set_option maxHeartbeats 4000000 in
/-- `sigma 3 (m+2) (m+1)` at the midpoint from below. -/
private theorem sigma_lo_left :
    (0.090771261740512 : ℝ) ≤ Wu04Integral.sigma 3 (173/40) (133/40) := by
  have hJ : (∫ v in (2 : ℝ)..(133/40 : ℝ), log v) = (133/40 : ℝ) * (log (133/40) - 1) - 2 * (log 2 - 1) := by
    have h := integral_log_mul_pow (a := (2 : ℝ)) (b := (133/40 : ℝ)) (by norm_num) (by norm_num) 0
    simpa using h
  have hlow := sigma_lower_bound (a := (3 : ℝ)) (b := (173/40 : ℝ)) (c := (133/40 : ℝ))
    (m := (213/80 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num, show (173/40 : ℝ) - 1 = 133/40 by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := (2 : ℝ)) (b := (133/40 : ℝ))
    (m := (213/80 : ℝ)) (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  rw [hJ] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have h1 := log_133_40_bounds
  have h2 := log_173_120_bounds
  have h3 := b9_log_two_tight
  have hprod : (1.201469674107815 : ℝ) * (0.365799851715732 : ℝ) ≤ log (133/40) * log (173/120) :=
    mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1])
  linarith [hlow, hprod, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]


/-- `sigma0` at the midpoint of the panel, from below. -/
private theorem sig0_lo_left : (0.109586550903144 : ℝ) ≤ Wu04Integral.sigma0 (93/40) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - Wu04Integral.sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hunf : Wu04Integral.sigma0 (93/40) =
      Wu04Integral.sigma 3 (173/40) (133/40) / (1 - Wu04Integral.sigma 3 5 4) := by
    unfold Wu04Integral.sigma0
    norm_num
  rw [hunf]
  have h2 : (0.090771261740512 : ℝ) / (165661317/200000000 : ℝ) ≤
      Wu04Integral.sigma 3 (173/40) (133/40) / (1 - Wu04Integral.sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hKpos]
    have hS := sigma_lo_left
    have ha : (0.090771261740512 : ℝ) * (1 - Wu04Integral.sigma 3 5 4) ≤
        (0.090771261740512 : ℝ) * (165661317/200000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hKhi (by norm_num)
    have hb : (0.090771261740512 : ℝ) * (165661317/200000000 : ℝ) ≤
        Wu04Integral.sigma 3 (173/40) (133/40) * (165661317/200000000 : ℝ) :=
      mul_le_mul_of_nonneg_right hS (by norm_num)
    linarith [ha, hb]
  refine le_trans ?_ h2
  norm_num


/-- `sigma0'` at the midpoint from above. -/
private theorem sigd_up_left :
    ((log ((93/40 + 2) / 3) / (93/40 + 1)) / (1 - Wu04Integral.sigma 3 5 4)) ≤
      (0.132819171448945 : ℝ) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (33132263/40000000 : ℝ) ≤ 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have h2 := log_173_120_bounds
  have he : ((93/40 : ℝ) + 2) / 3 = 173/120 := by norm_num
  have he2 : (93/40 : ℝ) + 1 = 133/40 := by norm_num
  rw [he, he2]
  have hnum : log (173/120) / (133/40) ≤ (0.365799851715734 : ℝ) / (133/40) :=
    div_le_div_of_nonneg_right h2.2 (by norm_num)
  have hpos : (0 : ℝ) < log (173/120) / (133/40) := by
    have hlr : (1 : ℝ) < 173/120 := by norm_num
    have := Real.log_pos hlr
    positivity
  have hstep : log (173/120) / (133/40) / (1 - Wu04Integral.sigma 3 5 4) ≤
      (0.365799851715734 : ℝ) / (133/40) / (33132263/40000000 : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_left (le_of_lt hpos)
      (by norm_num : (0:ℝ) < 33132263/40000000) hKlo) ?_
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  linarith [hstep]


set_option maxHeartbeats 1000000 in
/-- The lower bound for `sigma0''/2` on the panel. -/
private theorem Cbd_left :
    ∀ s ∈ Set.Icc (23/10 : ℝ) (47/20),
      2 * (0.021437473480694 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - Wu04Integral.sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hnb := log_29_20
  have he : ((47/20 : ℝ) + 2) / 3 = 29/20 := by norm_num
  have hNb : (0.398551386096251 : ℝ) ≤ 1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3) := by
    rw [he]
    linarith [hnb.2]
  have hX : (0 : ℝ) < 1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3) :=
    lt_of_lt_of_le (by norm_num) hNb
  have hC : 2 * (0.021437473480694 : ℝ) ≤
      ((1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3)) / (47/20 + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
    have hb1 : (0 : ℝ) < (47/20 + 1) ^ 2 := by norm_num
    have hnonneg : (0 : ℝ) ≤ (1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3)) := hX.le
    have h1 : 2 * (0.021437473480694 : ℝ) ≤ (0.398551386096251 : ℝ) / (9.2956706501625 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      norm_num
    have h2 : (0.398551386096251 : ℝ) / (9.2956706501625 : ℝ) ≤
        (1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3)) / (9.2956706501625 : ℝ) :=
      div_le_div_of_nonneg_right hNb (by norm_num)
    have h3 : (1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3)) / (9.2956706501625 : ℝ) =
        ((1 / (47/20 + 2) * (47/20 + 1) - log ((47/20 + 2) / 3)) / (47/20 + 1) ^ 2) /
          (165661317/200000000 : ℝ) := by
      rw [show (9.2956706501625 : ℝ) = (47/20 + 1) ^ 2 * (165661317/200000000) by norm_num, div_div]
    rw [h3] at h2
    refine le_trans (le_trans h1 h2) ?_
    exact div_le_div_of_nonneg_left (div_nonneg hnonneg hb1.le) hKpos hKhi
  exact sigma0_second_lower_b (by norm_num) (by norm_num) hX hC


set_option maxHeartbeats 2000000 in
/-- `∫ sigma0 t / t` on the panel from below, by the midpoint quadratic sandwich. -/
private theorem Isig_lo_left :
    (0.002356630944901 : ℝ) ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), Wu04Integral.sigma0 t / t := by
  have hL := log_47_46
  have he : log ((47/20) / (23/10)) = log (47/46) := by norm_num
  have hL0 : (47/20 : ℝ) - (23/10) ≤ (93/40 : ℝ) * log ((47/20) / (23/10)) := by
    rw [he]
    nlinarith [hL.1]
  have hmain := sigma0_mid_panel_div (a := (23/10 : ℝ)) (b := (47/20 : ℝ))
    (m := (93/40 : ℝ)) (A := (0.109586550903144 : ℝ)) (B := (0.132819171448945 : ℝ)) (C := (0.021437473480694 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) sig0_lo_left sigd_up_left
    Cbd_left hL0
  rw [he] at hmain
  have h1 : (0.109586550903144 : ℝ) * log (47/46) ≥ (0.109586550903144 : ℝ) * (0.021506205220963 : ℝ) :=
    mul_le_mul_of_nonneg_left hL.1 (by norm_num)
  have h2 : (0.132819171448945 : ℝ) * ((47/20 - 23/10) - (93/40) * (0.021506205220964 : ℝ)) ≤
      (0.132819171448945 : ℝ) * ((47/20 - 23/10) - (93/40) * log (47/46)) :=
    mul_le_mul_of_nonneg_left (by linarith [hL.2]) (by norm_num)
  have h3 : (0.021437473480694 : ℝ) * ((93/40) ^ 2 * log (47/46) - (93/40) * (47/20 - 23/10)) ≥
      (0.021437473480694 : ℝ) * ((93/40) ^ 2 * (0.021506205220963 : ℝ) - (93/40) * (47/20 - 23/10)) :=
    mul_le_mul_of_nonneg_left (by linarith [hL.1]) (by norm_num)
  linarith [hmain, h1, h2, h3]


set_option maxHeartbeats 2000000 in
/-- `∫ log u/(u+1)` on the reflection of the panel, from below. -/
private theorem P1_lo_left :
    (0.002961863491869 : ℝ) ≤ ∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (u + 1) := by
  have hJ : (∫ v in (111/100 : ℝ)..(29/25 : ℝ), log v) =
      (29/25 : ℝ) * (log (29/25) - 1) - (111/100 : ℝ) * (log (111/100) - 1) := by
    have h := integral_log_mul_pow (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
      (by norm_num) (by norm_num) 0
    simpa using h
  have hlow := (int_log_div_one_add_bdd (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
    (m := (227/200 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6).2
  simp only [Finset.sum_range_succ] at hlow
  simp only [integral_log_mul_sub_pow (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
    (m := (227/200 : ℝ)) (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  rw [hJ] at hlow
  norm_num [Nat.choose] at hlow
  have h1 := log_111_100
  have h2 := log_29_25
  linarith [hlow, h1.1, h1.2, h2.1, h2.2]


set_option maxHeartbeats 2000000 in
/-- `∫ log u/(223/50 - u)` on the reflection of the panel, from above. -/
private theorem P2_hi_left :
    (∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (173/50 - u)) ≤ (0.002723346551241 : ℝ) := by
  have hJ : (∫ v in (111/100 : ℝ)..(29/25 : ℝ), log v) =
      (29/25 : ℝ) * (log (29/25) - 1) - (111/100 : ℝ) * (log (111/100) - 1) := by
    have h := integral_log_mul_pow (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
      (by norm_num) (by norm_num) 0
    simpa using h
  have hup := (int_log_div_affine_bdd (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
    (c := (173/50 : ℝ)) (m := (227/200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 6).1
  simp only [Finset.sum_range_succ] at hup
  simp only [integral_log_mul_sub_pow (a := (111/100 : ℝ)) (b := (29/25 : ℝ))
    (m := (227/200 : ℝ)) (by norm_num) (by norm_num)] at hup
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hup
  rw [hJ] at hup
  norm_num [Nat.choose] at hup
  have h1 := log_111_100
  have h2 := log_29_25
  linarith [hup, h1.1, h1.2, h2.1, h2.2]


set_option maxHeartbeats 2000000 in
/-- `∫ log (t+1)/t` over `(47/20, 12/5)` from below. -/
private theorem IL_lo_right :
    (0.025608528748855 : ℝ) ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), log (t + 1) / t := by
  have hxr : ∀ t ∈ uIcc (47/20 : ℝ) (12/5), |(19/8 - t) / (19/8 + 1)| ≤ 1/135 := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have h1 : |(19/8 : ℝ) - t| ≤ 1/40 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hden : (19/8 : ℝ) + 1 = 27/8 := by norm_num
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 19/8 + 1), hden]
    have h3 : |(19/8 : ℝ) - t| / (27/8) ≤ (1/40) / (27/8) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h4 : (1/40 : ℝ) / (27/8) = 1/135 := by norm_num
    linarith [h3, h4]
  have h := log_succ_integral_lower (a := (47/20 : ℝ)) (b := (12/5 : ℝ))
    (c := (19/8 : ℝ)) (r := 1/135) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hxr 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  have h1 := log_27_8_bounds
  have h2 := log_48_47
  have hprod : (1.216395324324491 : ℝ) * (0.021053409197832 : ℝ) ≤ log (27/8) * log (48/47) :=
    mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1])
  have hQ : (1/135 : ℝ) ^ 6 / (1 - 1/135) * log (48/47) ≤
      (1/135 : ℝ) ^ 6 / (1 - 1/135) * (0.021053409197833 : ℝ) :=
    mul_le_mul_of_nonneg_left h2.2 (by norm_num)
  have hS : (1/135 : ℝ) ^ 6 / (1 - 1/135) * log (48/47) ≤
      (1/135 : ℝ) ^ 6 / (1 - 1/135) * (0.021053409197833 : ℝ) := hQ
  linarith [h, hprod, hQ, h1.1, h2.1, h2.2]


set_option maxHeartbeats 4000000 in
/-- `sigma 3 (m+2) (m+1)` at the midpoint from below. -/
private theorem sigma_lo_right :
    (0.096316793861999 : ℝ) ≤ Wu04Integral.sigma 3 (35/8) (27/8) := by
  have hJ : (∫ v in (2 : ℝ)..(27/8 : ℝ), log v) = (27/8 : ℝ) * (log (27/8) - 1) - 2 * (log 2 - 1) := by
    have h := integral_log_mul_pow (a := (2 : ℝ)) (b := (27/8 : ℝ)) (by norm_num) (by norm_num) 0
    simpa using h
  have hlow := sigma_lower_bound (a := (3 : ℝ)) (b := (35/8 : ℝ)) (c := (27/8 : ℝ))
    (m := (43/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num, show (35/8 : ℝ) - 1 = 27/8 by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := (2 : ℝ)) (b := (27/8 : ℝ))
    (m := (43/16 : ℝ)) (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  rw [hJ] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have h1 := log_27_8_bounds
  have h2 := log_35_24_bounds
  have h3 := b9_log_two_tight
  have hprod : (1.216395324324491 : ℝ) * (0.377294231141468 : ℝ) ≤ log (27/8) * log (35/24) :=
    mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1])
  linarith [hlow, hprod, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]


/-- `sigma0` at the midpoint of the panel, from below. -/
private theorem sig0_lo_right : (0.1162815744873 : ℝ) ≤ Wu04Integral.sigma0 (19/8) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - Wu04Integral.sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hunf : Wu04Integral.sigma0 (19/8) =
      Wu04Integral.sigma 3 (35/8) (27/8) / (1 - Wu04Integral.sigma 3 5 4) := by
    unfold Wu04Integral.sigma0
    norm_num
  rw [hunf]
  have h2 : (0.096316793861999 : ℝ) / (165661317/200000000 : ℝ) ≤
      Wu04Integral.sigma 3 (35/8) (27/8) / (1 - Wu04Integral.sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hKpos]
    have hS := sigma_lo_right
    have ha : (0.096316793861999 : ℝ) * (1 - Wu04Integral.sigma 3 5 4) ≤
        (0.096316793861999 : ℝ) * (165661317/200000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hKhi (by norm_num)
    have hb : (0.096316793861999 : ℝ) * (165661317/200000000 : ℝ) ≤
        Wu04Integral.sigma 3 (35/8) (27/8) * (165661317/200000000 : ℝ) :=
      mul_le_mul_of_nonneg_right hS (by norm_num)
    linarith [ha, hb]
  refine le_trans ?_ h2
  norm_num


/-- `sigma0'` at the midpoint from above. -/
private theorem sigd_up_right :
    ((log ((19/8 + 2) / 3) / (19/8 + 1)) / (1 - Wu04Integral.sigma 3 5 4)) ≤
      (0.134963172664876 : ℝ) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (33132263/40000000 : ℝ) ≤ 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have h2 := log_35_24_bounds
  have he : ((19/8 : ℝ) + 2) / 3 = 35/24 := by norm_num
  have he2 : (19/8 : ℝ) + 1 = 27/8 := by norm_num
  rw [he, he2]
  have hnum : log (35/24) / (27/8) ≤ (0.377294231141470 : ℝ) / (27/8) :=
    div_le_div_of_nonneg_right h2.2 (by norm_num)
  have hpos : (0 : ℝ) < log (35/24) / (27/8) := by
    have hlr : (1 : ℝ) < 35/24 := by norm_num
    have := Real.log_pos hlr
    positivity
  have hstep : log (35/24) / (27/8) / (1 - Wu04Integral.sigma 3 5 4) ≤
      (0.377294231141470 : ℝ) / (27/8) / (33132263/40000000 : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_left (le_of_lt hpos)
      (by norm_num : (0:ℝ) < 33132263/40000000) hKlo) ?_
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  linarith [hstep]


set_option maxHeartbeats 1000000 in
/-- The lower bound for `sigma0''/2` on the panel. -/
private theorem Cbd_right :
    ∀ s ∈ Set.Icc (47/20 : ℝ) (12/5),
      2 * (0.020351221834656 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
  have hKpos : (0 : ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - Wu04Integral.sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hnb := log_22_15
  have he : ((12/5 : ℝ) + 2) / 3 = 22/15 := by norm_num
  have hNb : (0.389735020471166 : ℝ) ≤ 1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3) := by
    rw [he]
    linarith [hnb.2]
  have hX : (0 : ℝ) < 1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3) :=
    lt_of_lt_of_le (by norm_num) hNb
  have hC : 2 * (0.020351221834656 : ℝ) ≤
      ((1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3)) / (12/5 + 1) ^ 2) /
        (1 - Wu04Integral.sigma 3 5 4) := by
    have hb1 : (0 : ℝ) < (12/5 + 1) ^ 2 := by norm_num
    have hnonneg : (0 : ℝ) ≤ (1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3)) := hX.le
    have h1 : 2 * (0.020351221834656 : ℝ) ≤ (0.389735020471166 : ℝ) / (9.5752241226 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      norm_num
    have h2 : (0.389735020471166 : ℝ) / (9.5752241226 : ℝ) ≤
        (1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3)) / (9.5752241226 : ℝ) :=
      div_le_div_of_nonneg_right hNb (by norm_num)
    have h3 : (1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3)) / (9.5752241226 : ℝ) =
        ((1 / (12/5 + 2) * (12/5 + 1) - log ((12/5 + 2) / 3)) / (12/5 + 1) ^ 2) /
          (165661317/200000000 : ℝ) := by
      rw [show (9.5752241226 : ℝ) = (12/5 + 1) ^ 2 * (165661317/200000000) by norm_num, div_div]
    rw [h3] at h2
    refine le_trans (le_trans h1 h2) ?_
    exact div_le_div_of_nonneg_left (div_nonneg hnonneg hb1.le) hKpos hKhi
  exact sigma0_second_lower_b (by norm_num) (by norm_num) hX hC


set_option maxHeartbeats 2000000 in
/-- `∫ sigma0 t / t` on the panel from below, by the midpoint quadratic sandwich. -/
private theorem Isig_lo_right :
    (0.002447963579487 : ℝ) ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), Wu04Integral.sigma0 t / t := by
  have hL := log_48_47
  have he : log ((12/5) / (47/20)) = log (48/47) := by norm_num
  have hL0 : (12/5 : ℝ) - (47/20) ≤ (19/8 : ℝ) * log ((12/5) / (47/20)) := by
    rw [he]
    nlinarith [hL.1]
  have hmain := sigma0_mid_panel_div (a := (47/20 : ℝ)) (b := (12/5 : ℝ))
    (m := (19/8 : ℝ)) (A := (0.1162815744873 : ℝ)) (B := (0.134963172664876 : ℝ)) (C := (0.020351221834656 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) sig0_lo_right sigd_up_right
    Cbd_right hL0
  rw [he] at hmain
  have h1 : (0.1162815744873 : ℝ) * log (48/47) ≥ (0.1162815744873 : ℝ) * (0.021053409197832 : ℝ) :=
    mul_le_mul_of_nonneg_left hL.1 (by norm_num)
  have h2 : (0.134963172664876 : ℝ) * ((12/5 - 47/20) - (19/8) * (0.021053409197833 : ℝ)) ≤
      (0.134963172664876 : ℝ) * ((12/5 - 47/20) - (19/8) * log (48/47)) :=
    mul_le_mul_of_nonneg_left (by linarith [hL.2]) (by norm_num)
  have h3 : (0.020351221834656 : ℝ) * ((19/8) ^ 2 * log (48/47) - (19/8) * (12/5 - 47/20)) ≥
      (0.020351221834656 : ℝ) * ((19/8) ^ 2 * (0.021053409197832 : ℝ) - (19/8) * (12/5 - 47/20)) :=
    mul_le_mul_of_nonneg_left (by linarith [hL.1]) (by norm_num)
  linarith [hmain, h1, h2, h3]


set_option maxHeartbeats 2000000 in
/-- `∫ log u/(u+1)` on the reflection of the panel, from below. -/
private theorem P1_lo_right :
    (0.001952117033617 : ℝ) ≤ ∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (u + 1) := by
  have hJ : (∫ v in (53/50 : ℝ)..(111/100 : ℝ), log v) =
      (111/100 : ℝ) * (log (111/100) - 1) - (53/50 : ℝ) * (log (53/50) - 1) := by
    have h := integral_log_mul_pow (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
      (by norm_num) (by norm_num) 0
    simpa using h
  have hlow := (int_log_div_one_add_bdd (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
    (m := (217/200 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 6).2
  simp only [Finset.sum_range_succ] at hlow
  simp only [integral_log_mul_sub_pow (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
    (m := (217/200 : ℝ)) (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  rw [hJ] at hlow
  norm_num [Nat.choose] at hlow
  have h1 := log_53_50
  have h2 := log_111_100
  linarith [hlow, h1.1, h1.2, h2.1, h2.2]


set_option maxHeartbeats 2000000 in
/-- `∫ log u/(223/50 - u)` on the reflection of the panel, from above. -/
private theorem P2_hi_right :
    (∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (173/50 - u)) ≤ (0.001717375929249 : ℝ) := by
  have hJ : (∫ v in (53/50 : ℝ)..(111/100 : ℝ), log v) =
      (111/100 : ℝ) * (log (111/100) - 1) - (53/50 : ℝ) * (log (53/50) - 1) := by
    have h := integral_log_mul_pow (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
      (by norm_num) (by norm_num) 0
    simpa using h
  have hup := (int_log_div_affine_bdd (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
    (c := (173/50 : ℝ)) (m := (217/200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 6).1
  simp only [Finset.sum_range_succ] at hup
  simp only [integral_log_mul_sub_pow (a := (53/50 : ℝ)) (b := (111/100 : ℝ))
    (m := (217/200 : ℝ)) (by norm_num) (by norm_num)] at hup
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hup
  rw [hJ] at hup
  norm_num [Nat.choose] at hup
  have h1 := log_53_50
  have h2 := log_111_100
  linarith [hup, h1.1, h1.2, h2.1, h2.2]


/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 3 is interval integrable on the panel
`[23/10, 12/5]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 2) volume (23/10 : ℝ) (12/5 : ℝ) := by
  apply (LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 2).mono_set
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  rw [Set.uIcc_of_le (by norm_num)]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[23/10, 47/20]` of `a_{3,3}`:
quadrature value 0.012696403507, stated bound leaves 1.76e-08. MEDIUM. -/
theorem leaf_left :
    (6348192937/500000000000 : ℝ) ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), tableKernel 2 t := by

  have htk : (∫ t in (23/10 : ℝ)..(47/20 : ℝ), tableKernel 2 t) =
      ∫ t in (23/10 : ℝ)..(47/20 : ℝ), Wu04Functional.Xi2 (Wu04Functional.tableParams 2) t := by
    simp only [Wu04Table.tableKernel]
    norm_num
  rw [htk]
  rw [intervalIntegral.integral_congr_uIoo
    (f := fun t => Wu04Functional.Xi2 (Wu04Functional.tableParams 2) t)
    (g := fun t => (1/5) * (log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t) +
      4 * (log (t + 1) / t) + (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t) +
      log (173/50 - t) / (223/50 - t) - log (173/50 - t) / t))
    (fun t ht => by
      have hu : Set.uIoo (23/10 : ℝ) (47/20) = Set.Ioo (23/10 : ℝ) (47/20) :=
        Set.uIoo_of_le (by norm_num)
      rw [hu] at ht
      exact xi2_panel_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  rw [intervalIntegral.integral_const_mul]
  have hinner :
      (∫ t in (23/10 : ℝ)..(47/20 : ℝ),
        log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t) + 4 * (log (t + 1) / t) +
          (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t) +
          log (173/50 - t) / (223/50 - t) - log (173/50 - t) / t) =
      log (12800000000 / 407396143) *
          (∫ t in (23/10 : ℝ)..(47/20 : ℝ), Wu04Integral.sigma0 t / t) +
        4 * (∫ t in (23/10 : ℝ)..(47/20 : ℝ), log (t + 1) / t) +
        (-2 * log (7/5) - log (257/100) - log (187/100)) * log ((47/20) / (23/10)) +
        (∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (u + 1)) -
        (∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (173/50 - u)) := by
    have i1 : IntervalIntegrable (fun t : ℝ => log (12800000000 / 407396143) *
        (Wu04Integral.sigma0 t / t)) volume (23/10 : ℝ) (47/20) :=
      (sigma0_div_integrable (a := (23/10 : ℝ)) (b := (47/20)) (by norm_num) (by norm_num)).const_mul _
    have i2 : IntervalIntegrable (fun t : ℝ => 4 * (log (t + 1) / t)) volume
        (23/10 : ℝ) (47/20) :=
      (log_succ_div_integrable_exp (a := (23/10 : ℝ)) (b := (47/20)) (by norm_num) (by norm_num)).const_mul _
    have i3 : IntervalIntegrable (fun t : ℝ =>
        (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t)) volume
        (23/10 : ℝ) (47/20) :=
      (inv_integrable_exp (a := (23/10 : ℝ)) (b := (47/20)) (by norm_num) (by norm_num)).const_mul _
    have i4 : IntervalIntegrable (fun t : ℝ => log (173/50 - t) / (223/50 - t)) volume
        (23/10 : ℝ) (47/20) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      refine ContinuousOn.div ?_ ?_ ?_
      · refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_
        intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 173/50 - t)
      · exact continuousOn_const.sub continuousOn_id
      · intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 223/50 - t)
    have i5 : IntervalIntegrable (fun t : ℝ => log (173/50 - t) / t) volume
        (23/10 : ℝ) (47/20) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      refine ContinuousOn.div ?_ continuousOn_id ?_
      · refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_
        intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 173/50 - t)
      · intro t ht
        exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
    rw [integral_five (fun t => log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t))
      (fun t => 4 * (log (t + 1) / t))
      (fun t => (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t))
      (fun t => log (173/50 - t) / (223/50 - t))
      (fun t => log (173/50 - t) / t) i1 i2 i3 i4 i5]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    rw [int_log_ssub_one_add, int_log_ssub]
    norm_num
  rw [hinner]
  have hA : (3.447414413513769 : ℝ) ≤ log (12800000000 / 407396143) := A_lower
  have hK0 : (-2.242788803016054 : ℝ) ≤ -2 * log (7/5) - log (257/100) - log (187/100) := K0_lower
  have hK0np : -2 * log (7/5) - log (257/100) - log (187/100) ≤ 0 := K0_nonpos
  have hL := log_47_46
  simp only [show ((47/20) / (23/10) : ℝ) = (47/46) by norm_num]
  have t1 : (3.447414413513769 : ℝ) * (0.002356630944901 : ℝ) ≤
      log (12800000000 / 407396143) *
        (∫ t in (23/10 : ℝ)..(47/20 : ℝ), Wu04Integral.sigma0 t / t) :=
    mul_le_mul hA Isig_lo_left (by norm_num) (by linarith [hA])
  have t2 : 4 * (0.025838271138714 : ℝ) ≤ 4 * (∫ t in (23/10 : ℝ)..(47/20 : ℝ), log (t + 1) / t) :=
    mul_le_mul_of_nonneg_left IL_lo_left (by norm_num)
  have t3 : (-2.242788803016054 : ℝ) * (0.021506205220964 : ℝ) ≤
      (-2 * log (7/5) - log (257/100) - log (187/100)) * log (47/46) := by
    have h1 : (-2.242788803016054 : ℝ) * (0.021506205220964 : ℝ) ≤ (-2.242788803016054 : ℝ) * log (47/46) :=
      mul_le_mul_of_nonpos_left hL.2 (by norm_num)
    have h2 : (-2.242788803016054 : ℝ) * log (47/46) ≤
        (-2 * log (7/5) - log (257/100) - log (187/100)) * log (47/46) :=
      mul_le_mul_of_nonneg_right hK0 (le_trans (by linarith [hL.1]) (Real.log_nonneg (by norm_num)))
    linarith [h1, h2]
  have t4 : (0.002961863491869 : ℝ) - (0.002723346551241 : ℝ) ≤
      (∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (u + 1)) -
        (∫ u in (111/100 : ℝ)..(29/25 : ℝ), log u / (173/50 - u)) := by
    linarith [P1_lo_left, P2_hi_left]
  have hfin : (6348192937/500000000000 : ℝ) ≤ (1/5) * ((3.447414413513769 : ℝ) * (0.002356630944901 : ℝ) + 4 * (0.025838271138714 : ℝ) + (-2.242788803016054 : ℝ) * (0.021506205220964 : ℝ) + (0.002961863491869 : ℝ) - (0.002723346551241 : ℝ)) := by norm_num
  linarith [t1, t2, t3, t4, hfin]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[47/20, 12/5]` of `a_{3,3}`:
quadrature value 0.012777931758, stated bound leaves 1.76e-08. MEDIUM. -/
theorem leaf_right :
    (12777914127/1000000000000 : ℝ) ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), tableKernel 2 t := by

  have htk : (∫ t in (47/20 : ℝ)..(12/5 : ℝ), tableKernel 2 t) =
      ∫ t in (47/20 : ℝ)..(12/5 : ℝ), Wu04Functional.Xi2 (Wu04Functional.tableParams 2) t := by
    simp only [Wu04Table.tableKernel]
    norm_num
  rw [htk]
  rw [intervalIntegral.integral_congr_uIoo
    (f := fun t => Wu04Functional.Xi2 (Wu04Functional.tableParams 2) t)
    (g := fun t => (1/5) * (log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t) +
      4 * (log (t + 1) / t) + (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t) +
      log (173/50 - t) / (223/50 - t) - log (173/50 - t) / t))
    (fun t ht => by
      have hu : Set.uIoo (47/20 : ℝ) (12/5) = Set.Ioo (47/20 : ℝ) (12/5) :=
        Set.uIoo_of_le (by norm_num)
      rw [hu] at ht
      exact xi2_panel_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  rw [intervalIntegral.integral_const_mul]
  have hinner :
      (∫ t in (47/20 : ℝ)..(12/5 : ℝ),
        log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t) + 4 * (log (t + 1) / t) +
          (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t) +
          log (173/50 - t) / (223/50 - t) - log (173/50 - t) / t) =
      log (12800000000 / 407396143) *
          (∫ t in (47/20 : ℝ)..(12/5 : ℝ), Wu04Integral.sigma0 t / t) +
        4 * (∫ t in (47/20 : ℝ)..(12/5 : ℝ), log (t + 1) / t) +
        (-2 * log (7/5) - log (257/100) - log (187/100)) * log ((12/5) / (47/20)) +
        (∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (u + 1)) -
        (∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (173/50 - u)) := by
    have i1 : IntervalIntegrable (fun t : ℝ => log (12800000000 / 407396143) *
        (Wu04Integral.sigma0 t / t)) volume (47/20 : ℝ) (12/5) :=
      (sigma0_div_integrable (a := (47/20 : ℝ)) (b := (12/5)) (by norm_num) (by norm_num)).const_mul _
    have i2 : IntervalIntegrable (fun t : ℝ => 4 * (log (t + 1) / t)) volume
        (47/20 : ℝ) (12/5) :=
      (log_succ_div_integrable_exp (a := (47/20 : ℝ)) (b := (12/5)) (by norm_num) (by norm_num)).const_mul _
    have i3 : IntervalIntegrable (fun t : ℝ =>
        (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t)) volume
        (47/20 : ℝ) (12/5) :=
      (inv_integrable_exp (a := (47/20 : ℝ)) (b := (12/5)) (by norm_num) (by norm_num)).const_mul _
    have i4 : IntervalIntegrable (fun t : ℝ => log (173/50 - t) / (223/50 - t)) volume
        (47/20 : ℝ) (12/5) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      refine ContinuousOn.div ?_ ?_ ?_
      · refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_
        intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 173/50 - t)
      · exact continuousOn_const.sub continuousOn_id
      · intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 223/50 - t)
    have i5 : IntervalIntegrable (fun t : ℝ => log (173/50 - t) / t) volume
        (47/20 : ℝ) (12/5) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      refine ContinuousOn.div ?_ continuousOn_id ?_
      · refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_
        intro t ht
        exact ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 173/50 - t)
      · intro t ht
        exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
    rw [integral_five (fun t => log (12800000000 / 407396143) * (Wu04Integral.sigma0 t / t))
      (fun t => 4 * (log (t + 1) / t))
      (fun t => (-2 * log (7/5) - log (257/100) - log (187/100)) * (1 / t))
      (fun t => log (173/50 - t) / (223/50 - t))
      (fun t => log (173/50 - t) / t) i1 i2 i3 i4 i5]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    rw [int_log_ssub_one_add, int_log_ssub]
    norm_num
  rw [hinner]
  have hA : (3.447414413513769 : ℝ) ≤ log (12800000000 / 407396143) := A_lower
  have hK0 : (-2.242788803016054 : ℝ) ≤ -2 * log (7/5) - log (257/100) - log (187/100) := K0_lower
  have hK0np : -2 * log (7/5) - log (257/100) - log (187/100) ≤ 0 := K0_nonpos
  have hL := log_48_47
  simp only [show ((12/5) / (47/20) : ℝ) = (48/47) by norm_num]
  have t1 : (3.447414413513769 : ℝ) * (0.002447963579487 : ℝ) ≤
      log (12800000000 / 407396143) *
        (∫ t in (47/20 : ℝ)..(12/5 : ℝ), Wu04Integral.sigma0 t / t) :=
    mul_le_mul hA Isig_lo_right (by norm_num) (by linarith [hA])
  have t2 : 4 * (0.025608528748855 : ℝ) ≤ 4 * (∫ t in (47/20 : ℝ)..(12/5 : ℝ), log (t + 1) / t) :=
    mul_le_mul_of_nonneg_left IL_lo_right (by norm_num)
  have t3 : (-2.242788803016054 : ℝ) * (0.021053409197833 : ℝ) ≤
      (-2 * log (7/5) - log (257/100) - log (187/100)) * log (48/47) := by
    have h1 : (-2.242788803016054 : ℝ) * (0.021053409197833 : ℝ) ≤ (-2.242788803016054 : ℝ) * log (48/47) :=
      mul_le_mul_of_nonpos_left hL.2 (by norm_num)
    have h2 : (-2.242788803016054 : ℝ) * log (48/47) ≤
        (-2 * log (7/5) - log (257/100) - log (187/100)) * log (48/47) :=
      mul_le_mul_of_nonneg_right hK0 (le_trans (by linarith [hL.1]) (Real.log_nonneg (by norm_num)))
    linarith [h1, h2]
  have t4 : (0.001952117033617 : ℝ) - (0.001717375929249 : ℝ) ≤
      (∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (u + 1)) -
        (∫ u in (53/50 : ℝ)..(111/100 : ℝ), log u / (173/50 - u)) := by
    linarith [P1_lo_right, P2_hi_right]
  have hfin : (12777914127/1000000000000 : ℝ) ≤ (1/5) * ((3.447414413513769 : ℝ) * (0.002447963579487 : ℝ) + 4 * (0.025608528748855 : ℝ) + (-2.242788803016054 : ℝ) * (0.021053409197833 : ℝ) + (0.001952117033617 : ℝ) - (0.001717375929249 : ℝ)) := by norm_num
  linarith [t1, t2, t3, t4, hfin]

/-- `Burst9Matrix.entry_2_2` from the three leaves: additivity of the integral at `47/20`. -/
theorem entry_2_2_of_leaves : (candidateMatrixQ 2 2 : ℝ) ≤ integralMatrix 2 2 := by
  have hc : (candidateMatrixQ 2 2 : ℝ) = (254743/10000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 2 2 = ∫ t in (23/10 : ℝ)..(12/5 : ℝ), tableKernel 2 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 2) volume (23/10 : ℝ) (47/20 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 2) volume (47/20 : ℝ) (12/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (254743/10000000 : ℝ) ≤ (6348192937/500000000000 : ℝ) + (12777914127/1000000000000 : ℝ) := by norm_num
  linarith

end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_2
