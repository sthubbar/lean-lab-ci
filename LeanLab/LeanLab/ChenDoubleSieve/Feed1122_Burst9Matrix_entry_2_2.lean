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

open scoped Topology
open LeanLab.ChenDoubleSieve.Wu04Integral (sigma sigma0 logLower logUpper)
open LeanLab.ChenDoubleSieve.Wu04Functional

/-- `∫ 1/x dx = log (b/a)` on a positive interval. -/
private theorem int_one_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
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

/-! ## The `sigma` enclosure toolkit (verbatim from `Feed1122_Burst9Matrix_entry_5_0_p2_kit`) -/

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
  rw [intervalIntegral.integral_const_mul, int_one_div (by norm_num) hb]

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
        rw [intervalIntegral.integral_const_mul, int_one_div ha hab,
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
  rw [intervalIntegral.integral_const_mul, int_one_div ha hab]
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
    intervalIntegral.integral_const_mul, int_one_div ha hab]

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
    intervalIntegral.integral_const_mul, int_one_div (by linarith) hab, ← hsub]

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

/-! ## Exact integration of a quartic envelope -/

/-- The quartic envelope divided by `t` integrates in closed form. -/
private theorem integral_envelope {a b m X B C D E : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 +
        E * (t - m) ^ 4) / t) =
      (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log (b / a) +
        (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * (b - a) +
        (C - 3 * D * m + 6 * E * m ^ 2) * (b ^ 2 - a ^ 2) / 2 +
        (D - 4 * E * m) * (b ^ 3 - a ^ 3) / 3 + E * (b ^ 4 - a ^ 4) / 4 := by
  have hmem : ∀ t ∈ uIcc a b, 0 < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ => (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log s +
        (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * s +
        (C - 3 * D * m + 6 * E * m ^ 2) * s ^ 2 / 2 +
        (D - 4 * E * m) * s ^ 3 / 3 + E * s ^ 4 / 4)
        ((X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 + E * (t - m) ^ 4) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    have hl : HasDerivAt (fun s : ℝ => (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log s)
        ((X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul _
    have h1 : HasDerivAt (fun s : ℝ => (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * s)
        ((B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * 1) t :=
      (hasDerivAt_id t).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => (C - 3 * D * m + 6 * E * m ^ 2) * s ^ 2 / 2)
        ((C - 3 * D * m + 6 * E * m ^ 2) * (2 * t ^ (2 - 1) * 1) / 2) t :=
      (((hasDerivAt_id t).pow 2).const_mul _).div_const 2
    have h3 : HasDerivAt (fun s : ℝ => (D - 4 * E * m) * s ^ 3 / 3)
        ((D - 4 * E * m) * (3 * t ^ (3 - 1) * 1) / 3) t :=
      (((hasDerivAt_id t).pow 3).const_mul _).div_const 3
    have h4 : HasDerivAt (fun s : ℝ => E * s ^ 4 / 4) (E * (4 * t ^ (4 - 1) * 1) / 4) t :=
      (((hasDerivAt_id t).pow 4).const_mul _).div_const 4
    have hmain := (((hl.add h1).add h2).add h3).add h4
    refine hmain.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ =>
      (X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 + E * (t - m) ^ 4) / t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [log_div (ne_of_gt (hmem b (right_mem_uIcc))) (ne_of_gt (hmem a (left_mem_uIcc)))]
  ring

/-! ## Cubic Taylor bound with a Lagrange remainder -/

/-- The derivative of a shifted quartic. -/
private theorem hasDerivAt_shift4 (A B C D E c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2 + D * (y - c) ^ 3 +
        E * (y - c) ^ 4)
      (B + 2 * C * (s - c) + 3 * D * (s - c) ^ 2 + 4 * E * (s - c) ^ 3) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have e3 : HasDerivAt (fun y : ℝ => D * (y - c) ^ 3) (D * (3 * (s - c) ^ (3 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 3).const_mul D
  have e4 : HasDerivAt (fun y : ℝ => E * (y - c) ^ 4) (E * (4 * (s - c) ^ (4 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 4).const_mul E
  have h := (((e0.add e1).add e2).add e3).add e4
  refine h.congr_deriv ?_
  ring

/-- The derivative of a shifted cubic. -/
private theorem hasDerivAt_shift3 (A B C D c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2 + D * (y - c) ^ 3)
      (B + 2 * C * (s - c) + 3 * D * (s - c) ^ 2) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have e3 : HasDerivAt (fun y : ℝ => D * (y - c) ^ 3) (D * (3 * (s - c) ^ (3 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 3).const_mul D
  have h := ((e0.add e1).add e2).add e3
  refine h.congr_deriv ?_
  ring

/-- The derivative of a shifted quadratic. -/
private theorem hasDerivAt_shift2 (A B C c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2) (B + 2 * C * (s - c)) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have h := (e0.add e1).add e2
  refine h.congr_deriv ?_
  ring

/-- The derivative of a shifted linear function. -/
private theorem hasDerivAt_shift1 (A B c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c)) B s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have h := e0.add e1
  refine h.congr_deriv ?_
  ring

/-- A function with nonnegative derivative on `(c,d)` and value `0` at the left endpoint is
nonnegative. -/
private theorem sign_ge_of_left {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hpos : ∀ s ∈ Ioo c d, 0 ≤ g1 s)
    (hc : g c = 0) : ∀ s ∈ Icc c d, 0 ≤ g s := by
  have hmono : MonotoneOn g (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
      exact hpos s hs
  intro s hs
  have h := hmono (left_mem_Icc.mpr hcd.le) hs (mem_Icc.mp hs).1
  linarith [hc]

/-- A function with nonnegative derivative on `(c,d)` and value `0` at the right endpoint is
nonpositive. -/
private theorem sign_le_of_right {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hpos : ∀ s ∈ Ioo c d, 0 ≤ g1 s)
    (hd : g d = 0) : ∀ s ∈ Icc c d, g s ≤ 0 := by
  have hmono : MonotoneOn g (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
      exact hpos s hs
  intro s hs
  have h := hmono hs (right_mem_Icc.mpr hcd.le) (mem_Icc.mp hs).2
  linarith [hd]

/-- A function with nonpositive derivative on `(c,d)` and value `0` at the right endpoint is
nonnegative. -/
private theorem sign_ge_of_right {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hneg : ∀ s ∈ Ioo c d, g1 s ≤ 0)
    (hd : g d = 0) : ∀ s ∈ Icc c d, 0 ≤ g s := by
  have hmono : MonotoneOn (fun y : ℝ => -g y) (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).neg.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).neg.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hd : deriv (fun y : ℝ => -g y) s = -(g1 s) :=
        (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).neg.deriv
      rw [hd]
      linarith [hneg s hs]
  intro s hs
  have h := hmono hs (right_mem_Icc.mpr hcd.le) (mem_Icc.mp hs).2
  have h3 : (fun y : ℝ => -g y) s ≤ (fun y : ℝ => -g y) d := h
  simp only [Pi.neg_apply] at h3
  linarith

/-- **Cubic Taylor bound with a Lagrange remainder.** If `F` has four derivatives on `[a,b]` with
witnesses `F1, F2, F3, F4` and `L ≤ F4` there, then `F` dominates its cubic Taylor polynomial at
the interior point `m` plus `L/24 (t-m)^4` on the whole interval. -/
private theorem taylor_cubic_lower {F F1 F2 F3 F4 : ℝ → ℝ} {a b m L : ℝ}
    (hab : a < b) (ham : a < m) (hmb : m < b)
    (d1 : ∀ t ∈ Icc a b, HasDerivAt F (F1 t) t)
    (d2 : ∀ t ∈ Icc a b, HasDerivAt F1 (F2 t) t)
    (d3 : ∀ t ∈ Icc a b, HasDerivAt F2 (F3 t) t)
    (d4 : ∀ t ∈ Icc a b, HasDerivAt F3 (F4 t) t)
    (hL : ∀ t ∈ Icc a b, L ≤ F4 t) :
    ∀ t ∈ Icc a b,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
  have hD0 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F y - (F m + F1 m * (y - m) + F2 m / 2 * (y - m) ^ 2 +
        F3 m / 6 * (y - m) ^ 3 + L / 24 * (y - m) ^ 4))
      (F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
        4 * (L / 24) * (s - m) ^ 3)) s := by
    intro s hs
    exact (d1 s hs).sub (hasDerivAt_shift4 (F m) (F1 m) (F2 m / 2) (F3 m / 6) (L / 24) m s)
  have hD1 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F1 y - (F1 m + 2 * (F2 m / 2) * (y - m) + 3 * (F3 m / 6) * (y - m) ^ 2 +
        4 * (L / 24) * (y - m) ^ 3))
      (F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2)) s := by
    intro s hs
    have h := (d2 s hs).sub (hasDerivAt_shift3 (F1 m) (2 * (F2 m / 2)) (3 * (F3 m / 6))
      (4 * (L / 24)) m s)
    refine h.congr_deriv ?_
    ring
  have hD2 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F2 y - (F2 m + 2 * (F3 m / 2) * (y - m) + 3 * (L / 6) * (y - m) ^ 2))
      (F3 s - (F3 m + 2 * (L / 2) * (s - m))) s := by
    intro s hs
    have h := (d3 s hs).sub (hasDerivAt_shift2 (F2 m) (2 * (F3 m / 2)) (3 * (L / 6)) m s)
    refine h.congr_deriv ?_
    ring
  have hD3 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F3 y - (F3 m + 2 * (L / 2) * (y - m))) (F4 s - L) s := by
    intro s hs
    have h := (d4 s hs).sub (hasDerivAt_shift1 (F3 m) (2 * (L / 2)) m s)
    refine h.congr_deriv ?_
    ring
  have step3 : ∀ s ∈ Icc a b, 0 ≤ F4 s - L := fun s hs => by linarith [hL s hs]
  have hsubR : ∀ s ∈ Icc m b, s ∈ Icc a b := fun s hs =>
    ⟨le_trans ham.le (mem_Icc.mp hs).1, (mem_Icc.mp hs).2⟩
  have hsubL : ∀ s ∈ Icc a m, s ∈ Icc a b := fun s hs =>
    ⟨(mem_Icc.mp hs).1, le_trans (mem_Icc.mp hs).2 hmb.le⟩
  have right : ∀ t ∈ Icc m b,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
    intro t ht
    have s3 : ∀ s ∈ Icc m b, 0 ≤ F3 s - (F3 m + 2 * (L / 2) * (s - m)) :=
      sign_ge_of_left hmb (fun s hs => hD3 s (hsubR s hs))
        (fun s hs => step3 s (hsubR s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)) (by ring)
    have s2 : ∀ s ∈ Icc m b,
        0 ≤ F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2) :=
      sign_ge_of_left hmb (fun s hs => hD2 s (hsubR s hs))
        (fun s hs => s3 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have s1 : ∀ s ∈ Icc m b,
        0 ≤ F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
          4 * (L / 24) * (s - m) ^ 3) :=
      sign_ge_of_left hmb (fun s hs => hD1 s (hsubR s hs))
        (fun s hs => s2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have h := sign_ge_of_left hmb (fun s hs => hD0 s (hsubR s hs))
      (fun s hs => s1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring) t ht
    linarith
  have left : ∀ t ∈ Icc a m,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
    intro t ht
    have s3le : ∀ s ∈ Icc a m, F3 s - (F3 m + 2 * (L / 2) * (s - m)) ≤ 0 :=
      sign_le_of_right ham (fun s hs => hD3 s (hsubL s hs))
        (fun s hs => step3 s (hsubL s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)) (by ring)
    have s2 : ∀ s ∈ Icc a m,
        0 ≤ F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2) :=
      sign_ge_of_right ham (fun s hs => hD2 s (hsubL s hs))
        (fun s hs => s3le s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have s1le : ∀ s ∈ Icc a m,
        F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
          4 * (L / 24) * (s - m) ^ 3) ≤ 0 :=
      sign_le_of_right ham (fun s hs => hD1 s (hsubL s hs))
        (fun s hs => s2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have h := sign_ge_of_right ham (fun s hs => hD0 s (hsubL s hs))
      (fun s hs => s1le s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring) t ht
    linarith
  intro t ht
  rcases le_total m t with hmt | htm
  · exact right t ⟨hmt, (mem_Icc.mp ht).2⟩
  · exact left t ⟨(mem_Icc.mp ht).1, htm⟩


/-! ## Numerical enclosures -/

private theorem log_133_40_bounds :
    (1.20146967400213659 : ℝ) ≤ log (133/40) ∧ log (133/40) ≤ (1.2014696741421366 : ℝ) := by
  have h1 : log (133/40 : ℝ) = log (2 ^ 4) + log (5⁻¹) + log (133/128) := by
    rw [show (133/40 : ℝ) = 2 ^ 4 * (5⁻¹) * (133/128) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (133/40 : ℝ) = 4 * log 2 - log 5 + log (133/128 : ℝ) := by
    rw [h1, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := (133/128 : ℝ)) (x := (5/261 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1, log_five_bounds.2]
  · rw [hkey]; linarith [h.2, log_two_bounds.2, log_five_bounds.1]

private theorem log_173_120_bounds :
    (0.36579985170756857 : ℝ) ≤ log (173/120) ∧ log (173/120) ≤ (0.36579985172756858 : ℝ) := by
  have h1 : log (173/120 : ℝ) = log 3 + log (2⁻¹) + log (173/180) := by
    rw [show (173/120 : ℝ) = 3 * (2⁻¹) * (173/180) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h2 : log (180/173 : ℝ) = -log (173/180) := by
    have e : (180/173 : ℝ) = (173/180)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hkey : log (173/120 : ℝ) = log 3 - log 2 - log (180/173 : ℝ) := by
    rw [h1, h2, Real.log_inv]
    ring
  have h := log_enclosure (y := (180/173 : ℝ)) (x := (7/353 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.2, log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [h.1, log_three_bounds.2, log_two_bounds.1]

private theorem log_111_100_bounds :
    (0.10436001530785826 : ℝ) ≤ log (111/100) ∧ log (111/100) ≤ (0.10436001535785949 : ℝ) := by
  have h1 : log (111/100 : ℝ) = log (3 ^ 2) + log ((2 ^ 3)⁻¹) + log (74/75) := by
    rw [show (111/100 : ℝ) = 3 ^ 2 * ((2 ^ 3)⁻¹) * (74/75) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h2 : log (75/74 : ℝ) = -log (74/75) := by
    have e : (75/74 : ℝ) = (74/75)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hkey : log (111/100 : ℝ) = 2 * log 3 - 3 * log 2 - log (75/74 : ℝ) := by
    rw [h1, h2, Real.log_pow, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (75/74 : ℝ)) (x := (1/149 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · rw [hkey]; linarith [h.2, log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [h.1, log_three_bounds.2, log_two_bounds.1]

private theorem log_27_8_bounds :
    (1.2163953243 : ℝ) ≤ log (27/8) ∧ log (27/8) ≤ (1.21639532436 : ℝ) := by
  have h1 : log (27/8 : ℝ) = log (3 ^ 3) + log ((2 ^ 3)⁻¹) := by
    rw [show (27/8 : ℝ) = 3 ^ 3 * ((2 ^ 3)⁻¹) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (27/8 : ℝ) = 3 * log 3 - 3 * log 2 := by
    rw [h1, Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    ring
  constructor
  · rw [hkey]; linarith [log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [log_three_bounds.2, log_two_bounds.1]

private theorem log_35_24_bounds :
    (0.37729423113311515 : ℝ) ≤ log (35/24) ∧ log (35/24) ≤ (0.3772942311533351 : ℝ) := by
  have h1 : log (35/24 : ℝ) = log 3 + log (2⁻¹) + log (35/36) := by
    rw [show (35/24 : ℝ) = 3 * (2⁻¹) * (35/36) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h2 : log (36/35 : ℝ) = -log (35/36) := by
    have e : (36/35 : ℝ) = (35/36)⁻¹ := by norm_num
    rw [e, Real.log_inv]
  have hkey : log (35/24 : ℝ) = log 3 - log 2 - log (36/35 : ℝ) := by
    rw [h1, h2, Real.log_inv]
    ring
  have h := log_enclosure (y := (36/35 : ℝ)) (x := (1/71 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · rw [hkey]; linarith [h.2, log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [h.1, log_three_bounds.2, log_two_bounds.1]

private theorem log_217_200_bounds :
    (0.08157998699242277 : ℝ) ≤ log (217/200) ∧ log (217/200) ≤ (0.08157998699242382 : ℝ) := by
  have h := log_enclosure (y := (217/200 : ℝ)) (x := (17/417 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · linarith [h.1]
  · linarith [h.2]

private theorem log_c_bounds :
    (3.44741441346404411 : ℝ) ≤ log (1024 / (3259169144/100000000)) ∧
      log (1024 / (3259169144/100000000)) ≤ (3.44741441351404412 : ℝ) := by
  have h1 : log (1024 / (3259169144/100000000) : ℝ) =
      log (2 ^ 5) + log ((407396143/400000000)⁻¹) := by
    rw [show (1024 / (3259169144/100000000) : ℝ) = 2 ^ 5 * ((407396143/400000000)⁻¹)
      by norm_num, Real.log_mul (by positivity) (by positivity)]
  have hkey : log (1024 / (3259169144/100000000) : ℝ) =
      5 * log 2 - log (407396143/400000000 : ℝ) := by
    rw [h1, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := (407396143/400000000 : ℝ)) (x := (7396143/807396143 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · rw [hkey]; linarith [h.2, log_two_bounds.1]
  · rw [hkey]; linarith [h.1, log_two_bounds.2]

private theorem log_const_bounds :
    (2.24278880298621253 : ℝ) ≤ log (9419564/1000000) ∧ log (9419564/1000000) ≤ (2.24278880301622662 : ℝ) := by
  have h1 : log (9419564/1000000 : ℝ) = log (2 ^ 3) + log (11774455/10000000) := by
    rw [show (9419564/1000000 : ℝ) = 2 ^ 3 * (11774455/10000000) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (9419564/1000000 : ℝ) = 3 * log 2 + log (11774455/10000000 : ℝ) := by
    rw [h1, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (11774455/10000000 : ℝ)) (x := (354891/4354891 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

private theorem log_47_46_bounds :
    (0.02150620522095883 : ℝ) ≤ log (47/46) ∧ log (47/46) ≤ (0.02150620522099209 : ℝ) := by
  have h := log_enclosure (y := (47/46 : ℝ)) (x := (1/93 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

private theorem sig_lo_1 : (0.09077125871578015 : ℝ) ≤ sigma 3 (173/40) (133/40) := by
  have h := sigma_lower_bound (a := 3) (b := (173/40)) (c := (133/40)) (m := (213/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((173/40) : ℝ) - 1 = (133/40) by norm_num] at h
  rw [show ((173/40) : ℝ) / 3 = (173/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (133/40)) (m := (213/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_133_40_bounds
  have hB := log_173_120_bounds
  have hAB1 : (1.20146967400213659 * 0.36579985170756857 : ℝ) ≤ log (133/40) * 0.36579985170756857 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 0.36579985170756857)
  have hAB2 : log (133/40) * 0.36579985170756857 ≤ log (133/40) * log (173/120) :=
    mul_le_mul_of_nonneg_left hB.1 (le_trans (by norm_num : (0 : ℝ) ≤ 1.20146967400213659) hA.1)
  have hAB : (1.20146967400213659 * 0.36579985170756857 : ℝ) ≤ log (133/40) * log (173/120) := le_trans hAB1 hAB2
  have hu : (-7892744134507209344704648623361/5410520038285533346393726029720 * 1.2014696741421366 : ℝ) ≤ -7892744134507209344704648623361/5410520038285533346393726029720 * log (133/40) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : (-7892744134507209344704648623361/5410520038285533346393726029720 : ℝ) ≤ 0)
  have hv : (1034875920885796800176447706134/946841006699968335618902055201 * 0.69314718055 : ℝ) ≤ 1034875920885796800176447706134/946841006699968335618902055201 * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ (1034875920885796800176447706134/946841006699968335618902055201 : ℝ))
  have hnum : (0.09077125871578015 : ℝ) ≤ 1.20146967400213659 * 0.36579985170756857 + -7892744134507209344704648623361/5410520038285533346393726029720 * 1.2014696741421366 + 1034875920885796800176447706134/946841006699968335618902055201 * 0.69314718055 + 84822737363094209356862940863470007/131232163528615611316779824850858600 :=
    by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig_hi_1 : sigma 3 (173/40) (133/40) ≤ (0.09077126481150583 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (173/40)) (c := (133/40)) (m := (213/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((173/40) : ℝ) - 1 = (133/40) by norm_num] at h
  rw [show ((173/40) : ℝ) / 3 = (173/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (133/40)) (m := (213/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_133_40_bounds
  have hB := log_173_120_bounds
  have hAB1 : log (133/40) * log (173/120) ≤ 1.2014696741421366 * log (173/120 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.36579985170756857) hB.1)
  have hAB2 : 1.2014696741421366 * log (173/120 : ℝ) ≤ (1.2014696741421366 * 0.36579985172756858 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0 : ℝ) ≤ 1.2014696741421366)
  have hAB : log (133/40) * log (173/120) ≤ (1.2014696741421366 * 0.36579985172756858 : ℝ) := le_trans hAB1 hAB2
  have hu : -1578548810628722391335110156979/1082104007657106669278745205944 * log (133/40) ≤ (-1578548810628722391335110156979/1082104007657106669278745205944 * 1.20146967400213659 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : (-1578548810628722391335110156979/1082104007657106669278745205944 : ℝ) ≤ 0)
  have hv : 1034875912321207601436542670506/946841006699968335618902055201 * log 2 ≤ (1034875912321207601436542670506/946841006699968335618902055201 * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ (1034875912321207601436542670506/946841006699968335618902055201 : ℝ))
  have hnum : 1.2014696741421366 * 0.36579985172756858 + -1578548810628722391335110156979/1082104007657106669278745205944 * 1.20146967400213659 + 1034875912321207601436542670506/946841006699968335618902055201 * 0.69314718056 + 84822736576672217655568010729517977/131232163528615611316779824850858600 ≤ (0.09077126481150583 : ℝ) :=
    by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_1 : (0.10958654725143848759 : ℝ) ≤ sigma0 (93/40) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.09077125871578015 : ℝ) ≤ sigma 3 ((93/40 : ℝ) + 2) ((93/40 : ℝ) + 1) := by
    rw [show (93/40 : ℝ) + 2 = 173/40 by norm_num,
      show (93/40 : ℝ) + 1 = 133/40 by norm_num]
    exact sig_lo_1
  have hspos : (0 : ℝ) ≤ (0.09077125871578015 : ℝ) := by norm_num
  have h1 : (0.10958654725143848759 : ℝ) ≤ (0.09077125871578015 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.09077125871578015 : ℝ) / (0.828306585 : ℝ) ≤ (0.09077125871578015 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.09077125871578015 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((93/40 : ℝ) + 2) ((93/40 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_1 : sigma0 (93/40) ≤ (0.10958655593372034986 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((93/40 : ℝ) + 2) ((93/40 : ℝ) + 1) ≤ (0.09077126481150583 : ℝ) := by
    rw [show (93/40 : ℝ) + 2 = 173/40 by norm_num,
      show (93/40 : ℝ) + 1 = 133/40 by norm_num]
    exact sig_hi_1
  have hspos : (0 : ℝ) ≤ (0.09077126481150583 : ℝ) := by norm_num
  have h1 : sigma 3 ((93/40 : ℝ) + 2) ((93/40 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.09077126481150583 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.09077126481150583 : ℝ) / (1 - sigma 3 5 4) ≤ (0.09077126481150583 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.09077126481150583 : ℝ) / (0.828306575 : ℝ) ≤ (0.10958655593372034986 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig_lo_2 : (0.09631678952299236 : ℝ) ≤ sigma 3 (35/8) (27/8) := by
  have h := sigma_lower_bound (a := 3) (b := (35/8)) (c := (27/8)) (m := (43/16))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((35/8) : ℝ) - 1 = (27/8) by norm_num] at h
  rw [show ((35/8) : ℝ) / 3 = (35/24 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (27/8)) (m := (43/16))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_27_8_bounds
  have hB := log_35_24_bounds
  have hAB1 : (1.2163953243 * 0.37729423113311515 : ℝ) ≤ log (27/8) * 0.37729423113311515 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 0.37729423113311515)
  have hAB2 : log (27/8) * 0.37729423113311515 ≤ log (27/8) * log (35/24) :=
    mul_le_mul_of_nonneg_left hB.1 (le_trans (by norm_num : (0 : ℝ) ≤ 1.2163953243) hA.1)
  have hAB : (1.2163953243 * 0.37729423113311515 : ℝ) ≤ log (27/8) * log (35/24) := le_trans hAB1 hAB2
  have hu : (-27307967673652283064303/18576027281958511077944 * 1.21639532436 : ℝ) ≤ -27307967673652283064303/18576027281958511077944 * log (27/8) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : (-27307967673652283064303/18576027281958511077944 : ℝ) ≤ 0)
  have hv : (114183785604706302441554/104490153461016624813435 * 0.69314718055 : ℝ) ≤ 114183785604706302441554/104490153461016624813435 * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ (114183785604706302441554/104490153461016624813435 : ℝ))
  have hnum : (0.09631678952299236 : ℝ) ≤ 1.2163953243 * 0.37729423113311515 + -27307967673652283064303/18576027281958511077944 * 1.21639532436 + 114183785604706302441554/104490153461016624813435 * 0.69314718055 + 15992976232101158129252603/23937744247432899502714200 :=
    by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig_hi_2 : sigma 3 (35/8) (27/8) ≤ (0.09631679814686683 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (35/8)) (c := (27/8)) (m := (43/16))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((35/8) : ℝ) - 1 = (27/8) by norm_num] at h
  rw [show ((35/8) : ℝ) / 3 = (35/24 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (27/8)) (m := (43/16))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_27_8_bounds
  have hB := log_35_24_bounds
  have hAB1 : log (27/8) * log (35/24) ≤ 1.21639532436 * log (35/24 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.37729423113311515) hB.1)
  have hAB2 : 1.21639532436 * log (35/24 : ℝ) ≤ (1.21639532436 * 0.3772942311533351 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0 : ℝ) ≤ 1.21639532436)
  have hAB : log (27/8) * log (35/24) ≤ (1.21639532436 * 0.3772942311533351 : ℝ) := le_trans hAB1 hAB2
  have hu : -27307967278210307597457/18576027281958511077944 * log (27/8) ≤ (-27307967278210307597457/18576027281958511077944 * 1.2163953243 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : (-27307967278210307597457/18576027281958511077944 : ℝ) ≤ 0)
  have hv : 114183784286566384218734/104490153461016624813435 * log 2 ≤ (114183784286566384218734/104490153461016624813435 * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ (114183784286566384218734/104490153461016624813435 : ℝ))
  have hnum : 1.21639532436 * 0.3772942311533351 + -27307967278210307597457/18576027281958511077944 * 1.2163953243 + 114183784286566384218734/104490153461016624813435 * 0.69314718056 + 15992976024494121009158453/23937744247432899502714200 ≤ (0.09631679814686683 : ℝ) :=
    by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_2 : (0.11628156924889394667 : ℝ) ≤ sigma0 (19/8) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.09631678952299236 : ℝ) ≤ sigma 3 ((19/8 : ℝ) + 2) ((19/8 : ℝ) + 1) := by
    rw [show (19/8 : ℝ) + 2 = 35/8 by norm_num,
      show (19/8 : ℝ) + 1 = 27/8 by norm_num]
    exact sig_lo_2
  have hspos : (0 : ℝ) ≤ (0.09631678952299236 : ℝ) := by norm_num
  have h1 : (0.11628156924889394667 : ℝ) ≤ (0.09631678952299236 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.09631678952299236 : ℝ) / (0.828306585 : ℝ) ≤ (0.09631678952299236 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.09631678952299236 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((19/8 : ℝ) + 2) ((19/8 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_2 : sigma0 (19/8) ≤ (0.11628158106419332722 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((19/8 : ℝ) + 2) ((19/8 : ℝ) + 1) ≤ (0.09631679814686683 : ℝ) := by
    rw [show (19/8 : ℝ) + 2 = 35/8 by norm_num,
      show (19/8 : ℝ) + 1 = 27/8 by norm_num]
    exact sig_hi_2
  have hspos : (0 : ℝ) ≤ (0.09631679814686683 : ℝ) := by norm_num
  have h1 : sigma 3 ((19/8 : ℝ) + 2) ((19/8 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.09631679814686683 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.09631679814686683 : ℝ) / (1 - sigma 3 5 4) ≤ (0.09631679814686683 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.09631679814686683 : ℝ) / (0.828306575 : ℝ) ≤ (0.11628158106419332722 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

/-! ## The reduced kernel `F t` of `tableKernel 2` and its derivatives -/

private theorem deriv_shift_log (a t : ℝ) (h : 0 < a - t) :
    HasDerivAt (fun s : ℝ => log (a - s)) (-1 / (a - t)) t := by
  have hh : HasDerivAt (fun s : ℝ => a - s) (-1) t := (hasDerivAt_id t).const_sub a
  have h2 := hh.log (ne_of_gt h)
  simpa using h2

private theorem deriv_shift_inv (a t : ℝ) (h : a - t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (a - s)) (1 / (a - t) ^ 2) t := by
  have hh : HasDerivAt (fun s : ℝ => a - s) (-1) t := (hasDerivAt_id t).const_sub a
  have h3 := (hasDerivAt_const t (1 : ℝ)).div hh h
  refine h3.congr_deriv ?_
  field_simp
  ring

private theorem deriv_inv_add (c t : ℝ) (h : t + c ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (s + c)) (-1 / (t + c) ^ 2) t := by
  have hh : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have h3 := (hasDerivAt_const t (1 : ℝ)).div hh h
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- The reduced kernel `F` of `tableKernel 2` on `[23/10, 12/5]`. -/
private theorem ker_hasDerivAt {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 12/5) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (346/100 - s) + (446/100) * (log (346/100 - s) / (446/100 - s)) -
        log (9419564/1000000))
      (log (1024 / (3259169144/100000000)) * (log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4) +
        4 / (t + 1) + 2 / (346/100 - t) +
        (446/100) * (-1 / ((346/100 - t) * (446/100 - t)) +
          log (346/100 - t) / (446/100 - t) ^ 2)) t := by
  have hu : (0 : ℝ) < 346/100 - t := by linarith
  have hw : (0 : ℝ) < 446/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (346/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (446/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s)
      (log (1024 / (3259169144/100000000)) *
        ((log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4))) t :=
    (sigma0_hasDerivAt ht hK).const_mul _
  have hlog1 : HasDerivAt (fun s : ℝ => log (s + 1)) (1 / (t + 1)) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 := hh.log h1
    simpa using h2
  have hB : HasDerivAt (fun s : ℝ => 4 * log (s + 1)) (4 * (1 / (t + 1))) t := hlog1.const_mul 4
  have h3 : HasDerivAt (fun s : ℝ => 2 * log (346/100 - s)) (2 * (-1 / (346/100 - t))) t :=
    (deriv_shift_log (346/100) t hu).const_mul 2
  have hlogu : HasDerivAt (fun s : ℝ => log (346/100 - s)) (-1 / (346/100 - t)) t :=
    deriv_shift_log (346/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 446/100 - s) (-1) t := (hasDerivAt_id t).const_sub (446/100)
  have hq : HasDerivAt (fun s : ℝ => log (346/100 - s) / (446/100 - s))
      (((-1 / (346/100 - t)) * (446/100 - t) - log (346/100 - t) * (-1)) /
        (446/100 - t) ^ 2) t := hlogu.div hws (ne_of_gt hw)
  have hD : HasDerivAt (fun s : ℝ => (446/100) * (log (346/100 - s) / (446/100 - s)))
      ((446/100) * (((-1 / (346/100 - t)) * (446/100 - t) - log (346/100 - t) * (-1)) /
        (446/100 - t) ^ 2)) t := hq.const_mul _
  have hE : HasDerivAt (fun _ : ℝ => log (9419564/1000000)) 0 t := hasDerivAt_const t _
  have hmain := ((((hA.add hB).sub h3).add hD).sub hE)
  refine hmain.congr_deriv ?_
  field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hw']
  ring

/-- `d/dt log((t+2)/3) = 1/(t+2)`. -/
private theorem deriv_log_third {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => log ((s + 2) / 3)) (1 / (t + 2)) t := by
  have hid : HasDerivAt (fun s : ℝ => (s + 2) / 3) (1 / 3) t := by
    have h := ((hasDerivAt_id t).add_const 2).div_const 3
    simpa using h
  have h := hid.log (by positivity : ((t + 2) / 3 : ℝ) ≠ 0)
  have hv : (1 / 3) / ((t + 2) / 3) = 1 / (t + 2) := by
    field_simp
  rw [hv] at h
  exact h

/-- Second derivative of `sigma 3 (t+2) (t+1)`. -/
private theorem deriv_S2 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => (1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2)
      (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
        2 * log ((t + 2) / 3) / (t + 1) ^ 3) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (t + 2 : ℝ) ≠ 0 := by positivity
  have hp := (deriv_inv_add 2 t (by positivity : (t + 2 : ℝ) ≠ 0)).mul
    ((hasDerivAt_id t).add_const 1)
  have hN := hp.sub (deriv_log_third ht)
  have hD := ((hasDerivAt_id t).add_const 1).pow 2
  have h := hN.div hD (pow_ne_zero 2 h1)
  have z1 : (1 + 2 * t + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + 2 * t + t ^ 2 : ℝ) = (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have z2 : (4 + 4 * t + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + 4 * t + t ^ 2 : ℝ) = (t + 2) ^ 2 := by ring
    rw [e]; positivity
  have z3 : (1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 : ℝ) = (t + 1) ^ 4 := by ring
    rw [e]; positivity
  convert h using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [h1, h2, z1, z2, z3]
    ring

/-- Third derivative of `sigma 3 (t+2) (t+1)`. -/
private theorem deriv_S3 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => 1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
        2 * log ((s + 2) / 3) / (s + 1) ^ 3)
      (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
        3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
        6 * log ((t + 2) / 3) / (t + 1) ^ 4) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (t + 2 : ℝ) ≠ 0 := by positivity
  have ha2 := ((hasDerivAt_id t).add_const 2).pow 2
  have hb2 := ((hasDerivAt_id t).add_const 1).pow 2
  have hb3 := ((hasDerivAt_id t).add_const 1).pow 3
  have hA := ha2.mul hb2
  have hB := ((hasDerivAt_id t).add_const 2).mul hb2
  have hT1 := (hasDerivAt_const t (1 : ℝ)).div hA (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h1))
  have hT2 := (hasDerivAt_const t (3 : ℝ)).div hB (mul_ne_zero h2 (pow_ne_zero 2 h1))
  have hT3 := (deriv_log_third ht).const_mul 2 |>.div hb3 (pow_ne_zero 3 h1)
  have hmain := (hT1.sub hT2).add hT3
  have y1 : ((1) * t ^ 8 + (12) * t ^ 7 + (62) * t ^ 6 + (180) * t ^ 5 + (321) * t ^ 4 + (360) * t ^ 3 + (248) * t ^ 2 + (96) * t + (16) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 8 + (12) * t ^ 7 + (62) * t ^ 6 + (180) * t ^ 5 + (321) * t ^ 4 + (360) * t ^ 3 + (248) * t ^ 2 + (96) * t + (16) : ℝ) = ((t + 2) ^ 2 * (t + 1) ^ 2) ^ 2 := by ring
    rw [e]; positivity
  have y2 : ((1) * t ^ 6 + (8) * t ^ 5 + (26) * t ^ 4 + (44) * t ^ 3 + (41) * t ^ 2 + (20) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 6 + (8) * t ^ 5 + (26) * t ^ 4 + (44) * t ^ 3 + (41) * t ^ 2 + (20) * t + (4) : ℝ) = ((t + 2) * (t + 1) ^ 2) ^ 2 := by ring
    rw [e]; positivity
  have y3 : ((1) * t ^ 6 + (6) * t ^ 5 + (15) * t ^ 4 + (20) * t ^ 3 + (15) * t ^ 2 + (6) * t + (1) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 6 + (6) * t ^ 5 + (15) * t ^ 4 + (20) * t ^ 3 + (15) * t ^ 2 + (6) * t + (1) : ℝ) = ((t + 1) ^ 3) ^ 2 := by ring
    rw [e]; positivity
  have y4 : ((1) * t ^ 5 + (8) * t ^ 4 + (25) * t ^ 3 + (38) * t ^ 2 + (28) * t + (8) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 5 + (8) * t ^ 4 + (25) * t ^ 3 + (38) * t ^ 2 + (28) * t + (8) : ℝ) = (t + 2) ^ 3 * (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have y5 : ((1) * t ^ 5 + (7) * t ^ 4 + (19) * t ^ 3 + (25) * t ^ 2 + (16) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 5 + (7) * t ^ 4 + (19) * t ^ 3 + (25) * t ^ 2 + (16) * t + (4) : ℝ) = (t + 2) ^ 2 * (t + 1) ^ 3 := by ring
    rw [e]; positivity
  have y6 : ((1) * t ^ 4 + (6) * t ^ 3 + (13) * t ^ 2 + (12) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (6) * t ^ 3 + (13) * t ^ 2 + (12) * t + (4) : ℝ) = (t + 2) ^ 2 * (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have y7 : ((1) * t ^ 4 + (5) * t ^ 3 + (9) * t ^ 2 + (7) * t + (2) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (5) * t ^ 3 + (9) * t ^ 2 + (7) * t + (2) : ℝ) = (t + 2) * (t + 1) ^ 3 := by ring
    rw [e]; positivity
  have y8 : ((1) * t ^ 4 + (4) * t ^ 3 + (6) * t ^ 2 + (4) * t + (1) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (4) * t ^ 3 + (6) * t ^ 2 + (4) * t + (1) : ℝ) = (t + 1) ^ 4 := by ring
    rw [e]; positivity
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [h1, h2, y1, y2, y3, y4, y5, y6, y7, y8]
    ring

/-- Second derivative of the reduced kernel. -/
private theorem ker_hasDerivAt2 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 12/5) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
          (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) + 4 / (s + 1) + 2 / (346/100 - s) +
        (446/100) * (-1 / ((346/100 - s) * (446/100 - s)) +
          log (346/100 - s) / (446/100 - s) ^ 2))
      (log (1024 / (3259169144/100000000)) *
          ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (t + 1) ^ 2 + 2 / (346/100 - t) ^ 2 +
        (446/100) * (-1 / ((346/100 - t) ^ 2 * (446/100 - t)) -
          2 / ((346/100 - t) * (446/100 - t) ^ 2) +
          2 * log (346/100 - t) / (446/100 - t) ^ 3)) t := by
  have hu : (0 : ℝ) < 346/100 - t := by linarith
  have hw : (0 : ℝ) < 446/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (346/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (446/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (hasDerivAt_sigma0' ht hK).const_mul (log (1024 / (3259169144/100000000)))
  have hB := (deriv_inv_add 1 t (by positivity : (t + 1 : ℝ) ≠ 0)).const_mul 4
  have hC := (deriv_shift_inv (346/100) t hu').const_mul 2
  have hlogu := deriv_shift_log (346/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 446/100 - s) (-1) t := (hasDerivAt_id t).const_sub (446/100)
  have hus : HasDerivAt (fun s : ℝ => 346/100 - s) (-1) t := (hasDerivAt_id t).const_sub (346/100)
  have hAw := hus.mul hws
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hAw (mul_ne_zero hu' hw')
  have hw2 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 2)
      (↑2 * (446/100 - t) ^ (2 - 1) * -1) t := hws.pow 2
  have hg2 := hlogu.div hw2 (pow_ne_zero 2 hw')
  have hD := (hg1.add hg2).const_mul (446/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (346 - t * 100 : ℝ) ≠ 0 := by
    have e : (346 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((346/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (446 - t * 100 : ℝ) ≠ 0 := by
    have e : (446 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((446/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) ^ 2 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 3 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 2 * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) * (446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((346/100 - t) * (446/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((446/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring

/-- Third derivative of the reduced kernel. -/
private theorem ker_hasDerivAt3 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 12/5) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (346/100 - s) ^ 2 +
        (446/100) * (-1 / ((346/100 - s) ^ 2 * (446/100 - s)) -
          2 / ((346/100 - s) * (446/100 - s) ^ 2) +
          2 * log (346/100 - s) / (446/100 - s) ^ 3))
      (log (1024 / (3259169144/100000000)) *
          (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
            2 * log ((t + 2) / 3) / (t + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (t + 1) ^ 3 + 4 / (346/100 - t) ^ 3 +
        (446/100) * (-2 / ((346/100 - t) ^ 3 * (446/100 - t)) -
          3 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 2) -
          6 / ((346/100 - t) * (446/100 - t) ^ 3) +
          6 * log (346/100 - t) / (446/100 - t) ^ 4)) t := by
  have hu : (0 : ℝ) < 346/100 - t := by linarith
  have hw : (0 : ℝ) < 446/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (346/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (446/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S2 ht).const_mul (log (1024 / (3259169144/100000000))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 4 / (s + 1) ^ 2)
      ((0 * ((t + 1) ^ 2) - 4 * (↑2 * (t + 1) ^ (2 - 1) * 1)) / ((t + 1) ^ 2) ^ 2) t := by
    have hb2 : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (↑2 * (t + 1) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 2
    exact (hasDerivAt_const t (4 : ℝ)).div hb2 (pow_ne_zero 2 h1)
  have hC : HasDerivAt (fun s : ℝ => 2 / (346/100 - s) ^ 2)
      ((0 * ((346/100 - t) ^ 2) - 2 * (↑2 * (346/100 - t) ^ (2 - 1) * -1)) /
        ((346/100 - t) ^ 2) ^ 2) t := by
    have hu2 : HasDerivAt (fun s : ℝ => (346/100 - s) ^ 2) (↑2 * (346/100 - t) ^ (2 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (346/100)).pow 2
    exact (hasDerivAt_const t (2 : ℝ)).div hu2 (pow_ne_zero 2 hu')
  have hlogu := deriv_shift_log (346/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 346/100 - s) (-1) t := (hasDerivAt_id t).const_sub (346/100)
  have hws : HasDerivAt (fun s : ℝ => 446/100 - s) (-1) t := (hasDerivAt_id t).const_sub (446/100)
  have hu2 : HasDerivAt (fun s : ℝ => (346/100 - s) ^ 2) (↑2 * (346/100 - t) ^ (2 - 1) * -1) t :=
    hus.pow 2
  have hw2 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 2) (↑2 * (446/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 3) (↑3 * (446/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hA2 := hu2.mul hws
  have hB2 := hus.mul hw2
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hA2 (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have hg2 := (hasDerivAt_const t (-2 : ℝ)).div hB2 (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have hw3' : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 3) (↑3 * (446/100 - t) ^ (3 - 1) * -1) t := hw3
  have hg3 := (hlogu.const_mul 2).div hw3' (pow_ne_zero 3 hw')
  have hD := ((hg1.add hg2).add hg3).const_mul (446/100)
  have hmain := ((hA.sub hB).add hC).add hD
  have pA : (346 - t * 100 : ℝ) ≠ 0 := by
    have e : (346 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((346/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (446 - t * 100 : ℝ) ≠ 0 := by
    have e : (446 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((446/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) ^ 2 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 3 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 2 * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) * (446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((346/100 - t) * (446/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((446/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring

/-- Fourth derivative of the reduced kernel. -/
private theorem ker_hasDerivAt4 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 12/5) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (346/100 - s) ^ 3 +
        (446/100) * (-2 / ((346/100 - s) ^ 3 * (446/100 - s)) -
          3 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 2) -
          6 / ((346/100 - s) * (446/100 - s) ^ 3) +
          6 * log (346/100 - s) / (446/100 - s) ^ 4))
      (log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (t + 1) ^ 4 + 12 / (346/100 - t) ^ 4 +
        (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5)) t := by
  have hu : (0 : ℝ) < 346/100 - t := by linarith
  have hw : (0 : ℝ) < 446/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (346/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (446/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S3 ht).const_mul (log (1024 / (3259169144/100000000))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 8 / (s + 1) ^ 3)
      ((0 * ((t + 1) ^ 3) - 8 * (↑3 * (t + 1) ^ (3 - 1) * 1)) / ((t + 1) ^ 3) ^ 2) t := by
    have hb3 : HasDerivAt (fun s : ℝ => (s + 1) ^ 3) (↑3 * (t + 1) ^ (3 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 3
    exact (hasDerivAt_const t (8 : ℝ)).div hb3 (pow_ne_zero 3 h1)
  have hC : HasDerivAt (fun s : ℝ => 4 / (346/100 - s) ^ 3)
      ((0 * ((346/100 - t) ^ 3) - 4 * (↑3 * (346/100 - t) ^ (3 - 1) * -1)) /
        ((346/100 - t) ^ 3) ^ 2) t := by
    have hu3 : HasDerivAt (fun s : ℝ => (346/100 - s) ^ 3) (↑3 * (346/100 - t) ^ (3 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (346/100)).pow 3
    exact (hasDerivAt_const t (4 : ℝ)).div hu3 (pow_ne_zero 3 hu')
  have hlogu := deriv_shift_log (346/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 346/100 - s) (-1) t := (hasDerivAt_id t).const_sub (346/100)
  have hws : HasDerivAt (fun s : ℝ => 446/100 - s) (-1) t := (hasDerivAt_id t).const_sub (446/100)
  have hu3 : HasDerivAt (fun s : ℝ => (346/100 - s) ^ 3) (↑3 * (346/100 - t) ^ (3 - 1) * -1) t :=
    hus.pow 3
  have hw2 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 2) (↑2 * (446/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 3) (↑3 * (446/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hw4 : HasDerivAt (fun s : ℝ => (446/100 - s) ^ 4) (↑4 * (446/100 - t) ^ (4 - 1) * -1) t :=
    hws.pow 4
  have hP1 := hu3.mul hws
  have hP2 := (hus.pow 2).mul hw2
  have hP3 := hus.mul hw3
  have hg1 := (hasDerivAt_const t (-2 : ℝ)).div hP1 (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have hg2 := (hasDerivAt_const t (-3 : ℝ)).div hP2 (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have hg3 := (hasDerivAt_const t (-6 : ℝ)).div hP3 (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have hg4 := (hlogu.const_mul 6).div hw4 (pow_ne_zero 4 hw')
  have hD := (((hg1.add hg2).add hg3).add hg4).const_mul (446/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (346 - t * 100 : ℝ) ≠ 0 := by
    have e : (346 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((346/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (446 - t * 100 : ℝ) ≠ 0 := by
    have e : (446 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (119716 - t * 69200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (198916 - t * 89200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (88716536 - t * 59674800 + t ^ 2 * 13380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((446/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (154316 - t * 79200 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((346/100 - t) * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (68824936 - t * 50754800 + t ^ 2 * 12380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (53393336 - t * 42834800 + t ^ 2 * 11380000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((346/100 - t) ^ 2 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (18474094256 - t * 20160174400 + t ^ 2 * 8220960000 - t ^ 3 * 1484000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 3 * (446/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) ^ 2 * (446/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (30695921456 - t * 29519134400 + t ^ 2 * 10596960000 - t ^ 3 * 1684000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((346/100 - t) * (446/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (23813427856 - t * 24443654400 + t ^ 2 * 9358960000 - t ^ 3 * 1584000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((346/100 - t) * (446/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (39567575056 - t * 35486614400 + t ^ 2 * 11934960000 - t ^ 3 * 1784000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((446/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring

private theorem log_227_200_bounds :
    (0.12663265093335421054 : ℝ) ≤ log (227/200) ∧ log (227/200) ≤ (0.12663265093348394779 : ℝ) := by
  have h := log_enclosure (y := (227/200 : ℝ)) (x := (27/427 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `X` coefficient of half `1`: a lower bound for `F` at the midpoint `93/40`. -/
private theorem ker_X_1 : (2.95214955175074038708 : ℝ) ≤
    log (1024 / (3259169144/100000000)) * sigma0 (93/40) + 4 * log (93/40 + 1) -
      2 * log (346/100 - 93/40) + (446/100) * (log (346/100 - 93/40) / (446/100 - 93/40)) -
      log (9419564/1000000) := by
  have hs := sig0_lo_1
  have hc := log_c_bounds
  have hA := log_133_40_bounds
  have hM := log_227_200_bounds
  have hd := log_const_bounds
  rw [show (346/100 - 93/40 : ℝ) = (227/200) by norm_num,
      show (446/100 - 93/40 : ℝ) = (427/200) by norm_num,
      show ((93/40 : ℝ) + 1) = (133/40) by norm_num]
  have hT1 : (3.44741441346404411 * 0.10958654725143848759 : ℝ) ≤
      log (1024 / (3259169144/100000000)) * sigma0 (93/40) := by
    have s1 : (3.44741441346404411 : ℝ) * sigma0 (93/40) ≤ log (1024 / (3259169144/100000000)) * sigma0 (93/40) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.10958654725143848759) hs)
    have s2 : (3.44741441346404411 : ℝ) * (0.10958654725143848759 : ℝ) ≤ (3.44741441346404411 : ℝ) * sigma0 (93/40) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.20146967400213659 : ℝ) ≤ 4 * log ((133/40) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.12663265093348394779 : ℝ) ≤ -2 * log ((227/200) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.12663265093335421054 : ℝ) / ((427/200) : ℝ) ≤ log ((227/200) : ℝ) / ((427/200) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (446/100) * (0.12663265093335421054 / ((427/200) : ℝ)) ≤ (446/100) * (log ((227/200) : ℝ) / ((427/200) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 446/100)
  have hT5 : -(2.24278880301622662 : ℝ) ≤ -log (9419564/1000000) := by nlinarith [hd.1]
  have hnum : (2.95214955175074038708 : ℝ) ≤ 3.44741441346404411 * 0.10958654725143848759 + 4 * 1.20146967400213659 + -2 * 0.12663265093348394779 +
      (446/100) * (0.12663265093335421054 / (427/200)) + -2.24278880301622662 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `1`: an upper bound for `F'` at the midpoint `93/40`. -/
private theorem ker_B_1 :
    log (1024 / (3259169144/100000000)) * (log ((93/40 + 2) / 3) / (93/40 + 1)) / (1 - sigma 3 5 4) +
        4 / (93/40 + 1) + 2 / (346/100 - 93/40) +
        (446/100) * (-1 / ((346/100 - 93/40) * (446/100 - 93/40)) +
          log (346/100 - 93/40) / (446/100 - 93/40) ^ 2) ≤ (1.70638618726901705814 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_173_120_bounds
  have hM := log_227_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((93/40 : ℝ) + 1) = (133/40) by norm_num,
      show (((93/40 : ℝ) + 2) / 3) = (173/120 : ℝ) by norm_num,
      show (346/100 - 93/40 : ℝ) = (227/200) by norm_num,
      show (446/100 - 93/40 : ℝ) = (427/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (173/120 : ℝ) / ((133/40) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (3259169144/100000000)) * (log (173/120 : ℝ) / ((133/40) : ℝ)) ≤
      (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) := by
    have a1 : log (1024 / (3259169144/100000000)) * (log (173/120 : ℝ) / ((133/40) : ℝ)) ≤
        (3.44741441351404412 : ℝ) * (log (173/120 : ℝ) / ((133/40) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.44741441351404412 : ℝ) * (log (173/120 : ℝ) / ((133/40) : ℝ)) ≤ (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (3259169144/100000000)) * (log (173/120 : ℝ) / ((133/40) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (3259169144/100000000)) * (log (173/120 : ℝ) / ((133/40) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (446/100) * (-1 / (((227/200) : ℝ) * ((427/200) : ℝ)) + log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 2) ≤
      (446/100) * (-1 / (((227/200) : ℝ) * ((427/200) : ℝ)) + (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 2) := by
    have s : log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 2 ≤ (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    have t2 : (446/100) * (-1 / (((227/200) : ℝ) * ((427/200) : ℝ)) + log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 2) ≤
        (446/100) * (-1 / (((227/200) : ℝ) * ((427/200) : ℝ)) + (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 446/100)
    exact t2
  have hnum : (3.44741441351404412 : ℝ) * (0.36579985172756858 / ((133/40) : ℝ)) / (0.828306575 : ℝ) + 4 / ((133/40) : ℝ) + 2 / ((227/200) : ℝ) +
      (446/100) * (-1 / (((227/200) : ℝ) * ((427/200) : ℝ)) + (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 2) ≤ (1.70638618726901705814 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `1`: a lower bound for the second derivative of `F`, halved, at the midpoint `93/40`. -/
private theorem ker_C_1 : (-0.94362697818678607601 : ℝ) ≤
    (log (1024 / (3259169144/100000000)) *
          ((1 / (93/40 + 2) * (93/40 + 1) - log ((93/40 + 2) / 3)) / (93/40 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (93/40 + 1) ^ 2 + 2 / (346/100 - 93/40) ^ 2 +
        (446/100) * (-1 / ((346/100 - 93/40) ^ 2 * (446/100 - 93/40)) -
          2 / ((346/100 - 93/40) * (446/100 - 93/40) ^ 2) +
          2 * log (346/100 - 93/40) / (446/100 - 93/40) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_173_120_bounds
  have hM := log_227_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((93/40 : ℝ) + 2) / 3) = (173/120 : ℝ) by norm_num,
      show ((93/40 : ℝ) + 1) = (133/40) by norm_num,
      show ((93/40 : ℝ) + 2) = (173/40) by norm_num,
      show (346/100 - 93/40 : ℝ) = (227/200) by norm_num,
      show (446/100 - 93/40 : ℝ) = (427/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ) := by
      have e : (1 / (173/40) * (133/40) : ℝ) = (133/40) / (173/40) := by ring
      rw [e]
      have hq : ((133/40) : ℝ) / (173/40) = (133/173 : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2) ≤
      ((1 / (173/40) * (133/40) - log (173/120 : ℝ)) / ((133/40) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2) ≤
      log (1024 / (3259169144/100000000)) *
        ((1 / (173/40) * (133/40) - log (173/120 : ℝ)) / ((133/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (3259169144/100000000)) *
          ((1 / (173/40) * (133/40) - log (173/120 : ℝ)) / ((133/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          ((1 / (173/40) * (133/40) - log (173/120 : ℝ)) / ((133/40) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2)
        ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / (173/40) * (133/40) - log (173/120 : ℝ)) / ((133/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.12663265093335421054 : ℝ) / ((427/200) : ℝ) ^ 3 ≤ 2 * log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (446/100) * (-1 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ)) -
        2 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 2) + 2 * (0.12663265093335421054 : ℝ) / ((427/200) : ℝ) ^ 3) ≤
      (446/100) * (-1 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ)) -
        2 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 2) + 2 * log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (-0.94362697818678607601 : ℝ) ≤ ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        ((1 / (173/40) * (133/40) - (0.36579985172756858 : ℝ)) / ((133/40) : ℝ) ^ 2) - 4 / ((133/40) : ℝ) ^ 2 + 2 / ((227/200) : ℝ) ^ 2 +
        (446/100) * (-1 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ)) - 2 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 2) +
          2 * (0.12663265093335421054 : ℝ) / ((427/200) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of half `1`: an upper bound for the third derivative of `F`, divided by six, at the midpoint `93/40`. -/
private theorem ker_D_1 :
    (log (1024 / (3259169144/100000000)) *
          (1 / ((93/40 + 2) ^ 2 * (93/40 + 1) ^ 2) - 3 / ((93/40 + 2) * (93/40 + 1) ^ 2) +
            2 * log ((93/40 + 2) / 3) / (93/40 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (93/40 + 1) ^ 3 + 4 / (346/100 - 93/40) ^ 3 +
        (446/100) * (-2 / ((346/100 - 93/40) ^ 3 * (446/100 - 93/40)) -
          3 / ((346/100 - 93/40) ^ 2 * (446/100 - 93/40) ^ 2) -
          6 / ((346/100 - 93/40) * (446/100 - 93/40) ^ 3) +
          6 * log (346/100 - 93/40) / (446/100 - 93/40) ^ 4)) / 6 ≤ (-0.76674391561867468043 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_173_120_bounds
  have hM := log_227_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((93/40 : ℝ) + 2) / 3) = (173/120 : ℝ) by norm_num,
      show ((93/40 : ℝ) + 1) = (133/40) by norm_num,
      show ((93/40 : ℝ) + 2) = (173/40) by norm_num,
      show (346/100 - 93/40 : ℝ) = (227/200) by norm_num,
      show (446/100 - 93/40 : ℝ) = (427/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hs3 : 2 * log (173/120 : ℝ) / ((133/40) : ℝ) ^ 3 ≤ 2 * (0.36579985172756858 : ℝ) / ((133/40) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hS3 : (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
        2 * log (173/120 : ℝ) / ((133/40) : ℝ) ^ 3) ≤
      (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
        2 * (0.36579985172756858 : ℝ) / ((133/40) : ℝ) ^ 3) := by linarith [hs3]
  have hS3neg : (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
      2 * (0.36579985172756858 : ℝ) / ((133/40) : ℝ) ^ 3) ≤ 0 := by norm_num
  have hT1 : log (1024 / (3259169144/100000000)) *
        (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
          2 * log (173/120 : ℝ) / ((133/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
      (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
          2 * (0.36579985172756858 : ℝ) / ((133/40) : ℝ) ^ 3) := by
    have e : log (1024 / (3259169144/100000000)) *
          (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
            2 * log (173/120 : ℝ) / ((133/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
            2 * log (173/120 : ℝ) / ((133/40) : ℝ) ^ 3) := by ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hS3 hcKpos) ?_
    exact mul_le_mul_of_nonpos_right hcKge hS3neg
  have hs4 : 6 * log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 4 ≤ 6 * (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.2]
  have hT2 : (446/100) * (-2 / (((227/200) : ℝ) ^ 3 * ((427/200) : ℝ)) -
        3 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ) ^ 2) - 6 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 3) +
        6 * log ((227/200) : ℝ) / ((427/200) : ℝ) ^ 4) ≤
      (446/100) * (-2 / (((227/200) : ℝ) ^ 3 * ((427/200) : ℝ)) -
        3 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ) ^ 2) - 6 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 3) +
        6 * (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [hs4]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / (((173/40) : ℝ) ^ 2 * (133/40) ^ 2) - 3 / (((173/40) : ℝ) * (133/40) ^ 2) +
          2 * (0.36579985172756858 : ℝ) / ((133/40) : ℝ) ^ 3) + 8 / ((133/40) : ℝ) ^ 3 + 4 / ((227/200) : ℝ) ^ 3 +
        (446/100) * (-2 / (((227/200) : ℝ) ^ 3 * ((427/200) : ℝ)) - 3 / (((227/200) : ℝ) ^ 2 * ((427/200) : ℝ) ^ 2) -
          6 / (((227/200) : ℝ) * ((427/200) : ℝ) ^ 3) + 6 * (0.12663265093348394779 : ℝ) / ((427/200) : ℝ) ^ 4)) / 6 ≤ (-0.76674391561867468043 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `X` coefficient of half `2`: a lower bound for `F` at the midpoint `19/8`. -/
private theorem ker_X_2 : (3.03501010873660769730 : ℝ) ≤
    log (1024 / (3259169144/100000000)) * sigma0 (19/8) + 4 * log (19/8 + 1) -
      2 * log (346/100 - 19/8) + (446/100) * (log (346/100 - 19/8) / (446/100 - 19/8)) -
      log (9419564/1000000) := by
  have hs := sig0_lo_2
  have hc := log_c_bounds
  have hA := log_27_8_bounds
  have hM := log_217_200_bounds
  have hd := log_const_bounds
  rw [show (346/100 - 19/8 : ℝ) = (217/200) by norm_num,
      show (446/100 - 19/8 : ℝ) = (417/200) by norm_num,
      show ((19/8 : ℝ) + 1) = (27/8) by norm_num]
  have hT1 : (3.44741441346404411 * 0.11628156924889394667 : ℝ) ≤
      log (1024 / (3259169144/100000000)) * sigma0 (19/8) := by
    have s1 : (3.44741441346404411 : ℝ) * sigma0 (19/8) ≤ log (1024 / (3259169144/100000000)) * sigma0 (19/8) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.11628156924889394667) hs)
    have s2 : (3.44741441346404411 : ℝ) * (0.11628156924889394667 : ℝ) ≤ (3.44741441346404411 : ℝ) * sigma0 (19/8) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.2163953243 : ℝ) ≤ 4 * log ((27/8) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.08157998699242382 : ℝ) ≤ -2 * log ((217/200) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.08157998699242277 : ℝ) / ((417/200) : ℝ) ≤ log ((217/200) : ℝ) / ((417/200) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (446/100) * (0.08157998699242277 / ((417/200) : ℝ)) ≤ (446/100) * (log ((217/200) : ℝ) / ((417/200) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 446/100)
  have hT5 : -(2.24278880301622662 : ℝ) ≤ -log (9419564/1000000) := by nlinarith [hd.1]
  have hnum : (3.03501010873660769730 : ℝ) ≤ 3.44741441346404411 * 0.11628156924889394667 + 4 * 1.2163953243 + -2 * 0.08157998699242382 +
      (446/100) * (0.08157998699242277 / (417/200)) + -2.24278880301622662 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `2`: an upper bound for `F'` at the midpoint `19/8`. -/
private theorem ker_B_2 :
    log (1024 / (3259169144/100000000)) * (log ((19/8 + 2) / 3) / (19/8 + 1)) / (1 - sigma 3 5 4) +
        4 / (19/8 + 1) + 2 / (346/100 - 19/8) +
        (446/100) * (-1 / ((346/100 - 19/8) * (446/100 - 19/8)) +
          log (346/100 - 19/8) / (446/100 - 19/8) ^ 2) ≤ (1.60596311663759488819 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_35_24_bounds
  have hM := log_217_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((19/8 : ℝ) + 1) = (27/8) by norm_num,
      show (((19/8 : ℝ) + 2) / 3) = (35/24 : ℝ) by norm_num,
      show (346/100 - 19/8 : ℝ) = (217/200) by norm_num,
      show (446/100 - 19/8 : ℝ) = (417/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (35/24 : ℝ) / ((27/8) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (3259169144/100000000)) * (log (35/24 : ℝ) / ((27/8) : ℝ)) ≤
      (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) := by
    have a1 : log (1024 / (3259169144/100000000)) * (log (35/24 : ℝ) / ((27/8) : ℝ)) ≤
        (3.44741441351404412 : ℝ) * (log (35/24 : ℝ) / ((27/8) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.44741441351404412 : ℝ) * (log (35/24 : ℝ) / ((27/8) : ℝ)) ≤ (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (3259169144/100000000)) * (log (35/24 : ℝ) / ((27/8) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (3259169144/100000000)) * (log (35/24 : ℝ) / ((27/8) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (446/100) * (-1 / (((217/200) : ℝ) * ((417/200) : ℝ)) + log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 2) ≤
      (446/100) * (-1 / (((217/200) : ℝ) * ((417/200) : ℝ)) + (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 2) := by
    have s : log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 2 ≤ (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    have t2 : (446/100) * (-1 / (((217/200) : ℝ) * ((417/200) : ℝ)) + log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 2) ≤
        (446/100) * (-1 / (((217/200) : ℝ) * ((417/200) : ℝ)) + (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 446/100)
    exact t2
  have hnum : (3.44741441351404412 : ℝ) * (0.3772942311533351 / ((27/8) : ℝ)) / (0.828306575 : ℝ) + 4 / ((27/8) : ℝ) + 2 / ((217/200) : ℝ) +
      (446/100) * (-1 / (((217/200) : ℝ) * ((417/200) : ℝ)) + (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 2) ≤ (1.60596311663759488819 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `2`: a lower bound for the second derivative of `F`, halved, at the midpoint `19/8`. -/
private theorem ker_C_2 : (-1.06807814121618039733 : ℝ) ≤
    (log (1024 / (3259169144/100000000)) *
          ((1 / (19/8 + 2) * (19/8 + 1) - log ((19/8 + 2) / 3)) / (19/8 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (19/8 + 1) ^ 2 + 2 / (346/100 - 19/8) ^ 2 +
        (446/100) * (-1 / ((346/100 - 19/8) ^ 2 * (446/100 - 19/8)) -
          2 / ((346/100 - 19/8) * (446/100 - 19/8) ^ 2) +
          2 * log (346/100 - 19/8) / (446/100 - 19/8) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_35_24_bounds
  have hM := log_217_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((19/8 : ℝ) + 2) / 3) = (35/24 : ℝ) by norm_num,
      show ((19/8 : ℝ) + 1) = (27/8) by norm_num,
      show ((19/8 : ℝ) + 2) = (35/8) by norm_num,
      show (346/100 - 19/8 : ℝ) = (217/200) by norm_num,
      show (446/100 - 19/8 : ℝ) = (417/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ) := by
      have e : (1 / (35/8) * (27/8) : ℝ) = (27/8) / (35/8) := by ring
      rw [e]
      have hq : ((27/8) : ℝ) / (35/8) = (27/35 : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2) ≤
      ((1 / (35/8) * (27/8) - log (35/24 : ℝ)) / ((27/8) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2) ≤
      log (1024 / (3259169144/100000000)) *
        ((1 / (35/8) * (27/8) - log (35/24 : ℝ)) / ((27/8) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (3259169144/100000000)) *
          ((1 / (35/8) * (27/8) - log (35/24 : ℝ)) / ((27/8) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          ((1 / (35/8) * (27/8) - log (35/24 : ℝ)) / ((27/8) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2)
        ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / (35/8) * (27/8) - log (35/24 : ℝ)) / ((27/8) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.08157998699242277 : ℝ) / ((417/200) : ℝ) ^ 3 ≤ 2 * log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (446/100) * (-1 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ)) -
        2 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 2) + 2 * (0.08157998699242277 : ℝ) / ((417/200) : ℝ) ^ 3) ≤
      (446/100) * (-1 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ)) -
        2 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 2) + 2 * log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (-1.06807814121618039733 : ℝ) ≤ ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        ((1 / (35/8) * (27/8) - (0.3772942311533351 : ℝ)) / ((27/8) : ℝ) ^ 2) - 4 / ((27/8) : ℝ) ^ 2 + 2 / ((217/200) : ℝ) ^ 2 +
        (446/100) * (-1 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ)) - 2 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 2) +
          2 * (0.08157998699242277 : ℝ) / ((417/200) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of half `2`: an upper bound for the third derivative of `F`, divided by six, at the midpoint `19/8`. -/
private theorem ker_D_2 :
    (log (1024 / (3259169144/100000000)) *
          (1 / ((19/8 + 2) ^ 2 * (19/8 + 1) ^ 2) - 3 / ((19/8 + 2) * (19/8 + 1) ^ 2) +
            2 * log ((19/8 + 2) / 3) / (19/8 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (19/8 + 1) ^ 3 + 4 / (346/100 - 19/8) ^ 3 +
        (446/100) * (-2 / ((346/100 - 19/8) ^ 3 * (446/100 - 19/8)) -
          3 / ((346/100 - 19/8) ^ 2 * (446/100 - 19/8) ^ 2) -
          6 / ((346/100 - 19/8) * (446/100 - 19/8) ^ 3) +
          6 * log (346/100 - 19/8) / (446/100 - 19/8) ^ 4)) / 6 ≤ (-0.89657932615463059899 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_35_24_bounds
  have hM := log_217_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((19/8 : ℝ) + 2) / 3) = (35/24 : ℝ) by norm_num,
      show ((19/8 : ℝ) + 1) = (27/8) by norm_num,
      show ((19/8 : ℝ) + 2) = (35/8) by norm_num,
      show (346/100 - 19/8 : ℝ) = (217/200) by norm_num,
      show (446/100 - 19/8 : ℝ) = (417/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hs3 : 2 * log (35/24 : ℝ) / ((27/8) : ℝ) ^ 3 ≤ 2 * (0.3772942311533351 : ℝ) / ((27/8) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hS3 : (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
        2 * log (35/24 : ℝ) / ((27/8) : ℝ) ^ 3) ≤
      (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
        2 * (0.3772942311533351 : ℝ) / ((27/8) : ℝ) ^ 3) := by linarith [hs3]
  have hS3neg : (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
      2 * (0.3772942311533351 : ℝ) / ((27/8) : ℝ) ^ 3) ≤ 0 := by norm_num
  have hT1 : log (1024 / (3259169144/100000000)) *
        (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
          2 * log (35/24 : ℝ) / ((27/8) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
      (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
          2 * (0.3772942311533351 : ℝ) / ((27/8) : ℝ) ^ 3) := by
    have e : log (1024 / (3259169144/100000000)) *
          (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
            2 * log (35/24 : ℝ) / ((27/8) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
            2 * log (35/24 : ℝ) / ((27/8) : ℝ) ^ 3) := by ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hS3 hcKpos) ?_
    exact mul_le_mul_of_nonpos_right hcKge hS3neg
  have hs4 : 6 * log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 4 ≤ 6 * (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.2]
  have hT2 : (446/100) * (-2 / (((217/200) : ℝ) ^ 3 * ((417/200) : ℝ)) -
        3 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ) ^ 2) - 6 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 3) +
        6 * log ((217/200) : ℝ) / ((417/200) : ℝ) ^ 4) ≤
      (446/100) * (-2 / (((217/200) : ℝ) ^ 3 * ((417/200) : ℝ)) -
        3 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ) ^ 2) - 6 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 3) +
        6 * (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [hs4]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / (((35/8) : ℝ) ^ 2 * (27/8) ^ 2) - 3 / (((35/8) : ℝ) * (27/8) ^ 2) +
          2 * (0.3772942311533351 : ℝ) / ((27/8) : ℝ) ^ 3) + 8 / ((27/8) : ℝ) ^ 3 + 4 / ((217/200) : ℝ) ^ 3 +
        (446/100) * (-2 / (((217/200) : ℝ) ^ 3 * ((417/200) : ℝ)) - 3 / (((217/200) : ℝ) ^ 2 * ((417/200) : ℝ) ^ 2) -
          6 / (((217/200) : ℝ) * ((417/200) : ℝ) ^ 3) + 6 * (0.08157998699242382 : ℝ) / ((417/200) : ℝ) ^ 4)) / 6 ≤ (-0.89657932615463059899 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]


/-- A crude lower bound for the fourth derivative of the reduced kernel on the panel. -/
private theorem ker_F4_lower {t : ℝ} (ht : t ∈ Icc (23/10) (12/5)) :
    (-35 : ℝ) ≤
      log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (t + 1) ^ 4 + 12 / (346/100 - t) ^ 4 +
        (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) := by
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 346/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 446/100 - t := by linarith [ht.2]
  have h1 : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have h2 : (0 : ℝ) < t + 2 := by linarith [ht.1, ht.2]
  have hu1 : (1.06 : ℝ) ≤ 346/100 - t := by linarith [ht.1, ht.2]
  have hw1 : (2.06 : ℝ) ≤ 446/100 - t := by linarith [ht.1, ht.2]
  have hc := log_c_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.8283065 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hcK : log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) ≤ 4.1621 := by
    rw [div_le_iff₀ hK]
    have h3 : (3.44741441351404412 : ℝ) ≤ 4.1621 * 0.8283065 := by norm_num
    have hmul : (4.1621 : ℝ) * 0.8283065 ≤ 4.1621 * (1 - sigma 3 5 4) :=
      mul_le_mul_of_nonneg_left hKlo (by norm_num : (0 : ℝ) ≤ 4.1621)
    linarith [hc.2, h3, hmul]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num) hc.1) hK.le
  have hlog2 : log ((t + 2) / 3) ≤ 0.4667 := by
    have hle : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [ht.1, ht.2])
    linarith [hle, ht.1, ht.2]
  -- denominator lower bounds
  have hD1 : (4.3 : ℝ) ^ 3 * 3.3 ^ 2 ≤ (t + 2) ^ 3 * (t + 1) ^ 2 := by
    refine mul_le_mul ?_ ?_ (by norm_num) (pow_nonneg (by linarith [ht.1, ht.2]) 3)
    · exact pow_le_pow_left₀ (by norm_num) (by linarith [ht.1, ht.2]) 3
    · exact pow_le_pow_left₀ (by norm_num) (by linarith [ht.1, ht.2]) 2
  have hD2 : (4.3 : ℝ) ^ 2 * 3.3 ^ 3 ≤ (t + 2) ^ 2 * (t + 1) ^ 3 := by
    refine mul_le_mul ?_ ?_ (by norm_num) (pow_nonneg (by linarith [ht.1, ht.2]) 2)
    · exact pow_le_pow_left₀ (by norm_num) (by linarith [ht.1, ht.2]) 2
    · exact pow_le_pow_left₀ (by norm_num) (by linarith [ht.1, ht.2]) 3
  have hP1 : (0 : ℝ) < (t + 2) ^ 3 * (t + 1) ^ 2 := mul_pos (pow_pos h2 3) (pow_pos h1 2)
  have hP2 : (0 : ℝ) < (t + 2) ^ 2 * (t + 1) ^ 3 := mul_pos (pow_pos h2 2) (pow_pos h1 3)
  have hQ1 : (0 : ℝ) < (4.3 : ℝ) ^ 3 * 3.3 ^ 2 := by norm_num
  have hQ2 : (0 : ℝ) < (4.3 : ℝ) ^ 2 * 3.3 ^ 3 := by norm_num
  have hA : 2 / ((t + 2) ^ 3 * (t + 1) ^ 2) ≤ (0.00231 : ℝ) := by
    rw [div_le_iff₀ hP1]
    have hnum : (2 : ℝ) ≤ 0.00231 * ((4.3 : ℝ) ^ 3 * 3.3 ^ 2) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hD1 (by norm_num : (0:ℝ) ≤ 0.00231)
    linarith [hnum, hmul]
  have hB : 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) ≤ (0.00301 : ℝ) := by
    rw [div_le_iff₀ hP2]
    have hnum : (2 : ℝ) ≤ 0.00301 * ((4.3 : ℝ) ^ 2 * 3.3 ^ 3) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hD2 (by norm_num : (0:ℝ) ≤ 0.00301)
    linarith [hnum, hmul]
  have hD4 : (3.3 : ℝ) ^ 4 ≤ (t + 1) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [ht.1, ht.2]) 4
  have hP4 : (0 : ℝ) < (t + 1) ^ 4 := pow_pos h1 4
  have hE : 6 * log ((t + 2) / 3) / (t + 1) ^ 4 ≤ (0.0237 : ℝ) := by
    rw [div_le_iff₀ hP4]
    have h6 : 6 * log ((t + 2) / 3) ≤ 6 * (0.4667 : ℝ) := by linarith [hlog2]
    have hmul : (6 : ℝ) * 0.4667 ≤ 0.0237 * (3.3 : ℝ) ^ 4 := by norm_num
    have hmul2 : (0.0237 : ℝ) * (3.3 : ℝ) ^ 4 ≤ 0.0237 * (t + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left hD4 (by norm_num : (0 : ℝ) ≤ 0.0237)
    linarith [h6, hmul, hmul2]
  have hS4 : (-0.096 : ℝ) ≤ -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
      3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
      6 * log ((t + 2) / 3) / (t + 1) ^ 4 := by
    have hA' : (-2) / ((t + 2) ^ 3 * (t + 1) ^ 2) ≥ -(0.00231 : ℝ) := by
      rw [neg_div]
      linarith [hA]
    have hB' : (-2) / ((t + 2) ^ 2 * (t + 1) ^ 3) ≥ -(0.00301 : ℝ) := by
      rw [neg_div]
      linarith [hB]
    have hs1 : (0 : ℝ) ≤ 3 / ((t + 2) ^ 2 * (t + 1) ^ 2) :=
      div_nonneg (by norm_num) (mul_nonneg (pow_nonneg h2.le 2) (pow_nonneg h1.le 2))
    have hs2 : (0 : ℝ) ≤ 8 / ((t + 2) * (t + 1) ^ 3) :=
      div_nonneg (by norm_num) (mul_nonneg h2.le (pow_nonneg h1.le 3))
    have hC1 : (-2) / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) ≥
        -(0.00532 : ℝ) := by linarith [hA', hB']
    have hC2 : (0 : ℝ) ≤ 3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) := by
      linarith [hs1, hs2]
    linarith [hC1, hC2, hE]
  have hsig : (-0.4 : ℝ) ≤ log (1024 / (3259169144/100000000)) *
      (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
        3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
        6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) := by
    have heq : log (1024 / (3259169144/100000000)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) := by
      ring
    rw [heq]
    have hstep : (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.096) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hS4 hcKpos
    have hstep2 : (4.1621 : ℝ) * (-0.096) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.096) :=
      mul_le_mul_of_nonpos_right hcK (by norm_num : (-0.096 : ℝ) ≤ 0)
    have hnum : (-0.4 : ℝ) ≤ (4.1621 : ℝ) * (-0.096) := by norm_num
    exact le_trans hnum (le_trans hstep2 hstep)
  have hB24 : (-0.203 : ℝ) ≤ -(24 / (t + 1) ^ 4) := by
    have hbase : 24 / (t + 1) ^ 4 ≤ (0.203 : ℝ) := by
      rw [div_le_iff₀ hP4]
      have hnum : (24 : ℝ) ≤ 0.203 * (3.3 : ℝ) ^ 4 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hD4 (by norm_num : (0:ℝ) ≤ 0.203)
      linarith [hnum, hm]
    linarith [hbase]
  have hC12 : (0 : ℝ) ≤ 12 / (346/100 - t) ^ 4 :=
    div_nonneg (by norm_num) (pow_nonneg hu.le 4)
  have hlogu : (0 : ℝ) ≤ log (346/100 - t) := by
    apply Real.log_nonneg
    linarith [ht.1, ht.2]
  have hD24 : (0 : ℝ) ≤ 24 * log (346/100 - t) / (446/100 - t) ^ 5 :=
    div_nonneg (mul_nonneg (by norm_num) hlogu) (pow_nonneg hw.le 5)
  have hu4 : (1.06 : ℝ) ^ 4 ≤ (346/100 - t) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hu1 4
  have hu3 : (1.06 : ℝ) ^ 3 ≤ (346/100 - t) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hu1 3
  have hu2 : (1.06 : ℝ) ^ 2 ≤ (346/100 - t) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hu1 2
  have hw4 : (2.06 : ℝ) ^ 4 ≤ (446/100 - t) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hw1 4
  have hw3 : (2.06 : ℝ) ^ 3 ≤ (446/100 - t) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hw1 3
  have hw2 : (2.06 : ℝ) ^ 2 ≤ (446/100 - t) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hw1 2
  have hdA : (1.06 : ℝ) ^ 4 * 2.06 ≤ (346/100 - t) ^ 4 * (446/100 - t) :=
    mul_le_mul hu4 hw1 (by norm_num) (pow_nonneg hu.le 4)
  have hdB : (1.06 : ℝ) ^ 3 * 2.06 ^ 2 ≤ (346/100 - t) ^ 3 * (446/100 - t) ^ 2 :=
    mul_le_mul hu3 hw2 (by norm_num) (pow_nonneg hu.le 3)
  have hdC : (1.06 : ℝ) ^ 2 * 2.06 ^ 3 ≤ (346/100 - t) ^ 2 * (446/100 - t) ^ 3 :=
    mul_le_mul hu2 hw3 (by norm_num) (pow_nonneg hu.le 2)
  have hdD : (1.06 : ℝ) * 2.06 ^ 4 ≤ (346/100 - t) * (446/100 - t) ^ 4 :=
    mul_le_mul hu1 hw4 (by norm_num) hu.le
  have hPA : (0 : ℝ) < (346/100 - t) ^ 4 * (446/100 - t) := mul_pos (pow_pos hu 4) hw
  have hPB : (0 : ℝ) < (346/100 - t) ^ 3 * (446/100 - t) ^ 2 :=
    mul_pos (pow_pos hu 3) (pow_pos hw 2)
  have hPC : (0 : ℝ) < (346/100 - t) ^ 2 * (446/100 - t) ^ 3 :=
    mul_pos (pow_pos hu 2) (pow_pos hw 3)
  have hPD : (0 : ℝ) < (346/100 - t) * (446/100 - t) ^ 4 := mul_pos hu (pow_pos hw 4)
  have hQA : (0 : ℝ) < (1.06 : ℝ) ^ 4 * 2.06 := by norm_num
  have hQB : (0 : ℝ) < (1.06 : ℝ) ^ 3 * 2.06 ^ 2 := by norm_num
  have hQC : (0 : ℝ) < (1.06 : ℝ) ^ 2 * 2.06 ^ 3 := by norm_num
  have hQD : (0 : ℝ) < (1.06 : ℝ) * 2.06 ^ 4 := by norm_num
  have hn1 : (-6) / ((346/100 - t) ^ 4 * (446/100 - t)) ≥
      (-6) / ((1.06 : ℝ) ^ 4 * 2.06) := by
    have hbase : 6 / ((346/100 - t) ^ 4 * (446/100 - t)) ≤ 6 / ((1.06 : ℝ) ^ 4 * 2.06) := by
      rw [div_le_div_iff₀ hPA hQA]
      linarith [hdA]
    have hneg := neg_le_neg hbase
    simpa only [neg_div, ge_iff_le] using hneg
  have hn2 : (-8) / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) ≥
      (-8) / ((1.06 : ℝ) ^ 3 * 2.06 ^ 2) := by
    have hbase : 8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) ≤ 8 / ((1.06 : ℝ) ^ 3 * 2.06 ^ 2) := by
      rw [div_le_div_iff₀ hPB hQB]
      linarith [hdB]
    have hneg := neg_le_neg hbase
    simpa only [neg_div, ge_iff_le] using hneg
  have hn3 : (-12) / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) ≥
      (-12) / ((1.06 : ℝ) ^ 2 * 2.06 ^ 3) := by
    have hbase : 12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) ≤ 12 / ((1.06 : ℝ) ^ 2 * 2.06 ^ 3) := by
      rw [div_le_div_iff₀ hPC hQC]
      linarith [hdC]
    have hneg := neg_le_neg hbase
    simpa only [neg_div, ge_iff_le] using hneg
  have hn4 : (-24) / ((346/100 - t) * (446/100 - t) ^ 4) ≥
      (-24) / ((1.06 : ℝ) * 2.06 ^ 4) := by
    have hbase : 24 / ((346/100 - t) * (446/100 - t) ^ 4) ≤ 24 / ((1.06 : ℝ) * 2.06 ^ 4) := by
      rw [div_le_div_iff₀ hPD hQD]
      linarith [hdD]
    have hneg := neg_le_neg hbase
    simpa only [neg_div, ge_iff_le] using hneg
  have hnum1 : (-6) / ((1.06 : ℝ) ^ 4 * 2.06) ≥ (-2.308 : ℝ) := by norm_num
  have hnum2 : (-8) / ((1.06 : ℝ) ^ 3 * 2.06 ^ 2) ≥ (-1.583 : ℝ) := by norm_num
  have hnum3 : (-12) / ((1.06 : ℝ) ^ 2 * 2.06 ^ 3) ≥ (-1.222 : ℝ) := by norm_num
  have hnum4 : (-24) / ((1.06 : ℝ) * 2.06 ^ 4) ≥ (-1.258 : ℝ) := by norm_num
  have h1' : (-2.308 : ℝ) ≤ (-6) / ((346/100 - t) ^ 4 * (446/100 - t)) := le_trans hnum1 hn1
  have h2' : (-1.583 : ℝ) ≤ (-8) / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) := le_trans hnum2 hn2
  have h3' : (-1.222 : ℝ) ≤ (-12) / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) := le_trans hnum3 hn3
  have h4' : (-1.258 : ℝ) ≤ (-24) / ((346/100 - t) * (446/100 - t) ^ 4) := le_trans hnum4 hn4
  have hs : (-6) / ((346/100 - t) ^ 4 * (446/100 - t)) -
        8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
        12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
        24 / ((346/100 - t) * (446/100 - t) ^ 4) ≥ (-6.371 : ℝ) := by
    have e : (-6) / ((346/100 - t) ^ 4 * (446/100 - t)) -
        8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
        12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
        24 / ((346/100 - t) * (446/100 - t) ^ 4) =
        (-6) / ((346/100 - t) ^ 4 * (446/100 - t)) +
        (-8) / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) +
        (-12) / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) +
        (-24) / ((346/100 - t) * (446/100 - t) ^ 4) := by
      simp only [sub_eq_add_neg, neg_div]
    rw [e]
    have s1 := add_le_add h1' h2'
    have s2 := add_le_add s1 h3'
    have s3 := add_le_add s2 h4'
    refine le_trans ?_ s3
    norm_num
  have hnum0 : (-(28.5 : ℝ)) ≤ (446/100 : ℝ) * (-6.371) + 0 := by norm_num
  have hDsum : (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
        8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
        12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
        24 / ((346/100 - t) * (446/100 - t) ^ 4) +
        24 * log (346/100 - t) / (446/100 - t) ^ 5) ≥ -(28.5 : ℝ) := by
    have hsum : (446/100 : ℝ) * (-6.371) ≤
        (446/100) * ((-6) / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 446/100)
    have h24 : (0:ℝ) ≤ (446/100) * (24 * log (346/100 - t) / (446/100 - t) ^ 5) :=
      mul_nonneg (by norm_num) hD24
    have hdecomp : (446/100) * ((-6) / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) =
        (446/100) * ((-6) / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4)) +
        (446/100) * (24 * log (346/100 - t) / (446/100 - t) ^ 5) := by ring
    rw [hdecomp]
    exact le_trans hnum0 (add_le_add hsum h24)
  calc (-35 : ℝ) ≤ (-0.4) + (-0.203) + 0 + (-28.5) := by norm_num
    _ ≤ ((log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4)) + (-(24 / (t + 1) ^ 4))) +
          (12 / (346/100 - t) ^ 4) + ((446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5)) :=
      add_le_add (add_le_add (add_le_add hsig hB24) hC12) hDsum
    _ = log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (t + 1) ^ 4 + 12 / (346/100 - t) ^ 4 +
        (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) := by ring

open LeanLab.ChenDoubleSieve.Wu04Functional (Xi2 tableParams alpha ind)

set_option maxHeartbeats 800000 in
private theorem tableKernel_two_eq {t : ℝ} (ht : t ∈ Icc (23/10) (12/5)) :
    tableKernel 2 t = (log (1024 / (3259169144/100000000)) * sigma0 t + 4 * log (t + 1) -
      2 * log (346/100 - t) + (446/100) * (log (346/100 - t) / (446/100 - t)) -
      log (9419564/1000000)) / (5 * t) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 173/50 - t := by linarith [ht.2]
  have hw2 : (0 : ℝ) < 223/50 - t := by linarith [ht.2]
  have h1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hind0 : ∀ a b : ℝ, (b < 23/10 ∨ 12/5 < a) → ind a b t = 0 := by
    intro a b h
    simp only [ind]
    rw [if_neg]
    intro hab
    rcases h with h | h <;> linarith [ht.1, ht.2, hab.1, hab.2]
  have hind1 : ∀ a b : ℝ, a ≤ 23/10 → 12/5 ≤ b → ind a b t = 1 := by
    intro a b ha hb
    simp only [ind]
    rw [if_pos]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : log ((t + 1) / (7/5 * (173/50 - t))) = log (t + 1) - log (7/5) - log (173/50 - t) := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt (mul_pos (by norm_num) hu)),
      Real.log_mul (by norm_num) (ne_of_gt hu)]
    ring
  have e2 : log ((t + 1) ^ 2 / (48059/10000)) = 2 * log (t + 1) - log (48059/10000) := by
    rw [Real.log_div (ne_of_gt (pow_pos h1p 2)) (by norm_num), Real.log_pow]
    norm_num
  have e3 : 2 * log (7/5) + log (48059/10000) = log (2354891/250000) := by
    have hp : (2 : ℝ) * log (7/5) = log ((7/5) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [hp, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hi1 : ind (123/50) 3 t = 0 := hind0 _ _ (Or.inr (by linarith [ht.2]))
  have hi2 : ind (5437/4100) (157/100) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi3 : ind (961/600) (123/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi4 : ind (157/100) (123/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi5 : ind (96559/71400) (961/600) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi6 : ind (961/600) (1212451/731850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi7 : ind (19401/14350) (1212451/731850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi8 : ind (1212451/731850) (123/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  unfold tableKernel
  rw [dif_pos (by norm_num : (2 : Fin 9).val < 4)]
  simp only [Xi2, tableParams, alpha]
  norm_num
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]
  have hq : (t * 5 + t ^ 2 * (-250 / 223))⁻¹ = (223 / 250) * t⁻¹ * (223 / 50 - t)⁻¹ := by
    have hd : t * 5 + t ^ 2 * (-250 / 223) = (250 / 223 : ℝ) * t * (223 / 50 - t) := by ring
    rw [hd, mul_inv, mul_inv]
    norm_num
  rw [e1, e2, ← e3]
  ring_nf
  rw [hq]
  ring

private theorem log_48_47_bounds :
    (0.02105340919782824 : ℝ) ≤ log (48/47) ∧ log (48/47) ≤ (0.02105340919785690 : ℝ) := by
  have h := log_enclosure (y := (48/47 : ℝ)) (x := (1/95 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

set_option maxHeartbeats 2000000 in
private theorem panel_left :
    (6348192937/500000000000 : ℝ) ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), tableKernel 2 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (346/100 - s) + (446/100) * (log (346/100 - s) / (446/100 - s)) -
        log (9419564/1000000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (346/100 - s) +
        (446/100) * (-1 / ((346/100 - s) * (446/100 - s)) +
          log (346/100 - s) / (446/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (346/100 - s) ^ 2 +
        (446/100) * (-1 / ((346/100 - s) ^ 2 * (446/100 - s)) -
          2 / ((346/100 - s) * (446/100 - s) ^ 2) +
          2 * log (346/100 - s) / (446/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (346/100 - s) ^ 3 +
        (446/100) * (-2 / ((346/100 - s) ^ 3 * (446/100 - s)) -
          3 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 2) -
          6 / ((346/100 - s) * (446/100 - s) ^ 3) +
          6 * log (346/100 - s) / (446/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (346/100 - s) ^ 4 +
        (446/100) * (-6 / ((346/100 - s) ^ 4 * (446/100 - s)) -
          8 / ((346/100 - s) ^ 3 * (446/100 - s) ^ 2) -
          12 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 3) -
          24 / ((346/100 - s) * (446/100 - s) ^ 4) +
          24 * log (346/100 - s) / (446/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (23/10 : ℝ)) (b := (47/20 : ℝ)) (m := (93/40 : ℝ)) (L := (-35 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      simpa only [hFl, hK1] using ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK1, hK2] using ker_hasDerivAt2 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK2, hK3] using ker_hasDerivAt3 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK3, hK4] using ker_hasDerivAt4 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK4] using ker_F4_lower (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (93/40) with hX
  set Y : ℝ := K1 (93/40) with hY
  set Z : ℝ := K2 (93/40) / 2 with hZ
  set W : ℝ := K3 (93/40) / 6 with hW
  set V : ℝ := (-35 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (23/10 : ℝ) (47/20),
      X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 + W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
      W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / (5 * t)) volume (23/10) (47/20) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (23/10:ℝ) ≤ 47/20)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (23/10 : ℝ) (47/20 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (23/10) (47/20) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (23/10:ℝ) ≤ 47/20)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
        W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / (5 * t) ≤
      ∫ t in (23/10 : ℝ)..(47/20 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
        W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
        W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (23/10:ℝ) ≤ 47/20)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
        W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / t =
      (X - Y * (93/40) + Z * (93/40) ^ 2 - W * (93/40) ^ 3 + V * (93/40) ^ 4) * log ((47/20) / (23/10)) +
        (Y - 2 * Z * (93/40) + 3 * W * (93/40) ^ 2 - 4 * V * (93/40) ^ 3) * ((47/20) - (23/10)) +
        (Z - 3 * W * (93/40) + 6 * V * (93/40) ^ 2) * ((47/20) ^ 2 - (23/10) ^ 2) / 2 +
        (W - 4 * V * (93/40)) * ((47/20) ^ 3 - (23/10) ^ 3) / 3 +
        V * ((47/20) ^ 4 - (23/10) ^ 4) / 4 :=
    integral_envelope (a := (23/10:ℝ)) (b := (47/20:ℝ)) (m := (93/40:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (47/46) with hL0
  have hL0eq : log ((47/20) / (23/10)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (93/40) * L0 with hJ1
  set J2 : ℝ := (93/40) ^ 2 * L0 - 2 * (93/40) * (1/20) + (((47/20) ^ 2 - (23/10) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(93/40) ^ 3 * L0 + 3 * (93/40) ^ 2 * (1/20) - 3 * (93/40) * (((47/20) ^ 2 - (23/10) ^ 2) / 2) +
    (((47/20) ^ 3 - (23/10) ^ 3) / 3) with hJ3
  set J4 : ℝ := (93/40) ^ 4 * L0 - 4 * (93/40) ^ 3 * (1/20) + 6 * (93/40) ^ 2 * (((47/20) ^ 2 - (23/10) ^ 2) / 2) -
    4 * (93/40) * (((47/20) ^ 3 - (23/10) ^ 3) / 3) + (((47/20) ^ 4 - (23/10) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (93/40) + Z * (93/40) ^ 2 - W * (93/40) ^ 3 + V * (93/40) ^ 4) *
        log ((47/20) / (23/10)) +
        (Y - 2 * Z * (93/40) + 3 * W * (93/40) ^ 2 - 4 * V * (93/40) ^ 3) * ((47/20) - (23/10)) +
        (Z - 3 * W * (93/40) + 6 * V * (93/40) ^ 2) * ((47/20) ^ 2 - (23/10) ^ 2) / 2 +
        (W - 4 * V * (93/40)) * ((47/20) ^ 3 - (23/10) ^ 3) / 3 +
        V * ((47/20) ^ 4 - (23/10) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_47_46_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_47_46_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_47_46_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_47_46_bounds.1]
  have hbp1 : (2.95214955175074038708 : ℝ) * L0 ≤ X * L0 := by
    have hx : (2.95214955175074038708 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_1
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_47_46_bounds.1]))
  have hbp2 : (1.70638618726901705814 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.70638618726901705814 : ℝ) := by
      rw [hY]
      exact ker_B_1
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-0.94362697818678607601 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-0.94362697818678607601 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_1
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-0.76674391561867468043 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-0.76674391561867468043 : ℝ) := by
      rw [hW]
      exact ker_D_1
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (2.95214955175074038708 : ℝ) * L0 + (1.70638618726901705814) * J1 +
        (-0.94362697818678607601) * J2 + (-0.76674391561867468043) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (6348192937/500000000000 : ℝ) * 5 ≤
      (2.95214955175074038708 : ℝ) * L0 + (1.70638618726901705814) * J1 +
        (-0.94362697818678607601) * J2 + (-0.76674391561867468043) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_47_46_bounds.2
    linarith [hb]
  calc (6348192937/500000000000 : ℝ)
      ≤ (1/5) * ((2.95214955175074038708 : ℝ) * L0 + (1.70638618726901705814) * J1 +
        (-0.94362697818678607601) * J2 + (-0.76674391561867468043) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (93/40) + Z * (93/40) ^ 2 - W * (93/40) ^ 3 + V * (93/40) ^ 4) *
          log ((47/20) / (23/10)) +
          (Y - 2 * Z * (93/40) + 3 * W * (93/40) ^ 2 - 4 * V * (93/40) ^ 3) * ((47/20) - (23/10)) +
          (Z - 3 * W * (93/40) + 6 * V * (93/40) ^ 2) * ((47/20) ^ 2 - (23/10) ^ 2) / 2 +
          (W - 4 * V * (93/40)) * ((47/20) ^ 3 - (23/10) ^ 3) / 3 +
          V * ((47/20) ^ 4 - (23/10) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
          W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (23/10 : ℝ)..(47/20 : ℝ), (X + Y * (t - 93/40) + Z * (t - 93/40) ^ 2 +
          W * (t - 93/40) ^ 3 + V * (t - 93/40) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (23/10 : ℝ)..(47/20 : ℝ), tableKernel 2 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (23/10:ℝ) ≤ 47/20)] at ht
        have h := tableKernel_two_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]

set_option maxHeartbeats 2000000 in
private theorem panel_right :
    (12777914127/1000000000000 : ℝ) ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), tableKernel 2 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (346/100 - s) + (446/100) * (log (346/100 - s) / (446/100 - s)) -
        log (9419564/1000000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (346/100 - s) +
        (446/100) * (-1 / ((346/100 - s) * (446/100 - s)) +
          log (346/100 - s) / (446/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (346/100 - s) ^ 2 +
        (446/100) * (-1 / ((346/100 - s) ^ 2 * (446/100 - s)) -
          2 / ((346/100 - s) * (446/100 - s) ^ 2) +
          2 * log (346/100 - s) / (446/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (346/100 - s) ^ 3 +
        (446/100) * (-2 / ((346/100 - s) ^ 3 * (446/100 - s)) -
          3 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 2) -
          6 / ((346/100 - s) * (446/100 - s) ^ 3) +
          6 * log (346/100 - s) / (446/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (3259169144/100000000)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (346/100 - s) ^ 4 +
        (446/100) * (-6 / ((346/100 - s) ^ 4 * (446/100 - s)) -
          8 / ((346/100 - s) ^ 3 * (446/100 - s) ^ 2) -
          12 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 3) -
          24 / ((346/100 - s) * (446/100 - s) ^ 4) +
          24 * log (346/100 - s) / (446/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (47/20 : ℝ)) (b := (12/5 : ℝ)) (m := (19/8 : ℝ)) (L := (-35 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      simpa only [hFl, hK1] using ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK1, hK2] using ker_hasDerivAt2 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK2, hK3] using ker_hasDerivAt3 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK3, hK4] using ker_hasDerivAt4 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK4] using ker_F4_lower (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (19/8) with hX
  set Y : ℝ := K1 (19/8) with hY
  set Z : ℝ := K2 (19/8) / 2 with hZ
  set W : ℝ := K3 (19/8) / 6 with hW
  set V : ℝ := (-35 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (47/20 : ℝ) (12/5),
      X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 + W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
      W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / (5 * t)) volume (47/20) (12/5) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (47/20:ℝ) ≤ 12/5)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (47/20 : ℝ) (12/5 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (47/20) (12/5) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (47/20:ℝ) ≤ 12/5)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
        W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / (5 * t) ≤
      ∫ t in (47/20 : ℝ)..(12/5 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
        W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
        W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (47/20:ℝ) ≤ 12/5)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
        W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / t =
      (X - Y * (19/8) + Z * (19/8) ^ 2 - W * (19/8) ^ 3 + V * (19/8) ^ 4) * log ((12/5) / (47/20)) +
        (Y - 2 * Z * (19/8) + 3 * W * (19/8) ^ 2 - 4 * V * (19/8) ^ 3) * ((12/5) - (47/20)) +
        (Z - 3 * W * (19/8) + 6 * V * (19/8) ^ 2) * ((12/5) ^ 2 - (47/20) ^ 2) / 2 +
        (W - 4 * V * (19/8)) * ((12/5) ^ 3 - (47/20) ^ 3) / 3 +
        V * ((12/5) ^ 4 - (47/20) ^ 4) / 4 :=
    integral_envelope (a := (47/20:ℝ)) (b := (12/5:ℝ)) (m := (19/8:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (48/47) with hL0
  have hL0eq : log ((12/5) / (47/20)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (19/8) * L0 with hJ1
  set J2 : ℝ := (19/8) ^ 2 * L0 - 2 * (19/8) * (1/20) + (((12/5) ^ 2 - (47/20) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(19/8) ^ 3 * L0 + 3 * (19/8) ^ 2 * (1/20) - 3 * (19/8) * (((12/5) ^ 2 - (47/20) ^ 2) / 2) +
    (((12/5) ^ 3 - (47/20) ^ 3) / 3) with hJ3
  set J4 : ℝ := (19/8) ^ 4 * L0 - 4 * (19/8) ^ 3 * (1/20) + 6 * (19/8) ^ 2 * (((12/5) ^ 2 - (47/20) ^ 2) / 2) -
    4 * (19/8) * (((12/5) ^ 3 - (47/20) ^ 3) / 3) + (((12/5) ^ 4 - (47/20) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (19/8) + Z * (19/8) ^ 2 - W * (19/8) ^ 3 + V * (19/8) ^ 4) *
        log ((12/5) / (47/20)) +
        (Y - 2 * Z * (19/8) + 3 * W * (19/8) ^ 2 - 4 * V * (19/8) ^ 3) * ((12/5) - (47/20)) +
        (Z - 3 * W * (19/8) + 6 * V * (19/8) ^ 2) * ((12/5) ^ 2 - (47/20) ^ 2) / 2 +
        (W - 4 * V * (19/8)) * ((12/5) ^ 3 - (47/20) ^ 3) / 3 +
        V * ((12/5) ^ 4 - (47/20) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_48_47_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_48_47_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_48_47_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_48_47_bounds.1]
  have hbp1 : (3.03501010873660769730 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.03501010873660769730 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_2
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_48_47_bounds.1]))
  have hbp2 : (1.60596311663759488819 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.60596311663759488819 : ℝ) := by
      rw [hY]
      exact ker_B_2
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-1.06807814121618039733 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-1.06807814121618039733 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_2
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-0.89657932615463059899 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-0.89657932615463059899 : ℝ) := by
      rw [hW]
      exact ker_D_2
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.03501010873660769730 : ℝ) * L0 + (1.60596311663759488819) * J1 +
        (-1.06807814121618039733) * J2 + (-0.89657932615463059899) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (12777914127/1000000000000 : ℝ) * 5 ≤
      (3.03501010873660769730 : ℝ) * L0 + (1.60596311663759488819) * J1 +
        (-1.06807814121618039733) * J2 + (-0.89657932615463059899) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_48_47_bounds.2
    linarith [hb]
  calc (12777914127/1000000000000 : ℝ)
      ≤ (1/5) * ((3.03501010873660769730 : ℝ) * L0 + (1.60596311663759488819) * J1 +
        (-1.06807814121618039733) * J2 + (-0.89657932615463059899) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (19/8) + Z * (19/8) ^ 2 - W * (19/8) ^ 3 + V * (19/8) ^ 4) *
          log ((12/5) / (47/20)) +
          (Y - 2 * Z * (19/8) + 3 * W * (19/8) ^ 2 - 4 * V * (19/8) ^ 3) * ((12/5) - (47/20)) +
          (Z - 3 * W * (19/8) + 6 * V * (19/8) ^ 2) * ((12/5) ^ 2 - (47/20) ^ 2) / 2 +
          (W - 4 * V * (19/8)) * ((12/5) ^ 3 - (47/20) ^ 3) / 3 +
          V * ((12/5) ^ 4 - (47/20) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
          W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (47/20 : ℝ)..(12/5 : ℝ), (X + Y * (t - 19/8) + Z * (t - 19/8) ^ 2 +
          W * (t - 19/8) ^ 3 + V * (t - 19/8) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (47/20 : ℝ)..(12/5 : ℝ), tableKernel 2 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (47/20:ℝ) ≤ 12/5)] at ht
        have h := tableKernel_two_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]
/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[23/10, 47/20]` of `a_{3,3}`:
quadrature value 0.012696403507, stated bound leaves 1.76e-08. MEDIUM. -/
theorem leaf_left :
    (6348192937/500000000000 : ℝ) ≤ ∫ t in (23/10 : ℝ)..(47/20 : ℝ), tableKernel 2 t := by
  exact panel_left

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[47/20, 12/5]` of `a_{3,3}`:
quadrature value 0.012777931758, stated bound leaves 1.76e-08. MEDIUM. -/
theorem leaf_right :
    (12777914127/1000000000000 : ℝ) ≤ ∫ t in (47/20 : ℝ)..(12/5 : ℝ), tableKernel 2 t := by
  exact panel_right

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

