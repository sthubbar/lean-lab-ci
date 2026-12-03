import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability

/-!
# Feed 1122 split of `Burst9Matrix.entry_2_3`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `257327/10^7` be a lower bound for
`a_{3,4} = ∫ tableKernel 2` over the grid panel `[12/5, 5/2]`. The split cuts the panel at
its midpoint `49/20` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.025732778853, margin 7.885e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_3

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 3 is interval integrable on the panel
`[12/5, 5/2]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 2) volume (12/5 : ℝ) (5/2 : ℝ) := by
  have h₁ : IntervalIntegrable (tableKernel 2) volume (1 : ℝ) (3 : ℝ) := by
    have h₂ : tableKernel 2 = Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨2, by decide⟩) := by
      dsimp [Wu04Table.tableKernel]
      <;> rfl
    rw [h₂]
    -- Use the general Xi2_integrable lemma from KernelIntegrability
    have h₃ : (3 : ℝ) < (Wu04Functional.tableParams ⟨2, by decide⟩).sp := by norm_num [Wu04Functional.tableParams, Wu04Functional.Params]
    have h₄ : ∀ t ∈ Set.Icc (1 : ℝ) (3 : ℝ),
        let a := Wu04Functional.alpha (Wu04Functional.tableParams ⟨2, by decide⟩)
        let P := ((Wu04Functional.tableParams ⟨2, by decide⟩).s - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k2 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k3 - 1)
        ((a 1 ≤ t ∧ t ≤ 3) → 0 < P ∧ P ≤ (t + 1) ^ 5) ∧
        ((a 8 ≤ t ∧ t ≤ a 0) → 0 < ((Wu04Functional.tableParams ⟨2, by decide⟩).k2 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 - 1 - t) ∧ ((Wu04Functional.tableParams ⟨2, by decide⟩).k2 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 - 1 - t) ≤ t + 1) ∧
        ((a 4 ≤ t ∧ t ≤ a 1) → 0 < ((Wu04Functional.tableParams ⟨2, by decide⟩).k3 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t) ∧ ((Wu04Functional.tableParams ⟨2, by decide⟩).k3 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t) ≤ t + 1) ∧
        ((a 2 ≤ t ∧ t ≤ a 1) → 0 < ((Wu04Functional.tableParams ⟨2, by decide⟩).s - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t) ∧ ((Wu04Functional.tableParams ⟨2, by decide⟩).s - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t) ≤ t + 1) ∧
        ((a 0 ≤ t ∧ t ≤ a 1) → 0 < ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k2 - 1) ∧ ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 - 1) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k2 - 1) ≤ (t + 1) ^ 2) ∧
        ((a 6 ≤ t ∧ t ≤ a 4) → 0 < ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * t) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k3 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k3 * t) ∧ ((Wu04Functional.tableParams ⟨2, by decide⟩).k1 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * t) * ((Wu04Functional.tableParams ⟨2, by decide⟩).k3 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k3 * t) ≤ (Wu04Functional.tableParams ⟨2, by decide⟩).sp ^ 2) ∧
        ((a 4 ≤ t ∧ t ≤ a 7) → 0 < (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * t ∧ (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k1 * t ≤ (Wu04Functional.tableParams ⟨2, by decide⟩).sp * ((Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t)) ∧
        ((a 5 ≤ t ∧ t ≤ a 7) → 0 < (Wu04Functional.tableParams ⟨2, by decide⟩).k2 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k2 * t ∧ (Wu04Functional.tableParams ⟨2, by decide⟩).k2 * (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).sp - (Wu04Functional.tableParams ⟨2, by decide⟩).k2 * t ≤ (Wu04Functional.tableParams ⟨2, by decide⟩).sp) ∧
        ((a 7 ≤ t ∧ t ≤ a 1) → 0 < (1 : ℝ) ∧ 1 ≤ (Wu04Functional.tableParams ⟨2, by decide⟩).sp - 1 - t) := by
      intro t ht
      have h₅ := LeanLab.ChenDoubleSieve.Burst8P2.tableParams_Xi2Signs ⟨2, by decide⟩ t ht
      simpa [Wu04Functional.alpha, Wu04Functional.tableParams, Wu04Functional.Params] using h₅
    -- Apply Xi2_integrable
    have h₅ : IntervalIntegrable (Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨2, by decide⟩)) volume (1 : ℝ) (3 : ℝ) :=
      LeanLab.ChenDoubleSieve.Burst8P2.Xi2_integrable h₃ h₄
    exact h₅
  -- Restrict the interval from [1, 3] to [12/5, 5/2]
  have h₂ : IntervalIntegrable (tableKernel 2) volume (12/5 : ℝ) (5/2 : ℝ) := by
    have h₃ : IntervalIntegrable (tableKernel 2) volume (12/5 : ℝ) (5/2 : ℝ) :=
      h₁.mono_set (Set.uIcc_subset_uIcc (by norm_num [Set.mem_uIcc]) (by norm_num [Set.mem_uIcc]))
    exact h₃
  exact h₂

open scoped Topology
open LeanLab.ChenDoubleSieve.Wu04Integral (sigma sigma0 logLower logUpper)
open LeanLab.ChenDoubleSieve.Wu04Functional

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
private theorem ker_hasDerivAt {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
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
private theorem ker_hasDerivAt2 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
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
private theorem ker_hasDerivAt3 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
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
private theorem ker_hasDerivAt4 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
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


/-- `log (59/40) = log ((97/40 + 2) / 3)` -/
private theorem log_m1_L_bounds :
    (0.38865798979178306082 : ℝ) ≤ log ((59/40)) ∧ log ((59/40)) ≤ (0.38865798979178489237 : ℝ) := by
  have h := log_enclosure (y := ((59/40) : ℝ)) (x := ((19/99) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (207/200) = log (346/100 - 97/40)` -/
private theorem log_m1_u_bounds :
    (0.03440142671733239612 : ℝ) ≤ log ((207/200)) ∧ log ((207/200)) ≤ (0.03440142671733239622 : ℝ) := by
  have h := log_enclosure (y := ((207/200) : ℝ)) (x := ((7/407) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (137/40) = log (97/40 + 1)` -/
private theorem log_m1_c_bounds :
    (1.23110147169429799337 : ℝ) ≤ log ((137/40)) ∧ log ((137/40)) ≤ (1.23110147171429799365 : ℝ) := by
  have hkey : log ((137/40) : ℝ) = 2 * log 2 - log ((160/137) : ℝ) := by
    rw [show ((137/40) : ℝ) = 2 ^ 2 * ((160/137))⁻¹ by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := ((160/137) : ℝ)) (x := ((23/297) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · rw [hkey]; linarith [h.2, log_two_bounds.1]
  · rw [hkey]; linarith [h.1, log_two_bounds.2]

/-- `log (49/48) = log ((49/20) / (12/5))` -/
private theorem log_m1_ratio_bounds :
    (0.0206192872027321447 : ℝ) ≤ log ((49/48)) ∧ log ((49/48)) ≤ (0.02061928720275690035 : ℝ) := by
  have h := log_enclosure (y := ((49/48) : ℝ)) (x := ((1/97) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (297/200) = log ((491/200 + 2) / 3)` -/
private theorem log_m2_L_bounds :
    (0.39541477225466281693 : ℝ) ≤ log ((297/200)) ∧ log ((297/200)) ≤ (0.39541477225466542681 : ℝ) := by
  have h := log_enclosure (y := ((297/200) : ℝ)) (x := ((97/497) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (201/200) = log (346/100 - 491/200)` -/
private theorem log_m2_u_bounds :
    (0.00498754151103907343 : ℝ) ≤ log ((201/200)) ∧ log ((201/200)) ≤ (0.00498754151103907465 : ℝ) := by
  have h := log_enclosure (y := ((201/200) : ℝ)) (x := ((1/401) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (691/200) = log (491/200 + 1)` -/
private theorem log_m2_c_bounds :
    (1.23982245719974258322 : ℝ) ≤ log ((691/200)) ∧ log ((691/200)) ≤ (1.23982245721974260154 : ℝ) := by
  have hkey : log ((691/200) : ℝ) = 2 * log 2 - log ((800/691) : ℝ) := by
    rw [show ((691/200) : ℝ) = 2 ^ 2 * ((800/691))⁻¹ by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := ((800/691) : ℝ)) (x := ((109/1491) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 7
  constructor
  · rw [hkey]; linarith [h.2, log_two_bounds.1]
  · rw [hkey]; linarith [h.1, log_two_bounds.2]

/-- `log (246/245) = log ((123/50) / (49/20))` -/
private theorem log_m2_ratio_bounds :
    (0.00407332538763581981 : ℝ) ≤ log ((246/245)) ∧ log ((246/245)) ≤ (0.00407332538763582012 : ℝ) := by
  have h := log_enclosure (y := ((246/245) : ℝ)) (x := ((1/491) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (112/75) = log ((62/25 + 2) / 3)` -/
private theorem log_m3_L_bounds :
    (0.4010107577587839369 : ℝ) ≤ log ((112/75)) ∧ log ((112/75)) ≤ (0.40101075775878741978 : ℝ) := by
  have h := log_enclosure (y := ((112/75) : ℝ)) (x := ((37/187) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 10
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (87/25) = log (62/25 + 1)` -/
private theorem log_m3_c_bounds :
    (1.24703229376649235049 : ℝ) ≤ log ((87/25)) ∧ log ((87/25)) ≤ (1.24703229378649235055 : ℝ) := by
  have hkey : log ((87/25) : ℝ) = 2 * log 2 - log ((100/87) : ℝ) := by
    rw [show ((87/25) : ℝ) = 2 ^ 2 * ((100/87))⁻¹ by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := ((100/87) : ℝ)) (x := ((13/187) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · rw [hkey]; linarith [h.2, log_two_bounds.1]
  · rw [hkey]; linarith [h.1, log_two_bounds.2]

/-- `log (125/123) = log ((5/2) / (123/50))` -/
private theorem log_m3_ratio_bounds :
    (0.01612938192988299465 : ℝ) ≤ log ((125/123)) ∧ log ((125/123)) ≤ (0.01612938192988743185 : ℝ) := by
  have h := log_enclosure (y := ((125/123) : ℝ)) (x := ((1/124) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- `log (3259169144/100000000) = log P` -/
private theorem log_P_bounds :
    (3.48405739203595588871 : ℝ) ≤ log ((407396143/12500000)) ∧ log ((407396143/12500000)) ≤ (3.48405739208595588964 : ℝ) := by
  have hkey : log ((407396143/12500000) : ℝ) = 5 * log 2 + log ((407396143/400000000) : ℝ) := by
    rw [show ((407396143/12500000) : ℝ) = 2 ^ 5 * ((407396143/400000000)) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := ((407396143/400000000) : ℝ)) (x := ((7396143/807396143) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

private theorem sig_lo_m1 : (0.1019488443 : ℝ) ≤ sigma 3 (177/40) (137/40) := by
  have h := sigma_lower_bound (a := 3) (b := ((177/40))) (c := ((137/40))) (m := ((217/80)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((177/40) : ℝ) - 1 = (137/40) by norm_num] at h
  rw [show ((177/40) : ℝ) / 3 = ((59/40) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m1_c_bounds
  have hB := log_m1_L_bounds
  have hAB1 : (1.23110147169429799337 * 0.38865798979178306082 : ℝ) ≤ log ((137/40)) * 0.38865798979178306082 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 0.38865798979178306082)
  have hAB2 : log ((137/40)) * 0.38865798979178306082 ≤ log ((137/40)) * log ((59/40)) :=
    mul_le_mul_of_nonneg_left hB.1 (le_trans (by norm_num : (0 : ℝ) ≤ 1.23110147169429799337) hA.1)
  have hAB : (1.23110147169429799337 * 0.38865798979178306082 : ℝ) ≤ log ((137/40)) * log ((59/40)) := le_trans hAB1 hAB2
  have hu : ((-1447173276124747834461473342579/977015952079360067347602084648) * 1.23110147171429799365 : ℝ) ≤ (-1447173276124747834461473342579/977015952079360067347602084648) * log ((137/40)) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : ((-1447173276124747834461473342579/977015952079360067347602084648) : ℝ) ≤ 0)
  have hv : ((133431026778927918168829603054/122126994009920008418450260581) * 0.69314718055 : ℝ) ≤ (133431026778927918168829603054/122126994009920008418450260581) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ ((133431026778927918168829603054/122126994009920008418450260581) : ℝ))
  have hnum : (0.1019488443 : ℝ) ≤ 1.23110147169429799337 * 0.38865798979178306082 + (-1447173276124747834461473342579/977015952079360067347602084648) * 1.23110147171429799365 +
      (133431026778927918168829603054/122126994009920008418450260581) * 0.69314718055 + ((432383234596899369990273331892381/626918569250922709881378004315800) : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig_hi_m1 : sigma 3 (177/40) (137/40) ≤ (0.101948856539 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := ((177/40))) (c := ((137/40))) (m := ((217/80)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((177/40) : ℝ) - 1 = (137/40) by norm_num] at h
  rw [show ((177/40) : ℝ) / 3 = ((59/40) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m1_c_bounds
  have hB := log_m1_L_bounds
  have hAB1 : log ((137/40)) * log ((59/40)) ≤ 1.23110147171429799365 * log ((59/40)) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.38865798979178306082) hB.1)
  have hAB2 : 1.23110147171429799365 * log ((59/40)) ≤ (1.23110147171429799365 * 0.38865798979178489237 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0 : ℝ) ≤ 1.23110147171429799365)
  have hAB : log ((137/40)) * log ((59/40)) ≤ (1.23110147171429799365 * 0.38865798979178489237 : ℝ) := le_trans hAB1 hAB2
  have hu : (-7235866235498333857835026856257/4885079760396800336738010423240) * log ((137/40)) ≤ ((-7235866235498333857835026856257/4885079760396800336738010423240) * 1.23110147169429799337 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : ((-7235866235498333857835026856257/4885079760396800336738010423240) : ℝ) ≤ 0)
  have hv : (133431024660308862483102013906/122126994009920008418450260581) * log 2 ≤ ((133431024660308862483102013906/122126994009920008418450260581) * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ ((133431024660308862483102013906/122126994009920008418450260581) : ℝ))
  have hnum : 1.23110147171429799365 * 0.38865798979178489237 + (-7235866235498333857835026856257/4885079760396800336738010423240) * 1.23110147169429799337 + (133431024660308862483102013906/122126994009920008418450260581) * 0.69314718056 +
      ((432383226848050173819724674583571/626918569250922709881378004315800) : ℝ) ≤ (0.101948856539 : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_m1 : (0.12308105011624409576 : ℝ) ≤ sigma0 ((97/40)) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.1019488443 : ℝ) ≤ sigma 3 (((97/40) : ℝ) + 2) (((97/40) : ℝ) + 1) := by
    rw [show ((97/40) : ℝ) + 2 = (177/40) by norm_num,
      show ((97/40) : ℝ) + 1 = (137/40) by norm_num]
    exact sig_lo_m1
  have hspos : (0 : ℝ) ≤ (0.1019488443 : ℝ) := by norm_num
  have h1 : (0.12308105011624409576 : ℝ) ≤ (0.1019488443 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.1019488443 : ℝ) / (0.828306585 : ℝ) ≤ (0.1019488443 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.1019488443 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 (((97/40) : ℝ) + 2) (((97/40) : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_m1 : sigma0 ((97/40)) ≤ (0.12308106637811006149 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 (((97/40) : ℝ) + 2) (((97/40) : ℝ) + 1) ≤ (0.101948856539 : ℝ) := by
    rw [show ((97/40) : ℝ) + 2 = (177/40) by norm_num,
      show ((97/40) : ℝ) + 1 = (137/40) by norm_num]
    exact sig_hi_m1
  have hspos : (0 : ℝ) ≤ (0.101948856539 : ℝ) := by norm_num
  have h1 : sigma 3 (((97/40) : ℝ) + 2) (((97/40) : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.101948856539 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.101948856539 : ℝ) / (1 - sigma 3 5 4) ≤ (0.101948856539 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.101948856539 : ℝ) / (0.828306575 : ℝ) ≤ (0.12308106637811006149 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig_lo_m2 : (0.105367776813 : ℝ) ≤ sigma 3 (891/200) (691/200) := by
  have h := sigma_lower_bound (a := 3) (b := ((891/200))) (c := ((691/200))) (m := ((1091/400)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((891/200) : ℝ) - 1 = (691/200) by norm_num] at h
  rw [show ((891/200) : ℝ) / 3 = ((297/200) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (691/200)) (m := (1091/400))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m2_c_bounds
  have hB := log_m2_L_bounds
  have hAB1 : (1.23982245719974258322 * 0.39541477225466281693 : ℝ) ≤ log ((691/200)) * 0.39541477225466281693 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 0.39541477225466281693)
  have hAB2 : log ((691/200)) * 0.39541477225466281693 ≤ log ((691/200)) * log ((297/200)) :=
    mul_le_mul_of_nonneg_left hB.1 (le_trans (by norm_num : (0 : ℝ) ≤ 1.23982245719974258322) hA.1)
  have hAB : (1.23982245719974258322 * 0.39541477225466281693 : ℝ) ≤ log ((691/200)) * log ((297/200)) := le_trans hAB1 hAB2
  have hu : ((-29443682970857035702011887605147803953/19789473929861455205401607025575017800) * 1.23982245721974260154 : ℝ) ≤ (-29443682970857035702011887605147803953/19789473929861455205401607025575017800) * log ((691/200)) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : ((-29443682970857035702011887605147803953/19789473929861455205401607025575017800) : ℝ) ≤ 0)
  have hv : ((15441880353923271455283364989473818/14135338521329610861001147875410727) * 0.69314718055 : ℝ) ≤ (15441880353923271455283364989473818/14135338521329610861001147875410727) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ ((15441880353923271455283364989473818/14135338521329610861001147875410727) : ℝ))
  have hnum : (0.105367776813 : ℝ) ≤ 1.23982245719974258322 * 0.39541477225466281693 + (-29443682970857035702011887605147803953/19789473929861455205401607025575017800) * 1.23982245721974260154 +
      (15441880353923271455283364989473818/14135338521329610861001147875410727) * 0.69314718055 + ((356857653898682176430325032019696842791/507929830866444016938641246989758790200) : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig_hi_m2 : sigma 3 (891/200) (691/200) ≤ (0.105367791913 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := ((891/200))) (c := ((691/200))) (m := ((1091/400)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((891/200) : ℝ) - 1 = (691/200) by norm_num] at h
  rw [show ((891/200) : ℝ) / 3 = ((297/200) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (691/200)) (m := (1091/400))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m2_c_bounds
  have hB := log_m2_L_bounds
  have hAB1 : log ((691/200)) * log ((297/200)) ≤ 1.23982245721974260154 * log ((297/200)) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.39541477225466281693) hB.1)
  have hAB2 : 1.23982245721974260154 * log ((297/200)) ≤ (1.23982245721974260154 * 0.39541477225466542681 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0 : ℝ) ≤ 1.23982245721974260154)
  have hAB : log ((691/200)) * log ((297/200)) ≤ (1.23982245721974260154 * 0.39541477225466542681 : ℝ) := le_trans hAB1 hAB2
  have hu : (-4206240322487587570206077197696395641/2827067704265922172200229575082145400) * log ((691/200)) ≤ ((-4206240322487587570206077197696395641/2827067704265922172200229575082145400) * 1.23982245719974258322 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : ((-4206240322487587570206077197696395641/2827067704265922172200229575082145400) : ℝ) ≤ 0)
  have hv : (108093160412502197696189496398753674/98947369649307276027008035127875089) * log 2 ≤ ((108093160412502197696189496398753674/98947369649307276027008035127875089) * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ ((108093160412502197696189496398753674/98947369649307276027008035127875089) : ℝ))
  have hnum : 1.23982245721974260154 * 0.39541477225466542681 + (-4206240322487587570206077197696395641/2827067704265922172200229575082145400) * 1.23982245719974258322 + (108093160412502197696189496398753674/98947369649307276027008035127875089) * 0.69314718056 +
      ((356857646187086432978454620448512625097/507929830866444016938641246989758790200) : ℝ) ≤ (0.105367791913 : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_m2 : (0.12720866732334380752 : ℝ) ≤ sigma0 ((491/200)) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.105367776813 : ℝ) ≤ sigma 3 (((491/200) : ℝ) + 2) (((491/200) : ℝ) + 1) := by
    rw [show ((491/200) : ℝ) + 2 = (891/200) by norm_num,
      show ((491/200) : ℝ) + 1 = (691/200) by norm_num]
    exact sig_lo_m2
  have hspos : (0 : ℝ) ≤ (0.105367776813 : ℝ) := by norm_num
  have h1 : (0.12720866732334380752 : ℝ) ≤ (0.105367776813 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.105367776813 : ℝ) / (0.828306585 : ℝ) ≤ (0.105367776813 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.105367776813 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 (((491/200) : ℝ) + 2) (((491/200) : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_m2 : sigma0 ((491/200)) ≤ (0.12720868708907689161 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 (((491/200) : ℝ) + 2) (((491/200) : ℝ) + 1) ≤ (0.105367791913 : ℝ) := by
    rw [show ((491/200) : ℝ) + 2 = (891/200) by norm_num,
      show ((491/200) : ℝ) + 1 = (691/200) by norm_num]
    exact sig_hi_m2
  have hspos : (0 : ℝ) ≤ (0.105367791913 : ℝ) := by norm_num
  have h1 : sigma 3 (((491/200) : ℝ) + 2) (((491/200) : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.105367791913 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.105367791913 : ℝ) / (1 - sigma 3 5 4) ≤ (0.105367791913 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.105367791913 : ℝ) / (0.828306575 : ℝ) ≤ (0.12720868708907689161 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig_lo_m3 : (0.108238818922 : ℝ) ≤ sigma 3 (112/25) (87/25) := by
  have h := sigma_lower_bound (a := 3) (b := ((112/25))) (c := ((87/25))) (m := ((137/50)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((112/25) : ℝ) - 1 = (87/25) by norm_num] at h
  rw [show ((112/25) : ℝ) / 3 = ((112/75) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (87/25)) (m := (137/50))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m3_c_bounds
  have hB := log_m3_L_bounds
  have hAB1 : (1.24703229376649235049 * 0.4010107577587839369 : ℝ) ≤ log ((87/25)) * 0.4010107577587839369 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 0.4010107577587839369)
  have hAB2 : log ((87/25)) * 0.4010107577587839369 ≤ log ((87/25)) * log ((112/75)) :=
    mul_le_mul_of_nonneg_left hB.1 (le_trans (by norm_num : (0 : ℝ) ≤ 1.24703229376649235049) hA.1)
  have hAB : (1.24703229376649235049 * 0.4010107577587839369 : ℝ) ≤ log ((87/25)) * log ((112/75)) := le_trans hAB1 hAB2
  have hu : ((-28108981275904426974914949289/18822981081785137220566993775) * 1.24703229378649235055 : ℝ) ≤ (-28108981275904426974914949289/18822981081785137220566993775) * log ((87/25)) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : ((-28108981275904426974914949289/18822981081785137220566993775) : ℝ) ≤ 0)
  have hv : ((435404397222876033960829618/398604305261332317612006927) * 0.69314718055 : ℝ) ≤ (435404397222876033960829618/398604305261332317612006927) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ ((435404397222876033960829618/398604305261332317612006927) : ℝ))
  have hnum : (0.108238818922 : ℝ) ≤ 1.24703229376649235049 * 0.4010107577587839369 + (-28108981275904426974914949289/18822981081785137220566993775) * 1.24703229378649235055 +
      (435404397222876033960829618/398604305261332317612006927) * 0.69314718055 + ((83735954332056891965851155832214/117398933007093900844676340174675) : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig_hi_m3 : sigma 3 (112/25) (87/25) ≤ (0.108238836846 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := ((112/25))) (c := ((87/25))) (m := ((137/50)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((112/25) : ℝ) - 1 = (87/25) by norm_num] at h
  rw [show ((112/25) : ℝ) / 3 = ((112/75) : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (87/25)) (m := (137/50))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_m3_c_bounds
  have hB := log_m3_L_bounds
  have hAB1 : log ((87/25)) * log ((112/75)) ≤ 1.24703229378649235055 * log ((112/75)) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.4010107577587839369) hB.1)
  have hAB2 : 1.24703229378649235055 * log ((112/75)) ≤ (1.24703229378649235055 * 0.40101075775878741978 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num : (0 : ℝ) ≤ 1.24703229378649235055)
  have hAB : log ((87/25)) * log ((112/75)) ≤ (1.24703229378649235055 * 0.40101075775878741978 : ℝ) := le_trans hAB1 hAB2
  have hu : (-28108980481324328107844744831/18822981081785137220566993775) * log ((87/25)) ≤ ((-28108980481324328107844744831/18822981081785137220566993775) * 1.24703229376649235049 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : ((-28108980481324328107844744831/18822981081785137220566993775) : ℝ) ≤ 0)
  have hv : (7401874588393010053112681894/6776273189442649399404117759) * log 2 ≤ ((7401874588393010053112681894/6776273189442649399404117759) * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ ((7401874588393010053112681894/6776273189442649399404117759) : ℝ))
  have hnum : 1.24703229378649235055 * 0.40101075775878741978 + (-28108980481324328107844744831/18822981081785137220566993775) * 1.24703229376649235049 + (7401874588393010053112681894/6776273189442649399404117759) * 0.69314718056 +
      ((83735952224419480064070420055568/117398933007093900844676340174675) : ℝ) ≤ (0.108238836846 : ℝ) := by norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_m3 : (0.13067482606334706368 : ℝ) ≤ sigma0 ((62/25)) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.108238818922 : ℝ) ≤ sigma 3 (((62/25) : ℝ) + 2) (((62/25) : ℝ) + 1) := by
    rw [show ((62/25) : ℝ) + 2 = (112/25) by norm_num,
      show ((62/25) : ℝ) + 1 = (87/25) by norm_num]
    exact sig_lo_m3
  have hspos : (0 : ℝ) ≤ (0.108238818922 : ℝ) := by norm_num
  have h1 : (0.13067482606334706368 : ℝ) ≤ (0.108238818922 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.108238818922 : ℝ) / (0.828306585 : ℝ) ≤ (0.108238818922 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.108238818922 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 (((62/25) : ℝ) + 2) (((62/25) : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_m3 : sigma0 ((62/25)) ≤ (0.13067484928029214304 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 (((62/25) : ℝ) + 2) (((62/25) : ℝ) + 1) ≤ (0.108238836846 : ℝ) := by
    rw [show ((62/25) : ℝ) + 2 = (112/25) by norm_num,
      show ((62/25) : ℝ) + 1 = (87/25) by norm_num]
    exact sig_hi_m3
  have hspos : (0 : ℝ) ≤ (0.108238836846 : ℝ) := by norm_num
  have h1 : sigma 3 (((62/25) : ℝ) + 2) (((62/25) : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.108238836846 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.108238836846 : ℝ) / (1 - sigma 3 5 4) ≤ (0.108238836846 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.108238836846 : ℝ) / (0.828306575 : ℝ) ≤ (0.13067484928029214304 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

/-- `X` coefficient of piece `m1`: a lower bound for `F` at the midpoint `(97/40)`. -/
private theorem ker_X_m1 : (3.11252137237356791273 : ℝ) ≤
    log (1024 / (3259169144/100000000)) * sigma0 ((97/40)) + 4 * log ((97/40) + 1) -
      2 * log (346/100 - (97/40)) + (446/100) * (log (346/100 - (97/40)) / (446/100 - (97/40))) -
      log (9419564/1000000) := by
  have hs := sig0_lo_m1
  have hc := log_c_bounds
  have hA := log_m1_c_bounds
  have hM := log_m1_u_bounds
  have hd := log_const_bounds
  rw [show (346/100 - (97/40) : ℝ) = (207/200) by norm_num,
      show (446/100 - (97/40) : ℝ) = (407/200) by norm_num,
      show (((97/40) : ℝ) + 1) = (137/40) by norm_num]
  have hT1 : (3.44741441346404411 * 0.12308105011624409576 : ℝ) ≤
      log (1024 / (3259169144/100000000)) * sigma0 ((97/40)) := by
    have s1 : (3.44741441346404411 : ℝ) * sigma0 ((97/40)) ≤ log (1024 / (3259169144/100000000)) * sigma0 ((97/40)) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.12308105011624409576) hs)
    have s2 : (3.44741441346404411 : ℝ) * (0.12308105011624409576 : ℝ) ≤ (3.44741441346404411 : ℝ) * sigma0 ((97/40)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.23110147169429799337 : ℝ) ≤ 4 * log (((137/40)) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.03440142671733239622 : ℝ) ≤ -2 * log (((207/200)) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.03440142671733239612 : ℝ) / (((407/200)) : ℝ) ≤ log (((207/200)) : ℝ) / (((407/200)) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (446/100) * (0.03440142671733239612 / (((407/200)) : ℝ)) ≤ (446/100) * (log (((207/200)) : ℝ) / (((407/200)) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 446/100)
  have hT5 : -(2.24278880301622662 : ℝ) ≤ -log (9419564/1000000) := by nlinarith [hd.1]
  have hnum : (3.11252137237356791273 : ℝ) ≤ 3.44741441346404411 * 0.12308105011624409576 + 4 * 1.23110147169429799337 +
      -2 * 0.03440142671733239622 + (446/100) * (0.03440142671733239612 / ((407/200))) + -2.24278880301622662 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of piece `m1`: an upper bound for `F'` at the midpoint `(97/40)`. -/
private theorem ker_B_m1 :
    log (1024 / (3259169144/100000000)) * (log (((97/40) + 2) / 3) / ((97/40) + 1)) / (1 - sigma 3 5 4) +
        4 / ((97/40) + 1) + 2 / (346/100 - (97/40)) +
        (446/100) * (-1 / ((346/100 - (97/40)) * (446/100 - (97/40))) +
          log (346/100 - (97/40)) / (446/100 - (97/40)) ^ 2) ≤ (1.49205803660756393918 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m1_L_bounds
  have hM := log_m1_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show (((97/40) : ℝ) + 1) = (137/40) by norm_num,
      show ((((97/40) : ℝ) + 2) / 3) = (59/40) by norm_num,
      show (346/100 - (97/40) : ℝ) = (207/200) by norm_num,
      show (446/100 - (97/40) : ℝ) = (407/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log ((59/40) : ℝ) / (((137/40)) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (3259169144/100000000)) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) ≤
      (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) := by
    have a1 : log (1024 / (3259169144/100000000)) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) ≤
        (3.44741441351404412 : ℝ) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.44741441351404412 : ℝ) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) ≤ (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (3259169144/100000000)) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (3259169144/100000000)) * (log ((59/40) : ℝ) / (((137/40)) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (446/100) * (-1 / ((((207/200)) : ℝ) * (((407/200)) : ℝ)) + log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 2) ≤
      (446/100) * (-1 / ((((207/200)) : ℝ) * (((407/200)) : ℝ)) + (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 2) := by
    have s : log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 2 ≤ (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (3.44741441351404412 : ℝ) * (0.38865798979178489237 / (((137/40)) : ℝ)) / (0.828306575 : ℝ) + 4 / (((137/40)) : ℝ) + 2 / (((207/200)) : ℝ) +
      (446/100) * (-1 / ((((207/200)) : ℝ) * (((407/200)) : ℝ)) + (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 2) ≤ (1.49205803660756393918 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of piece `m1`: a lower bound for the second derivative of `F`, halved, at the midpoint `(97/40)`. -/
private theorem ker_C_m1 : (-1.21393487151879181828 : ℝ) ≤
    (log (1024 / (3259169144/100000000)) *
          ((1 / ((97/40) + 2) * ((97/40) + 1) - log (((97/40) + 2) / 3)) / ((97/40) + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / ((97/40) + 1) ^ 2 + 2 / (346/100 - (97/40)) ^ 2 +
        (446/100) * (-1 / ((346/100 - (97/40)) ^ 2 * (446/100 - (97/40))) -
          2 / ((346/100 - (97/40)) * (446/100 - (97/40)) ^ 2) +
          2 * log (346/100 - (97/40)) / (446/100 - (97/40)) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_m1_L_bounds
  have hM := log_m1_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((97/40) : ℝ) + 2) / 3) = (59/40) by norm_num,
      show (((97/40) : ℝ) + 1) = (137/40) by norm_num,
      show (((97/40) : ℝ) + 2) = (177/40) by norm_num,
      show (346/100 - (97/40) : ℝ) = (207/200) by norm_num,
      show (446/100 - (97/40) : ℝ) = (407/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ) := by
      have e : (1 / ((177/40)) * ((137/40)) : ℝ) = ((137/40)) / ((177/40)) := by ring
      rw [e]
      have hq : (((137/40)) : ℝ) / ((177/40)) = ((137/177) : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2) ≤
      ((1 / ((177/40)) * ((137/40)) - log ((59/40) : ℝ)) / (((137/40)) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2) ≤
      log (1024 / (3259169144/100000000)) *
        ((1 / ((177/40)) * ((137/40)) - log ((59/40) : ℝ)) / (((137/40)) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (3259169144/100000000)) *
          ((1 / ((177/40)) * ((137/40)) - log ((59/40) : ℝ)) / (((137/40)) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          ((1 / ((177/40)) * ((137/40)) - log ((59/40) : ℝ)) / (((137/40)) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2)
        ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / ((177/40)) * ((137/40)) - log ((59/40) : ℝ)) / (((137/40)) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.03440142671733239612 : ℝ) / (((407/200)) : ℝ) ^ 3 ≤ 2 * log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (446/100) * (-1 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ)) -
        2 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 2) + 2 * (0.03440142671733239612 : ℝ) / (((407/200)) : ℝ) ^ 3) ≤
      (446/100) * (-1 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ)) -
        2 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 2) + 2 * log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (-1.21393487151879181828 : ℝ) ≤ ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        ((1 / ((177/40)) * ((137/40)) - (0.38865798979178489237 : ℝ)) / (((137/40)) : ℝ) ^ 2) - 4 / (((137/40)) : ℝ) ^ 2 + 2 / (((207/200)) : ℝ) ^ 2 +
        (446/100) * (-1 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ)) - 2 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 2) +
          2 * (0.03440142671733239612 : ℝ) / (((407/200)) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of piece `m1`: an upper bound for the third derivative of `F`, divided by six, at the midpoint `(97/40)`. -/
private theorem ker_D_m1 :
    (log (1024 / (3259169144/100000000)) *
          (1 / (((97/40) + 2) ^ 2 * ((97/40) + 1) ^ 2) - 3 / (((97/40) + 2) * ((97/40) + 1) ^ 2) +
            2 * log (((97/40) + 2) / 3) / ((97/40) + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / ((97/40) + 1) ^ 3 + 4 / (346/100 - (97/40)) ^ 3 +
        (446/100) * (-2 / ((346/100 - (97/40)) ^ 3 * (446/100 - (97/40))) -
          3 / ((346/100 - (97/40)) ^ 2 * (446/100 - (97/40)) ^ 2) -
          6 / ((346/100 - (97/40)) * (446/100 - (97/40)) ^ 3) +
          6 * log (346/100 - (97/40)) / (446/100 - (97/40)) ^ 4)) / 6 ≤ (-1.05314935407856266569 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m1_L_bounds
  have hM := log_m1_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((97/40) : ℝ) + 2) / 3) = (59/40) by norm_num,
      show (((97/40) : ℝ) + 1) = (137/40) by norm_num,
      show (((97/40) : ℝ) + 2) = (177/40) by norm_num,
      show (346/100 - (97/40) : ℝ) = (207/200) by norm_num,
      show (446/100 - (97/40) : ℝ) = (407/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hs3 : 2 * log ((59/40) : ℝ) / (((137/40)) : ℝ) ^ 3 ≤ 2 * (0.38865798979178489237 : ℝ) / (((137/40)) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hS3 : (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
        2 * log ((59/40) : ℝ) / (((137/40)) : ℝ) ^ 3) ≤
      (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
        2 * (0.38865798979178489237 : ℝ) / (((137/40)) : ℝ) ^ 3) := by linarith [hs3]
  have hS3neg : (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
      2 * (0.38865798979178489237 : ℝ) / (((137/40)) : ℝ) ^ 3) ≤ 0 := by norm_num
  have hT1 : log (1024 / (3259169144/100000000)) *
        (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
          2 * log ((59/40) : ℝ) / (((137/40)) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
      (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
          2 * (0.38865798979178489237 : ℝ) / (((137/40)) : ℝ) ^ 3) := by
    have e : log (1024 / (3259169144/100000000)) *
          (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
            2 * log ((59/40) : ℝ) / (((137/40)) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
            2 * log ((59/40) : ℝ) / (((137/40)) : ℝ) ^ 3) := by ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hS3 hcKpos) ?_
    exact mul_le_mul_of_nonpos_right hcKge hS3neg
  have hs4 : 6 * log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 4 ≤ 6 * (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.2]
  have hT2 : (446/100) * (-2 / ((((207/200)) : ℝ) ^ 3 * (((407/200)) : ℝ)) -
        3 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ) ^ 2) - 6 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 3) +
        6 * log (((207/200)) : ℝ) / (((407/200)) : ℝ) ^ 4) ≤
      (446/100) * (-2 / ((((207/200)) : ℝ) ^ 3 * (((407/200)) : ℝ)) -
        3 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ) ^ 2) - 6 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 3) +
        6 * (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [hs4]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((177/40)) : ℝ) ^ 2 * ((137/40)) ^ 2) - 3 / ((((177/40)) : ℝ) * ((137/40)) ^ 2) +
          2 * (0.38865798979178489237 : ℝ) / (((137/40)) : ℝ) ^ 3) + 8 / (((137/40)) : ℝ) ^ 3 + 4 / (((207/200)) : ℝ) ^ 3 +
        (446/100) * (-2 / ((((207/200)) : ℝ) ^ 3 * (((407/200)) : ℝ)) - 3 / ((((207/200)) : ℝ) ^ 2 * (((407/200)) : ℝ) ^ 2) -
          6 / ((((207/200)) : ℝ) * (((407/200)) : ℝ) ^ 3) + 6 * (0.03440142671733239622 : ℝ) / (((407/200)) : ℝ) ^ 4)) / 6 ≤ (-1.05314935407856266569 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `X` coefficient of piece `m2`: a lower bound for `F` at the midpoint `(491/200)`. -/
private theorem ker_X_m2 : (3.15616141737491519945 : ℝ) ≤
    log (1024 / (3259169144/100000000)) * sigma0 ((491/200)) + 4 * log ((491/200) + 1) -
      2 * log (346/100 - (491/200)) + (446/100) * (log (346/100 - (491/200)) / (446/100 - (491/200))) -
      log (9419564/1000000) := by
  have hs := sig0_lo_m2
  have hc := log_c_bounds
  have hA := log_m2_c_bounds
  have hM := log_m2_u_bounds
  have hd := log_const_bounds
  rw [show (346/100 - (491/200) : ℝ) = (201/200) by norm_num,
      show (446/100 - (491/200) : ℝ) = (401/200) by norm_num,
      show (((491/200) : ℝ) + 1) = (691/200) by norm_num]
  have hT1 : (3.44741441346404411 * 0.12720866732334380752 : ℝ) ≤
      log (1024 / (3259169144/100000000)) * sigma0 ((491/200)) := by
    have s1 : (3.44741441346404411 : ℝ) * sigma0 ((491/200)) ≤ log (1024 / (3259169144/100000000)) * sigma0 ((491/200)) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.12720866732334380752) hs)
    have s2 : (3.44741441346404411 : ℝ) * (0.12720866732334380752 : ℝ) ≤ (3.44741441346404411 : ℝ) * sigma0 ((491/200)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.23982245719974258322 : ℝ) ≤ 4 * log (((691/200)) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.00498754151103907465 : ℝ) ≤ -2 * log (((201/200)) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.00498754151103907343 : ℝ) / (((401/200)) : ℝ) ≤ log (((201/200)) : ℝ) / (((401/200)) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (446/100) * (0.00498754151103907343 / (((401/200)) : ℝ)) ≤ (446/100) * (log (((201/200)) : ℝ) / (((401/200)) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 446/100)
  have hT5 : -(2.24278880301622662 : ℝ) ≤ -log (9419564/1000000) := by nlinarith [hd.1]
  have hnum : (3.15616141737491519945 : ℝ) ≤ 3.44741441346404411 * 0.12720866732334380752 + 4 * 1.23982245719974258322 +
      -2 * 0.00498754151103907465 + (446/100) * (0.00498754151103907343 / ((401/200))) + -2.24278880301622662 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of piece `m2`: an upper bound for `F'` at the midpoint `(491/200)`. -/
private theorem ker_B_m2 :
    log (1024 / (3259169144/100000000)) * (log (((491/200) + 2) / 3) / ((491/200) + 1)) / (1 - sigma 3 5 4) +
        4 / ((491/200) + 1) + 2 / (346/100 - (491/200)) +
        (446/100) * (-1 / ((346/100 - (491/200)) * (446/100 - (491/200))) +
          log (346/100 - (491/200)) / (446/100 - (491/200)) ^ 2) ≤ (1.41628273698336530287 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m2_L_bounds
  have hM := log_m2_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show (((491/200) : ℝ) + 1) = (691/200) by norm_num,
      show ((((491/200) : ℝ) + 2) / 3) = (297/200) by norm_num,
      show (346/100 - (491/200) : ℝ) = (201/200) by norm_num,
      show (446/100 - (491/200) : ℝ) = (401/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log ((297/200) : ℝ) / (((691/200)) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (3259169144/100000000)) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) ≤
      (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) := by
    have a1 : log (1024 / (3259169144/100000000)) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) ≤
        (3.44741441351404412 : ℝ) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.44741441351404412 : ℝ) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) ≤ (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (3259169144/100000000)) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (3259169144/100000000)) * (log ((297/200) : ℝ) / (((691/200)) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (446/100) * (-1 / ((((201/200)) : ℝ) * (((401/200)) : ℝ)) + log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 2) ≤
      (446/100) * (-1 / ((((201/200)) : ℝ) * (((401/200)) : ℝ)) + (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 2) := by
    have s : log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 2 ≤ (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (3.44741441351404412 : ℝ) * (0.39541477225466542681 / (((691/200)) : ℝ)) / (0.828306575 : ℝ) + 4 / (((691/200)) : ℝ) + 2 / (((201/200)) : ℝ) +
      (446/100) * (-1 / ((((201/200)) : ℝ) * (((401/200)) : ℝ)) + (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 2) ≤ (1.41628273698336530287 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of piece `m2`: a lower bound for the second derivative of `F`, halved, at the midpoint `(491/200)`. -/
private theorem ker_C_m2 : (-1.31355129018158101507 : ℝ) ≤
    (log (1024 / (3259169144/100000000)) *
          ((1 / ((491/200) + 2) * ((491/200) + 1) - log (((491/200) + 2) / 3)) / ((491/200) + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / ((491/200) + 1) ^ 2 + 2 / (346/100 - (491/200)) ^ 2 +
        (446/100) * (-1 / ((346/100 - (491/200)) ^ 2 * (446/100 - (491/200))) -
          2 / ((346/100 - (491/200)) * (446/100 - (491/200)) ^ 2) +
          2 * log (346/100 - (491/200)) / (446/100 - (491/200)) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_m2_L_bounds
  have hM := log_m2_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((491/200) : ℝ) + 2) / 3) = (297/200) by norm_num,
      show (((491/200) : ℝ) + 1) = (691/200) by norm_num,
      show (((491/200) : ℝ) + 2) = (891/200) by norm_num,
      show (346/100 - (491/200) : ℝ) = (201/200) by norm_num,
      show (446/100 - (491/200) : ℝ) = (401/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ) := by
      have e : (1 / ((891/200)) * ((691/200)) : ℝ) = ((691/200)) / ((891/200)) := by ring
      rw [e]
      have hq : (((691/200)) : ℝ) / ((891/200)) = ((691/891) : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2) ≤
      ((1 / ((891/200)) * ((691/200)) - log ((297/200) : ℝ)) / (((691/200)) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2) ≤
      log (1024 / (3259169144/100000000)) *
        ((1 / ((891/200)) * ((691/200)) - log ((297/200) : ℝ)) / (((691/200)) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (3259169144/100000000)) *
          ((1 / ((891/200)) * ((691/200)) - log ((297/200) : ℝ)) / (((691/200)) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          ((1 / ((891/200)) * ((691/200)) - log ((297/200) : ℝ)) / (((691/200)) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2)
        ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
            ((1 / ((891/200)) * ((691/200)) - log ((297/200) : ℝ)) / (((691/200)) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.00498754151103907343 : ℝ) / (((401/200)) : ℝ) ^ 3 ≤ 2 * log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (446/100) * (-1 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ)) -
        2 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 2) + 2 * (0.00498754151103907343 : ℝ) / (((401/200)) : ℝ) ^ 3) ≤
      (446/100) * (-1 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ)) -
        2 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 2) + 2 * log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : (-1.31355129018158101507 : ℝ) ≤ ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        ((1 / ((891/200)) * ((691/200)) - (0.39541477225466542681 : ℝ)) / (((691/200)) : ℝ) ^ 2) - 4 / (((691/200)) : ℝ) ^ 2 + 2 / (((201/200)) : ℝ) ^ 2 +
        (446/100) * (-1 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ)) - 2 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 2) +
          2 * (0.00498754151103907343 : ℝ) / (((401/200)) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of piece `m2`: an upper bound for the third derivative of `F`, divided by six, at the midpoint `(491/200)`. -/
private theorem ker_D_m2 :
    (log (1024 / (3259169144/100000000)) *
          (1 / (((491/200) + 2) ^ 2 * ((491/200) + 1) ^ 2) - 3 / (((491/200) + 2) * ((491/200) + 1) ^ 2) +
            2 * log (((491/200) + 2) / 3) / ((491/200) + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / ((491/200) + 1) ^ 3 + 4 / (346/100 - (491/200)) ^ 3 +
        (446/100) * (-2 / ((346/100 - (491/200)) ^ 3 * (446/100 - (491/200))) -
          3 / ((346/100 - (491/200)) ^ 2 * (446/100 - (491/200)) ^ 2) -
          6 / ((346/100 - (491/200)) * (446/100 - (491/200)) ^ 3) +
          6 * log (346/100 - (491/200)) / (446/100 - (491/200)) ^ 4)) / 6 ≤ (-1.16270251727448382674 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m2_L_bounds
  have hM := log_m2_u_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((491/200) : ℝ) + 2) / 3) = (297/200) by norm_num,
      show (((491/200) : ℝ) + 1) = (691/200) by norm_num,
      show (((491/200) : ℝ) + 2) = (891/200) by norm_num,
      show (346/100 - (491/200) : ℝ) = (201/200) by norm_num,
      show (446/100 - (491/200) : ℝ) = (401/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hs3 : 2 * log ((297/200) : ℝ) / (((691/200)) : ℝ) ^ 3 ≤ 2 * (0.39541477225466542681 : ℝ) / (((691/200)) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hS3 : (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
        2 * log ((297/200) : ℝ) / (((691/200)) : ℝ) ^ 3) ≤
      (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
        2 * (0.39541477225466542681 : ℝ) / (((691/200)) : ℝ) ^ 3) := by linarith [hs3]
  have hS3neg : (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
      2 * (0.39541477225466542681 : ℝ) / (((691/200)) : ℝ) ^ 3) ≤ 0 := by norm_num
  have hT1 : log (1024 / (3259169144/100000000)) *
        (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
          2 * log ((297/200) : ℝ) / (((691/200)) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
      (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
          2 * (0.39541477225466542681 : ℝ) / (((691/200)) : ℝ) ^ 3) := by
    have e : log (1024 / (3259169144/100000000)) *
          (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
            2 * log ((297/200) : ℝ) / (((691/200)) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
            2 * log ((297/200) : ℝ) / (((691/200)) : ℝ) ^ 3) := by ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hS3 hcKpos) ?_
    exact mul_le_mul_of_nonpos_right hcKge hS3neg
  have hs4 : 6 * log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 4 ≤ 6 * (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.2]
  have hT2 : (446/100) * (-2 / ((((201/200)) : ℝ) ^ 3 * (((401/200)) : ℝ)) -
        3 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ) ^ 2) - 6 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 3) +
        6 * log (((201/200)) : ℝ) / (((401/200)) : ℝ) ^ 4) ≤
      (446/100) * (-2 / ((((201/200)) : ℝ) ^ 3 * (((401/200)) : ℝ)) -
        3 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ) ^ 2) - 6 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 3) +
        6 * (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [hs4]) (by norm_num : (0 : ℝ) ≤ 446/100)
  have hnum : ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((891/200)) : ℝ) ^ 2 * ((691/200)) ^ 2) - 3 / ((((891/200)) : ℝ) * ((691/200)) ^ 2) +
          2 * (0.39541477225466542681 : ℝ) / (((691/200)) : ℝ) ^ 3) + 8 / (((691/200)) : ℝ) ^ 3 + 4 / (((201/200)) : ℝ) ^ 3 +
        (446/100) * (-2 / ((((201/200)) : ℝ) ^ 3 * (((401/200)) : ℝ)) - 3 / ((((201/200)) : ℝ) ^ 2 * (((401/200)) : ℝ) ^ 2) -
          6 / ((((201/200)) : ℝ) * (((401/200)) : ℝ) ^ 3) + 6 * (0.00498754151103907465 : ℝ) / (((401/200)) : ℝ) ^ 4)) / 6 ≤ (-1.16270251727448382674 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `X` coefficient of piece `m3`: a lower bound for the reduced kernel at the midpoint `(62/25)`. -/
private theorem ker_X_m3 : (3.20159435559419546451 : ℝ) ≤
    log (1024 / (3259169144/100000000)) * sigma0 ((62/25)) + 5 * log ((62/25) + 1) -
      log (3259169144/100000000) := by
  have hs := sig0_lo_m3
  have hc := log_c_bounds
  have hA := log_m3_c_bounds
  have hP := log_P_bounds
  rw [show (((62/25) : ℝ) + 1) = (87/25) by norm_num]
  have hT1 : (3.44741441346404411 * 0.13067482606334706368 : ℝ) ≤
      log (1024 / (3259169144/100000000)) * sigma0 ((62/25)) := by
    have s1 : (3.44741441346404411 : ℝ) * sigma0 ((62/25)) ≤ log (1024 / (3259169144/100000000)) * sigma0 ((62/25)) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.13067482606334706368) hs)
    have s2 : (3.44741441346404411 : ℝ) * (0.13067482606334706368 : ℝ) ≤ (3.44741441346404411 : ℝ) * sigma0 ((62/25)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 5 * (1.24703229376649235049 : ℝ) ≤ 5 * log (((87/25)) : ℝ) := by nlinarith [hA.1]
  have hT3 : -(3.48405739208595588964 : ℝ) ≤ -log (3259169144/100000000) := by nlinarith [hP.1]
  have hnum : (3.20159435559419546451 : ℝ) ≤ 3.44741441346404411 * 0.13067482606334706368 + 5 * 1.24703229376649235049 + -3.48405739208595588964 := by norm_num
  linarith [hT1, hT2, hT3, hnum]

/-- `B` coefficient of piece `m3`: an upper bound for the derivative at the midpoint `(62/25)`. -/
private theorem ker_B_m3 :
    log (1024 / (3259169144/100000000)) * (log (((62/25) + 2) / 3) / ((62/25) + 1)) /
        (1 - sigma 3 5 4) + 5 / ((62/25) + 1) ≤ (1.91638159745015108273 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m3_L_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show (((62/25) : ℝ) + 1) = (87/25) by norm_num,
      show ((((62/25) : ℝ) + 2) / 3) = (112/75) by norm_num]
  have hXpos : (0 : ℝ) ≤ log ((112/75) : ℝ) / (((87/25)) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (3259169144/100000000)) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) ≤
      (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) := by
    have a1 : log (1024 / (3259169144/100000000)) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) ≤
        (3.44741441351404412 : ℝ) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.44741441351404412 : ℝ) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) ≤ (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (3259169144/100000000)) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (3259169144/100000000)) * (log ((112/75) : ℝ) / (((87/25)) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hnum : (3.44741441351404412 : ℝ) * (0.40101075775878741978 / (((87/25)) : ℝ)) / (0.828306575 : ℝ) +
      5 / (((87/25)) : ℝ) ≤ (1.91638159745015108273 : ℝ) := by norm_num
  linarith [hT1, hnum]

/-- `C` coefficient of piece `m3`: a lower bound for the second derivative, halved, at the midpoint `(62/25)`. -/
private theorem ker_C_m3 : (-0.14186251234882604832 : ℝ) ≤
    (log (1024 / (3259169144/100000000)) *
          ((1 / ((62/25) + 2) * ((62/25) + 1) - log (((62/25) + 2) / 3)) / ((62/25) + 1) ^ 2) /
          (1 - sigma 3 5 4) - 5 / ((62/25) + 1) ^ 2) / 2 := by
  have hc := log_c_bounds
  have hL := log_m3_L_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((62/25) : ℝ) + 2) / 3) = (112/75) by norm_num,
      show (((62/25) : ℝ) + 1) = (87/25) by norm_num,
      show (((62/25) : ℝ) + 2) = (112/25) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / ((112/25)) * ((87/25)) - (0.40101075775878741978 : ℝ)) / (((87/25)) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / ((112/25)) * ((87/25)) - (0.40101075775878741978 : ℝ) := by
      have e : (1 / ((112/25)) * ((87/25)) : ℝ) = ((87/25)) / ((112/25)) := by ring
      rw [e]
      have hq : (((87/25)) : ℝ) / ((112/25)) = ((87/112) : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / ((112/25)) * ((87/25)) - (0.40101075775878741978 : ℝ)) / (((87/25)) : ℝ) ^ 2) ≤
      ((1 / ((112/25)) * ((87/25)) - log ((112/75) : ℝ)) / (((87/25)) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) * ((1 / ((112/25)) * ((87/25)) - (0.40101075775878741978 : ℝ)) / (((87/25)) : ℝ) ^ 2) ≤
      log (1024 / (3259169144/100000000)) *
        ((1 / ((112/25)) * ((87/25)) - log ((112/75) : ℝ)) / (((87/25)) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (3259169144/100000000)) *
          ((1 / ((112/25)) * ((87/25)) - log ((112/75) : ℝ)) / (((87/25)) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          ((1 / ((112/25)) * ((87/25)) - log ((112/75) : ℝ)) / (((87/25)) : ℝ) ^ 2) := by ring
    rw [e]
    exact mul_le_mul hcKge hS2 hS2pos (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411 / (0.828306585 : ℝ)) hcKge)
  have hnum : (-0.14186251234882604832 : ℝ) ≤ ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        ((1 / ((112/25)) * ((87/25)) - (0.40101075775878741978 : ℝ)) / (((87/25)) : ℝ) ^ 2) - 5 / (((87/25)) : ℝ) ^ 2) / 2 := by norm_num
  linarith [hT1, hnum]

/-- `D` coefficient of piece `m3`: an upper bound for the third derivative, divided by six, at the midpoint `(62/25)`. -/
private theorem ker_D_m3 :
    (log (1024 / (3259169144/100000000)) *
          (1 / (((62/25) + 2) ^ 2 * ((62/25) + 1) ^ 2) - 3 / (((62/25) + 2) * ((62/25) + 1) ^ 2) +
            2 * log (((62/25) + 2) / 3) / ((62/25) + 1) ^ 3) / (1 - sigma 3 5 4) +
        10 / ((62/25) + 1) ^ 3) / 6 ≤ (0.01724520341134847308 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_m3_L_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show ((((62/25) : ℝ) + 2) / 3) = (112/75) by norm_num,
      show (((62/25) : ℝ) + 1) = (87/25) by norm_num,
      show (((62/25) : ℝ) + 2) = (112/25) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1) hK.le
  have hcKge : (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.44741441346404411) hc.1)
  have hs3 : 2 * log ((112/75) : ℝ) / (((87/25)) : ℝ) ^ 3 ≤ 2 * (0.40101075775878741978 : ℝ) / (((87/25)) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hS3 : (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
        2 * log ((112/75) : ℝ) / (((87/25)) : ℝ) ^ 3) ≤
      (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
        2 * (0.40101075775878741978 : ℝ) / (((87/25)) : ℝ) ^ 3) := by linarith [hs3]
  have hS3neg : (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
      2 * (0.40101075775878741978 : ℝ) / (((87/25)) : ℝ) ^ 3) ≤ 0 := by norm_num
  have hT1 : log (1024 / (3259169144/100000000)) *
        (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
          2 * log ((112/75) : ℝ) / (((87/25)) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
      (3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
          2 * (0.40101075775878741978 : ℝ) / (((87/25)) : ℝ) ^ 3) := by
    have e : log (1024 / (3259169144/100000000)) *
          (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
            2 * log ((112/75) : ℝ) / (((87/25)) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
            2 * log ((112/75) : ℝ) / (((87/25)) : ℝ) ^ 3) := by ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hS3 hcKpos) ?_
    exact mul_le_mul_of_nonpos_right hcKge hS3neg
  have hnum : ((3.44741441346404411 : ℝ) / (0.828306585 : ℝ) *
        (1 / ((((112/25)) : ℝ) ^ 2 * ((87/25)) ^ 2) - 3 / ((((112/25)) : ℝ) * ((87/25)) ^ 2) +
          2 * (0.40101075775878741978 : ℝ) / (((87/25)) : ℝ) ^ 3) + 10 / (((87/25)) : ℝ) ^ 3) / 6 ≤ (0.01724520341134847308 : ℝ) := by
    norm_num
  linarith [hT1, hnum]

/-! ## Derivatives of the second reduced kernel `C σ₀(t) + 5 log (t+1) - log P` -/

/-- Derivative of `log ((t+2)/3)/(t+1)`, the first derivative of `sigma 3 (t+2) (t+1)`. -/
private theorem deriv_S1 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => log ((s + 2) / 3) / (s + 1))
      ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hD : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h := (deriv_log_third ht).div hD h1
  refine h.congr_deriv ?_
  field_simp

private theorem kerF2_hasDerivAt {t : ℝ} (ht : 1 < t) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 5 * log (s + 1) -
        log (3259169144/100000000))
      (log (1024 / (3259169144/100000000)) * (log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4) +
        5 / (t + 1)) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hA := (sigma0_hasDerivAt ht hK).const_mul (log (1024 / (3259169144/100000000)))
  have hlog1 : HasDerivAt (fun s : ℝ => log (s + 1)) (1 / (t + 1)) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 := hh.log h1
    simpa using h2
  have hB := hlog1.const_mul 5
  have hE : HasDerivAt (fun _ : ℝ => log (3259169144/100000000)) 0 t := hasDerivAt_const t _
  have h := (hA.add hB).sub hE
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem kerF2_hasDerivAt2 {t : ℝ} (ht : 1 < t) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) /
          (1 - sigma 3 5 4) + 5 / (s + 1))
      (log (1024 / (3259169144/100000000)) *
          ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) / (1 - sigma 3 5 4) -
        5 / (t + 1) ^ 2) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)))
      (log (1024 / (3259169144/100000000)) *
        ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2)) t :=
    (deriv_S1 ht).const_mul _
  have hA2 := hA.div_const (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 5 / (s + 1)) (-5 / (t + 1) ^ 2) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h := (hasDerivAt_const t (5 : ℝ)).div hh h1
    refine h.congr_deriv ?_
    field_simp
    ring
  have h := hA2.add hB
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem kerF2_hasDerivAt3 {t : ℝ} (ht : 1 < t) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        5 / (s + 1) ^ 2)
      (log (1024 / (3259169144/100000000)) *
          (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
            2 * log ((t + 2) / 3) / (t + 1) ^ 3) / (1 - sigma 3 5 4) + 10 / (t + 1) ^ 3) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
        ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2))
      (log (1024 / (3259169144/100000000)) *
        (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
          2 * log ((t + 2) / 3) / (t + 1) ^ 3)) t :=
    (deriv_S2 ht).const_mul _
  have hA2 := hA.div_const (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 5 / (s + 1) ^ 2) (-10 / (t + 1) ^ 3) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hp : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (2 * (t + 1) ^ (2 - 1) * 1) t := hh.pow 2
    have h := (hasDerivAt_const t (5 : ℝ)).div hp (pow_ne_zero 2 h1)
    refine h.congr_deriv ?_
    field_simp
    ring
  have h := hA2.sub hB
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem kerF2_hasDerivAt4 {t : ℝ} (ht : 1 < t) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) + 10 / (s + 1) ^ 3)
      (log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) - 30 / (t + 1) ^ 4) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (3259169144/100000000)) *
        (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
          2 * log ((s + 2) / 3) / (s + 1) ^ 3))
      (log (1024 / (3259169144/100000000)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4)) t :=
    (deriv_S3 ht).const_mul _
  have hA2 := hA.div_const (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 10 / (s + 1) ^ 3) (-30 / (t + 1) ^ 4) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hp : HasDerivAt (fun s : ℝ => (s + 1) ^ 3) (3 * (t + 1) ^ (3 - 1) * 1) t := hh.pow 3
    have h := (hasDerivAt_const t (10 : ℝ)).div hp (pow_ne_zero 3 h1)
    refine h.congr_deriv ?_
    field_simp
    ring
  have h := hA2.add hB
  refine h.congr_deriv ?_
  field_simp
  ring

/-! ## Fourth derivative lower bounds -/

/-- The `sigma₀` bracket of the fourth derivative is at most `-0.03` in magnitude. -/
private theorem sigma_F4_bracket {t : ℝ} (h1 : (3.4 : ℝ) ≤ t + 1) (h2 : (4.4 : ℝ) ≤ t + 2)
    (hlog : log ((t + 2) / 3) ≤ 0.5) :
    (-0.03 : ℝ) ≤ -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4 := by
  have h1p : (0 : ℝ) < t + 1 := by linarith
  have h2p : (0 : ℝ) < t + 2 := by linarith
  have hA : 2 / ((t + 2) ^ 3 * (t + 1) ^ 2) ≤ (0.00204 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : (4.4 : ℝ) ^ 3 * 3.4 ^ 2 ≤ (t + 2) ^ 3 * (t + 1) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 3) (pow_le_pow_left₀ (by norm_num) h1 2)
        (by positivity) (by positivity)
    have h0 : (2 : ℝ) ≤ 0.00204 * ((4.4 : ℝ) ^ 3 * 3.4 ^ 2) := by norm_num
    nlinarith [hd]
  have hB : 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) ≤ (0.00263 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : (4.4 : ℝ) ^ 2 * 3.4 ^ 3 ≤ (t + 2) ^ 2 * (t + 1) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 2) (pow_le_pow_left₀ (by norm_num) h1 3)
        (by positivity) (by positivity)
    have h0 : (2 : ℝ) ≤ 0.00263 * ((4.4 : ℝ) ^ 2 * 3.4 ^ 3) := by norm_num
    nlinarith [hd]
  have hE : 6 * log ((t + 2) / 3) / (t + 1) ^ 4 ≤ (0.0225 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : (3.4 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have h6 : 6 * log ((t + 2) / 3) ≤ 6 * (0.5 : ℝ) := by linarith
    have h0 : (6 : ℝ) * 0.5 ≤ 0.0225 * (3.4 : ℝ) ^ 4 := by norm_num
    nlinarith [hd]
  have hs1 : (0 : ℝ) ≤ 3 / ((t + 2) ^ 2 * (t + 1) ^ 2) := by positivity
  have hs2 : (0 : ℝ) ≤ 8 / ((t + 2) * (t + 1) ^ 3) := by positivity
  have hAn : -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) ≥ -(0.00204 : ℝ) := by
    rw [show -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) = -(2 / ((t + 2) ^ 3 * (t + 1) ^ 2)) by ring]
    linarith [hA]
  have hBn : -2 / ((t + 2) ^ 2 * (t + 1) ^ 3) ≥ -(0.00263 : ℝ) := by
    rw [show -2 / ((t + 2) ^ 2 * (t + 1) ^ 3) = -(2 / ((t + 2) ^ 2 * (t + 1) ^ 3)) by ring]
    linarith [hB]
  have hEn : -(0.0225 : ℝ) ≤ -6 * log ((t + 2) / 3) / (t + 1) ^ 4 := by
    rw [show -6 * log ((t + 2) / 3) / (t + 1) ^ 4 =
      -(6 * log ((t + 2) / 3) / (t + 1) ^ 4) by ring]
    linarith [hE]
  linarith [hAn, hBn, hs1, hs2, hEn]

set_option maxHeartbeats 1000000 in
private theorem ker_F4_lower_F1 {t : ℝ} (ht : t ∈ Icc (12/5) (123/50)) :
    (-40 : ℝ) ≤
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
  have ht1 : (12/5 : ℝ) ≤ t := ht.1
  have ht2 : t ≤ (123/50 : ℝ) := ht.2
  have h1p : (0 : ℝ) < t + 1 := by linarith
  have h2p : (0 : ℝ) < t + 2 := by linarith
  have hu : (1 : ℝ) ≤ 346/100 - t := by linarith
  have hw : (2 : ℝ) ≤ 446/100 - t := by linarith
  have hu0 : (0 : ℝ) < 346/100 - t := by linarith
  have hw0 : (0 : ℝ) < 446/100 - t := by linarith
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hc := log_c_bounds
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
  have hlog2 : log ((t + 2) / 3) ≤ 0.5 := by
    have hle : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hbr := sigma_F4_bracket (t := t) (by linarith) (by linarith) hlog2
  have hsig : (-0.13 : ℝ) ≤ log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) := by
    have he : log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) := by ring
    rw [he]
    have hstep : (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.03) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hbr hcKpos
    have hstep2 : (4.1621 : ℝ) * (-0.03) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.03) :=
      mul_le_mul_of_nonpos_right hcK (by norm_num : (-0.03 : ℝ) ≤ 0)
    linarith
  have hB24 : (-0.18 : ℝ) ≤ -(24 / (t + 1) ^ 4) := by
    have hd : (3.4 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hq : 24 / (t + 1) ^ 4 ≤ (0.18 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : (24 : ℝ) ≤ 0.18 * (3.4 : ℝ) ^ 4 := by norm_num
      nlinarith [hd]
    linarith
  have hC12 : (9.5 : ℝ) ≤ 12 / (346/100 - t) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have hdle : 346/100 - t ≤ (1.06 : ℝ) := by linarith
    have hd0 : (0 : ℝ) ≤ 346/100 - t := by linarith
    have hd : (346/100 - t) ^ 4 ≤ (1.06 : ℝ) ^ 4 := pow_le_pow_left₀ hd0 hdle 4
    nlinarith [hd]
  have hDsum : (-35.7 : ℝ) ≤ (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) := by
    have hd1 : 6 / ((346/100 - t) ^ 4 * (446/100 - t)) ≤ (3 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (346/100 - t) ^ 4 := one_le_pow₀ hu
      have h3 : (2 : ℝ) ≤ (346/100 - t) ^ 4 * (446/100 - t) := by
        have hm := mul_le_mul h1 hw (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
        simpa using hm
      nlinarith [h3]
    have hd2 : 8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) ≤ (2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (346/100 - t) ^ 3 := one_le_pow₀ hu
      have h2 : (4 : ℝ) ≤ (446/100 - t) ^ 2 := by nlinarith [hw]
      have h3 : (4 : ℝ) ≤ (346/100 - t) ^ 3 * (446/100 - t) ^ 2 := by
        have hm := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        simpa using hm
      nlinarith [h3]
    have hd3 : 12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) ≤ (1.5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (346/100 - t) ^ 2 := one_le_pow₀ hu
      have h2 : (8 : ℝ) ≤ (446/100 - t) ^ 3 := by nlinarith [hw]
      have h3 : (8 : ℝ) ≤ (346/100 - t) ^ 2 * (446/100 - t) ^ 3 := by
        have hm := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 8) (by positivity)
        simpa using hm
      nlinarith [h3]
    have hd4 : 24 / ((346/100 - t) * (446/100 - t) ^ 4) ≤ (1.5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2a : (4 : ℝ) ≤ (446 / 100 - t) ^ 2 := by nlinarith [hw]
      have h2 : (16 : ℝ) ≤ (446/100 - t) ^ 4 := by
        have hm := mul_le_mul h2a h2a (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        have he : (446 / 100 - t) ^ 2 * (446 / 100 - t) ^ 2 = (446/100 - t) ^ 4 := by ring
        rw [he] at hm
        have h44 : (4 : ℝ) * 4 = 16 := by norm_num
        rw [h44] at hm
        exact hm
      have h3 : (16 : ℝ) ≤ (346/100 - t) * (446/100 - t) ^ 4 := by
        have hm := mul_le_mul hu h2 (by norm_num : (0 : ℝ) ≤ 16) (by positivity)
        simpa using hm
      nlinarith [h3]
    have hlast : (0 : ℝ) ≤ 24 * log (346/100 - t) / (446/100 - t) ^ 5 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hu)) (by positivity)
    have h1 : -(3 : ℝ) ≤ -6 / ((346/100 - t) ^ 4 * (446/100 - t)) := by
      rw [show -6 / ((346/100 - t) ^ 4 * (446/100 - t)) =
        -(6 / ((346/100 - t) ^ 4 * (446/100 - t))) by ring]
      linarith [hd1]
    have h2 : -(2 : ℝ) ≤ -8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) := by
      rw [show -8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) =
        -(8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2)) by ring]
      linarith [hd2]
    have h3 : -(1.5 : ℝ) ≤ -12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) := by
      rw [show -12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) =
        -(12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3)) by ring]
      linarith [hd3]
    have h4 : -(1.5 : ℝ) ≤ -24 / ((346/100 - t) * (446/100 - t) ^ 4) := by
      rw [show -24 / ((346/100 - t) * (446/100 - t) ^ 4) =
        -(24 / ((346/100 - t) * (446/100 - t) ^ 4)) by ring]
      linarith [hd4]
    have hsum : -(8 : ℝ) ≤ -6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5 := by linarith [h1, h2, h3, h4, hlast]
    have hmul : (446/100) * (-(8 : ℝ)) ≤ (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    linarith [hmul]
  set A1 : ℝ := log (1024 / (3259169144/100000000)) * (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) with hA1
  set B1 : ℝ := -(24 / (t + 1) ^ 4) with hB1
  set C1 : ℝ := 12 / (346/100 - t) ^ 4 with hC1
  set D1 : ℝ := (446/100) * (-6 / ((346/100 - t) ^ 4 * (446/100 - t)) -
          8 / ((346/100 - t) ^ 3 * (446/100 - t) ^ 2) -
          12 / ((346/100 - t) ^ 2 * (446/100 - t) ^ 3) -
          24 / ((346/100 - t) * (446/100 - t) ^ 4) +
          24 * log (346/100 - t) / (446/100 - t) ^ 5) with hD1
  have ha : (-0.13 : ℝ) ≤ A1 := by rw [hA1]; exact hsig
  have hb : (-0.18 : ℝ) ≤ B1 := by rw [hB1]; exact hB24
  have hc : (9.5 : ℝ) ≤ C1 := by rw [hC1]; exact hC12
  have hd : (-35.7 : ℝ) ≤ D1 := by rw [hD1]; exact hDsum
  linarith [ha, hb, hc, hd]

set_option maxHeartbeats 1000000 in
private theorem ker_F4_lower_F2 {t : ℝ} (ht : t ∈ Icc (123/50) (5/2)) :
    (-1 : ℝ) ≤
      log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        30 / (t + 1) ^ 4 := by
  have ht1 : (123/50 : ℝ) ≤ t := ht.1
  have ht2 : t ≤ (5/2 : ℝ) := ht.2
  have h1p : (0 : ℝ) < t + 1 := by linarith
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hc := log_c_bounds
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
  have hlog2 : log ((t + 2) / 3) ≤ 0.5 := by
    have hle : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hbr := sigma_F4_bracket (t := t) (by linarith) (by linarith) hlog2
  have hsig : (-0.13 : ℝ) ≤ log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) := by
    have he : log (1024 / (3259169144/100000000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) =
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) := by ring
    rw [he]
    have hstep : (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.03) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hbr hcKpos
    have hstep2 : (4.1621 : ℝ) * (-0.03) ≤
        (log (1024 / (3259169144/100000000)) / (1 - sigma 3 5 4)) * (-0.03) :=
      mul_le_mul_of_nonpos_right hcK (by norm_num : (-0.03 : ℝ) ≤ 0)
    linarith
  have hB30 : (-0.21 : ℝ) ≤ -(30 / (t + 1) ^ 4) := by
    have hd : (3.46 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hq : 30 / (t + 1) ^ 4 ≤ (0.21 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : (30 : ℝ) ≤ 0.21 * (3.46 : ℝ) ^ 4 := by norm_num
      nlinarith [hd]
    linarith
  set A1 : ℝ := log (1024 / (3259169144/100000000)) * (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) with hA1
  set B1 : ℝ := -(30 / (t + 1) ^ 4) with hB1
  have ha : (-0.13 : ℝ) ≤ A1 := by rw [hA1]; exact hsig
  have hb : (-0.21 : ℝ) ≤ B1 := by rw [hB1]; exact hB30
  linarith [ha, hb]

/-! ## The two reduced kernels coincide with `tableKernel 2` -/

open LeanLab.ChenDoubleSieve.Wu04Functional (Xi2 tableParams alpha ind)

set_option maxHeartbeats 800000 in
private theorem tableKernel_eq_F1 {t : ℝ} (ht : t ∈ Ioo (12/5) (123/50)) :
    tableKernel 2 t = (log (1024 / (3259169144/100000000)) * sigma0 t + 4 * log (t + 1) -
      2 * log (346/100 - t) + (446/100) * (log (346/100 - t) / (446/100 - t)) -
      log (9419564/1000000)) / (5 * t) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 173/50 - t := by linarith [ht.2]
  have hw2 : (0 : ℝ) < 223/50 - t := by linarith [ht.2]
  have h1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hind0 : ∀ a b : ℝ, (b < 12/5 ∨ 123/50 ≤ a) → ind a b t = 0 := by
    intro a b h
    simp only [ind]
    rw [if_neg]
    intro hab
    rcases h with h | h <;> linarith [ht.1, ht.2, hab.1, hab.2]
  have hind1 : ∀ a b : ℝ, a ≤ 12/5 → 123/50 ≤ b → ind a b t = 1 := by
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

set_option maxHeartbeats 800000 in
private theorem tableKernel_eq_F2 {t : ℝ} (ht : t ∈ Ioc (123/50) (5/2)) :
    tableKernel 2 t = (log (1024 / (3259169144/100000000)) * sigma0 t + 5 * log (t + 1) -
      log (3259169144/100000000)) / (5 * t) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 173/50 - t := by linarith [ht.2]
  have hw2 : (0 : ℝ) < 223/50 - t := by linarith [ht.2]
  have h1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hind0 : ∀ a b : ℝ, (b ≤ 123/50 ∨ 5/2 < a) → ind a b t = 0 := by
    intro a b h
    simp only [ind]
    rw [if_neg]
    intro hab
    rcases h with h | h <;> linarith [ht.1, ht.2, hab.1, hab.2]
  have hind1 : ∀ a b : ℝ, a ≤ 123/50 → 5/2 ≤ b → ind a b t = 1 := by
    intro a b ha hb
    simp only [ind]
    rw [if_pos]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e2 : log ((t + 1) ^ 5 / (407396143/12500000)) = 5 * log (t + 1) - log (407396143/12500000) := by
    rw [Real.log_div (ne_of_gt (pow_pos h1p 5)) (by norm_num), Real.log_pow]
    norm_num
  have hi1 : ind (123/50) 3 t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi2 : ind (5437/4100) (157/100) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi3 : ind (961/600) (123/50) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi4 : ind (157/100) (123/50) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi5 : ind (96559/71400) (961/600) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi6 : ind (961/600) (1212451/731850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi7 : ind (19401/14350) (1212451/731850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi8 : ind (1212451/731850) (123/50) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  unfold tableKernel
  rw [dif_pos (by norm_num : (2 : Fin 9).val < 4)]
  simp only [Xi2, tableParams, alpha]
  norm_num
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, e2]
  ring_nf

set_option maxHeartbeats 2000000 in
private theorem panel_m1 :
    (12833983379/1000000000000 : ℝ) ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 2 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (346/100 - s) + (446/100) * (log (346/100 - s) / (446/100 - s)) -
        log (9419564/1000000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) /
          (1 - sigma 3 5 4) + 4 / (s + 1) + 2 / (346/100 - s) +
          (446/100) * (-1 / ((346/100 - s) * (446/100 - s)) +
            log (346/100 - s) / (446/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
            (1 - sigma 3 5 4) - 4 / (s + 1) ^ 2 + 2 / (346/100 - s) ^ 2 +
          (446/100) * (-1 / ((346/100 - s) ^ 2 * (446/100 - s)) -
            2 / ((346/100 - s) * (446/100 - s) ^ 2) +
            2 * log (346/100 - s) / (446/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
              2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
          8 / (s + 1) ^ 3 + 4 / (346/100 - s) ^ 3 +
          (446/100) * (-2 / ((346/100 - s) ^ 3 * (446/100 - s)) -
            3 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 2) -
            6 / ((346/100 - s) * (446/100 - s) ^ 3) +
            6 * log (346/100 - s) / (446/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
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
    (a := (12/5 : ℝ)) (b := (49/20 : ℝ)) (m := (97/40 : ℝ)) (L := (-40 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by simpa only [hFl, hK1] using ker_hasDerivAt (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK1, hK2] using ker_hasDerivAt2 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK2, hK3] using ker_hasDerivAt3 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK3, hK4] using ker_hasDerivAt4 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK4] using ker_F4_lower_F1 (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (97/40 : ℝ) with hX
  set Y : ℝ := K1 (97/40 : ℝ) with hY
  set Z : ℝ := K2 (97/40 : ℝ) / 2 with hZ
  set W : ℝ := K3 (97/40 : ℝ) / 6 with hW
  set V : ℝ := (-40 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (12/5 : ℝ) (49/20 : ℝ),
      X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 + W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
      W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / (5 * t)) volume (12/5 : ℝ) (49/20 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (12/5 : ℝ) ≤ (49/20 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (12/5 : ℝ) (49/20 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (12/5 : ℝ) (49/20 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (12/5 : ℝ) ≤ (49/20 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
        W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / (5 * t) ≤
      ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
        W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
        W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (12/5 : ℝ) ≤ (49/20 : ℝ))] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
        W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / t =
      (X - Y * (97/40 : ℝ) + Z * (97/40 : ℝ) ^ 2 - W * (97/40 : ℝ) ^ 3 + V * (97/40 : ℝ) ^ 4) * log ((49/20 : ℝ) / (12/5 : ℝ)) +
        (Y - 2 * Z * (97/40 : ℝ) + 3 * W * (97/40 : ℝ) ^ 2 - 4 * V * (97/40 : ℝ) ^ 3) * ((49/20 : ℝ) - (12/5 : ℝ)) +
        (Z - 3 * W * (97/40 : ℝ) + 6 * V * (97/40 : ℝ) ^ 2) * ((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (97/40 : ℝ)) * ((49/20 : ℝ) ^ 3 - (12/5 : ℝ) ^ 3) / 3 +
        V * ((49/20 : ℝ) ^ 4 - (12/5 : ℝ) ^ 4) / 4 := by
    have ha : (0 : ℝ) < (12/5 : ℝ) := by norm_num
    have hb' : (12/5 : ℝ) ≤ (49/20 : ℝ) := by norm_num
    exact integral_envelope (a := (12/5 : ℝ)) (b := (49/20 : ℝ)) (m := (97/40 : ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) ha hb'
  set L0 : ℝ := log ((49/20 : ℝ) / (12/5 : ℝ)) with hL0
  have hL0eq : log ((49/20 : ℝ) / (12/5 : ℝ)) = L0 := by rw [hL0]
  set J1 : ℝ := ((49/20 : ℝ) - (12/5 : ℝ)) - (97/40 : ℝ) * L0 with hJ1
  set J2 : ℝ := (97/40 : ℝ) ^ 2 * L0 - 2 * (97/40 : ℝ) * ((49/20 : ℝ) - (12/5 : ℝ)) + (((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(97/40 : ℝ) ^ 3 * L0 + 3 * (97/40 : ℝ) ^ 2 * ((49/20 : ℝ) - (12/5 : ℝ)) - 3 * (97/40 : ℝ) * (((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2) +
    (((49/20 : ℝ) ^ 3 - (12/5 : ℝ) ^ 3) / 3) with hJ3
  set J4 : ℝ := (97/40 : ℝ) ^ 4 * L0 - 4 * (97/40 : ℝ) ^ 3 * ((49/20 : ℝ) - (12/5 : ℝ)) + 6 * (97/40 : ℝ) ^ 2 * (((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2) -
    4 * (97/40 : ℝ) * (((49/20 : ℝ) ^ 3 - (12/5 : ℝ) ^ 3) / 3) + (((49/20 : ℝ) ^ 4 - (12/5 : ℝ) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (97/40 : ℝ) + Z * (97/40 : ℝ) ^ 2 - W * (97/40 : ℝ) ^ 3 + V * (97/40 : ℝ) ^ 4) *
        log ((49/20 : ℝ) / (12/5 : ℝ)) +
        (Y - 2 * Z * (97/40 : ℝ) + 3 * W * (97/40 : ℝ) ^ 2 - 4 * V * (97/40 : ℝ) ^ 3) * ((49/20 : ℝ) - (12/5 : ℝ)) +
        (Z - 3 * W * (97/40 : ℝ) + 6 * V * (97/40 : ℝ) ^ 2) * ((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (97/40 : ℝ)) * ((49/20 : ℝ) ^ 3 - (12/5 : ℝ) ^ 3) / 3 +
        V * ((49/20 : ℝ) ^ 4 - (12/5 : ℝ) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_m1_ratio_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_m1_ratio_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_m1_ratio_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_m1_ratio_bounds.1]
  have hbp1 : (3.11252137237356791273 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.11252137237356791273 : ℝ) ≤ X := by rw [hX]; exact ker_X_m1
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_m1_ratio_bounds.1]))
  have hbp2 : (1.49205803660756393918 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.49205803660756393918 : ℝ) := by rw [hY]; exact ker_B_m1
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-1.21393487151879181828 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-1.21393487151879181828 : ℝ) ≤ Z := by rw [hZ]; exact ker_C_m1
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-1.05314935407856266569 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-1.05314935407856266569 : ℝ) := by rw [hW]; exact ker_D_m1
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.11252137237356791273 : ℝ) * L0 + (1.49205803660756393918 : ℝ) * J1 + (-1.21393487151879181828 : ℝ) * J2 + (-1.05314935407856266569 : ℝ) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (12833983379/1000000000000 : ℝ) * 5 ≤
      (3.11252137237356791273 : ℝ) * L0 + (1.49205803660756393918 : ℝ) * J1 + (-1.21393487151879181828 : ℝ) * J2 + (-1.05314935407856266569 : ℝ) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_m1_ratio_bounds.2
    linarith [hb]
  have hcongr : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 2 t = ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (123/50 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae] with x hx hxmem
    rw [Set.uIoc_of_le (by norm_num : (12/5 : ℝ) ≤ (49/20 : ℝ))] at hxmem
    exact tableKernel_eq_F1 (t := x) ⟨by linarith [hxmem.1], lt_of_le_of_lt hxmem.2 (by norm_num : (49/20 : ℝ) < 123/50)⟩
  calc (12833983379/1000000000000 : ℝ)
      ≤ (1/5) * ((3.11252137237356791273 : ℝ) * L0 + (1.49205803660756393918 : ℝ) * J1 + (-1.21393487151879181828 : ℝ) * J2 + (-1.05314935407856266569 : ℝ) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (97/40 : ℝ) + Z * (97/40 : ℝ) ^ 2 - W * (97/40 : ℝ) ^ 3 + V * (97/40 : ℝ) ^ 4) *
          log ((49/20 : ℝ) / (12/5 : ℝ)) +
          (Y - 2 * Z * (97/40 : ℝ) + 3 * W * (97/40 : ℝ) ^ 2 - 4 * V * (97/40 : ℝ) ^ 3) * ((49/20 : ℝ) - (12/5 : ℝ)) +
          (Z - 3 * W * (97/40 : ℝ) + 6 * V * (97/40 : ℝ) ^ 2) * ((49/20 : ℝ) ^ 2 - (12/5 : ℝ) ^ 2) / 2 +
          (W - 4 * V * (97/40 : ℝ)) * ((49/20 : ℝ) ^ 3 - (12/5 : ℝ) ^ 3) / 3 +
          V * ((49/20 : ℝ) ^ 4 - (12/5 : ℝ) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
          W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - (97/40 : ℝ)) + Z * (t - (97/40 : ℝ)) ^ 2 +
          W * (t - (97/40 : ℝ)) ^ 3 + V * (t - (97/40 : ℝ)) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 2 t := by rw [hcongr]

set_option maxHeartbeats 2000000 in
private theorem panel_m2 :
    (257117/100000000 : ℝ) ≤ ∫ t in (49/20 : ℝ)..(123/50 : ℝ), tableKernel 2 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (346/100 - s) + (446/100) * (log (346/100 - s) / (446/100 - s)) -
        log (9419564/1000000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) /
          (1 - sigma 3 5 4) + 4 / (s + 1) + 2 / (346/100 - s) +
          (446/100) * (-1 / ((346/100 - s) * (446/100 - s)) +
            log (346/100 - s) / (446/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
            (1 - sigma 3 5 4) - 4 / (s + 1) ^ 2 + 2 / (346/100 - s) ^ 2 +
          (446/100) * (-1 / ((346/100 - s) ^ 2 * (446/100 - s)) -
            2 / ((346/100 - s) * (446/100 - s) ^ 2) +
            2 * log (346/100 - s) / (446/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
              2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
          8 / (s + 1) ^ 3 + 4 / (346/100 - s) ^ 3 +
          (446/100) * (-2 / ((346/100 - s) ^ 3 * (446/100 - s)) -
            3 / ((346/100 - s) ^ 2 * (446/100 - s) ^ 2) -
            6 / ((346/100 - s) * (446/100 - s) ^ 3) +
            6 * log (346/100 - s) / (446/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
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
    (a := (49/20 : ℝ)) (b := (123/50 : ℝ)) (m := (491/200 : ℝ)) (L := (-40 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by simpa only [hFl, hK1] using ker_hasDerivAt (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK1, hK2] using ker_hasDerivAt2 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK2, hK3] using ker_hasDerivAt3 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK3, hK4] using ker_hasDerivAt4 (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by simpa only [hK4] using ker_F4_lower_F1 (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (491/200 : ℝ) with hX
  set Y : ℝ := K1 (491/200 : ℝ) with hY
  set Z : ℝ := K2 (491/200 : ℝ) / 2 with hZ
  set W : ℝ := K3 (491/200 : ℝ) / 6 with hW
  set V : ℝ := (-40 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (49/20 : ℝ) (123/50 : ℝ),
      X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 + W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
      W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / (5 * t)) volume (49/20 : ℝ) (123/50 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (49/20 : ℝ) ≤ (123/50 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (49/20 : ℝ) (123/50 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (t := t) (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (49/20 : ℝ) (123/50 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (49/20 : ℝ) ≤ (123/50 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
        W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / (5 * t) ≤
      ∫ t in (49/20 : ℝ)..(123/50 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
        W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
        W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (49/20 : ℝ) ≤ (123/50 : ℝ))] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
        W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / t =
      (X - Y * (491/200 : ℝ) + Z * (491/200 : ℝ) ^ 2 - W * (491/200 : ℝ) ^ 3 + V * (491/200 : ℝ) ^ 4) * log ((123/50 : ℝ) / (49/20 : ℝ)) +
        (Y - 2 * Z * (491/200 : ℝ) + 3 * W * (491/200 : ℝ) ^ 2 - 4 * V * (491/200 : ℝ) ^ 3) * ((123/50 : ℝ) - (49/20 : ℝ)) +
        (Z - 3 * W * (491/200 : ℝ) + 6 * V * (491/200 : ℝ) ^ 2) * ((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (491/200 : ℝ)) * ((123/50 : ℝ) ^ 3 - (49/20 : ℝ) ^ 3) / 3 +
        V * ((123/50 : ℝ) ^ 4 - (49/20 : ℝ) ^ 4) / 4 := by
    have ha : (0 : ℝ) < (49/20 : ℝ) := by norm_num
    have hb' : (49/20 : ℝ) ≤ (123/50 : ℝ) := by norm_num
    exact integral_envelope (a := (49/20 : ℝ)) (b := (123/50 : ℝ)) (m := (491/200 : ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) ha hb'
  set L0 : ℝ := log ((123/50 : ℝ) / (49/20 : ℝ)) with hL0
  have hL0eq : log ((123/50 : ℝ) / (49/20 : ℝ)) = L0 := by rw [hL0]
  set J1 : ℝ := ((123/50 : ℝ) - (49/20 : ℝ)) - (491/200 : ℝ) * L0 with hJ1
  set J2 : ℝ := (491/200 : ℝ) ^ 2 * L0 - 2 * (491/200 : ℝ) * ((123/50 : ℝ) - (49/20 : ℝ)) + (((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(491/200 : ℝ) ^ 3 * L0 + 3 * (491/200 : ℝ) ^ 2 * ((123/50 : ℝ) - (49/20 : ℝ)) - 3 * (491/200 : ℝ) * (((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2) +
    (((123/50 : ℝ) ^ 3 - (49/20 : ℝ) ^ 3) / 3) with hJ3
  set J4 : ℝ := (491/200 : ℝ) ^ 4 * L0 - 4 * (491/200 : ℝ) ^ 3 * ((123/50 : ℝ) - (49/20 : ℝ)) + 6 * (491/200 : ℝ) ^ 2 * (((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2) -
    4 * (491/200 : ℝ) * (((123/50 : ℝ) ^ 3 - (49/20 : ℝ) ^ 3) / 3) + (((123/50 : ℝ) ^ 4 - (49/20 : ℝ) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (491/200 : ℝ) + Z * (491/200 : ℝ) ^ 2 - W * (491/200 : ℝ) ^ 3 + V * (491/200 : ℝ) ^ 4) *
        log ((123/50 : ℝ) / (49/20 : ℝ)) +
        (Y - 2 * Z * (491/200 : ℝ) + 3 * W * (491/200 : ℝ) ^ 2 - 4 * V * (491/200 : ℝ) ^ 3) * ((123/50 : ℝ) - (49/20 : ℝ)) +
        (Z - 3 * W * (491/200 : ℝ) + 6 * V * (491/200 : ℝ) ^ 2) * ((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (491/200 : ℝ)) * ((123/50 : ℝ) ^ 3 - (49/20 : ℝ) ^ 3) / 3 +
        V * ((123/50 : ℝ) ^ 4 - (49/20 : ℝ) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_m2_ratio_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_m2_ratio_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_m2_ratio_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_m2_ratio_bounds.1]
  have hbp1 : (3.15616141737491519945 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.15616141737491519945 : ℝ) ≤ X := by rw [hX]; exact ker_X_m2
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_m2_ratio_bounds.1]))
  have hbp2 : (1.41628273698336530287 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.41628273698336530287 : ℝ) := by rw [hY]; exact ker_B_m2
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-1.31355129018158101507 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-1.31355129018158101507 : ℝ) ≤ Z := by rw [hZ]; exact ker_C_m2
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-1.16270251727448382674 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-1.16270251727448382674 : ℝ) := by rw [hW]; exact ker_D_m2
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.15616141737491519945 : ℝ) * L0 + (1.41628273698336530287 : ℝ) * J1 + (-1.31355129018158101507 : ℝ) * J2 + (-1.16270251727448382674 : ℝ) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (257117/100000000 : ℝ) * 5 ≤
      (3.15616141737491519945 : ℝ) * L0 + (1.41628273698336530287 : ℝ) * J1 + (-1.31355129018158101507 : ℝ) * J2 + (-1.16270251727448382674 : ℝ) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_m2_ratio_bounds.2
    linarith [hb]
  have hcongr : ∫ t in (49/20 : ℝ)..(123/50 : ℝ), tableKernel 2 t = ∫ t in (49/20 : ℝ)..(123/50 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (123/50 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae] with x hx hxmem
    rw [Set.uIoc_of_le (by norm_num : (49/20 : ℝ) ≤ (123/50 : ℝ))] at hxmem
    exact tableKernel_eq_F1 (t := x) ⟨by linarith [hxmem.1], lt_of_le_of_ne hxmem.2 hx⟩
  calc (257117/100000000 : ℝ)
      ≤ (1/5) * ((3.15616141737491519945 : ℝ) * L0 + (1.41628273698336530287 : ℝ) * J1 + (-1.31355129018158101507 : ℝ) * J2 + (-1.16270251727448382674 : ℝ) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (491/200 : ℝ) + Z * (491/200 : ℝ) ^ 2 - W * (491/200 : ℝ) ^ 3 + V * (491/200 : ℝ) ^ 4) *
          log ((123/50 : ℝ) / (49/20 : ℝ)) +
          (Y - 2 * Z * (491/200 : ℝ) + 3 * W * (491/200 : ℝ) ^ 2 - 4 * V * (491/200 : ℝ) ^ 3) * ((123/50 : ℝ) - (49/20 : ℝ)) +
          (Z - 3 * W * (491/200 : ℝ) + 6 * V * (491/200 : ℝ) ^ 2) * ((123/50 : ℝ) ^ 2 - (49/20 : ℝ) ^ 2) / 2 +
          (W - 4 * V * (491/200 : ℝ)) * ((123/50 : ℝ) ^ 3 - (49/20 : ℝ) ^ 3) / 3 +
          V * ((123/50 : ℝ) ^ 4 - (49/20 : ℝ) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
          W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (49/20 : ℝ)..(123/50 : ℝ), (X + Y * (t - (491/200 : ℝ)) + Z * (t - (491/200 : ℝ)) ^ 2 +
          W * (t - (491/200 : ℝ)) ^ 3 + V * (t - (491/200 : ℝ)) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (49/20 : ℝ)..(123/50 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (49/20 : ℝ)..(123/50 : ℝ), tableKernel 2 t := by rw [hcongr]

set_option maxHeartbeats 2000000 in
private theorem panel_m3 :
    (10327553/1000000000 : ℝ) ≤ ∫ t in (123/50 : ℝ)..(5/2 : ℝ), tableKernel 2 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * sigma0 s + 5 * log (s + 1) -
        log (3259169144/100000000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) * (log ((s + 2) / 3) / (s + 1)) /
          (1 - sigma 3 5 4) + 5 / (s + 1) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
            (1 - sigma 3 5 4) - 5 / (s + 1) ^ 2 with hK2
  set K3 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
              2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
          10 / (s + 1) ^ 3 with hK3
  set K4 : ℝ → ℝ := fun s : ℝ => log (1024 / (3259169144/100000000)) *
            (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
              3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
              6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
          30 / (s + 1) ^ 4 with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (123/50 : ℝ)) (b := (5/2 : ℝ)) (m := (62/25 : ℝ)) (L := (-1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by simpa only [hFl, hK1] using kerF2_hasDerivAt (t := t) (by linarith [ht.1]) hK)
    (fun t ht => by simpa only [hK1, hK2] using kerF2_hasDerivAt2 (t := t) (by linarith [ht.1]) hK)
    (fun t ht => by simpa only [hK2, hK3] using kerF2_hasDerivAt3 (t := t) (by linarith [ht.1]) hK)
    (fun t ht => by simpa only [hK3, hK4] using kerF2_hasDerivAt4 (t := t) (by linarith [ht.1]) hK)
    (fun t ht => by simpa only [hK4] using ker_F4_lower_F2 (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (62/25 : ℝ) with hX
  set Y : ℝ := K1 (62/25 : ℝ) with hY
  set Z : ℝ := K2 (62/25 : ℝ) / 2 with hZ
  set W : ℝ := K3 (62/25 : ℝ) / 6 with hW
  set V : ℝ := (-1 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (123/50 : ℝ) (5/2 : ℝ),
      X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 + W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
      W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / (5 * t)) volume (123/50 : ℝ) (5/2 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (123/50 : ℝ) ≤ (5/2 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (123/50 : ℝ) (5/2 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (kerF2_hasDerivAt (t := t) (by linarith [ht.1]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (123/50 : ℝ) (5/2 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (123/50 : ℝ) ≤ (5/2 : ℝ))] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
        W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / (5 * t) ≤
      ∫ t in (123/50 : ℝ)..(5/2 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
        W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
        W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (123/50 : ℝ) ≤ (5/2 : ℝ))] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
        W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / t =
      (X - Y * (62/25 : ℝ) + Z * (62/25 : ℝ) ^ 2 - W * (62/25 : ℝ) ^ 3 + V * (62/25 : ℝ) ^ 4) * log ((5/2 : ℝ) / (123/50 : ℝ)) +
        (Y - 2 * Z * (62/25 : ℝ) + 3 * W * (62/25 : ℝ) ^ 2 - 4 * V * (62/25 : ℝ) ^ 3) * ((5/2 : ℝ) - (123/50 : ℝ)) +
        (Z - 3 * W * (62/25 : ℝ) + 6 * V * (62/25 : ℝ) ^ 2) * ((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (62/25 : ℝ)) * ((5/2 : ℝ) ^ 3 - (123/50 : ℝ) ^ 3) / 3 +
        V * ((5/2 : ℝ) ^ 4 - (123/50 : ℝ) ^ 4) / 4 := by
    have ha : (0 : ℝ) < (123/50 : ℝ) := by norm_num
    have hb' : (123/50 : ℝ) ≤ (5/2 : ℝ) := by norm_num
    exact integral_envelope (a := (123/50 : ℝ)) (b := (5/2 : ℝ)) (m := (62/25 : ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) ha hb'
  set L0 : ℝ := log ((5/2 : ℝ) / (123/50 : ℝ)) with hL0
  have hL0eq : log ((5/2 : ℝ) / (123/50 : ℝ)) = L0 := by rw [hL0]
  set J1 : ℝ := ((5/2 : ℝ) - (123/50 : ℝ)) - (62/25 : ℝ) * L0 with hJ1
  set J2 : ℝ := (62/25 : ℝ) ^ 2 * L0 - 2 * (62/25 : ℝ) * ((5/2 : ℝ) - (123/50 : ℝ)) + (((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(62/25 : ℝ) ^ 3 * L0 + 3 * (62/25 : ℝ) ^ 2 * ((5/2 : ℝ) - (123/50 : ℝ)) - 3 * (62/25 : ℝ) * (((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2) +
    (((5/2 : ℝ) ^ 3 - (123/50 : ℝ) ^ 3) / 3) with hJ3
  set J4 : ℝ := (62/25 : ℝ) ^ 4 * L0 - 4 * (62/25 : ℝ) ^ 3 * ((5/2 : ℝ) - (123/50 : ℝ)) + 6 * (62/25 : ℝ) ^ 2 * (((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2) -
    4 * (62/25 : ℝ) * (((5/2 : ℝ) ^ 3 - (123/50 : ℝ) ^ 3) / 3) + (((5/2 : ℝ) ^ 4 - (123/50 : ℝ) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (62/25 : ℝ) + Z * (62/25 : ℝ) ^ 2 - W * (62/25 : ℝ) ^ 3 + V * (62/25 : ℝ) ^ 4) *
        log ((5/2 : ℝ) / (123/50 : ℝ)) +
        (Y - 2 * Z * (62/25 : ℝ) + 3 * W * (62/25 : ℝ) ^ 2 - 4 * V * (62/25 : ℝ) ^ 3) * ((5/2 : ℝ) - (123/50 : ℝ)) +
        (Z - 3 * W * (62/25 : ℝ) + 6 * V * (62/25 : ℝ) ^ 2) * ((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2 +
        (W - 4 * V * (62/25 : ℝ)) * ((5/2 : ℝ) ^ 3 - (123/50 : ℝ) ^ 3) / 3 +
        V * ((5/2 : ℝ) ^ 4 - (123/50 : ℝ) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_m3_ratio_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_m3_ratio_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_m3_ratio_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_m3_ratio_bounds.1]
  have hbp1 : (3.20159435559419546451 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.20159435559419546451 : ℝ) ≤ X := by rw [hX]; exact ker_X_m3
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_m3_ratio_bounds.1]))
  have hbp2 : (1.91638159745015108273 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.91638159745015108273 : ℝ) := by rw [hY]; exact ker_B_m3
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-0.14186251234882604832 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-0.14186251234882604832 : ℝ) ≤ Z := by rw [hZ]; exact ker_C_m3
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (0.01724520341134847308 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (0.01724520341134847308 : ℝ) := by rw [hW]; exact ker_D_m3
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.20159435559419546451 : ℝ) * L0 + (1.91638159745015108273 : ℝ) * J1 + (-0.14186251234882604832 : ℝ) * J2 + (0.01724520341134847308 : ℝ) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (10327553/1000000000 : ℝ) * 5 ≤
      (3.20159435559419546451 : ℝ) * L0 + (1.91638159745015108273 : ℝ) * J1 + (-0.14186251234882604832 : ℝ) * J2 + (0.01724520341134847308 : ℝ) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_m3_ratio_bounds.2
    linarith [hb]
  have hcongr : ∫ t in (123/50 : ℝ)..(5/2 : ℝ), tableKernel 2 t = ∫ t in (123/50 : ℝ)..(5/2 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (123/50 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae] with x hx hxmem
    rw [Set.uIoc_of_le (by norm_num : (123/50 : ℝ) ≤ (5/2 : ℝ))] at hxmem
    exact tableKernel_eq_F2 (t := x) ⟨hxmem.1, hxmem.2⟩
  calc (10327553/1000000000 : ℝ)
      ≤ (1/5) * ((3.20159435559419546451 : ℝ) * L0 + (1.91638159745015108273 : ℝ) * J1 + (-0.14186251234882604832 : ℝ) * J2 + (0.01724520341134847308 : ℝ) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (62/25 : ℝ) + Z * (62/25 : ℝ) ^ 2 - W * (62/25 : ℝ) ^ 3 + V * (62/25 : ℝ) ^ 4) *
          log ((5/2 : ℝ) / (123/50 : ℝ)) +
          (Y - 2 * Z * (62/25 : ℝ) + 3 * W * (62/25 : ℝ) ^ 2 - 4 * V * (62/25 : ℝ) ^ 3) * ((5/2 : ℝ) - (123/50 : ℝ)) +
          (Z - 3 * W * (62/25 : ℝ) + 6 * V * (62/25 : ℝ) ^ 2) * ((5/2 : ℝ) ^ 2 - (123/50 : ℝ) ^ 2) / 2 +
          (W - 4 * V * (62/25 : ℝ)) * ((5/2 : ℝ) ^ 3 - (123/50 : ℝ) ^ 3) / 3 +
          V * ((5/2 : ℝ) ^ 4 - (123/50 : ℝ) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
          W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (123/50 : ℝ)..(5/2 : ℝ), (X + Y * (t - (62/25 : ℝ)) + Z * (t - (62/25 : ℝ)) ^ 2 +
          W * (t - (62/25 : ℝ)) ^ 3 + V * (t - (62/25 : ℝ)) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (123/50 : ℝ)..(5/2 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (123/50 : ℝ)..(5/2 : ℝ), tableKernel 2 t := by rw [hcongr]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[12/5, 49/20]` of `a_{3,4}`:
quadrature value 0.012834022807, stated bound leaves 3.94e-08. MEDIUM. -/
theorem leaf_left :
    (12833983379/1000000000000 : ℝ) ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 2 t := by
  exact panel_m1

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[49/20, 5/2]` of `a_{3,4}`:
quadrature value 0.012898756047, stated bound leaves 3.94e-08. MEDIUM. -/
theorem leaf_right :
    (6449358311/500000000000 : ℝ) ≤ ∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 2 t := by
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 2) volume (49/20 : ℝ) (123/50 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; constructor <;> norm_num)
      (by rw [Set.mem_uIcc]; constructor <;> norm_num))
  have h2 : IntervalIntegrable (tableKernel 2) volume (123/50 : ℝ) (5/2 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; constructor <;> norm_num)
      (by rw [Set.mem_uIcc]; constructor <;> norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h2a := panel_m2
  have h3a := panel_m3
  have hn : (6449358311/500000000000 : ℝ) ≤ (257117/100000000 : ℝ) + (10327553/1000000000 : ℝ) := by
    norm_num
  linarith

/-- `Burst9Matrix.entry_2_3` from the three leaves: additivity of the integral at `49/20`. -/
theorem entry_2_3_of_leaves : (candidateMatrixQ 2 3 : ℝ) ≤ integralMatrix 2 3 := by
  have hc : (candidateMatrixQ 2 3 : ℝ) = (257327/10000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 2 3 = ∫ t in (12/5 : ℝ)..(5/2 : ℝ), tableKernel 2 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 2) volume (12/5 : ℝ) (49/20 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 2) volume (49/20 : ℝ) (5/2 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (257327/10000000 : ℝ) ≤ (12833983379/1000000000000 : ℝ) + (6449358311/500000000000 : ℝ) := by norm_num
  linarith

end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_3
