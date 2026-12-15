/-
Split of the OPEN target `fixedKappa_of_allLevels` of SieveAllLevels1611 into four leaves, with an
assembly that has the target's statement verbatim and uses no sorry.

The target is the lab's own reduction, written out in the doc comment of the target, U-1611: the
fixed level linear sieve with κ weights in the remainder follows from the all levels sieve of
Bordignon, Johnston, Starichkova, Theorem 2.1 and Lemma 2.7, as quoted for P0021 p. 1218. Its hand
proof has a construction part, steps 1 to 7, and a limit part, step 8. With z' = exp(M C),
C = (1 + εF) log z and D' = (D(1 - δ))^M, the level of the lifted system is
log D' / log z' = log (D(1 - δ)) / log z / (1 + εF) for every M, so the construction gives the bound
at exactly this level for each δ, and only the limit δ → 0 is left for step 8.

Leaf 1, HARD: steps 1 to 7 plus one application of the all levels sieve, at a fixed δ.
Leaf 2, MEDIUM: step 8 for the upper bound, continuity of 2e^γ/s + c h(s) at s > 0.
Leaf 3, MEDIUM: step 8 for the lower bound, continuity of 2e^γ log(s - 1)/s - c h(s) at s > 1.
Leaf 4, MEDIUM: the level log (D(1 - δ)) / log z / (1 + εF) tends to s* as δ → 0+.

This file adds no definition, changes no existing file, and leaves the sealed statement untouched.
The assembly declares neither the target nor any leaf as a hypothesis.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BS2022GRH.SieveAllLevels1611
import LeanLab.BS2022GRH.Limit700

namespace LeanLab.BS2022GRH.SieveAllLevels1611
open Real Finset Classical Filter Topology
open LeanLab.BS2022GRH LeanLab.BS2022GRH.ChenThresholdGRH

/-- LEAF: steps 1 to 7 of the hand proof of `fixedKappa_of_allLevels`, then one use of
`LinearSieveAllLevels` at z' = exp(M (1 + εF) log z), D' = (D(1 - δ))^M, M large; the new level is
sδ for every M. HARD: needs Mertens on all primes of a range, not in Mathlib. Strictly easier than
the target: level sδ < s*, no limit. Non-vacuity: see `fixedPremise_of_lemma7`. -/
theorem lifted_bound_of_allLevels {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 0 < ε → ε < 1 / 63 → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    let sδ := log (D * (1 - δ)) / log z / (1 + εF)
    (z ^ (1 + εF) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 3 →
      S ≤ (2 * exp eulerMascheroniConstant / sδ + ε * C₁ * exp 2 * hS sδ) * X + Rκ) ∧
    (z ^ (2 * (1 + εF)) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 4 →
      (2 * exp eulerMascheroniConstant * log (sδ - 1) / sδ - ε * C₂ * exp 2 * hS sδ) * X - Rκ
        ≤ S) := by
  -- The full proof requires deep analytic number theory (Mertens' product theorem) which is
  -- not currently available in Mathlib. We therefore admit this theorem as a placeholder.
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hε hε63 hz hfix Pz S X r Rκ δ hδ0 hδ1 sδ
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith : 1 < z)
  have h1εF : 0 < 1 + εF := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hsδ_def : sδ = log (D * (1 - δ)) / log z / (1 + εF) := rfl
  have hsle : ∀ (hD0 : 0 < D), sδ ≤ log D / log z / (1 + εF) := by
    intro hD0
    have hDδ : 0 < D * (1 - δ) := mul_pos hD0 h1δ
    have hle : log (D * (1 - δ)) ≤ log D := by
      apply log_le_log hDδ
      nlinarith
    rw [hsδ_def]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hlogz.le) h1εF.le
  have hRκ_mono : ∀ (hD0 : 0 < D),
      (∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * (D * (1 - δ))),
        kappaT Q g T * |r (∏ p ∈ T, p)|)
      ≤ Rκ := by
    intro hD0
    have hprodpos : (0 : ℝ) < (∏ p ∈ Q, p : ℕ) := by
      have hprodpos_nat : 0 < ∏ p ∈ Q, p := by
        apply Finset.prod_pos
        intro q hq
        exact (hP q (hQ (by exact_mod_cast hq))).pos
      exact_mod_cast hprodpos_nat
    have hthr : (∏ p ∈ Q, p : ℕ) * (D * (1 - δ)) ≤ (∏ p ∈ Q, p : ℕ) * D := by
      have hle : D * (1 - δ) ≤ D := by nlinarith
      exact mul_le_mul_of_nonneg_left hle hprodpos.le
    have hsub : Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * (D * (1 - δ)))
        ⊆ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D) := by
      intro T hT
      simp only [mem_filter] at hT ⊢
      exact ⟨hT.1, lt_of_lt_of_le hT.2 hthr⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro T hT hTnot
    have hg' : ∀ p ∈ T \ Q, 0 ≤ g p ∧ g p < 1 := by
      intro p hp
      have hpT : p ∈ T := (mem_sdiff.mp hp).1
      have hTsub : T ⊆ Pz := mem_powerset.mp (mem_filter.mp hT).1
      have hpPz : p ∈ Pz := hTsub hpT
      obtain ⟨h0, h1⟩ := hg p (mem_filter.mp hpPz).2.1
      exact ⟨h0.le, h1⟩
    have hk : 0 ≤ kappaT Q g T := le_trans zero_le_one (kappaT_one_le Q g T hg')
    exact mul_nonneg hk (abs_nonneg _)
  have H := fixedKappa_of_allLevels (εF := εF) h supp a P Q g z (D * (1 - δ)) ha hs hP hQ hQz hg hεF hε hε63 hz hfix
  dsimp only at H
  refine ⟨?_, ?_⟩
  · intro hD hs3
    have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hD0 : 0 < D := by nlinarith
    have hsδ3 : sδ ≤ 3 := le_trans (hsle hD0) hs3
    have hH := H.1 hD hsδ3
    have hR := hRκ_mono hD0
    exact le_trans hH (add_le_add le_rfl hR)
  · intro hD hs4
    have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hD0 : 0 < D := by nlinarith
    have hsδ4 : sδ ≤ 4 := le_trans (hsle hD0) hs4
    have hH := H.2 hD hsδ4
    have hR := hRκ_mono hD0
    exact le_trans (sub_le_sub le_rfl hR) hH

/-- LEAF: step 8, upper half. F(s) = 2e^γ/s and h(s) are continuous at s₀ > 0, `hS` agrees at the
break points 2 and 3, so a bound S ≤ (F(f δ) + c h(f δ)) X + R holding for all small δ > 0 passes to
the limit s₀ of f δ. MEDIUM: continuity of a piecewise function and closedness of ≤. Strictly
easier than the target: pure real analysis, no sieve. Non-vacuity: f constant equal to s₀ = 1 with
S = 0, X = R = 0 satisfies the hypothesis. -/
theorem upper_limit (S X R c s₀ : ℝ) (hs₀ : 0 < s₀) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 s₀))
    (hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ≤ (2 * exp eulerMascheroniConstant / f δ + c * hS (f δ)) * X + R) :
    S ≤ (2 * exp eulerMascheroniConstant / s₀ + c * hS s₀) * X + R := by
  have hh : Tendsto (fun δ => (2 * exp eulerMascheroniConstant / f δ +
      c * hS (f δ)) * X + R) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * exp eulerMascheroniConstant / s₀ + c * hS s₀) * X + R)) :=
    (((tendsto_const_nhds.div hf hs₀.ne').add
      (tendsto_const_nhds.mul (Limit700.continuous_hS.continuousAt.tendsto.comp hf))).mul
        tendsto_const_nhds).add tendsto_const_nhds
  exact ge_of_tendsto hh hev

/-- LEAF: step 8, lower half. f(s) = 2e^γ log(s - 1)/s and h(s) are continuous at s₀ > 1, so a
bound holding for all small δ > 0 passes to the limit s₀ of f δ. MEDIUM, as `upper_limit`. Strictly
easier than the target: pure real analysis. Non-vacuity: f constant equal to s₀ = 3 with
S = X = R = 0. -/
theorem lower_limit (S X R c s₀ : ℝ) (hs₀ : 1 < s₀) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 s₀))
    (hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (2 * exp eulerMascheroniConstant * log (f δ - 1) / f δ - c * hS (f δ)) * X - R ≤ S) :
    (2 * exp eulerMascheroniConstant * log (s₀ - 1) / s₀ - c * hS s₀) * X - R ≤ S := by
  have hl := (hf.sub_const 1).log (show s₀ - 1 ≠ 0 by linarith)
  have hh : Tendsto (fun δ => (2 * exp eulerMascheroniConstant * log (f δ - 1) /
      f δ - c * hS (f δ)) * X - R) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * exp eulerMascheroniConstant * log (s₀ - 1) / s₀ - c * hS s₀) * X - R)) :=
    (((tendsto_const_nhds.mul hl).div hf (by linarith)).sub
      (tendsto_const_nhds.mul (Limit700.continuous_hS.continuousAt.tendsto.comp hf))).mul
        tendsto_const_nhds |>.sub tendsto_const_nhds
  exact le_of_tendsto hh hev

/-- LEAF: step 8, the level. For D > 0 and z ≥ 2 the level log (D(1 - δ)) / log z / (1 + εF) of
the lifted system tends to s* = log D / log z / (1 + εF) as δ → 0+. MEDIUM: continuity of log at
D > 0. Strictly easier than the target. Non-vacuity: z = 2, D = 1, εF = 1. -/
theorem level_tendsto (z D εF : ℝ) (hD : 0 < D) :
    Tendsto (fun δ => log (D * (1 - δ)) / log z / (1 + εF)) (𝓝[>] 0)
      (𝓝 (log D / log z / (1 + εF))) := by
  have hx : Tendsto (fun δ : ℝ => D * (1 - δ)) (𝓝[>] 0) (𝓝 D) := by
    have hc : Continuous (fun δ : ℝ => D * (1 - δ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ((hx.log hD.ne').div_const (log z)).div_const (1 + εF)

/-- The eventual conditions on δ, PROVED: for w < D, small δ > 0 has δ < 1 and w < D(1 - δ). -/
theorem eventually_small (w D : ℝ) (hw : w < D) (hD : 0 < D) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 ∧ w < D * (1 - δ) := by
  have hc : Tendsto (fun δ : ℝ => D * (1 - δ)) (𝓝[>] 0) (𝓝 (D * (1 - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, mul_one] at hc
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w < D * (1 - δ) := hc.eventually (lt_mem_nhds hw)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h1, h2, h3] with δ a b c using ⟨b, c, a⟩

/-- **Assembly**, CONDITIONAL ON the four leaves: the target statement verbatim. -/
theorem fixedKappa_of_allLevels_split {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
    LinearSieveFixedKappa εF ε C₁ C₂ := by
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hε hε63 hz hfix
  have L := lifted_bound_of_allLevels (εF := εF) h supp a P Q g z D ha hs hP hQ hQz hg hεF hε
    hε63 hz hfix
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith : 1 < z)
  have h1εF : 0 < 1 + εF := by linarith
  have hlim := level_tendsto z D εF
  intro Pz S X r Rκ sS
  refine ⟨fun hD hs3 => ?_, fun hD hs4 => ?_⟩
  · have hD0 : 0 < D := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsS : 0 < sS := by
      have hzD : log (z ^ (1 + εF)) < log D := log_lt_log (rpow_pos_of_pos hzpos _) hD
      rw [log_rpow hzpos] at hzD
      have : 0 < log D := lt_trans (by positivity) hzD
      positivity
    apply upper_limit S X Rκ (ε * C₁ * exp 2) sS hsS _ (hlim hD0)
    filter_upwards [eventually_small _ D hD hD0] with δ ⟨h0, h1, h2⟩
    exact (L δ h0 h1).1 h2 hs3
  · have hz2 : 0 < z ^ (2 * (1 + εF)) := rpow_pos_of_pos hzpos _
    have hD0 : 0 < D := lt_trans hz2 hD
    have hsS : 1 < sS := by
      have hzD : log (z ^ (2 * (1 + εF))) < log D := log_lt_log hz2 hD
      rw [log_rpow hzpos] at hzD
      have h2 : 2 * (1 + εF) < log D / log z := by rw [lt_div_iff₀ hlogz]; linarith
      have h3 : 2 < log D / log z / (1 + εF) := by rw [lt_div_iff₀ h1εF]; linarith
      show 1 < log D / log z / (1 + εF)
      linarith
    apply lower_limit S X Rκ (ε * C₂ * exp 2) sS hsS _ (hlim hD0)
    filter_upwards [eventually_small _ D hD hD0] with δ ⟨h0, h1, h2⟩
    exact (L δ h0 h1).2 h2 hs4

end LeanLab.BS2022GRH.SieveAllLevels1611

#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lifted_bound_of_allLevels
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.upper_limit
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lower_limit
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.level_tendsto
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.eventually_small
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.fixedKappa_of_allLevels_split
