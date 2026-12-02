/-
P0093 page 156 equation 4.1 and page 159 equation 5.1.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Core519

namespace LeanLab.Linnik1951.Task519

open Filter Set
open scoped Topology

/-- On a negative real part segment with opposite endpoint signs, a continuous
logarithm cannot agree with the principal logarithm at both endpoints. -/
theorem log_disagrees_at_endpoint774 {f G : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hre : ∀ t ∈ Icc a b, (f t).re < 0) (ha : (f a).im < 0) (hb : 0 < (f b).im)
    (hG : ContinuousOn G (Icc a b)) (hexp : ∀ t ∈ Icc a b, Complex.exp (G t) = f t) :
    G a ≠ Complex.log (f a) ∨ G b ≠ Complex.log (f b) := by
  by_contra! heq
  have hneg : (G a).im < 0 := by
    rw [heq.1, Complex.log_im]
    exact Complex.arg_neg_iff.mpr ha
  have hpos : 0 ≤ (G b).im := by
    rw [heq.2, Complex.log_im]
    exact Complex.arg_nonneg_iff.mpr hb.le
  obtain ⟨t, ht, hz⟩ :=
    intermediate_value_Icc hab (Complex.continuous_im.comp_continuousOn hG) ⟨hneg.le, hpos⟩
  have hreal := congrArg Complex.re (hexp t ht)
  change (G t).im = 0 at hz
  rw [Complex.exp_re, hz, Real.cos_zero, mul_one] at hreal
  linarith [hre t ht, Real.exp_pos (G t).re]

/-- Strict sign bounds on the critical segment persist on the Mellin line
for all sufficiently large N. The real part bound is uniform by compactness. -/
theorem negative_segment_eventually_mellin774 {f : ℂ → ℂ} (hf : Continuous f)
    {a b : ℝ}
    (hre : ∀ t ∈ Icc a b, (f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re < 0)
    (ha : (f ((1 / 2 : ℂ) + (a : ℂ) * Complex.I)).im < 0)
    (hb : 0 < (f ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)).im) :
    ∀ᶠ N : ℕ in atTop,
      (∀ t ∈ Icc a b, (f (mellinLine519 N t)).re < 0) ∧
        (f (mellinLine519 N a)).im < 0 ∧ 0 < (f (mellinLine519 N b)).im := by
  let F : ℝ × ℝ → ℂ := fun p => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hF : Continuous F := by fun_prop
  have hreal : IsOpen {p | (F p).re < 0} :=
    isOpen_lt (Complex.continuous_re.comp hF) continuous_const
  have hsub : ({1 / 2} : Set ℝ) ×ˢ Icc a b ⊆ {p | (F p).re < 0} := by
    rintro ⟨σ, t⟩ ⟨hσ, ht⟩
    rw [Set.mem_singleton_iff] at hσ
    change σ = 1 / 2 at hσ
    subst σ
    simpa [F] using hre t ht
  obtain ⟨U, V, hU, _, hhalf, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hreal hsub
  have hσ : Tendsto (fun N : ℕ => 1 / 2 + 1 / Real.log N) atTop (𝓝 (1 / 2)) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div, Pi.inv_apply, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlog.inv_tendsto_atTop
  have hre' := hσ.eventually (hU.mem_nhds (hhalf (mem_singleton _)))
  have him (t : ℝ) : Continuous (fun σ : ℝ => (F (σ, t)).im) := by
    exact Complex.continuous_im.comp <| hF.comp (continuous_id.prodMk continuous_const)
  have ha' : ∀ᶠ σ : ℝ in 𝓝 (1 / 2), (F (σ, a)).im < 0 :=
    (him a).continuousAt.eventually_lt continuousAt_const (by simpa [F] using ha)
  have hb' : ∀ᶠ σ : ℝ in 𝓝 (1 / 2), 0 < (F (σ, b)).im :=
    continuousAt_const.eventually_lt (him b).continuousAt (by simpa [F] using hb)
  filter_upwards [hre', hσ.eventually ha', hσ.eventually hb'] with N hN hNa hNb
  refine ⟨fun t ht => ?_, hNa, hNb⟩
  exact hUV (show (1 / 2 + 1 / Real.log N, t) ∈ U ×ˢ V from ⟨hN, hV ht⟩)

/-- A negative real part segment on the critical line, with imaginary parts
of opposite sign at its endpoints, refutes the entire eventual line bound.
The critical segment is a hypothesis. No zero hypothesis is needed. -/
theorem not_line_bound_lnL519_of_critical_segment774
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a b : ℝ} (hab : a ≤ b)
    (hre : ∀ t ∈ Icc a b,
      (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re < 0)
    (ha : (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (a : ℂ) * Complex.I)).im < 0)
    (hb : 0 < (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)).im) :
    ¬ (∃ B0 : ℝ, 0 < B0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          Continuous (fun t : ℝ =>
            Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t))) ∧
          ∀ t : ℝ, ‖Complex.log (DirichletCharacter.LFunction χ (mellinLine519 N t))‖ ≤
            B0 * Real.log ((N : ℝ) * (|t| + 2)) ^ 3) := by
  rintro ⟨B0, _, N0, hbound⟩
  have hsign := negative_segment_eventually_mellin774
    (DirichletCharacter.differentiable_LFunction hχ).continuous hre ha hb
  obtain ⟨N, ⟨hNre, hNa, hNb⟩, hlarge⟩ :=
    (hsign.and (eventually_ge_atTop (max (N0 + 1) (q ^ 7)))).exists
  have hq : 1 ≤ q := by have := NeZero.ne q; omega
  have hqN : (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    have hpow : ((q : ℝ) ^ (7 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast (by omega : q ^ 7 ≤ N)
    calc
      (q : ℝ) = (((q : ℝ) ^ (7 : ℕ)) ^ (1 / 7 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      _ ≤ (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hcont := (hbound N (by omega) q hq hqN χ hχ).1
  have hne (t : ℝ) (ht : t ∈ Icc a b) :
      DirichletCharacter.LFunction χ (mellinLine519 N t) ≠ 0 := by
    intro h
    simpa [h] using hNre t ht
  exact (log_disagrees_at_endpoint774 hab hNre hNa hNb hcont.continuousOn
    (fun t ht => Complex.exp_log (hne t ht))).elim (fun h => h rfl) (fun h => h rfl)

end LeanLab.Linnik1951.Task519
