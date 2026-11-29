/-
Cycle-free finite-cutoff reduction for the one-sign reciprocal-power tail.
It uses the proved Rosser window bound from PROVE_endpoint_power_window_low4364.lean.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.PROVE_endpoint_power_window_low4364

namespace LeanLab.KadiriLumley2014.Task92

open Real Set MeasureTheory Finset
open Task64 Task259 Task399

/-- A finite set of zeros above H has one-sign reciprocal-power sum at most the
positive-zero window sum from H up to a common finite cutoff. -/
theorem power_tail_pos_low4364_S1k {m : ℕ} {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000)
    (hwin : ∀ V : ℝ, H ≤ V →
      positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C)
    (t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      C := by
  classical
  have hH0 : 0 < H := by rcases hH with rfl | rfl <;> norm_num
  set V : ℝ := H + 1 + ∑ ρ ∈ t, |ρ.1.im| with hVdef
  have hsum0 : 0 ≤ ∑ ρ ∈ t, |ρ.1.im| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hHV : H ≤ V := by linarith
  have hlt : ∀ ρ ∈ t, ρ.1.im < V := by
    intro ρ hρ
    have h1 : |ρ.1.im| ≤ ∑ ρ ∈ t, |ρ.1.im| :=
      Finset.single_le_sum (f := fun ρ => |ρ.1.im|) (fun _ _ => abs_nonneg _) hρ
    have h2 := le_abs_self ρ.1.im
    linarith
  set g := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) with hg
  have hsub : t.filter (fun ρ => H < ρ.1.im) ⊆
      (positiveZerosBelow V).filter (fun ρ => H ≤ (ρ : ℂ).im) := by
    intro ρ hρ
    obtain ⟨hmem, hH'⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨mem_positiveZerosBelow.mpr ⟨by linarith, hlt ρ hmem⟩, hH'.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := g) (fun ρ _ _ => by simp only [hg]; positivity)
  refine hle.trans (le_of_eq_of_le ?_ (hwin V hHV))
  rw [positiveZeroSum_eq_finite V _ ?_, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hp, hv⟩ := mem_positiveZerosBelow.mp hρ
    by_cases hHρ : H ≤ (ρ : ℂ).im
    · simp only [hg, hHρ, hv, and_self, if_true, abs_of_pos hp]
      ring
    · simp [hHρ]
  · intro ρ hρ
    have : ¬ (ρ : ℂ).im < V := not_lt.mpr hρ
    simp [this]

#print axioms power_tail_pos_low4364_S1k

end LeanLab.KadiriLumley2014.Task92
