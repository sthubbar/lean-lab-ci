/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 Section 2.5, page 7 display 2.47 and
Table 2 on page 13. SPLIT of the HARD leaf endpoint_power_tail_pos_S1k of
SPLIT_endpoint_power_tail_low.lean, ROUTE BURST S1 burst-20261127, unit S1-05 p5.
Any finite set of zeros lies below some height V, so its partial sum above H is at most the
window sum over all positive ordinates in H to V, which is positiveZeroSum of the window, the
object of zero_window_partial_summation in CountParts399.lean. This reduction is PROVED here with
the finite cutoff positiveZerosBelow of ZeroFinite399.lean. Left is the window form of display
2.47 uniformly in V, the new LEAF endpoint_power_window_S1k.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_power_tail_low
import LeanLab.KadiriLumley2014.CountParts399

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64 Task259 Task399

/-- LEAF: page 7 display 2.47 in window form, one sign: for every V at least H, the sum with
multiplicity over the zeros of ordinate in H to V of 1 over the ordinate to the power m + 1 is at
most 1 / H^m, at H = 3.061e10 and H = 3e12, for the parameter m from 5 to 59 of the sixteen rows
of log index at most 57 of Table 2 on page 13. By zero_window_partial_summation of
CountParts399.lean against the Rosser count, input d of Theorem 3.2. Uncertified main term
(log (H / 2 pi) / m + 1 / m^2) / (2 pi), at most about 0.86. Class HARD. -/
theorem endpoint_power_window_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    {V : ℝ} (hV : H ≤ V) :
    positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (r.m + 1) else 0) ≤
      1 / H ^ r.m :=
  -- PROVED, not open: the identical statement, under the same name suffix, is
  -- endpoint_power_window_low4364_S1k of PROVE_endpoint_power_window_low4364.lean, which is
  -- already in this file's import closure through SPLIT_endpoint_power_tail_low and
  -- PROVE_endpoint_power_tail_pos_low4364.
  endpoint_power_window_low4364_S1k hr hlow hH hV

/-- Assembly: the exact statement of endpoint_power_tail_pos_S1k from the window leaf, by the
finite cutoff positiveZerosBelow at a height above every zero of the given finite set. -/
theorem endpoint_power_tail_pos_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / H ^ r.m := by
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
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) with hg
  have hsub : t.filter (fun ρ => H < ρ.1.im) ⊆
      (positiveZerosBelow V).filter (fun ρ => H ≤ (ρ : ℂ).im) := by
    intro ρ hρ
    obtain ⟨hmem, hH'⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨mem_positiveZerosBelow.mpr ⟨by linarith, hlt ρ hmem⟩, hH'.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := g) (fun ρ _ _ => by simp only [hg]; positivity)
  refine hle.trans (le_of_eq_of_le ?_ (endpoint_power_window_S1k hr hlow hH hHV))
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

#print axioms endpoint_power_tail_pos_split_S1k

end LeanLab.KadiriLumley2014.Task92
