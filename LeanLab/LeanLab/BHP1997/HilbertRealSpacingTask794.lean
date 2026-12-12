/-
Montgomery and Vaughan 1974, Theorem 2, page 74 display 1.7 and page 82.
This proves the real Hilbert form from the lab's circular theorem by the
scaling limit used in the paper. This input is used behind P0069 page 52
display 5.21.
https://doi.org/10.1112/jlms/s2-8.1.73
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_521_mvt
import LeanLab.SchnirelmannBounds.Decomp1525bHilbert

set_option autoImplicit false

namespace LeanLab.BHP1997.Audit7577
open Filter
open scoped Topology
open LeanLab.PNTPort.LargeSieve

/-- Montgomery and Vaughan page 82. At distances strictly below a half,
the circular distance to the nearest integer equals the absolute value. -/
private theorem small_circular_gap_task794 {d : ℝ} (hd : |d| < 1 / 2) : dist0 d = |d| := by
  have h := abs_lt.mp hd
  have hr : round d = 0 := round_eq_zero_iff.mpr ⟨h.1.le, h.2⟩
  simp [dist0, hr]

/-- Montgomery and Vaughan page 82. At a nonzero gap, the scaled circular
kernel tends to the real reciprocal kernel. -/
private theorem scaled_cosecant_tendsto_task794 (d : ℝ) (hd : d ≠ 0) (a : ℂ) :
    Tendsto (fun t : ℝ => ((Real.pi * t : ℝ) : ℂ) *
      (a / (Real.sin (Real.pi * (t * d)) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (a / (d : ℂ))) := by
  let g := fun t : ℝ => a / ((d * Real.sinc (Real.pi * (t * d)) : ℝ) : ℂ)
  have hg : g 0 = a / (d : ℂ) := by simp [g]
  have hc : ContinuousAt g 0 := by
    apply continuousAt_const.div
    · fun_prop
    · simpa using (Complex.ofReal_ne_zero.mpr hd)
  rw [← hg]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hπt : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht0.ne'
  have he : d * Real.sinc (Real.pi * (t * d)) = Real.sin (Real.pi * (t * d)) / (Real.pi * t) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero ht0.ne' hd))]
    field_simp [hπt, ht0.ne', Real.pi_ne_zero, hd]
  simp only [g, he, Complex.ofReal_div, div_div_eq_mul_div, mul_div_assoc, mul_comm a]

/-- Montgomery and Vaughan page 74 display 1.7. Apply their display 1.3
to scaled frequencies and local gaps, then take the finite sum limit.
This is the exact type of the cited input behind P0069 page 52. -/
theorem hilbert_real_individual_task794 : type_of% @SPLITLeaf521MVT.mv_hilbert_inequality := by
  intro S lam δ x hδ hgap
  let f := fun t : ℝ => ∑ r ∈ S, ∑ s ∈ S.erase r,
    ((Real.pi * t : ℝ) : ℂ) * (x r * (starRingEnd ℂ) (x s) /
      (Real.sin (Real.pi * (t * (lam r - lam s))) : ℂ))
  have hf : Tendsto f (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r ∈ S, ∑ s ∈ S.erase r,
        x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ))) := by
    refine tendsto_finsetSum S (fun r hr => tendsto_finsetSum (S.erase r) fun s hs => ?_)
    obtain ⟨hsr, hsS⟩ := Finset.mem_erase.mp hs
    have hd : lam r - lam s ≠ 0 := abs_pos.mp ((hδ r hr).trans_le (hgap r hr s hsS hsr.symm))
    exact scaled_cosecant_tendsto_task794 _ hd _
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ S, ∀ s ∈ S, |t * (lam r - lam s)| < 1 / 2 := by
    simp only [eventually_all_finset]
    intro r hr s hs
    have hc : ContinuousAt (fun t : ℝ => |t * (lam r - lam s)|) 0 := by fun_prop
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by norm_num)
  refine le_of_tendsto hf.norm ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with t hsmall ht
  have ht0 : 0 < t := ht
  have hsep (r : ℕ) (hr : r ∈ S) (s : ℕ) (hs : s ∈ S) (hrs : r ≠ s) :
      t * δ r ≤ dist0 (t * lam r - t * lam s) := by
    rw [← mul_sub, small_circular_gap_task794 (hsmall r hr s hs), abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left (hgap r hr s hs hrs) ht0.le
  have hbound := LeanLab.SchnirelmannBounds.Decomp1525b.mv1974_individual_cosecant
    S (fun r => t * lam r) (fun r => t * δ r) (fun r hr => mul_pos ht0 (hδ r hr)) hsep x
  have hscale : (∑ r ∈ S, ‖x r‖ ^ 2 / (t * δ r)) = 1 / t * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    field_simp [ht0.ne', (hδ r hr).ne']
  have hf' : f t = ((Real.pi * t : ℝ) : ℂ) * ∑ r ∈ S, ∑ s ∈ S.erase r,
      x r * (starRingEnd ℂ) (x s) / (Real.sin (Real.pi * (t * lam r - t * lam s)) : ℂ) := by
    simp only [f, Finset.mul_sum, mul_sub]
  rw [hscale] at hbound
  rw [hf', norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le ht0.le)]
  calc
    _ ≤ (Real.pi * t) * (3 / 2 * (1 / t * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg Real.pi_pos.le ht0.le)
    _ = _ := by field_simp [ht0.ne']

end LeanLab.BHP1997.Audit7577
