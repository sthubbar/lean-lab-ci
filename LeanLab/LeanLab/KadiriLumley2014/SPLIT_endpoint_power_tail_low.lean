/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 7 display 2.47 and Table 2 on page 13.
SPLIT of the HARD leaf endpoint_power_tail_low_S1k of SPLIT_endpoint_high_height_zero_tail_low.lean,
ROUTE BURST S1 burst-20261127, unit S1-05 p4.
Display 2.47 is a sum over positive ordinates only. The leaf on main is stated for both signs.
This file PROVES the sign reduction: the zeros of zeta are symmetric under complex conjugation
with equal multiplicity, by riemannZeta_conj of Mathlib and order_conj of
HelfgottMajor/ZeroCount1623.lean, so the negative ordinates add at most the positive bound
again. What is left is the one sign display 2.47 with constant 1, the new LEAF
endpoint_power_tail_pos_S1k, the same shape as the private power_tail of ZeroBounds259.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_high_height_zero_tail_low
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.KadiriLumley2014.PROVE_endpoint_power_tail_pos_low4364

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64

/-- Zeta at a point equals the conjugate of zeta at the conjugate point, from riemannZeta_conj. -/
theorem riemannZeta_eq_conj_conj_S1k :
    riemannZeta = fun z : ℂ => conj (riemannZeta (conj z)) := by
  funext z
  rw [riemannZeta_conj, Complex.conj_conj]

/-- A zero of zeta and its conjugate have the same multiplicity, away from the pole at 1. -/
theorem analyticOrderNatAt_zeta_conj_S1k {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have han : AnalyticAt ℂ riemannZeta ρ := by
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hρ
  have h := LeanLab.HelfgottMajor.ZeroCount1623.order_conj han
  simp only [analyticOrderNatAt]
  rw [← riemannZeta_eq_conj_conj_S1k] at h
  rw [h]

/-- The conjugate of a zero in the open critical strip, again a zero in the open strip. -/
noncomputable def stripZeroConjS1k (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
  ⟨conj (ρ : ℂ), by rw [riemannZeta_conj, ρ.2.1, map_zero], by simpa using ρ.2.2.1,
    by simpa using ρ.2.2.2⟩

theorem stripZeroConjS1k_injective : Function.Injective stripZeroConjS1k := by
  intro a b h
  apply Subtype.ext
  have h1 := congrArg (fun x : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => conj (x : ℂ)) h
  simpa [stripZeroConjS1k] using h1

/-- LEAF: page 7 display 2.47, one sign, at the heights H = 3.061e10 of Platt 2011 and
H = 3e12 of Platt and Trudgian 2021, for the parameter m of the sixteen rows of log index at most
57 of Table 2 on page 13, m from 5 to 59: the finite sums over positive ordinates above H of the
multiplicity over the ordinate to the power m + 1 are at most 1 / H^m. From the Riemann von
Mangoldt count with Rosser's error, input d of Theorem 3.2, by partial summation; the lab proves
the tsum form at 3.061e10 with bound zeroS3 m as the private power_tail of ZeroBounds259.
Uncertified main term (log (H / 2 pi) / m + 1 / m^2) / (2 pi), at most about 0.86 at m = 5 and
H = 3e12. Class HARD. -/
theorem endpoint_power_tail_pos_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / H ^ r.m := by
  classical
  apply power_tail_pos_low4364_S1k (m := r.m) hH ?_ t
  intro V hV
  exact endpoint_power_window_low4364_S1k hr hlow hH hV

/-- Assembly: the exact statement of endpoint_power_tail_low_S1k, from the one sign leaf and the
PROVED conjugation symmetry of the zeros with multiplicity. -/
theorem endpoint_power_tail_low_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      2 / H ^ r.m := by
  have hH0 : 0 ≤ H := by rcases hH with rfl | rfl <;> norm_num
  set f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) with hf
  set u := s.filter (fun ρ => ¬ |ρ.1.im| ≤ H) with hu
  rw [← Finset.sum_filter_add_sum_filter_not u (fun ρ => H < ρ.1.im)]
  have hpos : u.filter (fun ρ => H < ρ.1.im) = s.filter (fun ρ => H < ρ.1.im) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [abs_of_pos (by linarith)]
      linarith
  have hneg : u.filter (fun ρ => ¬ H < ρ.1.im) = s.filter (fun ρ => ρ.1.im < -H) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h1, h2⟩
      push_neg at h1 h2
      rcases le_or_gt 0 ρ.1.im with h0 | h0
      · rw [abs_of_nonneg h0] at h1; linarith
      · rw [abs_of_neg h0] at h1; linarith
    · intro h
      refine ⟨?_, by linarith⟩
      rw [abs_of_neg (by linarith)]
      linarith
  rw [hpos, hneg]
  have h1 := endpoint_power_tail_pos_S1k hr hlow hH s
  set t := (s.filter (fun ρ => ρ.1.im < -H)).image stripZeroConjS1k with ht
  have hsum : ∑ ρ ∈ s.filter (fun ρ => ρ.1.im < -H), f ρ = ∑ ρ ∈ t, f ρ := by
    rw [ht, Finset.sum_image (fun a _ b _ hab => stripZeroConjS1k_injective hab)]
    apply Finset.sum_congr rfl
    intro ρ _
    have hne : (ρ : ℂ) ≠ 1 := by
      intro h1; have := ρ.2.2.2; rw [h1] at this; norm_num at this
    simp only [hf, stripZeroConjS1k, Complex.conj_im, abs_neg]
    rw [analyticOrderNatAt_zeta_conj_S1k hne]
  have htf : t.filter (fun ρ => H < ρ.1.im) = t := by
    apply Finset.filter_true_of_mem
    intro ρ hρ
    rw [ht, Finset.mem_image] at hρ
    obtain ⟨a, ha, rfl⟩ := hρ
    have := (Finset.mem_filter.mp ha).2
    simp only [stripZeroConjS1k, Complex.conj_im]
    linarith
  have h2 := endpoint_power_tail_pos_S1k hr hlow hH t
  rw [htf] at h2
  rw [hsum]
  have e : (2 : ℝ) / H ^ r.m = 1 / H ^ r.m + 1 / H ^ r.m := by ring
  rw [e]
  exact add_le_add h1 h2

#print axioms riemannZeta_eq_conj_conj_S1k
#print axioms analyticOrderNatAt_zeta_conj_S1k
#print axioms stripZeroConjS1k_injective
#print axioms endpoint_power_tail_low_split_S1k

end LeanLab.KadiriLumley2014.Task92
