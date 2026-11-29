import LeanLab.HelfgottMajor.DecompF1602

namespace LeanLab.HelfgottMajor.Decomp269c

open Real SplitGaussian123
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. A count for a unit shell of the high zeros in P0014
page 38 display 4.26 and page 41 display 4.35. Both signs use the existing
one-sided Jensen estimate. This retains the logarithmic dependence on the conductor. -/
theorem exp_tail_abs_shell_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧
      z.re < 1 ∧ T < |z.im| ∧ ⌊|z.im|⌋₊ = n) :
    (∑ z ∈ s, (ZeroCount1623.mult χ z : ℝ)) ≤
      3200 * (((n : ℝ) + 1) * (log ((q : ℝ) * ((n : ℝ) + 1)) + 1)) := by
  classical
  let p := s.filter (fun z => 0 < z.im)
  let m := s.filter (fun z => ¬ 0 < z.im)
  let f : ℂ ↪ ℂ := ⟨starRingEnd ℂ, (starRingEnd ℂ).injective⟩
  have hp := exp_branch_shell_count q χ T n p (by
    intro z hz
    obtain ⟨hmem, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hL, hre0, hre1, ht, hn⟩ := hs z hmem
    exact ⟨hL, hre0, hre1, him, by simpa only [abs_of_pos him] using ht,
      by simpa only [abs_of_pos him] using hn⟩)
  have hm := exp_branch_shell_count q χ⁻¹ T n (m.map f) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hsz, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hL, hre0, hre1, ht, hn⟩ := hs z hsz
    have hne : z ≠ 1 := by
      intro h
      simp [h] at hre1
    have habs : |z.im| = -z.im := abs_of_nonpos (le_of_not_gt him)
    change DirichletCharacter.LFunction χ⁻¹ (conj z) = 0 ∧ 0 < (conj z).re ∧
      (conj z).re < 1 ∧ 0 < (conj z).im ∧ T < (conj z).im ∧ ⌊(conj z).im⌋₊ = n
    rw [ZeroCount1623.LFunction_inv_conj χ hne, hL, map_zero, Complex.conj_re,
      Complex.conj_im, ← habs]
    exact ⟨rfl, hre0, hre1, hT.trans_lt ht, ht, hn⟩)
  have heq : (∑ z ∈ m.map f, (ZeroCount1623.mult χ⁻¹ z : ℝ)) =
      ∑ z ∈ m, (ZeroCount1623.mult χ z : ℝ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hre := (hs z (Finset.mem_filter.mp hz).1).2.2.1
    have hne : z ≠ 1 := by
      intro h
      simp [h] at hre
    change (ZeroCount1623.mult χ⁻¹ (conj z) : ℝ) = (ZeroCount1623.mult χ z : ℝ)
    rw [ZeroCount1623.mult_inv_conj χ hne]
  rw [heq] at hm
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => 0 < z.im)]
  change (∑ z ∈ p, (ZeroCount1623.mult χ z : ℝ)) + (∑ z ∈ m, (ZeroCount1623.mult χ z : ℝ)) ≤ _
  linarith only [hp, hm]

end LeanLab.HelfgottMajor.Decomp269c
