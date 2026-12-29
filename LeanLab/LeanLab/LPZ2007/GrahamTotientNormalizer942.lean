import LeanLab.LPZ2007.GrahamFactored942
import Mathlib.RingTheory.Radical.NatInt

/-!
The harmonic lower bound for Graham's squarefree totient normalizer.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset UniqueFactorizationMonoid

/-- The harmonic sum through N is at most the squarefree reciprocal
totient sum through N. Grouping the harmonic sum by squarefree radicals
gives the lower side of the normalizer used in Graham page 89 display 17. -/
theorem graham_squarefree_totient_ge_harmonic (N : ℕ) :
    (∑ j ∈ Ioc 0 N, (j : ℝ)⁻¹) ≤
      ∑ r ∈ (Ioc 0 N).filter Squarefree, (r.totient : ℝ)⁻¹ := by
  classical
  let D := (Ioc 0 N).filter Squarefree
  let S (r : ℕ) := (Ioc 0 (N / r)).filter (· ∈ Nat.factoredNumbers r.primeFactors)
  let T := D.sigma S
  let F (p : Σ _ : ℕ, ℕ) := p.1 * p.2
  have hmem (p : Σ _ : ℕ, ℕ) (hp : p ∈ T) :
      0 < p.1 ∧ Squarefree p.1 ∧ 0 < p.2 ∧ p.2 ≤ N / p.1 ∧
        p.2 ∈ Nat.factoredNumbers p.1.primeFactors := by
    obtain ⟨hD, hS⟩ := mem_sigma.mp hp
    obtain ⟨hr, hsf⟩ := mem_filter.mp hD
    obtain ⟨ha, hfac⟩ := mem_filter.mp hS
    exact ⟨(mem_Ioc.mp hr).1, hsf, (mem_Ioc.mp ha).1, (mem_Ioc.mp ha).2, hfac⟩
  have hrad (p : Σ _ : ℕ, ℕ) (hp : p ∈ T) : radical (F p) = p.1 := by
    obtain ⟨hr, hsf, ha, _, hfac⟩ := hmem p hp
    dsimp only [F]
    rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hr.ne' ha.ne',
      union_eq_left.mpr (Nat.primeFactors_subset_of_mem_factoredNumbers hfac),
      Nat.prod_primeFactors_of_squarefree hsf]
  have hF : T.image F = Ioc 0 N := by
    ext j
    constructor
    · intro hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      obtain ⟨hr, _, ha, hle, _⟩ := hmem p hp
      have hpN : F p ≤ N := by
        simpa [F, Nat.mul_comm] using ((Nat.le_div_iff_mul_le hr).mp hle)
      exact mem_Ioc.mpr ⟨Nat.mul_pos hr ha, hpN⟩
    · intro hj
      obtain ⟨hj₀, hjN⟩ := mem_Ioc.mp hj
      let r := radical j
      let a := j / r
      have hr : 0 < r := Nat.radical_pos j
      have hra : r * a = j := Nat.mul_div_cancel' radical_dvd_self
      have ha : 0 < a := Nat.pos_of_mul_pos_left (hra ▸ hj₀)
      have hsub : a.primeFactors ⊆ r.primeFactors := by
        have hh : a ∣ j := ⟨r, by rw [mul_comm, hra]⟩
        exact (Nat.primeFactors_radical j).symm ▸ Nat.primeFactors_mono hh hj₀.ne'
      have hrN : r ≤ N := (Nat.le_of_dvd hj₀ radical_dvd_self).trans hjN
      have haN : a ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm, hra]; exact hjN)
      refine mem_image.mpr ⟨⟨r, a⟩, mem_sigma.mpr ⟨?_, ?_⟩, hra⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr, hrN⟩, squarefree_radical⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, haN⟩,
          Nat.mem_factoredNumbers_of_primeFactors_subset ha.ne' hsub⟩
  have hinj : Set.InjOn F (↑T : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq h
    have h₁ : p.1 = q.1 := by rw [← hrad p hp, ← hrad q hq, h]
    have h₂ : p.2 = q.2 := by
      apply Nat.eq_of_mul_eq_mul_left (hmem p hp).1
      change F p = p.1 * q.2
      rw [h, h₁]
    exact Sigma.ext h₁ (heq_of_eq h₂)
  change _ ≤ ∑ r ∈ D, (r.totient : ℝ)⁻¹
  calc
    _ = ∑ p ∈ T, (F p : ℝ)⁻¹ := by rw [← hF, sum_image hinj]
    _ = ∑ r ∈ D, (r : ℝ)⁻¹ * ∑ a ∈ S r, (a : ℝ)⁻¹ := by
      dsimp only [T, F]
      rw [sum_sigma D S (fun p : Σ _ : ℕ, ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)⁻¹)]
      simp_rw [mul_sum, Nat.cast_mul, mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      have hr₀ := (mem_Ioc.mp (mem_filter.mp hr).1).1
      refine (mul_le_mul_of_nonneg_left (graham_factored_reciprocal_le hr₀ (N / r))
        (by positivity)).trans_eq ?_
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr₀.ne'
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hrR, one_mul]

end LeanLab.LPZ2007.SplitDensity837
