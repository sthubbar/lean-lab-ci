/-
Theorem 6.1, P0029 pages 21 and 22.
OPEN leaves for Jules. The assembly is CONDITIONAL on these leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Statements

namespace LeanLab.BhowmikGrimmelt2026

open ArithmeticFunction

/-- LEAF. Page 22, extracting a prime after subtracting the proper prime powers.
OPEN elementary finite sum step. This avoids inferring a prime from psi positivity alone. -/
theorem prime_of_weighted_gap150 (q a X : ℕ)
    (hgap : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), vonMangoldt n) >
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime),
        vonMangoldt n) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ p ≤ X := by
  have h_split : (Finset.Icc 1 X).filter (fun n => n % q = a % q) =
      ((Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n.Prime)) ∪
      ((Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have h_disj : Disjoint ((Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n.Prime))
      ((Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime)) := by
    rw [Finset.disjoint_filter]
    intro n _ hn1 hn2
    exact hn2.2 hn1.2
  have h_sum : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), vonMangoldt n =
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n.Prime), vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime), vonMangoldt n) := by
    rw [h_split]
    exact Finset.sum_union h_disj
  rw [h_sum] at hgap
  have h_pos : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n.Prime), vonMangoldt n > 0 := by
    linarith
  have h_ne_zero : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ n.Prime), vonMangoldt n ≠ 0 := by
    linarith
  have ⟨p, hp, hp_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne_zero
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  use p
  exact ⟨hp.2.2, hp.2.1, hp.1.2⟩

/-- The weighted gap at a polynomial scale is equivalent to the least prime
form of Linnik's theorem on P0029 page 21. A prime supplied by that theorem
is itself a scale with strictly positive prime weight. The converse extracts
a prime from the gap and handles modulus one separately. -/
theorem theorem61_iff_weighted_gap902 :
    Theorem61 ↔ (∃ L C : ℝ, 0 < C ∧
    ∀ q : ℕ, 2 ≤ q → ∀ a : ℕ, Nat.Coprime a q → ∃ X : ℕ,
      (X : ℝ) ≤ C * (q : ℝ) ^ L ∧
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), vonMangoldt n) >
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime),
        vonMangoldt n) := by
  constructor
  · intro h61
    obtain ⟨L, C, hLinnik⟩ := h61
    refine ⟨L, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
    intro q hq a ha
    obtain ⟨p, hp, hmod, hple⟩ := hLinnik q (by omega) a ha
    refine ⟨p, ?_, ?_⟩
    · exact hple.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg (Nat.cast_nonneg q) L))
    · have h_split : (Finset.Icc 1 p).filter (fun n => n % q = a % q) =
          ((Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime)) ∪
          ((Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ ¬ n.Prime)) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      have h_disj : Disjoint ((Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime))
          ((Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ ¬ n.Prime)) := by
        rw [Finset.disjoint_filter]
        intro n _ hn1 hn2
        exact hn2.2 hn1.2
      have h_sum : ∑ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q), vonMangoldt n =
          (∑ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime), vonMangoldt n) +
          (∑ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ ¬ n.Prime), vonMangoldt n) := by
        rw [h_split]
        exact Finset.sum_union h_disj
      rw [h_sum]
      have hpA : p ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime) := by
        refine Finset.mem_filter.mpr ⟨?_, hmod, hp⟩
        exact Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, le_rfl⟩
      have hnonneg : ∀ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime),
          0 ≤ vonMangoldt n := fun n _ => vonMangoldt_nonneg (n := n)
      have hposA : 0 < ∑ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime),
          vonMangoldt n := by
        have hle : vonMangoldt p ≤
            ∑ n ∈ (Finset.Icc 1 p).filter (fun n => n % q = a % q ∧ n.Prime), vonMangoldt n :=
          Finset.single_le_sum (f := vonMangoldt) hnonneg hpA
        have hpv : 0 < vonMangoldt p := by
          rw [vonMangoldt_apply_prime hp]
          exact Real.log_pos (by exact_mod_cast hp.one_lt)
        linarith
      linarith
  · intro hweighted
    obtain ⟨L, C, hC, hgap⟩ := hweighted
    refine ⟨L, max C 2, ?_⟩
    intro q hq a ha
    by_cases hq1 : q = 1
    · subst q
      refine ⟨2, Nat.prime_two, by omega, ?_⟩
      simpa using (le_max_right C (2 : ℝ))
    · obtain ⟨X, hX, hψ⟩ := hgap q (by omega) a ha
      obtain ⟨p, hp, hpa, hpX⟩ := prime_of_weighted_gap150 q a X hψ
      refine ⟨p, hp, hpa, ?_⟩
      exact (show (p : ℝ) ≤ X by exact_mod_cast hpX).trans
        (hX.trans (mul_le_mul_of_nonneg_right (le_max_left C 2) (Real.rpow_nonneg (Nat.cast_nonneg q) L)))

/-- LEAF. Pages 21 and 22, weighted zero sum estimate after the explicit formula.
Cited inputs: Linnik 1944 and the log free density bound 6.1.
CONDITIONAL on the cited Theorem 6.1. The gap removes the proper prime powers
before extracting a prime. -/
theorem linnik_weighted_gap150 : ∃ L C : ℝ, 0 < C ∧
    ∀ q : ℕ, 2 ≤ q → ∀ a : ℕ, Nat.Coprime a q → ∃ X : ℕ,
      (X : ℝ) ≤ C * (q : ℝ) ^ L ∧
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q), vonMangoldt n) >
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a % q ∧ ¬ n.Prime),
        vonMangoldt n := by
  exact theorem61_iff_weighted_gap902.mp theorem61

/-- Exactly the sealed Theorem61 proposition. CONDITIONAL on the cited Theorem 6.1. -/
theorem theorem61_decomposed150 : Theorem61 := by
  exact theorem61_iff_weighted_gap902.mpr linnik_weighted_gap150

end LeanLab.BhowmikGrimmelt2026

set_option format.width 1000

#print axioms LeanLab.BhowmikGrimmelt2026.linnik_weighted_gap150
#print axioms LeanLab.BhowmikGrimmelt2026.prime_of_weighted_gap150
#print axioms LeanLab.BhowmikGrimmelt2026.theorem61_decomposed150
#print axioms LeanLab.BhowmikGrimmelt2026.theorem61_iff_weighted_gap902
