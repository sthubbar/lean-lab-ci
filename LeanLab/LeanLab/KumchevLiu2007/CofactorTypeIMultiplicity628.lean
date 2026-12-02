/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset
open scoped BigOperators

/-- Liu and Zhan 1997 page 385 before display 20. Group by the positive
gap times the least common multiple. A frequency n has at most tau n cubed
representations from the two divisors and their least common multiple.
The two coefficient weights cost at most two further divisor factors. -/
theorem cofactor_typeI_frequency_multiplicity (M : Finset ℕ) (D N : ℕ)
    (c g : ℕ → ℝ) (hM : ∀ m ∈ M, 0 < m)
    (hc : ∀ m ∈ M, 0 ≤ c m ∧ c m ≤ (m.divisors.card : ℝ)) (hg : ∀ n, 0 ≤ g n)
    (hcap : ∀ r ∈ Icc 1 D, ∀ a ∈ M, ∀ b ∈ M, r * Nat.lcm a b ≤ N) :
    (∑ r ∈ Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, c a * c b * g (r * Nat.lcm a b)) ≤
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 5 * g n := by
  let T : Finset (ℕ × ℕ × ℕ) := Icc 1 D ×ˢ (M ×ˢ M)
  let f (p : ℕ × ℕ × ℕ) := p.1 * Nat.lcm p.2.1 p.2.2
  let w (p : ℕ × ℕ × ℕ) := c p.2.1 * c p.2.2 * g (f p)
  have hmem (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : p.1 ∈ Icc 1 D ∧ p.2.1 ∈ M ∧ p.2.2 ∈ M := by
    simpa [T] using hp
  have hmaps (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : f p ∈ Icc 1 N := by
    obtain ⟨hr, ha, hb⟩ := hmem p hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hr).1 (Nat.lcm_pos (hM _ ha) (hM _ hb)),
      hcap _ hr _ ha _ hb⟩
  calc
    _ = ∑ p ∈ T, w p := by simp only [T, w, f, Finset.sum_product]
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ T.filter (fun p => f p = n), w p :=
      (Finset.sum_fiberwise_of_maps_to hmaps w).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      let U := T.filter (fun p => f p = n)
      have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (mem_Icc.mp hn).1
      let F (p : ℕ × ℕ × ℕ) := (Nat.lcm p.2.1 p.2.2, p.2.1, p.2.2)
      have hd (p : ℕ × ℕ × ℕ) (hp : p ∈ U) :
          Nat.lcm p.2.1 p.2.2 ∈ n.divisors ∧ p.2.1 ∈ n.divisors ∧ p.2.2 ∈ n.divisors := by
        have he : f p = n := (mem_filter.mp hp).2
        have hl : Nat.lcm p.2.1 p.2.2 ∣ n := by rw [← he]; exact dvd_mul_left _ _
        exact ⟨Nat.mem_divisors.2 ⟨hl, hn0⟩,
          Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_left _ _).trans hl, hn0⟩,
          Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_right _ _).trans hl, hn0⟩⟩
      have hcard : U.card ≤ n.divisors.card ^ 3 := by
        calc
          _ ≤ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).card := by
            apply Finset.card_le_card_of_injOn F
            · intro p hp
              have hd' := hd p hp
              simpa [F] using hd'
            · rintro ⟨r, a, b⟩ hp ⟨s, a', b'⟩ hp' he
              have hab : a = a' ∧ b = b' := by simpa [F] using Prod.mk.inj he |>.2
              obtain ⟨rfl, rfl⟩ := hab
              have he1 : r * Nat.lcm a b = n := (mem_filter.mp hp).2
              have he2 : s * Nat.lcm a b = n := (mem_filter.mp hp').2
              obtain ⟨_, ha, hb⟩ := hmem (r, a, b) (mem_filter.mp hp).1
              have hrs : r = s := Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (hM a ha) (hM b hb))
                (he1.trans he2.symm)
              subst s
              rfl
          _ = _ := by simp only [Finset.card_product]; ring
      have hpoint (p : ℕ × ℕ × ℕ) (hp : p ∈ U) :
          w p ≤ (n.divisors.card : ℝ) ^ 2 * g n := by
        obtain ⟨_, ha, hb⟩ := hmem p (mem_filter.mp hp).1
        obtain ⟨_, hd1, hd2⟩ := hd p hp
        have h1 : (p.2.1.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 (Nat.dvd_of_mem_divisors hd1))
        have h2 : (p.2.2.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 (Nat.dvd_of_mem_divisors hd2))
        unfold w
        rw [show f p = n from (mem_filter.mp hp).2, pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((hc _ ha).2.trans h1) ((hc _ hb).2.trans h2) (hc _ hb).1 (by positivity)) (hg n)
      calc
        _ ≤ ∑ _ ∈ U, (n.divisors.card : ℝ) ^ 2 * g n := Finset.sum_le_sum hpoint
        _ ≤ (n.divisors.card : ℝ) ^ 3 * ((n.divisors.card : ℝ) ^ 2 * g n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity [hg n])
        _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
