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

/-- Liu and Zhan 1997 page 383. After differencing the first factor,
a positive frequency determines its first-factor pair from the two
positive divisors given by the two gaps. -/
theorem cofactor_typeII_frequency_multiplicity (M : Finset ℕ) (D N : ℕ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hcap : ∀ r ∈ Icc 1 D, ∀ a ∈ M, ∀ b ∈ M, a < b → r * (b - a) * (b + a) ≤ N) :
    (∑ r ∈ Icc 1 D, ∑ a ∈ M, ∑ b ∈ M.filter (a < ·), g (r * (b - a) * (b + a))) ≤
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 * g n := by
  let S : Finset (ℕ × ℕ × ℕ) := (Icc 1 D ×ˢ (M ×ˢ M)).filter (fun p => p.2.1 < p.2.2)
  let f (p : ℕ × ℕ × ℕ) := p.1 * (p.2.2 - p.2.1) * (p.2.2 + p.2.1)
  have hmem (p : ℕ × ℕ × ℕ) (hp : p ∈ S) :
      p.1 ∈ Icc 1 D ∧ p.2.1 ∈ M ∧ p.2.2 ∈ M ∧ p.2.1 < p.2.2 := by
    simpa [S, and_assoc] using hp
  have hmaps (p : ℕ × ℕ × ℕ) (hp : p ∈ S) : f p ∈ Icc 1 N := by
    obtain ⟨hr, ha, hb, hab⟩ := hmem p hp
    have hp0 := Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hr).1 (Nat.sub_pos_of_lt hab))
      (show 0 < p.2.2 + p.2.1 by omega)
    exact Finset.mem_Icc.mpr ⟨hp0, hcap _ hr _ ha _ hb hab⟩
  calc
    _ = ∑ p ∈ S, g (f p) := by simp only [S, f, Finset.sum_filter, Finset.sum_product]
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ S.filter (fun p => f p = n), g (f p) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (g ∘ f)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      let T := S.filter (fun p => f p = n)
      let F (p : ℕ × ℕ × ℕ) := (p.1, p.2.2 - p.2.1)
      have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1
      have hcard : T.card ≤ n.divisors.card ^ 2 := by
        calc
          _ ≤ (n.divisors ×ˢ n.divisors).card := by
            apply Finset.card_le_card_of_injOn F
            · intro p hp
              have he : f p = n := (Finset.mem_filter.mp hp).2
              have hd1 : p.1 ∣ n := ⟨(p.2.2 - p.2.1) * (p.2.2 + p.2.1), by rw [← he]; simp [f, Nat.mul_assoc]⟩
              have hd2 : p.2.2 - p.2.1 ∣ n := ⟨p.1 * (p.2.2 + p.2.1), by rw [← he]; simp [f, Nat.mul_assoc, Nat.mul_left_comm]⟩
              exact Finset.mem_product.mpr ⟨Nat.mem_divisors.2 ⟨hd1, hn0⟩, Nat.mem_divisors.2 ⟨hd2, hn0⟩⟩
            · rintro ⟨r, a, b⟩ hp ⟨s, c, d⟩ hq he
              have he' : r = s ∧ b - a = d - c := Prod.mk.inj he
              obtain ⟨rfl, heq⟩ := he'
              have h1 : r * (b - a) * (b + a) = n := (Finset.mem_filter.mp hp).2
              have h2 : r * (d - c) * (d + c) = n := (Finset.mem_filter.mp hq).2
              have hp' := hmem (r, a, b) (Finset.mem_filter.mp hp).1
              have hq' := hmem (r, c, d) (Finset.mem_filter.mp hq).1
              have hab' : a < b := hp'.2.2.2
              have hcd' : c < d := hq'.2.2.2
              have hpos := Nat.mul_pos (Finset.mem_Icc.mp hp'.1).1 (Nat.sub_pos_of_lt hab')
              rw [← heq] at h2
              have hab : b + a = d + c := Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
              have hac : a = c := by omega
              have hbd : b = d := by omega
              simp [hac, hbd]
          _ = _ := by simp [Finset.card_product, pow_two]
      have he : (∑ p ∈ T, g (f p)) = ∑ _ ∈ T, g n :=
        Finset.sum_congr rfl (fun p hp => congrArg g (Finset.mem_filter.mp hp).2)
      rw [he, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg n)

end LeanLab.KumchevLiu2007.BlockSplit628
