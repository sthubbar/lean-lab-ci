/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Vinogradov.Count

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators Classical

/-- Liu and Zhan 1997 page 383 before display 12, used in P0088
page 10 Lemma 3.2. A frequency multiplier from the two differences
has multiplicity at most the square of its divisor count. -/
theorem type_two_product_count (M K R : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 R,
      f (2 * k * r * (2 * m + k))) ≤
      ∑ n ∈ Finset.Icc 1 (2 * K * R * (2 * M + K)), (n.divisors.card : ℝ) ^ 2 * f n := by
  let box := (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 R))
  let mult (p : ℕ × ℕ × ℕ) := 2 * p.2.1 * p.2.2 * (2 * p.1 + p.2.1)
  let I := Finset.Icc 1 (2 * K * R * (2 * M + K))
  have hMap : ∀ p ∈ box, mult p ∈ I := by
    rintro ⟨m, k, r⟩ hp
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hp
    apply Finset.mem_Icc.mpr
    constructor
    · dsimp [mult]
      apply Nat.succ_le_of_lt
      have hk : 0 < k := hp.2.1.1
      have hr : 0 < r := hp.2.2.1
      positivity
    · dsimp [mult]
      gcongr
      · exact hp.2.1.2
      · exact hp.2.2.2
      · exact hp.1.2
      · exact hp.2.1.2
  have hCard (n : ℕ) (hn : n ∈ I) :
      (box.filter (fun p => mult p = n)).card ≤ n.divisors.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨m, k, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors]
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      refine ⟨⟨?_, hn0⟩, ⟨?_, hn0⟩⟩
      · rw [← hp.2]
        exact ⟨2 * r * (2 * m + k), by dsimp [mult]; ring⟩
      · rw [← hp.2]
        exact ⟨2 * k * (2 * m + k), by dsimp [mult]; ring⟩
    · rintro ⟨m, k, r⟩ hp ⟨m', k', r'⟩ hp' heq
      obtain ⟨rfl, rfl⟩ : k = k' ∧ r = r' := Prod.mk.inj heq
      simp only [Finset.mem_coe, Finset.mem_filter, box, Finset.mem_product, Finset.mem_Icc] at hp hp'
      have hmul : 0 < 2 * k * r := by have := hp.1.2.1.1; have := hp.1.2.2.1; positivity
      have hd := Nat.eq_of_mul_eq_mul_left hmul (hp.2.trans hp'.2.symm)
      change 2 * m + k = 2 * m' + k at hd
      congr 1
      omega
  calc
    _ = ∑ p ∈ box, f (mult p) := by
      simp only [box, mult, Finset.sum_product]
    _ = ∑ n ∈ I, ∑ p ∈ box.filter (fun p => mult p = n), f (mult p) := by
      exact (Finset.sum_fiberwise_of_maps_to hMap (fun p => f (mult p))).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n hn => ?_
      calc
        _ = ((box.filter fun p => mult p = n).card : ℝ) * f n := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard n hn) (hf n)

end LeanLab.KumchevLiu2007.BlockSplit628
