/-
Kumchev and Liu 2007, arXiv 0801.0130, page 4 display 10 and page 13 Lemma 3.7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.RosserCutoff764
import Mathlib.Algebra.Squarefree.Basic

namespace LeanLab.KumchevLiu2007.Task764

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- QUESTION. Page 13 Lemma 3.7 with the closed product and the inclusive
rough predicate of page 4 display 10. The printed bound fails at dimension
zero and even for arbitrarily large masses with all remainders zero. -/
theorem lemma37_closed_cutoff_statement_false :
    ¬ ∃ C N₀ : ℝ, ∀ (A : List ℕ) (N : ℝ) (g r : ℕ → ℝ),
      0 < N → N₀ ≤ N → g 1 = 1 →
      (∀ a b : ℕ, a.Coprime b → g (a * b) = g a * g b) →
      (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) →
      (∀ d : ℕ, Squarefree d →
        (A.countP (fun m => decide (d ∣ m)) : ℝ) = g d * N + r d) →
      (∀ w z : ℝ, 2 ≤ w → w < z →
        (∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
            1 + 2 / Real.log w) →
      ∀ z s : ℝ, 2 ≤ z → 1 ≤ s →
        (A.countP (fun a => decide (∀ p : ℕ, p.Prime → p ∣ a → z ≤ (p : ℝ))) : ℝ) ≤
          N * (∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - g p)) *
            (1 + C * Real.exp (-s)) +
          ∑ d ∈ (Finset.Icc 1 ⌊z ^ s⌋₊).filter Squarefree, |r d| := by
  rintro ⟨C, N₀, hb⟩
  let n := ⌈max 1 N₀⌉₊
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans (Nat.le_ceil _)
  have hn : 0 < n := by exact_mod_cast hn1
  let A := List.replicate n (1 : ℕ) ++ List.replicate n 2
  let g : ℕ → ℝ := fun d => if d = 1 then 1 else if d = 2 then 1 / 2 else 0
  obtain ⟨hg, hmul, hprime, hdiv, hdim, hrough, hfail⟩ := lemma37_closed_cutoff_two_witness n hn
  have hlen : n ≤ A.length := by simp [A]
  have hlenR : (n : ℝ) ≤ A.length := by exact_mod_cast hlen
  have hN : (0 : ℝ) < A.length := (zero_lt_one.trans_le hn1).trans_le hlenR
  have hN₀ : N₀ ≤ (A.length : ℝ) :=
    ((le_max_right _ _).trans (Nat.le_ceil (max 1 N₀))).trans hlenR
  have hrem (d : ℕ) (hd : Squarefree d) :
      (A.countP (fun m => decide (d ∣ m)) : ℝ) = g d * (A.length : ℝ) + 0 := by
    rw [add_zero]
    exact hdiv d (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd.ne_zero))
  obtain ⟨s, hs, hslt⟩ := hfail C
  have hbound := hb A (A.length : ℝ) g (fun _ => 0) hN hN₀ hg hmul hprime hrem hdim 2 s le_rfl hs
  have hcount :
      A.countP (fun a => decide (∀ p : ℕ, p.Prime → p ∣ a → (2 : ℝ) ≤ (p : ℝ))) = A.length := by
    refine List.countP_eq_length.2 fun a ha => decide_eq_true fun p hp hpa => ?_
    exact_mod_cast hrough a ha p hp hpa
  rw [hcount] at hbound
  simp only [abs_zero, Finset.sum_const_zero, add_zero] at hbound
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfloor] at hbound
  exact hslt.not_ge hbound

end LeanLab.KumchevLiu2007.Task764
