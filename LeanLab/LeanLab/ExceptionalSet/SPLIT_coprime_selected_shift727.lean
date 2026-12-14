import LeanLab.ExceptionalSet.SPLIT_coprime_selected_absorption727
import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_even_divisor_error_vanishes
import LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3
import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

/-!
P0082 page 363 case ii a with displays 14 and 15 of page 359.
Source: https://doi.org/10.5802/aif.1621
The two parity parents share this assembly. The analytic input is explicit.
The proved envelope estimate removes the divisor error uniformly.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task727

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (BPLemma3Hyp)

/-- LEAF. Class MEDIUM. P0082 page 363 case ii a and page 359 displays 14 and 15.
CONDITIONAL ON BPLemma3Hyp, the cited selected major arc formula.
Choose a common threshold so that the proved divisor envelope costs at most
half the main term. This works for either adjacent even frequency. -/
theorem coprime_selected_shift727 (hL3 : BPLemma3Hyp)
    (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + j) r = 1 →
                c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re := by
  obtain ⟨δ₀, hδ₀, H⟩ :=
    LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3.leaf_coprime_selected_of_lemma3
      hL3 γ h1 h2 a ha
  refine ⟨min δ₀ (1 / 100), lt_min hδ₀ (by norm_num), ?_⟩
  intro δ hδ hδs
  obtain ⟨κ₀, hκ₀, H⟩ := H δ hδ (lt_of_lt_of_le hδs (min_le_left _ _))
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκs
  obtain ⟨c, A, hc, hA, N₀, H⟩ := H κ hκ hκs
  obtain ⟨N₁, hD⟩ := leaf_even_divisor_error_vanishes_split γ h1 h2
    (c / (2 * A)) (by positivity) δ hδ (lt_of_lt_of_le hδs (min_le_right _ _))
  refine ⟨c / 2, by positivity, max N₀ N₁, ?_⟩
  intro N hN r hr hrP hs j hj n hn heven hm hr1 hgcd
  obtain ⟨hN0, hN1⟩ := max_le_iff.mp hN
  have hwin : F γ N / 2 < ((nu γ n : ℤ) : ℝ) := by
    rw [window, Finset.mem_filter] at hn
    exact hn.2.1
  have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hwin' : F γ N / 2 < ((nu γ n + j : ℤ) : ℝ) := by
    push_cast
    linarith
  exact absorb_divisor_error727 c A (F γ N) _ _ hA (Real.exp_pos _).le
    (H N hN0 r hr hrP hs j hj n hn heven hm hr1 hgcd)
    (hD N hN1 r hr hrP _ hwin' hm hgcd)

end LeanLab.ExceptionalSet.Task727
