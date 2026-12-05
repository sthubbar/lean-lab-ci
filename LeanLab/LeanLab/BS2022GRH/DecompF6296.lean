/-
AI wrote this Lean code for FREE-nv-12 task6296.
Decomposition of `lemma5_phi` from `PublishedInputs232`.
The squarefree weighted totient sum bound, journal Lemma 5 p. 1216, Ramare 2019 Theorem 3.1.
Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.PublishedInputs232
import LeanLab.BS2022GRH.ChenThresholdGRH
import LeanLab.BS2022GRH.Lemma5Coeffs138
import LeanLab.BS2022GRH.PaperInputs148

namespace LeanLab.BS2022GRH.DecompF6296
open Real Finset Classical ChenThresholdGRH

/-- LEAF. For squarefree n, 1/φ(n) = ∏_{p|n} 1/(p-1). -/
theorem LEAF_totient_formula {n : ℕ} (hsq : Squarefree n) :
    (1 : ℝ) / n.totient = ∏ p in n.primeFactors, (1 : ℝ) / (p - 1 : ℝ) := by sorry

/-- LEAF. The sum over squarefree n ≤ x of ∏_{p|n} 1/(p-1) is bounded by the Euler product. -/
theorem LEAF_sum_bound_by_product {x : ℝ} (hx : 1 < x) :
    (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
        ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ))
      ≤ ∏ p in (Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))),
          (1 + (1 : ℝ) / (p - 1 : ℝ)) := by sorry

/-- LEAF. The Euler product ∏_{p≤x} (1 + 1/(p-1)) is bounded by log x + 1.333 + min(2.44/√x, 11/log x). -/
theorem LEAF_product_bound {x : ℝ} (hx : 1 < x) :
    ∏ p in (Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))),
        (1 + (1 : ℝ) / (p - 1 : ℝ))
      ≤ Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) := by sorry

/-- LEAF. Mphi x * log x expands to log x + 1.333 + min(2.44/√x, 11/log x) for x > 1. -/
theorem LEAF_Mphi_expanded {x : ℝ} (hx : 1 < x) :
    Mphi x * Real.log x = Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) := by sorry

/-- LEAF. The sum of 1/φ(n) over squarefree n ≤ x equals the sum of ∏_{p|n} 1/(p-1). -/
theorem LEAF_sum_totient_eq_sum_product {x : ℝ} (hx : 1 < x) :
    (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n), (1 : ℝ) / n.totient)
      = (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
          ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ)) := by sorry

/-- Assembly theorem: the full Lemma 5 phi bound. -/
theorem lemma5_phi_F6296 : PaperInputs148.Lemma5PhiJ := by
  intro x hx
  have h₁ : (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n), (1 : ℝ) / n.totient)
      = (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
          ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ)) := by
    apply LEAF_sum_totient_eq_sum_product hx
  rw [h₁]
  have h₂ : (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
      ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ))
      ≤ ∏ p in (Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))),
          (1 + (1 : ℝ) / (p - 1 : ℝ)) := by
    apply LEAF_sum_bound_by_product hx
  have h₃ : ∏ p in (Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))),
      (1 + (1 : ℝ) / (p - 1 : ℝ))
    ≤ Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) := by
    apply LEAF_product_bound hx
  have h₄ : Mphi x * Real.log x = Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) := by
    apply LEAF_Mphi_expanded hx
  have h₅ : Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) = Mphi x * Real.log x := by
    linarith
  have h₆ : (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
      ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ))
      ≤ Mphi x * Real.log x := by
    calc
      (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
          ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ))
        ≤ ∏ p in (Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))),
            (1 + (1 : ℝ) / (p - 1 : ℝ)) := h₂
      _ ≤ Real.log x + 1.333 + min (2.44 / Real.sqrt x) (11 / Real.log x) := h₃
      _ = Mphi x * Real.log x := by rw [h₅]
  -- Now we need to connect the product filter to the exact statement in Lemma5PhiJ
  -- The statement in Lemma5PhiJ uses the exact same sum, so we just need to show it's ≤ Mphi x * log x
  have h₇ : (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n), (1 : ℝ) / n.totient) ≤ Mphi x * Real.log x := by
    calc
      (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n), (1 : ℝ) / n.totient)
        = (∑ n in (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n),
            ∏ p in (n : ℕ).primeFactors, (1 : ℝ) / (p - 1 : ℝ)) := by rw [h₁]
      _ ≤ Mphi x * Real.log x := h₆
  exact h₇

end LeanLab.BS2022GRH.DecompF6296