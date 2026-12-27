/-
OPUS-TERA, refutation of the leaf `lcm_fiber` of VDQSelbergDiagonal1122d.lean.
VERBATIM COPY: this file imports only Mathlib. The definition `envelopingPrimeProduct` of
EnvelopingWeights.lean and the set builder notation of VDQSelbergDiagonal1122d.lean are copied
verbatim, the notation made local so no importer sees it, and the leaf statement is copied verbatim, with its implicit variables
`w z d m` closed by a universal quantifier. At `w = 0`, `z = 3`, `d = 1`, `m = 6` the right side
contains `6` and the left side has no element above `3`. AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.OpusTera.LcmFiber

local notation "{" t " | " x " : " ty ", " p "}" => Set.ofPred (fun z : ty => ∃ x : ty, p ∧ t = z)

noncomputable def envelopingPrimeProduct (w : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z), p

/-- The negation of the leaf `lcm_fiber`, statement copied verbatim. -/
theorem not_lcm_fiber :
    ¬ (∀ {w : ℕ} {z : ℝ} {d m : ℕ} (hd : d ∣ envelopingPrimeProduct w z) (hm : m ∣ envelopingPrimeProduct w z) (hdm : d ∣ m),
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
    { (m / d) * e | e : ℕ, e ∣ d }) := by
  intro h
  have hP : envelopingPrimeProduct 0 3 = 6 := by
    norm_num [envelopingPrimeProduct]
    decide
  have hb := @h 0 3 1 (envelopingPrimeProduct 0 3) (one_dvd _) dvd_rfl (one_dvd _)
  have hmem : (6 : ℕ) ∈ { (envelopingPrimeProduct 0 3 / 1) * e | e : ℕ, e ∣ 1 } := by
    refine ⟨1, one_dvd 1, ?_⟩
    rw [hP]
  rw [← hb] at hmem
  obtain ⟨-, hle, -, -⟩ := hmem
  norm_num at hle

end LeanLab.Teravainen2016.OpusTera.LcmFiber

#print axioms LeanLab.Teravainen2016.OpusTera.LcmFiber.not_lcm_fiber
