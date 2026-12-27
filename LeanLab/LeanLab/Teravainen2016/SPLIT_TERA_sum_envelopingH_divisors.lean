/-
OPUS-TERA, refutation of the leaf `sum_envelopingH_divisors` of VDQSelbergDiagonal1122d.lean.
VERBATIM COPY: this file imports only Mathlib. The definitions `envelopingOmega`, `envelopingH`
of EnvelopingWeights.lean and `envelopingDensity` of EnvelopingFourierSplit.lean are copied
verbatim into a separate namespace, and the leaf statement is copied verbatim, with its implicit
variables `w d` closed by a universal quantifier. At `w = 0`, `d = 2` the divisor sum is `1` and
the right hand side is `0`. AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.OpusTera.SumH

def envelopingOmega (w p : ℕ) : ℕ :=
  if p ≤ w then 0 else if p % 4 = 1 then 1 else 2

noncomputable def envelopingH (w d : ℕ) : ℝ :=
  if Squarefree d then
    ∏ p ∈ d.primeFactors, (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ)
  else 0

noncomputable def envelopingDensity (w d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (envelopingOmega w p : ℝ) / p

/-- The negation of the leaf `sum_envelopingH_divisors`, statement copied verbatim. -/
theorem not_sum_envelopingH_divisors :
    ¬ (∀ {w d : ℕ} (hd : Squarefree d) (hdP : ∀ p ∈ d.primeFactors, w < p),
      ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d) := by
  intro h
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have hdP : ∀ p ∈ (2 : ℕ).primeFactors, (0 : ℕ) < p := by
    intro p hp
    rw [hpf] at hp
    simp only [Finset.mem_singleton] at hp
    omega
  have hb := @h 0 2 Nat.prime_two.squarefree hdP
  rw [show (2 : ℕ).divisors = {1, 2} from by decide,
    Finset.sum_pair (f := fun e => envelopingH 0 e) (by norm_num : (1 : ℕ) ≠ 2)] at hb
  norm_num [envelopingH, envelopingDensity, envelopingOmega, hpf] at hb

end LeanLab.Teravainen2016.OpusTera.SumH

#print axioms LeanLab.Teravainen2016.OpusTera.SumH.not_sum_envelopingH_divisors
