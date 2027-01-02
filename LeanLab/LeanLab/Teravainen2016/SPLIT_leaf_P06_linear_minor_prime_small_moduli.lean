/-
Split of the small sieve modulus part of the linear minor arc prime convolution
estimate. The level set of moduli is cut at the intermediate level `X^(1/8)`:
one estimate covers the moduli up to `X^(1/8)` and one covers the moduli from
`X^(1/8)` to `X^(1/4)`. The two constants add.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_P06_linear_minor_prime

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Lower half of the small sieve moduli estimate: the sum over the moduli of the
linear sieve support with `d` at most `X^(1/8)` of the norms of the prime convolution
terms is bounded by the required saving. This is the lower level portion of the small
modulus split. -/
theorem leaf_P06_small_moduli_low :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 
:= by
  sorry

/-- LEAF. Upper half of the small sieve moduli estimate: the sum over the moduli of the
linear sieve support with `X^(1/8) < d <= X^(1/4)` of the norms of the prime
convolution terms is bounded by the required saving. This is the upper level portion of
the small modulus split. -/
theorem leaf_P06_small_moduli_high :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 8) < (d : ℝ)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 
:= by
  sorry

/-- Assembly of the small modulus part of the prime convolution estimate from the two
level set halves below and above `X^(1/8)`, by splitting the small modulus set at
`X^(1/8)` and adding the two constants. -/
theorem leaf_P06_linear_minor_prime_small_moduli_split :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 
:= by
  obtain ⟨ε₁a, hε₁a, hlow⟩ := leaf_P06_small_moduli_low
  obtain ⟨ε₁b, hε₁b, hhigh⟩ := leaf_P06_small_moduli_high
  refine ⟨min ε₁a ε₁b, lt_min hε₁a hε₁b, ?_⟩
  intro ε hε hεle Cc
  obtain ⟨A₀a, hlowA⟩ := hlow ε hε (hεle.trans (min_le_left _ _)) Cc
  obtain ⟨A₀b, hhighA⟩ := hhigh ε hε (hεle.trans (min_le_right _ _)) Cc
  refine ⟨max A₀a A₀b, ?_⟩
  intro A hA J w hJ hw
  obtain ⟨Ca, Na, hlow'⟩ := hlowA A ((le_max_left _ _).trans hA) J w hJ hw
  obtain ⟨Cb, Nb, hhigh'⟩ := hhighA A ((le_max_right _ _).trans hA) J w hJ hw
  refine ⟨Ca + Cb, max Na Nb, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have hlo := hlow' N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hhi := hhigh' N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hdisjoint : Disjoint
      (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8)))
      (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 8) < (d : ℝ))) := by
    apply Finset.disjoint_left.mpr
    intro d hd₁ hd₂
    have h₁ := (Finset.mem_filter.mp hd₁).2
    have h₂ := (Finset.mem_filter.mp hd₂).2
    exact absurd h₁ (not_le.mpr h₂)
  have hunion : (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8)))
      ∪ (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 8) < (d : ℝ)))
      = (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hd => ?_⟩
    by_cases hcut : (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8)
    · exact Or.inl ⟨hd, hcut⟩
    · exact Or.inr ⟨hd, not_le.mp hcut⟩
  have hsum : ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖
      = ∑ d ∈ (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8))),
          ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
            (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖
        + ∑ d ∈ (((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 8) < (d : ℝ))),
          ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
            (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisjoint
  rw [hsum]
  have hfin : Ca * (X : ℝ) / Real.log (X : ℝ) ^ 200
        + Cb * (X : ℝ) / Real.log (X : ℝ) ^ 200
      = (Ca + Cb) * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by ring
  linarith [hlo, hhi, hfin]

end P06
end LeanLab.Teravainen2016
