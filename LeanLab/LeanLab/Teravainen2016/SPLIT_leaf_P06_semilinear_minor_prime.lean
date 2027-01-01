/-
Split of the sealed semilinear minor arc prime estimate into a small modulus part
and a large modulus part. The sieve level set of the moduli is cut at `X^(1/4)`:
one estimate covers the moduli at most `X^(1/4)` and one covers the moduli above
`X^(1/4)`. The two constants add.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06SemilinearMinor

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Small modulus part of the semilinear prime minor arc estimate. The sum
over the moduli of the semilinear sieve support with `d` at most `X^(1/4)` of the
norms of the prime terms is bounded by the required logarithmic saving. This is
the low modulus portion of the sieve level set split. -/
theorem leaf_P06_semilinear_minor_prime_small_moduli :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ (semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- LEAF. Large modulus part of the semilinear prime minor arc estimate. The sum
over the moduli of the semilinear sieve support with `d` above `X^(1/4)` of the
norms of the prime terms is bounded by the required logarithmic saving. This is
the high modulus portion of the sieve level set split. -/
theorem leaf_P06_semilinear_minor_prime_large_moduli :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ (semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- Assembly of the semilinear prime minor arc estimate from the small and the
large modulus parts, by splitting the level set of the moduli at `X^(1/4)` and
adding the two constants. -/
theorem leaf_P06_semilinear_minor_prime_split :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  obtain ⟨ε₁s, hε₁s, hsmall⟩ := leaf_P06_semilinear_minor_prime_small_moduli
  obtain ⟨ε₁l, hε₁l, hlarge⟩ := leaf_P06_semilinear_minor_prime_large_moduli
  refine ⟨min ε₁s ε₁l, lt_min hε₁s hε₁l, ?_⟩
  intro ε hε hεle Cc
  obtain ⟨A₀s, hsmallA⟩ := hsmall ε hε (hεle.trans (min_le_left _ _)) Cc
  obtain ⟨A₀l, hlargeA⟩ := hlarge ε hε (hεle.trans (min_le_right _ _)) Cc
  refine ⟨max A₀s A₀l, ?_⟩
  intro A hA J w hJ hw
  obtain ⟨Cs, Ns, hsmall'⟩ := hsmallA A ((le_max_left _ _).trans hA) J w hJ hw
  obtain ⟨Cl, Nl, hlarge'⟩ := hlargeA A ((le_max_right _ _).trans hA) J w hJ hw
  refine ⟨Cs + Cl, max Ns Nl, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα
  have hs := hsmall' N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  have hl := hlarge' N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  have hdisjoint : Disjoint
      ((semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)))
      ((semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ))) := by
    apply Finset.disjoint_left.mpr
    intro d hd₁ hd₂
    have h₁ := (Finset.mem_filter.mp hd₁).2
    have h₂ := (Finset.mem_filter.mp hd₂).2
    exact absurd h₁ (not_le.mpr h₂)
  have hunion : ((semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)))
      ∪ ((semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)))
      = semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hd => ?_⟩
    by_cases hcut : (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)
    · exact Or.inl ⟨hd, hcut⟩
    · exact Or.inr ⟨hd, not_le.mp hcut⟩
  have hsum : ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖
      = ∑ d ∈ (semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
            (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)),
          ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
            (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖
        + ∑ d ∈ (semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε)).filter
            (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)),
          ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
            (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisjoint
  rw [hsum]
  have hfin : Cs * (X : ℝ) / Real.log (X : ℝ) ^ 200
        + Cl * (X : ℝ) / Real.log (X : ℝ) ^ 200
      = (Cs + Cl) * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by ring
  linarith [hs, hl, hfin]

end P06
end LeanLab.Teravainen2016
