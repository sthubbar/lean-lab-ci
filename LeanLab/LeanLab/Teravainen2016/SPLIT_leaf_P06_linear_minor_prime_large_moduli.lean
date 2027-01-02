/-
Split of the large sieve moduli estimate for the linear minor arc prime
convolution into two modulus bands. The large modulus range above X^(1/4) is cut
at X^(3/8): one estimate covers the lower band and one covers the upper band.
The two constants add.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_P06_linear_minor_prime

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Lower large-modulus band estimate: the sum over the linear sieve
moduli strictly above X^(1/4) and at most X^(3/8) of the norms of the prime
convolution terms is bounded by the required saving. This is the lower part of
the large modulus range split, strictly smaller than the whole large range. -/
theorem leaf_P06_linear_minor_prime_large_moduli_lower_band :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧ (d : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 8)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- LEAF. Upper large-modulus band estimate: the sum over the linear sieve
moduli strictly above X^(1/4) and strictly above X^(3/8) of the norms of the
prime convolution terms is bounded by the required saving. This is the upper
part of the large modulus range split, strictly smaller than the whole large
range. -/
theorem leaf_P06_linear_minor_prime_large_moduli_upper_band :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧ (X : ℝ) ^ ((3 : ℝ) / 8) < (d : ℝ)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- ASSEMBLY. Combine the lower and the upper large-modulus band estimates,
splitting the sum over the moduli above X^(1/4) at X^(3/8) and adding the two
constants. -/
theorem leaf_P06_linear_minor_prime_large_moduli_split :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  obtain ⟨ε₁a, hε₁a, hlower⟩ := leaf_P06_linear_minor_prime_large_moduli_lower_band
  obtain ⟨ε₁b, hε₁b, hupper⟩ := leaf_P06_linear_minor_prime_large_moduli_upper_band
  refine ⟨min ε₁a ε₁b, lt_min hε₁a hε₁b, ?_⟩
  intro ε hε hεle Cc
  obtain ⟨A₀a, hA⟩ := hlower ε hε (hεle.trans (min_le_left _ _)) Cc
  obtain ⟨A₀b, hB⟩ := hupper ε hε (hεle.trans (min_le_right _ _)) Cc
  refine ⟨max A₀a A₀b, ?_⟩
  intro A hA_le J w hJ hw
  obtain ⟨Ca, Na, hla⟩ := hA A ((le_max_left _ _).trans hA_le) J w hJ hw
  obtain ⟨Cb, Nb, hlb⟩ := hB A ((le_max_right _ _).trans hA_le) J w hJ hw
  refine ⟨Ca + Cb, max Na Nb, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have ha := hla N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hb' := hlb N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hdisjoint : Disjoint
      ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
          (d : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 8)))
      ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
          (X : ℝ) ^ ((3 : ℝ) / 8) < (d : ℝ))) := by
    apply Finset.disjoint_left.mpr
    intro d hd₁ hd₂
    have h₁ := (Finset.mem_filter.mp hd₁).2.2
    have h₂ := (Finset.mem_filter.mp hd₂).2.2
    exact absurd h₁ (not_le.mpr h₂)
  have hunion :
      ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
          (d : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 8))) ∪
      ((linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
        (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
          (X : ℝ) ^ ((3 : ℝ) / 8) < (d : ℝ)))
      = (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => ?_, fun hd => ?_⟩
    · rcases h with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.1⟩
    · rcases hd with ⟨hdS, hAgt⟩
      by_cases hcut : (d : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 8)
      · exact Or.inl ⟨hdS, hAgt, hcut⟩
      · exact Or.inr ⟨hdS, hAgt, not_le.mp hcut⟩
  have hsum : ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
          (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖
      = ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
            (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
              (d : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 8)),
          ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖
        + ∑ d ∈ (linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε)).filter
            (fun d : ℕ => (X : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ) ∧
              (X : ℝ) ^ ((3 : ℝ) / 8) < (d : ℝ)),
          ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisjoint
  rw [hsum]
  have hfin : Ca * (X : ℝ) / Real.log (X : ℝ) ^ 200
        + Cb * (X : ℝ) / Real.log (X : ℝ) ^ 200
      = (Ca + Cb) * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by ring
  linarith [ha, hb', hfin]

end P06
end LeanLab.Teravainen2016
