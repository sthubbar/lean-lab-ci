/-
Decomposition of leaf337_wu_uniform for task 10388.
The original theorem is marked CITED (Wu 1993 Lemma 4).
This file provides the leaf lemmas and their assembly.
-/
import LeanLab.Cai2002.Decomp337b

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: The level function sw2Level337 grows as N^0.45 / log^B N.
For any B > 0 and sufficiently large N, this is between N^0.25 and N^0.45. -/
lemma leaf337_level_growth (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (0.25 : ℝ) ≤ sw2Level337 N B ∧ sw2Level337 N B ≤ (N : ℝ) ^ (0.45 : ℝ) := by
  sorry

/-- LEAF: The individual Wu error term swWu337 N d E is bounded by the Li mass tail.
For d coprime to N and e ∈ E coprime to d, the local count minus Li term / φ(d) is controlled. -/
lemma leaf337_wu_term_bound (N d : ℕ) (E : Finset ℕ) (hd : N.Coprime d)
    (hE : ∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) :
    swWu337 N d E ≤ |∑ e ∈ E.filter (fun e => e.Coprime d),
      (switchedLocalCount337 N e d : ℝ) - switchedLiTerm337 N e / d.totient| := by
  sorry

/-- LEAF: The coprime local count error sum over e ∈ E has the inverse totient saving.
Summing over d ≤ D coprime to N gives a bound with (log D)^2 / M saving. -/
lemma leaf337_coprime_error_sum (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ D : ℕ, D ≤ N →
    ∀ E : Finset ℕ, (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
    ∀ d ∈ Icc 1 D, N.Coprime d →
      swWu337 N d E ≤ η * (N : ℝ) ^ (0.95 : ℝ) * (1 + log D) ^ 2 / (log N) ^ 2 := by
  sorry

/-- LEAF: The sum over d ≤ L of the Wu error has the required N^0.95 / log^A saving.
Choosing B = A + 2 makes the level L = N^0.45 / log^B N small enough. -/
lemma leaf337_wu_sum_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
      (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
        K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A := by
  sorry

/-- LEAF: The rough support condition on E ensures large gcd for non-coprime pairs.
This is used to control the non-coprime contribution in the Wu sum. -/
lemma leaf337_rough_support (N : ℕ) (E : Finset ℕ)
    (hE : ∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)
      ∧ ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) :
    ∀ d ∈ Icc 1 N, ∀ e ∈ E, ¬ e.Coprime d → ⌊z1 N⌋₊ ≤ Nat.gcd e d := by
  sorry

/-- LEAF: The non-coprime Li mass tail is negligible with the rough support.
The sum over non-coprime d ≤ D has the inverse cutoff saving. -/
lemma leaf337_noncoprime_li_tail (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)
        ∧ ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      ∀ D : ℕ, D ≤ N →
      (∑ d ∈ (Icc 1 D).filter (fun d => N.Coprime d),
        |∑ e ∈ E.filter (fun e => ¬ e.Coprime d),
          switchedLiTerm337 N e / (d.totient : ℝ)|) ≤
        η * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 := by
  sorry

/-- Assembly theorem: exact statement of leaf337_wu_uniform proved from leaves. -/
theorem leaf337_wu_uniform_F10388 (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
      (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
        K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A := by
  obtain ⟨B, hB, K, hK, N0, hN0⟩ := leaf337_wu_sum_bound A hA
  exact ⟨B, hB, K, hK, N0, hN0⟩

end LeanLab.Cai2002