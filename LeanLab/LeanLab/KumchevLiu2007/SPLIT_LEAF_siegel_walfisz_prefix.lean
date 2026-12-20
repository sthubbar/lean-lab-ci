/-
Split of the sealed OPEN leaf `LEAF_siegel_walfisz_prefix` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval`.  The statement
is kept verbatim in `LEAF_siegel_walfisz_prefix_split`, proved from the four
leaves below with no sorry of its own.  The leaves separate the counting
estimate with reciprocal-logarithm sum main term for modulus one, the same
estimate for moduli at least two, the uniform comparison of that sum with the
logarithmic integral, and the eventual dominance of the window envelope over
the constant four.  No existing declaration is changed and no new definition
is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, the counting estimate with reciprocal-logarithm sum main
term in the modulus-one case.  For positive A, B and 0 < ε ≤ 5/6 there are
C₁ > 0 and X₁ such that whenever q = 1 and 1 ≤ (log X)^B, for every reduced
residue b modulo 1 and every real w in the window [X - windowY X ε, X], the
number of primes p < w in the class b modulo 1 differs from the sum of
1/log n over n < ⌈w⌉ by at most C₁ times windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_count_sum_sw_q_one
    (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), q = 1 → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 2, the counting estimate with reciprocal-logarithm sum main
term for moduli at least two.  For positive A, B and 0 < ε ≤ 5/6 there are
C₂ > 0 and X₂ such that for every modulus q ≥ 2 with q ≤ (log X)^B, every
reduced residue b modulo q and every real w in the window
[X - windowY X ε, X], the number of primes p < w in the class b modulo q
differs from (1/φ(q)) times the sum of 1/log n over n < ⌈w⌉ by at most
C₂ times windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_count_sum_sw_q_ge_two
    (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 3, uniform comparison of the reciprocal-logarithm sum with the
logarithmic integral.  For every real endpoint w, the sum of 1/log n over
n < ⌈w⌉ and the integral of 1/log t from 2 to w differ in absolute value by
at most four, including the small-endpoint and Lean division cases. -/
theorem LEAF_prefix_log_sum_li_uniform (w : ℝ) :
    |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4 := by
  sorry

/-- LEAF: Step 4, eventual dominance of the window envelope over the
constant four.  For positive A and ε there is a threshold X₃ above which
four is at most windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_log_sum_li_envelope (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₃ : ℝ, ∀ X : ℝ, X₃ ≤ X →
      (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
  sorry

private theorem split_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Exact sealed statement, assembled from the four leaves above with no
sorry of its own and without using the target theorem. -/
theorem LEAF_siegel_walfisz_prefix_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, X₁, hC₁, h1⟩ := LEAF_prefix_count_sum_sw_q_one A hA B hB ε hε hε'
  obtain ⟨C₂, X₂, hC₂, h2⟩ := LEAF_prefix_count_sum_sw_q_ge_two A hA B hB ε hε hε'
  obtain ⟨X₃, h3⟩ := LEAF_prefix_log_sum_li_envelope A hA ε hε
  refine ⟨C₁ + C₂ + 1, max (max (max X₁ X₂) X₃) 2, by positivity, ?_⟩
  intro X hX q hq hqB b hb w hwlo hwhi
  have hXge2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXa : max (max X₁ X₂) X₃ ≤ X := (le_max_left _ _).trans hX
  have hX3 : X₃ ≤ X := (le_max_right _ _).trans hXa
  have hXb : max X₁ X₂ ≤ X := (le_max_left _ _).trans hXa
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hXb
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hXb
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLpos : 0 < (Real.log X) ^ (-A) := Real.rpow_pos_of_pos hlogpos _
  have hqpos : 0 < q := by omega
  have hφpos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hqpos
  have hφge1_nat : 1 ≤ Nat.totient q := by omega
  have hφpos : 0 < (Nat.totient q : ℝ) := by exact_mod_cast hφpos_nat
  have hφge1 : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφge1_nat
  have hc_le : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφge1
  have hc_nonneg : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have hCS : |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
      ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
    by_cases hq1 : q = 1
    · have h := h1 X hX1 q hq1 hqB b hb w hwlo hwhi
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      apply mul_le_mul_of_nonneg_right _ hYpos.le
      linarith [hC₁, hC₂]
    · have hq2 : 2 ≤ q := by omega
      have h := h2 X hX2 q hq2 hqB b hb w hwlo hwhi
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      apply mul_le_mul_of_nonneg_right _ hYpos.le
      linarith [hC₁, hC₂]
  have hsum := LEAF_prefix_log_sum_li_uniform w
  have henv := h3 X hX3
  have hmain :
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ (C₁ + C₂ + 1) * windowY X ε * (Real.log X) ^ (-A) := by
    set P : ℝ := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) with hP
    set S : ℝ := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ) with hS
    set I : ℝ := ∫ t in Set.Ioc 2 w, 1 / Real.log t with hIdef
    have hsplit : P - (1 / (Nat.totient q : ℝ)) * I =
        (P - (1 / (Nat.totient q : ℝ)) * S)
          + (1 / (Nat.totient q : ℝ)) * (S - I) := by ring
    rw [hsplit]
    have hP' : |P - (1 / (Nat.totient q : ℝ)) * S|
        ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
      simpa [hP, hS] using hCS
    have hS' : |S - I| ≤ 4 := by simpa [hS, hIdef] using hsum
    calc
      |(P - (1 / (Nat.totient q : ℝ)) * S)
          + (1 / (Nat.totient q : ℝ)) * (S - I)|
          ≤ |P - (1 / (Nat.totient q : ℝ)) * S|
            + |(1 / (Nat.totient q : ℝ)) * (S - I)| := abs_add_le _ _
      _ = |P - (1 / (Nat.totient q : ℝ)) * S|
            + (1 / (Nat.totient q : ℝ)) * |S - I| := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
      _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) + 1 * 4 := by
          apply add_le_add hP'
          exact mul_le_mul hc_le hS' (abs_nonneg _) (by norm_num)
      _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A)
            + 1 * (windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add le_rfl (by simpa using henv)
      _ = (C₁ + C₂ + 1) * windowY X ε * (Real.log X) ^ (-A) := by ring
  exact hmain

end LeanLab.KumchevLiu2007.Task768e

