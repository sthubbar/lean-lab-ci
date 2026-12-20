/-
Split of the sealed OPEN leaf `LEAF_siegel_walfisz_subinterval` in
`LeanLab.KumchevLiu2007.DecompF10680`.  The statement is kept verbatim in
`LEAF_siegel_walfisz_subinterval_split`, proved from the four leaves below
with no sorry of its own.  The leaves separate the prefix Siegel-Walfisz
estimate with the integral main term, the elementary comparison between the
reciprocal-logarithm sum and that integral, and the two prefix difference
identities for the prime count and for the finite sum.  No existing
declaration is changed and no new definition is added.
-/
import LeanLab.KumchevLiu2007.DecompF10680

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, the prefix Siegel-Walfisz estimate with integral main term.
For positive A, B and 0 < ε ≤ 5/6 there are C₁ > 0 and X₁ such that for
every X ≥ X₁, every modulus 1 ≤ q ≤ (log X)^B, every reduced residue b
modulo q, and every real w in the window [X - windowY X ε, X], the number
of primes p < w in the class b mod q differs from (1/φ(q)) times the
integral of 1/log t from 2 to w by at most C₁ times windowY X ε times
(log X)^(-A). -/
theorem LEAF_siegel_walfisz_prefix (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 2, elementary comparison of the reciprocal-logarithm sum
with the logarithmic integral.  For positive A, B and 0 < ε ≤ 5/6 there
are C₂ > 0 and X₂ such that for every X ≥ X₂ and every real w in the
window [X - windowY X ε, X], the sum of 1/log n over the natural numbers
n < ⌈w⌉ differs from the integral of 1/log t from 2 to w by at most C₂
times windowY X ε times (log X)^(-A). -/
theorem LEAF_log_sum_li_error (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
      |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
        - ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 3, prefix difference identity for the prime count.  For
reals u ≤ v, every modulus q and residue b, the number of primes p with
u ≤ p < v and p ≡ b (mod q) equals the number of primes p < v in that
class minus the number of primes p < u in that class. -/
theorem LEAF_prime_count_prefix_identity (q b : ℕ) (u v : ℝ) (huv : u ≤ v) :
    (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
      = (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
        - (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) := by
  sorry

/-- LEAF: Step 4, prefix difference identity for the reciprocal-logarithm
sum.  For reals u ≤ v, the sum over the integers n with
⌈u⌉ ≤ n ≤ ⌈v⌉ - 1 equals the sum over n < ⌈v⌉ minus the sum over
n < ⌈u⌉. -/
theorem LEAF_log_sum_prefix_identity (u v : ℝ) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ))
      = (∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - (∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
  have hceil : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_le_ceil huv
  rcases Nat.eq_zero_or_pos ⌈v⌉₊ with h0 | hpos
  · have hu0 : ⌈u⌉₊ = 0 := Nat.le_zero.mp (le_trans hceil h0.le)
    rw [h0, hu0]
    simp
  · have hsub : Finset.range ⌈u⌉₊ ⊆ Finset.range ⌈v⌉₊ := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hIcc : Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1)
        = Finset.range ⌈v⌉₊ \ Finset.range ⌈u⌉₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hsd : ∑ n ∈ (Finset.range ⌈v⌉₊ \ Finset.range ⌈u⌉₊), 1 / Real.log (n : ℝ)
        + ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)
        = ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ) :=
      Finset.sum_sdiff hsub
    rw [hIcc]
    linarith

private theorem split_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Exact sealed statement, assembled from the four leaves above with no
sorry of its own and without using the target theorem. -/
theorem LEAF_siegel_walfisz_subinterval_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (u v : ℝ), X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, X₁, hC₁, h1⟩ := LEAF_siegel_walfisz_prefix A hA B hB ε hε hε'
  obtain ⟨C₂, X₂, hC₂, h2⟩ := LEAF_log_sum_li_error A hA B hB ε hε hε'
  refine ⟨2 * (C₁ + C₂), max (max X₁ X₂) 2, by positivity, ?_⟩
  intro X hX q hq hqB b hb u v hu huv hv
  have hX1 : X₁ ≤ X :=
    le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ 2)) hX
  have hX2 : X₂ ≤ X :=
    le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ 2)) hX
  have hX2' : (2 : ℝ) ≤ X := le_trans (le_max_right _ 2) hX
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLpos : 0 < (Real.log X) ^ (-A) := Real.rpow_pos_of_pos hlogpos _
  have hYLnn : 0 ≤ windowY X ε * (Real.log X) ^ (-A) :=
    mul_nonneg hYpos.le hLpos.le
  have hC₂YLnn : 0 ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) :=
    mul_nonneg (mul_nonneg hC₂.le hYpos.le) hLpos.le
  have hqpos : 0 < q := by omega
  have hφpos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hqpos
  have hφge1_nat : 1 ≤ Nat.totient q := by omega
  have hφpos : 0 < (Nat.totient q : ℝ) := by exact_mod_cast hφpos_nat
  have hφge1 : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφge1_nat
  have hc_le : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφge1
  have hc_nonneg : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have huX : u ≤ X := le_trans huv hv
  have hvlo : X - windowY X ε ≤ v := le_trans hu huv
  have hD : ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
    intro w hwlo hwhi
    have hp := h1 X hX1 q hq hqB b hb w hwlo hwhi
    have hl := h2 X hX2 w hwlo hwhi
    set P : ℝ := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) with hP
    set S : ℝ := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ) with hS
    set I : ℝ := ∫ t in Set.Ioc 2 w, 1 / Real.log t with hI
    have hsplit : P - (1 / (Nat.totient q : ℝ)) * S =
        (P - (1 / (Nat.totient q : ℝ)) * I)
          + (1 / (Nat.totient q : ℝ)) * (I - S) := by ring
    have hp' : |P - (1 / (Nat.totient q : ℝ)) * I| ≤
        C₁ * windowY X ε * (Real.log X) ^ (-A) := by simpa [hP, hI] using hp
    have hl' : |S - I| ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
      simpa [hS, hI] using hl
    rw [hsplit]
    calc
      |(P - (1 / (Nat.totient q : ℝ)) * I)
          + (1 / (Nat.totient q : ℝ)) * (I - S)|
          ≤ |P - (1 / (Nat.totient q : ℝ)) * I|
            + |(1 / (Nat.totient q : ℝ)) * (I - S)| := abs_add_le _ _
      _ = |P - (1 / (Nat.totient q : ℝ)) * I|
            + (1 / (Nat.totient q : ℝ)) * |I - S| := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
      _ = |P - (1 / (Nat.totient q : ℝ)) * I|
            + (1 / (Nat.totient q : ℝ)) * |S - I| := by
          rw [abs_sub_comm I S]
      _ ≤ C₁ * windowY X ε * (Real.log X) ^ (-A)
            + (1 / (Nat.totient q : ℝ)) *
              (C₂ * windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add hp' (mul_le_mul_of_nonneg_left hl' hc_nonneg)
      _ ≤ C₁ * windowY X ε * (Real.log X) ^ (-A)
            + 1 * (C₂ * windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hc_le hC₂YLnn)
      _ = (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by ring
  have hDv := hD v hvlo hv
  have hDu := hD u hu huX
  have hcard := LEAF_prime_count_prefix_identity q b u v huv
  have hsum := LEAF_log_sum_prefix_identity u v huv
  have hEq :
      (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)
      = ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
    rw [hcard, hsum]
    ring
  rw [hEq]
  calc
    |((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ))|
        ≤ |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
              - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ)|
          + |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
              - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)| :=
          split_abs_sub_le _ _
    _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A)
          + (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := add_le_add hDv hDu
    _ = 2 * (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by ring

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_log_sum_prefix_identity
#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_siegel_walfisz_subinterval_split
