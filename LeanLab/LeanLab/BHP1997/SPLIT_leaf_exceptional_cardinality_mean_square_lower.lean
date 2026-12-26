/-
Split of `leaf_exceptional_cardinality_mean_square_lower` from
`LeanLab.BHP1997.SPLIT_leaf_exceptional_cardinality` into two leaves: the
principal character contribution and the contribution of the non-principal
characters remaining outside the exceptional family. The assembly theorem keeps
the target statement unchanged and is derived from the two leaves with no
unproved step of its own.
-/
import LeanLab.BHP1997.SPLIT_leaf_exceptional_cardinality

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-- LEAF: Step 1 of 2. The principal character contribution to the averaged
squared centred short sums in the lower part of the shift range. The single
character `1` is isolated from the sum; its centred window sum is estimated
directly, with the same power of `q * sieveQ ε x`, the same interval length
`x ^ (11 / 20 + ε)` and the same logarithmic saving `Real.log x ^ (-A)`. -/
theorem leaf_mean_square_lower_principal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2 of 2. The non-principal character contribution to the averaged
squared centred short sums in the lower part of the shift range. The sum runs
over the characters outside the exceptional family `E A x q` that are different
from `1`; the family and its cardinality bound are hypotheses, and the estimate
keeps the same power of `q * sieveQ ε x`, interval length and logarithmic
saving. -/
theorem leaf_mean_square_lower_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Splitting a sum over a finite set into the distinguished element, when it
belongs to the set, and the sum over the remaining elements. -/
private theorem sum_eq_one_add_filter_ne {α : Type} [DecidableEq α]
    (S : Finset α) (one : α) (f : α → ℝ) :
    ∑ χ ∈ S, f χ =
      (if one ∈ S then f one else 0) + ∑ χ ∈ S.filter (fun χ => χ ≠ one), f χ := by
  by_cases h : one ∈ S
  · rw [if_pos h]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun χ => χ = one) f]
    have hfilter : S.filter (fun χ => χ = one) = {one} := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hχ
        exact hχ.2
      · intro hχ
        subst hχ
        exact ⟨h, rfl⟩
    rw [hfilter, Finset.sum_singleton]
  · rw [if_neg h]
    have hfilter : S.filter (fun χ => χ ≠ one) = S := by
      ext χ
      simp only [Finset.mem_filter]
      constructor
      · intro hχ
        exact hχ.1
      · intro hχ
        exact ⟨hχ, fun hχ' => h (hχ' ▸ hχ)⟩
    rw [hfilter, zero_add]

/-- Assembly of `leaf_exceptional_cardinality_mean_square_lower` from the two
leaves above. -/
theorem leaf_exceptional_cardinality_mean_square_lower_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    leaf_mean_square_lower_principal h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ :=
    leaf_mean_square_lower_nonprincipal h4 h9 ω hω hz hε hε8 (E := E) hcard A hA
  let M : ℝ := max (max C1 C2) 1
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hC1M : C1 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_left C1 C2) (le_max_left _ 1)
  have hC2M : C2 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_right C1 C2) (le_max_left _ 1)
  refine ⟨2 * M, ?_⟩
  intro x hx q hq hqQ z hzlo hzhi
  have hMx : M ≤ x := by
    have h2 : M ≤ 2 * M := by linarith
    exact le_trans h2 hx
  have hxC1 : C1 ≤ x := le_trans hC1M hMx
  have hxC2 : C2 ≤ x := le_trans hC2M hMx
  have hx1 : (1 : ℝ) ≤ x := le_trans hM1 hMx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hQ0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  have hLA : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  let R0 : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
  have hR0 : (0 : ℝ) ≤ R0 := by
    dsimp [R0]
    exact mul_nonneg (mul_nonneg hQ0 hY0) hLA
  let I : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have h1' : I (1 : DirichletCharacter ℂ q) ≤ C1 * R0 := by
    simpa [I, R0, mul_assoc] using hC1 x hxC1 q hq hqQ z hzlo hzhi
  have h2' : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
        (fun χ => χ ≠ 1), I χ) ≤ C2 * R0 := by
    simpa [I, R0, mul_assoc] using hC2 x hxC2 q hq hqQ z hzlo hzhi
  have hsplit := sum_eq_one_add_filter_ne
    ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q)
    (1 : DirichletCharacter ℂ q) I
  by_cases hmem : (1 : DirichletCharacter ℂ q) ∈
      (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q
  · rw [hsplit, if_pos hmem]
    have hsumC : C1 + C2 ≤ 2 * M := by
      linarith [hC1M, hC2M]
    calc I (1 : DirichletCharacter ℂ q) +
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1), I χ
        ≤ C1 * R0 + C2 * R0 := add_le_add h1' h2'
      _ = (C1 + C2) * R0 := by ring
      _ ≤ (2 * M) * R0 := mul_le_mul_of_nonneg_right hsumC hR0
      _ = (2 * M) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            dsimp [R0]
            ring
  · rw [hsplit, if_neg hmem, zero_add]
    calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1), I χ
        ≤ C2 * R0 := h2'
      _ ≤ (2 * M) * R0 := mul_le_mul_of_nonneg_right (by linarith [hC2M, hM1]) hR0
      _ = (2 * M) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            dsimp [R0]
            ring

end LeanLab.BHP1997.LowerShortC165
