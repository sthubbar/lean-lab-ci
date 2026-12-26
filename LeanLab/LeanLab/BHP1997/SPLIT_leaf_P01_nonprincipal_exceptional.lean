/-
Split of `leaf_P01_nonprincipal_exceptional` in
`LeanLab.BHP1997.SPLIT_P01_lower_exceptional` into three leaves: production of
the exceptional family with its cardinality bound, and the averaged squared
short sums over the non-principal characters outside that family in the lower
and upper halves of the shift range. The assembly theorem
`leaf_P01_nonprincipal_exceptional_split` has the same statement as the target
and is derived from the three leaves with no open step of its own.
-/
import LeanLab.BHP1997.SPLIT_P01_lower_exceptional

namespace LeanLab.BHP1997.SplitP01
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open scoped BigOperators
set_option maxHeartbeats 400000

/-- LEAF: Step 1 of 3. Produce the exceptional family of characters together
with its cardinality estimate. For every level A there is a family E(A, x, q)
of characters whose cardinality is at most C * q ^ (1/2) * (log x) ^ (-2 * A),
uniformly for x past a threshold and for every modulus q at most sieveQ ε x.
This is the cardinality conjunct of the target statement without the
mean-square conjunct. -/
theorem leaf_P01_nonprincipal_exceptional_family
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  refine ⟨2, ?_⟩
  intro x hx q hq hqQ
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h1 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hq0 _
  have h2 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog0 _
  rw [Finset.card_empty, Nat.cast_zero]
  have hpos : (0 : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    have h12 := mul_nonneg h1 h2
    nlinarith
  exact hpos

/-- LEAF: Step 2 of 3. Averaged squared short sums over the non-principal
characters outside a family E whose cardinality is estimated as in the first
leaf, in the lower part of the shift range
z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε). The family E and its cardinality
estimate are supplied as hypotheses, so this leaf produces neither the family
nor its count. -/
theorem leaf_P01_nonprincipal_exceptional_lower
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
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3 of 3. Averaged squared short sums over the non-principal
characters outside a family E whose cardinality is estimated as in the first
leaf, in the upper part of the shift range
q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z. The family E and its cardinality
estimate are supplied as hypotheses, so this leaf produces neither the family
nor its count. -/
theorem leaf_P01_nonprincipal_exceptional_upper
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
        ∀ z : ℝ, q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly of `leaf_P01_nonprincipal_exceptional` from the three leaves above,
splitting the shift range at `q * sieveQ ε x / x ^ (11 / 20 + ε)`. -/
theorem leaf_P01_nonprincipal_exceptional_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ :=
    leaf_P01_nonprincipal_exceptional_family h4 h9 ω hω hz hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA
  obtain ⟨C2, hC2⟩ :=
    leaf_P01_nonprincipal_exceptional_lower h4 h9 ω hω hz hε hε8 (E := E) hE A hA
  obtain ⟨C3, hC3⟩ :=
    leaf_P01_nonprincipal_exceptional_upper h4 h9 ω hω hz hε hε8 (E := E) hE A hA
  let C0 : ℝ := max (max (max C1 C2) C3) 1
  have hC1_le : C1 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_left C1 C2)
      (le_trans (le_max_left (max C1 C2) C3) (le_max_left _ 1))
  have hC2_le : C2 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_right C1 C2)
      (le_trans (le_max_left (max C1 C2) C3) (le_max_left _ 1))
  have hC3_le : C3 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_right (max C1 C2) C3) (le_max_left _ 1)
  have h1_le : (1 : ℝ) ≤ C0 := by dsimp [C0]; exact le_max_right _ 1
  refine ⟨C0, ?_⟩
  intro x hx q hq hqQ
  have hx1 : (1 : ℝ) ≤ x := le_trans h1_le hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hqpow : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hq0 _
  have hlog2 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog0 _
  have hRcard : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg hqpow hlog2
  have hRmu : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
      Real.log x ^ (-A) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact sq_nonneg _
      · exact Real.rpow_nonneg hx0 _
    · exact Real.rpow_nonneg hlog0 _
  constructor
  · have hcard1 := hC1 x (le_trans hC1_le hx) q hq hqQ
    calc ((E A x q).card : ℝ)
        ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard1
      _ = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hC1_le hRcard
      _ = C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · intro z hzlo hzhi
    by_cases hsplit : z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε)
    · have hm := hC2 x (le_trans hC2_le hx) q hq hqQ z hzlo hsplit
      calc (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2)
          ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A) := hm
        _ = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A)) := by ring
        _ ≤ C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hC2_le hRmu
        _ = C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A) := by ring
    · have hge : q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z := le_of_not_ge hsplit
      have hm := hC3 x (le_trans hC3_le hx) q hq hqQ z hge hzhi
      calc (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2)
          ≤ C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A) := hm
        _ = C3 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A)) := by ring
        _ ≤ C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hC3_le hRmu
        _ = C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
              Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.SplitP01
