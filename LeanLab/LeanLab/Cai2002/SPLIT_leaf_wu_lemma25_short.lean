import LeanLab.Cai2002.Split118WuR2Lemma25

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the conductor-range splitting identity at the midpoint cutoff
floor (log X) ^ (r / 2). For a nonnegative function F of the conductor, the sum over
conductors from 2 to b is the sum over 2 to a plus the sum over a + 1 to b, whenever
1 <= a <= b. -/
theorem leaf_wu_lemma25_short_conductor_split
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (F : ℕ → ℝ) :
    ∑ f ∈ Icc 2 b, F f = ∑ f ∈ Icc 2 a, F f + ∑ f ∈ Icc (a + 1) b, F f := by
  have hu : Icc 2 b = Icc 2 a ∪ Icc (a + 1) b := by
    ext x
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 2 a) (Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Icc] at hx hy
    omega
  rw [hu, Finset.sum_union hd]

open Classical in
/-- LEAF: the small-conductor estimate. The total over conductors from 2 to
floor (log X) ^ (r / 2) of the norms of the short-interval von Mangoldt character sums
over the chosen window is at most K y / (log X) ^ A. -/
theorem leaf_wu_lemma25_short_small_conductor :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  sorry

open Classical in
/-- LEAF: the large-conductor estimate. The total over conductors strictly above
floor (log X) ^ (r / 2) and at most floor (log X) ^ r of the norms of the
short-interval von Mangoldt character sums over the chosen window is at most
K y / (log X) ^ A. -/
theorem leaf_wu_lemma25_short_large_conductor :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  sorry

open Classical in
/-- The target estimate assembled from the three leaves: split the conductor range at
floor (log X) ^ (r / 2), apply the small-conductor and large-conductor bounds, and add
the two constants. -/
theorem leaf_wu_lemma25_short_split :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  intro ε r A hε hr hA
  obtain ⟨K1, hK1, X01, hX01⟩ :=
    leaf_wu_lemma25_short_small_conductor ε r A hε hr hA
  obtain ⟨K2, hK2, X02, hX02⟩ :=
    leaf_wu_lemma25_short_large_conductor ε r A hε hr hA
  refine ⟨K1 + K2, by linarith, max (max X01 X02) 3, ?_⟩
  intro X hX y hy0 hyX Y Z hYZ
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX01' : X01 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX02' : X02 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hxlog : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have ha1 : 1 ≤ ⌊log X ^ (r / 2)⌋₊ := by
    apply Nat.le_floor
    have h1 : 0 ≤ r / 2 := by linarith
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog h1
  have hab : ⌊log X ^ (r / 2)⌋₊ ≤ ⌊log X ^ r⌋₊ := by
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow_of_exponent_le hxlog (by linarith)
  have hsmall := hX01 X hX01' y hy0 hyX Y Z hYZ
  have hlarge := hX02 X hX02' y hy0 hyX Y Z hYZ
  have hsplit := leaf_wu_lemma25_short_conductor_split
    ⌊log X ^ (r / 2)⌋₊ ⌊log X ^ r⌋₊ ha1 hab
    (fun f => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)
  calc
    ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        = ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
          + ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := hsplit
    _ ≤ K1 * y / log X ^ A + K2 * y / log X ^ A := add_le_add hsmall hlarge
    _ = (K1 + K2) * y / log X ^ A := by ring

#print axioms leaf_wu_lemma25_short_split

end LeanLab.Cai2002
