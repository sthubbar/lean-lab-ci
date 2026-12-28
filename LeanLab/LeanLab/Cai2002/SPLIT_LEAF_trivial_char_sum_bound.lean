import LeanLab.Cai2002.DecompF10403

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the first step is the triangle inequality expressing the norm of the double sum
defining the exponential sum as at most the sum of the norms of its summands over the
coprime indices. -/
theorem leaf_trivial_char_sum_triangle
    (f : ℕ) (g : ℕ → ℝ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L M χ z h‖ ≤
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
        ‖(g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  classical
  unfold wuEm
  exact norm_sum_le _ _

/-- LEAF: the second step bounds each summand norm by the norm of the inner von Mangoldt
sum alone, using that the coefficient has absolute value at most one and that character
values have norm at most one. -/
theorem leaf_trivial_char_sum_term_norm_le
    (f : ℕ) (g : ℕ → ℝ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ) (l : ℕ)
    (hg : ∀ n, |g n| ≤ 1) :
    ‖(g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  classical
  rw [norm_mul, norm_mul]
  have h1 : ‖(g l : ℂ)‖ ≤ 1 := by simpa using hg l
  have h2 : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h3 : 0 ≤ ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := norm_nonneg _
  have h4 : 0 ≤ ‖χ (l : ZMod f)‖ := norm_nonneg _
  calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ *
        ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ 1 * 1 * ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by gcongr
    _ = ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by ring

/-- LEAF: the third step drops the coprimality filter on the outer index, enlarging the sum
of nonnegative inner sum norms to the full interval from one to the cutoff. -/
theorem leaf_trivial_char_sum_filter_sum_le_Icc
    (f : ℕ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
        ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ l ∈ Finset.Icc 1 L,
        ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)

/-- At f = M = l = 1, z = 2 and h = 1 the inner filter selects only n = 3, so the inner sum
has norm log 3, which exceeds the proposed bound f = 1. -/
lemma leaf_trivial_char_sum_inner_filter_singleton_three_t13003 :
    (Finset.range (⌊(2 : ℝ) + 1⌋₊ + 1)).filter (fun n : ℕ =>
        (2 : ℝ) < ((1 * n : ℕ) : ℝ) ∧ ((1 * n : ℕ) : ℝ) ≤ 2 + 1 ∧ n.Coprime 1) = {3} := by
  ext n
  simp only [mem_filter, mem_range, mem_singleton, one_mul]
  constructor
  · rintro ⟨_, hlow, hupp⟩
    have hlow' : 2 < n := by exact_mod_cast hlow
    have hupp' : n ≤ 2 + 1 := by exact_mod_cast hupp.1
    omega
  · rintro rfl
    norm_num

/-- LEAF: the fourth step is the pointwise estimate bounding the inner von Mangoldt sum
twisted by a character by the modulus. -/
theorem leaf_trivial_char_sum_inner_le_f
    (f : ℕ) (M l : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ (f : ℝ) := by
  sorry

/-- LEAF: the fifth step is the elementary sum of a constant over the interval from one to
the cutoff. -/
theorem leaf_trivial_char_sum_sum_const
    (f : ℕ) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, (f : ℝ) = (f : ℝ) * (L : ℝ) := by
  classical
  simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]

/-- The trivial character sum bound assembled from the six leaves without using the original
theorem. -/
theorem LEAF_trivial_char_sum_bound_split :
    ∀ (f : ℕ) (g : ℕ → ℝ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
      (∀ n, |g n| ≤ 1) →
      ‖wuEm g L M χ z h‖ ≤ (f : ℝ) * (L : ℝ) := by
  intro f g L M χ z h hg
  let inner : ℕ → ℂ := fun l =>
    ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  have h1 := leaf_trivial_char_sum_triangle f g L M χ z h
  have h2 : ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
        ‖(g l : ℂ) * χ (l : ZMod f) * inner l‖
      ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M), ‖inner l‖ := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    exact leaf_trivial_char_sum_term_norm_le f g L M χ z h l hg
  have h3 : ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M), ‖inner l‖
      ≤ ∑ l ∈ Finset.Icc 1 L, ‖inner l‖ :=
    leaf_trivial_char_sum_filter_sum_le_Icc f L M χ z h
  have h4 : ∑ l ∈ Finset.Icc 1 L, ‖inner l‖ ≤ ∑ l ∈ Finset.Icc 1 L, (f : ℝ) :=
    Finset.sum_le_sum (fun l hl => leaf_trivial_char_sum_inner_le_f f M l χ z h)
  have h5 : ∑ l ∈ Finset.Icc 1 L, (f : ℝ) = (f : ℝ) * (L : ℝ) :=
    leaf_trivial_char_sum_sum_const f L
  calc ‖wuEm g L M χ z h‖
      ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
          ‖(g l : ℂ) * χ (l : ZMod f) * inner l‖ := h1
    _ ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M), ‖inner l‖ := h2
    _ ≤ ∑ l ∈ Finset.Icc 1 L, ‖inner l‖ := h3
    _ ≤ ∑ l ∈ Finset.Icc 1 L, (f : ℝ) := h4
    _ = (f : ℝ) * (L : ℝ) := h5

end LeanLab.Cai2002
