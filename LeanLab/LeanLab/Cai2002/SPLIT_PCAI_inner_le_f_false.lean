import LeanLab.Cai2002.SPLIT_LEAF_trivial_char_sum_bound

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- The fourth leaf of the trivial character sum split is false: with `f = 1`, trivial
character, `M = 1`, `l = 1`, `z = 0`, `h = 3` the inner sum is `log 2 + log 3 > 1`. -/
theorem leaf_trivial_char_sum_inner_le_f_false :
    ¬ (∀ (f M l : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
    ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ (f : ℝ)) := by
  intro h
  have hchi : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := by
    intro x
    letI : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).mpr rfl
    exact MulChar.one_apply (isUnit_of_subsingleton x)
  have hinner : (Finset.range (⌊(0 : ℝ) + 3⌋₊ + 1)).filter (fun n : ℕ =>
      (0 : ℝ) < ((1 * n : ℕ) : ℝ) ∧ ((1 * n : ℕ) : ℝ) ≤ 0 + 3 ∧ n.Coprime 1) = {1, 2, 3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2, _⟩
      have h1nat : 0 < 1 * n := by exact_mod_cast h1
      have h2nat : 1 * n ≤ 0 + 3 := by exact_mod_cast h2
      omega
    · intro hn
      rcases hn with rfl | rfl | rfl <;> norm_num
  have hle := h 1 1 1 (1 : DirichletCharacter ℂ 1) 0 3
  rw [hinner] at hle
  rw [Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)] at hle
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  simp only [hchi, h2, h3, ArithmeticFunction.vonMangoldt_apply_one, mul_one] at hle
  have heq : ((0 : ℝ) : ℂ) + (Real.log 2 : ℂ) + (Real.log 3 : ℂ) = ((Real.log 2 + Real.log 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
  have hnorm : ‖((Real.log 2 + Real.log 3 : ℝ) : ℂ)‖ = Real.log 2 + Real.log 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [← add_assoc, heq, hnorm] at hle
  norm_num at hle
  linarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf_trivial_char_sum_inner_le_f_false
