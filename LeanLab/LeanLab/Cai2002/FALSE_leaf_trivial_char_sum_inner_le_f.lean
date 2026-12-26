import LeanLab.Cai2002.SPLIT_LEAF_trivial_char_sum_bound

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- The leaf is false as stated: with modulus one, the trivial character, `M = l = 1`,
`z = 2` and `h = 1`, the filter selects only `n = 3`, so the inner sum equals `log 3`,
whose norm is greater than `1 = f`. -/
theorem not_leaf_trivial_char_sum_inner_le_f :
    ¬ (type_of% @leaf_trivial_char_sum_inner_le_f) := by
  intro h
  have htest := h 1 1 1 (1 : DirichletCharacter ℂ 1) 2 1
  have hset : (Finset.range (⌊(2 : ℝ) + 1⌋₊ + 1)).filter (fun n : ℕ =>
          2 < ((1 * n : ℕ) : ℝ) ∧ ((1 * n : ℕ) : ℝ) ≤ 2 + 1 ∧ n.Coprime 1) = {3} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton, one_mul]
    constructor
    · rintro ⟨_, hlow, hupp⟩
      have hlow' : 2 < n := by exact_mod_cast hlow
      have hupp' : n ≤ 2 + 1 := by exact_mod_cast hupp.1
      omega
    · rintro rfl
      norm_num
  have hχ : (1 : DirichletCharacter ℂ 1) ((3 : ℕ) : ZMod 1) = 1 := by
    let _ : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).2 rfl
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  rw [hset, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three,
    hχ, mul_one, Complex.norm_real, Real.norm_eq_abs] at htest
  have hlog : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hnorm : |Real.log (3 : ℝ)| ≤ 1 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using htest
  exact hlog.not_ge ((le_abs_self _).trans hnorm)

#print axioms not_leaf_trivial_char_sum_inner_le_f

end LeanLab.Cai2002
