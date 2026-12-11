/-
Split of the MEDIUM LEAF `leaf_wu_R2_inner_primitive`, Split118WuR2Reduce.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 117. ROUTE BURST burst-20261210, session S1,
KEEP GOING on target Cai2002, part p9 of claude/Cai2002-S1-b1210.

* PROVED `wu_R2_inner_triangle`: wuR2Inner at most the sum over non principal chi mod q of the
  norm of the sum over l of g(l) chi(l) times the sum of Lambda(n) chi(n).
* LEAF `leaf_wu_R2_induced_sum`, class MEDIUM: that sum is at most the sum over f | q, f at least
  2, and primitive chi* mod f of |E_q(z, h, chi*)|, by chi to its primitive inducing character.
* PROVED `wu_R2_inner_primitive_of_parts`: the exact statement of `leaf_wu_R2_inner_primitive`.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Reduce

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Wu 1993 page 117, the first step of the passage to primitive characters: the sum over l and
over non principal chi mod q swapped, the triangle inequality over chi, and |conj chi(a)| = 1 for
a prime to q. -/
theorem wu_R2_inner_triangle (g : ℕ → ℝ) (L q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (z h : ℝ) :
    wuR2Inner g L z h q a ≤
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  unfold wuR2Inner
  rw [dif_neg hq0]
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  set T := (Icc 1 L).filter (fun l => l.Coprime q) with hT
  set S : ℕ → DirichletCharacter ℂ q → ℂ := fun l χ =>
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hS
  have hswap : ∑ l ∈ T, (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) * S l χ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        conj (χ (a : ZMod q)) * ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod q) * S l χ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases h1 : χ = 1
    · simp [h1]
    · rw [if_pos h1]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [if_neg h1]
      ring
  rw [hswap]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  congr 1
  · ext χ; simp
  funext χ
  have hn : ‖χ (a : ZMod q)‖ = 1 := by
    have := DirichletCharacter.unit_norm_eq_one χ hunit.unit
    rwa [IsUnit.unit_spec] at this
  rw [norm_mul, Complex.norm_conj, hn, one_mul]

open Classical in
/-- LEAF: Wu 1993 page 117, each non principal chi mod q, q at least 1, is induced by its
primitive character chi* mod f, f the conductor, f | q and f at least 2 since chi is not
principal, and chi to the pair f, chi* is injective. For l prime to q, chi(l) = chi*(l); for
every n, chi(n) = chi*(n) when (n, q) = 1 and chi(n) = 0 otherwise, so the inner sum for chi is
E_q(z, h, chi*), the n sum of `wuEm` with (n, q) = 1. Class MEDIUM. -/
theorem leaf_wu_R2_induced_sum :
    ∀ (g : ℕ → ℝ) (L q : ℕ), 1 ≤ q → ∀ z h : ℝ,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖wuEm g L q χ z h‖ := by
  sorry

/-- The exact statement of `leaf_wu_R2_inner_primitive` from `wu_R2_inner_triangle` and the
LEAF of this file. -/
theorem wu_R2_inner_primitive_of_parts : type_of% leaf_wu_R2_inner_primitive := by
  intro g L q a hq ha z h
  exact (wu_R2_inner_triangle g L q a hq ha z h).trans (leaf_wu_R2_induced_sum g L q hq z h)

#print axioms wu_R2_inner_triangle
#print axioms wu_R2_inner_primitive_of_parts

end LeanLab.Cai2002
