import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-!
# Split of `LFunction_EM2_bound`, burst 20261129 S1, step EM2-split

The parent leaf `Feed1127LowZeroEMHalf.LFunction_EM2_bound` is the Euler Maclaurin formula with
two Bernoulli terms for `L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, `Re s > 0`, `s ≠ 1`.

* PROVED `LFunction_eq_sum_Icc_hurwitzZeta`: the Hurwitz decomposition
  `L(s, χ) = q^(-s) Σ_{a ∈ Icc 1 q} χ(a) ζ(s, a/q)` from the Mathlib definition of
  `ZMod.LFunction`, Davenport, Multiplicative Number Theory, Chapter 9.
* LEAF MEDIUM `LEAF_hurwitzZeta_EM2_bound`: for one shift `α ∈ (0, 1]`, the Euler Maclaurin
  identity with two Bernoulli terms for `ζ(s, α)` and the remainder bound from `|B₂| ≤ 1/6`,
  Edwards, Riemann's Zeta Function, Chapter 6, and Titchmarsh, Section 2.1 display 2.1.5,
  shifted by `α`. The case `α = 1` is `Feed1122ZetaLowBox.riemannZeta_eq_EM2` with
  `norm_EM2_int_le`.
* PROVED `LFunction_EM2_bound_of`: the parent statement, character for character, from the two.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex HurwitzZeta

variable {q : ℕ} [NeZero q]

/-- The Hurwitz decomposition of a Dirichlet `L`-function, Davenport Chapter 9:
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, read off the Mathlib definition of
`ZMod.LFunction` by reindexing `ZMod q` by `Finset.Icc 1 q`. Valid for every `s`. -/
theorem LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]

/-- LEAF: Euler Maclaurin with two Bernoulli terms for `ζ(s, α)`, one shift `α ∈ (0, 1]` of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Edwards Chapter 6, Titchmarsh display 2.1.5
shifted by `u ↦ u + α`, Davenport Chapter 9: `ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1)
+ (N+α)^(-s)/2 + s (N+α)^(-s-1)/12 - R`, `R = s(s+1)/2 ∫_N^∞ B₂({u}) (u+α)^(-s-2) du`, and
`|B₂| ≤ 1/6` gives `|R| ≤ |s| |s+1| (N+α)^(-σ-1) / (12 (σ+1))`. The case `α = 1` is the
proved `Feed1122ZetaLowBox.riemannZeta_eq_EM2`. Class MEDIUM. -/
theorem LEAF_hurwitzZeta_EM2_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    ‖hurwitzZeta (α : UnitAddCircle) s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ * ((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  sorry

/-- Assembly, burst 20261129 S1 EM2-split: the statement of `LFunction_EM2_bound` character for
character, proved from `LFunction_eq_sum_Icc_hurwitzZeta` and the per shift leaf
`LEAF_hurwitzZeta_EM2_bound` at `α = a/q`, by the triangle inequality over `a ∈ Icc 1 q`. -/
theorem LFunction_EM2_bound_of (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hσ : 0 < s.re + 1 := by linarith
  rw [LFunction_eq_sum_Icc_hurwitzZeta, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), neg_re]
  have key : ‖∑ a ∈ Finset.Icc 1 q, (χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s -
      χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖ ≤
      ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ *
        (‖s‖ * ‖s + 1‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (12 * (s.re + 1))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha1) hq
    have hα1 : (a : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast haq)
    have h := LEAF_hurwitzZeta_EM2_bound hα0 hα1 hs h1 N
    have hc : (((a : ℝ) / q : ℝ) : ℂ) = (a : ℂ) / q := by push_cast; ring
    rw [hc] at h
    exact h
  have hsum : ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ *
      (‖s‖ * ‖s + 1‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1) / (12 * (s.re + 1))) =
      ‖s‖ * ‖s + 1‖ / 12 *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hqpos : 0 ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg hq.le _
  calc (q : ℝ) ^ (-s.re) * ‖∑ a ∈ Finset.Icc 1 q,
        (χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s -
      χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖
      ≤ (q : ℝ) ^ (-s.re) * (‖s‖ * ‖s + 1‖ / 12 *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) /
          (s.re + 1)) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left key hqpos
    _ = ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) /
          (s.re + 1) := by ring

example : type_of% @LFunction_EM2_bound_of = type_of% @LFunction_EM2_bound := rfl

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
