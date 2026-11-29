import Mathlib

/-!
Split of `leaf_odd_sharp_bound_small_half_nine` of
`HelfgottMajor/SPLIT_leaf_odd_sharp_bound_small_half.lean`, namespace
`LeanLab.HelfgottMajor.PolyaVinogradov123`, burst-20261129 session S3, step S3-04.
Binary Goldbach is open. AI wrote this Lean code.

The parent is the finite computation `9 <= q <= 1200`, `q` not `2 mod 4`, half period `2 n < q`,
of the cutoff free sharp odd Polya-Vinogradov bound
`||S(n)|| <= sqrt q / pi * (1/2 log q + log log q + 17/10)`, an input of P0014, the explicit
Polya-Vinogradov step of the major arc chapter of Helfgott arXiv 1305.2897v4.
The parent module has an import chain of unbuilt modules, so this file imports Mathlib only and
copies the parent statement verbatim; no `type_of%` check against the parent is made here.

The split proves the trivial range, `n` at most the right side, from the partial sum bound by
`n`, and the bound by the count of `m <= n` coprime to `q`. The remaining range, `n` above the
right side, is the finite computation, cut by ranges of `q` into three LEAF lemmas.
-/

namespace LeanLab.HelfgottMajor.B1129S3_nine
open Real Finset

/-- PROVED: the trivial bound, reproved locally: a partial sum of a Dirichlet character over
`Icc 1 n` has norm at most `n`, from `||χ a|| <= 1`. -/
theorem nine_trivial_partial_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.Icc 1 n, ‖χ (m : ZMod q)‖ ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => DirichletCharacter.norm_le_one χ _
    _ = n := by simp

/-- PROVED: the coprime count bound: a partial sum of a Dirichlet character modulo `q` over
`Icc 1 n` has norm at most the number of `m <= n` coprime to `q`, since `χ m = 0` when
`m` is not a unit modulo `q`. -/
theorem nine_coprime_count {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      (((Finset.Icc 1 n).filter (fun m => Nat.Coprime m q)).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun m => Nat.Coprime m q)]
  have h0 : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ Nat.Coprime m q), χ (m : ZMod q) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_filter] at hm
    exact MulChar.map_nonunit χ (fun hu => hm.2 ((ZMod.isUnit_iff_coprime m q).1 hu))
  rw [h0, add_zero]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m q), ‖χ (m : ZMod q)‖
        ≤ ∑ _m ∈ (Finset.Icc 1 n).filter (fun m => Nat.Coprime m q), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => DirichletCharacter.norm_le_one χ _
    _ = _ := by simp

/-- PROVED: the trivial range of the parent: when `n` is at most the right side, the bound
follows from the partial sum bound by `n`. -/
theorem nine_trivial_range {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ)
    (hle : (n : ℝ) ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10)) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) :=
  (nine_trivial_partial_sum χ n).trans hle

/-- LEAF: finite computation of the sharp odd Polya-Vinogradov bound, input of P0014 for the
major arc chapter of Helfgott arXiv 1305.2897v4, on the moduli `9 <= q <= 100`, `q` not `2 mod 4`,
odd primitive characters, half period `2 n < q`, restricted to `n` above the right side, the
trivial range being proved by `nine_trivial_range`. HARD, a certified finite computation over
characters. -/
theorem leaf_nine_q9_100 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq : q ≤ 100) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  sorry

/-- LEAF: finite computation of the sharp odd Polya-Vinogradov bound, input of P0014 for the
major arc chapter of Helfgott arXiv 1305.2897v4, on the moduli `101 <= q <= 400`, `q` not
`2 mod 4`, odd primitive characters, half period `2 n < q`, restricted to `n` above the right
side, the trivial range being proved by `nine_trivial_range`. HARD, a certified finite
computation over characters. -/
theorem leaf_nine_q101_400 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq101 : 101 ≤ q) (hq : q ≤ 400)
    (hq4 : q % 4 ≠ 2) (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  sorry

/-- LEAF: finite computation of the sharp odd Polya-Vinogradov bound, input of P0014 for the
major arc chapter of Helfgott arXiv 1305.2897v4, on the moduli `401 <= q <= 1200`, `q` not
`2 mod 4`, odd primitive characters, half period `2 n < q`, restricted to `n` above the right
side, the trivial range being proved by `nine_trivial_range`. HARD, a certified finite
computation over characters. -/
theorem leaf_nine_q401_1200 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq401 : 401 ≤ q) (hq : q ≤ 1200)
    (hq4 : q % 4 ≠ 2) (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  sorry

/-- Assembly: exactly the statement of `leaf_odd_sharp_bound_small_half_nine` of
`LeanLab.HelfgottMajor.PolyaVinogradov123`, from the proved trivial range and the three LEAF
lemmas cut by ranges of `q`. -/
theorem leaf_odd_sharp_bound_small_half_nine_of_leaves {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq : q ≤ 1200) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rcases le_or_gt (n : ℝ)
      (sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10)) with h | h
  · exact nine_trivial_range χ n h
  · rcases Nat.lt_or_ge q 101 with h1 | h1
    · exact leaf_nine_q9_100 χ hχ h_odd hq9 (by omega) hq4 n hn h
    · rcases Nat.lt_or_ge q 401 with h2 | h2
      · exact leaf_nine_q101_400 χ hχ h_odd h1 (by omega) hq4 n hn h
      · exact leaf_nine_q401_1200 χ hχ h_odd h2 hq hq4 n hn h

end LeanLab.HelfgottMajor.B1129S3_nine
