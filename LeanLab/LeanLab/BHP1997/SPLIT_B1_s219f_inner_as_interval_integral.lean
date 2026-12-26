/- Job B1 unit 31: proof of s219f_inner_as_interval_integral. AI wrote the Lean code. -/
/-
The leaf `s219f_inner_as_interval_integral` is false as stated. The list `intervals` is only
required to cover the admissible set as a union of half open cells `(iv.1, iv.2]`; nothing
forces `iv.1 ≤ iv.2`, nor disjointness. A reversed pair such as `(3, 2)` is an empty cell, so it
may be appended to any valid list, but its oriented integral `∫ w in 3..2, 1 / log w` is
negative. Counterexample: `p1 = p2 = p3 = 2`, so `u3 < u2` fails and the admissible set is empty,
`x = t = 1`, `ε = 1 / 10 ^ 8`, `intervals = [(3, 2)]`. The left side is `0`, the right side is
`- ∫ w in 2..3, 1 / log w < 0`.

The statement uses `s219fAdm` and `s219fInner`, defined in the target file, so this file imports
the target file.
-/
import LeanLab.BHP1997.DecompF9758

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

theorem s219f_inner_as_interval_integral_b1_false :
    ¬ (∀ {ε : ℝ} (_hε : 0 < ε) (_hε8 : ε ≤ 1 / 10 ^ 8),
    ∀ (x t : ℝ) (_hx : 0 < x) (_ht1 : x ^ (11 / 20 + ε) ≤ t) (_ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ∀ (intervals : List (ℝ × ℝ)),
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) →
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
        (intervals.map (fun iv : ℝ × ℝ => ∫ w in iv.1..iv.2, 1 / Real.log w)).sum) := by
  intro h
  have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have hcov : ∀ (v : ℝ), s219fAdm (1 / 10 ^ 8) 1 1 ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) v ↔
      ∃ iv ∈ [((3 : ℝ), (2 : ℝ))], iv.1 < v ∧ v ≤ iv.2 := by
    intro v
    constructor
    · rintro ⟨-, -, -, h32, -⟩
      exact absurd h32 (lt_irrefl _)
    · rintro ⟨iv, hiv, h1, h2⟩
      simp only [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      linarith
  have key := h hε le_rfl 1 1 one_pos (by norm_num) (by norm_num) 2 2 2
    Nat.prime_two Nat.prime_two Nat.prime_two [((3 : ℝ), (2 : ℝ))] hcov
  have hL : s219fInner (1 / 10 ^ 8) 1 1 ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = 0 := by
    unfold s219fInner
    have : (fun v : ℝ => if s219fAdm (1 / 10 ^ 8) 1 1 ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) v
        then 1 / Real.log v else 0) = fun _ => 0 := by
      funext v
      rw [if_neg]
      rintro ⟨-, -, -, h32, -⟩
      exact lt_irrefl _ h32
    rw [this]
    simp
  have hpos : 0 < ∫ w in (2 : ℝ)..3, 1 / Real.log w := by
    have hcont : ContinuousOn (fun w : ℝ => 1 / Real.log w) (Set.uIcc 2 3) := by
      apply ContinuousOn.div continuousOn_const
      · exact Real.continuousOn_log.mono (by
          intro w hw
          rw [Set.uIcc_of_le (by norm_num)] at hw
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hw.1])
      · intro w hw
        rw [Set.uIcc_of_le (by norm_num)] at hw
        exact (Real.log_pos (by linarith [hw.1])).ne'
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
    · intro w hw
      exact one_div_pos.mpr (Real.log_pos (by linarith [hw.1]))
    · norm_num
  rw [hL] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at key
  rw [intervalIntegral.integral_symm] at key
  linarith

end LeanLab.BHP1997.Upper312Route
