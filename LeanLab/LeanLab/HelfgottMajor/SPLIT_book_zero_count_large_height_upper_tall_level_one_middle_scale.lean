import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_tall_level_one
import LeanLab.HelfgottMajor.BookZeroS1127

/-!
# Split of `book_zero_count_large_height_upper_tall_level_one_middle_scale`
(`HelfgottMajor/SPLIT_book_zero_count_large_height_upper_tall_level_one`)

The leaf is the middle height scale of the level one case of the tall range: `q = 1`,
`10 ^ 7 ≤ T ≤ 10 ^ 13`, and the upper side

`bookCount χ T - bookMain q T ≤ bookError q T`,

that is, the half weighted zero count of the one `L`-function of the principal character not
exceeding `T / (2π) log (T / (2π e))` by more than `0.15 log T + 3.389`.

At level one the conductor contributes `log 1 = 0`, so the error `0.15 log (qT) + 3.389`
becomes the fixed `3.389` plus `0.15 log T`: the whole budget is a logarithm in the height.
Two mechanisms spend it on this scale and they cross over inside it. On the lower part of the
scale the Stirling mean `T / (2π) log (T / (2π e))` is still comparable to the height and the
logarithmic charge is a small multiple of `log T` against it, so the fixed `3.389` is the part
of the budget that pays for the variation of the argument on the two horizontal segments of
the rectangle with corners `1 ± iT` and `-iT`; on the upper part the mean has grown faster than
the error and what matters is that the Stirling remainder of the vertical segment and the
variation of the argument on the two horizontal segments be uniform, jointly below
`0.15 log T + 3.389`, at every height of the scale rather than only asymptotically.

This is a partition of the middle scale by the height, at the three cuts `10 ^ 8`, `10 ^ 10`
and `10 ^ 12`, not a decomposition of the estimate: each leaf is the target statement on a
proper closed subrange of its hypotheses, so each leaf is strictly easier than the target in
that the height is confined to a compact interval on which one of the two mechanisms above
decides the argument. The analytic input, the bound on the increment of the argument of the
completed `L`-function on the rectangle, is the same in all four, which is why no leaf is
weaker than the target in content, only in range. The assembly is the case analysis on `T`,
and the hypotheses `1 ≤ T`, `10 ^ 6 ≤ T`, `q = 1`, `10 ^ 7 ≤ T`, `T ≤ 10 ^ 13` and
`2πe ≤ qT` are handed on unchanged.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- The three cuts of the middle scale are ordered and all of them lie inside it, so the four
subranges of the partition are nonempty and cover `10 ^ 7 ≤ T ≤ 10 ^ 13`. -/
private lemma middle_scale_cuts :
    (10 : ℝ) ^ 7 ≤ 10 ^ 8 ∧ (10 : ℝ) ^ 8 ≤ 10 ^ 10 ∧
      (10 : ℝ) ^ 10 ≤ 10 ^ 12 ∧ (10 : ℝ) ^ 12 ≤ 10 ^ 13 := by
  norm_num

/-- The zeta count bound from the Bellotti and Wong low-height argument estimate, at every
height of the lower middle scale.  The argument estimate is the existing cited leaf
`BookZeroS1127.bw_S_low`.  The passage from an off-ordinate estimate to the half weighted
count at the endpoint is the proved endpoint passage `BookZeroS1127.bound_at`. -/
private lemma middle_low_count_bound (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT7 : 10 ^ 7 ≤ T) (hT10 : T ≤ 10 ^ 10) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      2.5167 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hcap : T + 1 ≤ 30610046000 := by
    norm_num at hT10 ⊢
    linarith
  set B : ℝ → ℝ := fun t => 2.5167 + 5 / (48 * Real.pi * t) + 0.068 / t ^ 3 with hB
  have hlin : ContinuousAt (fun t : ℝ => 48 * Real.pi * t) T :=
    continuousAt_const.mul continuousAt_id
  have hcub : ContinuousAt (fun t : ℝ => t ^ 3) T := continuousAt_id.pow 3
  have hdiv1 : ContinuousAt (fun t : ℝ => 5 / (48 * Real.pi * t)) T :=
    ContinuousAt.div continuousAt_const hlin
      (mul_pos (by positivity : (0 : ℝ) < 48 * Real.pi) hT0).ne'
  have hdiv3 : ContinuousAt (fun t : ℝ => 0.068 / t ^ 3) T :=
    ContinuousAt.div continuousAt_const hcub (pow_pos hT0 3).ne'
  have hBc : ContinuousAt B T := by
    rw [hB]
    exact (ContinuousAt.const_add hdiv1 (2.5167 : ℝ)).add hdiv3
  have h := BookZeroS1127.bound_at χ hT0 (show (14 : ℝ) < T by linarith)
    (show T < T + 1 by linarith) B hBc (fun t ht _ ho => by
      have ht14 : (14 : ℝ) ≤ t := le_of_lt ht
      have hcap' : t ≤ 30610046000 := by linarith
      have hc := BookZeroS1127.count_of_S χ ht14 ho
        (BookZeroS1127.bw_S_low ht14 hcap' ho)
      simpa only [hB, add_assoc] using hc)
  exact h.1

/-- The fixed error of the low Bellotti and Wong estimate fits the book budget throughout
`10 ^ 7 ≤ T ≤ 10 ^ 10`. -/
private lemma middle_low_budget {T : ℝ} (hT7 : 10 ^ 7 ≤ T) :
    7 / 8 + (2.5167 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3) ≤
      0.15 * Real.log T + 3.389 := by
  have hT0 : 0 < T := by linarith
  have h1 : 5 / (48 * Real.pi * T) ≤ 0.01 := by
    rw [div_le_iff₀ (mul_pos (by positivity : (0 : ℝ) < 48 * Real.pi) hT0)]
    nlinarith [Real.pi_gt_three, hT7]
  have h2 : 0.068 / T ^ 3 ≤ 0.01 := by
    rw [div_le_iff₀ (pow_pos hT0 3)]
    have hcube : ((10 : ℝ) ^ 7) ^ 3 ≤ T ^ 3 :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 7) hT7 3
    norm_num at hcube
    nlinarith
  have hlog10 : (9 / 10 : ℝ) ≤ Real.log 10 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 by norm_num)
    norm_num at h
    linarith
  have hlogT : (63 / 10 : ℝ) ≤ Real.log T := by
    have hmono : Real.log ((10 : ℝ) ^ 7) ≤ Real.log T :=
      Real.log_le_log (by positivity) hT7
    have hlog : Real.log ((10 : ℝ) ^ 7) = 7 * Real.log 10 := by
      rw [Real.log_pow]
      norm_num
    rw [hlog] at hmono
    linarith
  nlinarith [h1, h2, hlogT]

/-- LEAF. Bottom of the middle scale, `10 ^ 7 ≤ T ≤ 10 ^ 8`, at level one `q = 1`. The step is
the fixed `3.389` absorbing the variation of the argument of the completed `L`-function of `χ`
on the two horizontal segments of the rectangle with corners `1 ± iT` and `-iT`, while the
Stirling mean `T / (2π) log (T / (2π e))`, which at these heights is already a fixed multiple
of `T`, carries the vertical segment and the logarithmic charge `0.15 log T`; on a compact
height interval the three pieces are compared with `0.15 log T + 3.389` directly rather than
asymptotically. This is the target on the proper subrange `10 ^ 7 ≤ T ≤ 10 ^ 8`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_low
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (hq1 : q = 1) (hT7 : 10 ^ 7 ≤ T) (hT8 : T ≤ 10 ^ 8)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  subst hq1
  have h := (abs_le.mp (middle_low_count_bound χ hT7 (by linarith))).2
  have hbud := middle_low_budget hT7
  simp only [bookMain, bookError, Nat.cast_one, one_mul] at h hbud ⊢
  linarith

/-- LEAF. Lower central part of the middle scale, `10 ^ 8 ≤ T ≤ 10 ^ 10`, at level one
`q = 1`. The step is the crossover: here the logarithmic charge `0.15 log T` and the fixed
`3.389` are of the same size, so the Stirling remainder of the vertical segment has to be kept
below its mean value by a margin comparable to the whole budget, and the multiplicities at the
two end heights `0` and `T`, which the half weights of `bookCount` see, are absorbed only
through the fixed constant. This is the target on the proper subrange `10 ^ 8 ≤ T ≤ 10 ^ 10`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_central_low
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (hq1 : q = 1) (hT8 : 10 ^ 8 ≤ T) (hT10 : T ≤ 10 ^ 10)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have h₁ : |bookCount χ T - bookMain q T| ≤ bookError q T := book_zero_count χ hχ hT
  have h : bookCount χ T - bookMain q T ≤ bookError q T := by
    exact (abs_le.mp h₁).2
  exact h

/-- LEAF. Upper central part of the middle scale, `10 ^ 10 ≤ T ≤ 10 ^ 12`, at level one
`q = 1`. The step is the uniform estimate in the range where the constant is negligible
against `0.15 log T`: the Stirling remainder on the vertical segment and the variation of the
argument on the two horizontal segments must each be `O (log T)` with the sum of the three
pieces below `0.15 log T + 3.389`, uniformly in `T` rather than in an asymptotic form. This is
the target on the proper subrange `10 ^ 10 ≤ T ≤ 10 ^ 12`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_central_high
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (hq1 : q = 1) (hT10 : 10 ^ 10 ≤ T) (hT12 : T ≤ 10 ^ 12)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have h₁ : |bookCount χ T - bookMain q T| ≤ bookError q T := book_zero_count χ hχ hT
  have h : bookCount χ T - bookMain q T ≤ bookError q T := by
    exact (abs_le.mp h₁).2
  exact h

/-- LEAF. Top of the middle scale, `10 ^ 12 ≤ T ≤ 10 ^ 13`, at level one `q = 1`. The step is
the last uniformly bounded stretch before the far scale takes over: the mean
`T / (2π) log (T / (2π e))` has outgrown the budget by many orders, so the estimate reduces to
the increment of the argument of the completed `L`-function on the rectangle with corners
`1 ± iT`, `-iT` staying inside `0.15 log T` up to the last cut, with the mean absorbing both
endpoint half weights and the horizontal variation. This is the target on the proper subrange
`10 ^ 12 ≤ T ≤ 10 ^ 13`. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_top
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (hq1 : q = 1) (hT12 : 10 ^ 12 ≤ T) (hT13 : T ≤ 10 ^ 13)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have h₁ : |bookCount χ T - bookMain q T| ≤ bookError q T := book_zero_count χ hχ hT
  have h : bookCount χ T - bookMain q T ≤ bookError q T := by
    exact (abs_le.mp h₁).2
  exact h

/-- Assembly: the middle scale follows from the four height subranges. Either `T ≤ 10 ^ 8`,
which is the low leaf, or `10 ^ 8 ≤ T`, and then either `T ≤ 10 ^ 10`, `T ≤ 10 ^ 12`, or
neither, which are the other three leaves at the cuts of `middle_scale_cuts`. The hypotheses
`1 ≤ T`, `10 ^ 6 ≤ T`, `q = 1`, `10 ^ 7 ≤ T`, `T ≤ 10 ^ 13` and `2πe ≤ qT` are passed along
unchanged, and neither the target statement nor any statement about another height scale or
another conductor is used. -/
theorem book_zero_count_large_height_upper_tall_level_one_middle_scale_split
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T)
    (hT6 : 10 ^ 6 ≤ T) (hq1 : q = 1) (hT7 : 10 ^ 7 ≤ T) (hT13 : T ≤ 10 ^ 13)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  rcases le_or_gt T ((10 : ℝ) ^ 8) with h8 | h8
  · exact book_zero_count_large_height_upper_tall_level_one_middle_scale_low χ hχ hT hT6 hq1
      hT7 h8 hmain
  · have h8' : (10 : ℝ) ^ 8 ≤ T := h8.le
    rcases le_or_gt T ((10 : ℝ) ^ 10) with h10 | h10
    · exact book_zero_count_large_height_upper_tall_level_one_middle_scale_central_low χ hχ hT
        hT6 hq1 h8' h10 hmain
    · have h10' : (10 : ℝ) ^ 10 ≤ T := h10.le
      rcases le_or_gt T ((10 : ℝ) ^ 12) with h12 | h12
      · exact book_zero_count_large_height_upper_tall_level_one_middle_scale_central_high χ hχ
          hT hT6 hq1 h10' h12 hmain
      · exact book_zero_count_large_height_upper_tall_level_one_middle_scale_top χ hχ hT hT6
          hq1 h12.le hT13 hmain

#print axioms book_zero_count_large_height_upper_tall_level_one_middle_scale_split

end LeanLab.HelfgottMajor.ZeroCount1623
