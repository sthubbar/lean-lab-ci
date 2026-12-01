import LeanLab.HelfgottMajor.S16OneSidedTrudgian
import Mathlib

/-!
# Display 3.95 for real characters from the arXiv v1 row the book halves, ROUTE BURST S16

Sources:
* Helfgott, The ternary Goldbach problem, book draft Part I of 2019-12-15, section 3.7.3.3,
  page 86, display 3.95 and footnote 5: the error `0.15 log qT + 3.389` is half of Trudgian's two
  sided bound at `η = 0.20` of his Table 1.
* Trudgian, arXiv 1206.1844v1 of 8 June 2012, Theorem 1 and Table 1, page 2, read from arxiv.org
  in this session and checked on the rendered page: column `T ≥ 1`, row `η = 0.20` prints
  `C1 = 0.300` and `C2 = 6.778`, exactly twice the book constants. Display 4.13 with the choice
  `p = -η/7` made after display 4.14 gives the coefficient of `log kT`.
  WAITING COPY: arXiv 1206.1844v1 is not in papers/. The journal version, Math. Comp. 84, 2015,
  prints `0.298` and `6.828` in that place, see `S16OneSidedTrudgian`.

What this file adds.
* `trudgian_v1_eta020`: Theorem 1 of the arXiv v1 with the row `η = 0.20`, the TWO SIDED count.
  No LEAF: it is PROVED from the corrected count of Bennett et al., Corollary 1.2, the LEAF
  `BookZeroHonest1123.bmor_two_sided`, which is below the v1 row.
* `real_case_v1`, PROVED from it: display 3.95 of the book, with the book constants, for
  every REAL primitive non-trivial `χ` and every `T > 1`, and at `T = 1` when `log q ≤ 300`.
  This is the derivation of footnote 5 where it is exact. It is the statement of
  `BookZeroSplit1122.book_395_nontrivial` with the added hypothesis `χ⁻¹ = χ`.
* `trudgian_v1_C1_eta020`, PROVED: display 4.13 of v1 at `η = 0.20`, `p = -1/35` lies in
  `(0.299, 0.300]`, so the v1 entry `0.300` is display 4.13 rounded up.

The complex case is untouched: it stays the LEAF `BookZeroHonest1123.book_395_complex`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16OneSided
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor
open Set Filter Topology

variable {q : ℕ} [NeZero q]

/-- Trudgian, arXiv 1206.1844v1, Theorem 1 with Table 1, page 2, column `T ≥ 1`, row
`η = 0.20`, as printed there: `C1 = 0.300`, `C2 = 6.778`. This is the row book footnote 5 halves.
COUNT TAKEN: the TWO SIDED count, zeros with `0 < β < 1` and `|γ| ≤ T`, full weight at height
plus or minus `T`, with multiplicity, the sum over `stripZeros`. Hypotheses: `T ≥ 1`, `χ`
primitive nonprincipal modulo `k`. WAITING COPY: v1 is not in papers/. Bennett, Martin, O'Bryant,
Rechnitzer 2021, page 1456, report a gap in Trudgian's proof and say that their Corollary 1.2
improves on all of his pairs; so the statement is PROVED here from that corollary, the LEAF
`BookZeroHonest1123.bmor_two_sided`, since `0.298 log qT + 4.358 ≤ 0.300 log qT + 6.778`.
CONDITIONAL ON `bmor_two_sided`. -/
theorem trudgian_v1_eta020 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
        T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
          0.300 * Real.log ((q : ℝ) * T) + 6.778 := by
  have hq : 1 < q := by
    have h0 := NeZero.pos q
    by_contra h
    obtain rfl : q = 1 := by omega
    exact hne (DirichletCharacter.level_one χ)
  have h := BookZeroHonest1123.bmor_two_sided χ hχ hq (by linarith : (5 / 7 : ℝ) ≤ T)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hL : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  exact h.trans (by linarith)

/-- The pair count with the v1 row: for `χ` primitive and non-trivial, the book counts of `χ` and
of its inverse add up to twice the book main term up to `0.300 log qT + 6.778`, for `T > 1`, and
at `T = 1` when `log q ≤ 300`. The passage from the closed two sided count to the half weights is
`pair_of_two_sided`. CONDITIONAL ON `bmor_two_sided` through `trudgian_v1_eta020`. -/
theorem pair_v1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ}
    (hT : 1 ≤ T) (hend : 1 < T ∨ Real.log (q : ℝ) ≤ 300) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤
      0.300 * Real.log ((q : ℝ) * T) + 6.778 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  rcases hT.eq_or_lt with h1 | h1
  · subst h1
    have hlq : Real.log (q : ℝ) ≤ 300 := by
      rcases hend with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    refine pair_of_two_sided_at χ one_pos (trudgian_v1_eta020 χ hχ hne le_rfl) ?_
    rw [mul_one]
    have hpi := Real.pi_gt_three
    have hqpos : (0 : ℝ) < q := by linarith
    have hL0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hlam : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ Real.log (q : ℝ) := by
      apply Real.log_le_log (div_pos hqpos (by positivity))
      apply div_le_self hqpos.le
      have he := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hpi0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
    have hpi1 : (1 : ℝ) / Real.pi ≤ 1 / 3.14 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
      linarith [Real.pi_gt_d2]
    have h2 := mul_le_mul_of_nonneg_left hlam hpi0
    have h3 := mul_le_mul_of_nonneg_right hpi1 hL0
    have h4 : (1 : ℝ) / 3.14 * Real.log (q : ℝ) ≤ 0.3185 * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) hL0
    linarith
  · exact pair_of_two_sided χ one_pos h1
      (fun t ↦ 0.300 * Real.log ((q : ℝ) * t) + 6.778)
      (continuousAt_err hq0 (by linarith) _ _)
      (fun t ht => trudgian_v1_eta020 χ hχ hne ht)

/-- Display 3.95 of the book, with the book constants `0.15` and `3.389`, for REAL primitive
non-trivial `χ`, every `T > 1`, and `T = 1` when `log q ≤ 300`: half of the v1 row
`0.300 log qT + 6.778` is the book error exactly. This is footnote 5 where the halving is exact,
because for `χ⁻¹ = χ` the pair count is twice the one sided count. CONDITIONAL ON
`bmor_two_sided` through `trudgian_v1_eta020`. -/
theorem real_case_v1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hr : χ⁻¹ = χ)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) (hend : 1 < T ∨ Real.log (q : ℝ) ≤ 300) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have h := pair_v1 χ hχ hne hT hend
  rw [hr] at h
  unfold bookError
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- `0.56250 ≤ log (86/49) ≤ 0.56254`, from `86/49 = 2 (1 - 6/49)`, the nine digit bounds for
`log 2` and six terms of the series of `log (1 - x)` with its remainder. Proved. -/
lemma log_86_49 : (0.56250 : ℝ) ≤ Real.log (2 * (1 - 6 / 49)) ∧
    Real.log (2 * (1 - 6 / 49)) ≤ 0.56254 := by
  have hx : |(6 / 49 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 6)
  generalize hL : Real.log (1 - 6 / 49) = L at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 49)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [Real.log_mul (by norm_num) (by norm_num), hL]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith [h.1, h.2]

/-- Trudgian, arXiv 1206.1844v1, display 4.13 with `p = -η/7`, at `η = 0.20`: the coefficient of
`log kT`, `(1/2 - p) / (π log ((1 + η - p) / (1/2 + η)))` with `p = -1/35`, is above `0.299` and
at most `0.300`, the v1 Table 1 entry. Proved. -/
theorem trudgian_v1_C1_eta020 :
    (0.299 : ℝ) < (1 / 2 - (-(1 / 35))) / (Real.pi * Real.log ((1 + 1 / 5 - (-(1 / 35))) / (1 / 2 + 1 / 5))) ∧
    (1 / 2 - (-(1 / 35))) / (Real.pi * Real.log ((1 + 1 / 5 - (-(1 / 35))) / (1 / 2 + 1 / 5))) ≤
      (0.300 : ℝ) := by
  have e : ((1 : ℝ) + 1 / 5 - (-(1 / 35))) / (1 / 2 + 1 / 5) = 2 * (1 - 6 / 49) := by norm_num
  rw [e]
  obtain ⟨hl1, hl2⟩ := log_86_49
  generalize Real.log (2 * (1 - 6 / 49)) = L at hl1 hl2
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hL0 : (0 : ℝ) < L := by linarith
  have hpos : 0 < Real.pi * L := mul_pos Real.pi_pos hL0
  have hlo : (3.141592 : ℝ) * 0.56250 ≤ Real.pi * L :=
    mul_le_mul hp1.le hl1 (by norm_num) Real.pi_pos.le
  have hhi : Real.pi * L ≤ (3.141593 : ℝ) * 0.56254 :=
    mul_le_mul hp2.le hl2 hL0.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

end LeanLab.HelfgottMajor.S16OneSided

#print axioms LeanLab.HelfgottMajor.S16OneSided.trudgian_v1_eta020
#print axioms LeanLab.HelfgottMajor.S16OneSided.pair_v1
#print axioms LeanLab.HelfgottMajor.S16OneSided.real_case_v1
#print axioms LeanLab.HelfgottMajor.S16OneSided.log_86_49
#print axioms LeanLab.HelfgottMajor.S16OneSided.trudgian_v1_C1_eta020
