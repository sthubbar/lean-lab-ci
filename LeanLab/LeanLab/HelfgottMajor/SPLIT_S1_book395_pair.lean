import LeanLab.HelfgottMajor.DecompF3476
import LeanLab.HelfgottMajor.BookZeroHonest1123
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_le_height
import Mathlib

/-!
# Split of `DecompF3476.book_395_pair_F3476`, ROUTE BURST S1, burst-20261129, unit S1-09

Source: Bennett, Martin, O'Bryant, Rechnitzer, Counting zeros of Dirichlet L-functions,
Math. Comp. 90, 2021, 1455 to 1482, Theorem 1.1 and Corollary 1.2, journal page 1456,
checked on the rendered page. Theorem 1.1: for `χ` primitive of conductor `q > 1` and
`T ≥ 5/7`, with `ℓ = log (q (T + 2) / (2π))`, if `ℓ ≤ 1.567` then `N(T, χ) = 0`, and otherwise
`|N(T, χ) - (T/π log (qT/(2πe)) - χ(-1)/4)| ≤ 0.22737 ℓ + 2 log (1 + ℓ) - 0.5`.
`N(T, χ)` counts zeros with `0 < β < 1` and `|γ| ≤ T`, with multiplicity, full weight at
`|γ| = T`: two sided and closed.

The cited theorem is NOT restated here. It is the existing LEAF
`ZeroCount1623.bennett_two_sided_zero_count` of
`SPLIT_book_zero_count_large_height_upper_short_conductor_le_height`, already in Theorem 1.1 native
form on the lab objects and already split by range of `ℓ` in `SPLIT_bennett_two_sided_zero_count`.
This file adds no new LEAF.

PROVED here:
* `s1_log_a_le`, `s1_log_c_ge`: certified bounds for `log 28.3168` and `log (10π/19)`.
* `s1_cor_arith`: for `q ≥ 2`, `T ≥ 5/7` and `ℓ > 1.567`, the Theorem 1.1 error plus `1/4` is at
  most `0.298 log (qT) + 4.358`. The margin is about `0.0003`, at `ℓ` near `27.3` and `T = 5/7`.
* `s1_small_main`: for `ℓ ≤ 1.567` the main term itself is at most `0.298 log (qT) + 4.358`.
* `bmor_two_sided_of`: Corollary 1.2, second member, from Theorem 1.1; same type as the LEAF
  `BookZeroHonest1123.bmor_two_sided`, checked by `rfl`.
* `book_395_pair_F3476_of`: the parent statement character for character, from the count identity
  `BookZeroHonest1123.pair_weight_sum`, which rests on `ZeroCount1623.stripZeros_conj` through
  `bookCount_inv`, and the left limit for the zeros at height exactly `T`; the endpoint
  `T = 5/7` is handled by a direct bound on the main term.

Only `q ≥ 2` is used, not the sharper fact that a primitive character has `q ≥ 3`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.ZeroCount1623
open Set Filter Topology

variable {q : ℕ} [NeZero q]

/-- `log 28.3168 ≤ 3.34346`, from `28.3168 = 2^5 (1 - 0.1151)`, the bound `log 2 < 0.6931471808`
and six terms of the series of `log (1 - x)` with its remainder. Proved. -/
lemma s1_log_a_le : Real.log 28.3168 ≤ 3.34346 := by
  have hx : |(0.1151 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 6)).2
  generalize hL : Real.log (1 - 0.1151) = L at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.1151)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have e : (28.3168 : ℝ) = 2 ^ 5 * (1 - 0.1151) := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, hL]
  have hl2 := Real.log_two_lt_d9
  push_cast
  linarith

/-- `0.5028 ≤ log (10π/19)`, from `10π/19 ≥ 1.6534 = 2 (1 - 0.1733)`, the bound
`0.6931471803 < log 2` and six terms of the series of `log (1 - x)` with its remainder. Proved. -/
lemma s1_log_c_ge : (0.5028 : ℝ) ≤ Real.log (10 * Real.pi / 19) := by
  have hx : |(0.1733 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 6)).1
  generalize hL : Real.log (1 - 0.1733) = L at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.1733)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have hpi := Real.pi_gt_d6
  have hmono : Real.log (2 * (1 - 0.1733)) ≤ Real.log (10 * Real.pi / 19) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
  rw [Real.log_mul (by norm_num) (by norm_num), hL] at hmono
  have hl2 := Real.log_two_gt_d9
  linarith

/-- The arithmetic of Corollary 1.2, second member, from Theorem 1.1 of Bennett et al. 2021:
for `q ≥ 2`, `T ≥ 5/7` and `ℓ = log (q (T + 2) / (2π)) > 1.567`, the error of Theorem 1.1 plus
the offset `1/4` is at most `0.298 log (qT) + 4.358`. Proved. -/
lemma s1_cor_arith {x T : ℝ} (hx : 2 ≤ x) (hT : 5 / 7 ≤ T)
    (hℓ : 1.567 < Real.log (x * (T + 2) / (2 * Real.pi))) :
    0.22737 * Real.log (x * (T + 2) / (2 * Real.pi)) +
        2 * Real.log (1 + Real.log (x * (T + 2) / (2 * Real.pi))) - 0.5 + 1 / 4 ≤
      0.298 * Real.log (x * T) + 4.358 := by
  set ℓ := Real.log (x * (T + 2) / (2 * Real.pi)) with hℓdef
  have hpi := Real.pi_pos
  have hpos : 0 < x * (T + 2) / (2 * Real.pi) := by
    apply div_pos _ (by positivity)
    exact mul_pos (by linarith) (by linarith)
  have hc0 : 0 < 10 * Real.pi / 19 := by positivity
  -- log (qT) ≥ ℓ + log (10π/19), because q (T+2)/(2π) · 10π/19 = 5 q (T+2)/19 ≤ qT.
  have hLl : ℓ + Real.log (10 * Real.pi / 19) ≤ Real.log (x * T) := by
    rw [hℓdef, ← Real.log_mul hpos.ne' hc0.ne']
    apply Real.log_le_log (mul_pos hpos hc0)
    have e : x * (T + 2) / (2 * Real.pi) * (10 * Real.pi / 19) = 5 * x * (T + 2) / 19 := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    rw [e, div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ x)]
  -- log (1 + ℓ) ≤ log a + (1 + ℓ)/a - 1 with a = 28.3168.
  have h1l : 0 < 1 + ℓ := by linarith
  have htan : Real.log (1 + ℓ) ≤ Real.log 28.3168 + (1 + ℓ) / 28.3168 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + ℓ) / 28.3168 by positivity)
    rw [Real.log_div h1l.ne' (by norm_num)] at h
    linarith
  have hdiv : (1 + ℓ) / 28.3168 ≤ 0.0353148 * (1 + ℓ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have ha := s1_log_a_le
  have hc := s1_log_c_ge
  linarith

/-- For `q ≥ 2`, `T ≥ 5/7` and `ℓ = log (q (T + 2) / (2π)) ≤ 1.567`, the Bennett main term
`T/π log (qT/(2πe))` is at most `0.298 log (qT) + 4.358` in absolute value: there `T/π ≤ 7.39`
and `log (qT/(2πe)) ≤ ℓ - 1 ≤ 0.567`, and from below `log y ≥ 1 - 1/y` gives at least `-e`.
Proved. -/
lemma s1_small_main {x T : ℝ} (hx : 2 ≤ x) (hT : 5 / 7 ≤ T)
    (hℓ : Real.log (x * (T + 2) / (2 * Real.pi)) ≤ 1.567) :
    |T / Real.pi * Real.log (x * T / (2 * Real.pi * Real.exp 1))| ≤
      0.298 * Real.log (x * T) + 4.358 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have he0 := Real.exp_pos 1
  have he1 := Real.exp_one_lt_d9
  have hT0 : 0 < T := by linarith
  have hxT : 0 < x * T := by positivity
  have hL0 : 0 ≤ Real.log (x * T) := Real.log_nonneg (by nlinarith)
  have hpos : 0 < x * (T + 2) / (2 * Real.pi) := by
    apply div_pos _ (by positivity)
    exact mul_pos (by linarith) (by linarith)
  -- upper bound on log (qT / (2πe))
  have hlam : Real.log (x * T / (2 * Real.pi * Real.exp 1)) ≤ 0.567 := by
    rw [div_mul_eq_div_div, Real.log_div (by positivity) he0.ne', Real.log_exp]
    have : Real.log (x * T / (2 * Real.pi)) ≤ Real.log (x * (T + 2) / (2 * Real.pi)) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  -- T/π ≤ 7.39
  have hexp : x * (T + 2) / (2 * Real.pi) ≤ Real.exp 1 ^ 2 := by
    have h := (Real.log_le_iff_le_exp hpos).mp hℓ
    refine h.trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  have he2 : Real.exp 1 ^ 2 ≤ 7.39 := by
    have := mul_lt_mul'' he1 he1 he0.le he0.le
    nlinarith
  have hTpi : T / Real.pi ≤ 7.39 := by
    rw [div_le_iff₀ hpi]
    rw [div_le_iff₀ (by positivity)] at hexp
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0 : ℝ) ≤ T + 2),
      mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ 2 * Real.pi)]
  have hTpi0 : 0 ≤ T / Real.pi := by positivity
  have hup : T / Real.pi * Real.log (x * T / (2 * Real.pi * Real.exp 1)) ≤ 4.358 := by
    have := mul_le_mul_of_nonneg_left hlam hTpi0
    nlinarith
  -- lower bound: log y ≥ 1 - y⁻¹
  have hy : 0 < x * T / (2 * Real.pi * Real.exp 1) := by positivity
  have hlow1 := Real.one_sub_inv_le_log_of_pos hy
  have hinv : T / Real.pi * (x * T / (2 * Real.pi * Real.exp 1))⁻¹ = 2 * Real.exp 1 / x := by
    rw [inv_div, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hex : 2 * Real.exp 1 / x ≤ Real.exp 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlo : -4.358 ≤ T / Real.pi * Real.log (x * T / (2 * Real.pi * Real.exp 1)) := by
    have := mul_le_mul_of_nonneg_left hlow1 hTpi0
    rw [mul_sub, mul_one, hinv] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Bennett, Martin, O'Bryant, Rechnitzer 2021, Corollary 1.2, second member, PROVED from the LEAF
`ZeroCount1623.bennett_two_sided_zero_count`, their Theorem 1.1 in native form. The same type as
the LEAF `BookZeroHonest1123.bmor_two_sided`, see the `rfl` check below. CONDITIONAL ON
`bennett_two_sided_zero_count`. -/
theorem bmor_two_sided_of (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) {T : ℝ}
    (hT : 5 / 7 ≤ T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
      T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        0.298 * Real.log ((q : ℝ) * T) + 4.358 := by
  have hB := ZeroCount1623.bennett_two_sided_zero_count χ hχ hq hT
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hℓ : Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) ≤ 1.567
  · rw [hB.1 hℓ, zero_sub, abs_neg]
    exact s1_small_main hq2 hT hℓ
  · replace hℓ := not_le.mp hℓ
    have h := abs_le.mp (hB.2 hℓ)
    have hχ1 := abs_le.mp ((Complex.abs_re_le_norm (χ (-1))).trans (χ.norm_le_one (-1)))
    have harith := s1_cor_arith hq2 hT hℓ
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hχ1.1, hχ1.2]

example : type_of% @bmor_two_sided_of = type_of% @BookZeroHonest1123.bmor_two_sided := rfl

/-- ASSEMBLY. The statement of `book_395_pair_F3476`, copied character for character, PROVED from
`bmor_two_sided_of`, hence CONDITIONAL ON the LEAF `ZeroCount1623.bennett_two_sided_zero_count`
only. The pair count is the two sided count with half weight at height plus or minus `T`; the
upper side is the closed count at `T`, the lower side the open count, which equals the closed
count just below `T`, and the left limit. At `T = 5/7` the lower side is direct. -/
theorem book_395_pair_F3476_of (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤
      0.298 * Real.log ((q : ℝ) * T) + 4.358 := by
  have hT0 : 0 < T := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [BookZeroHonest1123.pair_weight_sum χ hT0, BookZeroHonest1123.two_bookMain]
  set F := (stripZeros_finite χ T).toFinset with hF
  set S := ∑ ρ ∈ F, (if |ρ.im| = T then (1 / 2 : ℝ) else 1) * (mult χ ρ : ℝ) with hS
  set N := ∑ ρ ∈ F, (mult χ ρ : ℝ) with hN
  set M := ∑ ρ ∈ F.filter (fun ρ => |ρ.im| < T), (mult χ ρ : ℝ) with hM
  have hSN : S ≤ N := by
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs <;> linarith
  have hMS : M ≤ S := by
    rw [hM, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
    · linarith
  have hup := (abs_le.mp (bmor_two_sided_of χ hχ hq hT)).2
  have hlow : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) -
      (0.298 * Real.log ((q : ℝ) * T) + 4.358) ≤ M := by
    rcases hT.eq_or_lt with h57 | h57
    · -- T = 5/7: the main term is at most 0.298 log (qT), and M ≥ 0.
      have hM0 : 0 ≤ M := Finset.sum_nonneg (fun ρ _ => Nat.cast_nonneg _)
      have hpi3 := Real.pi_gt_three
      have hxT : 1 ≤ (q : ℝ) * T := by rw [← h57]; nlinarith
      have hL0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hxT
      have hlamL : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((q : ℝ) * T) := by
        apply Real.log_le_log (by positivity)
        apply div_le_self (by positivity)
        have he := Real.add_one_le_exp (1 : ℝ)
        nlinarith
      have hTpi0 : 0 ≤ T / Real.pi := by positivity
      have hTpi : T / Real.pi ≤ 0.298 := by
        rw [div_le_iff₀ Real.pi_pos, ← h57]
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left hlamL hTpi0
      have h2 := mul_le_mul_of_nonneg_right hTpi hL0
      linarith
    · obtain ⟨ε, hε, hgap⟩ := BookZeroHonest1123.left_gap χ T
      set g : ℝ → ℝ := fun t ↦
        t / Real.pi * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) -
          (0.298 * Real.log ((q : ℝ) * t) + 4.358) with hg
      have hev : ∀ᶠ t in 𝓝[<] T, g t ≤ M := by
        have hlt : max (T - ε) (5 / 7) < T := max_lt (by linarith) h57
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        have h57' : (5 / 7 : ℝ) ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht.1).le
        have hTe : T - ε < t := lt_of_le_of_lt (le_max_left _ _) ht.1
        have he := hgap t hTe ht.2
        have hb := (abs_le.mp (bmor_two_sided_of χ hχ hq h57')).1
        rw [he] at hb
        simp only [hg]
        linarith
      have hcont : ContinuousAt g T :=
        (BookZeroHonest1123.continuousAt_main2 hq0 hT0).sub
          ((continuousAt_const.mul (BookZeroHonest1123.continuousAt_logqT hq0 hT0)).add
            continuousAt_const)
      have hlim : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hle : g T ≤ M := le_of_tendsto hlim hev
      simpa only [hg] using hle
  rw [abs_le]
  constructor <;> linarith

example : type_of% @book_395_pair_F3476_of = type_of% @book_395_pair_F3476 := rfl

end LeanLab.HelfgottMajor.BookZeroSplit1122

#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.s1_log_a_le
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.s1_log_c_ge
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.s1_cor_arith
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.s1_small_main
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.bmor_two_sided_of
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.book_395_pair_F3476_of
