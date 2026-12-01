import LeanLab.HelfgottMajor.BookZeroHonest1123
import Mathlib

/-!
# The halving of footnote 5 against Trudgian's printed Table 1, ROUTE BURST S16, unit onesided

Sources, each checked on the rendered page:
* Helfgott, The ternary Goldbach problem, book draft Part I of 2019-12-15, section 3.7.3.3,
  page 86, display 3.95 and footnote 5: `N(T, χ) = T/(2π) log (qT/(2πe)) + O*(0.15 log qT + 3.389)`
  for `χ` primitive and non-trivial and `T ≥ 1`, taken from Trudgian's bound on
  `N(T, χ) + N(T, conj χ)` by halving, with the `η = 0.20` row of his Table 1.
* Trudgian, Math. Comp. 84, 2015, 1439 to 1450, Theorem 1 and Table 1, journal pages 1439 and
  1440: for `T ≥ 1` and `χ` primitive nonprincipal modulo `k`,
  `|N(T, χ) - T/π log (kT/(2πe))| ≤ C1 log kT + C2`, where `N(T, χ)` counts the zeros with
  `0 < β < 1` and `|γ| ≤ T`. The journal table prints, in the column `T ≥ 1`, the rows
  `η = 0.20 : 0.298, 6.828` and `η = 0.25 : 0.315, 6.455`, and in the column `T ≥ 10` the value
  `C2 = 6.419` at `η = 0.20`.

What this file settles.
* `trudgian_thm1_table1`: Theorem 1 as the journal prints it, the TWO SIDED count, for the three
  table entries used here. No LEAF: it is PROVED from the corrected count of Bennett et al.,
  Corollary 1.2, the LEAF `BookZeroHonest1123.bmor_two_sided`, which is below every entry.
* `pair_core`, `pair_of_two_sided`, `pair_of_two_sided_at`, PROVED: any two sided bound with a
  continuous error passes to the book pair count with half weights at height plus or minus `T`.
* `real_case_trudgian`, PROVED from it: display 3.95 for REAL `χ`, where the halving of
  footnote 5 is exact, in the range `log qT ≤ 21.5`, or `T > 1` and `log qT ≥ 25`, or `T > 10`.
* `trudgian_table_gap`, PROVED: for `21.54 ≤ log qT ≤ 24.99` half of EVERY row of the journal
  column `T ≥ 1` is strictly above `0.15 log qT + 3.389`. So on that window with `T < 10`, that is
  `q` above `2 * 10^8`, display 3.95 with the book constants is not a consequence of the journal
  table even for real `χ`; the largest shortfall is about `0.003`. The book constant `3.389` is
  half of the `6.778` of arXiv 1206.1844v1, not of the journal `6.828`. The full real case is
  already PROVED on main as `BookZeroHonest1123.real_case` from Bennett et al. Corollary 1.2.
* `one_sided_of_pair_asym`, `asym_of_book_395`, `one_sided_upper_of_pair`, PROVED bookkeeping, no
  paper step: footnote 5 for a COMPLEX `χ` is, beyond the pair bound, a bound on the asymmetry
  `N(T, χ) - N(T, conj χ)` of the one sided counts, which by book display 3.93 is
  `S(T, χ) + S(-T, χ) - 2 S(0, χ)`. Trudgian's section 2 bounds only the sum, see the note. A two
  sided count alone gives one side only with a whole main term lost. The complex case stays the existing LEAF
  `BookZeroHonest1123.book_395_complex`; no new LEAF is added for it.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16OneSided
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor
open Set Filter Topology

variable {q : ℕ} [NeZero q]

/-- Trudgian, Math. Comp. 84, 2015, Theorem 1 with Table 1, journal pages 1439 and 1440, as
printed, for three table entries: column `T ≥ 1` rows `η = 0.20` and `η = 0.25`; column `T ≥ 10`
row `η = 0.20`. COUNT TAKEN: his TWO SIDED count, zeros of `L(s, χ)` with `0 < β < 1` and
`|γ| ≤ T`, full weight at height plus or minus `T`, with multiplicity, the sum over `stripZeros`.
Hypotheses: `T ≥ 1`, `χ` primitive nonprincipal modulo `k`. Bennett, Martin, O'Bryant, Rechnitzer
2021, page 1456, report a gap in Trudgian's proof and say that their Corollary 1.2 improves on all
of his pairs. So the statement is PROVED here from that corollary, the LEAF
`BookZeroHonest1123.bmor_two_sided`: `0.298 log qT + 4.358` is below each entry.
CONDITIONAL ON `bmor_two_sided`. -/
theorem trudgian_thm1_table1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
        T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
          0.298 * Real.log ((q : ℝ) * T) + 6.828 ∧
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
        T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
          0.315 * Real.log ((q : ℝ) * T) + 6.455 ∧
    (10 ≤ T →
      |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
        T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
          0.298 * Real.log ((q : ℝ) * T) + 6.419) := by
  have hq : 1 < q := by
    have h0 := NeZero.pos q
    by_contra h
    obtain rfl : q = 1 := by omega
    exact hne (DirichletCharacter.level_one χ)
  have h := BookZeroHonest1123.bmor_two_sided χ hχ hq (by linarith : (5 / 7 : ℝ) ≤ T)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hL : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  exact ⟨h.trans (by linarith), h.trans (by linarith), fun _ => h.trans (by linarith)⟩

/-! ### From a two sided count to the book pair count. Proved, no input. -/

/-- The book pair count, half weight at height plus or minus `T`, lies between the open two sided
count and the closed two sided count. So an upper bound for the closed count and a lower bound
for the open count bound the pair count. Book section 3.7.3.3, the convention of `N(T, χ)`. -/
theorem pair_core (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 0 < T) {E : ℝ}
    (hup : (∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
      T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ E)
    (hlow : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) - E ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => |ρ.im| < T), (mult χ ρ : ℝ)) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤ E := by
  rw [BookZeroHonest1123.pair_weight_sum χ hT, BookZeroHonest1123.two_bookMain]
  have hSN : (∑ ρ ∈ (stripZeros_finite χ T).toFinset,
      (if |ρ.im| = T then (1 / 2 : ℝ) else 1) * (mult χ ρ : ℝ)) ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ) := by
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs <;> linarith
  have hMS : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => |ρ.im| < T),
      (mult χ ρ : ℝ)) ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset,
        (if |ρ.im| = T then (1 / 2 : ℝ) else 1) * (mult χ ρ : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro ρ _
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
    · linarith
  rw [abs_le]
  constructor <;> linarith

/-- A two sided count valid on `t ≥ T0`, with an error `E` continuous at `T`, gives the same error
for the book pair count at every `T > T0`: the upper side is the count at `T`, the lower side the
count just below `T` and the left limit. This is the passage from Trudgian's closed count to the
half weight convention of the book. -/
theorem pair_of_two_sided (χ : DirichletCharacter ℂ q) {T0 T : ℝ} (hT0 : 0 < T0) (hT : T0 < T)
    (E : ℝ → ℝ) (hE : ContinuousAt E T)
    (h : ∀ t, T0 ≤ t → |(∑ ρ ∈ (stripZeros_finite χ t).toFinset, (mult χ ρ : ℝ)) -
      t / Real.pi * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1))| ≤ E t) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤ E T := by
  have hTpos : 0 < T := hT0.trans hT
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  refine pair_core χ hTpos (abs_le.mp (h T hT.le)).2 ?_
  obtain ⟨ε, hε, hgap⟩ := BookZeroHonest1123.left_gap χ T
  set g : ℝ → ℝ := fun t ↦
    t / Real.pi * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) - E t with hg
  have hev : ∀ᶠ t in 𝓝[<] T, g t ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => |ρ.im| < T), (mult χ ρ : ℝ) := by
    have hlt : max (T - ε) T0 < T := max_lt (by linarith) hT
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    have h0 : T0 ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht.1).le
    have hTe : T - ε < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have he := hgap t hTe ht.2
    have hb := (abs_le.mp (h t h0)).1
    rw [he] at hb
    simp only [hg]
    linarith
  have hcont : ContinuousAt g T := (BookZeroHonest1123.continuousAt_main2 hq0 hTpos).sub hE
  have hlim : Tendsto g (𝓝[<] T) (𝓝 (g T)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto hlim hev
  simpa only [hg] using hle

/-- The end height `T = T0` of the range of a two sided count: no left limit is available, and
the pair bound holds when the main term at `T` is itself at most the error. -/
theorem pair_of_two_sided_at (χ : DirichletCharacter ℂ q) {T E : ℝ} (hT : 0 < T)
    (h : |(∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) -
      T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤ E)
    (hend : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ E) :
    |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤ E := by
  refine pair_core χ hT (abs_le.mp h).2 ?_
  have hM : (0 : ℝ) ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => |ρ.im| < T), (mult χ ρ : ℝ) :=
    Finset.sum_nonneg (fun ρ _ => Nat.cast_nonneg _)
  linarith

lemma continuousAt_err (hq0 : (q : ℝ) ≠ 0) {T : ℝ} (hT : 0 < T) (c1 c2 : ℝ) :
    ContinuousAt (fun t ↦ c1 * Real.log ((q : ℝ) * t) + c2) T :=
  (continuousAt_const.mul (BookZeroHonest1123.continuousAt_logqT hq0 hT)).add continuousAt_const

/-! ### The real character case of display 3.95 from Trudgian's journal table -/

/-- Display 3.95 for REAL `χ`, from the `η = 0.20` entry `0.298, 6.828` of Trudgian's Table 1,
for `T > 1` and `log qT ≥ 25`: half of `0.298 L + 6.828` is at most `0.15 L + 3.389` exactly
when `L ≥ 25`. CONDITIONAL ON `bmor_two_sided` through `trudgian_thm1_table1`. -/
theorem real_case_trudgian_high (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hr : χ⁻¹ = χ) (hne : χ ≠ 1) {T : ℝ} (hT : 1 < T) (hL : 25 ≤ Real.log ((q : ℝ) * T)) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h := pair_of_two_sided χ one_pos hT (fun t ↦ 0.298 * Real.log ((q : ℝ) * t) + 6.828)
    (continuousAt_err hq0 (by linarith) _ _) (fun t ht => (trudgian_thm1_table1 χ hχ hne ht).1)
  beta_reduce at h
  rw [hr] at h
  unfold bookError
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Display 3.95 for REAL `χ`, from the `η = 0.25` entry `0.315, 6.455` of Trudgian's Table 1,
for `T ≥ 1` and `log qT ≤ 21.5`: half of `0.315 L + 6.455` is at most `0.15 L + 3.389` exactly
when `L ≤ 21.53`. At `T = 1` the main term is below the error. CONDITIONAL ON
`trudgian_thm1_table1`. -/
theorem real_case_trudgian_low (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hr : χ⁻¹ = χ) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) (hL : Real.log ((q : ℝ) * T) ≤ 21.5) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h : |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤
      0.315 * Real.log ((q : ℝ) * T) + 6.455 := by
    rcases hT.eq_or_lt with h1 | h1
    · subst h1
      refine pair_of_two_sided_at χ one_pos (trudgian_thm1_table1 χ hχ hne le_rfl).2.1 ?_
      have hpi := Real.pi_gt_three
      have hL0 : 0 ≤ Real.log ((q : ℝ) * 1) := Real.log_nonneg (by linarith)
      have hlam : Real.log ((q : ℝ) * 1 / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((q : ℝ) * 1) := by
        have hqpos : (0 : ℝ) < q := by linarith
        apply Real.log_le_log (div_pos (mul_pos hqpos one_pos) (by positivity))
        apply div_le_self (mul_pos hqpos one_pos).le
        have he := Real.add_one_le_exp (1 : ℝ)
        nlinarith
      have hpi0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
      have hpi1 : (1 : ℝ) / Real.pi ≤ 1 / 3 := by
        rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
        linarith
      have h2 := mul_le_mul_of_nonneg_left hlam hpi0
      have h3 := mul_le_mul_of_nonneg_right hpi1 hL0
      linarith
    · exact pair_of_two_sided χ one_pos h1
        (fun t ↦ 0.315 * Real.log ((q : ℝ) * t) + 6.455)
        (continuousAt_err hq0 (by linarith) _ _)
        (fun t ht => (trudgian_thm1_table1 χ hχ hne ht).2.1)
  rw [hr] at h
  unfold bookError
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Display 3.95 for REAL `χ` and `T > 10`, from the entry `C2 = 6.419` of the column `T ≥ 10` of
Trudgian's Table 1 at `η = 0.20`: half of `0.298 L + 6.419` is always at most `0.15 L + 3.389`.
CONDITIONAL ON `bmor_two_sided` through `trudgian_thm1_table1`. -/
theorem real_case_trudgian_T10 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hr : χ⁻¹ = χ) (hne : χ ≠ 1) {T : ℝ} (hT : 10 < T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h := pair_of_two_sided χ (by norm_num : (0 : ℝ) < 10) hT
    (fun t ↦ 0.298 * Real.log ((q : ℝ) * t) + 6.419)
    (continuousAt_err hq0 (by linarith) _ _)
    (fun t ht => (trudgian_thm1_table1 χ hχ hne (by linarith)).2.2 ht)
  beta_reduce at h
  rw [hr] at h
  have hL0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  unfold bookError
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Display 3.95 of the book for REAL primitive non-trivial `χ`, PROVED from Trudgian's Theorem 1
with the journal Table 1, on the range the journal constants reach: `log qT ≤ 21.5`, or `T > 1`
and `log qT ≥ 25`, or `T > 10`. This is the statement of `BookZeroSplit1122.book_395_nontrivial`
with the two added hypotheses `χ⁻¹ = χ` and the range. CONDITIONAL ON `bmor_two_sided` through `trudgian_thm1_table1`. -/
theorem real_case_trudgian (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hr : χ⁻¹ = χ) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T)
    (hrange : Real.log ((q : ℝ) * T) ≤ 21.5 ∨ (1 < T ∧ 25 ≤ Real.log ((q : ℝ) * T)) ∨ 10 < T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  rcases hrange with h | ⟨h1, h2⟩ | h
  · exact real_case_trudgian_low χ hχ hr hne hT h
  · exact real_case_trudgian_high χ hχ hr hne h1 h2
  · exact real_case_trudgian_T10 χ hχ hr hne h

/-- The window the journal table does not reach. For `21.54 ≤ L ≤ 24.99`, with `L = log qT`, half
of each of the ten rows `C1, C2` of the column `T ≥ 1` of Trudgian's Table 1, journal page 1440,
is strictly above the book error `0.15 L + 3.389` of display 3.95. Proved. -/
theorem trudgian_table_gap {L : ℝ} (h1 : 21.54 ≤ L) (h2 : L ≤ 24.99) :
    ∀ r ∈ ([(0.247, 9.359), (0.264, 8.049), (0.281, 7.323), (0.298, 6.828), (0.315, 6.455),
      (0.332, 6.156), (0.349, 5.907), (0.365, 5.694), (0.382, 5.506), (0.399, 5.338)] :
        List (ℝ × ℝ)), 0.15 * L + 3.389 < (r.1 * L + r.2) / 2 := by
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only <;> linarith

/-! ### The complex case: footnote 5 is an asymmetry bound. Bookkeeping, no paper step. -/

/-- The book count is nonnegative. -/
theorem bookCount_nonneg (χ : DirichletCharacter ℂ q) (T : ℝ) : 0 ≤ bookCount χ T := by
  unfold bookCount
  refine Finset.sum_nonneg fun ρ _ => mul_nonneg ?_ (Nat.cast_nonneg _)
  unfold halfWeight
  split_ifs <;> norm_num

/-- The one sided error is at most half the pair error plus half the asymmetry of the one sided
counts of `χ` and its inverse. For real `χ` the asymmetry is zero and this is the halving of
footnote 5. For complex `χ` Trudgian's section 2 bounds only the sum, so the asymmetry is the
exact content footnote 5 adds. Bookkeeping around footnote 5, not a step of the book. Proved. -/
theorem one_sided_of_pair_asym (χ : DirichletCharacter ℂ q) {T P A : ℝ}
    (hpair : |bookCount χ T + bookCount χ⁻¹ T - 2 * bookMain q T| ≤ P)
    (hasym : |bookCount χ T - bookCount χ⁻¹ T| ≤ A) :
    |bookCount χ T - bookMain q T| ≤ (P + A) / 2 := by
  rw [abs_le] at hpair hasym ⊢
  constructor <;> linarith [hpair.1, hpair.2, hasym.1, hasym.2]

/-- What a two sided count alone gives for one side, any primitive `χ` modulo `q > 1`, real or
complex: the count of `χ⁻¹` is nonnegative, so the one sided count is at most the pair count,
twice the main term plus the full two sided error. A whole main term is lost against display
3.95. CONDITIONAL ON `BookZeroHonest1123.bmor_two_sided`. -/
theorem one_sided_upper_of_pair (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q)
    {T : ℝ} (hT : 1 ≤ T) :
    bookCount χ T ≤ 2 * bookMain q T + (0.298 * Real.log ((q : ℝ) * T) + 4.358) := by
  have h := (abs_le.mp (BookZeroHonest1123.pair_bmor χ hχ hq hT)).2
  have h0 := bookCount_nonneg χ⁻¹ T
  linarith

/-- Conversely display 3.95 for `χ` and for its inverse bounds the asymmetry by twice the book
error. So for complex `χ` footnote 5 contains an asymmetry bound `0.3 log qT + 6.778`, which no
two sided count gives. Proved, no input. -/
theorem asym_of_book_395 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (h1 : |bookCount χ T - bookMain q T| ≤ bookError q T)
    (h2 : |bookCount χ⁻¹ T - bookMain q T| ≤ bookError q T) :
    |bookCount χ T - bookCount χ⁻¹ T| ≤ 2 * bookError q T := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end LeanLab.HelfgottMajor.S16OneSided

#print axioms LeanLab.HelfgottMajor.S16OneSided.trudgian_thm1_table1
#print axioms LeanLab.HelfgottMajor.S16OneSided.pair_core
#print axioms LeanLab.HelfgottMajor.S16OneSided.pair_of_two_sided
#print axioms LeanLab.HelfgottMajor.S16OneSided.pair_of_two_sided_at
#print axioms LeanLab.HelfgottMajor.S16OneSided.real_case_trudgian_high
#print axioms LeanLab.HelfgottMajor.S16OneSided.real_case_trudgian_low
#print axioms LeanLab.HelfgottMajor.S16OneSided.real_case_trudgian_T10
#print axioms LeanLab.HelfgottMajor.S16OneSided.real_case_trudgian
#print axioms LeanLab.HelfgottMajor.S16OneSided.trudgian_table_gap
#print axioms LeanLab.HelfgottMajor.S16OneSided.bookCount_nonneg
#print axioms LeanLab.HelfgottMajor.S16OneSided.one_sided_of_pair_asym
#print axioms LeanLab.HelfgottMajor.S16OneSided.one_sided_upper_of_pair
#print axioms LeanLab.HelfgottMajor.S16OneSided.asym_of_book_395
