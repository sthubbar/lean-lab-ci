/-
Split of the sealed OPEN leaf `LEAF_siegel_walfisz_prefix` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval`.  The statement
is kept verbatim in `LEAF_siegel_walfisz_prefix_split`, proved from the four
leaves below with no sorry of its own.  The leaves separate the counting
estimate with reciprocal-logarithm sum main term for modulus one, the same
estimate for moduli at least two, the uniform comparison of that sum with the
logarithmic integral, and the eventual dominance of the window envelope over
the constant four.  No existing declaration is changed and no new definition
is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, the counting estimate with reciprocal-logarithm sum main
term in the modulus-one case.  For positive A, B and 0 < ε ≤ 5/6 there are
C₁ > 0 and X₁ such that whenever q = 1 and 1 ≤ (log X)^B, for every reduced
residue b modulo 1 and every real w in the window [X - windowY X ε, X], the
number of primes p < w in the class b modulo 1 differs from the sum of
1/log n over n < ⌈w⌉ by at most C₁ times windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_count_sum_sw_q_one
    (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), q = 1 → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 2, the counting estimate with reciprocal-logarithm sum main
term for moduli at least two.  For positive A, B and 0 < ε ≤ 5/6 there are
C₂ > 0 and X₂ such that for every modulus q ≥ 2 with q ≤ (log X)^B, every
reduced residue b modulo q and every real w in the window
[X - windowY X ε, X], the number of primes p < w in the class b modulo q
differs from (1/φ(q)) times the sum of 1/log n over n < ⌈w⌉ by at most
C₂ times windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_count_sum_sw_q_ge_two
    (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- LEAF: Step 3, uniform comparison of the reciprocal-logarithm sum with the
logarithmic integral.  For every real endpoint w, the sum of 1/log n over
n < ⌈w⌉ and the integral of 1/log t from 2 to w differ in absolute value by
at most four, including the small-endpoint and Lean division cases. -/
theorem LEAF_prefix_log_sum_li_uniform (w : ℝ) :
    |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4 := by
  classical
  by_cases hw : w ≤ 2
  · have hN : ⌈w⌉₊ ≤ 2 := Nat.ceil_le.mpr hw
    have hsum : (∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn2 : n < 2 := lt_of_lt_of_le (Finset.mem_range.mp hn) hN
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have hint : (∫ t in Set.Ioc 2 w, 1 / Real.log t) = 0 := by
      rw [Set.Ioc_eq_empty_of_le hw]
      simp
    rw [hsum, hint]
    norm_num
  · have hw2 : 2 < w := lt_of_not_ge hw
    let g : ℝ → ℝ := fun t => 1 / Real.log t
    let N : ℕ := ⌈w⌉₊
    change |(∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4
    have hN3 : 3 ≤ N := by
      have h : 2 < N := by
        dsimp [N]
        exact Nat.lt_ceil.mpr hw2
      omega
    have hNceil : ((N - 1 : ℕ) : ℝ) < w ∧ w ≤ (N : ℝ) := by
      have h := (Nat.ceil_eq_iff (a := w) (n := ⌈w⌉₊) (by omega)).mp rfl
      simpa [N] using h
    set b : ℝ := ((N - 1 : ℕ) : ℝ) with hbdef
    have hb2 : 2 ≤ b := by
      dsimp [b]
      exact_mod_cast (by omega : 2 ≤ N - 1)
    have hbw : b ≤ w := le_of_lt hNceil.1
    have hwN : w ≤ (N : ℝ) := hNceil.2
    have hbN : b + 1 = (N : ℝ) := by
      dsimp [b]
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N))
    have hanti : AntitoneOn g (Set.Icc 2 w) := by
      intro x hx y hy hxy
      simp only [Set.mem_Icc] at hx hy
      have hx0 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      have hxy' : Real.log x ≤ Real.log y := Real.log_le_log (by linarith [hx.1]) hxy
      exact one_div_le_one_div_of_le hx0 hxy'
    have hcont : ContinuousOn g (Set.Icc 2 w) := by
      have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 w) :=
        Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [ht.1])
      exact continuousOn_const.div hlogc (fun t ht => (Real.log_pos (by linarith [ht.1])).ne')
    have hanti2b : AntitoneOn g (Set.Icc (2:ℝ) b) :=
      hanti.mono (Set.Icc_subset_Icc le_rfl hbw)
    have hcont2b : ContinuousOn g (Set.Icc 2 b) :=
      hcont.mono (Set.Icc_subset_Icc le_rfl hbw)
    have hcontbw : ContinuousOn g (Set.Icc b w) :=
      hcont.mono (Set.Icc_subset_Icc hb2 le_rfl)
    have hint2b : IntervalIntegrable g volume 2 b :=
      ContinuousOn.intervalIntegrable_of_Icc hb2 hcont2b
    have hintbw : IntervalIntegrable g volume b w :=
      ContinuousOn.intervalIntegrable_of_Icc hbw hcontbw
    have hIsplit : (∫ t in Set.Ioc 2 w, 1 / Real.log t) =
        (∫ t in (2:ℝ)..b, g t) + ∫ t in b..w, g t := by
      change (∫ t in Set.Ioc 2 w, g t) = _
      rw [← intervalIntegral.integral_of_le (le_of_lt hw2)]
      exact (intervalIntegral.integral_add_adjacent_intervals hint2b hintbw).symm
    have hf00 : (∑ n ∈ (Finset.Ico 0 2 : Finset ℕ), 1 / Real.log (n : ℝ)) = 0 := by
      have : (Finset.Ico 0 2 : Finset ℕ) = ({0, 1} : Finset ℕ) := by decide
      rw [this]
      simp
    have hSrange : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) =
        ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := by
      have hsplit := Finset.sum_Ico_consecutive
        (fun n : ℕ => 1 / Real.log (n : ℝ)) (by omega : 0 ≤ 2) (by omega : 2 ≤ N)
      calc (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ))
          = ∑ n ∈ Finset.Ico 0 N, 1 / Real.log (n : ℝ) := by rw [Nat.Ico_zero_eq_range]
        _ = (∑ n ∈ (Finset.Ico 0 2 : Finset ℕ), 1 / Real.log (n : ℝ)) +
              ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := hsplit.symm
        _ = ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := by rw [hf00, zero_add]
    have hSsplit : (∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ)) =
        (∑ n ∈ Finset.Ico 2 (N - 1), 1 / Real.log (n : ℝ)) +
          1 / Real.log ((N - 1 : ℕ) : ℝ) := by
      have hs := Finset.sum_Ico_succ_top (a := 2) (b := N - 1) (by omega : 2 ≤ N - 1)
        (fun n : ℕ => 1 / Real.log (n : ℝ))
      rwa [show N - 1 + 1 = N by omega] at hs
    have htail_le : (∫ t in b..w, g t) ≤ 1 / Real.log ((N - 1 : ℕ) : ℝ) := by
      have hmono : (∫ t in b..w, g t) ≤ ∫ t in b..w, (fun _ : ℝ => g b) t := by
        apply intervalIntegral.integral_mono_on hbw hintbw intervalIntegrable_const
        intro t ht
        have ht2 : 2 ≤ t := le_trans hb2 ht.1
        exact hanti ⟨hb2, hbw⟩ ⟨ht2, ht.2⟩ ht.1
      have hconst : (∫ t in b..w, (fun _ : ℝ => g b) t) = (w - b) * g b := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      have hgb_nonneg : 0 ≤ g b :=
        div_nonneg zero_le_one (Real.log_pos (by linarith [hb2])).le
      calc (∫ t in b..w, g t) ≤ (w - b) * g b := by rw [← hconst]; exact hmono
        _ ≤ 1 * g b := by
          apply mul_le_mul_of_nonneg_right _ hgb_nonneg
          linarith [hwN, hbN]
        _ = 1 / Real.log ((N - 1 : ℕ) : ℝ) := by
          simp [g, b]
    have hint_le_sum : (∫ t in (2:ℝ)..b, g t) ≤
        ∑ n ∈ Finset.Ico 2 (N - 1), 1 / Real.log (n : ℝ) := by
      have h := AntitoneOn.integral_le_sum_Ico (a := 2) (b := N - 1)
        (by omega : 2 ≤ N - 1) (f := g) hanti2b
      simpa [b, g] using h
    have hI_le_S : (∫ t in Set.Ioc 2 w, 1 / Real.log t) ≤
        ∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ) := by
      rw [hIsplit, hSrange, hSsplit]
      exact add_le_add hint_le_sum htail_le
    have hS_decomp : (∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ)) =
        (1 / Real.log 2) + ∑ i ∈ Finset.Ico 2 (N - 1), 1 / Real.log (((i + 1 : ℕ) : ℝ)) := by
      have hins : Finset.Ico 2 N = insert 2 (Finset.Ico 3 N) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun (x : ℕ) (_ : x ∈ Finset.Ico 3 N) => x - 1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico] at hx ⊢
        omega
      · intro x hx y hy hxy
        simp only [Finset.mem_Ico] at hx hy
        omega
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        refine ⟨y + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        have : x - 1 + 1 = x := by omega
        rw [this]
    have hsum_le_int : (∑ i ∈ Finset.Ico 2 (N - 1), 1 / Real.log (((i + 1 : ℕ) : ℝ))) ≤
        ∫ t in (2:ℝ)..b, g t := by
      have h := AntitoneOn.sum_le_integral_Ico (a := 2) (b := N - 1)
        (by omega : 2 ≤ N - 1) (f := g) hanti2b
      simpa [b, g] using h
    have htail_nonneg : 0 ≤ ∫ t in b..w, g t := by
      apply intervalIntegral.integral_nonneg hbw
      intro t ht
      exact div_nonneg zero_le_one (Real.log_pos (by linarith [hb2, ht.1])).le
    have hS_le : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) ≤
        (1 / Real.log 2) + ∫ t in Set.Ioc 2 w, 1 / Real.log t := by
      rw [hSrange, hS_decomp, hIsplit]
      linarith [hsum_le_int, htail_nonneg]
    have hf2 : (1 / Real.log 2) ≤ 4 := by
      have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [div_le_iff₀ hlog2]
      linarith [Real.log_two_gt_d9]
    have h1 : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) -
        ∫ t in Set.Ioc 2 w, 1 / Real.log t ≤ 4 := by
      linarith [hS_le, hf2]
    have h2 : 0 ≤ (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) -
        ∫ t in Set.Ioc 2 w, 1 / Real.log t := by
      linarith [hI_le_S]
    exact abs_le.mpr ⟨by linarith [h2], by linarith [h1]⟩

/-- LEAF: Step 4, eventual dominance of the window envelope over the
constant four.  For positive A and ε there is a threshold X₃ above which
four is at most windowY X ε times (log X)^(-A). -/
theorem LEAF_prefix_log_sum_li_envelope (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₃ : ℝ, ∀ X : ℝ, X₃ ≤ X →
      (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
  have hθ : 0 < (7 / 12 + ε / 2 : ℝ) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop A hθ).bound (show (0:ℝ) < 1 / 5 by norm_num)
  have hev : ∀ᶠ X in Filter.atTop,
      ‖Real.log X ^ A‖ ≤ (1 / 5) * ‖X ^ (7 / 12 + ε / 2 : ℝ)‖ ∧ 1 ≤ X :=
    hlittle.and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max X1 (Real.exp 1), fun X hX => ?_⟩
  have hX1le : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hXexp : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hle, hXge1⟩ := hX1 X hX1le
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXexp
  have hlogpos : 0 < Real.log X := by
    have hlog1 : (1 : ℝ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 1) hXexp
      rwa [Real.log_exp] at this
    exact lt_of_lt_of_le zero_lt_one hlog1
  have hlog_nonneg : 0 ≤ Real.log X := hlogpos.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hle
  have hXθpos : 0 < X ^ (7 / 12 + ε / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hmul : (Real.log X) ^ A * (Real.log X) ^ (-A) = 1 := by
    rw [← Real.rpow_add hlogpos]
    have : A + -A = 0 := by ring
    rw [this, Real.rpow_zero]
  have h4A : (4 : ℝ) * (Real.log X) ^ A ≤ X ^ (7 / 12 + ε / 2 : ℝ) := by
    nlinarith [hle, hXθpos]
  calc (4 : ℝ) = 4 * ((Real.log X) ^ A * (Real.log X) ^ (-A)) := by rw [hmul, mul_one]
    _ = (4 * (Real.log X) ^ A) * (Real.log X) ^ (-A) := by ring
    _ ≤ X ^ (7 / 12 + ε / 2 : ℝ) * (Real.log X) ^ (-A) :=
        mul_le_mul_of_nonneg_right h4A (Real.rpow_nonneg hlog_nonneg _)
    _ = windowY X ε * (Real.log X) ^ (-A) := by rw [windowY]

private theorem split_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Exact sealed statement, assembled from the four leaves above with no
sorry of its own and without using the target theorem. -/
theorem LEAF_siegel_walfisz_prefix_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, X₁, hC₁, h1⟩ := LEAF_prefix_count_sum_sw_q_one A hA B hB ε hε hε'
  obtain ⟨C₂, X₂, hC₂, h2⟩ := LEAF_prefix_count_sum_sw_q_ge_two A hA B hB ε hε hε'
  obtain ⟨X₃, h3⟩ := LEAF_prefix_log_sum_li_envelope A hA ε hε
  refine ⟨C₁ + C₂ + 1, max (max (max X₁ X₂) X₃) 2, by positivity, ?_⟩
  intro X hX q hq hqB b hb w hwlo hwhi
  have hXge2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXa : max (max X₁ X₂) X₃ ≤ X := (le_max_left _ _).trans hX
  have hX3 : X₃ ≤ X := (le_max_right _ _).trans hXa
  have hXb : max X₁ X₂ ≤ X := (le_max_left _ _).trans hXa
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hXb
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hXb
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLpos : 0 < (Real.log X) ^ (-A) := Real.rpow_pos_of_pos hlogpos _
  have hqpos : 0 < q := by omega
  have hφpos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hqpos
  have hφge1_nat : 1 ≤ Nat.totient q := by omega
  have hφpos : 0 < (Nat.totient q : ℝ) := by exact_mod_cast hφpos_nat
  have hφge1 : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφge1_nat
  have hc_le : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφge1
  have hc_nonneg : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have hCS : |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
      ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
    by_cases hq1 : q = 1
    · have h := h1 X hX1 q hq1 hqB b hb w hwlo hwhi
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      apply mul_le_mul_of_nonneg_right _ hYpos.le
      linarith [hC₁, hC₂]
    · have hq2 : 2 ≤ q := by omega
      have h := h2 X hX2 q hq2 hqB b hb w hwlo hwhi
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      apply mul_le_mul_of_nonneg_right _ hYpos.le
      linarith [hC₁, hC₂]
  have hsum := LEAF_prefix_log_sum_li_uniform w
  have henv := h3 X hX3
  have hmain :
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ (C₁ + C₂ + 1) * windowY X ε * (Real.log X) ^ (-A) := by
    set P : ℝ := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) with hP
    set S : ℝ := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ) with hS
    set I : ℝ := ∫ t in Set.Ioc 2 w, 1 / Real.log t with hIdef
    have hsplit : P - (1 / (Nat.totient q : ℝ)) * I =
        (P - (1 / (Nat.totient q : ℝ)) * S)
          + (1 / (Nat.totient q : ℝ)) * (S - I) := by ring
    rw [hsplit]
    have hP' : |P - (1 / (Nat.totient q : ℝ)) * S|
        ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
      simpa [hP, hS] using hCS
    have hS' : |S - I| ≤ 4 := by simpa [hS, hIdef] using hsum
    calc
      |(P - (1 / (Nat.totient q : ℝ)) * S)
          + (1 / (Nat.totient q : ℝ)) * (S - I)|
          ≤ |P - (1 / (Nat.totient q : ℝ)) * S|
            + |(1 / (Nat.totient q : ℝ)) * (S - I)| := abs_add_le _ _
      _ = |P - (1 / (Nat.totient q : ℝ)) * S|
            + (1 / (Nat.totient q : ℝ)) * |S - I| := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
      _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) + 1 * 4 := by
          apply add_le_add hP'
          exact mul_le_mul hc_le hS' (abs_nonneg _) (by norm_num)
      _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A)
            + 1 * (windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add le_rfl (by simpa using henv)
      _ = (C₁ + C₂ + 1) * windowY X ε * (Real.log X) ^ (-A) := by ring
  exact hmain

end LeanLab.KumchevLiu2007.Task768e

