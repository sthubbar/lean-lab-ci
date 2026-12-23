/-
Split of the sealed OPEN leaf `LEAF_siegel_walfisz_subinterval` in
`LeanLab.KumchevLiu2007.DecompF10680`.  The statement is kept verbatim in
`LEAF_siegel_walfisz_subinterval_split`, proved from the four leaves below
with no sorry of its own.  The leaves separate the prefix Siegel-Walfisz
estimate with the integral main term, the elementary comparison between the
reciprocal-logarithm sum and that integral, and the two prefix difference
identities for the prime count and for the finite sum.  No existing
declaration is changed and no new definition is added.
-/
import LeanLab.KumchevLiu2007.DecompF10680

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, the prefix Siegel-Walfisz estimate with integral main term.
For positive A, B and 0 < ε ≤ 5/6 there are C₁ > 0 and X₁ such that for
every X ≥ X₁, every modulus 1 ≤ q ≤ (log X)^B, every reduced residue b
modulo q, and every real w in the window [X - windowY X ε, X], the number
of primes p < w in the class b mod q differs from (1/φ(q)) times the
integral of 1/log t from 2 to w by at most C₁ times windowY X ε times
(log X)^(-A). -/
theorem LEAF_siegel_walfisz_prefix (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- The conclusion of `LEAF_siegel_walfisz_prefix`, specialised to modulus one
and `w = X`, is the prime number theorem with error
`X ^ (7/12 + ε/2) * (log X) ^ (-A)`.  For `ε < 5/6` this exponent is below one,
so the leaf implies a zero-free half-plane for the Riemann zeta function. -/
theorem LEAF_siegel_walfisz_prefix_modulus_one_t11853 (A B ε : ℝ) (hB : 0 < B)
    (h : ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₁ * windowY X ε * (Real.log X) ^ (-A)) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < X} : ℝ) - ∫ t in Set.Ioc 2 X, 1 / Real.log t|
        ≤ C * X ^ (7 / 12 + ε / 2 : ℝ) * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, X₁, hC₁, h1⟩ := h
  refine ⟨C₁, max X₁ (Real.exp 1), hC₁, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hlog1 : (1 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at this
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log X ^ B := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hlog1 hB.le
  have hY : X - windowY X ε ≤ X := by
    have : 0 ≤ windowY X ε := Real.rpow_nonneg hXpos.le _
    linarith
  have key := h1 X hX1 1 le_rfl hq 0 (Nat.coprime_zero_left 1 |>.mpr rfl) X hY le_rfl
  have hset : {p : ℕ | p.Prime ∧ (p : ℝ) < X ∧ (p : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD ((1 : ℕ) : ℤ)]}
      = {p : ℕ | p.Prime ∧ (p : ℝ) < X} := by
    ext p
    simp [Int.modEq_one]
  rw [hset] at key
  simpa [windowY] using key

private theorem log_sum_li_uniform (w : ℝ) :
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

private theorem windowY_log_rpow_eventually (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X → (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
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

/-- LEAF: Step 2, elementary comparison of the reciprocal-logarithm sum
with the logarithmic integral.  For positive A, B and 0 < ε ≤ 5/6 there
are C₂ > 0 and X₂ such that for every X ≥ X₂ and every real w in the
window [X - windowY X ε, X], the sum of 1/log n over the natural numbers
n < ⌈w⌉ differs from the integral of 1/log t from 2 to w by at most C₂
times windowY X ε times (log X)^(-A). -/
theorem LEAF_log_sum_li_error (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
      |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
        - ∫ t in Set.Ioc 2 w, 1 / Real.log t|
        ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨X₂, hX₂⟩ := windowY_log_rpow_eventually A ε hA hε
  refine ⟨1, X₂, zero_lt_one, ?_⟩
  intro X hX w _ _
  calc |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
          - ∫ t in Set.Ioc 2 w, 1 / Real.log t|
      ≤ 4 := log_sum_li_uniform w
    _ ≤ windowY X ε * (Real.log X) ^ (-A) := hX₂ X hX
    _ = 1 * windowY X ε * (Real.log X) ^ (-A) := by ring

/-- LEAF: Step 3, prefix difference identity for the prime count.  For
reals u ≤ v, every modulus q and residue b, the number of primes p with
u ≤ p < v and p ≡ b (mod q) equals the number of primes p < v in that
class minus the number of primes p < u in that class. -/
theorem LEAF_prime_count_prefix_identity (q b : ℕ) (u v : ℝ) (huv : u ≤ v) :
    (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
      = (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
        - (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) := by
  classical
  let P : ℕ → Prop := fun p => p.Prime ∧ p ≡ b [ZMOD q]
  let Fv : Finset ℕ := (Finset.range ⌈v⌉₊).filter P
  let Fu : Finset ℕ := (Finset.range ⌈u⌉₊).filter P
  have hcardA : Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} =
      (Fv \ Fu).card := by
    apply Nat.subtype_card
    intro x
    simp only [Fv, Fu, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hxv, hxp, hxb⟩, hxn⟩
      refine ⟨hxp, ?_, hxv, hxb⟩
      by_contra hlt
      push Not at hlt
      exact hxn ⟨hlt, hxp, hxb⟩
    · rintro ⟨hxp, hux, hxv, hxb⟩
      refine ⟨⟨hxv, hxp, hxb⟩, ?_⟩
      rintro ⟨hxu, _⟩
      linarith
  have hcardV : Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} = Fv.card := by
    apply Nat.subtype_card
    intro x
    simp only [Fv, P, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Set.mem_ofPred_eq]
    tauto
  have hcardU : Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} = Fu.card := by
    apply Nat.subtype_card
    intro x
    simp only [Fu, P, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Set.mem_ofPred_eq]
    tauto
  have hsub : Fu ⊆ Fv := by
    intro x hx
    simp only [Fu, Fv, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 (Nat.ceil_mono huv), hx.2⟩
  rw [hcardA, hcardV, hcardU, Finset.card_sdiff_of_subset hsub]
  rw [Nat.cast_sub (Finset.card_le_card hsub)]

/-- LEAF: Step 4, prefix difference identity for the reciprocal-logarithm
sum.  For reals u ≤ v, the sum over the integers n with
⌈u⌉ ≤ n ≤ ⌈v⌉ - 1 equals the sum over n < ⌈v⌉ minus the sum over
n < ⌈u⌉. -/
theorem LEAF_log_sum_prefix_identity (u v : ℝ) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ))
      = (∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - (∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
  classical
  let f : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hm : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_mono huv
  by_cases hn : ⌈v⌉₊ = 0
  · have hm0 : ⌈u⌉₊ = 0 := by omega
    simp [hn, hm0]
  · have hIcc : Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1) = Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc]
    exact Finset.sum_Ico_eq_sub f hm

private theorem split_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Exact sealed statement, assembled from the four leaves above with no
sorry of its own and without using the target theorem. -/
theorem LEAF_siegel_walfisz_subinterval_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (u v : ℝ), X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, X₁, hC₁, h1⟩ := LEAF_siegel_walfisz_prefix A hA B hB ε hε hε'
  obtain ⟨C₂, X₂, hC₂, h2⟩ := LEAF_log_sum_li_error A hA B hB ε hε hε'
  refine ⟨2 * (C₁ + C₂), max (max X₁ X₂) 2, by positivity, ?_⟩
  intro X hX q hq hqB b hb u v hu huv hv
  have hX1 : X₁ ≤ X :=
    le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ 2)) hX
  have hX2 : X₂ ≤ X :=
    le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ 2)) hX
  have hX2' : (2 : ℝ) ≤ X := le_trans (le_max_right _ 2) hX
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLpos : 0 < (Real.log X) ^ (-A) := Real.rpow_pos_of_pos hlogpos _
  have hYLnn : 0 ≤ windowY X ε * (Real.log X) ^ (-A) :=
    mul_nonneg hYpos.le hLpos.le
  have hC₂YLnn : 0 ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) :=
    mul_nonneg (mul_nonneg hC₂.le hYpos.le) hLpos.le
  have hqpos : 0 < q := by omega
  have hφpos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hqpos
  have hφge1_nat : 1 ≤ Nat.totient q := by omega
  have hφpos : 0 < (Nat.totient q : ℝ) := by exact_mod_cast hφpos_nat
  have hφge1 : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφge1_nat
  have hc_le : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφge1
  have hc_nonneg : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have huX : u ≤ X := le_trans huv hv
  have hvlo : X - windowY X ε ≤ v := le_trans hu huv
  have hD : ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X →
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by
    intro w hwlo hwhi
    have hp := h1 X hX1 q hq hqB b hb w hwlo hwhi
    have hl := h2 X hX2 w hwlo hwhi
    set P : ℝ := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) with hP
    set S : ℝ := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ) with hS
    set I : ℝ := ∫ t in Set.Ioc 2 w, 1 / Real.log t with hI
    have hsplit : P - (1 / (Nat.totient q : ℝ)) * S =
        (P - (1 / (Nat.totient q : ℝ)) * I)
          + (1 / (Nat.totient q : ℝ)) * (I - S) := by ring
    have hp' : |P - (1 / (Nat.totient q : ℝ)) * I| ≤
        C₁ * windowY X ε * (Real.log X) ^ (-A) := by simpa [hP, hI] using hp
    have hl' : |S - I| ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
      simpa [hS, hI] using hl
    rw [hsplit]
    calc
      |(P - (1 / (Nat.totient q : ℝ)) * I)
          + (1 / (Nat.totient q : ℝ)) * (I - S)|
          ≤ |P - (1 / (Nat.totient q : ℝ)) * I|
            + |(1 / (Nat.totient q : ℝ)) * (I - S)| := abs_add_le _ _
      _ = |P - (1 / (Nat.totient q : ℝ)) * I|
            + (1 / (Nat.totient q : ℝ)) * |I - S| := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
      _ = |P - (1 / (Nat.totient q : ℝ)) * I|
            + (1 / (Nat.totient q : ℝ)) * |S - I| := by
          rw [abs_sub_comm I S]
      _ ≤ C₁ * windowY X ε * (Real.log X) ^ (-A)
            + (1 / (Nat.totient q : ℝ)) *
              (C₂ * windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add hp' (mul_le_mul_of_nonneg_left hl' hc_nonneg)
      _ ≤ C₁ * windowY X ε * (Real.log X) ^ (-A)
            + 1 * (C₂ * windowY X ε * (Real.log X) ^ (-A)) := by
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hc_le hC₂YLnn)
      _ = (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by ring
  have hDv := hD v hvlo hv
  have hDu := hD u hu huX
  have hcard := LEAF_prime_count_prefix_identity q b u v huv
  have hsum := LEAF_log_sum_prefix_identity u v huv
  have hEq :
      (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
        - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)
      = ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
    rw [hcard, hsum]
    ring
  rw [hEq]
  calc
    |((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - ((Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ))|
        ≤ |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
              - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ)|
          + |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
              - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)| :=
          split_abs_sub_le _ _
    _ ≤ (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A)
          + (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := add_le_add hDv hDu
    _ = 2 * (C₁ + C₂) * windowY X ε * (Real.log X) ^ (-A) := by ring

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_siegel_walfisz_subinterval_split
#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_siegel_walfisz_prefix_modulus_one_t11853
