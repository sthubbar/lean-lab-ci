import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Euler Maclaurin split of the right half box leaves, burst 20261127 S1 p2

The leaves `rightHalfNoZero_level_k` of `Feed1127LowZeroRightHalf` ask that a primitive
`L`-function of conductor `k` have no zero with `1/2 ≤ Re ρ < 1`, `0 < Im ρ ≤ 1`. Helfgott,
arXiv 1305.2897v4 Section 4.6 page 56, cites Platt [Pla11] for this. As for conductor one in
`Feed1122ZetaLowBox`, at this height the Euler Maclaurin formula with two Bernoulli terms is
enough, applied to the Hurwitz zeta functions in `L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`,
Davenport, Multiplicative Number Theory, Chapter 9:

`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12 - R`,
`R = s(s+1)/2 ∫_N^∞ B₂({u}) (u+α)^(-s-2) du`, `|B₂| ≤ 1/6`, so
`|R| ≤ |s| |s+1| (N+α)^(-σ-1) / (12 (σ+1))`, Edwards, Riemann's Zeta Function, Chapter 6, and
Titchmarsh Section 2.1 display 2.1.5, with the shift `u ↦ u + α`.

* LEAF MEDIUM `LFunction_EM2_bound`: that formula and bound, summed over `a` with weights `χ(a)`.
* PROVED `rightHalf_of_EM_main_beats`: if the main term beats the bound on the right half box,
  there is no zero there.
* LEAF HARD `EM_main_beats_level_k`, `N = 3`, for the ten conductors: an inequality between
  explicit finite sums of complex powers of rationals on the half box. Numerically TRUE on a
  grid, smallest margin about `0.12` at conductor `11`, see the note.
* PROVED twins `rightHalfNoZero_level_k_of_EM` of the `Feed1127LowZeroRightHalf` leaves.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta

/-- Euler–Maclaurin on one interval, with the smooth weight `x - n - 1/2`. -/
private lemma interval_em {f f' : ℝ → ℂ} (n : ℕ)
    (hf : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (n:ℝ) ((n:ℝ)+1)) :
    ∫ x in (n:ℝ)..((n:ℝ)+1), f x
      = (f n + f ((n:ℝ)+1))/2
        - ∫ x in (n:ℝ)..((n:ℝ)+1), (x - (n:ℝ) - 1/2 : ℂ) * f' x := by
  have hw : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1),
      HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) 1 x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℝ)) 1 x := by
      have h2 := (hasDerivAt_id x).sub_const (n:ℝ) |>.sub_const (1/2)
      simpa using h2
    simpa using h1.ofReal_comp
  have hone : IntervalIntegrable (fun _ : ℝ => (1:ℂ)) volume (n:ℝ) ((n:ℝ)+1) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) (v := f) (u' := fun _ => (1:ℂ)) (v' := f')
    hw hf hone hf'
  have hb : (((n:ℝ)+1 : ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (1/2:ℂ) := by push_cast; ring
  have ha : (((n:ℝ): ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (-1/2:ℂ) := by push_cast; ring
  rw [hb, ha] at h
  have h1 : ∫ x in (n:ℝ)..((n:ℝ)+1), (1:ℂ) * f x = ∫ x in (n:ℝ)..((n:ℝ)+1), f x := by
    simp
  rw [h1] at h
  rw [h]
  ring

/-- On `[m, m+1]` the fractional-part weight agrees a.e. with the smooth weight. -/
private lemma int_fract_eq (f' : ℝ → ℂ) (m : ℕ) :
    ∫ x in (m:ℝ)..((m:ℝ)+1), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x
      = ∫ x in (m:ℝ)..((m:ℝ)+1), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((m:ℝ)+1) := by
    have h0 : volume ({((m:ℝ)+1)} : Set ℝ) = 0 := by simp
    rw [MeasureTheory.ae_iff]
    simpa using h0
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx hmem
  have hmem' : (m:ℝ) < x ∧ x ≤ (m:ℝ)+1 := by
    simpa [uIoc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] using hmem
  have hlt : x < (m:ℝ)+1 := lt_of_le_of_ne hmem'.2 hx
  have hfloor : ⌊x⌋ = (m:ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast hmem'.1.le
    · push_cast; exact hlt
  have hcast : ((⌊x⌋:ℝ) : ℂ) = ((m:ℝ):ℂ) := by rw [hfloor]; push_cast; ring
  rw [hcast]

/-- Finite Euler–Maclaurin with two terms. -/
private lemma sum_em {f f' : ℝ → ℂ} (N : ℕ)
    (hf : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x)
    (hff : ∀ M, N ≤ M → IntervalIntegrable f volume (N:ℝ) M)
    (hf' : ∀ M, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M)
    (hW : ∀ M, N ≤ M → IntervalIntegrable
        (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x) volume (N:ℝ) M) :
    ∀ M, N ≤ M → ∑ n ∈ Finset.Ico N M, f n
      = (∫ x in (N:ℝ)..M, f x) + (f N - f M)/2
        + ∫ x in (N:ℝ)..M, ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hsub : uIcc (m:ℝ) ((m:ℝ)+1) ⊆ uIcc (N:ℝ) (((m+1:ℕ)):ℝ) := by
      push_cast
      rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1),
        uIcc_of_le (by linarith : (N:ℝ) ≤ (m:ℝ)+1)]
      intro x hx
      exact ⟨le_trans hm' hx.1, hx.2⟩
    have hfM : ∀ x ∈ uIcc (m:ℝ) ((m:ℝ)+1), HasDerivAt f (f' x) x := by
      intro x hx
      rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] at hx
      exact hf x (le_trans hm' hx.1)
    have hf'M : IntervalIntegrable f' volume (m:ℝ) ((m:ℝ)+1) := by
      have h := (hf' (m+1) (by omega)).mono_set hsub
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hffM : IntervalIntegrable f volume (m:ℝ) ((m:ℝ)+1) := by
      have h := (hff (m+1) (by omega)).mono_set hsub
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hWM : IntervalIntegrable (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x)
        volume (m:ℝ) ((m:ℝ)+1) := by
      have h := (hW (m+1) (by omega)).mono_set hsub
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hstep : ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), f x
        = (f m + f (((m+1:ℕ)):ℝ))/2
          - ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using interval_em (f := f) (f' := f') m hfM hf'M
    have hcongr : ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x
        = ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using int_fract_eq f' m
    have hWsplit : (∫ x in (N:ℝ)..(m:ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x)
        + ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x
        = ∫ x in (N:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        intervalIntegral.integral_add_adjacent_intervals (hW m hm) hWM
    have hfsplit : (∫ x in (N:ℝ)..(m:ℝ), f x) + ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), f x
        = ∫ x in (N:ℝ)..(((m+1:ℕ)):ℝ), f x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        intervalIntegral.integral_add_adjacent_intervals (hff m hm) hffM
    rw [Finset.sum_Ico_succ_top hm, ih, ← hfsplit, ← hWsplit, hstep, ← hcongr]
    ring


/-! ### Elementary pieces: the fractional part, `B₂`, and shifted complex powers -/

/-- The fractional part has right derivative `1` everywhere. -/
private lemma hasDerivWithinAt_fract (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x}) = {x}² - {x} + 1/6` is continuous. -/
private lemma continuous_B2fract : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this

/-- `|B₂({x})| ≤ 1/6`. -/
private lemma abs_B2_le (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith

/-- `|{x} - 1/2| ≤ 1/2`. -/
private lemma abs_fract_sub_half_le (x : ℝ) : |Int.fract x - 1 / 2| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> linarith

/-- Derivative of a shifted complex power. -/
private lemma hasDerivAt_shift_cpow {β x : ℝ} (hx : x + β ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ c)
      (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y + β) 1 x := by
    simpa using (hasDerivAt_id x).add_const β
  have hbase : HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ c) (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1)))
      (x + β) := hasDerivAt_ofReal_cpow_const hx hc
  have h2 := hbase.scomp x h1
  rw [one_smul] at h2
  exact h2

/-- `x ↦ (x + β)^c` is integrable on `(N, ∞)` when `Re c < -1`, `0 < β`, `0 ≤ N`. -/
private lemma integrableOn_shift_cpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {c : ℂ}
    (hc : c.re < -1) :
    IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) volume :=
    (((Complex.measurable_ofReal).pow_const c).comp (measurable_id.add_const β))
      |>.aestronglyMeasurable
  have hhead : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioc (0:ℝ) 1) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded (by simp) hmeas (M := β ^ c.re) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx
    have hx0 : (0:ℝ) < x + β := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact Real.rpow_le_rpow_of_nonpos hβ (by linarith) (by linarith)
  have htail : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (1:ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ c.re) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hc one_pos
    refine hbase.mono' ?_ ?_
    · exact hmeas.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      have hx0 : (0:ℝ) < x + β := by linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hall : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (0:ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hhead.union htail
  exact hall.mono_set (Ioi_subset_Ioi hN)

/-- `(n+β)^{-s} → 0`. -/
private lemma tendsto_shift_cpow_zero {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + β) ^ (-s.re)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + β)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h3.comp h4
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : ((0:ℝ)) < (n : ℝ) + β := by
    have : (0:ℝ) ≤ (n:ℝ) := by positivity
    linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

/-- The shifted power on a finite interval. -/
private lemma integral_shift_cpow_interval {β a b : ℝ} (ha : 0 < a + β) (hb : 0 < b + β)
    {c : ℂ} (hc : c.re < -1) :
    ∫ x in a..b, (((x + β : ℝ)) : ℂ) ^ c
      = (((((b + β : ℝ)) : ℂ) ^ (c + 1)) - ((((a + β : ℝ)) : ℂ) ^ (c + 1))) / (c + 1) := by
  have hc1 : c ≠ -1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [intervalIntegral.integral_comp_add_right (f := fun u : ℝ => ((u : ℂ)) ^ c) (d := β)]
  have hzero : (0:ℝ) ∉ Set.uIcc (a + β) (b + β) := by
    intro h
    rw [Set.mem_uIcc] at h
    rcases h with h | h <;> linarith [h.2]
  rw [integral_cpow (Or.inr ⟨hc1, hzero⟩)]

/-- `∫_N^∞ (x+β)^c = -(N+β)^(c+1)/(c+1)` for `Re c < -1`. -/
private lemma integral_Ioi_shift_cpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β)
    {c : ℂ} (hc : c.re < -1) :
    ∫ x in Ioi N, (((x + β : ℝ)) : ℂ) ^ c
      = -((((N + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
  have hint : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) :=
    integrableOn_shift_cpow hN hβ hc
  -- the tail `(n+β)^(c+1)` tends to `0`
  have htail : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) atTop (𝓝 0) := by
    have h := tendsto_shift_cpow_zero (β := β) hβ (s := -(c + 1)) (by simp; linarith)
    refine h.congr' ?_
    filter_upwards with n
    simp only [neg_neg]
  -- the finite interval values
  have hstep : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N : ℝ))..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c
        = (((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1) - ((((N : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
    intro n hn
    have hNβ : (0:ℝ) < (N : ℝ) + β := by linarith
    have hnβ : (0:ℝ) < (n : ℝ) + β := by
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact integral_shift_cpow_interval hNβ hnβ hc
  have h1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c)
      atTop (𝓝 (∫ x in Ioi N, (((x + β : ℝ)) : ℂ) ^ c)) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c)
      atTop (𝓝 ((0 - ((((N + β : ℝ)) : ℂ) ^ (c + 1))) / (c + 1))) := by
    have h3 : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1) -
        ((((N : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) atTop
        (𝓝 (0 - ((((N + β : ℝ)) : ℂ) ^ (c + 1)))) := htail.sub_const _
    have h4 := h3.div_const (c + 1)
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil N)] with n hn
    have hNn : N ≤ (n : ℝ) := le_trans (Nat.le_ceil N) (by exact_mod_cast hn)
    exact (hstep n hNn).symm
  have := tendsto_nhds_unique h1 h2
  rw [this]
  ring

private lemma measurable_fract' : Measurable (Int.fract : ℝ → ℝ) := by
  intro s hs
  rw [Int.preimage_fract]
  exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)

/-- The first Bernoulli kernel against the derivative, as a `B₂` integral. -/
private lemma ibp_fract_to_B2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (N:ℝ), (((Int.fract u - 1/2 : ℝ)) : ℂ) * (-s * ((((u + β : ℝ)) : ℂ) ^ (-s - 1)))
      = s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
              ((((u + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set B : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x + 1/6 with hBdef
  set F1 : ℝ → ℂ := fun x => (((Int.fract x - 1/2 : ℝ)) : ℂ) * (-s * ((((x + β : ℝ)) : ℂ) ^ (-s - 1))) with hF1
  set F2 : ℝ → ℂ := fun x => ((B x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) with hF2
  set G : ℝ → ℂ := fun x => -s * ((B x / 2 : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1)) with hG
  -- integrability of the two pieces
  have hbase1 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 1)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hbase2 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 2)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hg1 : IntegrableOn (fun x : ℝ => (1/2) * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) (Ioi (N:ℝ)) :=
    hbase1.norm.const_mul (1/2 * ‖s‖)
  have hg2 : IntegrableOn (fun x : ℝ => (1/6) * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 2)‖) (Ioi (N:ℝ)) :=
    hbase2.norm.const_mul (1/6)
  have hF1meas : AEStronglyMeasurable F1 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.measurable_ofReal.comp (measurable_fract'.sub measurable_const)).mul
      (measurable_const.mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))))
  have hF2meas : AEStronglyMeasurable F2 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _)).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)))
  have i1 : IntegrableOn F1 (Ioi (N:ℝ)) := by
    refine hg1.mono' hF1meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF1]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (0:ℝ) ≤ ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by positivity
    calc |Int.fract x - 1 / 2| * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖)
        ≤ (1/2) * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) :=
          mul_le_mul_of_nonneg_right (abs_fract_sub_half_le x) h2
      _ = 1/2 * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by ring
  have i2 : IntegrableOn F2 (Ioi (N:ℝ)) := by
    refine hg2.mono' hF2meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF2]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hBdef]
    exact abs_B2_le x
  have i12 : IntegrableOn (fun x => F1 x + s * (s + 1) / 2 * F2 x) (Ioi (N:ℝ)) :=
    i1.add (i2.const_mul _)
  -- the derivative of `G` is the integrand
  have hderiv : ∀ x ∈ Ioi (N:ℝ), HasDerivWithinAt G (F1 x + s * (s + 1) / 2 * F2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hx0 : (0:ℝ) < x + β := by linarith
    have hns : (-s - 1) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hfr := hasDerivWithinAt_fract x
    have hB : HasDerivWithinAt (fun y => B y / 2) ((2 * Int.fract x * 1 - 1) / 2) (Ioi x) x := by
      have := ((hfr.pow 2).sub hfr).add_const (1 / 6 : ℝ)
      simpa [hBdef] using this.div_const 2
    have hBc := hB.ofReal_comp
    have hp : HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ (-s - 1))
        ((-s - 1) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1 - 1))) x :=
      hasDerivAt_shift_cpow hx0.ne' hns
    have hprod := (hBc.const_mul (-s)).mul hp.hasDerivWithinAt
    convert hprod using 1
    simp only [hF1, hF2]
    rw [show (-s - 1 - 1) = -s - 2 from by ring]
    push_cast
    ring
  -- continuity of `G`
  have hGcont : ∀ b : ℝ, (N:ℝ) ≤ b → ContinuousOn G (Icc (N:ℝ) b) := by
    intro b _
    have hcontB : Continuous B := by
      rw [hBdef]
      exact continuous_B2fract
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (Complex.continuous_ofReal.comp_continuousOn (hcontB.div_const 2).continuousOn)) ?_
    intro x hx
    have hx0 : (0:ℝ) < x + β := by linarith [hx.1]
    exact (hasDerivAt_shift_cpow (x := x) hx0.ne' (by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith)).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x) = G n - G N := by
    intro n hn
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n hn')
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hconst : ∀ n : ℕ, B ((n:ℝ)) / 2 = 1/6/2 := by
    intro n
    rw [hBdef]
    have hf : Int.fract ((n:ℝ)) = 0 := Int.fract_natCast n
    simp only [hf]
    norm_num
  -- the limit of `G` at infinity
  have hGlim : Tendsto (fun n : ℕ => G n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have h := tendsto_shift_cpow_zero (β := β) hβ (s := s + 1) (by simp; linarith)
      refine h.congr' ?_
      filter_upwards with n
      rw [show -(s + 1) = -s - 1 from by ring]
    have h2 : Tendsto (fun n : ℕ => ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ))) atTop
        (𝓝 (((1/6/2 : ℝ)) : ℂ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        show (((1/6/2 : ℝ)) : ℂ) = ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ))
        rw [hconst n])
    have h3 : Tendsto (fun n : ℕ => (-s * (((B ((n:ℝ)) / 2 : ℝ)) : ℂ)) *
        ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have hm := (h2.const_mul (-s)).mul h1
      simpa using hm
    refine h3.congr' ?_
    filter_upwards with n
    rw [hG]
  have hlim : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) i12 tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (0 - G N)) := by
    have := hGlim.sub_const (G N)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim hlim2
  have hGN : G N = -s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 := by
    rw [hG]
    simp only [hconst N]
    norm_num
    ring
  have hsplit : ∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x)
      = (∫ x in Ioi (N:ℝ), F1 x) + s * (s + 1) / 2 * ∫ x in Ioi (N:ℝ), F2 x := by
    rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  rw [hsplit, hGN] at hval
  have hF2e : (fun x => F2 x) = fun x => ((((Int.fract x) ^ 2 - Int.fract x + 1/6 : ℝ)) : ℂ) *
      ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [hF2]
  rw [hF2e] at hval
  linear_combination hval

/-- Euler–Maclaurin with two Bernoulli terms for the Hurwitz zeta, `1 < Re s`. -/
private lemma hurwitzZeta_EM2_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s))
      = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set f : ℝ → ℂ := fun x => ((((x + β : ℝ)) : ℂ)) ^ (-s) with hfdef
  set f' : ℝ → ℂ := fun x => -s * ((((x + β : ℝ)) : ℂ)) ^ (-s - 1) with hf'def
  set W : ℝ → ℂ := fun x => ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 with hWdef
  have hs0 : (0:ℝ) < s.re := by linarith
  have hne : (-s) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hne1 : (-s - 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hNM : ∀ M : ℕ, N ≤ M → (N:ℝ) ≤ (M:ℝ) := fun M hM => by exact_mod_cast hM
  -- summability and the tail limit
  have hsum : HasSum (fun n : ℕ => f n) (hurwitzZeta (β : UnitAddCircle) s) := by
    have h := hasSum_hurwitzZeta_of_one_lt_re (a := β) (mem_Icc.mpr ⟨hβ0.le, hβ1⟩)
      (s := s) hs
    have hp : (fun n : ℕ => 1 / ((n : ℂ) + (β : ℂ)) ^ s) = fun n : ℕ => f n := by
      funext n
      rw [hfdef]
      show 1 / ((n : ℂ) + (β : ℂ)) ^ s = ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)
      rw [Complex.cpow_neg, one_div]
      congr 1
      push_cast
      ring
    rw [hp] at h
    exact h
  have hL : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) atTop
      (𝓝 (hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, f n)) := by
    have h := hsum.tendsto_sum_nat.sub_const (∑ n ∈ Finset.range N, f n)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [eq_comm, Finset.sum_Ico_eq_sub _ hM]
  -- the Euler–Maclaurin identity on `[N, M]`
  have hxβ : ∀ x : ℝ, (N:ℝ) ≤ x → (0:ℝ) < x + β := by
    intro x hx
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  have hderiv : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x := by
    intro x hx
    rw [hfdef, hf'def]
    exact hasDerivAt_shift_cpow (hxβ x hx).ne' hne
  have hcont_f : ∀ M : ℕ, N ≤ M → IntervalIntegrable f volume (N:ℝ) M := by
    intro M hM
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [uIcc_of_le (hNM M hM)] at hx
    exact (hderiv x hx.1).continuousAt.continuousWithinAt
  have hcont_f' : ∀ M : ℕ, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M := by
    intro M hM
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [uIcc_of_le (hNM M hM)] at hx
    rw [hf'def]
    exact ((hasDerivAt_shift_cpow (hxβ x hx.1).ne' hne1).const_mul (-s)).continuousAt.continuousWithinAt
  have hWb : ∀ x : ℝ, ‖W x‖ ≤ 1/2 := by
    intro x
    have h1 : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 = (((x - ⌊x⌋ - 1/2 : ℝ)) : ℂ) := by
      push_cast; ring
    have h2 : x - (⌊x⌋ : ℝ) - 1/2 = Int.fract x - 1/2 := by rw [Int.fract]
    rw [hWdef]
    show ‖((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2‖ ≤ 1 / 2
    rw [h1, h2, Complex.norm_real, Real.norm_eq_abs]
    exact abs_fract_sub_half_le x
  have hWmeas : Measurable W := by
    have h1 : W = fun x => ((((Int.fract x : ℝ)) : ℂ)) - 1/2 := by
      funext x
      rw [hWdef, Int.fract]
      push_cast
      ring
    rw [h1]
    exact (Complex.measurable_ofReal.comp measurable_fract').sub measurable_const
  have hWmeas' : AEStronglyMeasurable W volume := hWmeas.aestronglyMeasurable
  have hf'meas : Measurable f' := by
    rw [hf'def]
    exact ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)).const_mul (-s)
  have hcont_W : ∀ M : ℕ, N ≤ M → IntervalIntegrable (fun x => W x * f' x) volume (N:ℝ) M := by
    intro M hM
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hNM M hM)]
    refine MeasureTheory.Measure.integrableOn_of_bounded (by simp)
      (hWmeas.mul hf'meas).aestronglyMeasurable
      (M := 1/2 * (‖s‖ * (N + β) ^ (-s.re - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx
    have hfb : ‖f' x‖ ≤ ‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1) := by
      rw [hf'def, norm_mul, norm_neg]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hxβ x (le_of_lt hx.1))]
      have hz : -s.re - 1 ≤ 0 := by linarith [hs]
      have h0 : (0:ℝ) < (N:ℝ) + β := by
        have h1 : (0:ℝ) ≤ (N:ℝ) := by positivity
        linarith
      exact Real.rpow_le_rpow_of_nonpos h0 (by linarith [hx.1]) hz
    rw [norm_mul]
    calc ‖W x‖ * ‖f' x‖ ≤ 1/2 * (‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1)) :=
          mul_le_mul (hWb x) hfb (norm_nonneg _) (by norm_num)
      _ = 1/2 * (‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1)) := rfl
  have hEM : ∀ M, N ≤ M → ∑ n ∈ Finset.Ico N M, f n
      = (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2 + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x := by
    intro M hM
    refine sum_em (N := N) (f := f) (f' := f') (fun x hx => hderiv x hx)
      (fun M hM => hcont_f M hM) (fun M hM => hcont_f' M hM) (fun M hM => hcont_W M hM) M hM
  -- limits of the three pieces
  have hI1 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), f x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1))) := by
    have h := intervalIntegral_tendsto_integral_Ioi (N:ℝ)
      (integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith))
      tendsto_natCast_atTop_atTop
    rw [integral_Ioi_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith)] at h
    exact h
  have hI2 : Tendsto (fun M : ℕ => (f N - f M)/2) atTop (𝓝 ((f N - 0)/2)) :=
    (tendsto_const_nhds.sub (tendsto_shift_cpow_zero hβ0 hs0)).div_const 2
  have hI3 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (∫ x in Ioi (N:ℝ), W x * f' x)) := by
    refine intervalIntegral_tendsto_integral_Ioi (N:ℝ) ?_ tendsto_natCast_atTop_atTop
    have hbase : IntegrableOn (fun u : ℝ => ((((u + β : ℝ)) : ℂ)) ^ (-s - 1)) (Ioi (N:ℝ)) :=
      integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (by simp; linarith)
    have hbd : IntegrableOn (fun u : ℝ => 1/2 * (‖s‖ * ‖((((u + β : ℝ)) : ℂ)) ^ (-s - 1)‖))
        (Ioi (N:ℝ)) :=
      (hbase.norm.const_mul ‖s‖).const_mul (1/2)
    refine hbd.mono' (hWmeas.mul hf'meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hfb : ‖f' x‖ = ‖s‖ * ‖((((x + β : ℝ)) : ℂ)) ^ (-s - 1)‖ := by
      rw [hf'def, norm_mul, norm_neg]
    rw [norm_mul, hfb]
    exact mul_le_mul_of_nonneg_right (hWb x) (by positivity)
  have hR : Tendsto (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1) + (f N - 0)/2
        + ∫ x in Ioi (N:ℝ), W x * f' x)) :=
    (hI1.add hI2).add hI3
  have heq : (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) =ᶠ[atTop] (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (hEM M hM).symm
  have hval := tendsto_nhds_unique hL (hR.congr' heq)
  -- identify the two integrals and `f N`
  have hIval : ∫ x in Ioi (N:ℝ), W x * f' x
      = s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [← ibp_fract_to_B2 (β := β) hβ0 N (s := s) hs0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hWdef, hf'def]
    have hfr : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1/2 = (((Int.fract x - 1/2 : ℝ)) : ℂ) := by
      rw [Int.fract]; push_cast; ring
    rw [hfr]
  have hfN : f N = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) := rfl
  rw [hIval, hfN, sub_zero] at hval
  have harith : -(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1)
      = ((((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)) := by
    have e : -s + 1 = -(s - 1) := by ring
    rw [e, neg_div_neg_eq]
    congr 1
    ring
  rw [harith] at hval
  simp only [hfdef] at hval
  linear_combination hval

/-- `x ↦ (x+β)^a` is integrable on `(N, ∞)` for real `a < -1`. -/
private lemma integrableOn_shift_rpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun u : ℝ => (u + β) ^ a) (Ioi N) := by
  have h := integrableOn_shift_cpow (N := N) hN hβ (c := (a : ℂ)) (by simpa using ha)
  have h2 : IntegrableOn (fun u : ℝ => ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖) (Ioi N) := h.norm
  refine h2.congr_fun ?_ measurableSet_Ioi
  intro u hu
  rw [mem_Ioi] at hu
  show ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖ = (u + β) ^ a
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN] : (0:ℝ) < u + β)]
  simp

/-- `∫_N^∞ (u+β)^a = -(N+β)^(a+1)/(a+1)` for real `a < -1`. -/
private lemma integral_Ioi_shift_rpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) :
    ∫ u in Ioi N, (u + β) ^ a = -((N + β) ^ (a + 1)) / (a + 1) := by
  have hNβ : (0:ℝ) < N + β := by linarith
  have hL : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (∫ u in Ioi (N:ℝ), (u + β) ^ a)) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) (integrableOn_shift_rpow hN hβ ha)
      tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (-((N + β) ^ (a + 1)) / (a + 1))) := by
    have h1 : ∀ M : ℕ, ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a
        = ∫ t in (N + β)..((M:ℝ) + β), t ^ a := by
      intro M
      have := intervalIntegral.integral_comp_add_right (f := fun t : ℝ => t ^ a) (a := (N:ℝ))
        (b := (M:ℝ)) (d := β)
      simpa using this
    have h2 : Tendsto (fun M : ℕ => ∫ t in (N + β)..((M:ℝ) + β), t ^ a) atTop
        (𝓝 (-((N + β) ^ (a + 1)) / (a + 1))) := by
      have hb : Tendsto (fun M : ℕ => ((M:ℝ) + β)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hint2 : IntegrableOn (fun t : ℝ => t ^ a) (Ioi (N + β)) :=
        integrableOn_Ioi_rpow_of_lt ha hNβ
      have := intervalIntegral_tendsto_integral_Ioi (N + β) hint2 hb
      rwa [integral_Ioi_rpow_of_lt ha hNβ] at this
    refine h2.congr' ?_
    filter_upwards with M
    exact (h1 M).symm
  exact tendsto_nhds_unique hL hR

/-- The `B₂` remainder integral of the Euler–Maclaurin formula is at most
`(1/6)(N+β)^(-σ-1)/(σ+1)`. -/
private lemma norm_B2_integral_le {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
        (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))‖
      ≤ 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hNβ : (0:ℝ) < (N:ℝ) + β := by linarith
  have hexp : -s.re - 2 < -1 := by linarith
  have hdomInt : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
    (integrableOn_shift_rpow hN0 hβ hexp).const_mul _
  have hval : ∫ u in Ioi (N:ℝ), (1/6) * (u + β) ^ (-s.re - 2)
      = 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [integral_const_mul, integral_Ioi_shift_rpow hN0 hβ hexp]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have h1 : s.re + 1 ≠ 0 := by linarith
    have h3 : -s.re - 1 = -(s.re + 1) := by ring
    rw [h3, neg_div_neg_eq]
    ring
  rw [← hval]
  set f : ℝ → ℂ := fun u => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) with hf
  have hnn : ∀ u ∈ Ioi (N:ℝ), ‖f u‖ = |(Int.fract u) ^ 2 - Int.fract u + 1/6| * (u + β) ^ (-s.re - 2) := by
    intro u hu
    rw [mem_Ioi] at hu
    rw [hf]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN0] : (0:ℝ) < u + β)]
    simp
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hf]
    refine Measurable.aestronglyMeasurable ?_
    exact (((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))).norm
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))),
      ‖f u‖ ≤ (1/6) * (u + β) ^ (-s.re - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    rw [hnn u (mem_Ioi.mpr hu)]
    have h1 := abs_B2_le u
    have h2 : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N:ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N:ℝ), f u‖ ≤ ∫ u in Ioi (N:ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle

private lemma rpow_le_two {t a a1 a2 : ℝ} (ht : 0 < t) (h1 : a ≤ a1) (h2 : a2 ≤ a) :
    t ^ a ≤ t ^ a1 + t ^ a2 := by
  have hpos1 : (0:ℝ) ≤ t ^ a1 := le_of_lt (Real.rpow_pos_of_pos ht _)
  have hpos2 : (0:ℝ) ≤ t ^ a2 := le_of_lt (Real.rpow_pos_of_pos ht _)
  rcases le_total 1 t with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge ht h h2
    linarith

private lemma abs_log_le_rpow {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    |Real.log t| ≤ (t ^ δ + t ^ (-δ)) / δ := by
  have hp1 : (0:ℝ) < t ^ δ := Real.rpow_pos_of_pos ht _
  have hp2 : (0:ℝ) < t ^ (-δ) := Real.rpow_pos_of_pos ht _
  rcases le_total 1 t with h | h
  · have hlog := Real.log_le_rpow_div (le_of_lt ht) hδ
    rw [abs_of_nonneg (Real.log_nonneg h)]
    have : 0 < t ^ δ / δ := by positivity
    have h3 : t ^ δ / δ ≤ (t ^ δ + t ^ (-δ)) / δ := by
      rw [div_le_div_iff_of_pos_right hδ]; linarith
    linarith
  · have hlog : Real.log (1/t) ≤ (1/t) ^ δ / δ :=
      Real.log_le_rpow_div (by positivity) hδ
    have h1t : Real.log (1/t) = -Real.log t := by
      rw [Real.log_div one_ne_zero (ne_of_gt ht), Real.log_one]
      ring
    have h2 : (1/t) ^ δ = t ^ (-δ) := by
      rw [Real.div_rpow (by norm_num) (le_of_lt ht), Real.one_rpow]
      rw [Real.rpow_neg (le_of_lt ht), one_div]
    rw [h1t, h2] at hlog
    rw [abs_of_nonpos (Real.log_nonpos (le_of_lt ht) h)]
    have h4 : (t ^ (-δ)) / δ ≤ (t ^ δ + t ^ (-δ)) / δ := by
      rw [div_le_div_iff_of_pos_right hδ]; linarith
    linarith

/-- The `B₂` remainder integral is complex differentiable in `s` on `Re s > -1`. -/
private lemma hasDerivAt_B2_integral {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ u in Ioi (N:ℝ),
        ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)))
      (∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
        (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))) s := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  set δ : ℝ := (s.re + 1) / 8 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have e1 : 2 * δ - s.re - 2 < -1 := by rw [hδdef]; linarith
  have e2 : -s.re - 2 < -1 := by linarith
  have e3 : -2 * δ - s.re - 2 < -1 := by rw [hδdef]; linarith
  set bound : ℝ → ℝ := fun u => (1/6) / δ *
    ((u + β) ^ (2 * δ - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * δ - s.re - 2))
    with hbound
  have hboundint : IntegrableOn bound (Ioi (N:ℝ)) := by
    rw [hbound]
    have h1 := integrableOn_shift_rpow hN0 hβ e1
    have h2 := integrableOn_shift_rpow hN0 hβ e2
    have h3 := integrableOn_shift_rpow hN0 hβ e3
    exact ((h1.add (h2.const_mul 2)).add h3).const_mul _
  set F : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2))
    with hF
  set F' : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hF'
  have hxβ : ∀ u ∈ Ioi (N:ℝ), (0:ℝ) < u + β := by
    intro u hu
    rw [mem_Ioi] at hu
    linarith
  -- measurability
  have hmeasBase : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi (N:ℝ))) := by
    intro z
    refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))
  have hmeasF' : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hF']
    refine Measurable.aestronglyMeasurable ?_
    have hB2 : Measurable fun u : ℝ => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) :=
      Complex.measurable_ofReal.comp
        (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _)
    have hl : Measurable fun u : ℝ => (-(((Real.log (u + β) : ℝ)) : ℂ)) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hc : Measurable fun u : ℝ => (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact (hB2.mul hl).mul hc
  -- integrability at `s`
  have hFint : IntegrableOn (F s) (Ioi (N:ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
      (integrableOn_shift_rpow hN0 hβ e2).const_mul _
    refine hdom.mono' (hmeasBase s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := hxβ u hu
    have hB := abs_B2_le u
    rw [hF]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu']
    have hpos : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (le_of_lt hu') _
    exact mul_le_mul_of_nonneg_right hB hpos
  -- the derivative bound
  have hbdd : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s δ, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz
    have hu' := hxβ u hu
    have ht : (0:ℝ) < u + β := hu'
    have hzδ : ‖z - s‖ < δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
    have hre : |z.re - s.re| < δ := by
      have := Complex.abs_re_le_norm (z - s)
      simp only [sub_re] at this
      linarith
    rw [abs_lt] at hre
    have hza : -z.re - 2 ≤ -s.re - 2 + δ := by linarith [hre.1]
    have hzb : -s.re - 2 - δ ≤ -z.re - 2 := by linarith [hre.2]
    have hlogb := abs_log_le_rpow ht hδ
    have hnorm : ‖((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)‖ = (u + β) ^ (-z.re - 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
      simp
    rw [hF']
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hB := abs_B2_le u
    have h1 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ (1/6) * ((u + β) ^ δ + (u + β) ^ (-δ)) / δ * (u + β) ^ (-z.re - 2) := by
      have h2 : (0:ℝ) ≤ (u + β) ^ (-z.re - 2) := Real.rpow_nonneg (le_of_lt ht) _
      have h3 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
          ≤ (1/6) * ((u + β) ^ δ + (u + β) ^ (-δ)) / δ := by
        have h4 : (0:ℝ) < (u + β) ^ δ + (u + β) ^ (-δ) := by
          have := Real.rpow_pos_of_pos ht δ
          have := Real.rpow_pos_of_pos ht (-δ)
          linarith
        calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
            ≤ (1/6) * |Real.log (u + β)| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
          _ ≤ (1/6) * (((u + β) ^ δ + (u + β) ^ (-δ)) / δ) := by
              exact mul_le_mul_of_nonneg_left hlogb (by norm_num)
          _ = (1/6) * ((u + β) ^ δ + (u + β) ^ (-δ)) / δ := by ring
      exact mul_le_mul_of_nonneg_right h3 h2
    have h5 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + δ) + (u + β) ^ (-s.re - 2 - δ) :=
      rpow_le_two ht hza hzb
    have hsplit : ((u + β) ^ δ + (u + β) ^ (-δ)) * ((u + β) ^ (-s.re - 2 + δ)
        + (u + β) ^ (-s.re - 2 - δ))
        = (u + β) ^ (2 * δ - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * δ - s.re - 2) := by
      rw [add_mul, mul_add, mul_add]
      have ha : ∀ (a b : ℝ), (u + β) ^ a * (u + β) ^ b = (u + β) ^ (a + b) := fun a b =>
        (Real.rpow_add ht a b).symm
      rw [ha, ha, ha, ha]
      have c1 : δ + (-s.re - 2 + δ) = 2 * δ - s.re - 2 := by ring
      have c2 : δ + (-s.re - 2 - δ) = -s.re - 2 := by ring
      have c3 : -δ + (-s.re - 2 + δ) = -s.re - 2 := by ring
      have c4 : -δ + (-s.re - 2 - δ) = -2 * δ - s.re - 2 := by ring
      rw [c1, c2, c3, c4]
      ring
    have h6 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + δ) + (u + β) ^ (-s.re - 2 - δ) := h5
    calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ ((1/6) * ((u + β) ^ δ + (u + β) ^ (-δ)) / δ) * (u + β) ^ (-z.re - 2) := h1
      _ ≤ ((1/6) * ((u + β) ^ δ + (u + β) ^ (-δ)) / δ) *
            ((u + β) ^ (-s.re - 2 + δ) + (u + β) ^ (-s.re - 2 - δ)) := by
          refine mul_le_mul_of_nonneg_left h6 ?_
          have := Real.rpow_pos_of_pos ht δ
          have := Real.rpow_pos_of_pos ht (-δ)
          have := Real.rpow_pos_of_pos ht (-z.re - 2)
          positivity
      _ = bound u := by
          rw [hbound]
          linear_combination ((1/6)/δ) * hsplit
  -- differentiability in `z` at each `u`
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s δ,
      HasDerivAt (fun z : ℂ => F z u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz
    have hu' := hxβ u hu
    set C : ℂ := ((((u : ℝ) + β : ℝ)) : ℂ) with hCdef
    set Bv : ℂ := ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) with hBvdef
    set Lg : ℂ := ((Real.log (u + β) : ℝ) : ℂ) with hLgdef
    have hCne : C ≠ 0 := by
      rw [hCdef]
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact ne_of_gt hu'
    have h1 : HasDerivAt (fun z : ℂ => (-z - 2)) (-1) z := by
      simpa using (hasDerivAt_id z).neg.sub_const 2
    have hlogc : Complex.log C = Lg := by
      rw [hCdef, hLgdef, ← Complex.ofReal_log (le_of_lt hu')]
    have h2 : HasDerivAt (fun z : ℂ => C ^ (-z - 2)) ((-1) * C ^ (-z - 2) * Lg) z := by
      have hh := HasDerivAt.const_cpow (c := C) h1 (Or.inl hCne)
      rw [hlogc] at hh
      simpa [mul_comm, mul_assoc, mul_left_comm] using hh
    have h3 : HasDerivAt (fun z : ℂ => Bv * C ^ (-z - 2)) (Bv * ((-1) * C ^ (-z - 2) * Lg)) z :=
      h2.const_mul _
    have e1 : (fun z : ℂ => Bv * C ^ (-z - 2)) = (fun z : ℂ => F z u) := by
      funext w
      simp only [hF, hCdef, hBvdef]
    have e2 : Bv * ((-1) * C ^ (-z - 2) * Lg) = F' z u := by
      simp only [hF', hCdef, hBvdef, hLgdef]
      ring
    rw [e1, e2] at h3
    exact h3
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s δ) (bound := bound)
    (μ := volume.restrict (Ioi (N:ℝ)))
    (Metric.ball_mem_nhds s hδ) (Eventually.of_forall hmeasBase) hFint hmeasF' hbdd
    hboundint hdiff
  exact hmain.2

/-- The punctured half-plane `{Re z > -1} \ {1}` is preconnected. -/
private lemma isPreconnected_re_gt_punctured :
    IsPreconnected ({z : ℂ | -1 < z.re} \ {(1:ℂ)}) := by
  have hA : Convex ℝ ({z : ℂ | 1 < z.re}) := (convex_Ioi (1:ℝ)).linear_preimage Complex.reLm
  have hB : Convex ℝ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)
  have hC : Convex ℝ ({z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
  have hp1 : (2 + Complex.I) ∈ ({z : ℂ | 1 < z.re}) := by
    simp only [mem_ofPred_eq, add_re, Complex.I_re, Complex.ofReal_re, add_zero]
    norm_num
  have hp2 : (2 + Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) := by
    simp only [mem_ofPred_eq, add_re, add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, zero_add]
    norm_num
  have hAB : IsPreconnected ({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    hA.isPreconnected.union' ⟨2 + Complex.I, hp1, hp2⟩ hB.isPreconnected
  have hq1 : (2 - Complex.I) ∈ (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})) := by
    left
    simp only [mem_ofPred_eq, sub_re, Complex.I_re, Complex.ofReal_re, sub_zero]
    norm_num
  have hq2 : (2 - Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ z.im < 0}) := by
    simp only [mem_ofPred_eq, sub_re, sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, zero_sub]
    norm_num
  have hT : IsPreconnected (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})
      ∪ {z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    hAB.union' ⟨2 - Complex.I, hq1, hq2⟩ hC.isPreconnected
  refine hT.subset_closure ?_ ?_
  · intro z hzT
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    rcases hzT with (hz | hz) | hz
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith, by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
  · -- every point of the punctured half-plane is a limit of points of `T`
    intro z hz
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- the shift, chosen so that the imaginary part of the perturbed point is nonzero
    set δ : ℝ := if z.im + ε/2 = 0 then ε/3 else ε/2 with hδ
    have hδpos : 0 < δ := by
      rw [hδ]
      split_ifs with h
      · linarith
      · linarith
    have hδlt : δ < ε := by
      rw [hδ]
      split_ifs with h
      · linarith
      · linarith
    have hδne : z.im + δ ≠ 0 := by
      rw [hδ]
      split_ifs with h
      · intro h'; linarith
      · exact h
    refine ⟨z + Complex.I * ((δ : ℝ) : ℂ), ?_, ?_⟩
    · -- the perturbed point lies in `T`
      have him : (z + Complex.I * ((δ : ℝ) : ℂ)).im = z.im + δ := by
        simp [Complex.add_im, Complex.mul_im]
      have hre : (z + Complex.I * ((δ : ℝ) : ℂ)).re = z.re := by
        simp [Complex.add_re, Complex.mul_re]
      have him0 : (z + Complex.I * ((δ : ℝ) : ℂ)).im ≠ 0 := by rw [him]; exact hδne
      by_cases hbig : 1 < (z + Complex.I * ((δ : ℝ) : ℂ)).re
      · exact Or.inl (Or.inl hbig)
      · rcases lt_or_gt_of_ne him0 with hneg | hpos
        · exact Or.inr ⟨by rw [hre]; exact hz1, him ▸ hneg⟩
        · exact Or.inl (Or.inr ⟨by rw [hre]; exact hz1, him ▸ hpos⟩)
    · rw [dist_eq_norm]
      have hz' : z - (z + Complex.I * ((δ : ℝ) : ℂ)) = -(Complex.I * ((δ : ℝ) : ℂ)) := by ring
      rw [hz', norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hδpos]
      exact hδlt

/-- Euler–Maclaurin with two Bernoulli terms for the Hurwitz zeta, for all `Re s > 0`. -/
private lemma hurwitzZeta_EM2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s))
      = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set A : ℂ := ((((N : ℝ) + β : ℝ)) : ℂ) with hA
  set J : ℂ → ℂ := fun z => ∫ u in Ioi (N:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hJ
  set Sm : ℂ → ℂ := fun z => ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-z)) with hSm
  set G : ℂ → ℂ := fun z => (Sm z + A ^ (1 - z) / (z - 1)) + A ^ (-z) / 2
    + (z * A ^ (-z - 1) / 12 - z * (z + 1) / 2 * J z) with hG
  set U : Set ℂ := {z : ℂ | -1 < z.re} \ {(1:ℂ)} with hU
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hUconn : IsPreconnected U := by
    rw [hU]; exact isPreconnected_re_gt_punctured
  have hcne : ∀ n : ℕ, ((((n : ℝ) + β : ℝ)) : ℂ) ≠ 0 := by
    intro n
    rw [ne_eq, Complex.ofReal_eq_zero]
    have : (0:ℝ) ≤ (n:ℝ) := by positivity
    linarith
  have hA0 : A ≠ 0 := by
    rw [hA]
    have hpos : (0:ℝ) < (N:ℝ) + β := by
      have : (0:ℝ) ≤ (N:ℝ) := by positivity
      linarith
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hSmdiff : Differentiable ℂ Sm := by
    rw [hSm]
    refine Differentiable.fun_sum ?_
    intro n _
    refine fun z => ?_
    exact (HasDerivAt.const_cpow (hasDerivAt_neg' z) (Or.inl (hcne n))).differentiableAt
  -- analyticity of the left side
  have hFan : AnalyticOnNhd ℂ (fun z => hurwitzZeta (β : UnitAddCircle) z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUopen
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; rw [h] at hz; exact hz.2 (by simp)
    exact (differentiableAt_hurwitzZeta _ hz1).differentiableWithinAt
  -- analyticity of the right side
  have hGan : AnalyticOnNhd ℂ G U := by
    rw [hG]
    refine DifferentiableOn.analyticOnNhd ?_ hUopen
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; rw [h] at hz; exact hz.2 (by simp)
    have h1' : DifferentiableAt ℂ (fun z : ℂ => A ^ (-z)) z :=
      ((hasDerivAt_id z).neg.const_cpow (c := A) (Or.inl hA0)).differentiableAt
    have h2' : DifferentiableAt ℂ (fun z : ℂ => A ^ (-z - 1)) z :=
      (((hasDerivAt_id z).neg.sub_const 1).const_cpow (c := A) (Or.inl hA0)).differentiableAt
    have h3' : DifferentiableAt ℂ (fun z : ℂ => A ^ (1 - z)) z :=
      (((hasDerivAt_const (x := z) (c := (1:ℂ))).sub (hasDerivAt_id z)).const_cpow
        (c := A) (Or.inl hA0)).differentiableAt
    have h4' : DifferentiableAt ℂ (fun z : ℂ => z * A ^ (-z - 1) / 12) z :=
      (differentiableAt_id.mul h2').div_const 12
    have h5' : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) / 2 * J z) z :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).div_const 2).mul
        ((hasDerivAt_B2_integral hβ0 N (s := z) (by rw [hU] at hz; exact hz.1)).differentiableAt))
    have h7' : DifferentiableAt ℂ (fun z : ℂ => A ^ (1 - z) / (z - 1)) z :=
      h3'.div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1)
    have hmain : DifferentiableAt ℂ (fun z : ℂ => (Sm z + A ^ (1 - z) / (z - 1)) + A ^ (-z) / 2
        + (z * A ^ (-z - 1) / 12 - z * (z + 1) / 2 * J z)) z :=
      (((hSmdiff z).add h7').add (h1'.div_const 2)).add (h4'.sub h5')
    exact hmain.differentiableWithinAt
  -- agreement on `1 < Re z`
  have hEq : ∀ z : ℂ, 1 < z.re → hurwitzZeta (β : UnitAddCircle) z = G z := by
    intro z hz
    have hgt := hurwitzZeta_EM2_gt_one hβ0 hβ1 hz N
    rw [hG, hSm, hJ, hA]
    linear_combination hgt
  have hmem : ∀ᶠ z in 𝓝 (2:ℂ), hurwitzZeta (β : UnitAddCircle) z = G z := by
    have hop : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hop] with z hz
    exact hEq z hz
  have h2mem : (2:ℂ) ∈ U := by
    rw [hU]
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨by norm_num, by intro h; norm_num at h⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFan hGan hUconn h2mem hmem
  have hsmem : s ∈ U := by
    rw [hU]
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨by linarith, h1⟩
  have hval := heqOn hsmem
  rw [hG, hSm, hJ, hA] at hval
  have hval' : hurwitzZeta (β : UnitAddCircle) s = G s := hval
  rw [hval']
  ring

/-- The Euler–Maclaurin approximation with two Bernoulli terms is within the remainder bound of
`ζ(s, β)`. -/
private lemma EM2_bound_term {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (h1 : s ≠ 1) (N : ℕ) :
    ‖hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)))
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)‖
      ≤ ‖s‖ * ‖s + 1‖ / 12 * (((N : ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have h := hurwitzZeta_EM2 hβ0 hβ1 hs h1 N
  have hEq : hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N,
        (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)))
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = -(s * (s + 1) / 2) * ∫ u in Ioi (N:ℝ),
          ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    linear_combination h
  rw [hEq, norm_mul, norm_neg]
  have hJ := norm_B2_integral_le (β := β) hβ0 N (s := s) (by linarith)
  refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (le_of_eq ?_)
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  ring

/-- Reindex the `ZMod q` Hurwitz sum of a Dirichlet character as a sum over `Icc 1 q`. -/
private lemma sum_ZMod_eq_sum_Icc (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s)
      = ∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s := by
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_univ _
  · -- injectivity on `Icc 1 q`
    intro a1 ha1 a2 ha2 heq
    simp only [Finset.mem_Icc] at ha1 ha2
    have hmod : a1 % q = a2 % q := by
      rw [← ZMod.val_natCast q a1, ← ZMod.val_natCast q a2, heq]
    have key : ∀ (a : ℕ), 1 ≤ a → a ≤ q → ∀ (b : ℕ), 1 ≤ b → b ≤ q → a % q = b % q → a = b := by
      intro a ha1' ha2' b hb1' hb2' h
      rcases eq_or_lt_of_le ha2' with haq | halt
      · rcases eq_or_lt_of_le hb2' with hbq | hblt
        · rw [haq, hbq]
        · rw [haq, Nat.mod_self, Nat.mod_eq_of_lt hblt] at h
          omega
      · rcases eq_or_lt_of_le hb2' with hbq | hblt
        · rw [hbq, Nat.mod_self, Nat.mod_eq_of_lt halt] at h
          omega
        · rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at h
          exact h
    exact key a1 ha1.1 ha1.2 a2 ha2.1 ha2.2 hmod
  · -- surjectivity
    intro b _
    rcases eq_or_ne b 0 with hb | hb
    · refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        exact ⟨NeZero.one_le, le_rfl⟩
      · rw [hb]
        exact ZMod.natCast_self q
    · refine ⟨b.val, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · rcases Nat.eq_zero_or_pos b.val with h | h
          · exact absurd ((ZMod.val_eq_zero b).mp h) hb
          · exact h
        · exact le_of_lt (ZMod.val_lt b)
      · exact ZMod.natCast_zmod_val b
  · -- the summands agree
    intro a ha
    simp only [Finset.mem_Icc] at ha
    congr 2
    rw [ZMod.toAddCircle_apply]
    rcases eq_or_lt_of_le ha.2 with hq | hlt
    · rw [hq, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div]
      have h1' : ((q : ℝ) / q) = 1 := by
        rw [div_self]
        exact_mod_cast NeZero.ne q
      rw [h1', AddCircle.coe_period]
      simp
    · rw [ZMod.val_cast_of_lt hlt]

/-- Rewrite the `L`-function as `q^(-s)` times the sum over `Icc 1 q` of Hurwitz zeta functions. -/
private lemma LFunction_eq_sum_Icc (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s
      = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
          χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_ZMod_eq_sum_Icc]

/-- LEAF: Euler Maclaurin with two Bernoulli terms for the Hurwitz zeta functions of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Davenport Chapter 9, Edwards Chapter 6, Titchmarsh
display 2.1.5 shifted by `a/q`, with the remainder bound from `|B₂| ≤ 1/6`, the shifted analogue
of `Feed1122ZetaLowBox.riemannZeta_eq_EM2` and `norm_EM2_int_le`. Class MEDIUM. -/
theorem LFunction_EM2_bound (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  -- rewrite `L` and factor out `q^(-s)`
  rw [LFunction_eq_sum_Icc, ← mul_sub, norm_mul]
  have hnorm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp
  rw [hnorm]
  -- identify the difference of the two sums
  have hsplit : (∑ a ∈ Finset.Icc 1 q,
        χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
      (∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))
      = ∑ a ∈ Finset.Icc 1 q, χ a * (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    ring
  rw [hsplit]
  -- bound the norm of the sum
  have hcast : ∀ (a n : ℕ), ((n : ℂ) + (a : ℂ) / q) = (((((n : ℝ) + (a : ℝ) / q : ℝ)) : ℂ)) := by
    intro a n
    have h1 : ((a : ℂ)) = (((a : ℝ)) : ℂ) := by push_cast; ring
    have h2 : ((q : ℂ)) = (((q : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_div,
      show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_add]
  have hb1 : ‖∑ a ∈ Finset.Icc 1 q, χ a *
        (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖
      ≤ ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * (‖s‖ * ‖s + 1‖ / 12 *
        (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have hβ0 : (0:ℝ) < (a:ℝ)/q := by
      have : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
      positivity
    have hβ1 : (a:ℝ)/q ≤ 1 := by
      rw [div_le_one hq0]
      exact_mod_cast ha.2
    have hconv : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) +
            ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)
        = hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, (((((n : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s))) +
            (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) +
            (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s)) / 2 +
            s * (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 1)) / 12) := by
      simp only [hcast a]
    rw [norm_mul, hconv]
    exact mul_le_mul_of_nonneg_left (EM2_bound_term hβ0 hβ1 hs h1 N) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a ha => by ring : ∀ a ∈ Finset.Icc 1 q,
    (q : ℝ) ^ (-s.re) * (‖χ a‖ * (‖s‖ * ‖s + 1‖ / 12 *
        (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)))
      = ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
          (‖χ a‖ * (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1))) / (s.re + 1))]
  rw [← Finset.sum_div, Finset.mul_sum]

/-- No zero in the right half box once the Euler Maclaurin main term beats the remainder bound
there, from `LFunction_EM2_bound`. -/
theorem rightHalf_of_EM_main_beats (χ : DirichletCharacter ℂ q) (N : ℕ)
    (hbeat : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  intro ρ hL h0 h1 ht
  by_contra hle
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    simp at ht
  have hA := LFunction_EM2_bound χ (by linarith) hρ1 N
  rw [hL, zero_sub, norm_neg] at hA
  have hB := hbeat ρ h0 h1 ht (not_lt.mp hle)
  linarith

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 3,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_three` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_three_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_three χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 4,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_four` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_four_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_four χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 5,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_five` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_five_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_five χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 7,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_seven` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_seven_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 7) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_seven χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 8,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_eight (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  intro s hσ0 hσ1 ht0 ht1
  subst q
  norm_num [Finset.sum_Icc_succ_top]
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_eight` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_eight_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 8) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_eight χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 9,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_nine (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_nine` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_nine_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 9) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_nine χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 11,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_eleven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_eleven` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_eleven_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 11) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_eleven χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 12,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_twelve (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_twelve` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_twelve_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 12) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_twelve χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 15,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_fifteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  subst q
  intro s hσ hσ1 ht0 ht1
  have hsre : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro hs
    rw [hs] at ht0
    norm_num at ht0
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_fifteen` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_fifteen_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 15) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_fifteen χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 16,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_sixteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_sixteen` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_sixteen_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_sixteen χ hχ hq)

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
