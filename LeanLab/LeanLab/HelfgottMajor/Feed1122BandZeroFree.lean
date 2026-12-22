import LeanLab.HelfgottMajor.Feed1122BandAboveOne
import LeanLab.HelfgottMajor.DecompF1607
import LeanLab.HelfgottMajor.DecompF3164

/-!
# S125 re-split of the conductor leaves of the band above height one

`Feed1122BandAboveOne.lean` and `DecompF1607.lean` leave, for each conductor
`q ∈ {3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17}`, one or two HARD leaves about the strip zeros
of `L(·, χ)` with imaginary part in the window `(1, 2πe / q]`: a count leaf, at most one zero,
and a multiplicity leaf, every such zero simple. Both come from P0014 page 38 display 4.26 as
used in the band of P0014 Part IV page 431, read at a small conductor.

The source of both facts at a small conductor is a rigorous low zero table: Rumely,
Numerical computations concerning the ERH, Math. Comp. 61 1993, verifies GRH with all zeros
located for every primitive character of conductor at most `13` up to height `10000` and of
conductor at most `72` up to height `2500`; Platt, Numerical computations concerning the GRH,
Math. Comp. 85 2016, does the same for conductor at most `400000`. For every conductor here except `11`, the lowest
positive zero of every primitive character lies above `2πe / q`, so the window is empty.
Conductor `11` is the exception: one character has a zero at height `1.2311…`, see below. Session S125 rechecked this numerically by two independent methods, an argument
principle count of the completed `L`-function and sign changes of the Hardy function; see the
notes file `notes/burst-20261122/HelfgottMajor-SPLIT_book_count_band_above_one_mult_le-p2.md`.

So each conductor except `11` gets ONE zero free LEAF, and both the count leaf and the
multiplicity leaf of that conductor are proved from it here, with their exact statements, as
twins with the suffix `_s125`. For the 11 conductors this turns 22 HARD leaves into 11. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122BandZeroFree
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 4000000

variable {q : ℕ} [NeZero q]
/-- Convert an empty window filter into the pointwise bound `ρ.im ≤ 1`. -/
private lemma window_zero_free_of_empty {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ}
    (hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅) :
    ∀ ρ ∈ stripZeros χ T, ρ.im ≤ 1 := by
  intro ρ hρ
  by_contra hle
  have hmem : ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hρ, ⟨le_trans zero_le_one (le_of_lt (not_le.mp hle)), not_le.mp hle⟩⟩
  rw [hempty] at hmem
  simpa using hmem
private lemma conj_natCast_cpow (n : ℕ) (s : ℂ) : (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ) s) = (n : ℂ) ^ s := by
  have hx : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ hx, Complex.conj_conj, Complex.conj_natCast]
private lemma conj_LSeries (χ : DirichletCharacter ℂ q) (s : ℂ) : (starRingEnd ℂ) (LSeries (fun n => χ n) ((starRingEnd ℂ) s)) = LSeries (fun n => χ⁻¹ n) s := by
  rw [LSeries, LSeries, Complex.conj_tsum]; congr 1; ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_natCast_cpow]; congr 1; exact MulChar.star_apply' χ n
private lemma conj_LFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) : (starRingEnd ℂ) (DirichletCharacter.LFunction χ ((starRingEnd ℂ) s)) = DirichletCharacter.LFunction χ⁻¹ s := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ; have hf : Differentiable ℂ ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) := by intro z; have := (DirichletCharacter.differentiable_LFunction hχ ((starRingEnd ℂ) z)).conj_conj; simpa using this
  have hg := DirichletCharacter.differentiable_LFunction hχ'; have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re; have hev : ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) =ᶠ[nhds (2 : ℂ)]
      DirichletCharacter.LFunction χ⁻¹ := by
    filter_upwards [hopen.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by simpa using hz
    simp only [Function.comp_apply]; rw [DirichletCharacter.LFunction_eq_LSeries χ hz', DirichletCharacter.LFunction_eq_LSeries _ hz]; exact conj_LSeries χ z
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) hev; exact congrFun this s
private lemma gammaFactor_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
private lemma LFunction_inv_one_sub_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have h1ρ : 1 - ρ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by have e := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ0); rw [hL, eq_comm, div_eq_zero_iff] at e; exact e.resolve_right (gammaFactor_ne_zero χ h0)
  have hinv : (χ⁻¹).IsPrimitive := by rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact (DirichletCharacter.isPrimitive_def χ).mp hχ
  have hFE := hinv.completedLFunction_one_sub ρ; rw [inv_inv, hΛ, mul_zero] at hFE; rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl h1ρ), hFE,
    zero_div]
private lemma ne_one_of_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ; exact hq hχ.symm
private theorem LFunction_one_sub_conj_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : DirichletCharacter.LFunction χ (1 - (starRingEnd ℂ) ρ) = 0 := by have h := LFunction_inv_one_sub_eq_zero χ hχ hL h0 h1; have hne : χ⁻¹ ≠ 1 := inv_ne_one.mpr (ne_one_of_isPrimitive χ hχ hq); have e := conj_LFunction χ⁻¹ hne (1 - (starRingEnd ℂ) ρ); rw [inv_inv] at e; rw [← e]; simp [h]
private lemma interval_em {f f' : ℝ → ℂ} (n : ℕ) (hf : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1), HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume (n:ℝ) ((n:ℝ)+1)) : ∫ x in (n:ℝ)..((n:ℝ)+1), f x = (f n + f ((n:ℝ)+1))/2 - ∫ x in (n:ℝ)..((n:ℝ)+1), (x - (n:ℝ) - 1/2 : ℂ) * f' x := by
  have hw : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1),
      HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) 1 x := by
    intro x _; have h1 : HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℝ)) 1 x := by have h2 := (hasDerivAt_id x).sub_const (n:ℝ) |>.sub_const (1/2); simpa using h2
    simpa using h1.ofReal_comp
  have hone : IntervalIntegrable (fun _ : ℝ => (1:ℂ)) volume (n:ℝ) ((n:ℝ)+1) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) (v := f) (u' := fun _ => (1:ℂ)) (v' := f')
    hw hf hone hf'
  have hb : (((n:ℝ)+1 : ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (1/2:ℂ) := by push_cast; ring
  have ha : (((n:ℝ): ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (-1/2:ℂ) := by push_cast; ring
  rw [hb, ha] at h; have h1 : ∫ x in (n:ℝ)..((n:ℝ)+1), (1:ℂ) * f x = ∫ x in (n:ℝ)..((n:ℝ)+1), f x := by simp
  rw [h1] at h; rw [h]; ring
private lemma int_fract_eq (f' : ℝ → ℂ) (m : ℕ) : ∫ x in (m:ℝ)..((m:ℝ)+1), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x = ∫ x in (m:ℝ)..((m:ℝ)+1), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((m:ℝ)+1) := by
    have h0 : volume ({((m:ℝ)+1)} : Set ℝ) = 0 := by simp
    rw [MeasureTheory.ae_iff]; simpa using h0
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx hmem
  have hmem' : (m:ℝ) < x ∧ x ≤ (m:ℝ)+1 := by simpa [uIoc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] using hmem
  have hlt : x < (m:ℝ)+1 := lt_of_le_of_ne hmem'.2 hx; have hfloor : ⌊x⌋ = (m:ℤ) := by
    rw [Int.floor_eq_iff]; constructor
    · exact_mod_cast hmem'.1.le
    · push_cast; exact hlt
  have hcast : ((⌊x⌋:ℝ) : ℂ) = ((m:ℝ):ℂ) := by rw [hfloor]; push_cast; ring
  rw [hcast]
private lemma sum_em {f f' : ℝ → ℂ} (N : ℕ) (hf : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x) (hff : ∀ M, N ≤ M → IntervalIntegrable f volume (N:ℝ) M) (hf' : ∀ M, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M) (hW : ∀ M, N ≤ M → IntervalIntegrable (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x) volume (N:ℝ) M) : ∀ M, N ≤ M → ∑ n ∈ Finset.Ico N M, f n = (∫ x in (N:ℝ)..M, f x) + (f N - f M)/2 + ∫ x in (N:ℝ)..M, ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x := by
  intro M hM; induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hsub : uIcc (m:ℝ) ((m:ℝ)+1) ⊆ uIcc (N:ℝ) (((m+1:ℕ)):ℝ) := by
      push_cast; rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1),
        uIcc_of_le (by linarith : (N:ℝ) ≤ (m:ℝ)+1)]
      intro x hx; exact ⟨le_trans hm' hx.1, hx.2⟩
    have hfM : ∀ x ∈ uIcc (m:ℝ) ((m:ℝ)+1), HasDerivAt f (f' x) x := by intro x hx; rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] at hx; exact hf x (le_trans hm' hx.1)
    have hf'M : IntervalIntegrable f' volume (m:ℝ) ((m:ℝ)+1) := by have h := (hf' (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
    have hffM : IntervalIntegrable f volume (m:ℝ) ((m:ℝ)+1) := by have h := (hff (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
    have hWM : IntervalIntegrable (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x)
        volume (m:ℝ) ((m:ℝ)+1) := by
      have h := (hW (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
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
    rw [Finset.sum_Ico_succ_top hm, ih, ← hfsplit, ← hWsplit, hstep, ← hcongr]; ring
/-! ### Elementary pieces: the fractional part, `B₂`, and shifted complex powers -/
private lemma hasDerivWithinAt_fract (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x; have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])
private lemma continuous_B2fract : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this
private lemma abs_B2_le (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x; rw [abs_le]; constructor <;> nlinarith
private lemma abs_fract_sub_half_le (x : ℝ) : |Int.fract x - 1 / 2| ≤ 1 / 2 := by have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x; rw [abs_le]; constructor <;> linarith
private lemma hasDerivAt_shift_cpow {β x : ℝ} (hx : x + β ≠ 0) {c : ℂ} (hc : c ≠ 0) : HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ c) (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y + β) 1 x := by simpa using (hasDerivAt_id x).add_const β
  have hbase : HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ c) (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1)))
      (x + β) := hasDerivAt_ofReal_cpow_const hx hc
  have h2 := hbase.scomp x h1; rw [one_smul] at h2; exact h2
private lemma integrableOn_shift_cpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {c : ℂ} (hc : c.re < -1) : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) volume :=
    (((Complex.measurable_ofReal).pow_const c).comp (measurable_id.add_const β))
      |>.aestronglyMeasurable
  have hhead : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioc (0:ℝ) 1) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded (by simp) hmeas (M := β ^ c.re) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx; have hx0 : (0:ℝ) < x + β := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; exact Real.rpow_le_rpow_of_nonpos hβ (by linarith) (by linarith)
  have htail : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (1:ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ c.re) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hc one_pos
    refine hbase.mono' ?_ ?_
    · exact hmeas.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx; have hx0 : (0:ℝ) < x + β := by linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hall : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (0:ℝ)) := by rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hhead.union htail
  exact hall.mono_set (Ioi_subset_Ioi hN)
private lemma tendsto_shift_cpow_zero {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + β) ^ (-s.re)) atTop (𝓝 0) := by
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
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
private lemma integral_shift_cpow_interval {β a b : ℝ} (ha : 0 < a + β) (hb : 0 < b + β) {c : ℂ} (hc : c.re < -1) : ∫ x in a..b, (((x + β : ℝ)) : ℂ) ^ c = (((((b + β : ℝ)) : ℂ) ^ (c + 1)) - ((((a + β : ℝ)) : ℂ) ^ (c + 1))) / (c + 1) := by
  have hc1 : c ≠ -1 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  rw [intervalIntegral.integral_comp_add_right (f := fun u : ℝ => ((u : ℂ)) ^ c) (d := β)]; have hzero : (0:ℝ) ∉ Set.uIcc (a + β) (b + β) := by intro h; rw [Set.mem_uIcc] at h; rcases h with h | h <;> linarith [h.2]
  rw [integral_cpow (Or.inr ⟨hc1, hzero⟩)]
private lemma integral_Ioi_shift_cpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {c : ℂ} (hc : c.re < -1) : ∫ x in Ioi N, (((x + β : ℝ)) : ℂ) ^ c = -((((N + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
  have hint : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) :=
    integrableOn_shift_cpow hN hβ hc
  have htail : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) atTop (𝓝 0) := by
    have h := tendsto_shift_cpow_zero (β := β) hβ (s := -(c + 1)) (by simp; linarith); refine h.congr' ?_
    filter_upwards with n
    simp only [neg_neg]
  have hstep : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N : ℝ))..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c
        = (((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1) - ((((N : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
    intro n hn; have hNβ : (0:ℝ) < (N : ℝ) + β := by linarith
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
    have h4 := h3.div_const (c + 1); refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil N)] with n hn
    have hNn : N ≤ (n : ℝ) := le_trans (Nat.le_ceil N) (by exact_mod_cast hn); exact (hstep n hNn).symm
  have := tendsto_nhds_unique h1 h2; rw [this]; ring
private lemma measurable_fract' : Measurable (Int.fract : ℝ → ℝ) := by intro s hs; rw [Int.preimage_fract]; exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)
private lemma ibp_fract_to_B2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : 0 < s.re) : ∫ u in Ioi (N:ℝ), (((Int.fract u - 1/2 : ℝ)) : ℂ) * (-s * ((((u + β : ℝ)) : ℂ) ^ (-s - 1))) = s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set B : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x + 1/6 with hBdef; set F1 : ℝ → ℂ := fun x => (((Int.fract x - 1/2 : ℝ)) : ℂ) * (-s * ((((x + β : ℝ)) : ℂ) ^ (-s - 1))) with hF1; set F2 : ℝ → ℂ := fun x => ((B x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) with hF2; set G : ℝ → ℂ := fun x => -s * ((B x / 2 : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1)) with hG; have hbase1 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 1)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hbase2 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 2)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hg1 : IntegrableOn (fun x : ℝ => (1/2) * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) (Ioi (N:ℝ)) :=
    hbase1.norm.const_mul (1/2 * ‖s‖)
  have hg2 : IntegrableOn (fun x : ℝ => (1/6) * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 2)‖) (Ioi (N:ℝ)) :=
    hbase2.norm.const_mul (1/6)
  have hF1meas : AEStronglyMeasurable F1 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp (measurable_fract'.sub measurable_const)).mul
      (measurable_const.mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))))
  have hF2meas : AEStronglyMeasurable F2 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _)).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)))
  have i1 : IntegrableOn F1 (Ioi (N:ℝ)) := by
    refine hg1.mono' hF1meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF1]; simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; have h2 : (0:ℝ) ≤ ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by positivity
    calc |Int.fract x - 1 / 2| * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖)
        ≤ (1/2) * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) :=
          mul_le_mul_of_nonneg_right (abs_fract_sub_half_le x) h2
      _ = 1/2 * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by ring
  have i2 : IntegrableOn F2 (Ioi (N:ℝ)) := by
    refine hg2.mono' hF2meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF2]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); rw [hBdef]; exact abs_B2_le x
  have i12 : IntegrableOn (fun x => F1 x + s * (s + 1) / 2 * F2 x) (Ioi (N:ℝ)) :=
    i1.add (i2.const_mul _)
  have hderiv : ∀ x ∈ Ioi (N:ℝ), HasDerivWithinAt G (F1 x + s * (s + 1) / 2 * F2 x) (Ioi x) x := by
    intro x hx; rw [mem_Ioi] at hx; have hx0 : (0:ℝ) < x + β := by linarith
    have hns : (-s - 1) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have hfr := hasDerivWithinAt_fract x; have hB : HasDerivWithinAt (fun y => B y / 2) ((2 * Int.fract x * 1 - 1) / 2) (Ioi x) x := by have := ((hfr.pow 2).sub hfr).add_const (1 / 6 : ℝ); simpa [hBdef] using this.div_const 2
    have hBc := hB.ofReal_comp; have hp : HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ (-s - 1))
        ((-s - 1) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1 - 1))) x :=
      hasDerivAt_shift_cpow hx0.ne' hns
    have hprod := (hBc.const_mul (-s)).mul hp.hasDerivWithinAt; convert hprod using 1; simp only [hF1, hF2]; rw [show (-s - 1 - 1) = -s - 2 from by ring]; push_cast; ring
  have hGcont : ∀ b : ℝ, (N:ℝ) ≤ b → ContinuousOn G (Icc (N:ℝ) b) := by
    intro b _; have hcontB : Continuous B := by rw [hBdef]; exact continuous_B2fract
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (Complex.continuous_ofReal.comp_continuousOn (hcontB.div_const 2).continuousOn)) ?_
    intro x hx; have hx0 : (0:ℝ) < x + β := by linarith [hx.1]
    exact (hasDerivAt_shift_cpow (x := x) hx0.ne' (by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith)).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x) = G n - G N := by
    intro n hn; have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n hn')
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hconst : ∀ n : ℕ, B ((n:ℝ)) / 2 = 1/6/2 := by intro n; rw [hBdef]; have hf : Int.fract ((n:ℝ)) = 0 := Int.fract_natCast n; simp only [hf]; norm_num
  have hGlim : Tendsto (fun n : ℕ => G n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have h := tendsto_shift_cpow_zero (β := β) hβ (s := s + 1) (by simp; linarith); refine h.congr' ?_
      filter_upwards with n
      rw [show -(s + 1) = -s - 1 from by ring]
    have h2 : Tendsto (fun n : ℕ => ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ))) atTop
        (𝓝 (((1/6/2 : ℝ)) : ℂ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        show (((1/6/2 : ℝ)) : ℂ) = ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ)); rw [hconst n])
    have h3 : Tendsto (fun n : ℕ => (-s * (((B ((n:ℝ)) / 2 : ℝ)) : ℂ)) *
        ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have hm := (h2.const_mul (-s)).mul h1; simpa using hm
    refine h3.congr' ?_
    filter_upwards with n
    rw [hG]
  have hlim : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) i12 tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (0 - G N)) := by
    have := hGlim.sub_const (G N); refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim hlim2; have hGN : G N = -s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 := by rw [hG]; simp only [hconst N]; norm_num; ring
  have hsplit : ∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x)
      = (∫ x in Ioi (N:ℝ), F1 x) + s * (s + 1) / 2 * ∫ x in Ioi (N:ℝ), F2 x := by
    rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  rw [hsplit, hGN] at hval; have hF2e : (fun x => F2 x) = fun x => ((((Int.fract x) ^ 2 - Int.fract x + 1/6 : ℝ)) : ℂ) *
      ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [hF2]
  rw [hF2e] at hval
  linear_combination hval
private lemma hurwitzZeta_EM2_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 1 < s.re) (N : ℕ) : hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set f : ℝ → ℂ := fun x => ((((x + β : ℝ)) : ℂ)) ^ (-s) with hfdef; set f' : ℝ → ℂ := fun x => -s * ((((x + β : ℝ)) : ℂ)) ^ (-s - 1) with hf'def; set W : ℝ → ℂ := fun x => ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 with hWdef; have hs0 : (0:ℝ) < s.re := by linarith
  have hne : (-s) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hne1 : (-s - 1) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hNM : ∀ M : ℕ, N ≤ M → (N:ℝ) ≤ (M:ℝ) := fun M hM => by exact_mod_cast hM
  have hsum : HasSum (fun n : ℕ => f n) (hurwitzZeta (β : UnitAddCircle) s) := by
    have h := hasSum_hurwitzZeta_of_one_lt_re (a := β) (mem_Icc.mpr ⟨hβ0.le, hβ1⟩)
      (s := s) hs
    have hp : (fun n : ℕ => 1 / ((n : ℂ) + (β : ℂ)) ^ s) = fun n : ℕ => f n := by funext n; rw [hfdef]; show 1 / ((n : ℂ) + (β : ℂ)) ^ s = ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s); rw [Complex.cpow_neg, one_div]; congr 1; push_cast; ring
    rw [hp] at h; exact h
  have hL : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) atTop
      (𝓝 (hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, f n)) := by
    have h := hsum.tendsto_sum_nat.sub_const (∑ n ∈ Finset.range N, f n); refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [eq_comm, Finset.sum_Ico_eq_sub _ hM]
  have hxβ : ∀ x : ℝ, (N:ℝ) ≤ x → (0:ℝ) < x + β := by
    intro x hx; have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  have hderiv : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x := by intro x hx; rw [hfdef, hf'def]; exact hasDerivAt_shift_cpow (hxβ x hx).ne' hne
  have hcont_f : ∀ M : ℕ, N ≤ M → IntervalIntegrable f volume (N:ℝ) M := by intro M hM; refine ContinuousOn.intervalIntegrable ?_; intro x hx; rw [uIcc_of_le (hNM M hM)] at hx; exact (hderiv x hx.1).continuousAt.continuousWithinAt
  have hcont_f' : ∀ M : ℕ, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M := by intro M hM; refine ContinuousOn.intervalIntegrable ?_; intro x hx; rw [uIcc_of_le (hNM M hM)] at hx; rw [hf'def]; exact ((hasDerivAt_shift_cpow (hxβ x hx.1).ne' hne1).const_mul (-s)).continuousAt.continuousWithinAt
  have hWb : ∀ x : ℝ, ‖W x‖ ≤ 1/2 := by
    intro x; have h1 : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 = (((x - ⌊x⌋ - 1/2 : ℝ)) : ℂ) := by push_cast; ring
    have h2 : x - (⌊x⌋ : ℝ) - 1/2 = Int.fract x - 1/2 := by rw [Int.fract]
    rw [hWdef]; show ‖((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2‖ ≤ 1 / 2; rw [h1, h2, Complex.norm_real, Real.norm_eq_abs]; exact abs_fract_sub_half_le x
  have hWmeas : Measurable W := by
    have h1 : W = fun x => ((((Int.fract x : ℝ)) : ℂ)) - 1/2 := by funext x; rw [hWdef, Int.fract]; push_cast; ring
    rw [h1]; exact (Complex.measurable_ofReal.comp measurable_fract').sub measurable_const
  have hWmeas' : AEStronglyMeasurable W volume := hWmeas.aestronglyMeasurable; have hf'meas : Measurable f' := by rw [hf'def]; exact ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)).const_mul (-s)
  have hcont_W : ∀ M : ℕ, N ≤ M → IntervalIntegrable (fun x => W x * f' x) volume (N:ℝ) M := by
    intro M hM; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hNM M hM)]; refine MeasureTheory.Measure.integrableOn_of_bounded (by simp)
      (hWmeas.mul hf'meas).aestronglyMeasurable
      (M := 1/2 * (‖s‖ * (N + β) ^ (-s.re - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx; have hfb : ‖f' x‖ ≤ ‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1) := by
      rw [hf'def, norm_mul, norm_neg]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s); rw [Complex.norm_cpow_eq_rpow_re_of_pos (hxβ x (le_of_lt hx.1))]; have hz : -s.re - 1 ≤ 0 := by linarith [hs]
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
    intro M hM; refine sum_em (N := N) (f := f) (f' := f') (fun x hx => hderiv x hx)
      (fun M hM => hcont_f M hM) (fun M hM => hcont_f' M hM) (fun M hM => hcont_W M hM) M hM
  have hI1 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), f x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1))) := by
    have h := intervalIntegral_tendsto_integral_Ioi (N:ℝ)
      (integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith))
      tendsto_natCast_atTop_atTop
    rw [integral_Ioi_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith)] at h; exact h
  have hI2 : Tendsto (fun M : ℕ => (f N - f M)/2) atTop (𝓝 ((f N - 0)/2)) :=
    (tendsto_const_nhds.sub (tendsto_shift_cpow_zero hβ0 hs0)).div_const 2
  have hI3 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (∫ x in Ioi (N:ℝ), W x * f' x)) := by
    refine intervalIntegral_tendsto_integral_Ioi (N:ℝ) ?_ tendsto_natCast_atTop_atTop; have hbase : IntegrableOn (fun u : ℝ => ((((u + β : ℝ)) : ℂ)) ^ (-s - 1)) (Ioi (N:ℝ)) :=
      integrableOn_shift_cpow (N := (N:ℝ)) (by positivity) hβ0 (by simp; linarith)
    have hbd : IntegrableOn (fun u : ℝ => 1/2 * (‖s‖ * ‖((((u + β : ℝ)) : ℂ)) ^ (-s - 1)‖))
        (Ioi (N:ℝ)) :=
      (hbase.norm.const_mul ‖s‖).const_mul (1/2)
    refine hbd.mono' (hWmeas.mul hf'meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx; have hfb : ‖f' x‖ = ‖s‖ * ‖((((x + β : ℝ)) : ℂ)) ^ (-s - 1)‖ := by rw [hf'def, norm_mul, norm_neg]
    rw [norm_mul, hfb]; exact mul_le_mul_of_nonneg_right (hWb x) (by positivity)
  have hR : Tendsto (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1) + (f N - 0)/2
        + ∫ x in Ioi (N:ℝ), W x * f' x)) :=
    (hI1.add hI2).add hI3
  have heq : (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) =ᶠ[atTop] (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (hEM M hM).symm
  have hval := tendsto_nhds_unique hL (hR.congr' heq); have hIval : ∫ x in Ioi (N:ℝ), W x * f' x
      = s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [← ibp_fract_to_B2 (β := β) hβ0 N (s := s) hs0]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [hWdef, hf'def]; have hfr : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1/2 = (((Int.fract x - 1/2 : ℝ)) : ℂ) := by rw [Int.fract]; push_cast; ring
    rw [hfr]
  have hfN : f N = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) := rfl; rw [hIval, hfN, sub_zero] at hval; have harith : -(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1)
      = ((((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)) := by
    have e : -s + 1 = -(s - 1) := by ring
    rw [e, neg_div_neg_eq]; congr 1; ring
  rw [harith] at hval; simp only [hfdef] at hval
  linear_combination hval
private lemma integrableOn_shift_rpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) : IntegrableOn (fun u : ℝ => (u + β) ^ a) (Ioi N) := by have h := integrableOn_shift_cpow (N := N) hN hβ (c := (a : ℂ)) (by simpa using ha); have h2 : IntegrableOn (fun u : ℝ => ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖) (Ioi N) := h.norm; refine h2.congr_fun ?_ measurableSet_Ioi; intro u hu; rw [mem_Ioi] at hu; show ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖ = (u + β) ^ a; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN] : (0:ℝ) < u + β)]; simp
private lemma integral_Ioi_shift_rpow {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) : ∫ u in Ioi N, (u + β) ^ a = -((N + β) ^ (a + 1)) / (a + 1) := by
  have hNβ : (0:ℝ) < N + β := by linarith
  have hL : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (∫ u in Ioi (N:ℝ), (u + β) ^ a)) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) (integrableOn_shift_rpow hN hβ ha)
      tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (-((N + β) ^ (a + 1)) / (a + 1))) := by
    have h1 : ∀ M : ℕ, ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a
        = ∫ t in (N + β)..((M:ℝ) + β), t ^ a := by
      intro M; have := intervalIntegral.integral_comp_add_right (f := fun t : ℝ => t ^ a) (a := (N:ℝ))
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
private lemma norm_B2_integral_le {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) : ‖∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))‖ ≤ 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hNβ : (0:ℝ) < (N:ℝ) + β := by linarith
  have hexp : -s.re - 2 < -1 := by linarith
  have hdomInt : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
    (integrableOn_shift_rpow hN0 hβ hexp).const_mul _
  have hval : ∫ u in Ioi (N:ℝ), (1/6) * (u + β) ^ (-s.re - 2)
      = 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [integral_const_mul, integral_Ioi_shift_rpow hN0 hβ hexp]; have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]; have h1 : s.re + 1 ≠ 0 := by linarith
    have h3 : -s.re - 1 = -(s.re + 1) := by ring
    rw [h3, neg_div_neg_eq]; ring
  rw [← hval]; set f : ℝ → ℂ := fun u => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) with hf
  have hnn : ∀ u ∈ Ioi (N:ℝ), ‖f u‖ = |(Int.fract u) ^ 2 - Int.fract u + 1/6| * (u + β) ^ (-s.re - 2) := by intro u hu; rw [mem_Ioi] at hu; rw [hf]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN0] : (0:ℝ) < u + β)]; simp
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hf]; refine Measurable.aestronglyMeasurable ?_; exact (((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))).norm
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))),
      ‖f u‖ ≤ (1/6) * (u + β) ^ (-s.re - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu; rw [hnn u (mem_Ioi.mpr hu)]; have h1 := abs_B2_le u; have h2 : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (by linarith) _; nlinarith
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N:ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N:ℝ), f u‖ ≤ ∫ u in Ioi (N:ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle
private lemma rpow_le_two {t a a1 a2 : ℝ} (ht : 0 < t) (h1 : a ≤ a1) (h2 : a2 ≤ a) : t ^ a ≤ t ^ a1 + t ^ a2 := by
  have hpos1 : (0:ℝ) ≤ t ^ a1 := le_of_lt (Real.rpow_pos_of_pos ht _); have hpos2 : (0:ℝ) ≤ t ^ a2 := le_of_lt (Real.rpow_pos_of_pos ht _); rcases le_total 1 t with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge ht h h2
    linarith
private lemma abs_log_le_rpow {t dd : ℝ} (ht : 0 < t) (hdd : 0 < dd) : |Real.log t| ≤ (t ^ dd + t ^ (-dd)) / dd := by
  have hp1 : (0:ℝ) < t ^ dd := Real.rpow_pos_of_pos ht _; have hp2 : (0:ℝ) < t ^ (-dd) := Real.rpow_pos_of_pos ht _; rcases le_total 1 t with h | h
  · have hlog := Real.log_le_rpow_div (le_of_lt ht) hdd
    rw [abs_of_nonneg (Real.log_nonneg h)]; have : 0 < t ^ dd / dd := by positivity
    have h3 : t ^ dd / dd ≤ (t ^ dd + t ^ (-dd)) / dd := by rw [div_le_div_iff_of_pos_right hdd]; linarith
    linarith
  · have hlog : Real.log (1/t) ≤ (1/t) ^ dd / dd :=
      Real.log_le_rpow_div (by positivity) hdd
    have h1t : Real.log (1/t) = -Real.log t := by rw [Real.log_div one_ne_zero (ne_of_gt ht), Real.log_one]; ring
    have h2 : (1/t) ^ dd = t ^ (-dd) := by rw [Real.div_rpow (by norm_num) (le_of_lt ht), Real.one_rpow]; rw [Real.rpow_neg (le_of_lt ht), one_div]
    rw [h1t, h2] at hlog; rw [abs_of_nonpos (Real.log_nonpos (le_of_lt ht) h)]; have h4 : (t ^ (-dd)) / dd ≤ (t ^ dd + t ^ (-dd)) / dd := by rw [div_le_div_iff_of_pos_right hdd]; linarith
    linarith
private lemma hasDerivAt_B2_integral {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) : HasDerivAt (fun z : ℂ => ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2))) (∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))) s := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  set dd : ℝ := (s.re + 1) / 8 with hdddef; have hdd : 0 < dd := by rw [hdddef]; linarith
  have e1 : 2 * dd - s.re - 2 < -1 := by rw [hdddef]; linarith
  have e2 : -s.re - 2 < -1 := by linarith
  have e3 : -2 * dd - s.re - 2 < -1 := by rw [hdddef]; linarith
  set bound : ℝ → ℝ := fun u => (1/6) / dd *
    ((u + β) ^ (2 * dd - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * dd - s.re - 2))
    with hbound
  have hboundint : IntegrableOn bound (Ioi (N:ℝ)) := by rw [hbound]; have h1 := integrableOn_shift_rpow hN0 hβ e1; have h2 := integrableOn_shift_rpow hN0 hβ e2; have h3 := integrableOn_shift_rpow hN0 hβ e3; exact ((h1.add (h2.const_mul 2)).add h3).const_mul _
  set F : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2))
    with hF
  set F' : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hF'
  have hxβ : ∀ u ∈ Ioi (N:ℝ), (0:ℝ) < u + β := by intro u hu; rw [mem_Ioi] at hu; linarith
  have hmeasBase : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi (N:ℝ))) := by
    intro z; refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp
      (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))
  have hmeasF' : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hF']; refine Measurable.aestronglyMeasurable ?_; have hB2 : Measurable fun u : ℝ => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) :=
      Complex.measurable_ofReal.comp
        (((measurable_fract'.pow_const 2).sub measurable_fract').add_const _)
    have hl : Measurable fun u : ℝ => (-(((Real.log (u + β) : ℝ)) : ℂ)) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hc : Measurable fun u : ℝ => (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact (hB2.mul hl).mul hc
  have hFint : IntegrableOn (F s) (Ioi (N:ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
      (integrableOn_shift_rpow hN0 hβ e2).const_mul _
    refine hdom.mono' (hmeasBase s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := hxβ u hu; have hB := abs_B2_le u; rw [hF]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hu']; have hpos : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (le_of_lt hu') _; exact mul_le_mul_of_nonneg_right hB hpos
  have hbdd : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; have ht : (0:ℝ) < u + β := hu'; have hzdd : ‖z - s‖ < dd := by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
    have hre : |z.re - s.re| < dd := by have := Complex.abs_re_le_norm (z - s); simp only [sub_re] at this; linarith
    rw [abs_lt] at hre; have hza : -z.re - 2 ≤ -s.re - 2 + dd := by linarith [hre.1]
    have hzb : -s.re - 2 - dd ≤ -z.re - 2 := by linarith [hre.2]
    have hlogb := abs_log_le_rpow ht hdd; have hnorm : ‖((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)‖ = (u + β) ^ (-z.re - 2) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    rw [hF']; simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; rw [hnorm]; have hB := abs_B2_le u; have h1 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd * (u + β) ^ (-z.re - 2) := by
      have h2 : (0:ℝ) ≤ (u + β) ^ (-z.re - 2) := Real.rpow_nonneg (le_of_lt ht) _; have h3 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
          ≤ (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by
        have h4 : (0:ℝ) < (u + β) ^ dd + (u + β) ^ (-dd) := by have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); linarith
        calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
            ≤ (1/6) * |Real.log (u + β)| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
          _ ≤ (1/6) * (((u + β) ^ dd + (u + β) ^ (-dd)) / dd) := by exact mul_le_mul_of_nonneg_left hlogb (by norm_num)
          _ = (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by ring
      exact mul_le_mul_of_nonneg_right h3 h2
    have h5 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd) :=
      rpow_le_two ht hza hzb
    have hsplit : ((u + β) ^ dd + (u + β) ^ (-dd)) * ((u + β) ^ (-s.re - 2 + dd)
        + (u + β) ^ (-s.re - 2 - dd))
        = (u + β) ^ (2 * dd - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * dd - s.re - 2) := by
      rw [add_mul, mul_add, mul_add]; have ha : ∀ (a b : ℝ), (u + β) ^ a * (u + β) ^ b = (u + β) ^ (a + b) := fun a b =>
        (Real.rpow_add ht a b).symm
      rw [ha, ha, ha, ha]; have c1 : dd + (-s.re - 2 + dd) = 2 * dd - s.re - 2 := by ring
      have c2 : dd + (-s.re - 2 - dd) = -s.re - 2 := by ring
      have c3 : -dd + (-s.re - 2 + dd) = -s.re - 2 := by ring
      have c4 : -dd + (-s.re - 2 - dd) = -2 * dd - s.re - 2 := by ring
      rw [c1, c2, c3, c4]; ring
    have h6 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd) := h5
    calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ ((1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) * (u + β) ^ (-z.re - 2) := h1
      _ ≤ ((1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) *
            ((u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd)) := by
          refine mul_le_mul_of_nonneg_left h6 ?_; have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); have := Real.rpow_pos_of_pos ht (-z.re - 2); positivity
      _ = bound u := by
          rw [hbound]
          linear_combination ((1/6)/dd) * hsplit
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd,
      HasDerivAt (fun z : ℂ => F z u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; set C : ℂ := ((((u : ℝ) + β : ℝ)) : ℂ) with hCdef; set Bv : ℂ := ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) with hBvdef; set Lg : ℂ := ((Real.log (u + β) : ℝ) : ℂ) with hLgdef; have hCne : C ≠ 0 := by rw [hCdef]; simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hu'
    have h1 : HasDerivAt (fun z : ℂ => (-z - 2)) (-1) z := by simpa using (hasDerivAt_id z).neg.sub_const 2
    have hlogc : Complex.log C = Lg := by rw [hCdef, hLgdef, ← Complex.ofReal_log (le_of_lt hu')]
    have h2 : HasDerivAt (fun z : ℂ => C ^ (-z - 2)) ((-1) * C ^ (-z - 2) * Lg) z := by have hh := HasDerivAt.const_cpow (c := C) h1 (Or.inl hCne); rw [hlogc] at hh; simpa [mul_comm, mul_assoc, mul_left_comm] using hh
    have h3 : HasDerivAt (fun z : ℂ => Bv * C ^ (-z - 2)) (Bv * ((-1) * C ^ (-z - 2) * Lg)) z :=
      h2.const_mul _
    have e1 : (fun z : ℂ => Bv * C ^ (-z - 2)) = (fun z : ℂ => F z u) := by funext w; simp only [hF, hCdef, hBvdef]
    have e2 : Bv * ((-1) * C ^ (-z - 2) * Lg) = F' z u := by simp only [hF', hCdef, hBvdef, hLgdef]; ring
    rw [e1, e2] at h3; exact h3
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s dd) (bound := bound)
    (μ := volume.restrict (Ioi (N:ℝ)))
    (Metric.ball_mem_nhds s hdd) (Eventually.of_forall hmeasBase) hFint hmeasF' hbdd
    hboundint hdiff
  exact hmain.2
private lemma isPreconnected_re_gt_punctured : IsPreconnected ({z : ℂ | -1 < z.re} \ {(1:ℂ)}) := by
  have hA : Convex ℝ ({z : ℂ | 1 < z.re}) := (convex_Ioi (1:ℝ)).linear_preimage Complex.reLm; have hB : Convex ℝ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)
  have hC : Convex ℝ ({z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
  have hp1 : (2 + Complex.I) ∈ ({z : ℂ | 1 < z.re}) := by simp only [mem_ofPred_eq, add_re, Complex.I_re, Complex.ofReal_re, add_zero]; norm_num
  have hp2 : (2 + Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) := by
    simp only [mem_ofPred_eq, add_re, add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, zero_add]
    norm_num
  have hAB : IsPreconnected ({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    hA.isPreconnected.union' ⟨2 + Complex.I, hp1, hp2⟩ hB.isPreconnected
  have hq1 : (2 - Complex.I) ∈ (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})) := by left; simp only [mem_ofPred_eq, sub_re, Complex.I_re, Complex.ofReal_re, sub_zero]; norm_num
  have hq2 : (2 - Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ z.im < 0}) := by
    simp only [mem_ofPred_eq, sub_re, sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, zero_sub]
    norm_num
  have hT : IsPreconnected (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})
      ∪ {z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    hAB.union' ⟨2 - Complex.I, hq1, hq2⟩ hC.isPreconnected
  refine hT.subset_closure ?_ ?_
  · intro z hzT
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; rcases hzT with (hz | hz) | hz
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith, by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
  · -- every point of the punctured half-plane is a limit of points of `T`
    intro z hz; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff] at hz; obtain ⟨hz1, hz2⟩ := hz; rw [Metric.mem_closure_iff]; intro ε hε; set dd : ℝ := if z.im + ε/2 = 0 then ε/3 else ε/2 with hdd; have hddpos : 0 < dd := by
      rw [hdd]; split_ifs with h
      · linarith
      · linarith
    have hddlt : dd < ε := by
      rw [hdd]; split_ifs with h
      · linarith
      · linarith
    have hddne : z.im + dd ≠ 0 := by
      rw [hdd]; split_ifs with h
      · intro h'; linarith
      · exact h
    refine ⟨z + Complex.I * ((dd : ℝ) : ℂ), ?_, ?_⟩
    · -- the perturbed point lies in `T`
      have him : (z + Complex.I * ((dd : ℝ) : ℂ)).im = z.im + dd := by simp [Complex.add_im, Complex.mul_im]
      have hre : (z + Complex.I * ((dd : ℝ) : ℂ)).re = z.re := by simp [Complex.add_re, Complex.mul_re]
      have him0 : (z + Complex.I * ((dd : ℝ) : ℂ)).im ≠ 0 := by rw [him]; exact hddne
      by_cases hbig : 1 < (z + Complex.I * ((dd : ℝ) : ℂ)).re
      · exact Or.inl (Or.inl hbig)
      · rcases lt_or_gt_of_ne him0 with hneg | hpos
        · exact Or.inr ⟨by rw [hre]; exact hz1, him ▸ hneg⟩
        · exact Or.inl (Or.inr ⟨by rw [hre]; exact hz1, him ▸ hpos⟩)
    · rw [dist_eq_norm]
      have hz' : z - (z + Complex.I * ((dd : ℝ) : ℂ)) = -(Complex.I * ((dd : ℝ) : ℂ)) := by ring
      rw [hz', norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hddpos]
      exact hddlt
private lemma hurwitzZeta_EM2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set A : ℂ := ((((N : ℝ) + β : ℝ)) : ℂ) with hA; set J : ℂ → ℂ := fun z => ∫ u in Ioi (N:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hJ
  set Sm : ℂ → ℂ := fun z => ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-z)) with hSm; set G : ℂ → ℂ := fun z => (Sm z + A ^ (1 - z) / (z - 1)) + A ^ (-z) / 2
    + (z * A ^ (-z - 1) / 12 - z * (z + 1) / 2 * J z) with hG
  set U : Set ℂ := {z : ℂ | -1 < z.re} \ {(1:ℂ)} with hU; have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hUconn : IsPreconnected U := by rw [hU]; exact isPreconnected_re_gt_punctured
  have hcne : ∀ n : ℕ, ((((n : ℝ) + β : ℝ)) : ℂ) ≠ 0 := by
    intro n; rw [ne_eq, Complex.ofReal_eq_zero]; have : (0:ℝ) ≤ (n:ℝ) := by positivity
    linarith
  have hA0 : A ≠ 0 := by
    rw [hA]; have hpos : (0:ℝ) < (N:ℝ) + β := by
      have : (0:ℝ) ≤ (N:ℝ) := by positivity
      linarith
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hSmdiff : Differentiable ℂ Sm := by rw [hSm]; refine Differentiable.fun_sum ?_; intro n _; refine fun z => ?_; exact (HasDerivAt.const_cpow (hasDerivAt_neg' z) (Or.inl (hcne n))).differentiableAt
  have hFan : AnalyticOnNhd ℂ (fun z => hurwitzZeta (β : UnitAddCircle) z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUopen; intro z hz; have hz1 : z ≠ 1 := by intro h; rw [h] at hz; exact hz.2 (by simp)
    exact (differentiableAt_hurwitzZeta _ hz1).differentiableWithinAt
  have hGan : AnalyticOnNhd ℂ G U := by
    rw [hG]; refine DifferentiableOn.analyticOnNhd ?_ hUopen; intro z hz; have hz1 : z ≠ 1 := by intro h; rw [h] at hz; exact hz.2 (by simp)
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
  have hEq : ∀ z : ℂ, 1 < z.re → hurwitzZeta (β : UnitAddCircle) z = G z := by
    intro z hz; have hgt := hurwitzZeta_EM2_gt_one hβ0 hβ1 hz N; rw [hG, hSm, hJ, hA]
    linear_combination hgt
  have hmem : ∀ᶠ z in 𝓝 (2:ℂ), hurwitzZeta (β : UnitAddCircle) z = G z := by
    have hop : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hop] with z hz
    exact hEq z hz
  have h2mem : (2:ℂ) ∈ U := by rw [hU]; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; exact ⟨by norm_num, by intro h; norm_num at h⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFan hGan hUconn h2mem hmem; have hsmem : s ∈ U := by rw [hU]; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; exact ⟨by linarith, h1⟩
  have hval := heqOn hsmem; rw [hG, hSm, hJ, hA] at hval; have hval' : hurwitzZeta (β : UnitAddCircle) s = G s := hval; rw [hval']; ring
private lemma EM2_bound_term {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : ‖hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s))) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (((N : ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have h := hurwitzZeta_EM2 hβ0 hβ1 hs h1 N; have hEq : hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N,
        (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)))
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = -(s * (s + 1) / 2) * ∫ u in Ioi (N:ℝ),
          ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    linear_combination h
  rw [hEq, norm_mul, norm_neg]; have hJ := norm_B2_integral_le (β := β) hβ0 N (s := s) (by linarith); refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (le_of_eq ?_); rw [norm_div, norm_mul, Complex.norm_ofNat]; ring
private lemma sum_ZMod_eq_sum_Icc (χ : DirichletCharacter ℂ q) (s : ℂ) : (∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) = ∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s := by
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_univ _
  · -- injectivity on `Icc 1 q`
    intro a1 ha1 a2 ha2 heq; simp only [Finset.mem_Icc] at ha1 ha2; have hmod : a1 % q = a2 % q := by rw [← ZMod.val_natCast q a1, ← ZMod.val_natCast q a2, heq]
    have key : ∀ (a : ℕ), 1 ≤ a → a ≤ q → ∀ (b : ℕ), 1 ≤ b → b ≤ q → a % q = b % q → a = b := by
      intro a ha1' ha2' b hb1' hb2' h; rcases eq_or_lt_of_le ha2' with haq | halt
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
    intro b _; rcases eq_or_ne b 0 with hb | hb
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
    intro a ha; simp only [Finset.mem_Icc] at ha; congr 2; rw [ZMod.toAddCircle_apply]; rcases eq_or_lt_of_le ha.2 with hq | hlt
    · rw [hq, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div]
      have h1' : ((q : ℝ) / q) = 1 := by rw [div_self]; exact_mod_cast NeZero.ne q
      rw [h1', AddCircle.coe_period]; simp
    · rw [ZMod.val_cast_of_lt hlt]
private lemma LFunction_eq_sum_Icc (χ : DirichletCharacter ℂ q) (s : ℂ) : DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s := by rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_ZMod_eq_sum_Icc]
/-- Helper: Euler Maclaurin with two Bernoulli terms for the Hurwitz zeta functions of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Davenport Chapter 9, Edwards Chapter 6, Titchmarsh
display 2.1.5 shifted by `a/q`, with the remainder bound from `|B₂| ≤ 1/6`, the shifted analogue
of `Feed1122ZetaLowBox.riemannZeta_eq_EM2` and `norm_EM2_int_le`. Class MEDIUM. -/
private theorem LFunction_EM2_bound (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) + ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 + s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [LFunction_eq_sum_Icc, ← mul_sub, norm_mul]; have hnorm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; ring]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  rw [hnorm]; have hsplit : (∑ a ∈ Finset.Icc 1 q,
        χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
      (∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))
      = ∑ a ∈ Finset.Icc 1 q, χ a * (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl ?_; intro a ha; ring
  rw [hsplit]; have hcast : ∀ (a n : ℕ), ((n : ℂ) + (a : ℂ) / q) = (((((n : ℝ) + (a : ℝ) / q : ℝ)) : ℂ)) := by
    intro a n; have h1 : ((a : ℂ)) = (((a : ℝ)) : ℂ) := by push_cast; ring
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
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_); intro a ha; simp only [Finset.mem_Icc] at ha; have hβ0 : (0:ℝ) < (a:ℝ)/q := by
      have : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
      positivity
    have hβ1 : (a:ℝ)/q ≤ 1 := by rw [div_le_one hq0]; exact_mod_cast ha.2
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
    rw [norm_mul, hconv]; exact mul_le_mul_of_nonneg_left (EM2_bound_term hβ0 hβ1 hs h1 N) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans (le_of_eq ?_); rw [Finset.mul_sum]; rw [Finset.sum_congr rfl (fun a ha => by ring : ∀ a ∈ Finset.Icc 1 q,
    (q : ℝ) ^ (-s.re) * (‖χ a‖ * (‖s‖ * ‖s + 1‖ / 12 *
        (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)))
      = ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
          (‖χ a‖ * (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1))) / (s.re + 1))]
  rw [← Finset.sum_div, Finset.mul_sum]
private theorem one6_no_primitive_two (χ : DirichletCharacter ℂ q) (hq : q = 2) : ¬ χ.IsPrimitive := by
  subst hq; intro hp; have hu : ∀ a : (ZMod 2)ˣ, a = 1 := by decide
  have h1 : χ = 1 := by ext a; rw [hu a]; simp
  have hc : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1; rw [DirichletCharacter.isPrimitive_def, hc] at hp; omega
/-- Helper: modulus `6` case of the conductor block `2` to `6`, the fact that every Dirichlet
character modulo `6` factors through `ZMod 3`, since `(ZMod 6)ˣ → (ZMod 3)ˣ` is a bijection, so
its conductor divides `3` and no character modulo `6` is primitive. Class MEDIUM: finite
group facts about `(ZMod 6)ˣ` and `DirichletCharacter.FactorsThrough`. -/
private theorem one6_no_primitive_six (χ : DirichletCharacter ℂ q) (hq : q = 6) : ¬ χ.IsPrimitive := by
  subst hq; intro hp; have hd : (3 : ℕ) ∣ 6 := by decide
  have htab : ∀ y z : ZMod 6, y * z = 1 → y = 1 ∨ y = -1 := by decide
  have hker : (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker := by
    intro x hx; have hx' : ZMod.castHom hd (ZMod 3) (x : ZMod 6) = 1 := by rw [ZMod.castHom_apply, ← ZMod.unitsMap_val hd x, (MonoidHom.mem_ker).mp hx]; rfl
    have hx1 : x = 1 := by
      rcases htab _ _ x.mul_inv with h | h
      · exact Units.ext h
      · rw [h, map_neg, map_one] at hx'
        exact absurd hx' (by decide)
    rw [hx1]; exact one_mem _
  have hf : χ.FactorsThrough 3 :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr hker
  have hc : χ.conductor ∣ 3 :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mp hf
  have hc3 : χ.conductor ≤ 3 := Nat.le_of_dvd (by norm_num) hc; rw [DirichletCharacter.isPrimitive_def] at hp; omega
open Complex
open Complex
private lemma pair_mul_toC (z w : ℚ × ℚ) : (((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) + ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  have h1 : ((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) = (z.1:ℂ)*(w.1:ℂ) - (z.2:ℂ)*(w.2:ℂ) := by push_cast; ring
  have h2 : ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) = (z.1:ℂ)*(w.2:ℂ) + (z.2:ℂ)*(w.1:ℂ) := by push_cast; ring
  rw [h1, h2]; ring_nf; simp [Complex.I_sq]; ring
private lemma pair_add_toC (z w : ℚ × ℚ) : (((z.1 + w.1 : ℚ) : ℂ) + ((z.2 + w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) + ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_sub_toC (z w : ℚ × ℚ) : (((z.1 - w.1 : ℚ) : ℂ) + ((z.2 - w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_scale_toC (r : ℚ) (z : ℚ × ℚ) : (((r*z.1 : ℚ) : ℂ) + ((r*z.2 : ℚ) : ℂ) * Complex.I) = (r : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) := by push_cast; ring
private lemma pair_pow_toC (z : ℚ × ℚ) (n : ℕ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    (((gpow z n).1 : ℂ) + ((gpow z n).2 : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))^n := by
  dsimp only; induction n with
  | zero => norm_num
  | succ n ih =>
    simp only []; rw [pair_mul_toC]; rw [ih, pow_succ]; ring
private lemma log_series_error {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    |Real.log n - (l : ℝ)| ≤ 1 / 10000000 := by
  let b := Nat.clog 2 n; let x : ℚ := 1 - (n : ℚ) / 2^b; let u : ℚ := b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9; change |Real.log n - (l : ℝ)| ≤ 1 / 10000000; have htab : ∀ j : Fin 513, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2^(Nat.clog 2 j.val) ∧
      2^(Nat.clog 2 j.val) ≤ 2*j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, by omega⟩ hn; change b ≤ 9 at hb; change n ≤ 2^b at hl; change 2^b ≤ 2*n at hh; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2^b := by exact_mod_cast hl
  have hbh : (2 : ℝ)^b ≤ 2*n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2^b := by simp [x]
  have hx0 : 0 ≤ (x : ℝ) := by rw [hxr]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbl)
  have hx2 : (x : ℝ) ≤ 1 / 2 := by rw [hxr]; have : (1/2 : ℝ) ≤ n / 2^b := (le_div_iff₀ (by positivity)).mpr (by linarith); linarith
  have he := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ))
    (by rw [abs_of_nonneg hx0]; linarith) 30
  rw [abs_of_nonneg hx0] at he; have he' : ((x : ℝ) ^ 31) / (1 - (x : ℝ)) ≤ 1 / 100000000 := by apply (div_le_iff₀ (by linarith)).mpr; have hp := pow_le_pow_left₀ hx0 hx2 31; norm_num at hp; linarith
  have heq : Real.log (1 - (x : ℝ)) = Real.log n - b * Real.log 2 := by rw [hxr, sub_sub_cancel, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  rw [heq] at he; have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10:ℚ)^9*u); have hfloor' := Int.lt_floor_add_one ((10:ℚ)^9*u); have hround : l ≤ u ∧ u < l + 1 / 10^9 := by
    dsimp only [l]; constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (l : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (l : ℝ) + 1 / 10^9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < ((l + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi; exact hi
  obtain ⟨hlo, hup⟩ := abs_le.mp (he.trans he'); have h2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b); have h2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b); rw [abs_le]; constructor <;> linarith [hround'.1, hround'.2, Nat.cast_nonneg (α := ℝ) b]
private lemma logC_eq_series_check (n : ℕ) (hn2 : 2 ≤ n) (hn19 : n ≤ 19) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    let logC : ℕ → ℚ := fun n =>
      if n = 1 then 0
      else if n = 2 then (34657359:ℚ)/(50000000)
      else if n = 3 then (1098612287:ℚ)/(1000000000)
      else if n = 4 then (34657359:ℚ)/(25000000)
      else if n = 5 then (160943791:ℚ)/(100000000)
      else if n = 6 then (1791759467:ℚ)/(1000000000)
      else if n = 7 then (1945910147:ℚ)/(1000000000)
      else if n = 8 then (103972077:ℚ)/(50000000)
      else if n = 9 then (87888983:ℚ)/(40000000)
      else if n = 10 then (230258509:ℚ)/(100000000)
      else if n = 11 then (239789527:ℚ)/(100000000)
      else if n = 12 then (2484906647:ℚ)/(1000000000)
      else if n = 13 then (512989871:ℚ)/(200000000)
      else if n = 14 then (2639057327:ℚ)/(1000000000)
      else if n = 15 then (1354025099:ℚ)/(500000000)
      else if n = 16 then (34657359:ℚ)/(12500000)
      else if n = 17 then (2833213341:ℚ)/(1000000000)
      else if n = 18 then (578074351:ℚ)/(200000000)
      else if n = 19 then (46006859:ℚ)/(15625000)
      else 0
    l = logC n := by
  interval_cases n <;> decide +kernel
private theorem logC_bound (n : ℕ) (hn2 : 2 ≤ n) (hn19 : n ≤ 19) : |Real.log n - (((fun n : ℕ => if n = 1 then 0 else if n = 2 then (34657359:ℚ)/(50000000) else if n = 3 then (1098612287:ℚ)/(1000000000) else if n = 4 then (34657359:ℚ)/(25000000) else if n = 5 then (160943791:ℚ)/(100000000) else if n = 6 then (1791759467:ℚ)/(1000000000) else if n = 7 then (1945910147:ℚ)/(1000000000) else if n = 8 then (103972077:ℚ)/(50000000) else if n = 9 then (87888983:ℚ)/(40000000) else if n = 10 then (230258509:ℚ)/(100000000) else if n = 11 then (239789527:ℚ)/(100000000) else if n = 12 then (2484906647:ℚ)/(1000000000) else if n = 13 then (512989871:ℚ)/(200000000) else if n = 14 then (2639057327:ℚ)/(1000000000) else if n = 15 then (1354025099:ℚ)/(500000000) else if n = 16 then (34657359:ℚ)/(12500000) else if n = 17 then (2833213341:ℚ)/(1000000000) else if n = 18 then (578074351:ℚ)/(200000000) else if n = 19 then (46006859:ℚ)/(15625000) else 0) n : ℚ) : ℝ)| ≤ 1 / 100000 := by have h1 := log_series_error (n := n) (by omega) (by omega); have h2 := logC_eq_series_check n hn2 hn19; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma round6_coord (u : ℚ) : |(u : ℝ) - (((⌊(10:ℚ)^6 * u⌋ : ℚ) / (10:ℚ)^6 : ℚ) : ℝ)| ≤ 1 / 1000000 := by
  let r : ℚ := (⌊(10:ℚ)^6 * u⌋ : ℚ) / (10:ℚ)^6; change |(u : ℝ) - (r : ℝ)| ≤ 1 / 1000000; have hl : r ≤ u := by dsimp only [r]; apply (div_le_iff₀ (by norm_num : (0:ℚ) < (10:ℚ)^6)).mpr; rw [mul_comm u]; exact Int.floor_le _
  have hh : u < r + (1:ℚ) / 1000000 := by
    dsimp only [r]; have h := Int.lt_floor_add_one ((10:ℚ)^6 * u); have h' : (10:ℚ)^6 * u < (⌊(10:ℚ)^6 * u⌋ : ℚ) + 1 := by exact_mod_cast h
    rw [← sub_pos] at h' ⊢; have hd : (0:ℚ) < (10:ℚ)^6 := by norm_num
    field_simp [hd]; nlinarith [h']
  have hl' : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hl
  have hh' : (u : ℝ) < (r : ℝ) + 1 / 1000000 := by
    have hcast : ((r + (1:ℚ) / 1000000 : ℚ) : ℝ) = (r : ℝ) + 1 / 1000000 := by push_cast; ring
    rw [← hcast]; exact_mod_cast hh
  have hu : (0:ℝ) ≤ (u:ℝ) - (r:ℝ) := by linarith
  rw [abs_of_nonneg hu]; linarith
private lemma round6_pair_error (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((⌊(10:ℚ)^6 * z.1⌋ : ℚ) / (10:ℚ)^6 : ℚ) : ℂ) + (((⌊(10:ℚ)^6 * z.2⌋ : ℚ) / (10:ℚ)^6 : ℚ) : ℂ) * Complex.I))‖ ≤ 2 / 1000000 := by
  let r1 : ℚ := (⌊(10:ℚ)^6 * z.1⌋ : ℚ) / (10:ℚ)^6; let r2 : ℚ := (⌊(10:ℚ)^6 * z.2⌋ : ℚ) / (10:ℚ)^6; change ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I))‖ ≤ 2 / 1000000; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).re =
      (z.1 : ℝ) - (r1 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).im =
      (z.2 : ℝ) - (r2 : ℝ) := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hre, him]; have h1 := round6_coord z.1; have h2 := round6_coord z.2; change |(z.1:ℝ) - (r1:ℝ)| ≤ _ at h1; change |(z.2:ℝ) - (r2:ℝ)| ≤ _ at h2; linarith
private lemma exp_483_le : Real.exp (483 / 1000 : ℝ) ≤ 5 / 3 := by
  have h := Real.exp_bound (x := (483 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide); rw [abs_le] at h; have hsum_eq : (∑ m ∈ Finset.range 5, (483 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 + 483/1000 + (483/1000)^2/2 + (483/1000)^3/6 + (483/1000)^4/24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum : (∑ m ∈ Finset.range 5, (483 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) ≤ 166 / 100 := by rw [hsum_eq]; norm_num
  have hcoefb : (((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) = 1 / 100 := by norm_num [Nat.factorial]
  have hpow : |(483 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) ≤ 1 / 1500 := by
    rw [hcoefb]; norm_num
  have h2 := h.2; rw [show (∑ m ∈ Finset.range 5, (483 / 1000 : ℝ) ^ m / (↑m.factorial : ℝ)) =
      ∑ m ∈ Finset.range 5, (483 / 1000 : ℝ) ^ m / ((m.factorial : ℕ) : ℝ) from rfl] at h2
  have hbr : (483 / 1000 : ℝ) ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) =
      |(483 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) := by
    rw [abs_of_nonneg (by norm_num)]
  linarith [h2, hsum, hpow, hbr]
private lemma norm_exp_neg_mul_le (w : ℂ) (l : ℝ) (hw : ‖w‖ ≤ 161 / 1000) (hl3 : |l| ≤ 3) : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := by
  rw [Complex.norm_exp]; have hre : (-w * (l : ℂ)).re ≤ ‖w‖ * |l| := by have h1 := Complex.re_le_norm (-w * (l : ℂ)); rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
  have h2 : ‖w‖ * |l| ≤ 161 / 1000 * 3 := by have := abs_nonneg l; nlinarith [norm_nonneg w]
  calc Real.exp (-w * (l : ℂ)).re ≤ Real.exp (‖w‖ * |l|) := Real.exp_le_exp.mpr hre
    _ ≤ Real.exp (483 / 1000 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 5 / 3 := exp_483_le
private lemma exp_poly_error (z : ℂ) (hz : ‖z‖ ≤ 483 / 1000) : ‖Complex.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ)‖ ≤ 1 / 3500 := by
  have h := Complex.exp_bound (x := z) (by linarith) (n := 9) (by decide); refine h.trans ?_; have hzpow : ‖z‖ ^ 9 ≤ (483 / 1000 : ℝ) ^ 9 := by exact pow_le_pow_left₀ (norm_nonneg z) hz 9
  have hcoef : ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹))) ≤ 1 / 300000 := by norm_num [Nat.factorial]
  calc ‖z‖ ^ 9 * ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹)))
      ≤ (483 / 1000 : ℝ) ^ 9 * (1 / 300000) := by exact mul_le_mul hzpow hcoef (by positivity) (by positivity)
    _ ≤ 1 / 3500 := by norm_num
private lemma exp_lip_le (w : ℂ) (lb l : ℝ) (hw : ‖w‖ ≤ 161 / 1000) (hl : |lb - l| ≤ 1 / 100000) (hl3 : |l| ≤ 3) : ‖Complex.exp (-w * (lb : ℂ)) - Complex.exp (-w * (l : ℂ))‖ ≤ 1 / 100000 := by
  set z0 : ℂ := -w * (l : ℂ); set z1 : ℂ := -w * (lb : ℂ); have hzd : ‖z1 - z0‖ ≤ 161 / 1000 * (1 / 100000) := by
    have e : z1 - z0 = -w * ((lb - l : ℝ) : ℂ) := by simp only [z0, z1, Complex.ofReal_sub]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hw hl (abs_nonneg _) (by norm_num)
  have hclose : ‖z1 - z0‖ < 1 := by linarith
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl z0 z1 hclose; have hz0 : ‖Complex.exp z0‖ ≤ 5 / 3 := norm_exp_neg_mul_le w l hw hl3; have hbound : ‖Complex.exp z1 - Complex.exp z0‖ ≤
      (1 + 1) * (5 / 3) * (161 / 1000 * (1 / 100000)) := by
    refine hdiff.trans ?_; have hz0non : 0 ≤ ‖Complex.exp z0‖ := norm_nonneg _; have hdist : 0 ≤ ‖z1 - z0‖ := norm_nonneg _
    calc (1 + 1) * ‖Complex.exp z0‖ * ‖z1 - z0‖
        ≤ (1 + 1) * (5 / 3) * (161 / 1000 * (1 / 100000)) := by gcongr
    _ = _ := rfl
  have hswap := norm_sub_rev (Complex.exp z1) (Complex.exp z0); have hfin : (1 + 1 : ℝ) * (5 / 3) * (161 / 1000 * (1 / 100000)) ≤ 1 / 100000 := by norm_num
  linarith
private lemma nat_cpow_split (b : ℕ) (hb : 0 < b) (s0 w : ℂ) : (b : ℂ)^(-(s0 + w)) = (b : ℂ)^(-s0) * Complex.exp (-w * (Real.log b : ℂ)) := by
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hlog : Complex.log (b : ℂ) = (Real.log b : ℂ) := by rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg b)]
  rw [Complex.cpow_def_of_ne_zero hbne, Complex.cpow_def_of_ne_zero hbne, hlog]; rw [← Complex.exp_add]; congr 1; ring
private lemma power_term_error (b : ℕ) (hb1 : 1 ≤ b) (s0 w : ℂ) (hs0 : 0 ≤ s0.re) (hw : ‖w‖ ≤ 161 / 1000) (B : ℂ) (hB : ‖(b : ℂ)^(-s0) - B‖ ≤ 1 / 1000) (l : ℝ) (hl : |Real.log b - l| ≤ 1 / 100000) (hl3 : |l| ≤ 3) : ‖(b : ℂ)^(-(s0 + w)) - B * (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ ≤ 1 / 500 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1); have hbase_norm : ‖(b : ℂ)^(-s0)‖ ≤ 1 := by
    have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
    rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
  set E : ℂ := Complex.exp (-w * (Real.log b : ℂ)); set E0 : ℂ := Complex.exp (-w * (l : ℂ)); set P : ℂ := ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ); have hlz : ‖-w * (l : ℂ)‖ ≤ 483 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (161 / 1000) * 3 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 483 / 1000 := by norm_num
  have hE0norm : ‖E0‖ ≤ 5 / 3 := norm_exp_neg_mul_le w l hw hl3; have hlip : ‖E - E0‖ ≤ 1 / 100000 := exp_lip_le w (Real.log b) l hw hl hl3; have herr : ‖E0 - P‖ ≤ 1 / 3500 := exp_poly_error (-w * (l : ℂ)) hlz; have hPnorm : ‖P‖ ≤ 17 / 10 := by
    have htri : ‖P‖ ≤ ‖E0‖ + ‖E0 - P‖ := by
      calc ‖P‖ = ‖E0 - (E0 - P)‖ := by congr 1; ring
        _ ≤ ‖E0‖ + ‖E0 - P‖ := norm_sub_le _ _
    linarith
  have hsplit : (b : ℂ)^(-(s0 + w)) - B * P =
      (b : ℂ)^(-s0) * (E - E0) + (b : ℂ)^(-s0) * (E0 - P) + ((b : ℂ)^(-s0) - B) * P := by
    rw [nat_cpow_split b hb s0 w]; dsimp only [E, E0, P]; ring
  rw [hsplit]; refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc ‖(b : ℂ)^(-s0) * (E - E0)‖ + ‖(b : ℂ)^(-s0) * (E0 - P)‖ + ‖((b : ℂ)^(-s0) - B) * P‖
      ≤ 1 * (1 / 100000) + 1 * (1 / 3500) + (1 / 1000) * (17 / 10) := by rw [norm_mul, norm_mul, norm_mul]; gcongr
    _ ≤ 1 / 500 := by norm_num
private lemma geom_tail (x w : ℂ) (hx : x ≠ 0) (hxw : x + w ≠ 0) (N : ℕ) : (x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) = (-w)^(N + 1) / (x^(N + 1) * (x + w)) := by
  induction N with
  | zero =>
      simp; field_simp [hx, hxw]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ]; have hxN : x^(N + 2) ≠ 0 := pow_ne_zero _ hx
      calc (x + w)⁻¹ - (∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) + (-w)^(N + 1) / x^(N + 1 + 1))
          = ((x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1)) - (-w)^(N + 1) / x^(N + 2) := by ring
        _ = (-w)^(N + 1) / (x^(N + 1) * (x + w)) - (-w)^(N + 1) / x^(N + 2) := by rw [ih]
        _ = (-w)^(N + 1 + 1) / (x^(N + 1 + 1) * (x + w)) := by field_simp [hx, hxw, hxN]; ring
private lemma R_taylor_tail (q a : ℕ) (hq : 3 ≤ q) (hq5 : q ≤ 5) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 7 / 8) (ht1 : 11 / 10 ≤ t) (ht6 : t ≤ 57 / 10) (w : ℂ) (hw : ‖w‖ ≤ 161 / 1000) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let M : ℕ := 3*q + a
    let A : ℂ := (M : ℂ) / (q : ℂ)
    let B : ℂ := (q : ℂ) / (12 * (M : ℂ))
    let x : ℂ := s0 - 1
    let Rpoly : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) + 1 / 2 + B * (s0 + w)
    ‖(A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly‖ ≤ 1 / 2000 := by
  intro s0 M A B x Rpoly; have hx : x ≠ 0 := by intro h; have him := congrArg Complex.im h; simp [x, s0] at him; linarith [ht1]
  have hxge : (11 / 10 : ℝ) ≤ ‖x‖ := by
    have hsq : (11 / 10 : ℝ)^2 ≤ ‖x‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre : x.re = (σ : ℝ) - 1 := by simp [x, s0]
      have him : x.im = (t : ℝ) := by simp [x, s0]
      rw [hre, him]; have ht1' : (11 / 10 : ℝ) ≤ (t : ℝ) := by
        have h2 : (((11 / 10 : ℚ) : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        norm_num at h2 ⊢; exact h2
      nlinarith [sq_nonneg ((σ:ℝ)-1)]
    nlinarith [norm_nonneg x]
  have hxwge : (9 / 10 : ℝ) ≤ ‖x + w‖ := by have h := norm_add_le (x + w) (-w); rw [add_neg_cancel_right, norm_neg] at h; linarith
  have hxw : x + w ≠ 0 := by intro h; rw [h, norm_zero] at hxwge; norm_num at hxwge
  have hAnorm : ‖A‖ ≤ 5 := by
    have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hMle : (M : ℝ) ≤ 3 * (q : ℝ) + 4 := by
      have : (M:ℕ) ≤ 3*q+4 := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hdiff : (A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly =
      A * ((x + w)⁻¹ - ∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) := by
    have hxw' : s0 + w - 1 = x + w := by simp [x, s0]; ring
    rw [hxw']; dsimp only [Rpoly]; ring
  rw [hdiff, geom_tail x w hx hxw 8]; have hquotnorm : ‖(-w)^9 / (x^9 * (x + w))‖ = ‖w‖^9 / (‖x‖^9 * ‖x + w‖) := by simp only [norm_div, norm_pow, norm_mul, norm_neg]
  have hxpos : 0 < ‖x‖ := by linarith
  have hxwpos : 0 < ‖x + w‖ := by linarith
  have hwpow : ‖w‖^9 ≤ (161 / 1000)^9 := by gcongr
  have hxpow : (11 / 10 : ℝ)^9 ≤ ‖x‖^9 := by gcongr
  have hden : (11 / 10 : ℝ)^9 * (9 / 10) ≤ ‖x‖^9 * ‖x + w‖ := by gcongr
  have hnumden : ‖w‖^9 / (‖x‖^9 * ‖x + w‖) ≤
      (161 / 1000)^9 / ((11 / 10)^9 * (9 / 10)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact mul_le_mul hwpow hden (by positivity) (by positivity)
  have hnum : ‖A * ((-w)^9 / (x^9 * (x + w)))‖ ≤
      (5:ℝ) * ((161 / 1000)^9 / ((11 / 10)^9 * (9 / 10))) := by
    rw [norm_mul, hquotnorm]; exact mul_le_mul hAnorm hnumden (by positivity) (by norm_num)
  have hfin : (5:ℝ) * ((161 / 1000)^9 / ((11 / 10)^9 * (9 / 10))) ≤ 1 / 2000 := by norm_num
  exact hnum.trans hfin
private lemma nat_cpow_norm_le_one (b : ℕ) (hb1 : 1 ≤ b) (z : ℂ) (hz : 0 ≤ z.re) : ‖(b : ℂ)^(-z)‖ ≤ 1 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
  rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
private lemma E8_norm_le (w : ℂ) (hw : ‖w‖ ≤ 161 / 1000) (l : ℝ) (hl3 : |l| ≤ 3) : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 17 / 10 := by
  have hlz : ‖-w * (l : ℂ)‖ ≤ 483 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (161 / 1000) * 3 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 483 / 1000 := by norm_num
  have hE0 : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := norm_exp_neg_mul_le w l hw hl3; have herr : ‖Complex.exp (-w * (l : ℂ)) - ∑ m ∈ Finset.range 9,
      (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 1 / 3500 :=
    exp_poly_error (-w * (l : ℂ)) hlz
  have htri : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤
      ‖Complex.exp (-w * (l : ℂ))‖ + ‖Complex.exp (-w * (l : ℂ)) -
        ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ := by
    have h := norm_sub_le (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))
      (Complex.exp (-w * (l : ℂ)))
    calc ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖
        = ‖Complex.exp (-w * (l : ℂ)) - (Complex.exp (-w * (l : ℂ)) -
          ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith
private lemma Rcomplex_norm_le (q a : ℕ) (hq : 3 ≤ q) (hq5 : q ≤ 5) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) : ‖((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ)))‖ ≤ 6 := by
  set M : ℕ := 3*q + a; set A : ℂ := (M : ℂ) / (q : ℂ); set B : ℂ := (q : ℂ) / (12 * (M : ℂ)); have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hAnorm : ‖A‖ ≤ 5 := by
    have hMle : (M : ℝ) ≤ 3 * (q : ℝ) + 4 := by
      have : (M:ℕ) ≤ 3*q+4 := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hBnorm : ‖B‖ ≤ 1 / 36 := by
    simp only [B]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp
    have h12 : ‖(12:ℂ) * (M:ℂ)‖ = 12 * (M:ℝ) := by rw [norm_mul]; norm_num
    rw [h12, hqn, div_le_iff₀ (by positivity)]; have hMge : (3 * (q:ℝ)) ≤ (M:ℝ) := by
      have : 3*q ≤ M := by omega
      exact_mod_cast this
    have hqpos' : (0:ℝ) < q := by positivity
    nlinarith
  have hxnorm : (1:ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.im_le_norm (s - 1); have h' : s.im ≤ ‖s - 1‖ := by simpa using h
    linarith
  have hsnorm : ‖s‖ ≤ 6 := by
    have hsq : ‖s‖^2 ≤ 36 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre1 : s.re^2 ≤ 1 := by nlinarith
      have him2 : s.im^2 ≤ (57/10)^2 := by
        have : 0 ≤ s.im := by linarith
        nlinarith [sq_nonneg (s.im - 57/10)]
      nlinarith
    nlinarith [norm_nonneg s]
  have hdiff : ((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))) =
      A * (s - 1)⁻¹ + 1 / 2 + B * s := by
    simp only [A, B]; ring
  rw [hdiff]; have h1 : ‖A * (s - 1)⁻¹‖ ≤ 5 := by
    rw [norm_mul, norm_inv]; have hpos : 0 < ‖s - 1‖ := by linarith
    have hinv : ‖s - 1‖⁻¹ ≤ 1 := by rw [inv_le_one₀ hpos]; exact hxnorm
    have := mul_le_mul hAnorm hinv (by positivity) (by norm_num); linarith
  have h2 : ‖B * s‖ ≤ 1 / 6 := by rw [norm_mul]; have := mul_le_mul hBnorm hsnorm (norm_nonneg s) (by norm_num); linarith
  calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
      ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖B * s‖ := by
        calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
            ≤ ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
          _ ≤ (‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖B * s‖ := by have := norm_add_le (A * (s - 1)⁻¹) (1 / 2 : ℂ); linarith
    _ ≤ 5 + 1 / 2 + 1 / 6 := by
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith [h1, h2]
    _ ≤ 6 := by norm_num
private lemma term_poly_error (q a : ℕ) (hq : 3 ≤ q) (hq5 : q ≤ 5) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 7 / 8) (ht1 : 11 / 10 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 161 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |l n| ≤ 3) (ca : ℂ) (hca : ‖ca‖ ≤ 1) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℂ := (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    ‖ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))) - ca * Tpoly‖ ≤ 19 / 1000 := by
  intro s0 w E8 Tpoly; have hwdef : w = s - s0 := rfl; have hw : ‖w‖ ≤ 161 / 1000 := by simpa [w] using hcell
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast (le_trans (by norm_num : (0:ℚ) ≤ 1/2) hσ0)
  have hs_eq : s = s0 + w := by simp [w]
  set M : ℕ := 3*q + a; have hM1 : 1 ≤ M := by omega
  have hM19 : M ≤ 19 := by omega
  have hM2 : 2 ≤ M := by omega
  have base_bounds : ∀ n : ℕ, n < 3 →
      (1 ≤ q*n+a ∧ q*n+a ≤ 19) ∧
      ‖(((q*n+a : ℕ) : ℂ))^(-s0) - B (q*n+a)‖ ≤ 1 / 1000 ∧
      |Real.log ((q*n+a : ℕ)) - l (q*n+a)| ≤ 1 / 100000 ∧ |l (q*n+a)| ≤ 3 := by
    intro n hn; have hb1 : 1 ≤ q*n+a := by
      have hqn0 : 0 ≤ q*n := by positivity
      omega
    have hb19 : q*n+a ≤ 19 := by
      have hqn2 : q*n ≤ 2*q := by nlinarith [hq, hn]
      omega
    refine ⟨⟨hb1,hb19⟩, ?_, ?_, ?_⟩
    · by_cases hb : q*n+a = 1
      · rw [hb]
        rw [hB1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hB (q*n+a) hb2 hb19
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl (q*n+a) hb2 hb19
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl3 (q*n+a) hb2 hb19
  have hpow_sum : ‖(∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))‖ ≤ 3 / 500 := by
    rw [← Finset.sum_sub_distrib]; have hterm : ∀ n ∈ Finset.range 3,
        ‖(((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖ ≤ 1 / 500 := by
      intro n hn; obtain ⟨⟨hb1,hb19⟩, hBn, hln, hl3n⟩ := base_bounds n (Finset.mem_range.mp hn); rw [hs_eq]; dsimp only [E8]; exact power_term_error (q*n+a) hb1 s0 w hs0re hw (B (q*n+a)) hBn (l (q*n+a)) hln hl3n
    calc ‖∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖
        ≤ ∑ n ∈ Finset.range 3, ‖((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range 3, (1 / 500 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 / 500 := by norm_num
  have hMbound : ‖(M : ℂ)^(-s0) - B M‖ ≤ 1 / 1000 := hB M hM2 hM19; have hlM : |Real.log M - l M| ≤ 1 / 100000 := hl M hM2 hM19; have hl3M : |l M| ≤ 3 := hl3 M hM2 hM19; have hpowM : ‖(M : ℂ)^(-s) - B M * E8 M‖ ≤ 1 / 500 := by have h := power_term_error M hM1 s0 w hs0re hw (B M) hMbound (l M) hlM hl3M; rw [hs_eq]; dsimp only [E8]; exact h
  have hRle : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
      (q : ℂ) * s / (12 * (M : ℂ))))‖ ≤ 6 := by
    have h := Rcomplex_norm_le q a hq hq5 ha1 ha4 hsre0 hsre1 hsim0 hsimT; simpa [M] using h
  have hRtail : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
      (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))‖ ≤ 1 / 2000 := by
    have h := R_taylor_tail q a hq hq5 ha1 ha4 σ t hσ0 hσ1 ht1 ht6 w hw; have e : (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)) =
        ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (s0 + w - 1)⁻¹ -
          ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))))) := by
      rw [hs_eq]; simp [M]; ring
    rw [e]; simpa [M, s0] using h
  have hE8M : ‖E8 M‖ ≤ 17 / 10 := by dsimp only [E8]; exact E8_norm_le w hw (l M) hl3M
  have hBM : ‖B M‖ ≤ 11 / 10 := by
    have hbase : ‖(M : ℂ)^(-s0)‖ ≤ 1 := nat_cpow_norm_le_one M hM1 s0 hs0re; have h2 : B M = (M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M) := by ring
    calc ‖B M‖ = ‖(M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M)‖ := congrArg norm h2
      _ ≤ ‖(M : ℂ)^(-s0)‖ + ‖(M : ℂ)^(-s0) - B M‖ := norm_sub_le _ _
      _ ≤ 11 / 10 := by linarith
  have hBE8 : ‖B M * E8 M‖ ≤ 187 / 100 := by rw [norm_mul]; have := mul_le_mul hBM hE8M (norm_nonneg _) (by norm_num); linarith
  have hcorr : ‖(((M : ℂ)^(-s)) *
        (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
      (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))‖ ≤ 13 / 1000 := by
    have hRpoly_eq : ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s =
        ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w) := by rw [← hs_eq]
    rw [hRpoly_eq]; have hsplit : ((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) =
        ((M : ℂ)^(-s) - B M * E8 M) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
        (B M * E8 M) *
          ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
          (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
            1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) := by ring
    rw [hsplit]
    calc ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
          (B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
        ≤ ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖ +
          ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖ := norm_add_le _ _
      _ ≤ (1 / 500) * 6 + (187 / 100) * (1 / 2000) := by
          have hm1 : ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖
              ≤ (1 / 500) * 6 := by
            rw [norm_mul]; exact mul_le_mul hpowM hRle (norm_nonneg _) (by norm_num)
          have hm2 : ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
              ≤ (187 / 100) * (1 / 2000) := by
            rw [norm_mul]; exact mul_le_mul hBE8 hRtail (norm_nonneg _) (by norm_num)
          exact add_le_add hm1 hm2
      _ ≤ 13 / 1000 := by norm_num
  have hX : ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) ) -
      ((∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) =
      ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
        (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))) +
      ((((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) := by ring
  have hnorm : ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      Tpoly)‖ ≤ 19 / 1000 := by
    have hT : Tpoly = (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s)) := by
      dsimp only [Tpoly, M]
    rw [hT, hX]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 3 / 500 + 13 / 1000 := add_le_add hpow_sum hcorr
      _ ≤ 19 / 1000 := by norm_num
  have hcaX : ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      ca * Tpoly = ca * (((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly) := by ring
  rw [hcaX, norm_mul]; have : ‖ca‖ * ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly)‖
      ≤ 1 * (19 / 1000) := by
    exact mul_le_mul hca hnorm (norm_nonneg _) (by norm_num)
  linarith
private lemma poly_approx_aux (q : ℕ) (hq : 3 ≤ q) (hq5 : q ≤ 5) (ca : ℕ → ℂ) (hca : ∀ a : ℕ, 1 ≤ a → a ≤ 4 → ‖ca a‖ ≤ 1) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 7 / 8) (ht1 : 11 / 10 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 161 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |l n| ≤ 3) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    let Tactual : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))
    ‖(∑ a ∈ Finset.Icc 1 4, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 4, ca a * Tpoly a)‖ ≤ 1 / 10 := by
  intro s0 w E8 Tpoly Tactual; have hterm : ∀ a ∈ Finset.Icc 1 4,
      ‖ca a * Tactual a - ca a * Tpoly a‖ ≤ 19 / 1000 := by
    intro a ha; obtain ⟨ha1, ha4⟩ := Finset.mem_Icc.mp ha; exact term_poly_error q a hq hq5 ha1 ha4 σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsimT hcell
      B l hB hB1 hl hl1 hl3 (ca a) (hca a ha1 ha4)
  have hsplit : (∑ a ∈ Finset.Icc 1 4, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 4, ca a * Tpoly a) =
      ∑ a ∈ Finset.Icc 1 4, (ca a * Tactual a - ca a * Tpoly a) := by
    rw [Finset.sum_sub_distrib]
  rw [hsplit]; refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.Icc 1 4, ‖ca a * Tactual a - ca a * Tpoly a‖
      ≤ ∑ _a ∈ Finset.Icc 1 4, (19 / 1000 : ℝ) := Finset.sum_le_sum hterm
    _ = 76 / 1000 := by norm_num
    _ ≤ 1 / 10 := by norm_num
private lemma pair_sum_toC {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) : (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) = ∑ i ∈ s, (((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have hL : ((((f a + s.sum f).1 : ℚ) : ℂ) + ((f a + s.sum f).2 : ℚ) * Complex.I) =
          (((f a).1 : ℂ) + ((f a).2 : ℂ) * Complex.I) +
            (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) := by
        exact pair_add_toC (f a) (s.sum f)
      rw [hL, ← ih]
private lemma logC_bound_tight (n : ℕ) (hn2 : 2 ≤ n) (hn19 : n ≤ 19) : |Real.log n - ((fun n : ℕ => if n = 1 then (0:ℚ) else if n = 2 then (34657359:ℚ)/(50000000) else if n = 3 then (1098612287:ℚ)/(1000000000) else if n = 4 then (34657359:ℚ)/(25000000) else if n = 5 then (160943791:ℚ)/(100000000) else if n = 6 then (1791759467:ℚ)/(1000000000) else if n = 7 then (1945910147:ℚ)/(1000000000) else if n = 8 then (103972077:ℚ)/(50000000) else if n = 9 then (87888983:ℚ)/(40000000) else if n = 10 then (230258509:ℚ)/(100000000) else if n = 11 then (239789527:ℚ)/(100000000) else if n = 12 then (2484906647:ℚ)/(1000000000) else if n = 13 then (512989871:ℚ)/(200000000) else if n = 14 then (2639057327:ℚ)/(1000000000) else if n = 15 then (1354025099:ℚ)/(500000000) else if n = 16 then (34657359:ℚ)/(12500000) else if n = 17 then (2833213341:ℚ)/(1000000000) else if n = 18 then (578074351:ℚ)/(200000000) else if n = 19 then (46006859:ℚ)/(15625000) else 0) n : ℝ)| ≤ 1 / 10000000 := by have h1 := log_series_error (n := n) (by omega) (by omega); have h2 := logC_eq_series_check n hn2 hn19; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma round9_coord (u : ℚ) : |(u : ℝ) - (((⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℝ)| ≤ 1 / 1000000000 := by
  let r : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9; change |(u : ℝ) - (r : ℝ)| ≤ 1 / 1000000000; have hl : r ≤ u := by dsimp only [r]; apply (div_le_iff₀ (by norm_num : (0:ℚ) < (10:ℚ)^9)).mpr; rw [mul_comm u]; exact Int.floor_le _
  have hh : u < r + (1:ℚ) / 1000000000 := by
    dsimp only [r]; have h := Int.lt_floor_add_one ((10:ℚ)^9 * u); have h' : (10:ℚ)^9 * u < (⌊(10:ℚ)^9 * u⌋ : ℚ) + 1 := by exact_mod_cast h
    rw [← sub_pos] at h' ⊢; have hd : (0:ℚ) < (10:ℚ)^9 := by norm_num
    field_simp [hd]; nlinarith [h']
  have hl' : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hl
  have hh' : (u : ℝ) < (r : ℝ) + 1 / 1000000000 := by
    have hcast : ((r + (1:ℚ) / 1000000000 : ℚ) : ℝ) = (r : ℝ) + 1 / 1000000000 := by push_cast; ring
    rw [← hcast]; exact_mod_cast hh
  have hu : (0:ℝ) ≤ (u:ℝ) - (r:ℝ) := by linarith
  rw [abs_of_nonneg hu]; linarith
private lemma round9_pair_error (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) + (((⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) * Complex.I))‖ ≤ 2 / 1000000000 := by
  let r1 : ℚ := (⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9; let r2 : ℚ := (⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9; change ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I))‖ ≤ 2 / 1000000000; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).re =
      (z.1 : ℝ) - (r1 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).im =
      (z.2 : ℝ) - (r2 : ℝ) := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hre, him]; have h1 := round9_coord z.1; have h2 := round9_coord z.2; change |(z.1:ℝ) - (r1:ℝ)| ≤ _ at h1; change |(z.2:ℝ) - (r2:ℝ)| ≤ _ at h2; linarith
private lemma chain_sq_step (u v w : ℂ) (e : ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1 + 1/1000) (he : ‖u - v‖ ≤ e) (hw : ‖v^2 - w‖ ≤ 2/1000000000) : ‖u^2 - w‖ ≤ (201/100 : ℝ) * e + 2/1000000000 := by
  have h1 : ‖u^2 - v^2‖ ≤ (201/100 : ℝ) * e := by
    have hid : u^2 - v^2 = (u - v) * (u + v) := by ring
    rw [hid, norm_mul]; have huv : ‖u + v‖ ≤ 2 + 1/1000 := by have h := norm_add_le u v; linarith
    have he0 : 0 ≤ e := le_trans (norm_nonneg _) he; have hvn : 0 ≤ ‖u - v‖ := norm_nonneg _; nlinarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (u^2) (v^2) w; linarith
private lemma baseT_map32 (n : ℕ) (σ t : ℚ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
  intro gmul gscale gpow logC baseT s0; have hsum : (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) := by
    simp only [baseT]; rw [pair_sum_toC]
  rw [hsum]; refine Finset.sum_congr rfl ?_; intro j hj; have hscale : ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) =
      ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).1 : ℂ) +
        ((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).2 : ℂ) * Complex.I)) := by
    exact pair_scale_toC _ _
  rw [hscale]; have hpow := pair_pow_toC (-σ * (logC n / 32), -t * (logC n / 32)) j; dsimp only at hpow; rw [hpow]; have hbase : (((-σ * (logC n / 32) : ℚ) : ℂ) + ((-t * (logC n / 32) : ℚ) : ℂ) * Complex.I) =
      (-s0) * (((logC n : ℚ) : ℂ) / 32) := by
    simp only [s0]; push_cast; ring
  have hbase2 : (-s0) * (((logC n : ℚ) : ℂ) / 32) =
      (-s0) * ((((logC n : ℚ) : ℝ) / 32 : ℂ)) := by
    push_cast; ring
  rw [hbase, hbase2]; rw [show (((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (((j.factorial : ℕ) : ℂ))⁻¹ by
    push_cast; rfl]
  ring
private lemma base_chain_approx32 (n : ℕ) (hn2 : 2 ≤ n) (hn19 : n ≤ 19) (σ t : ℚ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht0 : -11 / 10 ≤ t) (ht1 : t ≤ 11 / 10) (B : ℚ × ℚ) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2);
    let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1);
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2);
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let round9 := fun x : ℚ => (⌊(10:ℚ)^9 * x⌋ : ℚ)/(10:ℚ)^9;
    let rpair := fun z : ℚ×ℚ => (round9 z.1, round9 z.2);
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0;
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j));
    let c : ℚ := 99999999/100000000;
    let r0 := rpair (gscale c (baseT n σ t));
    let r1 := rpair (gmul r0 r0);
    let r2 := rpair (gmul r1 r1);
    let r3 := rpair (gmul r2 r2);
    let r4 := rpair (gmul r3 r3);
    let r5 := rpair (gmul r4 r4);
    B = r5 →
    ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B.1 : ℂ) + (B.2 : ℂ) * Complex.I))‖ ≤ 1 / 50000 := by
  intro gadd gmul gscale gpow round9 rpair logC baseT c r0 r1 r2 r3 r4 r5 hB; let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set lR : ℝ := ((logC n : ℚ) : ℝ); have hlog : |Real.log n - lR| ≤ 1 / 10000000 := by have h := logC_bound_tight n hn2 hn19; simpa [lR, logC] using h
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast hσ0
  have hσle1 : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ1
  have ht0' : -(11/10 : ℝ) ≤ (t : ℝ) := by
    have h : ((-11/10 : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    norm_num at h ⊢; exact h
  have ht1' : (t : ℝ) ≤ 11/10 := by
    have h : (t : ℝ) ≤ ((11/10 : ℚ) : ℝ) := by exact_mod_cast ht1
    norm_num at h ⊢; exact h
  have hs0sq : ‖s0‖^2 ≤ (8/5 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have hre : s0.re = (σ : ℝ) := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him]; nlinarith [sq_nonneg ((σ:ℝ)), sq_nonneg ((t:ℝ)),
      sq_nonneg ((σ:ℝ) - 1), sq_nonneg ((t:ℝ) - 11/10), sq_nonneg ((t:ℝ) + 11/10)]
  have hs0norm : ‖s0‖ ≤ 8/5 := by nlinarith [norm_nonneg s0]
  have hl69 : (69 / 100 : ℝ) ≤ lR := by
    have ht : lR = ((fun n : ℕ => if n = 1 then (0:ℚ)
        else if n = 2 then (34657359:ℚ)/(50000000)
        else if n = 3 then (1098612287:ℚ)/(1000000000)
        else if n = 4 then (34657359:ℚ)/(25000000)
        else if n = 5 then (160943791:ℚ)/(100000000)
        else if n = 6 then (1791759467:ℚ)/(1000000000)
        else if n = 7 then (1945910147:ℚ)/(1000000000)
        else if n = 8 then (103972077:ℚ)/(50000000)
        else if n = 9 then (87888983:ℚ)/(40000000)
        else if n = 10 then (230258509:ℚ)/(100000000)
        else if n = 11 then (239789527:ℚ)/(100000000)
        else if n = 12 then (2484906647:ℚ)/(1000000000)
        else if n = 13 then (512989871:ℚ)/(200000000)
        else if n = 14 then (2639057327:ℚ)/(1000000000)
        else if n = 15 then (1354025099:ℚ)/(500000000)
        else if n = 16 then (34657359:ℚ)/(12500000)
        else if n = 17 then (2833213341:ℚ)/(1000000000)
        else if n = 18 then (578074351:ℚ)/(200000000)
        else if n = 19 then (46006859:ℚ)/(15625000)
        else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hl_nonneg : 0 ≤ lR := by linarith
  have hl3 : lR ≤ 3 := by
    have ht : lR = ((fun n : ℕ => if n = 1 then (0:ℚ)
        else if n = 2 then (34657359:ℚ)/(50000000)
        else if n = 3 then (1098612287:ℚ)/(1000000000)
        else if n = 4 then (34657359:ℚ)/(25000000)
        else if n = 5 then (160943791:ℚ)/(100000000)
        else if n = 6 then (1791759467:ℚ)/(1000000000)
        else if n = 7 then (1945910147:ℚ)/(1000000000)
        else if n = 8 then (103972077:ℚ)/(50000000)
        else if n = 9 then (87888983:ℚ)/(40000000)
        else if n = 10 then (230258509:ℚ)/(100000000)
        else if n = 11 then (239789527:ℚ)/(100000000)
        else if n = 12 then (2484906647:ℚ)/(1000000000)
        else if n = 13 then (512989871:ℚ)/(200000000)
        else if n = 14 then (2639057327:ℚ)/(1000000000)
        else if n = 15 then (1354025099:ℚ)/(500000000)
        else if n = 16 then (34657359:ℚ)/(12500000)
        else if n = 17 then (2833213341:ℚ)/(1000000000)
        else if n = 18 then (578074351:ℚ)/(200000000)
        else if n = 19 then (46006859:ℚ)/(15625000)
        else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hznorm : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ≤ (0.6 : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl_nonneg]
    have h32 : ‖((32:ℕ):ℂ)‖ = 32 := by norm_num
    rw [h32]
    calc ‖s0‖ * lR / 32 ≤ (8/5) * 3 / 32 := by
          apply div_le_div_of_nonneg_right ?_ (by norm_num); exact mul_le_mul hs0norm hl3 hl_nonneg (by norm_num)
      _ ≤ (0.6 : ℝ) := by norm_num
  set P : ℂ := ∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ); set A : ℂ := (c : ℂ) * P; have hPmap : TC (baseT n σ t) = P := by
    have h := baseT_map32 n σ t; have h' : TC (baseT n σ t) =
        ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
      dsimp only [TC]; exact h
    rw [h']; dsimp only [P, lR]; push_cast; ring_nf
  have hPnorm : ‖P‖ ≤ 1 + 2/1000000000 := by
    have hExp := Complex.exp_bound (x := (-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) (by linarith [hznorm]) (n := 10) (by decide); have hP : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ ≤ 2/1000000000 := by
      refine hExp.trans ?_; have hzpow10 : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (norm_nonneg _) hznorm 10
      have hcoefpos : (0:ℝ) ≤ (((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)) := by positivity
      calc ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)))
          ≤ (0.6 : ℝ) ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹))) := by exact mul_le_mul_of_nonneg_right hzpow10 hcoefpos
        _ ≤ 2/1000000000 := by norm_num [Nat.factorial]
    have hzre : ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)).re ≤ 0 := by
      have heq : (-s0) * (lR : ℂ) / ((32:ℕ):ℂ) =
          ((-((σ : ℝ) * lR / 32) : ℝ) : ℂ) + ((-((t : ℝ) * lR / 32) : ℝ) : ℂ) * Complex.I := by
        simp only [s0]; push_cast; ring
      rw [heq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, mul_one, Complex.add_im]
      have hσnn : (0:ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ0
      have : 0 ≤ (σ : ℝ) * lR / 32 := by positivity
      linarith
    have hE : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hzre
    have htri := norm_sub_le (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))) P; have : ‖P‖ ≤ ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ +
        ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ := by
      calc ‖P‖ = ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) -
            (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hA_le : ‖A‖ ≤ 1 := by
    have hcnorm : ‖(c : ℂ)‖ = (99999999:ℝ)/100000000 := by
      have hcval : (c : ℂ) = (((99999999:ℝ)/100000000 : ℝ) : ℂ) := by simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    simp only [A, norm_mul, hcnorm]; nlinarith [hPnorm]
  have hmul : TC (gscale c (baseT n σ t)) = A := by
    have hs := pair_scale_toC c (baseT n σ t); rw [show TC (gscale c (baseT n σ t)) = (c:ℂ) * TC (baseT n σ t) from by
      dsimp only [TC, gscale]; exact pair_scale_toC c (baseT n σ t)]
    rw [hPmap]
  have hstep : ∀ (r s : ℚ × ℚ), s = rpair (gmul r r) → ‖TC r ^ 2 - TC s‖ ≤ 2/1000000000 := by
    intro r s hs; rw [hs]; have hm : TC (gmul r r) = TC r * TC r := by dsimp only [TC, gmul]; exact pair_mul_toC r r
    have hrnd : ‖TC (gmul r r) - TC (rpair (gmul r r))‖ ≤ 2/1000000000 := by have h := round9_pair_error (gmul r r); simpa [TC, rpair, round9] using h
    rw [sq, ← hm]; exact hrnd
  have he0 : ‖A - TC r0‖ ≤ 2/1000000000 := by
    have h := round9_pair_error (gscale c (baseT n σ t)); have h' : ‖TC (gscale c (baseT n σ t)) - TC (rpair (gscale c (baseT n σ t)))‖ ≤ 2/1000000000 := by dsimp only [TC, rpair, round9]; exact h
    rw [hmul] at h'; exact h'
  have hs0 : ‖TC r0 ^ 2 - TC r1‖ ≤ 2/1000000000 := hstep r0 r1 rfl; have hs1 : ‖TC r1 ^ 2 - TC r2‖ ≤ 2/1000000000 := hstep r1 r2 rfl; have hs2 : ‖TC r2 ^ 2 - TC r3‖ ≤ 2/1000000000 := hstep r2 r3 rfl; have hs3 : ‖TC r3 ^ 2 - TC r4‖ ≤ 2/1000000000 := hstep r3 r4 rfl; have hs4 : ‖TC r4 ^ 2 - TC r5‖ ≤ 2/1000000000 := hstep r4 r5 rfl; have hA2 : ‖A^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA4 : ‖A^4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA8 : ‖A^8‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA16 : ‖A^16‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hv0 : ‖TC r0‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := by
      calc ‖TC r0‖ = ‖A - (A - TC r0)‖ := by congr 1; ring
        _ ≤ ‖A‖ + ‖A - TC r0‖ := norm_sub_le _ _
    have hb : ‖A - TC r0‖ ≤ 1/1000000 := by refine he0.trans ?_; norm_num
    calc ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA_le hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he1 : ‖A^2 - TC r1‖ ≤ (201/100 : ℝ) * (2/1000000000) + 2/1000000000 :=
    chain_sq_step A (TC r0) (TC r1) (2/1000000000) hA_le hv0 he0 hs0
  have hv1 : ‖TC r1‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := by
      calc ‖TC r1‖ = ‖A^2 - (A^2 - TC r1)‖ := by congr 1; ring
        _ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := norm_sub_le _ _
    have hb : ‖A^2 - TC r1‖ ≤ 1/1000000 := by refine he1.trans ?_; norm_num
    calc ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA2 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he2 : ‖A^4 - TC r2‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^4 = (A^2)^2 := by ring
    rw [heq]; exact chain_sq_step (A^2) (TC r1) (TC r2) _ hA2 hv1 he1 hs1
  have hv2 : ‖TC r2‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := by
      calc ‖TC r2‖ = ‖A^4 - (A^4 - TC r2)‖ := by congr 1; ring
        _ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := norm_sub_le _ _
    have hb : ‖A^4 - TC r2‖ ≤ 1/1000000 := by refine he2.trans ?_; norm_num
    calc ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA4 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he3 : ‖A^8 - TC r3‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^8 = (A^4)^2 := by ring
    rw [heq]; exact chain_sq_step (A^4) (TC r2) (TC r3) _ hA4 hv2 he2 hs2
  have hv3 : ‖TC r3‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := by
      calc ‖TC r3‖ = ‖A^8 - (A^8 - TC r3)‖ := by congr 1; ring
        _ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := norm_sub_le _ _
    have hb : ‖A^8 - TC r3‖ ≤ 1/1000000 := by refine he3.trans ?_; norm_num
    calc ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA8 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he4 : ‖A^16 - TC r4‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^16 = (A^8)^2 := by ring
    rw [heq]; exact chain_sq_step (A^8) (TC r3) (TC r4) _ hA8 hv3 he3 hs3
  have hv4 : ‖TC r4‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := by
      calc ‖TC r4‖ = ‖A^16 - (A^16 - TC r4)‖ := by congr 1; ring
        _ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := norm_sub_le _ _
    have hb : ‖A^16 - TC r4‖ ≤ 1/1000000 := by refine he4.trans ?_; norm_num
    calc ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA16 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he5 : ‖A^32 - TC r5‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^32 = (A^16)^2 := by ring
    rw [heq]; exact chain_sq_step (A^16) (TC r4) (TC r5) _ hA16 hv4 he4 hs4
  have hPow : ‖A^32 - TC B‖ ≤ 1/1000000 := by rw [hB]; refine he5.trans ?_; norm_num
  have hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ)) - A‖ ≤ 3/100000000 := by
    have h1 : P - A = (1 - (c:ℂ)) * P := by simp only [A]; ring
    have hcnorm : ‖(1 - (c:ℂ))‖ = (1:ℝ)/100000000 := by
      have hcval : (1 - (c:ℂ)) = (((1:ℝ)/100000000 : ℝ) : ℂ) := by simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have he : ‖P - A‖ ≤ 3/100000000 := by
      calc ‖P - A‖ = ‖(1 - (c:ℂ)) * P‖ := by rw [h1]
        _ = ‖(1 - (c:ℂ))‖ * ‖P‖ := norm_mul _ _
        _ = (1/100000000) * ‖P‖ := by rw [hcnorm]
        _ ≤ (1/100000000) * (1 + 2/1000000000) := by gcongr
        _ ≤ 3/100000000 := by norm_num
    change ‖P - A‖ ≤ 3/100000000; exact he
  have hclose : ‖s0‖ * (1 / 10000000) < 1 := by
    calc ‖s0‖ * (1/10000000) ≤ (8/5) * (1/10000000) := by gcongr
      _ < 1 := by norm_num
  have hcert := LeanLab.HelfgottMajor.nat_cpow_taylor_certificate (n := n) (K := 32) (by omega) (by decide)
    s0 A (TC B) lR (1 / 10000000) (3/100000000) (1/1000000)
    hl_nonneg hs0re hlog hclose hznorm hA_le hTaylor hPow
  have hfin : 2 * ‖s0‖ * (1 / 10000000) + (32:ℝ) * (0.000000002 + 3/100000000) + 1/1000000 ≤ 1 / 50000 := by have := hs0norm; linarith
  exact hcert.trans hfin
private lemma pair_inv_toC (z : ℚ × ℚ) (hz : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) ≠ 0) : (((z.1/(z.1^2+z.2^2) : ℚ) : ℂ) + ((-z.2/(z.1^2+z.2^2) : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹ := by
  have hd : z.1^2 + z.2^2 ≠ 0 := by
    intro h0; have hr : (z.1:ℝ)^2 + (z.2:ℝ)^2 = 0 := by
      have h1 : ((z.1^2 + z.2^2 : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h1; exact h1
    have h1 : (z.1:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    have h2 : (z.2:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    apply hz; have hc1 : (z.1:ℂ) = 0 := by exact_mod_cast h1
    have hc2 : (z.2:ℂ) = 0 := by exact_mod_cast h2
    simp [hc1, hc2]
  apply eq_inv_of_mul_eq_one_left; have hdC : ((z.1:ℂ)^2 + (z.2:ℂ)^2) ≠ 0 := by
    have : ((z.1:ℂ)^2 + (z.2:ℂ)^2) = ((z.1^2 + z.2^2 : ℚ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast hd
  push_cast; field_simp [hdC]; ring_nf; simp [Complex.I_sq]
private lemma Rcoef_spec (q : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by intro z w; dsimp only [TC, gsub]; exact pair_sub_toC z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((3*q+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((3*q+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : ((((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-(((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring
private lemma C_sum3x (f : ℕ → ℚ × ℚ) :
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    (((sum3 f).1 : ℂ) + ((sum3 f).2 : ℂ) * Complex.I)
      = ∑ n ∈ Finset.range 3, (((f n).1 : ℂ) + ((f n).2 : ℂ) * Complex.I) := by
  intro gadd sum3; dsimp only [sum3, gadd]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring
private lemma Tcoef_spec (q : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range 3).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (3*q+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (3*q+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sum3 Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC r z
  have Hsum3 : ∀ f : ℕ → ℚ × ℚ, TC (sum3 f) = ∑ n ∈ Finset.range 3, TC (f n) := by intro f; exact C_sum3x f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by intro sf f; dsimp only [TC]; exact pair_sum_toC sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range 3).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range 3).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from Hsum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
private lemma E_poly2 (l w : ℂ) : (∑ m ∈ Finset.range 9, (-w * l)^m / (m.factorial : ℂ)) = ∑ m ∈ Finset.range 9, ((((-1:ℂ)^m) * l^m) / (m.factorial : ℂ)) * w^m := by
  refine Finset.sum_congr rfl ?_; intro m hm; have h1 : (-w * l)^m = (-1:ℂ)^m * l^m * w^m := by rw [show (-w * l) = ((-1) * w) * l by ring, mul_pow, mul_pow]; ring
  rw [h1]; ring
private lemma R_poly2 (q a : ℕ) (s0 w : ℂ) (hs1 : s0 - 1 ≠ 0) :
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    let R : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1)) + 1/2 + B*(s0+w)
    let g : ℕ → ℂ := fun j => if j=0 then A*(s0-1)⁻¹ + 1/2 + B*s0
      else if j=1 then -(A)*((s0-1)^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
    R = ∑ j ∈ Finset.range 9, g j * w^j := by
  intro A B R g; have hsum : (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1))
      = ∑ j ∈ Finset.range 9, ((-1:ℂ)^j * w^j) / (s0-1)^(j+1) := by
    refine Finset.sum_congr rfl ?_; intro j hj; rw [show (-w)^j = (-1:ℂ)^j * w^j by
      rw [show (-w:ℂ) = (-1)*w by ring, mul_pow]]
  dsimp only [R, g]; rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; field_simp [hs1]; ring
private lemma conv9 (f g : ℕ → ℂ) (w : ℂ) : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j) = ∑ k ∈ Finset.range 17, (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k := by
  have hL : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j)
      = ∑ p ∈ (Finset.range 9) ×ˢ (Finset.range 9), f p.1 * g p.2 * w^(p.1+p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']; refine Finset.sum_congr rfl ?_; intro p hp; rw [pow_add]; ring
  have hR : (∑ k ∈ Finset.range 17,
        (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k)
      = ∑ x ∈ (Finset.range 17).sigma (fun k => Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)),
          f (x.1 - x.2) * g x.2 * w^x.1 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]
  rw [hL, hR]; refine Finset.sum_nbij' (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.2⟩ : Sigma fun k => ℕ))
    (fun x : Sigma fun k => ℕ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; refine ⟨?_, ?_, ?_⟩
    · omega
    · by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
    · simp only [min_def]; by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hj8 : j ≤ 8 := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    simp only [Finset.mem_product, Finset.mem_range]; constructor
    · by_cases h : k ≤ 8
      · simp only [h, if_true] at hjlo; omega
      · simp only [h, if_false] at hjlo; omega
    · exact lt_of_le_of_lt hj8 (by norm_num)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; ext
    · show p.1 + p.2 - p.2 = p.1
      omega
    · rfl
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    ext
    · show k - j + j = k
      omega
    · rfl
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; have hsub : p.1 + p.2 - p.2 = p.1 := by omega
    rw [hsub, pow_add]
private lemma sum9_17 (f : ℕ → ℂ) (w : ℂ) : (Finset.range 9).sum (fun m => f m * w^m) = (Finset.range 17).sum (fun k => (if k ≤ 8 then f k else 0) * w^k) := by
  rw [show (17:ℕ) = 9 + 8 by decide, Finset.sum_range_add]; have htail : (Finset.range 8).sum (fun x => (if 9 + x ≤ 8 then f (9 + x) else 0) * w^(9+x)) = 0 := by apply Finset.sum_eq_zero; intro x hx; have hx8 := Finset.mem_range.mp hx; rw [if_neg (by omega), zero_mul]
  rw [htail, add_zero]; refine Finset.sum_congr rfl ?_; intro k hk; have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
  rw [if_pos hk8]
private lemma poly_extract (q : ℕ) (hq : 0 < q) (σ t : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let logC : ℕ → ℚ := fun n => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let sum4 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (gadd (f 1) (f 2)) (f 3)) (f 4)
    let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j)))
    let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sum4 fun a => gmul (w a) (Tcoef q B σ t k a)
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let wc : ℂ := s - s0
    (Finset.Icc 1 4).sum (fun a => TC (w a) * (
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
        * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
    = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv logC sum3 sum4 Rcoef Tcoef Acoef s0 wc; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC z w
  have Hsum4 : ∀ f : ℕ → ℚ × ℚ, TC (sum4 f) = (Finset.Icc 1 4).sum (fun a => TC (f a)) := by
    intro f; dsimp only [TC, sum4, gadd]; rw [Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num : 1 ≤ 3 + 1)]; rw [Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num : 1 ≤ 2 + 1)]; rw [Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num : 1 ≤ 1 + 1)]; rw [show (Finset.Icc 1 1 : Finset ℕ) = {1} by decide, Finset.sum_singleton]; norm_num
    push_cast; ring
  have hRnz : s0 - 1 ≠ 0 := by simpa [s0] using hx
  let lC : ℕ → ℂ := fun n => ((logC n : ℚ) : ℂ); let e : ℕ → ℕ → ℂ := fun n m => ((-1:ℂ)^m * (lC n)^m) / ((m.factorial : ℕ) : ℂ); let g : ℕ → ℕ → ℂ := fun a j =>
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ); let Bc : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    if j = 0 then A*(s0-1)⁻¹ + 1/2 + Bc*s0
    else if j = 1 then -(A)*((s0-1)^2)⁻¹ + Bc
    else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
  let E : ℕ → ℂ := fun n => (Finset.range 9).sum (fun m => e n m * wc^m); let Ra : ℕ → ℂ := fun a =>
    (((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1))))
      + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s
  have hE : ∀ n : ℕ, (Finset.range 9).sum (fun m => (-wc * lC n)^m / (m.factorial : ℂ)) = E n := by intro n; dsimp only [E, e]; exact E_poly2 (lC n) wc
  have hRa : ∀ a : ℕ, Ra a = (Finset.range 9).sum (fun j => g a j * wc^j) := by
    intro a; have hs_eq : s = s0 + wc := by simp [wc]
    dsimp only [Ra, g]; rw [hs_eq]; simpa [g] using R_poly2 q a s0 wc hRnz
  have hRspec : ∀ a j : ℕ, j ≤ 8 → TC (Rcoef q σ t a j) = g a j := by intro a j hj; have h := Rcoef_spec q hq σ t hx a j; simpa [TC, g, s0, Rcoef, gadd, gsub, gmul, gscale, gpow, ginv, gdiv] using h
  have hTspec : ∀ k a : ℕ, TC (Tcoef q B σ t k a) =
      (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0)
      + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
    intro k a; have h := Tcoef_spec q hq B σ t logC k a; simpa only [TC, e, lC] using h
  have hsingle : ∀ a ∈ Finset.Icc 1 4,
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (q*n+a))^m / (m.factorial : ℂ)))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (3*q+a))^m / (m.factorial : ℂ))) * Ra a
      = (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k) := by
    intro a ha; simp only [hE]; rw [hRa a]; have hsum1 : (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
        = (Finset.range 9).sum (fun m => ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) * wc^m) := by
      calc (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
          = (Finset.range 3).sum (fun n => (Finset.range 9).sum (fun m => TC (B (q*n+a)) * e (q*n+a) m * wc^m)) := by refine Finset.sum_congr rfl ?_; intro n hn; dsimp only [E]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro m hm; ring
        _ = (Finset.range 9).sum (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m) * wc^m) := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro m hm; rw [Finset.sum_mul]
    have hprod : E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j)) * wc^k) := by
      have hEdef : E (3*q+a) = (Finset.range 9).sum (fun m => e (3*q+a) m * wc^m) := rfl; rw [hEdef]; exact conv9 (e (3*q+a)) (g a) wc
    have hL : ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a)))
        + TC (B (3*q+a)) * E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => (
            (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
            + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))) * wc^k) := by
      rw [hsum1, sum9_17 (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) wc]; rw [mul_assoc, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl ?_; intro k hk; ring
    rw [hL]; refine Finset.sum_congr rfl ?_; intro k hk; rw [hTspec k a]; have hfirst : (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
        = (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0) := by
      by_cases hk8 : k ≤ 8
      · simp only [hk8, if_true]
        refine Finset.sum_congr rfl ?_; intro n hn; ring
      · simp only [hk8, if_false]
    rw [← hfirst]; have hX : TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))
        = TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
      congr 1; refine Finset.sum_congr rfl ?_; intro j hj; rw [hRspec a j (by
        have hjI := Finset.mem_Icc.mp hj; exact le_trans hjI.2 (min_le_right _ _))]
    rw [hX]
  have hAcoef : ∀ k : ℕ, TC (Acoef q w B σ t k) = (Finset.Icc 1 4).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) := by intro k; dsimp only [Acoef]; rw [Hsum4 (fun a => gmul (w a) (Tcoef q B σ t k a))]; refine Finset.sum_congr rfl ?_; intro a ha; exact Hmul (w a) (Tcoef q B σ t k a)
  calc (Finset.Icc 1 4).sum (fun a => TC (w a) * (
        (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
        + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
          * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = (Finset.Icc 1 4).sum (fun a => TC (w a) * (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k)) := by refine Finset.sum_congr rfl ?_; intro a ha; have h := hsingle a ha; dsimp only [lC] at h; rw [h]
    _ = (Finset.range 17).sum (fun k => (Finset.Icc 1 4).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) * wc^k) := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intro a ha; ring
    _ = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by refine Finset.sum_congr rfl ?_; intro k hk; rw [hAcoef k]
private lemma cpow_div_nat (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (w : ℂ) : ((M:ℂ)/(q:ℂ))^w = (M:ℂ)^w / (q:ℂ)^w := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : Complex.log (M:ℂ) = (Real.log M : ℂ) := by rw [← Complex.ofReal_natCast M, Complex.ofReal_log (Nat.cast_nonneg M)]
  have hlogq : Complex.log (q:ℂ) = (Real.log q : ℂ) := by rw [← Complex.ofReal_natCast q, Complex.ofReal_log (Nat.cast_nonneg q)]
  have hlogdiv : Complex.log ((M:ℂ)/(q:ℂ)) = ((Real.log M - Real.log q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast M, ← Complex.ofReal_natCast q, ← Complex.ofReal_div,
      ← Complex.ofReal_log (by positivity)]
    congr 1; exact Real.log_div hMR.ne' hqR.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hMC hqC), Complex.cpow_def_of_ne_zero hMC,
    Complex.cpow_def_of_ne_zero hqC, hlogdiv, hlogM, hlogq, ← Complex.exp_sub]
  congr 1; push_cast; ring
private lemma cpow_mul_div_base_nat (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (s : ℂ) : (q:ℂ)^(-s) * (((M:ℂ)/(q:ℂ)))^(-s) = (M:ℂ)^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cpow_div_nat q M hq hM (-s)]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by simp [hqC]
  field_simp [hqpow]
private lemma cpow_one_sub_nat (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(1-s) = (M:ℂ) * (M:ℂ)^(-s) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
private lemma cpow_neg_sub_one_nat (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(-s-1) = (M:ℂ)^(-s) / (M:ℂ) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]
private lemma cpow_frac_aux (q n a : ℕ) (hq : 0 < q) (hna : 0 < q*n+a) (s : ℂ) : (q:ℂ)^(-s) * (((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s)) = (((q*n+a:ℕ):ℂ))^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((q*n+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; exact cpow_mul_div_base_nat q (q*n+a) hq hna s
private lemma cpow_half_aux (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s))/2) = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; have h := cpow_mul_div_base_nat q (3*q+a) hq hMpos s
  calc (q:ℂ)^(-s) * (((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s))/2)
      = ((q:ℂ)^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s)))/2 := by ring
    _ = (((3*q+a:ℕ):ℂ))^(-s)/2 := by rw [h]
    _ = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by ring
private lemma cpow_pole_aux (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(1-s))/(s-1)) = (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat q (3*q+a) hq hMpos (1-s)]; rw [cpow_one_sub_nat (3*q+a) hMpos s, cpow_one_sub_nat q hq s]; have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma cpow_B2_aux (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * (s * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s-1))) / 12) = (((3*q+a:ℕ):ℂ))^(-s) * (((q:ℂ)*s)/(12*(((3*q+a:ℕ):ℂ)))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat q (3*q+a) hq hMpos (-s-1)]; rw [cpow_neg_sub_one_nat (3*q+a) hMpos s, cpow_neg_sub_one_nat q hq s]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma EM2_single_eq (q : ℕ) (hq : 0 < q) (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) : (q:ℂ)^(-s) * ( ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))) + ((3:ℂ) + (a:ℂ)/q)^(1-s)/(s-1) + ((3:ℂ) + (a:ℂ)/q)^(-s)/2 + s * ((3:ℂ) + (a:ℂ)/q)^(-s-1)/12) = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s)) + (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))
      = ∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro n hn; have hna : 0 < q*n+a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_aux q a hq s, cpow_half_aux q a hq s, cpow_B2_aux q a hq s]; ring
private lemma norm_nat_cpow_neg_le_one (n : ℕ) (hn1 : 1 ≤ n) (s : ℂ) (hs : 0 ≤ s.re) : ‖(n : ℂ)^(-s)‖ ≤ 1 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-s).re = -s.re := by simp
  rw [hre]; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
private lemma B_iter_approx (n : ℕ) (hn20 : 2 ≤ n) (σ : ℚ) (hσ0 : 0 ≤ σ) (U : ℚ × ℚ) (Bseq : ℕ → ℚ × ℚ) (hBase : ‖(n : ℂ)^(-((σ : ℂ) + ((11/10 : ℚ) : ℂ) * Complex.I)) - (((Bseq 0).1 : ℂ) + ((Bseq 0).2 : ℂ) * Complex.I)‖ ≤ 1/25000) (hUerr : ‖(n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - (((U.1 : ℂ) + (U.2 : ℂ) * Complex.I))‖ ≤ 1/50000) (hUnorm : ‖(((U.1 : ℂ) + (U.2 : ℂ) * Complex.I))‖ ≤ 1 + 1/50000) (hRec : ∀ j : ℕ, j < 23 → Bseq (j+1) = (((⌊(10:ℚ)^6 * ((Bseq j).1*U.1 - (Bseq j).2*U.2)⌋ : ℚ)/(10:ℚ)^6), ((⌊(10:ℚ)^6 * ((Bseq j).1*U.2 + (Bseq j).2*U.1)⌋ : ℚ)/(10:ℚ)^6))) : ∀ k : ℕ, k ≤ 23 → ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - (((Bseq k).1 : ℂ) + ((Bseq k).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  have hmain : ∀ k : ℕ, k ≤ 23 →
      ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) -
        (((Bseq k).1 : ℂ) + ((Bseq k).2 : ℂ) * Complex.I)‖ ≤ ((k:ℝ)+2)*3/100000 := by
    intro k; induction k with
    | zero =>
      intro _; have h := hBase; have h' : ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + ((0:ℕ):ℚ)/5) : ℚ) : ℂ) * Complex.I)) -
          (((Bseq 0).1 : ℂ) + ((Bseq 0).2 : ℂ) * Complex.I)‖ ≤ 1/25000 := by
        simpa [show ((11/10 : ℚ) + ((0:ℕ):ℚ)/5) = (11/10 : ℚ) by norm_num] using h
      exact h'.trans (by norm_num)
    | succ k ih =>
      intro hk; have hk22 : k ≤ 23 := by omega
      have ihk := ih hk22; have hn1 : 1 ≤ n := by omega
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; have Hmul : ∀ z w : ℚ × ℚ, TC (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1) = TC z * TC w := by intro z w; dsimp only [TC]; exact pair_mul_toC z w
      have hround : ‖TC (Bseq k) * TC U - TC (Bseq (k+1))‖ ≤ 2/1000000 := by rw [← Hmul (Bseq k) U, hRec k (by omega)]; have h := round6_pair_error (((Bseq k).1*U.1 - (Bseq k).2*U.2), ((Bseq k).1*U.2 + (Bseq k).2*U.1)); simpa [TC] using h
      have hvnorm : ‖(n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I))‖ = 1 := by
        have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (-(((1/5:ℚ):ℂ) * Complex.I)).re = 0 := by simp
        rw [hre, Real.rpow_zero]
      have hnorm_sk : ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I))‖ ≤ 1 := by
        apply norm_nat_cpow_neg_le_one n hn1; have hre : (((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)).re = (σ : ℝ) := by simp
        rw [hre]; exact_mod_cast hσ0
      have hTCbound : ‖TC (Bseq k)‖ ≤ 1 + 1/1000 := by
        have hb : ((k:ℝ)+2)*3/100000 ≤ 1/1000 := by
          have hk' : (k:ℝ) ≤ 23 := by exact_mod_cast hk22
          nlinarith
        have ebound : ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) -
            TC (Bseq k)‖ ≤ 1/1000 := ihk.trans hb
        have h1 : ‖TC (Bseq k)‖ ≤ ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I))‖ +
            ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - TC (Bseq k)‖ := by
          calc ‖TC (Bseq k)‖ = ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) -
              ((n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - TC (Bseq k))‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        linarith [hnorm_sk, ebound]
      have hsplit : (n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + ((k+1 : ℕ) : ℚ)/5) : ℚ) : ℂ) * Complex.I)) =
          (n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) *
          (n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) := by
        rw [← Complex.cpow_add _ _ hnC]; congr 1; push_cast; ring
      have hA : ‖((n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - TC (Bseq k)) *
            (n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I))‖ ≤ ((k:ℝ)+2)*3/100000 := by
        rw [norm_mul, hvnorm, mul_one]; exact ihk
      have hCprod : ‖TC (Bseq k)‖ * ‖(n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - TC U‖ ≤
          (1 + 1/1000) * (1/50000) := by
        exact mul_le_mul hTCbound hUerr (norm_nonneg _) (by norm_num)
      have htri : ‖(n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + ((k+1 : ℕ) : ℚ)/5) : ℚ) : ℂ) * Complex.I)) -
          TC (Bseq (k+1))‖ ≤
          ((k:ℝ)+2)*3/100000 + 2/1000000 + (1 + 1/1000)*(1/50000) := by
        rw [hsplit]; have e1 : (n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) *
              (n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - TC (Bseq (k+1)) =
            ((n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - TC (Bseq k)) *
              (n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) +
            (TC (Bseq k) * TC U - TC (Bseq (k+1))) +
            TC (Bseq k) * ((n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - TC U) := by ring
        rw [e1]; refine (norm_add_le _ _).trans ?_; have ha := norm_add_le
          (((n : ℂ)^(-((σ : ℂ) + ((((11/10 : ℚ) + (k : ℚ)/5) : ℚ) : ℂ) * Complex.I)) - TC (Bseq k)) *
              (n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)))
          (TC (Bseq k) * TC U - TC (Bseq (k+1)))
        have h3 : ‖TC (Bseq k) * ((n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - TC U)‖ =
            ‖TC (Bseq k)‖ * ‖(n : ℂ)^(-(((1/5 : ℚ) : ℂ) * Complex.I)) - TC U‖ := norm_mul _ _
        linarith [ha, h3, hA, hround, hCprod]
      have hfin : ((k:ℝ)+2)*3/100000 + 2/1000000 + (1 + 1/1000)*(1/50000)
          ≤ (((k+1:ℕ):ℝ) + 2)*3/100000 := by
        push_cast; nlinarith
      exact htri.trans hfin
  intro k hk; have h := hmain k hk; have hb : ((k:ℝ)+2)*3/100000 ≤ 1/1000 := by
    have hk' : (k:ℝ) ≤ 23 := by exact_mod_cast hk
    nlinarith
  exact h.trans hb
private lemma TC_norm_sq (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 = ((z.1^2 + z.2^2 : ℚ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; push_cast; ring
private lemma TC_norm_le_gabs1 (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ ((|z.1| + |z.2| : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; have h1 : ((|z.1| + |z.2| : ℚ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by push_cast; simp [Rat.cast_abs]
  rw [h1]
private lemma grid_point_bound (q : ℕ) (hq3 : 3 ≤ q) (hq5 : q ≤ 5) (σ t Tb Cσ sumU : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimTb : s.im ≤ (Tb : ℝ)) (hsim57 : s.im ≤ 57/10) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 7/8) (ht1 : 11/10 ≤ t) (ht6 : t ≤ 57/10) (hσc0 : σ - 1/8 ≤ s.re) (hσc1 : s.re ≤ σ + 1/8) (htc0 : t - 1/10 ≤ s.im) (htc1 : s.im ≤ t + 1/10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 161/1000) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000) (hB1 : B 1 = (1,0)) (hwnorm : ∀ a ∈ Finset.Icc 1 4, ‖(((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1) (hsumU0 : 0 ≤ sumU) (hCσ : 1/(s.re + 1) ≤ (Cσ : ℝ)) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sum4 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (gadd (f 1) (f 2)) (f 3)) (f 4);  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sum4 fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/8); let tmax := min (t + 1/10) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (161/1000)^(j + 1); Eb + 1/20 + 1/10 + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2); 
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I;
    checkCase q w B σ t Tb Cσ sumU = true →
    ‖(Finset.Icc 1 4).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))))‖
      ≥ ((((min 1 (σ + 1/8))^2 + min 1 (σ + 1/8) + 1/2 + (min (t + 1/10) Tb)^2)/12 * (q : ℚ) * sumU * Cσ + 1/20 + 1/100 : ℚ) : ℝ) := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sum4 Rcoef Tcoef Acoef hrhs checkCase TC hcheck; have hqpos : 0 < q := by omega
  have hrat : gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2 := by have h := hcheck; simp only [checkCase] at h; exact of_decide_eq_true h
  set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs0def; set wc : ℂ := s - s0 with hwcdef; have hwc : ‖wc‖ ≤ 161/1000 := by simpa [hwcdef, hs0def] using hcell
  have hx : s0 - 1 ≠ 0 := by
    intro hzero; have h1 : s0 = 1 := sub_eq_zero.mp hzero; have hnorm : ‖s - 1‖ ≤ 161/1000 := by rw [← h1]; simpa [hwcdef] using hcell
    have hge : (1:ℝ) ≤ ‖s - 1‖ := by
      have := Complex.im_le_norm (s - 1); have him : (s - 1).im = s.im := by simp
      rw [him] at this; linarith
    linarith
  have hident := poly_extract q hqpos σ t B w s hx; let Cc : ℕ → ℂ := fun k => TC (Acoef q w B σ t k); let TpolyA : ℂ := (Finset.range 17).sum (fun k => Cc k * wc^k); have hident' : (Finset.Icc 1 4).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = TpolyA := by
    simpa only [TC, TpolyA, Cc, s0, wc, logC] using hident
  have hnorm_sq : ‖Cc 0‖^2 = (gnorm2 (Acoef q w B σ t 0) : ℝ) := by dsimp only [Cc, TC, gnorm2]; exact TC_norm_sq (Acoef q w B σ t 0)
  have hC0_ge : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ ‖Cc 0‖ := by
    by_cases hpos : (0:ℝ) ≤ (hrhs q w B σ t Tb Cσ sumU : ℝ)
    · have hsq : (hrhs q w B σ t Tb Cσ sumU : ℝ)^2 ≤ ‖Cc 0‖^2 := by
        rw [hnorm_sq]; exact_mod_cast hrat
      have hsqrt := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt
    · have hneg : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ 0 := le_of_not_ge hpos
      exact hneg.trans (norm_nonneg _)
  let derivQ : ℚ := (Finset.range 16).sum (fun j => gabs1 (Acoef q w B σ t (j+1)) * (161/1000)^(j+1)); have hderiv : ‖TpolyA - Cc 0‖ ≤ (derivQ : ℝ) := by
    have hsp : TpolyA = Cc 0 + (Finset.range 16).sum (fun j => Cc (j+1) * wc^(j+1)) := by dsimp only [TpolyA]; rw [show (17:ℕ) = 16 + 1 by decide, Finset.sum_range_succ']; simp only [pow_zero, mul_one]; exact add_comm _ _
    rw [hsp, add_sub_cancel_left]; refine (norm_sum_le _ _).trans ?_
    calc (Finset.range 16).sum (fun j => ‖Cc (j+1) * wc^(j+1)‖)
        ≤ (Finset.range 16).sum (fun j => ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) * (161/1000)^(j+1)) := by
          refine Finset.sum_le_sum ?_; intro j hj; rw [norm_mul, norm_pow]; have h1 : ‖Cc (j+1)‖ ≤ ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) := by dsimp only [Cc, TC, gabs1]; exact TC_norm_le_gabs1 (Acoef q w B σ t (j+1))
          have h2 : ‖wc‖^(j+1) ≤ (161/1000:ℝ)^(j+1) := pow_le_pow_left₀ (norm_nonneg _) hwc _; exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (derivQ : ℝ) := by dsimp only [derivQ]; push_cast; ring
  have hTpoly_low : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) ≤ ‖TpolyA‖ := by
    have htri : ‖Cc 0‖ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := by
      calc ‖Cc 0‖ = ‖TpolyA + (Cc 0 - TpolyA)‖ := by congr 1; ring
        _ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri; linarith
  let Tactual : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))
  let TpolyF : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)
  have hpolyerr : ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a) -
      (Finset.Icc 1 4).sum (fun a => TC (w a) * TpolyF a)‖ ≤ 1/10 := by
    have hl1 : (((logC 1 : ℚ) : ℝ)) = 0 := by dsimp [logC]; norm_num
    have hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |((logC n : ℚ) : ℝ)| ≤ 3 := by
      intro n hn2 hn19; have htab : ((logC n : ℚ) : ℝ) = ((fun n : ℕ => if n = 1 then (0:ℚ)
        else if n = 2 then (34657359:ℚ)/(50000000)
        else if n = 3 then (1098612287:ℚ)/(1000000000)
        else if n = 4 then (34657359:ℚ)/(25000000)
        else if n = 5 then (160943791:ℚ)/(100000000)
        else if n = 6 then (1791759467:ℚ)/(1000000000)
        else if n = 7 then (1945910147:ℚ)/(1000000000)
        else if n = 8 then (103972077:ℚ)/(50000000)
        else if n = 9 then (87888983:ℚ)/(40000000)
        else if n = 10 then (230258509:ℚ)/(100000000)
        else if n = 11 then (239789527:ℚ)/(100000000)
        else if n = 12 then (2484906647:ℚ)/(1000000000)
        else if n = 13 then (512989871:ℚ)/(200000000)
        else if n = 14 then (2639057327:ℚ)/(1000000000)
        else if n = 15 then (1354025099:ℚ)/(500000000)
        else if n = 16 then (34657359:ℚ)/(12500000)
        else if n = 17 then (2833213341:ℚ)/(1000000000)
        else if n = 18 then (578074351:ℚ)/(200000000)
        else if n = 19 then (46006859:ℚ)/(15625000)
        else 0) n : ℝ) := by simp [logC]
      rw [htab]; interval_cases n <;> norm_num
    have hl : ∀ n : ℕ, 2 ≤ n → n ≤ 19 → |Real.log (n : ℝ) - ((logC n : ℚ) : ℝ)| ≤ 1/100000 := by intro n hn2 hn19; have h := logC_bound n hn2 hn19; simpa [logC] using h
    have hl1' : ∀ n, n = 1 → ((logC n : ℚ) : ℝ) = 0 := by intro n hn; subst hn; simp [logC]
    have hres := poly_approx_aux q hq3 hq5 (fun a => TC (w a)) (fun a ha1 ha4 => hwnorm a (Finset.mem_Icc.mpr ⟨ha1, ha4⟩))
      σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsim57 hcell
      (fun n => TC (B n)) (fun n => ((logC n : ℚ) : ℝ))
      (by
        intro n hn2 hn19; exact hB n hn2 hn19)
      (by rw [hB1]; simp [TC])
      hl (by simp [hl1]) hl3
    have hTactual : (fun a => TC (w a) * Tactual a) = fun a =>
        TC (w a) * ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
         + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := rfl
    simpa [Tactual, TpolyF, s0, wc, TC] using hres
  have hA_lower : ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a)‖ ≥
      (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - 1/10 := by
    have hpoly_eq : (Finset.Icc 1 4).sum (fun a => TC (w a) * TpolyF a) = TpolyA := hident'; have htri : ‖TpolyA‖ ≤ ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a)‖ +
        ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a) -
         (Finset.Icc 1 4).sum (fun a => TC (w a) * TpolyF a)‖ := by
      rw [← hpoly_eq]
      calc ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * TpolyF a)‖ =
          ‖(Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a) -
            ((Finset.Icc 1 4).sum (fun a => TC (w a) * Tactual a) -
             (Finset.Icc 1 4).sum (fun a => TC (w a) * TpolyF a))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hfinal : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - 1/10 =
      ((((min 1 (σ + 1/8))^2 + min 1 (σ + 1/8) + 1/2 + (min (t + 1/10) Tb)^2)/12 * (q : ℚ) * sumU * Cσ) + 1/20 + 1/100 : ℚ) := by
    dsimp only [hrhs, derivQ]; push_cast; ring
  rw [← hfinal]; exact hA_lower
open Complex
private lemma two_pi_exp_le : 2 * Real.pi * Real.exp 1 ≤ 171 / 10 := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hprod : Real.pi * Real.exp 1 ≤ (31416 / 10000 : ℝ) * (27182818286 / 10000000000 : ℝ) :=
    mul_le_mul hpi he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  norm_num at hprod ⊢; linarith
private lemma height_le_tbOf (j : Fin 5) : 2 * Real.pi * Real.exp 1 / ((if j.val = 0 then 3 else if j.val = 1 then 4 else 5 : ℕ) : ℝ) ≤ ((if j.val = 0 then (57/10 : ℚ) else if j.val = 1 then (428/100 : ℚ) else (342/100 : ℚ) : ℚ) : ℝ) := by fin_cases j <;> norm_num <;> linarith [two_pi_exp_le]
private lemma qOf_mem (j : Fin 5) :
    let q := (if j.val = 0 then 3 else if j.val = 1 then 4 else 5 : ℕ)
    q = 3 ∨ q = 4 ∨ q = 5 := by
  intro q; fin_cases j <;> simp [q]
private lemma tbOf_le (j : Fin 5) : ((if j.val = 0 then (57/10 : ℚ) else if j.val = 1 then (428/100 : ℚ) else (342/100 : ℚ) : ℚ) : ℝ) ≤ 57/10 := by fin_cases j <;> norm_num
private lemma sumUOf_nonneg (j : Fin 5) : 0 ≤ ((if j.val ≤ 1 then (3/50 : ℚ) else (29/500 : ℚ) : ℚ) : ℝ) := by fin_cases j <;> norm_num
private lemma sumUOf_eq (j : Fin 5) : ((if (if j.val = 0 then 3 else if j.val = 1 then 4 else 5 : ℕ) = 3 then (3/50 : ℝ) else if (if j.val = 0 then 3 else if j.val = 1 then 4 else 5 : ℕ) = 4 then (3/50 : ℝ) else (29/500 : ℝ))) = ((if j.val ≤ 1 then (3/50 : ℚ) else (29/500 : ℚ) : ℚ) : ℝ) := by fin_cases j <;> norm_num
private lemma Ubound (b : ℕ) (hb : 0 < b) (u : ℚ) (hu : 0 < u) (hsq : (1 / ((b : ℝ) * (u : ℝ)))^2 ≤ (b : ℝ)) : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (u : ℝ) := by
  have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hsqrt : (1 / ((b:ℝ)*(u:ℝ))) ≤ Real.sqrt (b:ℝ) := Real.le_sqrt_of_sq_le hsq; have hpos : 0 < (b:ℝ) * (u:ℝ) := by positivity
  have hleft : ((b:ℝ)*(u:ℝ)) * (1/((b:ℝ)*(u:ℝ))) = 1 := by field_simp
  have h2 : (1:ℝ) ≤ (b:ℝ)*(u:ℝ)*Real.sqrt (b:ℝ) := by rw [← hleft]; exact mul_le_mul_of_nonneg_left hsqrt hpos.le
  have hrpow : ((b:ℝ)) ^ (-3/2 : ℝ) = 1 / ((b:ℝ) * Real.sqrt (b:ℝ)) := by
    rw [show (-3/2:ℝ) = (-1:ℝ) + (-(1/2):ℝ) by norm_num, Real.rpow_add hb0,
      Real.rpow_neg_one, Real.rpow_neg hb0.le, Real.sqrt_eq_rpow]
    field_simp [hb0.ne']
  rw [hrpow, div_le_iff₀ (by positivity : 0 < (b:ℝ)*Real.sqrt (b:ℝ))]; nlinarith [h2]
private lemma U_bound_all (b : ℕ) (hb10 : 10 ≤ b) (hb19 : b ≤ 19) : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((if b = 10 then (4/125:ℚ) else if b = 11 then (7/250:ℚ) else if b = 12 then (1/40:ℚ) else if b = 13 then (11/500:ℚ) else if b = 14 then (1/50:ℚ) else if b = 15 then (9/500:ℚ) else if b = 16 then (2/125:ℚ) else if b = 17 then (3/200:ℚ) else if b = 18 then (7/500:ℚ) else if b = 19 then (13/1000:ℚ) else 0 : ℚ) : ℝ) := by
  interval_cases b
  · simpa using Ubound 10 (by norm_num) (4/125) (by norm_num) (by norm_num)
  · simpa using Ubound 11 (by norm_num) (7/250) (by norm_num) (by norm_num)
  · simpa using Ubound 12 (by norm_num) (1/40) (by norm_num) (by norm_num)
  · simpa using Ubound 13 (by norm_num) (11/500) (by norm_num) (by norm_num)
  · simpa using Ubound 14 (by norm_num) (1/50) (by norm_num) (by norm_num)
  · simpa using Ubound 15 (by norm_num) (9/500) (by norm_num) (by norm_num)
  · simpa using Ubound 16 (by norm_num) (2/125) (by norm_num) (by norm_num)
  · simpa using Ubound 17 (by norm_num) (3/200) (by norm_num) (by norm_num)
  · simpa using Ubound 18 (by norm_num) (7/500) (by norm_num) (by norm_num)
  · simpa using Ubound 19 (by norm_num) (13/1000) (by norm_num) (by norm_num)
private lemma term_chi_rpow_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (hb1 : 1 ≤ b) (sre : ℝ) (hsre : 1/2 ≤ sre) (U : ℚ) (hU : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (U : ℝ)) : ‖χ a‖ * ((b : ℕ) : ℝ)^(-sre - 1) ≤ (U : ℝ) := by
  have hnorm : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ (a : ZMod q); have hnonneg : 0 ≤ (((b : ℕ) : ℝ))^(-sre - 1) := Real.rpow_nonneg (by positivity) _; have h1 : ‖χ a‖ * (((b : ℕ) : ℝ))^(-sre - 1) ≤ 1 * (((b : ℕ) : ℝ))^(-sre - 1) :=
    mul_le_mul_of_nonneg_right hnorm hnonneg
  have hb1' : (1:ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb1
  have h2 : (((b : ℕ) : ℝ))^(-sre - 1) ≤ (((b : ℕ) : ℝ))^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
  have h3 : (((b : ℕ) : ℝ))^(-3/2 : ℝ) ≤ (U : ℝ) := by simpa using hU
  rw [one_mul] at h1; linarith
open Complex
private lemma character_row_rat {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hsmall : q = 3 ∨ q = 4 ∨ q = 5) :
    let qOf := fun j : ℕ => if j = 0 then 3 else if j = 1 then 4 else 5
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0))
    ∃ j : Fin 5, qOf j.val = q ∧ ∀ a ∈ Finset.Icc 1 q,
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a := by
  intro qOf wOf; have hI : (((0,1) : ℚ × ℚ).1 : ℂ) + (((0,1) : ℚ × ℚ).2 : ℂ) * Complex.I = Complex.I := by norm_num
  have hmi : (((0,-1) : ℚ × ℚ).1 : ℂ) + (((0,-1) : ℚ × ℚ).2 : ℂ) * Complex.I = -Complex.I := by norm_num
  rcases hsmall with rfl | rfl | rfl
  · have h0 : χ (0 : ZMod 3) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 3).not.mpr (by decide))
    have hmod : χ ((3:ℕ) : ZMod 3) = 0 := by rw [ZMod.natCast_self]; exact h0
    have hu : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ; rw [hu] at hs; simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3))), Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))), Finset.sum_singleton, map_one, h0] at hs; have h2 : χ ((2:ℕ) : ZMod 3) = -1 := by linear_combination hs
    refine ⟨0, rfl, ?_⟩; intro a ha; obtain ⟨hal, hah⟩ := Finset.mem_Icc.mp ha; interval_cases a
    · simpa [wOf] using (map_one χ).symm
    · simpa [wOf] using h2.symm
    · simpa [wOf] using hmod.symm
  · have h0 : χ (0 : ZMod 4) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 4).not.mpr (by decide))
    have hmod : χ (4 : ZMod 4) = 0 := by rw [show (4 : ZMod 4) = 0 by decide]; exact h0
    have h2 : χ (2 : ZMod 4) = 0 := by apply χ.map_nonunit; exact (ZMod.isUnit_iff_coprime 2 4).not.mpr (by decide)
    have hu : (Finset.univ : Finset (ZMod 4)) = {0,1,2,3} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ; rw [hu] at hs; simp only [Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1,2,3} : Finset (ZMod 4))), Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2,3} : Finset (ZMod 4))), Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))), Finset.sum_singleton, map_one, h0,h2] at hs; have h3 : χ (3 : ZMod 4) = -1 := by linear_combination hs
    have h2' : χ ((2:ℕ) : ZMod 4) = 0 := by simpa using h2
    have h3' : χ ((3:ℕ) : ZMod 4) = -1 := by simpa using h3
    have hmod' : χ ((4:ℕ) : ZMod 4) = 0 := by simpa using hmod
    refine ⟨1, rfl, ?_⟩; intro a ha; obtain ⟨hal, hah⟩ := Finset.mem_Icc.mp ha; interval_cases a
    · simpa [wOf] using (map_one χ).symm
    · simpa [wOf] using h2'.symm
    · simpa [wOf] using h3'.symm
    · simpa [wOf] using hmod'.symm
  · let x := χ (2 : ZMod 5)
    have h0 : χ (0 : ZMod 5) = 0 := χ.map_nonunit ((ZMod.isUnit_iff_coprime 0 5).not.mpr (by decide)); have hmod : χ (5 : ZMod 5) = 0 := by rw [show (5 : ZMod 5) = 0 by decide]; exact h0
    have h3 : χ (3 : ZMod 5) = x^3 := by rw [← map_pow]; rfl
    have h4 : χ (4 : ZMod 5) = x^2 := by rw [← map_pow]; rfl
    have hu : (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
    have hs := MulChar.sum_eq_zero_of_ne_one hχ; rw [hu] at hs; simp only [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1,2,3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2,3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3,4} : Finset (ZMod 5))), Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), Finset.sum_singleton, map_one, h0,h3,h4] at hs; have hp : (x+1)*((x-Complex.I)*(x+Complex.I)) = 0 := by linear_combination hs - (x+1)*Complex.I_sq
    have h2' : χ ((2:ℕ) : ZMod 5) = x := by simpa [x]
    have h3' : χ ((3:ℕ) : ZMod 5) = x^3 := by simpa using h3
    have h4' : χ ((4:ℕ) : ZMod 5) = x^2 := by simpa using h4
    have hmod' : χ ((5:ℕ) : ZMod 5) = 0 := by simpa using hmod
    rcases mul_eq_zero.mp hp with h | h
    · have hx : x = -1 := by linear_combination h
      refine ⟨2,rfl,?_⟩; intro a ha; obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha; interval_cases a
      · simpa [wOf] using (map_one χ).symm
      · simpa [wOf] using hx.symm.trans h2'.symm
      · rw [h3', hx]; norm_num [wOf]
      · rw [h4', hx]; norm_num [wOf]
      · simpa [wOf] using hmod'.symm
    · rcases mul_eq_zero.mp h with h | h
      · have hx : x = Complex.I := sub_eq_zero.mp h
        refine ⟨3,rfl,?_⟩; intro a ha; obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha; interval_cases a
        · simpa [wOf] using (map_one χ).symm
        · rw [h2', hx]; simp [wOf]
        · rw [h3', hx]; simp [wOf, Complex.I_sq]
        · rw [h4', hx]; simp [wOf, Complex.I_sq]
        · simpa [wOf] using hmod'.symm
      · have hx : x = -Complex.I := eq_neg_of_add_eq_zero_left h
        refine ⟨4,rfl,?_⟩; intro a ha; obtain ⟨hal,hah⟩ := Finset.mem_Icc.mp ha; interval_cases a
        · simpa [wOf] using (map_one χ).symm
        · rw [h2', hx]; simp [wOf]
        · rw [h3', hx]; simp [wOf]
          have hcube : (-Complex.I)^3 = Complex.I := by
            calc (-Complex.I)^3 = -(Complex.I^3) := by ring
              _ = Complex.I := by rw [show (3:ℕ) = 2 + 1 by norm_num, pow_succ, Complex.I_sq]; ring
          exact hcube.symm
        · rw [h4', hx]; simp [wOf, Complex.I_sq]
        · simpa [wOf] using hmod'.symm
private lemma wOf_norm_le (j : Fin 5) (a : ℕ) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0))
    ‖(((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
  intro wOf; fin_cases j <;>
    (by_cases h1 : a = 1 <;> by_cases h2 : a = 2 <;> by_cases h3 : a = 3 <;> by_cases h4 : a = 4 <;>
      simp [wOf, h1, h2, h3, h4])
open Complex
private lemma sum_norm_rpow_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q = 3 ∨ q = 4 ∨ q = 5) (sre : ℝ) (hsre : 1/2 ≤ sre) : ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1) ≤ (if q = 3 then (3/50:ℝ) else if q = 4 then (3/50:ℝ) else (29/500:ℝ)) := by
  have hchiq : χ ((q : ℕ) : ZMod q) = 0 := by rw [ZMod.natCast_self]; exact χ.map_zero' (by rcases hq with rfl|rfl|rfl <;> decide)
  rcases hq with rfl | rfl | rfl
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=2) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=1) (by norm_num)]
    simp only [Finset.sum_singleton, hchiq, norm_zero, zero_mul, zero_add, Finset.Icc_self]; have h1 : (10:ℝ)^(-sre-1) ≤ (4/125 : ℝ) := by
      have h := term_chi_rpow_le χ 1 10 (by norm_num) sre hsre (4/125)
          (by simpa using U_bound_all 10 (by norm_num) (by norm_num))
      have hc : ‖χ ((1:ℕ) : ZMod 3)‖ = 1 := by simp
      rw [hc, one_mul] at h; simpa using h
    have h2 : ‖χ (2 : ZMod 3)‖ * (11:ℝ)^(-sre-1) ≤ (7/250 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 2 11 (by norm_num) sre hsre (7/250)
          (by simpa using U_bound_all 11 (by norm_num) (by norm_num))
    norm_num; linarith
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=3) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=2) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=1) (by norm_num)]
    simp only [Finset.sum_singleton, hchiq, norm_zero, zero_mul, zero_add, add_zero, Finset.Icc_self]; have h1 : (13:ℝ)^(-sre-1) ≤ (11/500 : ℝ) := by
      have h := term_chi_rpow_le χ 1 13 (by norm_num) sre hsre (11/500)
          (by simpa using U_bound_all 13 (by norm_num) (by norm_num))
      have hc : ‖χ ((1:ℕ) : ZMod 4)‖ = 1 := by simp
      rw [hc, one_mul] at h; simpa using h
    have h2 : ‖χ (2 : ZMod 4)‖ * (14:ℝ)^(-sre-1) ≤ (1/50 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 2 14 (by norm_num) sre hsre (1/50)
          (by simpa using U_bound_all 14 (by norm_num) (by norm_num))
    have h3 : ‖χ (3 : ZMod 4)‖ * (15:ℝ)^(-sre-1) ≤ (9/500 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 3 15 (by norm_num) sre hsre (9/500)
          (by simpa using U_bound_all 15 (by norm_num) (by norm_num))
    norm_num; linarith
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=4) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=3) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=2) (by norm_num),
        Finset.sum_Icc_succ_top (a:=1) (b:=1) (by norm_num)]
    simp only [Finset.sum_singleton, hchiq, norm_zero, zero_mul, zero_add, add_zero, Finset.Icc_self]; have h1 : (16:ℝ)^(-sre-1) ≤ (2/125 : ℝ) := by
      have h := term_chi_rpow_le χ 1 16 (by norm_num) sre hsre (2/125)
          (by simpa using U_bound_all 16 (by norm_num) (by norm_num))
      have hc : ‖χ ((1:ℕ) : ZMod 5)‖ = 1 := by simp
      rw [hc, one_mul] at h; simpa using h
    have h2 : ‖χ (2 : ZMod 5)‖ * (17:ℝ)^(-sre-1) ≤ (3/200 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 2 17 (by norm_num) sre hsre (3/200)
          (by simpa using U_bound_all 17 (by norm_num) (by norm_num))
    have h3 : ‖χ (3 : ZMod 5)‖ * (18:ℝ)^(-sre-1) ≤ (7/500 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 3 18 (by norm_num) sre hsre (7/500)
          (by simpa using U_bound_all 18 (by norm_num) (by norm_num))
    have h4 : ‖χ (4 : ZMod 5)‖ * (19:ℝ)^(-sre-1) ≤ (13/1000 : ℝ) := by
      simpa using
        term_chi_rpow_le χ 4 19 (by norm_num) sre hsre (13/1000)
          (by simpa using U_bound_all 19 (by norm_num) (by norm_num))
    norm_num; linarith
private lemma q_rpow_base_eq (q a : ℕ) (hq : 0 < q) (s : ℝ) : (q : ℝ)^(-s) * ((3 : ℝ) + (a : ℝ) / (q : ℝ))^(-s-1) = (q : ℝ) * ((3*q + a : ℕ) : ℝ)^(-s-1) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hM0 : (0:ℝ) < ((3*q + a : ℕ):ℝ) := by positivity
  have hbase : (3:ℝ) + (a:ℝ)/(q:ℝ) = ((3*q+a:ℕ):ℝ)/(q:ℝ) := by push_cast; field_simp [hq0.ne']
  rw [hbase, Real.div_rpow hM0.le hq0.le]; have hqid : (q:ℝ)^(-s) = (q:ℝ) * (q:ℝ)^(-s-1) := by
    calc (q:ℝ)^(-s) = (q:ℝ)^(1 + (-s-1)) := by congr 1; ring
      _ = (q:ℝ)^1 * (q:ℝ)^(-s-1) := Real.rpow_add hq0 1 _
      _ = (q:ℝ) * (q:ℝ)^(-s-1) := by rw [Real.rpow_one]
  have hqpow : (q:ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'; have hMpow : ((3*q+a:ℕ):ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'; rw [mul_div_assoc', div_eq_iff hqpow, hqid] <;> ring
private lemma q_rpow_sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (sre : ℝ) : (q:ℝ)^(-sre) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) = (q:ℝ) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by
  have hq : 0 < q := NeZero.pos q; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have hb := q_rpow_base_eq q a hq sre
  calc (q:ℝ)^(-sre) * (‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1))
      = ‖χ a‖ * ((q:ℝ)^(-sre) * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) := by ring
    _ = ‖χ a‖ * ((q:ℝ) * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by rw [hb]
    _ = (q:ℝ) * (‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by ring
open Complex
private lemma EM2_error_le_Eb {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (σ t Tb Cσ sumU : ℚ) (hsimTb : s.im ≤ (Tb:ℝ)) (hσc1 : s.re ≤ (σ:ℝ) + 1/8) (htc1 : s.im ≤ (t:ℝ) + 1/10) (hCσ : 1/(s.re + 1) ≤ (Cσ:ℝ)) (hsumU0 : 0 ≤ (sumU:ℝ)) (hsumU : (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) ≤ (q:ℝ) * (sumU:ℝ)) : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤ ((((min 1 (σ + 1/8))^2 + min 1 (σ + 1/8) + 1/2 + (min (t + 1/10) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ) := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  let smaxR : ℝ := ((min 1 (σ + 1/8) : ℚ) : ℝ); let tmaxR : ℝ := ((min (t + 1/10) Tb : ℚ) : ℝ); have hsmax : s.re ≤ smaxR := by dsimp only [smaxR]; rw [Rat.cast_min]; push_cast; exact le_min hsre1 hσc1
  have htmax : s.im ≤ tmaxR := by dsimp only [tmaxR]; rw [Rat.cast_min]; push_cast; exact le_min htc1 hsimTb
  have hsre_nonneg : 0 ≤ s.re := by linarith
  have hsim_nonneg : 0 ≤ s.im := by linarith
  have hsmax_nonneg : 0 ≤ smaxR := by linarith
  have htmax_nonneg : 0 ≤ tmaxR := by linarith
  have hnorm_s : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_sp1 : ‖s + 1‖^2 = (s.re + 1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hre_sq : s.re^2 ≤ smaxR^2 := pow_le_pow_left₀ hsre_nonneg hsmax 2; have him_sq : s.im^2 ≤ tmaxR^2 := pow_le_pow_left₀ hsim_nonneg htmax 2; have hnorm_s_le : ‖s‖^2 ≤ smaxR^2 + tmaxR^2 := by rw [hnorm_s]; linarith [hre_sq, him_sq]
  have hre1_le : s.re + 1 ≤ smaxR + 1 := by linarith
  have hre1_sq : (s.re + 1)^2 ≤ (smaxR + 1)^2 :=
    pow_le_pow_left₀ (by linarith) hre1_le 2
  have hnorm_sp1_le : ‖s + 1‖^2 ≤ (smaxR + 1)^2 + tmaxR^2 := by rw [hnorm_sp1]; linarith [hre1_sq, him_sq]
  have hprod : ‖s‖ * ‖s + 1‖ ≤ smaxR^2 + smaxR + 1/2 + tmaxR^2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖), hnorm_s_le, hnorm_sp1_le,
      norm_nonneg s, norm_nonneg (s + 1)]
  have hA : ‖s‖ * ‖s + 1‖ / 12 ≤ (smaxR^2 + smaxR + 1/2 + tmaxR^2)/12 := by linarith
  have hB0 : 0 ≤ (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) := by apply mul_nonneg (Real.rpow_nonneg hqpos.le _); apply Finset.sum_nonneg; intro a ha; apply mul_nonneg (norm_nonneg _); exact Real.rpow_nonneg (by positivity) _
  have hC0 : 0 ≤ 1/(s.re + 1) := by positivity
  have hA0 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have hstep : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)
      = (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1))) *
        (1/(s.re + 1)) := by ring
  rw [hstep]; have hmul1 : (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by
    exact mul_le_mul hA hsumU hB0 (by positivity)
  have hR0 : 0 ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by apply mul_nonneg (by positivity) (by positivity)
  have hmul2 : ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (1/(s.re + 1))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    exact mul_le_mul_of_nonneg_left hCσ hR0
  have hfinal : ((((min 1 (σ + 1/8))^2 + min 1 (σ + 1/8) + 1/2 + (min (t + 1/10) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ)
      = ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    dsimp only [smaxR, tmaxR]; rw [Rat.cast_min, Rat.cast_min]; push_cast; ring
  rw [hfinal]; have hmul1' := mul_le_mul_of_nonneg_right hmul1 hC0; exact hmul1'.trans hmul2
open Complex
private lemma norm_cell_le (s : ℂ) (σ t : ℚ) (hre0 : (σ:ℝ) - 1/8 ≤ s.re) (hre1 : s.re ≤ (σ:ℝ) + 1/8) (him0 : (t:ℝ) - 1/10 ≤ s.im) (him1 : s.im ≤ (t:ℝ) + 1/10) : ‖s - ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ≤ 161/1000 := by
  let z : ℂ := s - ((σ:ℂ) + (t:ℂ) * Complex.I); have hre : |z.re| ≤ 1/8 := by
    have h : z.re = s.re - (σ:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have him : |z.im| ≤ 1/10 := by
    have h : z.im = s.im - (t:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have hsq : ‖z‖^2 ≤ (161/1000)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have h1 : z.re^2 ≤ (1/8)^2 := by nlinarith [abs_le.mp hre]
    have h2 : z.im^2 ≤ (1/10)^2 := by nlinarith [abs_le.mp him]
    nlinarith [h1, h2]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z; change ‖z‖ ≤ 161/1000; nlinarith [sq_nonneg (‖z‖ - 161/1000), hsq, hz0]
private lemma maxk_bound_j (j : Fin 5) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ ((if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ) : ℚ) : ℝ) - 1) : ⌊5*x⌋₊ ≤ (if j.val = 0 then 23 else if j.val = 1 then 16 else 12) := by
  have hb : 5*x < ((if j.val = 0 then (24:ℕ) else if j.val = 1 then 17 else 13 : ℕ) : ℝ) := by
    have htmp : 5 * (((if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ) : ℚ) : ℝ) - 1) <
        ((if j.val = 0 then (24:ℕ) else if j.val = 1 then 17 else 13 : ℕ) : ℝ) := by
      fin_cases j <;> norm_num
    linarith
  have hfloor : ⌊5*x⌋₊ < (if j.val = 0 then 24 else if j.val = 1 then 17 else 13) := by rw [Nat.floor_lt (by positivity)]; exact hb
  fin_cases j <;> simp at hfloor ⊢ <;> omega
private lemma grid_sum_eq (j : Fin 5) (q : ℕ) (χ : DirichletCharacter ℂ q) (Ta : ℕ → ℂ) (hq : (if j.val = 0 then 3 else if j.val = 1 then 4 else 5 : ℕ) = q) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0));
    (∀ a ∈ Finset.Icc 1 q, (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a) →
    (Finset.Icc 1 4).sum (fun a => (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) * Ta a)
      = (Finset.Icc 1 q).sum (fun a => χ a * Ta a) := by
  intro wOf hwχ; fin_cases j <;> simp only [Fin.val_mk] at hq <;> norm_num at hq <;> subst q
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=3) (by norm_num)]
    have h4 : (((wOf 0 4).1 : ℂ) + ((wOf 0 4).2 : ℂ) * Complex.I) = 0 := by norm_num [wOf]
    rw [h4, zero_mul, add_zero]; exact Finset.sum_congr rfl (fun a ha => by rw [hwχ a ha])
  · exact Finset.sum_congr rfl (fun a ha => by rw [hwχ a ha])
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=4) (by norm_num)]
    have h5 : χ (5 : ZMod 5) = 0 := by rw [show (5:ZMod 5) = 0 by decide]; exact χ.map_zero' (by decide)
    have h5' : χ ((5:ℕ) : ZMod 5) * Ta 5 = 0 := by rw [show ((5:ℕ) : ZMod 5) = (5 : ZMod 5) by norm_num, h5, zero_mul]
    rw [h5', add_zero]; exact Finset.sum_congr rfl (fun a ha => by
      have ha' : a ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩; rw [hwχ a ha'])
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=4) (by norm_num)]
    have h5 : χ (5 : ZMod 5) = 0 := by rw [show (5:ZMod 5) = 0 by decide]; exact χ.map_zero' (by decide)
    have h5' : χ ((5:ℕ) : ZMod 5) * Ta 5 = 0 := by rw [show ((5:ℕ) : ZMod 5) = (5 : ZMod 5) by norm_num, h5, zero_mul]
    rw [h5', add_zero]; exact Finset.sum_congr rfl (fun a ha => by
      have ha' : a ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩; rw [hwχ a ha'])
  · rw [Finset.sum_Icc_succ_top (a:=1) (b:=4) (by norm_num)]
    have h5 : χ (5 : ZMod 5) = 0 := by rw [show (5:ZMod 5) = 0 by decide]; exact χ.map_zero' (by decide)
    have h5' : χ ((5:ℕ) : ZMod 5) * Ta 5 = 0 := by rw [show ((5:ℕ) : ZMod 5) = (5 : ZMod 5) by norm_num, h5, zero_mul]
    rw [h5', add_zero]; exact Finset.sum_congr rfl (fun a ha => by
      have ha' : a ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩; rw [hwχ a ha'])
private theorem B_all_approx :
  let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sum4 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (gadd (f 1) (f 2)) (f 3)) (f 4);  let qOf := fun j : ℕ => if j = 0 then 3 else if j = 1 then 4 else 5; let wOf : ℕ → ℕ → ℚ×ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0)); let sigOf := fun i : ℕ => if i = 0 then (5/8:ℚ) else (7/8:ℚ); let tOf := fun k : ℕ => (11/10:ℚ) + (k : ℚ)/5; let tbOf := fun j : ℕ => if j = 0 then (57/10:ℚ) else if j = 1 then (428/100:ℚ) else (342/100:ℚ); let csigOf := fun i : ℕ => if i = 0 then (2/3:ℚ) else (4/7:ℚ); let sumUOf := fun j : ℕ => if j ≤ 1 then (3/50:ℚ) else (29/500:ℚ); 
  let BtabAll := fun i k n : ℕ => if i = 0 then (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((14653:ℚ)/(31250)), ((-223933:ℚ)/(500000))) else if n = 3 then (((178381:ℚ)/(1000000)), ((-235297:ℚ)/(500000))) else if n = 4 then (((241:ℚ)/(12500)), ((-210003:ℚ)/(500000))) else if n = 5 then (((-18127:ℚ)/(250000)), ((-44807:ℚ)/(125000))) else if n = 6 then (((-127121:ℚ)/(1000000)), ((-300551:ℚ)/(1000000))) else if n = 7 then (((-3197:ℚ)/(20000)), ((-4991:ℚ)/(20000))) else if n = 8 then (((-89533:ℚ)/(500000)), ((-8223:ℚ)/(40000))) else if n = 9 then (((-189639:ℚ)/(1000000)), ((-167891:ℚ)/(1000000))) else if n = 10 then (((-194539:ℚ)/(1000000)), ((-27121:ℚ)/(200000))) else if n = 11 then (((-195653:ℚ)/(1000000)), ((-107881:ℚ)/(1000000))) else if n = 12 then (((-194213:ℚ)/(1000000)), ((-16799:ℚ)/(200000))) else if n = 13 then (((-95523:ℚ)/(500000)), ((-63343:ℚ)/(1000000))) else if n = 14 then (((-93359:ℚ)/(500000)), ((-22711:ℚ)/(500000))) else if n = 15 then (((-90811:ℚ)/(500000)), ((-29821:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(500000)), ((-4049:ℚ)/(250000))) else if n = 17 then (((-170151:ℚ)/(1000000)), ((-853:ℚ)/(200000))) else if n = 18 then (((-82057:ℚ)/(500000)), ((6209:ℚ)/(1000000))) else if n = 19 then (((-158023:ℚ)/(1000000)), ((7711:ℚ)/(500000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((100627:ℚ)/(250000)), ((-127091:ℚ)/(250000))) else if n = 3 then (((35761:ℚ)/(500000)), ((-6227:ℚ)/(12500))) else if n = 4 then (((-96421:ℚ)/(1000000)), ((-409243:ℚ)/(1000000))) else if n = 5 then (((-36437:ℚ)/(200000)), ((-79277:ℚ)/(250000))) else if n = 6 then (((-224459:ℚ)/(1000000)), ((-118437:ℚ)/(500000))) else if n = 7 then (((-30323:ℚ)/(125000)), ((-170237:ℚ)/(1000000))) else if n = 8 then (((-49371:ℚ)/(200000)), ((-115709:ℚ)/(1000000))) else if n = 9 then (((-30381:ℚ)/(125000)), ((-3563:ℚ)/(50000))) else if n = 10 then (((-234537:ℚ)/(1000000)), ((-35023:ℚ)/(1000000))) else if n = 11 then (((-223359:ℚ)/(1000000)), ((-1359:ℚ)/(250000))) else if n = 12 then (((-42153:ℚ)/(200000)), ((18761:ℚ)/(1000000))) else if n = 13 then (((-197543:ℚ)/(1000000)), ((9643:ℚ)/(250000))) else if n = 14 then (((-36837:ℚ)/(200000)), ((27399:ℚ)/(500000))) else if n = 15 then (((-85501:ℚ)/(500000)), ((17019:ℚ)/(250000))) else if n = 16 then (((-19773:ℚ)/(125000)), ((39459:ℚ)/(500000))) else if n = 17 then (((-18231:ℚ)/(125000)), ((87739:ℚ)/(1000000))) else if n = 18 then (((-16757:ℚ)/(125000)), ((94873:ℚ)/(1000000))) else if n = 19 then (((-3071:ℚ)/(25000)), ((25149:ℚ)/(250000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((328397:ℚ)/(1000000)), ((-139777:ℚ)/(250000))) else if n = 3 then (((-4847:ℚ)/(125000)), ((-125443:ℚ)/(250000))) else if n = 4 then (((-204757:ℚ)/(1000000)), ((-183611:ℚ)/(500000))) else if n = 5 then (((-68287:ℚ)/(250000)), ((-121593:ℚ)/(500000))) else if n = 6 then (((-1833:ℚ)/(6250)), ((-71551:ℚ)/(500000))) else if n = 7 then (((-289037:ℚ)/(1000000)), ((-65463:ℚ)/(1000000))) else if n = 8 then (((-3407:ℚ)/(12500)), ((-1529:ℚ)/(250000))) else if n = 9 then (((-250273:ℚ)/(1000000)), ((608:ℚ)/(15625))) else if n = 10 then (((-225669:ℚ)/(1000000)), ((9107:ℚ)/(125000))) else if n = 11 then (((-20067:ℚ)/(100000)), ((24559:ℚ)/(250000))) else if n = 12 then (((-44081:ℚ)/(250000)), ((58489:ℚ)/(500000))) else if n = 13 then (((-30637:ℚ)/(200000)), ((65279:ℚ)/(500000))) else if n = 14 then (((-131521:ℚ)/(1000000)), ((17513:ℚ)/(125000))) else if n = 15 then (((-55717:ℚ)/(500000)), ((146487:ℚ)/(1000000))) else if n = 16 then (((-1452:ℚ)/(15625)), ((150381:ℚ)/(1000000))) else if n = 17 then (((-15191:ℚ)/(200000)), ((152317:ℚ)/(1000000))) else if n = 18 then (((-12087:ℚ)/(200000)), ((152707:ℚ)/(1000000))) else if n = 19 then (((-23137:ℚ)/(500000)), ((151881:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((49597:ℚ)/(200000)), ((-149781:ℚ)/(250000))) else if n = 3 then (((-14721:ℚ)/(100000)), ((-481257:ℚ)/(1000000))) else if n = 4 then (((-148727:ℚ)/(500000)), ((-4643:ℚ)/(15625))) else if n = 5 then (((-336053:ℚ)/(1000000)), ((-36071:ℚ)/(250000))) else if n = 6 then (((-8121:ℚ)/(25000)), ((-623:ℚ)/(20000))) else if n = 7 then (((-146131:ℚ)/(500000)), ((24551:ℚ)/(500000))) else if n = 8 then (((-125899:ℚ)/(500000)), ((2613:ℚ)/(25000))) else if n = 9 then (((-10497:ℚ)/(50000)), ((14169:ℚ)/(100000))) else if n = 10 then (((-84891:ℚ)/(500000)), ((33111:ℚ)/(200000))) else if n = 11 then (((-66353:ℚ)/(500000)), ((5617:ℚ)/(31250))) else if n = 12 then (((-49611:ℚ)/(500000)), ((186893:ℚ)/(1000000))) else if n = 13 then (((-4337:ℚ)/(62500)), ((188933:ℚ)/(1000000))) else if n = 14 then (((-2153:ℚ)/(50000)), ((187277:ℚ)/(1000000))) else if n = 15 then (((-1997:ℚ)/(100000)), ((182967:ℚ)/(1000000))) else if n = 16 then (((177:ℚ)/(1000000)), ((22097:ℚ)/(125000))) else if n = 17 then (((221:ℚ)/(12500)), ((169283:ℚ)/(1000000))) else if n = 18 then (((1313:ℚ)/(40000)), ((40229:ℚ)/(250000))) else if n = 19 then (((1147:ℚ)/(25000)), ((19:ℚ)/(125))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((32563:ℚ)/(200000)), ((-125529:ℚ)/(200000))) else if n = 3 then (((-49713:ℚ)/(200000)), ((-437601:ℚ)/(1000000))) else if n = 4 then (((-367431:ℚ)/(1000000)), ((-40877:ℚ)/(200000))) else if n = 5 then (((-364439:ℚ)/(1000000)), ((-30561:ℚ)/(1000000))) else if n = 6 then (((-315131:ℚ)/(1000000)), ((2119:ℚ)/(25000))) else if n = 7 then (((-3934:ℚ)/(15625)), ((156323:ℚ)/(1000000))) else if n = 8 then (((-47027:ℚ)/(250000)), ((197337:ℚ)/(1000000))) else if n = 9 then (((-129713:ℚ)/(1000000)), ((217543:ℚ)/(1000000))) else if n = 10 then (((-78521:ℚ)/(1000000)), ((2797:ℚ)/(12500))) else if n = 11 then (((-34801:ℚ)/(1000000)), ((110349:ℚ)/(500000))) else if n = 12 then (((1887:ℚ)/(1000000)), ((21159:ℚ)/(100000))) else if n = 13 then (((6453:ℚ)/(200000)), ((19867:ℚ)/(100000))) else if n = 14 then (((357:ℚ)/(6250)), ((183477:ℚ)/(1000000))) else if n = 15 then (((7721:ℚ)/(100000)), ((6683:ℚ)/(40000))) else if n = 16 then (((23307:ℚ)/(250000)), ((150193:ℚ)/(1000000))) else if n = 17 then (((26447:ℚ)/(250000)), ((66667:ℚ)/(500000))) else if n = 18 then (((115417:ℚ)/(1000000)), ((116833:ℚ)/(1000000))) else if n = 19 then (((61289:ℚ)/(500000)), ((100913:ℚ)/(1000000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((74521:ℚ)/(1000000)), ((-644123:ℚ)/(1000000))) else if n = 3 then (((-21123:ℚ)/(62500)), ((-46613:ℚ)/(125000))) else if n = 4 then (((-409343:ℚ)/(1000000)), ((-96007:ℚ)/(1000000))) else if n = 5 then (((-35539:ℚ)/(100000)), ((86301:ℚ)/(1000000))) else if n = 6 then (((-53077:ℚ)/(200000)), ((189901:ℚ)/(1000000))) else if n = 7 then (((-34727:ℚ)/(200000)), ((60041:ℚ)/(250000))) else if n = 8 then (((-92349:ℚ)/(1000000)), ((256511:ℚ)/(1000000))) else if n = 9 then (((-12419:ℚ)/(500000)), ((126029:ℚ)/(500000))) else if n = 10 then (((291:ℚ)/(10000)), ((14709:ℚ)/(62500))) else if n = 11 then (((17739:ℚ)/(250000)), ((105929:ℚ)/(500000))) else if n = 12 then (((102539:ℚ)/(1000000)), ((185093:ℚ)/(1000000))) else if n = 13 then (((25123:ℚ)/(200000)), ((78631:ℚ)/(500000))) else if n = 14 then (((141753:ℚ)/(1000000)), ((129739:ℚ)/(1000000))) else if n = 15 then (((152289:ℚ)/(1000000)), ((323:ℚ)/(3125))) else if n = 16 then (((158339:ℚ)/(1000000)), ((78599:ℚ)/(1000000))) else if n = 17 then (((40207:ℚ)/(250000)), ((55707:ℚ)/(1000000))) else if n = 18 then (((80251:ℚ)/(500000)), ((1087:ℚ)/(31250))) else if n = 19 then (((157981:ℚ)/(1000000)), ((1583:ℚ)/(100000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-15203:ℚ)/(1000000)), ((-324121:ℚ)/(500000))) else if n = 3 then (((-411121:ℚ)/(1000000)), ((-72569:ℚ)/(250000))) else if n = 4 then (((-419989:ℚ)/(1000000)), ((3941:ℚ)/(200000))) else if n = 5 then (((-77459:ℚ)/(250000)), ((97149:ℚ)/(500000))) else if n = 6 then (((-181923:ℚ)/(1000000)), ((67729:ℚ)/(250000))) else if n = 7 then (((-2781:ℚ)/(40000)), ((288087:ℚ)/(1000000))) else if n = 8 then (((9577:ℚ)/(500000)), ((135977:ℚ)/(500000))) else if n = 9 then (((21189:ℚ)/(250000)), ((59669:ℚ)/(250000))) else if n = 10 then (((130657:ℚ)/(1000000)), ((98947:ℚ)/(500000))) else if n = 11 then (((160703:ℚ)/(1000000)), ((77609:ℚ)/(500000))) else if n = 12 then (((178381:ℚ)/(1000000)), ((113813:ℚ)/(1000000))) else if n = 13 then (((186627:ℚ)/(1000000)), ((75369:ℚ)/(1000000))) else if n = 14 then (((46951:ℚ)/(250000)), ((40689:ℚ)/(1000000))) else if n = 15 then (((183777:ℚ)/(1000000)), ((10059:ℚ)/(1000000))) else if n = 16 then (((175997:ℚ)/(1000000)), ((-331:ℚ)/(20000))) else if n = 17 then (((33119:ℚ)/(200000)), ((-39333:ℚ)/(1000000))) else if n = 18 then (((153429:ℚ)/(1000000)), ((-58569:ℚ)/(1000000))) else if n = 19 then (((140163:ℚ)/(1000000)), ((-14917:ℚ)/(200000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-20927:ℚ)/(200000)), ((-319961:ℚ)/(500000))) else if n = 3 then (((-92901:ℚ)/(200000)), ((-19369:ℚ)/(100000))) else if n = 4 then (((-99639:ℚ)/(250000)), ((133911:ℚ)/(1000000))) else if n = 5 then (((-29057:ℚ)/(125000)), ((282337:ℚ)/(1000000))) else if n = 6 then (((-18837:ℚ)/(250000)), ((39689:ℚ)/(125000))) else if n = 7 then (((44983:ℚ)/(1000000)), ((292923:ℚ)/(1000000))) else if n = 8 then (((127391:ℚ)/(1000000)), ((241033:ℚ)/(1000000))) else if n = 9 then (((44561:ℚ)/(250000)), ((8997:ℚ)/(50000))) else if n = 10 then (((204991:ℚ)/(1000000)), ((29803:ℚ)/(250000))) else if n = 11 then (((13387:ℚ)/(62500)), ((31779:ℚ)/(500000))) else if n = 12 then (((26383:ℚ)/(125000)), ((14997:ℚ)/(1000000))) else if n = 13 then (((99797:ℚ)/(500000)), ((-25927:ℚ)/(1000000))) else if n = 14 then (((91369:ℚ)/(500000)), ((-11887:ℚ)/(200000))) else if n = 15 then (((8133:ℚ)/(50000)), ((-86121:ℚ)/(1000000))) else if n = 16 then (((14091:ℚ)/(100000)), ((-106739:ℚ)/(1000000))) else if n = 17 then (((118599:ℚ)/(1000000)), ((-61039:ℚ)/(500000))) else if n = 18 then (((6031:ℚ)/(62500)), ((-16611:ℚ)/(125000))) else if n = 19 then (((37563:ℚ)/(500000)), ((-69937:ℚ)/(500000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-9603:ℚ)/(50000)), ((-154831:ℚ)/(250000))) else if n = 3 then (((-247777:ℚ)/(500000)), ((-87791:ℚ)/(1000000))) else if n = 4 then (((-346681:ℚ)/(1000000)), ((237889:ℚ)/(1000000))) else if n = 5 then (((-65599:ℚ)/(500000)), ((2731:ℚ)/(8000))) else if n = 6 then (((40799:ℚ)/(1000000)), ((323769:ℚ)/(1000000))) else if n = 7 then (((152763:ℚ)/(1000000)), ((5079:ℚ)/(20000))) else if n = 8 then (((213909:ℚ)/(1000000)), ((8451:ℚ)/(50000))) else if n = 9 then (((237861:ℚ)/(1000000)), ((87011:ℚ)/(1000000))) else if n = 10 then (((118307:ℚ)/(500000)), ((3923:ℚ)/(250000))) else if n = 11 then (((109677:ℚ)/(500000)), ((-21221:ℚ)/(500000))) else if n = 12 then (((4817:ℚ)/(25000)), ((-10931:ℚ)/(125000))) else if n = 13 then (((161177:ℚ)/(1000000)), ((-30137:ℚ)/(250000))) else if n = 14 then (((25587:ℚ)/(200000)), ((-71691:ℚ)/(500000))) else if n = 15 then (((94983:ℚ)/(1000000)), ((-3153:ℚ)/(20000))) else if n = 16 then (((63593:ℚ)/(1000000)), ((-164939:ℚ)/(1000000))) else if n = 17 then (((34531:ℚ)/(1000000)), ((-166663:ℚ)/(1000000))) else if n = 18 then (((1641:ℚ)/(200000)), ((-164023:ℚ)/(1000000))) else if n = 19 then (((-761:ℚ)/(50000)), ((-79021:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-1379:ℚ)/(5000)), ((-586843:ℚ)/(1000000))) else if n = 3 then (((-20111:ℚ)/(40000)), ((2233:ℚ)/(100000))) else if n = 4 then (((-134163:ℚ)/(500000)), ((323697:ℚ)/(1000000))) else if n = 5 then (((-1029:ℚ)/(62500)), ((365347:ℚ)/(1000000))) else if n = 6 then (((151763:ℚ)/(1000000)), ((72223:ℚ)/(250000))) else if n = 7 then (((47539:ℚ)/(200000)), ((44249:ℚ)/(250000))) else if n = 8 then (((263959:ℚ)/(1000000)), ((2131:ℚ)/(31250))) else if n = 9 then (((126139:ℚ)/(500000)), ((-5613:ℚ)/(250000))) else if n = 10 then (((218937:ℚ)/(1000000)), ((-91097:ℚ)/(1000000))) else if n = 11 then (((7001:ℚ)/(40000)), ((-69433:ℚ)/(500000))) else if n = 12 then (((127677:ℚ)/(1000000)), ((-84367:ℚ)/(500000))) else if n = 13 then (((81267:ℚ)/(1000000)), ((-36827:ℚ)/(200000))) else if n = 14 then (((38311:ℚ)/(1000000)), ((-188303:ℚ)/(1000000))) else if n = 15 then (((117:ℚ)/(1000000)), ((-184053:ℚ)/(1000000))) else if n = 16 then (((-32783:ℚ)/(1000000)), ((-43427:ℚ)/(250000))) else if n = 17 then (((-15083:ℚ)/(250000)), ((-9947:ℚ)/(62500))) else if n = 18 then (((-82753:ℚ)/(1000000)), ((-4433:ℚ)/(31250))) else if n = 19 then (((-100439:ℚ)/(1000000)), ((-15371:ℚ)/(125000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-44281:ℚ)/(125000)), ((-271551:ℚ)/(500000))) else if n = 3 then (((-485821:ℚ)/(1000000)), ((131377:ℚ)/(1000000))) else if n = 4 then (((-42369:ℚ)/(250000)), ((19239:ℚ)/(50000))) else if n = 5 then (((99961:ℚ)/(1000000)), ((351791:ℚ)/(1000000))) else if n = 6 then (((48689:ℚ)/(200000)), ((6791:ℚ)/(31250))) else if n = 7 then (((287077:ℚ)/(1000000)), ((73571:ℚ)/(1000000))) else if n = 8 then (((16813:ℚ)/(62500)), ((-44261:ℚ)/(1000000))) else if n = 9 then (((54689:ℚ)/(250000)), ((-3989:ℚ)/(31250))) else if n = 10 then (((38911:ℚ)/(250000)), ((-35781:ℚ)/(200000))) else if n = 11 then (((45603:ℚ)/(500000)), ((-101979:ℚ)/(500000))) else if n = 12 then (((31783:ℚ)/(1000000)), ((-41839:ℚ)/(200000))) else if n = 13 then (((-3913:ℚ)/(200000)), ((-100159:ℚ)/(500000))) else if n = 14 then (((-61741:ℚ)/(1000000)), ((-181973:ℚ)/(1000000))) else if n = 15 then (((-94783:ℚ)/(1000000)), ((-39443:ℚ)/(250000))) else if n = 16 then (((-59667:ℚ)/(500000)), ((-65209:ℚ)/(500000))) else if n = 17 then (((-8521:ℚ)/(62500)), ((-25473:ℚ)/(250000))) else if n = 18 then (((-146819:ℚ)/(1000000)), ((-7359:ℚ)/(100000))) else if n = 19 then (((-75911:ℚ)/(500000)), ((-11617:ℚ)/(250000))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-425899:ℚ)/(1000000)), ((-24447:ℚ)/(50000))) else if n = 3 then (((-222753:ℚ)/(500000)), ((234107:ℚ)/(1000000))) else if n = 4 then (((-28841:ℚ)/(500000)), ((416473:ℚ)/(1000000))) else if n = 5 then (((103059:ℚ)/(500000)), ((302099:ℚ)/(1000000))) else if n = 6 then (((152099:ℚ)/(500000)), ((118123:ℚ)/(1000000))) else if n = 7 then (((73381:ℚ)/(250000)), ((-40857:ℚ)/(1000000))) else if n = 8 then (((45639:ℚ)/(200000)), ((-149169:ℚ)/(1000000))) else if n = 9 then (((28733:ℚ)/(200000)), ((-208587:ℚ)/(1000000))) else if n = 10 then (((29961:ℚ)/(500000)), ((-114719:ℚ)/(500000))) else if n = 11 then (((-13191:ℚ)/(1000000)), ((-223033:ℚ)/(1000000))) else if n = 12 then (((-71801:ℚ)/(1000000)), ((-99521:ℚ)/(500000))) else if n = 13 then (((-721:ℚ)/(6250)), ((-41233:ℚ)/(250000))) else if n = 14 then (((-144989:ℚ)/(1000000)), ((-63057:ℚ)/(500000))) else if n = 15 then (((-20319:ℚ)/(125000)), ((-8633:ℚ)/(100000))) else if n = 16 then (((-85061:ℚ)/(500000)), ((-48043:ℚ)/(1000000))) else if n = 17 then (((-42431:ℚ)/(250000)), ((-6391:ℚ)/(500000))) else if n = 18 then (((-81587:ℚ)/(500000)), ((1859:ℚ)/(100000))) else if n = 19 then (((-152059:ℚ)/(1000000)), ((22843:ℚ)/(500000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-244689:ℚ)/(500000)), ((-106349:ℚ)/(250000))) else if n = 3 then (((-38377:ℚ)/(100000)), ((16279:ℚ)/(50000))) else if n = 4 then (((58517:ℚ)/(1000000)), ((104089:ℚ)/(250000))) else if n = 5 then (((291103:ℚ)/(1000000)), ((3459:ℚ)/(15625))) else if n = 6 then (((326303:ℚ)/(1000000)), ((3927:ℚ)/(1000000))) else if n = 7 then (((256071:ℚ)/(1000000)), ((-74587:ℚ)/(500000))) else if n = 8 then (((74239:ℚ)/(500000)), ((-45729:ℚ)/(200000))) else if n = 9 then (((20637:ℚ)/(500000)), ((-24989:ℚ)/(100000))) else if n = 10 then (((-24143:ℚ)/(500000)), ((-116083:ℚ)/(500000))) else if n = 11 then (((-28653:ℚ)/(250000)), ((-191787:ℚ)/(1000000))) else if n = 12 then (((-158013:ℚ)/(1000000)), ((-140731:ℚ)/(1000000))) else if n = 13 then (((-181457:ℚ)/(1000000)), ((-43543:ℚ)/(500000))) else if n = 14 then (((-7551:ℚ)/(40000)), ((-35929:ℚ)/(1000000))) else if n = 15 then (((-11487:ℚ)/(62500)), ((9823:ℚ)/(1000000))) else if n = 16 then (((-169927:ℚ)/(1000000)), ((4873:ℚ)/(100000))) else if n = 17 then (((-150059:ℚ)/(1000000)), ((80323:ℚ)/(1000000))) else if n = 18 then (((-15813:ℚ)/(125000)), ((104729:ℚ)/(1000000))) else if n = 19 then (((-101071:ℚ)/(1000000)), ((122449:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-543467:ℚ)/(1000000)), ((-35369:ℚ)/(100000))) else if n = 3 then (((-303581:ℚ)/(1000000)), ((200699:ℚ)/(500000))) else if n = 4 then (((170247:ℚ)/(1000000)), ((384437:ℚ)/(1000000))) else if n = 5 then (((69237:ℚ)/(200000)), ((117913:ℚ)/(1000000))) else if n = 6 then (((38369:ℚ)/(125000)), ((-6923:ℚ)/(62500))) else if n = 7 then (((1127:ℚ)/(6250)), ((-235181:ℚ)/(1000000))) else if n = 8 then (((5431:ℚ)/(125000)), ((-269141:ℚ)/(1000000))) else if n = 9 then (((-68961:ℚ)/(1000000)), ((-243707:ℚ)/(1000000))) else if n = 10 then (((-146433:ℚ)/(1000000)), ((-186521:ℚ)/(1000000))) else if n = 11 then (((-7607:ℚ)/(40000)), ((-117269:ℚ)/(1000000))) else if n = 12 then (((-41199:ℚ)/(200000)), ((-4837:ℚ)/(100000))) else if n = 13 then (((-200841:ℚ)/(1000000)), ((13179:ℚ)/(1000000))) else if n = 14 then (((-181181:ℚ)/(1000000)), ((12807:ℚ)/(200000))) else if n = 15 then (((-19053:ℚ)/(125000)), ((25791:ℚ)/(250000))) else if n = 16 then (((-118807:ℚ)/(1000000)), ((1309:ℚ)/(10000))) else if n = 17 then (((-83489:ℚ)/(1000000)), ((148321:ℚ)/(1000000))) else if n = 18 then (((-12181:ℚ)/(250000)), ((31367:ℚ)/(200000))) else if n = 19 then (((-8017:ℚ)/(500000)), ((78981:ℚ)/(500000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-73391:ℚ)/(125000)), ((-137599:ℚ)/(500000))) else if n = 3 then (((-104397:ℚ)/(500000)), ((91583:ℚ)/(200000))) else if n = 4 then (((268973:ℚ)/(1000000)), ((161577:ℚ)/(500000))) else if n = 5 then (((365707:ℚ)/(1000000)), ((1169:ℚ)/(500000))) else if n = 6 then (((248603:ℚ)/(1000000)), ((-21139:ℚ)/(100000))) else if n = 7 then (((97:ℚ)/(1250)), ((-143007:ℚ)/(500000))) else if n = 8 then (((-6899:ℚ)/(100000)), ((-32969:ℚ)/(125000))) else if n = 9 then (((-166091:ℚ)/(1000000)), ((-95607:ℚ)/(500000))) else if n = 10 then (((-214071:ℚ)/(1000000)), ((-51007:ℚ)/(500000))) else if n = 11 then (((-22283:ℚ)/(100000)), ((-4073:ℚ)/(250000))) else if n = 12 then (((-204137:ℚ)/(1000000)), ((27847:ℚ)/(500000))) else if n = 13 then (((-168521:ℚ)/(1000000)), ((27513:ℚ)/(250000))) else if n = 14 then (((-62137:ℚ)/(500000)), ((146571:ℚ)/(1000000))) else if n = 15 then (((-77427:ℚ)/(1000000)), ((2609:ℚ)/(15625))) else if n = 16 then (((-16041:ℚ)/(500000)), ((173841:ℚ)/(1000000))) else if n = 17 then (((4589:ℚ)/(500000)), ((42489:ℚ)/(250000))) else if n = 18 then (((44889:ℚ)/(1000000)), ((6319:ℚ)/(40000))) else if n = 19 then (((18601:ℚ)/(250000)), ((7013:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-154881:ℚ)/(250000)), ((-7657:ℚ)/(40000))) else if n = 3 then (((-3249:ℚ)/(31250)), ((246207:ℚ)/(500000))) else if n = 4 then (((173577:ℚ)/(500000)), ((237189:ℚ)/(1000000))) else if n = 5 then (((347663:ℚ)/(1000000)), ((-113477:ℚ)/(1000000))) else if n = 6 then (((158669:ℚ)/(1000000)), ((-57031:ℚ)/(200000))) else if n = 7 then (((-18363:ℚ)/(500000)), ((-29407:ℚ)/(100000))) else if n = 8 then (((-84833:ℚ)/(500000)), ((-213397:ℚ)/(1000000))) else if n = 9 then (((-11583:ℚ)/(50000)), ((-51193:ℚ)/(500000))) else if n = 10 then (((-118553:ℚ)/(500000)), ((3749:ℚ)/(1000000))) else if n = 11 then (((-20521:ℚ)/(100000)), ((2209:ℚ)/(25000))) else if n = 12 then (((-152889:ℚ)/(1000000)), ((146283:ℚ)/(1000000))) else if n = 13 then (((-46409:ℚ)/(500000)), ((178593:ℚ)/(1000000))) else if n = 14 then (((-33543:ℚ)/(1000000)), ((94607:ℚ)/(500000))) else if n = 15 then (((19733:ℚ)/(1000000)), ((182993:ℚ)/(1000000))) else if n = 16 then (((32129:ℚ)/(500000)), ((164683:ℚ)/(1000000))) else if n = 17 then (((3093:ℚ)/(31250)), ((69233:ℚ)/(500000))) else if n = 18 then (((61957:ℚ)/(500000)), ((53889:ℚ)/(500000))) else if n = 19 then (((2184:ℚ)/(15625)), ((75307:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-640033:ℚ)/(1000000)), ((-5199:ℚ)/(50000))) else if n = 3 then (((5857:ℚ)/(1000000)), ((100647:ℚ)/(200000))) else if n = 4 then (((398819:ℚ)/(1000000)), ((133107:ℚ)/(1000000))) else if n = 5 then (((293907:ℚ)/(1000000)), ((-43527:ℚ)/(200000))) else if n = 6 then (((759:ℚ)/(15625)), ((-322691:ℚ)/(1000000))) else if n = 7 then (((-3639:ℚ)/(25000)), ((-51629:ℚ)/(200000))) else if n = 8 then (((-241417:ℚ)/(1000000)), ((-63331:ℚ)/(500000))) else if n = 9 then (((-253209:ℚ)/(1000000)), ((2949:ℚ)/(500000))) else if n = 10 then (((-210739:ℚ)/(1000000)), ((10873:ℚ)/(100000))) else if n = 11 then (((-141291:ℚ)/(1000000)), ((173077:ℚ)/(1000000))) else if n = 12 then (((-1293:ℚ)/(20000)), ((201479:ℚ)/(1000000))) else if n = 13 then (((339:ℚ)/(50000)), ((100579:ℚ)/(500000))) else if n = 14 then (((33159:ℚ)/(500000)), ((180357:ℚ)/(1000000))) else if n = 15 then (((27811:ℚ)/(250000)), ((14663:ℚ)/(100000))) else if n = 16 then (((7067:ℚ)/(50000)), ((106171:ℚ)/(1000000))) else if n = 17 then (((31567:ℚ)/(200000)), ((31847:ℚ)/(500000))) else if n = 18 then (((162671:ℚ)/(1000000)), ((22557:ℚ)/(1000000))) else if n = 19 then (((7903:ℚ)/(50000)), ((-3003:ℚ)/(200000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-324131:ℚ)/(500000)), ((-14539:ℚ)/(1000000))) else if n = 3 then (((577:ℚ)/(5000)), ((489859:ℚ)/(1000000))) else if n = 4 then (((420021:ℚ)/(1000000)), ((9429:ℚ)/(500000))) else if n = 5 then (((209961:ℚ)/(1000000)), ((-299437:ℚ)/(1000000))) else if n = 6 then (((-8461:ℚ)/(125000)), ((-31923:ℚ)/(100000))) else if n = 7 then (((-14539:ℚ)/(62500)), ((-183611:ℚ)/(1000000))) else if n = 8 then (((-27201:ℚ)/(100000)), ((-4583:ℚ)/(250000))) else if n = 9 then (((-113321:ℚ)/(500000)), ((56531:ℚ)/(500000))) else if n = 10 then (((-8779:ℚ)/(62500)), ((191057:ℚ)/(1000000))) else if n = 11 then (((-22747:ℚ)/(500000)), ((27343:ℚ)/(125000))) else if n = 12 then (((3923:ℚ)/(100000)), ((25991:ℚ)/(125000))) else if n = 13 then (((13079:ℚ)/(125000)), ((171937:ℚ)/(1000000))) else if n = 14 then (((4629:ℚ)/(31250)), ((122411:ℚ)/(1000000))) else if n = 15 then (((5341:ℚ)/(31250)), ((8537:ℚ)/(125000))) else if n = 16 then (((176063:ℚ)/(1000000)), ((15841:ℚ)/(1000000))) else if n = 17 then (((167357:ℚ)/(1000000)), ((-7747:ℚ)/(250000))) else if n = 18 then (((37141:ℚ)/(250000)), ((-34997:ℚ)/(500000))) else if n = 19 then (((15387:ℚ)/(125000)), ((-100279:ℚ)/(1000000))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-161013:ℚ)/(250000)), ((75181:ℚ)/(1000000))) else if n = 3 then (((109697:ℚ)/(500000)), ((452929:ℚ)/(1000000))) else if n = 4 then (((409141:ℚ)/(1000000)), ((-96831:ℚ)/(1000000))) else if n = 5 then (((1632:ℚ)/(15625)), ((-350481:ℚ)/(1000000))) else if n = 6 then (((-175353:ℚ)/(1000000)), ((-275211:ℚ)/(1000000))) else if n = 7 then (((-284897:ℚ)/(1000000)), ((-5101:ℚ)/(62500))) else if n = 8 then (((-25623:ℚ)/(100000)), ((93123:ℚ)/(1000000))) else if n = 9 then (((-9813:ℚ)/(62500)), ((198741:ℚ)/(1000000))) else if n = 10 then (((-40923:ℚ)/(1000000)), ((29197:ℚ)/(125000))) else if n = 11 then (((60567:ℚ)/(1000000)), ((107529:ℚ)/(500000))) else if n = 12 then (((66809:ℚ)/(500000)), ((16407:ℚ)/(100000))) else if n = 13 then (((175547:ℚ)/(1000000)), ((98453:ℚ)/(1000000))) else if n = 14 then (((9481:ℚ)/(50000)), ((7787:ℚ)/(250000))) else if n = 15 then (((90829:ℚ)/(500000)), ((-29587:ℚ)/(1000000))) else if n = 16 then (((158021:ℚ)/(1000000)), ((-19809:ℚ)/(250000))) else if n = 17 then (((24913:ℚ)/(200000)), ((-115983:ℚ)/(1000000))) else if n = 18 then (((86179:ℚ)/(1000000)), ((-139799:ℚ)/(1000000))) else if n = 19 then (((23331:ℚ)/(500000)), ((-1897:ℚ)/(12500))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125497:ℚ)/(200000)), ((81729:ℚ)/(500000))) else if n = 3 then (((312839:ℚ)/(1000000)), ((19711:ℚ)/(50000))) else if n = 4 then (((36701:ℚ)/(100000)), ((-51281:ℚ)/(250000))) else if n = 5 then (((-5897:ℚ)/(500000)), ((-91381:ℚ)/(250000))) else if n = 6 then (((-260739:ℚ)/(1000000)), ((-196227:ℚ)/(1000000))) else if n = 7 then (((-1841:ℚ)/(6250)), ((16293:ℚ)/(500000))) else if n = 8 then (((-196767:ℚ)/(1000000)), ((94351:ℚ)/(500000))) else if n = 9 then (((-57539:ℚ)/(1000000)), ((49331:ℚ)/(200000))) else if n = 10 then (((8393:ℚ)/(125000)), ((227429:ℚ)/(1000000))) else if n = 11 then (((152963:ℚ)/(1000000)), ((162851:ℚ)/(1000000))) else if n = 12 then (((195677:ℚ)/(1000000)), ((20129:ℚ)/(250000))) else if n = 13 then (((201269:ℚ)/(1000000)), ((-47:ℚ)/(125000))) else if n = 14 then (((89751:ℚ)/(500000)), ((-4287:ℚ)/(62500))) else if n = 15 then (((70203:ℚ)/(500000)), ((-119001:ℚ)/(1000000))) else if n = 16 then (((92621:ℚ)/(1000000)), ((-150567:ℚ)/(1000000))) else if n = 17 then (((10709:ℚ)/(250000)), ((-164723:ℚ)/(1000000))) else if n = 18 then (((-1053:ℚ)/(250000)), ((-82087:ℚ)/(500000))) else if n = 19 then (((-45491:ℚ)/(1000000)), ((-38029:ℚ)/(250000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-299439:ℚ)/(500000)), ((248599:ℚ)/(1000000))) else if n = 3 then (((391241:ℚ)/(1000000)), ((79139:ℚ)/(250000))) else if n = 4 then (((148423:ℚ)/(500000)), ((-297749:ℚ)/(1000000))) else if n = 5 then (((-5073:ℚ)/(40000)), ((-17151:ℚ)/(50000))) else if n = 6 then (((-312999:ℚ)/(1000000)), ((-92313:ℚ)/(1000000))) else if n = 7 then (((-260169:ℚ)/(1000000)), ((70957:ℚ)/(500000))) else if n = 8 then (((-51879:ℚ)/(500000)), ((25211:ℚ)/(100000))) else if n = 9 then (((826:ℚ)/(15625)), ((123849:ℚ)/(500000))) else if n = 10 then (((161221:ℚ)/(1000000)), ((21737:ℚ)/(125000))) else if n = 11 then (((210847:ℚ)/(1000000)), ((73901:ℚ)/(1000000))) else if n = 12 then (((210393:ℚ)/(1000000)), ((-22519:ℚ)/(1000000))) else if n = 13 then (((175177:ℚ)/(1000000)), ((-24777:ℚ)/(250000))) else if n = 14 then (((120527:ℚ)/(1000000)), ((-149663:ℚ)/(1000000))) else if n = 15 then (((14741:ℚ)/(250000)), ((-10897:ℚ)/(62500))) else if n = 16 then (((-537:ℚ)/(1000000)), ((-88387:ℚ)/(500000))) else if n = 17 then (((-52283:ℚ)/(1000000)), ((-161973:ℚ)/(1000000))) else if n = 18 then (((-18647:ℚ)/(200000)), ((-135197:ℚ)/(1000000))) else if n = 19 then (((-1529:ℚ)/(12500)), ((-101227:ℚ)/(1000000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-27939:ℚ)/(50000)), ((32897:ℚ)/(100000))) else if n = 3 then (((45083:ℚ)/(100000)), ((22367:ℚ)/(100000))) else if n = 4 then (((204009:ℚ)/(1000000)), ((-367631:ℚ)/(1000000))) else if n = 5 then (((-228829:ℚ)/(1000000)), ((-285281:ℚ)/(1000000))) else if n = 6 then (((-162747:ℚ)/(500000)), ((23329:ℚ)/(1000000))) else if n = 7 then (((-186867:ℚ)/(1000000)), ((230017:ℚ)/(1000000))) else if n = 8 then (((6939:ℚ)/(1000000)), ((136269:ℚ)/(500000))) else if n = 9 then (((153221:ℚ)/(1000000)), ((201673:ℚ)/(1000000))) else if n = 10 then (((110853:ℚ)/(500000)), ((84131:ℚ)/(1000000))) else if n = 11 then (((221159:ℚ)/(1000000)), ((-15861:ℚ)/(500000))) else if n = 12 then (((43551:ℚ)/(250000)), ((-24021:ℚ)/(200000))) else if n = 13 then (((103987:ℚ)/(1000000)), ((-86163:ℚ)/(500000))) else if n = 14 then (((28747:ℚ)/(1000000)), ((-189999:ℚ)/(1000000))) else if n = 15 then (((-39357:ℚ)/(1000000)), ((-44949:ℚ)/(250000))) else if n = 16 then (((-46767:ℚ)/(500000)), ((-150003:ℚ)/(1000000))) else if n = 17 then (((-6553:ℚ)/(50000)), ((-108593:ℚ)/(1000000))) else if n = 18 then (((-3799:ℚ)/(25000)), ((-12457:ℚ)/(200000))) else if n = 19 then (((-78971:ℚ)/(500000)), ((-4059:ℚ)/(250000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-507961:ℚ)/(1000000)), ((403029:ℚ)/(1000000))) else if n = 3 then (((488741:ℚ)/(1000000)), ((12003:ℚ)/(100000))) else if n = 4 then (((95589:ℚ)/(1000000)), ((-409433:ℚ)/(1000000))) else if n = 5 then (((-4802:ℚ)/(15625)), ((-99119:ℚ)/(500000))) else if n = 6 then (((-74159:ℚ)/(250000)), ((136007:ℚ)/(1000000))) else if n = 7 then (((-42809:ℚ)/(500000)), ((283719:ℚ)/(1000000))) else if n = 8 then (((116453:ℚ)/(1000000)), ((123251:ℚ)/(500000))) else if n = 9 then (((112231:ℚ)/(500000)), ((4693:ℚ)/(40000))) else if n = 10 then (((235997:ℚ)/(1000000)), ((-23163:ℚ)/(1000000))) else if n = 11 then (((181573:ℚ)/(1000000)), ((-32547:ℚ)/(250000))) else if n = 12 then (((47933:ℚ)/(500000)), ((-23579:ℚ)/(125000))) else if n = 13 then (((3013:ℚ)/(500000)), ((-10059:ℚ)/(50000))) else if n = 14 then (((-70857:ℚ)/(1000000)), ((-178621:ℚ)/(1000000))) else if n = 15 then (((-31603:ℚ)/(250000)), ((-5351:ℚ)/(40000))) else if n = 16 then (((-317:ℚ)/(2000)), ((-78277:ℚ)/(1000000))) else if n = 17 then (((-16887:ℚ)/(100000)), ((-5317:ℚ)/(250000))) else if n = 18 then (((-161303:ℚ)/(1000000)), ((7717:ℚ)/(250000))) else if n = 19 then (((-140357:ℚ)/(1000000)), ((2969:ℚ)/(40000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-89479:ℚ)/(200000)), ((93871:ℚ)/(200000))) else if n = 3 then (((31447:ℚ)/(62500)), ((5309:ℚ)/(500000))) else if n = 4 then (((-5033:ℚ)/(250000)), ((-419961:ℚ)/(1000000))) else if n = 5 then (((-177129:ℚ)/(500000)), ((-90831:ℚ)/(1000000))) else if n = 6 then (((-230091:ℚ)/(1000000)), ((115703:ℚ)/(500000))) else if n = 7 then (((7109:ℚ)/(250000)), ((73747:ℚ)/(250000))) else if n = 8 then (((206113:ℚ)/(1000000)), ((89221:ℚ)/(500000))) else if n = 9 then (((253049:ℚ)/(1000000)), ((10683:ℚ)/(1000000))) else if n = 10 then (((201117:ℚ)/(1000000)), ((-12563:ℚ)/(100000))) else if n = 11 then (((5051:ℚ)/(50000)), ((-199281:ℚ)/(1000000))) else if n = 12 then (((-5667:ℚ)/(1000000)), ((-211519:ℚ)/(1000000))) else if n = 13 then (((-46743:ℚ)/(500000)), ((-89121:ℚ)/(500000))) else if n = 14 then (((-18897:ℚ)/(125000)), ((-59313:ℚ)/(500000))) else if n = 15 then (((-44321:ℚ)/(250000)), ((-24731:ℚ)/(500000))) else if n = 16 then (((-35193:ℚ)/(200000)), ((16907:ℚ)/(1000000))) else if n = 17 then (((-76947:ℚ)/(500000)), ((14541:ℚ)/(200000))) else if n = 18 then (((-29557:ℚ)/(250000)), ((11399:ℚ)/(100000))) else if n = 19 then (((-2359:ℚ)/(31250)), ((139681:ℚ)/(1000000))) else (0,0)) n else (0,0)) else (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((394293:ℚ)/(1000000)), ((-376609:ℚ)/(1000000))) else if n = 3 then (((6777:ℚ)/(50000)), ((-178787:ℚ)/(500000))) else if n = 4 then (((13633:ℚ)/(1000000)), ((-296989:ℚ)/(1000000))) else if n = 5 then (((-48489:ℚ)/(1000000)), ((-119857:ℚ)/(500000))) else if n = 6 then (((-81223:ℚ)/(1000000)), ((-38407:ℚ)/(200000))) else if n = 7 then (((-49137:ℚ)/(500000)), ((-153421:ℚ)/(1000000))) else if n = 8 then (((-53237:ℚ)/(500000)), ((-30559:ℚ)/(250000))) else if n = 9 then (((-6843:ℚ)/(62500)), ((-24233:ℚ)/(250000))) else if n = 10 then (((-54699:ℚ)/(500000)), ((-76257:ℚ)/(1000000))) else if n = 11 then (((-53717:ℚ)/(500000)), ((-29619:ℚ)/(500000))) else if n = 12 then (((-26087:ℚ)/(250000)), ((-4513:ℚ)/(100000))) else if n = 13 then (((-100613:ℚ)/(1000000)), ((-33359:ℚ)/(1000000))) else if n = 14 then (((-96529:ℚ)/(1000000)), ((-11741:ℚ)/(500000))) else if n = 15 then (((-1442:ℚ)/(15625)), ((-15153:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(1000000)), ((-4049:ℚ)/(500000))) else if n = 17 then (((-20949:ℚ)/(250000)), ((-2101:ℚ)/(1000000))) else if n = 18 then (((-19919:ℚ)/(250000)), ((1507:ℚ)/(500000))) else if n = 19 then (((-75689:ℚ)/(1000000)), ((7387:ℚ)/(1000000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((84617:ℚ)/(250000)), ((-213741:ℚ)/(500000))) else if n = 3 then (((6793:ℚ)/(125000)), ((-9463:ℚ)/(25000))) else if n = 4 then (((-3409:ℚ)/(50000)), ((-289379:ℚ)/(1000000))) else if n = 5 then (((-60917:ℚ)/(500000)), ((-212063:ℚ)/(1000000))) else if n = 6 then (((-143417:ℚ)/(1000000)), ((-151349:ℚ)/(1000000))) else if n = 7 then (((-74569:ℚ)/(500000)), ((-5233:ℚ)/(50000))) else if n = 8 then (((-73391:ℚ)/(500000)), ((-68801:ℚ)/(1000000))) else if n = 9 then (((-35081:ℚ)/(250000)), ((-41143:ℚ)/(1000000))) else if n = 10 then (((-131891:ℚ)/(1000000)), ((-1231:ℚ)/(62500))) else if n = 11 then (((-122647:ℚ)/(1000000)), ((-597:ℚ)/(200000))) else if n = 12 then (((-56621:ℚ)/(500000)), ((63:ℚ)/(6250))) else if n = 13 then (((-20807:ℚ)/(200000)), ((10157:ℚ)/(500000))) else if n = 14 then (((-4761:ℚ)/(50000)), ((28329:ℚ)/(1000000))) else if n = 15 then (((-21723:ℚ)/(250000)), ((34591:ℚ)/(1000000))) else if n = 16 then (((-19773:ℚ)/(250000)), ((39459:ℚ)/(1000000))) else if n = 17 then (((-17957:ℚ)/(250000)), ((43209:ℚ)/(1000000))) else if n = 18 then (((-16271:ℚ)/(250000)), ((2303:ℚ)/(50000))) else if n = 19 then (((-58837:ℚ)/(1000000)), ((48183:ℚ)/(1000000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((69037:ℚ)/(250000)), ((-470153:ℚ)/(1000000))) else if n = 3 then (((-5893:ℚ)/(200000)), ((-76253:ℚ)/(200000))) else if n = 4 then (((-72393:ℚ)/(500000)), ((-129833:ℚ)/(500000))) else if n = 5 then (((-36533:ℚ)/(200000)), ((-162629:ℚ)/(1000000))) else if n = 6 then (((-18739:ℚ)/(100000)), ((-45717:ℚ)/(500000))) else if n = 7 then (((-177697:ℚ)/(1000000)), ((-20123:ℚ)/(500000))) else if n = 8 then (((-81033:ℚ)/(500000)), ((-909:ℚ)/(250000))) else if n = 9 then (((-9031:ℚ)/(62500)), ((4493:ℚ)/(200000))) else if n = 10 then (((-25381:ℚ)/(200000)), ((40969:ℚ)/(1000000))) else if n = 11 then (((-110189:ℚ)/(1000000)), ((53941:ℚ)/(1000000))) else if n = 12 then (((-94737:ℚ)/(1000000)), ((62851:ℚ)/(1000000))) else if n = 13 then (((-40337:ℚ)/(500000)), ((68757:ℚ)/(1000000))) else if n = 14 then (((-33997:ℚ)/(500000)), ((7243:ℚ)/(100000))) else if n = 15 then (((-3539:ℚ)/(62500)), ((37217:ℚ)/(500000))) else if n = 16 then (((-726:ℚ)/(15625)), ((7519:ℚ)/(100000))) else if n = 17 then (((-1169:ℚ)/(31250)), ((75013:ℚ)/(1000000))) else if n = 18 then (((-14671:ℚ)/(500000)), ((37069:ℚ)/(500000))) else if n = 19 then (((-5541:ℚ)/(250000)), ((72747:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((20853:ℚ)/(100000)), ((-503803:ℚ)/(1000000))) else if n = 3 then (((-111857:ℚ)/(1000000)), ((-365677:ℚ)/(1000000))) else if n = 4 then (((-210333:ℚ)/(1000000)), ((-210119:ℚ)/(1000000))) else if n = 5 then (((-224733:ℚ)/(1000000)), ((-96489:ℚ)/(1000000))) else if n = 6 then (((-41511:ℚ)/(200000)), ((-19903:ℚ)/(1000000))) else if n = 7 then (((-1123:ℚ)/(6250)), ((30187:ℚ)/(1000000))) else if n = 8 then (((-149721:ℚ)/(1000000)), ((62149:ℚ)/(1000000))) else if n = 9 then (((-12121:ℚ)/(100000)), ((20451:ℚ)/(250000))) else if n = 10 then (((-47739:ℚ)/(500000)), ((46549:ℚ)/(500000))) else if n = 11 then (((-7287:ℚ)/(100000)), ((98697:ℚ)/(1000000))) else if n = 12 then (((-53311:ℚ)/(1000000)), ((20083:ℚ)/(200000))) else if n = 13 then (((-7309:ℚ)/(200000)), ((199:ℚ)/(2000))) else if n = 14 then (((-11131:ℚ)/(500000)), ((96817:ℚ)/(1000000))) else if n = 15 then (((-10149:ℚ)/(1000000)), ((92971:ℚ)/(1000000))) else if n = 16 then (((11:ℚ)/(125000)), ((88387:ℚ)/(1000000))) else if n = 17 then (((1741:ℚ)/(200000)), ((83369:ℚ)/(1000000))) else if n = 18 then (((3187:ℚ)/(200000)), ((19531:ℚ)/(250000))) else if n = 19 then (((879:ℚ)/(40000)), ((18201:ℚ)/(250000))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((13691:ℚ)/(100000)), ((-263893:ℚ)/(500000))) else if n = 3 then (((-188871:ℚ)/(1000000)), ((-166253:ℚ)/(500000))) else if n = 4 then (((-129907:ℚ)/(500000)), ((-72261:ℚ)/(500000))) else if n = 5 then (((-60929:ℚ)/(250000)), ((-10219:ℚ)/(500000))) else if n = 6 then (((-201351:ℚ)/(1000000)), ((54157:ℚ)/(1000000))) else if n = 7 then (((-15479:ℚ)/(100000)), ((19221:ℚ)/(200000))) else if n = 8 then (((-111851:ℚ)/(1000000)), ((58669:ℚ)/(500000))) else if n = 9 then (((-18723:ℚ)/(250000)), ((62799:ℚ)/(500000))) else if n = 10 then (((-22079:ℚ)/(500000)), ((12583:ℚ)/(100000))) else if n = 11 then (((-19111:ℚ)/(1000000)), ((24237:ℚ)/(200000))) else if n = 12 then (((1013:ℚ)/(1000000)), ((28421:ℚ)/(250000))) else if n = 13 then (((531:ℚ)/(31250)), ((26157:ℚ)/(250000))) else if n = 14 then (((3691:ℚ)/(125000)), ((94853:ℚ)/(1000000))) else if n = 15 then (((39231:ℚ)/(1000000)), ((2653:ℚ)/(31250))) else if n = 16 then (((46613:ℚ)/(1000000)), ((9387:ℚ)/(125000))) else if n = 17 then (((52097:ℚ)/(1000000)), ((32833:ℚ)/(500000))) else if n = 18 then (((56033:ℚ)/(1000000)), ((56723:ℚ)/(1000000))) else if n = 19 then (((58711:ℚ)/(1000000)), ((9667:ℚ)/(200000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((62663:ℚ)/(1000000)), ((-270821:ℚ)/(500000))) else if n = 3 then (((-256803:ℚ)/(1000000)), ((-141673:ℚ)/(500000))) else if n = 4 then (((-289451:ℚ)/(1000000)), ((-67887:ℚ)/(1000000))) else if n = 5 then (((-47533:ℚ)/(200000)), ((57713:ℚ)/(1000000))) else if n = 6 then (((-84783:ℚ)/(500000)), ((15167:ℚ)/(125000))) else if n = 7 then (((-427:ℚ)/(4000)), ((2953:ℚ)/(20000))) else if n = 8 then (((-858:ℚ)/(15625)), ((152523:ℚ)/(1000000))) else if n = 9 then (((-14343:ℚ)/(1000000)), ((72763:ℚ)/(500000))) else if n = 10 then (((8181:ℚ)/(500000)), ((26469:ℚ)/(200000))) else if n = 11 then (((487:ℚ)/(12500)), ((116331:ℚ)/(1000000))) else if n = 12 then (((13773:ℚ)/(250000)), ((12431:ℚ)/(125000))) else if n = 13 then (((33077:ℚ)/(500000)), ((4141:ℚ)/(50000))) else if n = 14 then (((73281:ℚ)/(1000000)), ((1048:ℚ)/(15625))) else if n = 15 then (((77381:ℚ)/(1000000)), ((52521:ℚ)/(1000000))) else if n = 16 then (((1237:ℚ)/(15625)), ((39299:ℚ)/(1000000))) else if n = 17 then (((19801:ℚ)/(250000)), ((27437:ℚ)/(1000000))) else if n = 18 then (((38961:ℚ)/(500000)), ((16889:ℚ)/(1000000))) else if n = 19 then (((18917:ℚ)/(250000)), ((7583:ℚ)/(1000000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-6393:ℚ)/(500000)), ((-109021:ℚ)/(200000))) else if n = 3 then (((-312387:ℚ)/(1000000)), ((-110281:ℚ)/(500000))) else if n = 4 then (((-296979:ℚ)/(1000000)), ((6967:ℚ)/(500000))) else if n = 5 then (((-207201:ℚ)/(1000000)), ((25987:ℚ)/(200000))) else if n = 6 then (((-116239:ℚ)/(1000000)), ((1731:ℚ)/(10000))) else if n = 7 then (((-8549:ℚ)/(200000)), ((22139:ℚ)/(125000))) else if n = 8 then (((2847:ℚ)/(250000)), ((80853:ℚ)/(500000))) else if n = 9 then (((48931:ℚ)/(1000000)), ((137801:ℚ)/(1000000))) else if n = 10 then (((73473:ℚ)/(1000000)), ((55643:ℚ)/(500000))) else if n = 11 then (((1103:ℚ)/(12500)), ((85231:ℚ)/(1000000))) else if n = 12 then (((95841:ℚ)/(1000000)), ((1223:ℚ)/(20000))) else if n = 13 then (((19657:ℚ)/(200000)), ((9923:ℚ)/(250000))) else if n = 14 then (((1517:ℚ)/(15625)), ((5259:ℚ)/(250000))) else if n = 15 then (((93381:ℚ)/(1000000)), ((5113:ℚ)/(1000000))) else if n = 16 then (((87997:ℚ)/(1000000)), ((-331:ℚ)/(40000))) else if n = 17 then (((81553:ℚ)/(1000000)), ((-19369:ℚ)/(1000000))) else if n = 18 then (((74489:ℚ)/(1000000)), ((-28433:ℚ)/(1000000))) else if n = 19 then (((33567:ℚ)/(500000)), ((-8931:ℚ)/(250000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-8799:ℚ)/(100000)), ((-538109:ℚ)/(1000000))) else if n = 3 then (((-7059:ℚ)/(20000)), ((-36793:ℚ)/(250000))) else if n = 4 then (((-8807:ℚ)/(31250)), ((9469:ℚ)/(100000))) else if n = 5 then (((-77727:ℚ)/(500000)), ((188811:ℚ)/(1000000))) else if n = 6 then (((-3009:ℚ)/(62500)), ((25359:ℚ)/(125000))) else if n = 7 then (((27653:ℚ)/(1000000)), ((90043:ℚ)/(500000))) else if n = 8 then (((37873:ℚ)/(500000)), ((3583:ℚ)/(25000))) else if n = 9 then (((102907:ℚ)/(1000000)), ((103891:ℚ)/(1000000))) else if n = 10 then (((4611:ℚ)/(40000)), ((419:ℚ)/(6250))) else if n = 11 then (((117611:ℚ)/(1000000)), ((34901:ℚ)/(1000000))) else if n = 12 then (((113401:ℚ)/(1000000)), ((8057:ℚ)/(1000000))) else if n = 13 then (((52557:ℚ)/(500000)), ((-6827:ℚ)/(500000))) else if n = 14 then (((9447:ℚ)/(100000)), ((-1229:ℚ)/(40000))) else if n = 15 then (((20663:ℚ)/(250000)), ((-43759:ℚ)/(1000000))) else if n = 16 then (((70453:ℚ)/(1000000)), ((-53369:ℚ)/(1000000))) else if n = 17 then (((58409:ℚ)/(1000000)), ((-1503:ℚ)/(25000))) else if n = 18 then (((46849:ℚ)/(1000000)), ((-12903:ℚ)/(200000))) else if n = 19 then (((35983:ℚ)/(1000000)), ((-16749:ℚ)/(250000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-32301:ℚ)/(200000)), ((-130197:ℚ)/(250000))) else if n = 3 then (((-188271:ℚ)/(500000)), ((-33353:ℚ)/(500000))) else if n = 4 then (((-245143:ℚ)/(1000000)), ((84107:ℚ)/(500000))) else if n = 5 then (((-87739:ℚ)/(1000000)), ((57073:ℚ)/(250000))) else if n = 6 then (((26067:ℚ)/(1000000)), ((20687:ℚ)/(100000))) else if n = 7 then (((18783:ℚ)/(200000)), ((78063:ℚ)/(500000))) else if n = 8 then (((12719:ℚ)/(100000)), ((100501:ℚ)/(1000000))) else if n = 9 then (((8583:ℚ)/(62500)), ((50239:ℚ)/(1000000))) else if n = 10 then (((133059:ℚ)/(1000000)), ((4413:ℚ)/(500000))) else if n = 11 then (((60223:ℚ)/(500000)), ((-23303:ℚ)/(1000000))) else if n = 12 then (((103523:ℚ)/(1000000)), ((-9397:ℚ)/(200000))) else if n = 13 then (((42441:ℚ)/(500000)), ((-12697:ℚ)/(200000))) else if n = 14 then (((66139:ℚ)/(1000000)), ((-74123:ℚ)/(1000000))) else if n = 15 then (((6033:ℚ)/(125000)), ((-16021:ℚ)/(200000))) else if n = 16 then (((6359:ℚ)/(200000)), ((-20617:ℚ)/(250000))) else if n = 17 then (((17007:ℚ)/(1000000)), ((-41039:ℚ)/(500000))) else if n = 18 then (((797:ℚ)/(200000)), ((-4977:ℚ)/(62500))) else if n = 19 then (((-7291:ℚ)/(1000000)), ((-37849:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-115961:ℚ)/(500000)), ((-246737:ℚ)/(500000))) else if n = 3 then (((-382029:ℚ)/(1000000)), ((2121:ℚ)/(125000))) else if n = 4 then (((-94869:ℚ)/(500000)), ((22889:ℚ)/(100000))) else if n = 5 then (((-11011:ℚ)/(1000000)), ((244323:ℚ)/(1000000))) else if n = 6 then (((48483:ℚ)/(500000)), ((92293:ℚ)/(500000))) else if n = 7 then (((146131:ℚ)/(1000000)), ((6801:ℚ)/(62500))) else if n = 8 then (((3139:ℚ)/(20000)), ((10137:ℚ)/(250000))) else if n = 9 then (((145653:ℚ)/(1000000)), ((-12959:ℚ)/(1000000))) else if n = 10 then (((123119:ℚ)/(1000000)), ((-51227:ℚ)/(1000000))) else if n = 11 then (((48053:ℚ)/(500000)), ((-76249:ℚ)/(1000000))) else if n = 12 then (((34299:ℚ)/(500000)), ((-90659:ℚ)/(1000000))) else if n = 13 then (((21399:ℚ)/(500000)), ((-96973:ℚ)/(1000000))) else if n = 14 then (((9903:ℚ)/(500000)), ((-97347:ℚ)/(1000000))) else if n = 15 then (((61:ℚ)/(1000000)), ((-46761:ℚ)/(500000))) else if n = 16 then (((-2049:ℚ)/(125000)), ((-21713:ℚ)/(250000))) else if n = 17 then (((-29711:ℚ)/(1000000)), ((-3919:ℚ)/(50000))) else if n = 18 then (((-1607:ℚ)/(40000)), ((-68871:ℚ)/(1000000))) else if n = 19 then (((-48109:ℚ)/(1000000)), ((-29449:ℚ)/(500000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-297889:ℚ)/(1000000)), ((-114173:ℚ)/(250000))) else if n = 3 then (((-184573:ℚ)/(500000)), ((49913:ℚ)/(500000))) else if n = 4 then (((-749:ℚ)/(6250)), ((272083:ℚ)/(1000000))) else if n = 5 then (((66847:ℚ)/(1000000)), ((235257:ℚ)/(1000000))) else if n = 6 then (((77773:ℚ)/(500000)), ((138851:ℚ)/(1000000))) else if n = 7 then (((176491:ℚ)/(1000000)), ((45231:ℚ)/(1000000))) else if n = 8 then (((9997:ℚ)/(62500)), ((-26317:ℚ)/(1000000))) else if n = 9 then (((1263:ℚ)/(10000)), ((-36847:ℚ)/(500000))) else if n = 10 then (((43763:ℚ)/(500000)), ((-50303:ℚ)/(500000))) else if n = 11 then (((25041:ℚ)/(500000)), ((-13999:ℚ)/(125000))) else if n = 12 then (((683:ℚ)/(40000)), ((-56199:ℚ)/(500000))) else if n = 13 then (((-161:ℚ)/(15625)), ((-13187:ℚ)/(125000))) else if n = 14 then (((-15959:ℚ)/(500000)), ((-3763:ℚ)/(40000))) else if n = 15 then (((-301:ℚ)/(6250)), ((-80169:ℚ)/(1000000))) else if n = 16 then (((-59667:ℚ)/(1000000)), ((-65207:ℚ)/(1000000))) else if n = 17 then (((-33571:ℚ)/(500000)), ((-50181:ℚ)/(1000000))) else if n = 18 then (((-891:ℚ)/(12500)), ((-35729:ℚ)/(1000000))) else if n = 19 then (((-909:ℚ)/(12500)), ((-1391:ℚ)/(62500))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-17907:ℚ)/(50000)), ((-411147:ℚ)/(1000000))) else if n = 3 then (((-338513:ℚ)/(1000000)), ((44471:ℚ)/(250000))) else if n = 4 then (((-40789:ℚ)/(1000000)), ((147247:ℚ)/(500000))) else if n = 5 then (((137839:ℚ)/(1000000)), ((101013:ℚ)/(500000))) else if n = 6 then (((48591:ℚ)/(250000)), ((3019:ℚ)/(40000))) else if n = 7 then (((90227:ℚ)/(500000)), ((-12559:ℚ)/(500000))) else if n = 8 then (((27137:ℚ)/(200000)), ((-17739:ℚ)/(200000))) else if n = 9 then (((82947:ℚ)/(1000000)), ((-4817:ℚ)/(40000))) else if n = 10 then (((33697:ℚ)/(1000000)), ((-129023:ℚ)/(1000000))) else if n = 11 then (((-3621:ℚ)/(500000)), ((-122467:ℚ)/(1000000))) else if n = 12 then (((-1929:ℚ)/(50000)), ((-53471:ℚ)/(500000))) else if n = 13 then (((-30377:ℚ)/(500000)), ((-4343:ℚ)/(50000))) else if n = 14 then (((-14991:ℚ)/(200000)), ((-32599:ℚ)/(500000))) else if n = 15 then (((-20649:ℚ)/(250000)), ((-10967:ℚ)/(250000))) else if n = 16 then (((-4253:ℚ)/(50000)), ((-1201:ℚ)/(50000))) else if n = 17 then (((-41793:ℚ)/(500000)), ((-6297:ℚ)/(1000000))) else if n = 18 then (((-79221:ℚ)/(1000000)), ((141:ℚ)/(15625))) else if n = 19 then (((-72833:ℚ)/(1000000)), ((5471:ℚ)/(250000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-411519:ℚ)/(1000000)), ((-357713:ℚ)/(1000000))) else if n = 3 then (((-291603:ℚ)/(1000000)), ((247389:ℚ)/(1000000))) else if n = 4 then (((41377:ℚ)/(1000000)), ((294411:ℚ)/(1000000))) else if n = 5 then (((12167:ℚ)/(62500)), ((148043:ℚ)/(1000000))) else if n = 6 then (((26061:ℚ)/(125000)), ((251:ℚ)/(100000))) else if n = 7 then (((39357:ℚ)/(250000)), ((-9171:ℚ)/(100000))) else if n = 8 then (((17657:ℚ)/(200000)), ((-8497:ℚ)/(62500))) else if n = 9 then (((2979:ℚ)/(125000)), ((-9017:ℚ)/(62500))) else if n = 10 then (((-27153:ℚ)/(1000000)), ((-65279:ℚ)/(500000))) else if n = 11 then (((-15733:ℚ)/(250000)), ((-10531:ℚ)/(100000))) else if n = 12 then (((-849:ℚ)/(10000)), ((-75611:ℚ)/(1000000))) else if n = 13 then (((-23891:ℚ)/(250000)), ((-45863:ℚ)/(1000000))) else if n = 14 then (((-12199:ℚ)/(125000)), ((-743:ℚ)/(40000))) else if n = 15 then (((-9339:ℚ)/(100000)), ((4989:ℚ)/(1000000))) else if n = 16 then (((-42481:ℚ)/(500000)), ((12183:ℚ)/(500000))) else if n = 17 then (((-73903:ℚ)/(1000000)), ((9889:ℚ)/(250000))) else if n = 18 then (((-61419:ℚ)/(1000000)), ((10169:ℚ)/(200000))) else if n = 19 then (((-4841:ℚ)/(100000)), ((58651:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-228501:ℚ)/(500000)), ((-37177:ℚ)/(125000))) else if n = 3 then (((-14417:ℚ)/(62500)), ((152499:ℚ)/(500000))) else if n = 4 then (((120383:ℚ)/(1000000)), ((271841:ℚ)/(1000000))) else if n = 5 then (((57877:ℚ)/(250000)), ((78853:ℚ)/(1000000))) else if n = 6 then (((49031:ℚ)/(250000)), ((-70773:ℚ)/(1000000))) else if n = 7 then (((110857:ℚ)/(1000000)), ((-72293:ℚ)/(500000))) else if n = 8 then (((12917:ℚ)/(500000)), ((-160031:ℚ)/(1000000))) else if n = 9 then (((-39811:ℚ)/(1000000)), ((-4397:ℚ)/(31250))) else if n = 10 then (((-41173:ℚ)/(500000)), ((-10489:ℚ)/(100000))) else if n = 11 then (((-13053:ℚ)/(125000)), ((-64393:ℚ)/(1000000))) else if n = 12 then (((-110679:ℚ)/(1000000)), ((-12993:ℚ)/(500000))) else if n = 13 then (((-26443:ℚ)/(250000)), ((6941:ℚ)/(1000000))) else if n = 14 then (((-46833:ℚ)/(500000)), ((2069:ℚ)/(62500))) else if n = 15 then (((-77453:ℚ)/(1000000)), ((52419:ℚ)/(1000000))) else if n = 16 then (((-29701:ℚ)/(500000)), ((1309:ℚ)/(20000))) else if n = 17 then (((-41119:ℚ)/(1000000)), ((18261:ℚ)/(250000))) else if n = 18 then (((-11829:ℚ)/(500000)), ((76143:ℚ)/(1000000))) else if n = 19 then (((-7679:ℚ)/(1000000)), ((3783:ℚ)/(50000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-493717:ℚ)/(1000000)), ((-57853:ℚ)/(250000))) else if n = 3 then (((-3173:ℚ)/(20000)), ((173971:ℚ)/(500000))) else if n = 4 then (((190193:ℚ)/(1000000)), ((228507:ℚ)/(1000000))) else if n = 5 then (((244563:ℚ)/(1000000)), ((1563:ℚ)/(1000000))) else if n = 6 then (((158843:ℚ)/(1000000)), ((-27013:ℚ)/(200000))) else if n = 7 then (((23853:ℚ)/(500000)), ((-175837:ℚ)/(1000000))) else if n = 8 then (((-20511:ℚ)/(500000)), ((-156827:ℚ)/(1000000))) else if n = 9 then (((-9589:ℚ)/(100000)), ((-110399:ℚ)/(1000000))) else if n = 10 then (((-60191:ℚ)/(500000)), ((-7171:ℚ)/(125000))) else if n = 11 then (((-30589:ℚ)/(250000)), ((-8947:ℚ)/(1000000))) else if n = 12 then (((-1371:ℚ)/(12500)), ((14963:ℚ)/(500000))) else if n = 13 then (((-88751:ℚ)/(1000000)), ((28979:ℚ)/(500000))) else if n = 14 then (((-64247:ℚ)/(1000000)), ((75773:ℚ)/(1000000))) else if n = 15 then (((-19673:ℚ)/(500000)), ((16969:ℚ)/(200000))) else if n = 16 then (((-401:ℚ)/(25000)), ((86919:ℚ)/(1000000))) else if n = 17 then (((4517:ℚ)/(1000000)), ((837:ℚ)/(10000))) else if n = 18 then (((21791:ℚ)/(1000000)), ((38349:ℚ)/(500000))) else if n = 19 then (((17819:ℚ)/(500000)), ((3359:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-520959:ℚ)/(1000000)), ((-20121:ℚ)/(125000))) else if n = 3 then (((-78999:ℚ)/(1000000)), ((74831:ℚ)/(200000))) else if n = 4 then (((61369:ℚ)/(250000)), ((4193:ℚ)/(25000))) else if n = 5 then (((14531:ℚ)/(62500)), ((-75887:ℚ)/(1000000))) else if n = 6 then (((101381:ℚ)/(1000000)), ((-182197:ℚ)/(1000000))) else if n = 7 then (((-1129:ℚ)/(50000)), ((-180789:ℚ)/(1000000))) else if n = 8 then (((-25221:ℚ)/(250000)), ((-63443:ℚ)/(500000))) else if n = 9 then (((-33437:ℚ)/(250000)), ((-11823:ℚ)/(200000))) else if n = 10 then (((-16667:ℚ)/(125000)), ((2107:ℚ)/(1000000))) else if n = 11 then (((-56341:ℚ)/(500000)), ((24259:ℚ)/(500000))) else if n = 12 then (((-2567:ℚ)/(31250)), ((39299:ℚ)/(500000))) else if n = 13 then (((-48883:ℚ)/(1000000)), ((18811:ℚ)/(200000))) else if n = 14 then (((-8671:ℚ)/(500000)), ((48909:ℚ)/(500000))) else if n = 15 then (((1253:ℚ)/(125000)), ((18597:ℚ)/(200000))) else if n = 16 then (((32129:ℚ)/(1000000)), ((4117:ℚ)/(50000))) else if n = 17 then (((48741:ℚ)/(1000000)), ((68193:ℚ)/(1000000))) else if n = 18 then (((60159:ℚ)/(1000000)), ((6541:ℚ)/(125000))) else if n = 19 then (((66949:ℚ)/(1000000)), ((36069:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-107641:ℚ)/(200000)), ((-17487:ℚ)/(200000))) else if n = 3 then (((89:ℚ)/(20000)), ((382377:ℚ)/(1000000))) else if n = 4 then (((282009:ℚ)/(1000000)), ((47061:ℚ)/(500000))) else if n = 5 then (((196547:ℚ)/(1000000)), ((-72771:ℚ)/(500000))) else if n = 6 then (((15519:ℚ)/(500000)), ((-206181:ℚ)/(1000000))) else if n = 7 then (((-89489:ℚ)/(1000000)), ((-79351:ℚ)/(500000))) else if n = 8 then (((-143547:ℚ)/(1000000)), ((-75313:ℚ)/(1000000))) else if n = 9 then (((-14619:ℚ)/(100000)), ((3403:ℚ)/(1000000))) else if n = 10 then (((-11851:ℚ)/(100000)), ((61143:ℚ)/(1000000))) else if n = 11 then (((-4849:ℚ)/(62500)), ((23759:ℚ)/(250000))) else if n = 12 then (((-17367:ℚ)/(500000)), ((108253:ℚ)/(1000000))) else if n = 13 then (((3569:ℚ)/(1000000)), ((105939:ℚ)/(1000000))) else if n = 14 then (((34283:ℚ)/(1000000)), ((2331:ℚ)/(25000))) else if n = 15 then (((14131:ℚ)/(250000)), ((74509:ℚ)/(1000000))) else if n = 16 then (((70669:ℚ)/(1000000)), ((13271:ℚ)/(250000))) else if n = 17 then (((77729:ℚ)/(1000000)), ((3137:ℚ)/(100000))) else if n = 18 then (((1234:ℚ)/(15625)), ((10953:ℚ)/(1000000))) else if n = 19 then (((37853:ℚ)/(500000)), ((-7193:ℚ)/(1000000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-136281:ℚ)/(250000)), ((-191:ℚ)/(15625))) else if n = 3 then (((17537:ℚ)/(200000)), ((372213:ℚ)/(1000000))) else if n = 4 then (((297001:ℚ)/(1000000)), ((2667:ℚ)/(200000))) else if n = 5 then (((17551:ℚ)/(125000)), ((-200247:ℚ)/(1000000))) else if n = 6 then (((-2703:ℚ)/(62500)), ((-20397:ℚ)/(100000))) else if n = 7 then (((-71507:ℚ)/(500000)), ((-1411:ℚ)/(12500))) else if n = 8 then (((-80869:ℚ)/(500000)), ((-109:ℚ)/(10000))) else if n = 9 then (((-130853:ℚ)/(1000000)), ((32637:ℚ)/(500000))) else if n = 10 then (((-4937:ℚ)/(62500)), ((1343:ℚ)/(12500))) else if n = 11 then (((-12491:ℚ)/(500000)), ((7507:ℚ)/(62500))) else if n = 12 then (((527:ℚ)/(25000)), ((111717:ℚ)/(1000000))) else if n = 13 then (((27551:ℚ)/(500000)), ((1811:ℚ)/(20000))) else if n = 14 then (((76577:ℚ)/(1000000)), ((15821:ℚ)/(250000))) else if n = 15 then (((21711:ℚ)/(250000)), ((17353:ℚ)/(500000))) else if n = 16 then (((8803:ℚ)/(100000)), ((99:ℚ)/(12500))) else if n = 17 then (((4121:ℚ)/(50000)), ((-7629:ℚ)/(500000))) else if n = 18 then (((1127:ℚ)/(15625)), ((-33981:ℚ)/(1000000))) else if n = 19 then (((29479:ℚ)/(500000)), ((-1501:ℚ)/(31250))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-33849:ℚ)/(62500)), ((63221:ℚ)/(1000000))) else if n = 3 then (((166703:ℚ)/(1000000)), ((43019:ℚ)/(125000))) else if n = 4 then (((72327:ℚ)/(250000)), ((-6847:ℚ)/(100000))) else if n = 5 then (((34923:ℚ)/(500000)), ((-117191:ℚ)/(500000))) else if n = 6 then (((-2801:ℚ)/(25000)), ((-35169:ℚ)/(200000))) else if n = 7 then (((-3503:ℚ)/(20000)), ((-2007:ℚ)/(40000))) else if n = 8 then (((-30471:ℚ)/(200000)), ((55371:ℚ)/(1000000))) else if n = 9 then (((-90651:ℚ)/(1000000)), ((114741:ℚ)/(1000000))) else if n = 10 then (((-2877:ℚ)/(125000)), ((16419:ℚ)/(125000))) else if n = 11 then (((4157:ℚ)/(125000)), ((14761:ℚ)/(125000))) else if n = 12 then (((71793:ℚ)/(1000000)), ((88151:ℚ)/(1000000))) else if n = 13 then (((92449:ℚ)/(1000000)), ((51851:ℚ)/(1000000))) else if n = 14 then (((24507:ℚ)/(250000)), ((2013:ℚ)/(125000))) else if n = 15 then (((46153:ℚ)/(500000)), ((-15031:ℚ)/(1000000))) else if n = 16 then (((79009:ℚ)/(1000000)), ((-19809:ℚ)/(500000))) else if n = 17 then (((61347:ℚ)/(1000000)), ((-57117:ℚ)/(1000000))) else if n = 18 then (((523:ℚ)/(12500)), ((-2121:ℚ)/(31250))) else if n = 19 then (((5587:ℚ)/(250000)), ((-72689:ℚ)/(1000000))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-131913:ℚ)/(250000)), ((137453:ℚ)/(1000000))) else if n = 3 then (((47541:ℚ)/(200000)), ((299543:ℚ)/(1000000))) else if n = 4 then (((259517:ℚ)/(1000000)), ((-29009:ℚ)/(200000))) else if n = 5 then (((-789:ℚ)/(100000)), ((-244441:ℚ)/(1000000))) else if n = 6 then (((-83299:ℚ)/(500000)), ((-125379:ℚ)/(1000000))) else if n = 7 then (((-181091:ℚ)/(1000000)), ((10017:ℚ)/(500000))) else if n = 8 then (((-58499:ℚ)/(500000)), ((56101:ℚ)/(500000))) else if n = 9 then (((-33223:ℚ)/(1000000)), ((28481:ℚ)/(200000))) else if n = 10 then (((9439:ℚ)/(250000)), ((15987:ℚ)/(125000))) else if n = 11 then (((8399:ℚ)/(100000)), ((89421:ℚ)/(1000000))) else if n = 12 then (((21027:ℚ)/(200000)), ((43257:ℚ)/(1000000))) else if n = 13 then (((26499:ℚ)/(250000)), ((-49:ℚ)/(250000))) else if n = 14 then (((46399:ℚ)/(500000)), ((-35459:ℚ)/(1000000))) else if n = 15 then (((35673:ℚ)/(500000)), ((-12093:ℚ)/(200000))) else if n = 16 then (((46309:ℚ)/(1000000)), ((-75283:ℚ)/(1000000))) else if n = 17 then (((10549:ℚ)/(500000)), ((-40561:ℚ)/(500000))) else if n = 18 then (((-409:ℚ)/(200000)), ((-39853:ℚ)/(500000))) else if n = 19 then (((-21791:ℚ)/(1000000)), ((-72859:ℚ)/(1000000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125899:ℚ)/(250000)), ((26131:ℚ)/(125000))) else if n = 3 then (((148639:ℚ)/(500000)), ((240531:ℚ)/(1000000))) else if n = 4 then (((13119:ℚ)/(62500)), ((-210541:ℚ)/(1000000))) else if n = 5 then (((-5301:ℚ)/(62500)), ((-229391:ℚ)/(1000000))) else if n = 6 then (((-19999:ℚ)/(100000)), ((-7373:ℚ)/(125000))) else if n = 7 then (((-39987:ℚ)/(250000)), ((87247:ℚ)/(1000000))) else if n = 8 then (((-12339:ℚ)/(200000)), ((29981:ℚ)/(200000))) else if n = 9 then (((30517:ℚ)/(1000000)), ((143009:ℚ)/(1000000))) else if n = 10 then (((90661:ℚ)/(1000000)), ((1528:ℚ)/(15625))) else if n = 11 then (((57887:ℚ)/(500000)), ((40579:ℚ)/(1000000))) else if n = 12 then (((1413:ℚ)/(12500)), ((-6051:ℚ)/(500000))) else if n = 13 then (((2883:ℚ)/(31250)), ((-1631:ℚ)/(31250))) else if n = 14 then (((6231:ℚ)/(100000)), ((-77371:ℚ)/(1000000))) else if n = 15 then (((7491:ℚ)/(250000)), ((-5537:ℚ)/(62500))) else if n = 16 then (((-27:ℚ)/(100000)), ((-44193:ℚ)/(500000))) else if n = 17 then (((-12873:ℚ)/(500000)), ((-79769:ℚ)/(1000000))) else if n = 18 then (((-22633:ℚ)/(500000)), ((-32819:ℚ)/(500000))) else if n = 19 then (((-5859:ℚ)/(100000)), ((-12121:ℚ)/(250000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-234939:ℚ)/(500000)), ((34579:ℚ)/(125000))) else if n = 3 then (((85639:ℚ)/(250000)), ((169953:ℚ)/(1000000))) else if n = 4 then (((72129:ℚ)/(500000)), ((-64989:ℚ)/(250000))) else if n = 5 then (((-15303:ℚ)/(100000)), ((-95389:ℚ)/(500000))) else if n = 6 then (((-103987:ℚ)/(500000)), ((2981:ℚ)/(200000))) else if n = 7 then (((-114883:ℚ)/(1000000)), ((141411:ℚ)/(1000000))) else if n = 8 then (((2063:ℚ)/(500000)), ((162051:ℚ)/(1000000))) else if n = 9 then (((44229:ℚ)/(500000)), ((58219:ℚ)/(500000))) else if n = 10 then (((31169:ℚ)/(250000)), ((47313:ℚ)/(1000000))) else if n = 11 then (((30359:ℚ)/(250000)), ((-8709:ℚ)/(500000))) else if n = 12 then (((18719:ℚ)/(200000)), ((-64533:ℚ)/(1000000))) else if n = 13 then (((10953:ℚ)/(200000)), ((-1418:ℚ)/(15625))) else if n = 14 then (((7431:ℚ)/(500000)), ((-6139:ℚ)/(62500))) else if n = 15 then (((-4999:ℚ)/(250000)), ((-571:ℚ)/(6250))) else if n = 16 then (((-2923:ℚ)/(62500)), ((-3:ℚ)/(40))) else if n = 17 then (((-64543:ℚ)/(1000000)), ((-26741:ℚ)/(500000))) else if n = 18 then (((-73777:ℚ)/(1000000)), ((-30239:ℚ)/(1000000))) else if n = 19 then (((-75651:ℚ)/(1000000)), ((-311:ℚ)/(40000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-53393:ℚ)/(125000)), ((84727:ℚ)/(250000))) else if n = 3 then (((185681:ℚ)/(500000)), ((91203:ℚ)/(1000000))) else if n = 4 then (((67593:ℚ)/(1000000)), ((-57903:ℚ)/(200000))) else if n = 5 then (((-8221:ℚ)/(40000)), ((-16571:ℚ)/(125000))) else if n = 6 then (((-37907:ℚ)/(200000)), ((86901:ℚ)/(1000000))) else if n = 7 then (((-52637:ℚ)/(1000000)), ((87213:ℚ)/(500000))) else if n = 8 then (((69243:ℚ)/(1000000)), ((14657:ℚ)/(100000))) else if n = 9 then (((12959:ℚ)/(100000)), ((67741:ℚ)/(1000000))) else if n = 10 then (((132713:ℚ)/(1000000)), ((-407:ℚ)/(31250))) else if n = 11 then (((99699:ℚ)/(1000000)), ((-14297:ℚ)/(200000))) else if n = 12 then (((3219:ℚ)/(62500)), ((-2027:ℚ)/(20000))) else if n = 13 then (((397:ℚ)/(125000)), ((-105949:ℚ)/(1000000))) else if n = 14 then (((-36631:ℚ)/(1000000)), ((-46171:ℚ)/(500000))) else if n = 15 then (((-8029:ℚ)/(125000)), ((-67977:ℚ)/(1000000))) else if n = 16 then (((-79251:ℚ)/(1000000)), ((-39137:ℚ)/(1000000))) else if n = 17 then (((-16633:ℚ)/(200000)), ((-10477:ℚ)/(1000000))) else if n = 18 then (((-78313:ℚ)/(1000000)), ((7493:ℚ)/(500000))) else if n = 19 then (((-67227:ℚ)/(1000000)), ((35553:ℚ)/(1000000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-188107:ℚ)/(500000)), ((394681:ℚ)/(1000000))) else if n = 3 then (((47789:ℚ)/(125000)), ((2017:ℚ)/(250000))) else if n = 4 then (((-2847:ℚ)/(200000)), ((-928:ℚ)/(3125))) else if n = 5 then (((-236909:ℚ)/(1000000)), ((-3037:ℚ)/(50000))) else if n = 6 then (((-147017:ℚ)/(1000000)), ((9241:ℚ)/(62500))) else if n = 7 then (((17481:ℚ)/(1000000)), ((90677:ℚ)/(500000))) else if n = 8 then (((24511:ℚ)/(200000)), ((106101:ℚ)/(1000000))) else if n = 9 then (((9131:ℚ)/(62500)), ((1543:ℚ)/(250000))) else if n = 10 then (((113099:ℚ)/(1000000)), ((-70647:ℚ)/(1000000))) else if n = 11 then (((13867:ℚ)/(250000)), ((-109423:ℚ)/(1000000))) else if n = 12 then (((-381:ℚ)/(125000)), ((-56823:ℚ)/(500000))) else if n = 13 then (((-49231:ℚ)/(1000000)), ((-93871:ℚ)/(1000000))) else if n = 14 then (((-39077:ℚ)/(500000)), ((-61327:ℚ)/(1000000))) else if n = 15 then (((-90083:ℚ)/(1000000)), ((-1571:ℚ)/(62500))) else if n = 16 then (((-87983:ℚ)/(1000000)), ((1691:ℚ)/(200000))) else if n = 17 then (((-4737:ℚ)/(62500)), ((35803:ℚ)/(1000000))) else if n = 18 then (((-287:ℚ)/(5000)), ((27671:ℚ)/(500000))) else if n = 19 then (((-9039:ℚ)/(250000)), ((8363:ℚ)/(125000))) else (0,0)) n else (0,0));
  let aTab := fun i n : ℕ => if i = 0 then (if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((234448329:ℚ)/(500000000)), ((-223932941:ℚ)/(500000000))) else if n = 3 then (((178381819:ℚ)/(1000000000)), ((-18823743:ℚ)/(40000000))) else if n = 4 then (((19280249:ℚ)/(1000000000)), ((-84001153:ℚ)/(200000000))) else if n = 5 then (((-72507891:ℚ)/(1000000000)), ((-179227913:ℚ)/(500000000))) else if n = 6 then (((-127120217:ℚ)/(1000000000)), ((-75137747:ℚ)/(250000000))) else if n = 7 then (((-159849503:ℚ)/(1000000000)), ((-62387377:ℚ)/(250000000))) else if n = 8 then (((-35813173:ℚ)/(200000000)), ((-102787167:ℚ)/(500000000))) else if n = 9 then (((-189638311:ℚ)/(1000000000)), ((-167890733:ℚ)/(1000000000))) else if n = 10 then (((-24317363:ℚ)/(125000000)), ((-8475311:ℚ)/(62500000))) else if n = 11 then (((-195652747:ℚ)/(1000000000)), ((-107880471:ℚ)/(1000000000))) else if n = 12 then (((-97106419:ℚ)/(500000000)), ((-83994583:ℚ)/(1000000000))) else if n = 13 then (((-191045957:ℚ)/(1000000000)), ((-31671027:ℚ)/(500000000))) else if n = 14 then (((-93358833:ℚ)/(500000000)), ((-45421809:ℚ)/(1000000000))) else if n = 15 then (((-90810579:ℚ)/(500000000)), ((-29820271:ℚ)/(1000000000))) else if n = 16 then (((-176033179:ℚ)/(1000000000)), ((-16195637:ℚ)/(1000000000))) else if n = 17 then (((-170150377:ℚ)/(1000000000)), ((-426451:ℚ)/(100000000))) else if n = 18 then (((-41028339:ℚ)/(250000000)), ((49673:ℚ)/(8000000))) else if n = 19 then (((-39505743:ℚ)/(250000000)), ((3855697:ℚ)/(250000000))) else (0,0)) else (if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((394293513:ℚ)/(1000000000)), ((-75321763:ℚ)/(200000000))) else if n = 3 then (((13554087:ℚ)/(100000000)), ((-357573793:ℚ)/(1000000000))) else if n = 4 then (((13633187:ℚ)/(1000000000)), ((-296988923:ℚ)/(1000000000))) else if n = 5 then (((-969779:ℚ)/(20000000)), ((-47942771:ℚ)/(200000000))) else if n = 6 then (((-40611291:ℚ)/(500000000)), ((-192034983:ℚ)/(1000000000))) else if n = 7 then (((-98273577:ℚ)/(1000000000)), ((-153420079:ℚ)/(1000000000))) else if n = 8 then (((-26618301:ℚ)/(250000000)), ((-3819851:ℚ)/(31250000))) else if n = 9 then (((-6842983:ℚ)/(62500000)), ((-96931759:ℚ)/(1000000000))) else if n = 10 then (((-54698631:ℚ)/(500000000)), ((-19064071:ℚ)/(250000000))) else if n = 11 then (((-5371651:ℚ)/(50000000)), ((-59237217:ℚ)/(1000000000))) else if n = 12 then (((-104347639:ℚ)/(1000000000)), ((-22564513:ℚ)/(500000000))) else if n = 13 then (((-100612517:ℚ)/(1000000000)), ((-6671697:ℚ)/(200000000))) else if n = 14 then (((-96528021:ℚ)/(1000000000)), ((-23481857:ℚ)/(1000000000))) else if n = 15 then (((-4614383:ℚ)/(50000000)), ((-7576327:ℚ)/(500000000))) else if n = 16 then (((-8801659:ℚ)/(100000000)), ((-8097817:ℚ)/(1000000000))) else if n = 17 then (((-167591:ℚ)/(2000000)), ((-1050091:ℚ)/(500000000))) else if n = 18 then (((-79675683:ℚ)/(1000000000)), ((1507239:ℚ)/(500000000))) else if n = 19 then (((-75688837:ℚ)/(1000000000)), ((1846777:ℚ)/(250000000))) else (0,0));
  let uTab := (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((990405977:ℚ)/(1000000000)), ((-69092911:ℚ)/(500000000))) else if n = 3 then (((97595761:ℚ)/(100000000)), ((-217958709:ℚ)/(1000000000))) else if n = 4 then (((961808993:ℚ)/(1000000000)), ((-273720183:ℚ)/(1000000000))) else if n = 5 then (((474319797:ℚ)/(500000000)), ((-316357691:ℚ)/(1000000000))) else if n = 6 then (((936475793:ℚ)/(1000000000)), ((-350731203:ℚ)/(1000000000))) else if n = 7 then (((925219409:ℚ)/(1000000000)), ((-189715817:ℚ)/(500000000))) else if n = 8 then (((28586171:ℚ)/(31250000)), ((-80800513:ℚ)/(200000000))) else if n = 9 then (((28280863:ℚ)/(31250000)), ((-425437057:ℚ)/(1000000000))) else if n = 10 then (((895822537:ℚ)/(1000000000)), ((-222205593:ℚ)/(500000000))) else if n = 11 then (((887188899:ℚ)/(1000000000)), ((-461405627:ℚ)/(1000000000))) else if n = 12 then (((439512731:ℚ)/(500000000)), ((-476774093:ℚ)/(1000000000))) else if n = 13 then (((8712807:ℚ)/(10000000)), ((-122696077:ℚ)/(250000000))) else if n = 14 then (((863911071:ℚ)/(1000000000)), ((-503643707:ℚ)/(1000000000))) else if n = 15 then (((34275179:ℚ)/(40000000)), ((-515516121:ℚ)/(1000000000))) else if n = 16 then (((17003083:ℚ)/(20000000)), ((-263266613:ℚ)/(500000000))) else if n = 17 then (((843707631:ℚ)/(1000000000)), ((-536802291:ℚ)/(1000000000))) else if n = 18 then (((104689513:ℚ)/(125000000)), ((-546412011:ℚ)/(1000000000))) else if n = 19 then (((207889663:ℚ)/(250000000)), ((-138859081:ℚ)/(250000000))) else (0,0));
  ∀ (i : Fin 2) (k : Fin 24) (n : Fin 18),
    ‖((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((((11/10:ℚ) + (k.val:ℚ)/5):ℚ):ℂ)*Complex.I)) -
      (((BtabAll i.val k.val (n.val+2)).1:ℂ) + ((BtabAll i.val k.val (n.val+2)).2:ℂ)*Complex.I)‖ ≤ 1/1000 := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sum4 qOf wOf sigOf tOf tbOf csigOf sumUOf BtabAll aTab uTab i k n; let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; have hUerr_all : ∀ (m : Fin 18), ‖((m.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I)) - TC (uTab (m.val+2))‖ ≤ 1/50000 := by
    intro m; have h := base_chain_approx32 (m.val+2) (by omega) (by omega) (0:ℚ) (1/5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (uTab (m.val+2))
        (by fin_cases m <;> decide +kernel)
    simpa [zero_add, TC] using h
  have ha_all : ∀ (m : Fin 2) (m' : Fin 18), ‖((m'.val+2:ℕ):ℂ)^(-(((sigOf m.val):ℂ) + ((11/10:ℚ):ℂ)*Complex.I)) - TC (aTab m.val (m'.val+2))‖ ≤ 1/50000 := by
    intro m m'; have h := base_chain_approx32 (m'.val+2) (by omega) (by omega) (sigOf m.val) (11/10)
        (by fin_cases m <;> norm_num [sigOf])
        (by fin_cases m <;> norm_num [sigOf])
        (by norm_num) (by norm_num) (aTab m.val (m'.val+2))
        (by fin_cases m <;> fin_cases m' <;> decide +kernel)
    simpa [TC] using h
  have hB0_all : ∀ (m : Fin 2) (m' : Fin 18), BtabAll m.val 0 (m'.val+2) =
      (((⌊(10:ℚ)^6 * (aTab m.val (m'.val+2)).1⌋ : ℚ)/(10:ℚ)^6),
       ((⌊(10:ℚ)^6 * (aTab m.val (m'.val+2)).2⌋ : ℚ)/(10:ℚ)^6)) := by
    intro m m'; fin_cases m <;> fin_cases m' <;> decide +kernel
  have hRec_all : ∀ (m : Fin 2) (m' : Fin 18) (j : ℕ), j < 23 →
      BtabAll m.val (j+1) (m'.val+2) =
      (((⌊(10:ℚ)^6 * ((BtabAll m.val j (m'.val+2)).1*(uTab (m'.val+2)).1 - (BtabAll m.val j (m'.val+2)).2*(uTab (m'.val+2)).2)⌋ : ℚ)/(10:ℚ)^6),
       ((⌊(10:ℚ)^6 * ((BtabAll m.val j (m'.val+2)).1*(uTab (m'.val+2)).2 + (BtabAll m.val j (m'.val+2)).2*(uTab (m'.val+2)).1)⌋ : ℚ)/(10:ℚ)^6)) := by
    intro m m' j hj; fin_cases m <;> fin_cases m' <;> interval_cases j <;> decide +kernel
  change ‖((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((((11/10:ℚ) + (k.val:ℚ)/5):ℚ):ℂ)*Complex.I)) -
      TC (BtabAll i.val k.val (n.val+2))‖ ≤ 1/1000
  have hbase := ha_all i n; have hBbase : ‖((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((11/10:ℚ):ℂ)*Complex.I)) - TC (BtabAll i.val 0 (n.val+2))‖ ≤ 1/25000 := by
    rw [hB0_all i n]; have hr := round6_pair_error (aTab i.val (n.val+2)); have hr' : ‖TC (aTab i.val (n.val+2)) -
            TC (((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).1⌋ : ℚ)/(10:ℚ)^6),
                ((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).2⌋ : ℚ)/(10:ℚ)^6))‖ ≤ 2/1000000 := by
      simpa [TC] using hr
    have heq : ((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((11/10:ℚ):ℂ)*Complex.I)) -
          TC (((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).1⌋ : ℚ)/(10:ℚ)^6),
              ((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).2⌋ : ℚ)/(10:ℚ)^6)) =
        (((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((11/10:ℚ):ℂ)*Complex.I)) - TC (aTab i.val (n.val+2))) +
        (TC (aTab i.val (n.val+2)) -
          TC (((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).1⌋ : ℚ)/(10:ℚ)^6),
              ((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).2⌋ : ℚ)/(10:ℚ)^6))) := by ring
    rw [heq]; have htri := norm_add_le
      (((n.val+2:ℕ):ℂ)^(-(((sigOf i.val):ℂ) + ((11/10:ℚ):ℂ)*Complex.I)) - TC (aTab i.val (n.val+2)))
      (TC (aTab i.val (n.val+2)) -
          TC (((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).1⌋ : ℚ)/(10:ℚ)^6),
              ((⌊(10:ℚ)^6 * (aTab i.val (n.val+2)).2⌋ : ℚ)/(10:ℚ)^6)))
    linarith
  have hvnorm : ‖((n.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I))‖ = 1 := by
    have hpos : (0:ℝ) < ((n.val+2:ℕ):ℝ) := by positivity
    rw [show ((n.val+2:ℕ):ℂ) = ((((n.val+2:ℕ):ℝ)):ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (-(((1/5:ℚ):ℂ)*Complex.I)).re = 0 := by simp
    rw [hre, Real.rpow_zero]
  have hUerr := hUerr_all n; have hUnorm : ‖TC (uTab (n.val+2))‖ ≤ 1 + 1/50000 := by
    have htri : ‖TC (uTab (n.val+2))‖ ≤
        ‖((n.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I))‖ +
        ‖((n.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I)) - TC (uTab (n.val+2))‖ := by
      calc ‖TC (uTab (n.val+2))‖ =
          ‖((n.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I)) -
            (((n.val+2:ℕ):ℂ)^(-(((1/5:ℚ):ℂ)*Complex.I)) - TC (uTab (n.val+2)))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [hvnorm] at htri; linarith
  have hki : k.val ≤ 23 := by have := k.isLt; omega
  have hσ0 : 0 ≤ sigOf i.val := by fin_cases i <;> norm_num [sigOf]
  exact B_iter_approx (n.val+2) (by omega) (sigOf i.val) hσ0 (uTab (n.val+2))
    (fun j => BtabAll i.val j (n.val+2)) hBbase hUerr hUnorm (fun j hj => hRec_all i n j hj) k.val hki
private theorem grid_rat_all :
  let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n => if n = 1 then 0 else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sum4 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (gadd (f 1) (f 2)) (f 3)) (f 4);  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sum4 fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/8); let tmax := min (t + 1/10) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (161/1000)^(j + 1); Eb + 1/20 + 1/10 + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2);  let qOf := fun j : ℕ => if j = 0 then 3 else if j = 1 then 4 else 5; let wOf : ℕ → ℕ → ℚ×ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0)); let sigOf := fun i : ℕ => if i = 0 then (5/8:ℚ) else (7/8:ℚ); let tOf := fun k : ℕ => (11/10:ℚ) + (k : ℚ)/5; let tbOf := fun j : ℕ => if j = 0 then (57/10:ℚ) else if j = 1 then (428/100:ℚ) else (342/100:ℚ); let csigOf := fun i : ℕ => if i = 0 then (2/3:ℚ) else (4/7:ℚ); let sumUOf := fun j : ℕ => if j ≤ 1 then (3/50:ℚ) else (29/500:ℚ); 
  let BtabAll := fun i k n : ℕ => if i = 0 then (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((14653:ℚ)/(31250)), ((-223933:ℚ)/(500000))) else if n = 3 then (((178381:ℚ)/(1000000)), ((-235297:ℚ)/(500000))) else if n = 4 then (((241:ℚ)/(12500)), ((-210003:ℚ)/(500000))) else if n = 5 then (((-18127:ℚ)/(250000)), ((-44807:ℚ)/(125000))) else if n = 6 then (((-127121:ℚ)/(1000000)), ((-300551:ℚ)/(1000000))) else if n = 7 then (((-3197:ℚ)/(20000)), ((-4991:ℚ)/(20000))) else if n = 8 then (((-89533:ℚ)/(500000)), ((-8223:ℚ)/(40000))) else if n = 9 then (((-189639:ℚ)/(1000000)), ((-167891:ℚ)/(1000000))) else if n = 10 then (((-194539:ℚ)/(1000000)), ((-27121:ℚ)/(200000))) else if n = 11 then (((-195653:ℚ)/(1000000)), ((-107881:ℚ)/(1000000))) else if n = 12 then (((-194213:ℚ)/(1000000)), ((-16799:ℚ)/(200000))) else if n = 13 then (((-95523:ℚ)/(500000)), ((-63343:ℚ)/(1000000))) else if n = 14 then (((-93359:ℚ)/(500000)), ((-22711:ℚ)/(500000))) else if n = 15 then (((-90811:ℚ)/(500000)), ((-29821:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(500000)), ((-4049:ℚ)/(250000))) else if n = 17 then (((-170151:ℚ)/(1000000)), ((-853:ℚ)/(200000))) else if n = 18 then (((-82057:ℚ)/(500000)), ((6209:ℚ)/(1000000))) else if n = 19 then (((-158023:ℚ)/(1000000)), ((7711:ℚ)/(500000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((100627:ℚ)/(250000)), ((-127091:ℚ)/(250000))) else if n = 3 then (((35761:ℚ)/(500000)), ((-6227:ℚ)/(12500))) else if n = 4 then (((-96421:ℚ)/(1000000)), ((-409243:ℚ)/(1000000))) else if n = 5 then (((-36437:ℚ)/(200000)), ((-79277:ℚ)/(250000))) else if n = 6 then (((-224459:ℚ)/(1000000)), ((-118437:ℚ)/(500000))) else if n = 7 then (((-30323:ℚ)/(125000)), ((-170237:ℚ)/(1000000))) else if n = 8 then (((-49371:ℚ)/(200000)), ((-115709:ℚ)/(1000000))) else if n = 9 then (((-30381:ℚ)/(125000)), ((-3563:ℚ)/(50000))) else if n = 10 then (((-234537:ℚ)/(1000000)), ((-35023:ℚ)/(1000000))) else if n = 11 then (((-223359:ℚ)/(1000000)), ((-1359:ℚ)/(250000))) else if n = 12 then (((-42153:ℚ)/(200000)), ((18761:ℚ)/(1000000))) else if n = 13 then (((-197543:ℚ)/(1000000)), ((9643:ℚ)/(250000))) else if n = 14 then (((-36837:ℚ)/(200000)), ((27399:ℚ)/(500000))) else if n = 15 then (((-85501:ℚ)/(500000)), ((17019:ℚ)/(250000))) else if n = 16 then (((-19773:ℚ)/(125000)), ((39459:ℚ)/(500000))) else if n = 17 then (((-18231:ℚ)/(125000)), ((87739:ℚ)/(1000000))) else if n = 18 then (((-16757:ℚ)/(125000)), ((94873:ℚ)/(1000000))) else if n = 19 then (((-3071:ℚ)/(25000)), ((25149:ℚ)/(250000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((328397:ℚ)/(1000000)), ((-139777:ℚ)/(250000))) else if n = 3 then (((-4847:ℚ)/(125000)), ((-125443:ℚ)/(250000))) else if n = 4 then (((-204757:ℚ)/(1000000)), ((-183611:ℚ)/(500000))) else if n = 5 then (((-68287:ℚ)/(250000)), ((-121593:ℚ)/(500000))) else if n = 6 then (((-1833:ℚ)/(6250)), ((-71551:ℚ)/(500000))) else if n = 7 then (((-289037:ℚ)/(1000000)), ((-65463:ℚ)/(1000000))) else if n = 8 then (((-3407:ℚ)/(12500)), ((-1529:ℚ)/(250000))) else if n = 9 then (((-250273:ℚ)/(1000000)), ((608:ℚ)/(15625))) else if n = 10 then (((-225669:ℚ)/(1000000)), ((9107:ℚ)/(125000))) else if n = 11 then (((-20067:ℚ)/(100000)), ((24559:ℚ)/(250000))) else if n = 12 then (((-44081:ℚ)/(250000)), ((58489:ℚ)/(500000))) else if n = 13 then (((-30637:ℚ)/(200000)), ((65279:ℚ)/(500000))) else if n = 14 then (((-131521:ℚ)/(1000000)), ((17513:ℚ)/(125000))) else if n = 15 then (((-55717:ℚ)/(500000)), ((146487:ℚ)/(1000000))) else if n = 16 then (((-1452:ℚ)/(15625)), ((150381:ℚ)/(1000000))) else if n = 17 then (((-15191:ℚ)/(200000)), ((152317:ℚ)/(1000000))) else if n = 18 then (((-12087:ℚ)/(200000)), ((152707:ℚ)/(1000000))) else if n = 19 then (((-23137:ℚ)/(500000)), ((151881:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((49597:ℚ)/(200000)), ((-149781:ℚ)/(250000))) else if n = 3 then (((-14721:ℚ)/(100000)), ((-481257:ℚ)/(1000000))) else if n = 4 then (((-148727:ℚ)/(500000)), ((-4643:ℚ)/(15625))) else if n = 5 then (((-336053:ℚ)/(1000000)), ((-36071:ℚ)/(250000))) else if n = 6 then (((-8121:ℚ)/(25000)), ((-623:ℚ)/(20000))) else if n = 7 then (((-146131:ℚ)/(500000)), ((24551:ℚ)/(500000))) else if n = 8 then (((-125899:ℚ)/(500000)), ((2613:ℚ)/(25000))) else if n = 9 then (((-10497:ℚ)/(50000)), ((14169:ℚ)/(100000))) else if n = 10 then (((-84891:ℚ)/(500000)), ((33111:ℚ)/(200000))) else if n = 11 then (((-66353:ℚ)/(500000)), ((5617:ℚ)/(31250))) else if n = 12 then (((-49611:ℚ)/(500000)), ((186893:ℚ)/(1000000))) else if n = 13 then (((-4337:ℚ)/(62500)), ((188933:ℚ)/(1000000))) else if n = 14 then (((-2153:ℚ)/(50000)), ((187277:ℚ)/(1000000))) else if n = 15 then (((-1997:ℚ)/(100000)), ((182967:ℚ)/(1000000))) else if n = 16 then (((177:ℚ)/(1000000)), ((22097:ℚ)/(125000))) else if n = 17 then (((221:ℚ)/(12500)), ((169283:ℚ)/(1000000))) else if n = 18 then (((1313:ℚ)/(40000)), ((40229:ℚ)/(250000))) else if n = 19 then (((1147:ℚ)/(25000)), ((19:ℚ)/(125))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((32563:ℚ)/(200000)), ((-125529:ℚ)/(200000))) else if n = 3 then (((-49713:ℚ)/(200000)), ((-437601:ℚ)/(1000000))) else if n = 4 then (((-367431:ℚ)/(1000000)), ((-40877:ℚ)/(200000))) else if n = 5 then (((-364439:ℚ)/(1000000)), ((-30561:ℚ)/(1000000))) else if n = 6 then (((-315131:ℚ)/(1000000)), ((2119:ℚ)/(25000))) else if n = 7 then (((-3934:ℚ)/(15625)), ((156323:ℚ)/(1000000))) else if n = 8 then (((-47027:ℚ)/(250000)), ((197337:ℚ)/(1000000))) else if n = 9 then (((-129713:ℚ)/(1000000)), ((217543:ℚ)/(1000000))) else if n = 10 then (((-78521:ℚ)/(1000000)), ((2797:ℚ)/(12500))) else if n = 11 then (((-34801:ℚ)/(1000000)), ((110349:ℚ)/(500000))) else if n = 12 then (((1887:ℚ)/(1000000)), ((21159:ℚ)/(100000))) else if n = 13 then (((6453:ℚ)/(200000)), ((19867:ℚ)/(100000))) else if n = 14 then (((357:ℚ)/(6250)), ((183477:ℚ)/(1000000))) else if n = 15 then (((7721:ℚ)/(100000)), ((6683:ℚ)/(40000))) else if n = 16 then (((23307:ℚ)/(250000)), ((150193:ℚ)/(1000000))) else if n = 17 then (((26447:ℚ)/(250000)), ((66667:ℚ)/(500000))) else if n = 18 then (((115417:ℚ)/(1000000)), ((116833:ℚ)/(1000000))) else if n = 19 then (((61289:ℚ)/(500000)), ((100913:ℚ)/(1000000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((74521:ℚ)/(1000000)), ((-644123:ℚ)/(1000000))) else if n = 3 then (((-21123:ℚ)/(62500)), ((-46613:ℚ)/(125000))) else if n = 4 then (((-409343:ℚ)/(1000000)), ((-96007:ℚ)/(1000000))) else if n = 5 then (((-35539:ℚ)/(100000)), ((86301:ℚ)/(1000000))) else if n = 6 then (((-53077:ℚ)/(200000)), ((189901:ℚ)/(1000000))) else if n = 7 then (((-34727:ℚ)/(200000)), ((60041:ℚ)/(250000))) else if n = 8 then (((-92349:ℚ)/(1000000)), ((256511:ℚ)/(1000000))) else if n = 9 then (((-12419:ℚ)/(500000)), ((126029:ℚ)/(500000))) else if n = 10 then (((291:ℚ)/(10000)), ((14709:ℚ)/(62500))) else if n = 11 then (((17739:ℚ)/(250000)), ((105929:ℚ)/(500000))) else if n = 12 then (((102539:ℚ)/(1000000)), ((185093:ℚ)/(1000000))) else if n = 13 then (((25123:ℚ)/(200000)), ((78631:ℚ)/(500000))) else if n = 14 then (((141753:ℚ)/(1000000)), ((129739:ℚ)/(1000000))) else if n = 15 then (((152289:ℚ)/(1000000)), ((323:ℚ)/(3125))) else if n = 16 then (((158339:ℚ)/(1000000)), ((78599:ℚ)/(1000000))) else if n = 17 then (((40207:ℚ)/(250000)), ((55707:ℚ)/(1000000))) else if n = 18 then (((80251:ℚ)/(500000)), ((1087:ℚ)/(31250))) else if n = 19 then (((157981:ℚ)/(1000000)), ((1583:ℚ)/(100000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-15203:ℚ)/(1000000)), ((-324121:ℚ)/(500000))) else if n = 3 then (((-411121:ℚ)/(1000000)), ((-72569:ℚ)/(250000))) else if n = 4 then (((-419989:ℚ)/(1000000)), ((3941:ℚ)/(200000))) else if n = 5 then (((-77459:ℚ)/(250000)), ((97149:ℚ)/(500000))) else if n = 6 then (((-181923:ℚ)/(1000000)), ((67729:ℚ)/(250000))) else if n = 7 then (((-2781:ℚ)/(40000)), ((288087:ℚ)/(1000000))) else if n = 8 then (((9577:ℚ)/(500000)), ((135977:ℚ)/(500000))) else if n = 9 then (((21189:ℚ)/(250000)), ((59669:ℚ)/(250000))) else if n = 10 then (((130657:ℚ)/(1000000)), ((98947:ℚ)/(500000))) else if n = 11 then (((160703:ℚ)/(1000000)), ((77609:ℚ)/(500000))) else if n = 12 then (((178381:ℚ)/(1000000)), ((113813:ℚ)/(1000000))) else if n = 13 then (((186627:ℚ)/(1000000)), ((75369:ℚ)/(1000000))) else if n = 14 then (((46951:ℚ)/(250000)), ((40689:ℚ)/(1000000))) else if n = 15 then (((183777:ℚ)/(1000000)), ((10059:ℚ)/(1000000))) else if n = 16 then (((175997:ℚ)/(1000000)), ((-331:ℚ)/(20000))) else if n = 17 then (((33119:ℚ)/(200000)), ((-39333:ℚ)/(1000000))) else if n = 18 then (((153429:ℚ)/(1000000)), ((-58569:ℚ)/(1000000))) else if n = 19 then (((140163:ℚ)/(1000000)), ((-14917:ℚ)/(200000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-20927:ℚ)/(200000)), ((-319961:ℚ)/(500000))) else if n = 3 then (((-92901:ℚ)/(200000)), ((-19369:ℚ)/(100000))) else if n = 4 then (((-99639:ℚ)/(250000)), ((133911:ℚ)/(1000000))) else if n = 5 then (((-29057:ℚ)/(125000)), ((282337:ℚ)/(1000000))) else if n = 6 then (((-18837:ℚ)/(250000)), ((39689:ℚ)/(125000))) else if n = 7 then (((44983:ℚ)/(1000000)), ((292923:ℚ)/(1000000))) else if n = 8 then (((127391:ℚ)/(1000000)), ((241033:ℚ)/(1000000))) else if n = 9 then (((44561:ℚ)/(250000)), ((8997:ℚ)/(50000))) else if n = 10 then (((204991:ℚ)/(1000000)), ((29803:ℚ)/(250000))) else if n = 11 then (((13387:ℚ)/(62500)), ((31779:ℚ)/(500000))) else if n = 12 then (((26383:ℚ)/(125000)), ((14997:ℚ)/(1000000))) else if n = 13 then (((99797:ℚ)/(500000)), ((-25927:ℚ)/(1000000))) else if n = 14 then (((91369:ℚ)/(500000)), ((-11887:ℚ)/(200000))) else if n = 15 then (((8133:ℚ)/(50000)), ((-86121:ℚ)/(1000000))) else if n = 16 then (((14091:ℚ)/(100000)), ((-106739:ℚ)/(1000000))) else if n = 17 then (((118599:ℚ)/(1000000)), ((-61039:ℚ)/(500000))) else if n = 18 then (((6031:ℚ)/(62500)), ((-16611:ℚ)/(125000))) else if n = 19 then (((37563:ℚ)/(500000)), ((-69937:ℚ)/(500000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-9603:ℚ)/(50000)), ((-154831:ℚ)/(250000))) else if n = 3 then (((-247777:ℚ)/(500000)), ((-87791:ℚ)/(1000000))) else if n = 4 then (((-346681:ℚ)/(1000000)), ((237889:ℚ)/(1000000))) else if n = 5 then (((-65599:ℚ)/(500000)), ((2731:ℚ)/(8000))) else if n = 6 then (((40799:ℚ)/(1000000)), ((323769:ℚ)/(1000000))) else if n = 7 then (((152763:ℚ)/(1000000)), ((5079:ℚ)/(20000))) else if n = 8 then (((213909:ℚ)/(1000000)), ((8451:ℚ)/(50000))) else if n = 9 then (((237861:ℚ)/(1000000)), ((87011:ℚ)/(1000000))) else if n = 10 then (((118307:ℚ)/(500000)), ((3923:ℚ)/(250000))) else if n = 11 then (((109677:ℚ)/(500000)), ((-21221:ℚ)/(500000))) else if n = 12 then (((4817:ℚ)/(25000)), ((-10931:ℚ)/(125000))) else if n = 13 then (((161177:ℚ)/(1000000)), ((-30137:ℚ)/(250000))) else if n = 14 then (((25587:ℚ)/(200000)), ((-71691:ℚ)/(500000))) else if n = 15 then (((94983:ℚ)/(1000000)), ((-3153:ℚ)/(20000))) else if n = 16 then (((63593:ℚ)/(1000000)), ((-164939:ℚ)/(1000000))) else if n = 17 then (((34531:ℚ)/(1000000)), ((-166663:ℚ)/(1000000))) else if n = 18 then (((1641:ℚ)/(200000)), ((-164023:ℚ)/(1000000))) else if n = 19 then (((-761:ℚ)/(50000)), ((-79021:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-1379:ℚ)/(5000)), ((-586843:ℚ)/(1000000))) else if n = 3 then (((-20111:ℚ)/(40000)), ((2233:ℚ)/(100000))) else if n = 4 then (((-134163:ℚ)/(500000)), ((323697:ℚ)/(1000000))) else if n = 5 then (((-1029:ℚ)/(62500)), ((365347:ℚ)/(1000000))) else if n = 6 then (((151763:ℚ)/(1000000)), ((72223:ℚ)/(250000))) else if n = 7 then (((47539:ℚ)/(200000)), ((44249:ℚ)/(250000))) else if n = 8 then (((263959:ℚ)/(1000000)), ((2131:ℚ)/(31250))) else if n = 9 then (((126139:ℚ)/(500000)), ((-5613:ℚ)/(250000))) else if n = 10 then (((218937:ℚ)/(1000000)), ((-91097:ℚ)/(1000000))) else if n = 11 then (((7001:ℚ)/(40000)), ((-69433:ℚ)/(500000))) else if n = 12 then (((127677:ℚ)/(1000000)), ((-84367:ℚ)/(500000))) else if n = 13 then (((81267:ℚ)/(1000000)), ((-36827:ℚ)/(200000))) else if n = 14 then (((38311:ℚ)/(1000000)), ((-188303:ℚ)/(1000000))) else if n = 15 then (((117:ℚ)/(1000000)), ((-184053:ℚ)/(1000000))) else if n = 16 then (((-32783:ℚ)/(1000000)), ((-43427:ℚ)/(250000))) else if n = 17 then (((-15083:ℚ)/(250000)), ((-9947:ℚ)/(62500))) else if n = 18 then (((-82753:ℚ)/(1000000)), ((-4433:ℚ)/(31250))) else if n = 19 then (((-100439:ℚ)/(1000000)), ((-15371:ℚ)/(125000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-44281:ℚ)/(125000)), ((-271551:ℚ)/(500000))) else if n = 3 then (((-485821:ℚ)/(1000000)), ((131377:ℚ)/(1000000))) else if n = 4 then (((-42369:ℚ)/(250000)), ((19239:ℚ)/(50000))) else if n = 5 then (((99961:ℚ)/(1000000)), ((351791:ℚ)/(1000000))) else if n = 6 then (((48689:ℚ)/(200000)), ((6791:ℚ)/(31250))) else if n = 7 then (((287077:ℚ)/(1000000)), ((73571:ℚ)/(1000000))) else if n = 8 then (((16813:ℚ)/(62500)), ((-44261:ℚ)/(1000000))) else if n = 9 then (((54689:ℚ)/(250000)), ((-3989:ℚ)/(31250))) else if n = 10 then (((38911:ℚ)/(250000)), ((-35781:ℚ)/(200000))) else if n = 11 then (((45603:ℚ)/(500000)), ((-101979:ℚ)/(500000))) else if n = 12 then (((31783:ℚ)/(1000000)), ((-41839:ℚ)/(200000))) else if n = 13 then (((-3913:ℚ)/(200000)), ((-100159:ℚ)/(500000))) else if n = 14 then (((-61741:ℚ)/(1000000)), ((-181973:ℚ)/(1000000))) else if n = 15 then (((-94783:ℚ)/(1000000)), ((-39443:ℚ)/(250000))) else if n = 16 then (((-59667:ℚ)/(500000)), ((-65209:ℚ)/(500000))) else if n = 17 then (((-8521:ℚ)/(62500)), ((-25473:ℚ)/(250000))) else if n = 18 then (((-146819:ℚ)/(1000000)), ((-7359:ℚ)/(100000))) else if n = 19 then (((-75911:ℚ)/(500000)), ((-11617:ℚ)/(250000))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-425899:ℚ)/(1000000)), ((-24447:ℚ)/(50000))) else if n = 3 then (((-222753:ℚ)/(500000)), ((234107:ℚ)/(1000000))) else if n = 4 then (((-28841:ℚ)/(500000)), ((416473:ℚ)/(1000000))) else if n = 5 then (((103059:ℚ)/(500000)), ((302099:ℚ)/(1000000))) else if n = 6 then (((152099:ℚ)/(500000)), ((118123:ℚ)/(1000000))) else if n = 7 then (((73381:ℚ)/(250000)), ((-40857:ℚ)/(1000000))) else if n = 8 then (((45639:ℚ)/(200000)), ((-149169:ℚ)/(1000000))) else if n = 9 then (((28733:ℚ)/(200000)), ((-208587:ℚ)/(1000000))) else if n = 10 then (((29961:ℚ)/(500000)), ((-114719:ℚ)/(500000))) else if n = 11 then (((-13191:ℚ)/(1000000)), ((-223033:ℚ)/(1000000))) else if n = 12 then (((-71801:ℚ)/(1000000)), ((-99521:ℚ)/(500000))) else if n = 13 then (((-721:ℚ)/(6250)), ((-41233:ℚ)/(250000))) else if n = 14 then (((-144989:ℚ)/(1000000)), ((-63057:ℚ)/(500000))) else if n = 15 then (((-20319:ℚ)/(125000)), ((-8633:ℚ)/(100000))) else if n = 16 then (((-85061:ℚ)/(500000)), ((-48043:ℚ)/(1000000))) else if n = 17 then (((-42431:ℚ)/(250000)), ((-6391:ℚ)/(500000))) else if n = 18 then (((-81587:ℚ)/(500000)), ((1859:ℚ)/(100000))) else if n = 19 then (((-152059:ℚ)/(1000000)), ((22843:ℚ)/(500000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-244689:ℚ)/(500000)), ((-106349:ℚ)/(250000))) else if n = 3 then (((-38377:ℚ)/(100000)), ((16279:ℚ)/(50000))) else if n = 4 then (((58517:ℚ)/(1000000)), ((104089:ℚ)/(250000))) else if n = 5 then (((291103:ℚ)/(1000000)), ((3459:ℚ)/(15625))) else if n = 6 then (((326303:ℚ)/(1000000)), ((3927:ℚ)/(1000000))) else if n = 7 then (((256071:ℚ)/(1000000)), ((-74587:ℚ)/(500000))) else if n = 8 then (((74239:ℚ)/(500000)), ((-45729:ℚ)/(200000))) else if n = 9 then (((20637:ℚ)/(500000)), ((-24989:ℚ)/(100000))) else if n = 10 then (((-24143:ℚ)/(500000)), ((-116083:ℚ)/(500000))) else if n = 11 then (((-28653:ℚ)/(250000)), ((-191787:ℚ)/(1000000))) else if n = 12 then (((-158013:ℚ)/(1000000)), ((-140731:ℚ)/(1000000))) else if n = 13 then (((-181457:ℚ)/(1000000)), ((-43543:ℚ)/(500000))) else if n = 14 then (((-7551:ℚ)/(40000)), ((-35929:ℚ)/(1000000))) else if n = 15 then (((-11487:ℚ)/(62500)), ((9823:ℚ)/(1000000))) else if n = 16 then (((-169927:ℚ)/(1000000)), ((4873:ℚ)/(100000))) else if n = 17 then (((-150059:ℚ)/(1000000)), ((80323:ℚ)/(1000000))) else if n = 18 then (((-15813:ℚ)/(125000)), ((104729:ℚ)/(1000000))) else if n = 19 then (((-101071:ℚ)/(1000000)), ((122449:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-543467:ℚ)/(1000000)), ((-35369:ℚ)/(100000))) else if n = 3 then (((-303581:ℚ)/(1000000)), ((200699:ℚ)/(500000))) else if n = 4 then (((170247:ℚ)/(1000000)), ((384437:ℚ)/(1000000))) else if n = 5 then (((69237:ℚ)/(200000)), ((117913:ℚ)/(1000000))) else if n = 6 then (((38369:ℚ)/(125000)), ((-6923:ℚ)/(62500))) else if n = 7 then (((1127:ℚ)/(6250)), ((-235181:ℚ)/(1000000))) else if n = 8 then (((5431:ℚ)/(125000)), ((-269141:ℚ)/(1000000))) else if n = 9 then (((-68961:ℚ)/(1000000)), ((-243707:ℚ)/(1000000))) else if n = 10 then (((-146433:ℚ)/(1000000)), ((-186521:ℚ)/(1000000))) else if n = 11 then (((-7607:ℚ)/(40000)), ((-117269:ℚ)/(1000000))) else if n = 12 then (((-41199:ℚ)/(200000)), ((-4837:ℚ)/(100000))) else if n = 13 then (((-200841:ℚ)/(1000000)), ((13179:ℚ)/(1000000))) else if n = 14 then (((-181181:ℚ)/(1000000)), ((12807:ℚ)/(200000))) else if n = 15 then (((-19053:ℚ)/(125000)), ((25791:ℚ)/(250000))) else if n = 16 then (((-118807:ℚ)/(1000000)), ((1309:ℚ)/(10000))) else if n = 17 then (((-83489:ℚ)/(1000000)), ((148321:ℚ)/(1000000))) else if n = 18 then (((-12181:ℚ)/(250000)), ((31367:ℚ)/(200000))) else if n = 19 then (((-8017:ℚ)/(500000)), ((78981:ℚ)/(500000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-73391:ℚ)/(125000)), ((-137599:ℚ)/(500000))) else if n = 3 then (((-104397:ℚ)/(500000)), ((91583:ℚ)/(200000))) else if n = 4 then (((268973:ℚ)/(1000000)), ((161577:ℚ)/(500000))) else if n = 5 then (((365707:ℚ)/(1000000)), ((1169:ℚ)/(500000))) else if n = 6 then (((248603:ℚ)/(1000000)), ((-21139:ℚ)/(100000))) else if n = 7 then (((97:ℚ)/(1250)), ((-143007:ℚ)/(500000))) else if n = 8 then (((-6899:ℚ)/(100000)), ((-32969:ℚ)/(125000))) else if n = 9 then (((-166091:ℚ)/(1000000)), ((-95607:ℚ)/(500000))) else if n = 10 then (((-214071:ℚ)/(1000000)), ((-51007:ℚ)/(500000))) else if n = 11 then (((-22283:ℚ)/(100000)), ((-4073:ℚ)/(250000))) else if n = 12 then (((-204137:ℚ)/(1000000)), ((27847:ℚ)/(500000))) else if n = 13 then (((-168521:ℚ)/(1000000)), ((27513:ℚ)/(250000))) else if n = 14 then (((-62137:ℚ)/(500000)), ((146571:ℚ)/(1000000))) else if n = 15 then (((-77427:ℚ)/(1000000)), ((2609:ℚ)/(15625))) else if n = 16 then (((-16041:ℚ)/(500000)), ((173841:ℚ)/(1000000))) else if n = 17 then (((4589:ℚ)/(500000)), ((42489:ℚ)/(250000))) else if n = 18 then (((44889:ℚ)/(1000000)), ((6319:ℚ)/(40000))) else if n = 19 then (((18601:ℚ)/(250000)), ((7013:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-154881:ℚ)/(250000)), ((-7657:ℚ)/(40000))) else if n = 3 then (((-3249:ℚ)/(31250)), ((246207:ℚ)/(500000))) else if n = 4 then (((173577:ℚ)/(500000)), ((237189:ℚ)/(1000000))) else if n = 5 then (((347663:ℚ)/(1000000)), ((-113477:ℚ)/(1000000))) else if n = 6 then (((158669:ℚ)/(1000000)), ((-57031:ℚ)/(200000))) else if n = 7 then (((-18363:ℚ)/(500000)), ((-29407:ℚ)/(100000))) else if n = 8 then (((-84833:ℚ)/(500000)), ((-213397:ℚ)/(1000000))) else if n = 9 then (((-11583:ℚ)/(50000)), ((-51193:ℚ)/(500000))) else if n = 10 then (((-118553:ℚ)/(500000)), ((3749:ℚ)/(1000000))) else if n = 11 then (((-20521:ℚ)/(100000)), ((2209:ℚ)/(25000))) else if n = 12 then (((-152889:ℚ)/(1000000)), ((146283:ℚ)/(1000000))) else if n = 13 then (((-46409:ℚ)/(500000)), ((178593:ℚ)/(1000000))) else if n = 14 then (((-33543:ℚ)/(1000000)), ((94607:ℚ)/(500000))) else if n = 15 then (((19733:ℚ)/(1000000)), ((182993:ℚ)/(1000000))) else if n = 16 then (((32129:ℚ)/(500000)), ((164683:ℚ)/(1000000))) else if n = 17 then (((3093:ℚ)/(31250)), ((69233:ℚ)/(500000))) else if n = 18 then (((61957:ℚ)/(500000)), ((53889:ℚ)/(500000))) else if n = 19 then (((2184:ℚ)/(15625)), ((75307:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-640033:ℚ)/(1000000)), ((-5199:ℚ)/(50000))) else if n = 3 then (((5857:ℚ)/(1000000)), ((100647:ℚ)/(200000))) else if n = 4 then (((398819:ℚ)/(1000000)), ((133107:ℚ)/(1000000))) else if n = 5 then (((293907:ℚ)/(1000000)), ((-43527:ℚ)/(200000))) else if n = 6 then (((759:ℚ)/(15625)), ((-322691:ℚ)/(1000000))) else if n = 7 then (((-3639:ℚ)/(25000)), ((-51629:ℚ)/(200000))) else if n = 8 then (((-241417:ℚ)/(1000000)), ((-63331:ℚ)/(500000))) else if n = 9 then (((-253209:ℚ)/(1000000)), ((2949:ℚ)/(500000))) else if n = 10 then (((-210739:ℚ)/(1000000)), ((10873:ℚ)/(100000))) else if n = 11 then (((-141291:ℚ)/(1000000)), ((173077:ℚ)/(1000000))) else if n = 12 then (((-1293:ℚ)/(20000)), ((201479:ℚ)/(1000000))) else if n = 13 then (((339:ℚ)/(50000)), ((100579:ℚ)/(500000))) else if n = 14 then (((33159:ℚ)/(500000)), ((180357:ℚ)/(1000000))) else if n = 15 then (((27811:ℚ)/(250000)), ((14663:ℚ)/(100000))) else if n = 16 then (((7067:ℚ)/(50000)), ((106171:ℚ)/(1000000))) else if n = 17 then (((31567:ℚ)/(200000)), ((31847:ℚ)/(500000))) else if n = 18 then (((162671:ℚ)/(1000000)), ((22557:ℚ)/(1000000))) else if n = 19 then (((7903:ℚ)/(50000)), ((-3003:ℚ)/(200000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-324131:ℚ)/(500000)), ((-14539:ℚ)/(1000000))) else if n = 3 then (((577:ℚ)/(5000)), ((489859:ℚ)/(1000000))) else if n = 4 then (((420021:ℚ)/(1000000)), ((9429:ℚ)/(500000))) else if n = 5 then (((209961:ℚ)/(1000000)), ((-299437:ℚ)/(1000000))) else if n = 6 then (((-8461:ℚ)/(125000)), ((-31923:ℚ)/(100000))) else if n = 7 then (((-14539:ℚ)/(62500)), ((-183611:ℚ)/(1000000))) else if n = 8 then (((-27201:ℚ)/(100000)), ((-4583:ℚ)/(250000))) else if n = 9 then (((-113321:ℚ)/(500000)), ((56531:ℚ)/(500000))) else if n = 10 then (((-8779:ℚ)/(62500)), ((191057:ℚ)/(1000000))) else if n = 11 then (((-22747:ℚ)/(500000)), ((27343:ℚ)/(125000))) else if n = 12 then (((3923:ℚ)/(100000)), ((25991:ℚ)/(125000))) else if n = 13 then (((13079:ℚ)/(125000)), ((171937:ℚ)/(1000000))) else if n = 14 then (((4629:ℚ)/(31250)), ((122411:ℚ)/(1000000))) else if n = 15 then (((5341:ℚ)/(31250)), ((8537:ℚ)/(125000))) else if n = 16 then (((176063:ℚ)/(1000000)), ((15841:ℚ)/(1000000))) else if n = 17 then (((167357:ℚ)/(1000000)), ((-7747:ℚ)/(250000))) else if n = 18 then (((37141:ℚ)/(250000)), ((-34997:ℚ)/(500000))) else if n = 19 then (((15387:ℚ)/(125000)), ((-100279:ℚ)/(1000000))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-161013:ℚ)/(250000)), ((75181:ℚ)/(1000000))) else if n = 3 then (((109697:ℚ)/(500000)), ((452929:ℚ)/(1000000))) else if n = 4 then (((409141:ℚ)/(1000000)), ((-96831:ℚ)/(1000000))) else if n = 5 then (((1632:ℚ)/(15625)), ((-350481:ℚ)/(1000000))) else if n = 6 then (((-175353:ℚ)/(1000000)), ((-275211:ℚ)/(1000000))) else if n = 7 then (((-284897:ℚ)/(1000000)), ((-5101:ℚ)/(62500))) else if n = 8 then (((-25623:ℚ)/(100000)), ((93123:ℚ)/(1000000))) else if n = 9 then (((-9813:ℚ)/(62500)), ((198741:ℚ)/(1000000))) else if n = 10 then (((-40923:ℚ)/(1000000)), ((29197:ℚ)/(125000))) else if n = 11 then (((60567:ℚ)/(1000000)), ((107529:ℚ)/(500000))) else if n = 12 then (((66809:ℚ)/(500000)), ((16407:ℚ)/(100000))) else if n = 13 then (((175547:ℚ)/(1000000)), ((98453:ℚ)/(1000000))) else if n = 14 then (((9481:ℚ)/(50000)), ((7787:ℚ)/(250000))) else if n = 15 then (((90829:ℚ)/(500000)), ((-29587:ℚ)/(1000000))) else if n = 16 then (((158021:ℚ)/(1000000)), ((-19809:ℚ)/(250000))) else if n = 17 then (((24913:ℚ)/(200000)), ((-115983:ℚ)/(1000000))) else if n = 18 then (((86179:ℚ)/(1000000)), ((-139799:ℚ)/(1000000))) else if n = 19 then (((23331:ℚ)/(500000)), ((-1897:ℚ)/(12500))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125497:ℚ)/(200000)), ((81729:ℚ)/(500000))) else if n = 3 then (((312839:ℚ)/(1000000)), ((19711:ℚ)/(50000))) else if n = 4 then (((36701:ℚ)/(100000)), ((-51281:ℚ)/(250000))) else if n = 5 then (((-5897:ℚ)/(500000)), ((-91381:ℚ)/(250000))) else if n = 6 then (((-260739:ℚ)/(1000000)), ((-196227:ℚ)/(1000000))) else if n = 7 then (((-1841:ℚ)/(6250)), ((16293:ℚ)/(500000))) else if n = 8 then (((-196767:ℚ)/(1000000)), ((94351:ℚ)/(500000))) else if n = 9 then (((-57539:ℚ)/(1000000)), ((49331:ℚ)/(200000))) else if n = 10 then (((8393:ℚ)/(125000)), ((227429:ℚ)/(1000000))) else if n = 11 then (((152963:ℚ)/(1000000)), ((162851:ℚ)/(1000000))) else if n = 12 then (((195677:ℚ)/(1000000)), ((20129:ℚ)/(250000))) else if n = 13 then (((201269:ℚ)/(1000000)), ((-47:ℚ)/(125000))) else if n = 14 then (((89751:ℚ)/(500000)), ((-4287:ℚ)/(62500))) else if n = 15 then (((70203:ℚ)/(500000)), ((-119001:ℚ)/(1000000))) else if n = 16 then (((92621:ℚ)/(1000000)), ((-150567:ℚ)/(1000000))) else if n = 17 then (((10709:ℚ)/(250000)), ((-164723:ℚ)/(1000000))) else if n = 18 then (((-1053:ℚ)/(250000)), ((-82087:ℚ)/(500000))) else if n = 19 then (((-45491:ℚ)/(1000000)), ((-38029:ℚ)/(250000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-299439:ℚ)/(500000)), ((248599:ℚ)/(1000000))) else if n = 3 then (((391241:ℚ)/(1000000)), ((79139:ℚ)/(250000))) else if n = 4 then (((148423:ℚ)/(500000)), ((-297749:ℚ)/(1000000))) else if n = 5 then (((-5073:ℚ)/(40000)), ((-17151:ℚ)/(50000))) else if n = 6 then (((-312999:ℚ)/(1000000)), ((-92313:ℚ)/(1000000))) else if n = 7 then (((-260169:ℚ)/(1000000)), ((70957:ℚ)/(500000))) else if n = 8 then (((-51879:ℚ)/(500000)), ((25211:ℚ)/(100000))) else if n = 9 then (((826:ℚ)/(15625)), ((123849:ℚ)/(500000))) else if n = 10 then (((161221:ℚ)/(1000000)), ((21737:ℚ)/(125000))) else if n = 11 then (((210847:ℚ)/(1000000)), ((73901:ℚ)/(1000000))) else if n = 12 then (((210393:ℚ)/(1000000)), ((-22519:ℚ)/(1000000))) else if n = 13 then (((175177:ℚ)/(1000000)), ((-24777:ℚ)/(250000))) else if n = 14 then (((120527:ℚ)/(1000000)), ((-149663:ℚ)/(1000000))) else if n = 15 then (((14741:ℚ)/(250000)), ((-10897:ℚ)/(62500))) else if n = 16 then (((-537:ℚ)/(1000000)), ((-88387:ℚ)/(500000))) else if n = 17 then (((-52283:ℚ)/(1000000)), ((-161973:ℚ)/(1000000))) else if n = 18 then (((-18647:ℚ)/(200000)), ((-135197:ℚ)/(1000000))) else if n = 19 then (((-1529:ℚ)/(12500)), ((-101227:ℚ)/(1000000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-27939:ℚ)/(50000)), ((32897:ℚ)/(100000))) else if n = 3 then (((45083:ℚ)/(100000)), ((22367:ℚ)/(100000))) else if n = 4 then (((204009:ℚ)/(1000000)), ((-367631:ℚ)/(1000000))) else if n = 5 then (((-228829:ℚ)/(1000000)), ((-285281:ℚ)/(1000000))) else if n = 6 then (((-162747:ℚ)/(500000)), ((23329:ℚ)/(1000000))) else if n = 7 then (((-186867:ℚ)/(1000000)), ((230017:ℚ)/(1000000))) else if n = 8 then (((6939:ℚ)/(1000000)), ((136269:ℚ)/(500000))) else if n = 9 then (((153221:ℚ)/(1000000)), ((201673:ℚ)/(1000000))) else if n = 10 then (((110853:ℚ)/(500000)), ((84131:ℚ)/(1000000))) else if n = 11 then (((221159:ℚ)/(1000000)), ((-15861:ℚ)/(500000))) else if n = 12 then (((43551:ℚ)/(250000)), ((-24021:ℚ)/(200000))) else if n = 13 then (((103987:ℚ)/(1000000)), ((-86163:ℚ)/(500000))) else if n = 14 then (((28747:ℚ)/(1000000)), ((-189999:ℚ)/(1000000))) else if n = 15 then (((-39357:ℚ)/(1000000)), ((-44949:ℚ)/(250000))) else if n = 16 then (((-46767:ℚ)/(500000)), ((-150003:ℚ)/(1000000))) else if n = 17 then (((-6553:ℚ)/(50000)), ((-108593:ℚ)/(1000000))) else if n = 18 then (((-3799:ℚ)/(25000)), ((-12457:ℚ)/(200000))) else if n = 19 then (((-78971:ℚ)/(500000)), ((-4059:ℚ)/(250000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-507961:ℚ)/(1000000)), ((403029:ℚ)/(1000000))) else if n = 3 then (((488741:ℚ)/(1000000)), ((12003:ℚ)/(100000))) else if n = 4 then (((95589:ℚ)/(1000000)), ((-409433:ℚ)/(1000000))) else if n = 5 then (((-4802:ℚ)/(15625)), ((-99119:ℚ)/(500000))) else if n = 6 then (((-74159:ℚ)/(250000)), ((136007:ℚ)/(1000000))) else if n = 7 then (((-42809:ℚ)/(500000)), ((283719:ℚ)/(1000000))) else if n = 8 then (((116453:ℚ)/(1000000)), ((123251:ℚ)/(500000))) else if n = 9 then (((112231:ℚ)/(500000)), ((4693:ℚ)/(40000))) else if n = 10 then (((235997:ℚ)/(1000000)), ((-23163:ℚ)/(1000000))) else if n = 11 then (((181573:ℚ)/(1000000)), ((-32547:ℚ)/(250000))) else if n = 12 then (((47933:ℚ)/(500000)), ((-23579:ℚ)/(125000))) else if n = 13 then (((3013:ℚ)/(500000)), ((-10059:ℚ)/(50000))) else if n = 14 then (((-70857:ℚ)/(1000000)), ((-178621:ℚ)/(1000000))) else if n = 15 then (((-31603:ℚ)/(250000)), ((-5351:ℚ)/(40000))) else if n = 16 then (((-317:ℚ)/(2000)), ((-78277:ℚ)/(1000000))) else if n = 17 then (((-16887:ℚ)/(100000)), ((-5317:ℚ)/(250000))) else if n = 18 then (((-161303:ℚ)/(1000000)), ((7717:ℚ)/(250000))) else if n = 19 then (((-140357:ℚ)/(1000000)), ((2969:ℚ)/(40000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-89479:ℚ)/(200000)), ((93871:ℚ)/(200000))) else if n = 3 then (((31447:ℚ)/(62500)), ((5309:ℚ)/(500000))) else if n = 4 then (((-5033:ℚ)/(250000)), ((-419961:ℚ)/(1000000))) else if n = 5 then (((-177129:ℚ)/(500000)), ((-90831:ℚ)/(1000000))) else if n = 6 then (((-230091:ℚ)/(1000000)), ((115703:ℚ)/(500000))) else if n = 7 then (((7109:ℚ)/(250000)), ((73747:ℚ)/(250000))) else if n = 8 then (((206113:ℚ)/(1000000)), ((89221:ℚ)/(500000))) else if n = 9 then (((253049:ℚ)/(1000000)), ((10683:ℚ)/(1000000))) else if n = 10 then (((201117:ℚ)/(1000000)), ((-12563:ℚ)/(100000))) else if n = 11 then (((5051:ℚ)/(50000)), ((-199281:ℚ)/(1000000))) else if n = 12 then (((-5667:ℚ)/(1000000)), ((-211519:ℚ)/(1000000))) else if n = 13 then (((-46743:ℚ)/(500000)), ((-89121:ℚ)/(500000))) else if n = 14 then (((-18897:ℚ)/(125000)), ((-59313:ℚ)/(500000))) else if n = 15 then (((-44321:ℚ)/(250000)), ((-24731:ℚ)/(500000))) else if n = 16 then (((-35193:ℚ)/(200000)), ((16907:ℚ)/(1000000))) else if n = 17 then (((-76947:ℚ)/(500000)), ((14541:ℚ)/(200000))) else if n = 18 then (((-29557:ℚ)/(250000)), ((11399:ℚ)/(100000))) else if n = 19 then (((-2359:ℚ)/(31250)), ((139681:ℚ)/(1000000))) else (0,0)) n else (0,0)) else (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((394293:ℚ)/(1000000)), ((-376609:ℚ)/(1000000))) else if n = 3 then (((6777:ℚ)/(50000)), ((-178787:ℚ)/(500000))) else if n = 4 then (((13633:ℚ)/(1000000)), ((-296989:ℚ)/(1000000))) else if n = 5 then (((-48489:ℚ)/(1000000)), ((-119857:ℚ)/(500000))) else if n = 6 then (((-81223:ℚ)/(1000000)), ((-38407:ℚ)/(200000))) else if n = 7 then (((-49137:ℚ)/(500000)), ((-153421:ℚ)/(1000000))) else if n = 8 then (((-53237:ℚ)/(500000)), ((-30559:ℚ)/(250000))) else if n = 9 then (((-6843:ℚ)/(62500)), ((-24233:ℚ)/(250000))) else if n = 10 then (((-54699:ℚ)/(500000)), ((-76257:ℚ)/(1000000))) else if n = 11 then (((-53717:ℚ)/(500000)), ((-29619:ℚ)/(500000))) else if n = 12 then (((-26087:ℚ)/(250000)), ((-4513:ℚ)/(100000))) else if n = 13 then (((-100613:ℚ)/(1000000)), ((-33359:ℚ)/(1000000))) else if n = 14 then (((-96529:ℚ)/(1000000)), ((-11741:ℚ)/(500000))) else if n = 15 then (((-1442:ℚ)/(15625)), ((-15153:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(1000000)), ((-4049:ℚ)/(500000))) else if n = 17 then (((-20949:ℚ)/(250000)), ((-2101:ℚ)/(1000000))) else if n = 18 then (((-19919:ℚ)/(250000)), ((1507:ℚ)/(500000))) else if n = 19 then (((-75689:ℚ)/(1000000)), ((7387:ℚ)/(1000000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((84617:ℚ)/(250000)), ((-213741:ℚ)/(500000))) else if n = 3 then (((6793:ℚ)/(125000)), ((-9463:ℚ)/(25000))) else if n = 4 then (((-3409:ℚ)/(50000)), ((-289379:ℚ)/(1000000))) else if n = 5 then (((-60917:ℚ)/(500000)), ((-212063:ℚ)/(1000000))) else if n = 6 then (((-143417:ℚ)/(1000000)), ((-151349:ℚ)/(1000000))) else if n = 7 then (((-74569:ℚ)/(500000)), ((-5233:ℚ)/(50000))) else if n = 8 then (((-73391:ℚ)/(500000)), ((-68801:ℚ)/(1000000))) else if n = 9 then (((-35081:ℚ)/(250000)), ((-41143:ℚ)/(1000000))) else if n = 10 then (((-131891:ℚ)/(1000000)), ((-1231:ℚ)/(62500))) else if n = 11 then (((-122647:ℚ)/(1000000)), ((-597:ℚ)/(200000))) else if n = 12 then (((-56621:ℚ)/(500000)), ((63:ℚ)/(6250))) else if n = 13 then (((-20807:ℚ)/(200000)), ((10157:ℚ)/(500000))) else if n = 14 then (((-4761:ℚ)/(50000)), ((28329:ℚ)/(1000000))) else if n = 15 then (((-21723:ℚ)/(250000)), ((34591:ℚ)/(1000000))) else if n = 16 then (((-19773:ℚ)/(250000)), ((39459:ℚ)/(1000000))) else if n = 17 then (((-17957:ℚ)/(250000)), ((43209:ℚ)/(1000000))) else if n = 18 then (((-16271:ℚ)/(250000)), ((2303:ℚ)/(50000))) else if n = 19 then (((-58837:ℚ)/(1000000)), ((48183:ℚ)/(1000000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((69037:ℚ)/(250000)), ((-470153:ℚ)/(1000000))) else if n = 3 then (((-5893:ℚ)/(200000)), ((-76253:ℚ)/(200000))) else if n = 4 then (((-72393:ℚ)/(500000)), ((-129833:ℚ)/(500000))) else if n = 5 then (((-36533:ℚ)/(200000)), ((-162629:ℚ)/(1000000))) else if n = 6 then (((-18739:ℚ)/(100000)), ((-45717:ℚ)/(500000))) else if n = 7 then (((-177697:ℚ)/(1000000)), ((-20123:ℚ)/(500000))) else if n = 8 then (((-81033:ℚ)/(500000)), ((-909:ℚ)/(250000))) else if n = 9 then (((-9031:ℚ)/(62500)), ((4493:ℚ)/(200000))) else if n = 10 then (((-25381:ℚ)/(200000)), ((40969:ℚ)/(1000000))) else if n = 11 then (((-110189:ℚ)/(1000000)), ((53941:ℚ)/(1000000))) else if n = 12 then (((-94737:ℚ)/(1000000)), ((62851:ℚ)/(1000000))) else if n = 13 then (((-40337:ℚ)/(500000)), ((68757:ℚ)/(1000000))) else if n = 14 then (((-33997:ℚ)/(500000)), ((7243:ℚ)/(100000))) else if n = 15 then (((-3539:ℚ)/(62500)), ((37217:ℚ)/(500000))) else if n = 16 then (((-726:ℚ)/(15625)), ((7519:ℚ)/(100000))) else if n = 17 then (((-1169:ℚ)/(31250)), ((75013:ℚ)/(1000000))) else if n = 18 then (((-14671:ℚ)/(500000)), ((37069:ℚ)/(500000))) else if n = 19 then (((-5541:ℚ)/(250000)), ((72747:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((20853:ℚ)/(100000)), ((-503803:ℚ)/(1000000))) else if n = 3 then (((-111857:ℚ)/(1000000)), ((-365677:ℚ)/(1000000))) else if n = 4 then (((-210333:ℚ)/(1000000)), ((-210119:ℚ)/(1000000))) else if n = 5 then (((-224733:ℚ)/(1000000)), ((-96489:ℚ)/(1000000))) else if n = 6 then (((-41511:ℚ)/(200000)), ((-19903:ℚ)/(1000000))) else if n = 7 then (((-1123:ℚ)/(6250)), ((30187:ℚ)/(1000000))) else if n = 8 then (((-149721:ℚ)/(1000000)), ((62149:ℚ)/(1000000))) else if n = 9 then (((-12121:ℚ)/(100000)), ((20451:ℚ)/(250000))) else if n = 10 then (((-47739:ℚ)/(500000)), ((46549:ℚ)/(500000))) else if n = 11 then (((-7287:ℚ)/(100000)), ((98697:ℚ)/(1000000))) else if n = 12 then (((-53311:ℚ)/(1000000)), ((20083:ℚ)/(200000))) else if n = 13 then (((-7309:ℚ)/(200000)), ((199:ℚ)/(2000))) else if n = 14 then (((-11131:ℚ)/(500000)), ((96817:ℚ)/(1000000))) else if n = 15 then (((-10149:ℚ)/(1000000)), ((92971:ℚ)/(1000000))) else if n = 16 then (((11:ℚ)/(125000)), ((88387:ℚ)/(1000000))) else if n = 17 then (((1741:ℚ)/(200000)), ((83369:ℚ)/(1000000))) else if n = 18 then (((3187:ℚ)/(200000)), ((19531:ℚ)/(250000))) else if n = 19 then (((879:ℚ)/(40000)), ((18201:ℚ)/(250000))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((13691:ℚ)/(100000)), ((-263893:ℚ)/(500000))) else if n = 3 then (((-188871:ℚ)/(1000000)), ((-166253:ℚ)/(500000))) else if n = 4 then (((-129907:ℚ)/(500000)), ((-72261:ℚ)/(500000))) else if n = 5 then (((-60929:ℚ)/(250000)), ((-10219:ℚ)/(500000))) else if n = 6 then (((-201351:ℚ)/(1000000)), ((54157:ℚ)/(1000000))) else if n = 7 then (((-15479:ℚ)/(100000)), ((19221:ℚ)/(200000))) else if n = 8 then (((-111851:ℚ)/(1000000)), ((58669:ℚ)/(500000))) else if n = 9 then (((-18723:ℚ)/(250000)), ((62799:ℚ)/(500000))) else if n = 10 then (((-22079:ℚ)/(500000)), ((12583:ℚ)/(100000))) else if n = 11 then (((-19111:ℚ)/(1000000)), ((24237:ℚ)/(200000))) else if n = 12 then (((1013:ℚ)/(1000000)), ((28421:ℚ)/(250000))) else if n = 13 then (((531:ℚ)/(31250)), ((26157:ℚ)/(250000))) else if n = 14 then (((3691:ℚ)/(125000)), ((94853:ℚ)/(1000000))) else if n = 15 then (((39231:ℚ)/(1000000)), ((2653:ℚ)/(31250))) else if n = 16 then (((46613:ℚ)/(1000000)), ((9387:ℚ)/(125000))) else if n = 17 then (((52097:ℚ)/(1000000)), ((32833:ℚ)/(500000))) else if n = 18 then (((56033:ℚ)/(1000000)), ((56723:ℚ)/(1000000))) else if n = 19 then (((58711:ℚ)/(1000000)), ((9667:ℚ)/(200000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((62663:ℚ)/(1000000)), ((-270821:ℚ)/(500000))) else if n = 3 then (((-256803:ℚ)/(1000000)), ((-141673:ℚ)/(500000))) else if n = 4 then (((-289451:ℚ)/(1000000)), ((-67887:ℚ)/(1000000))) else if n = 5 then (((-47533:ℚ)/(200000)), ((57713:ℚ)/(1000000))) else if n = 6 then (((-84783:ℚ)/(500000)), ((15167:ℚ)/(125000))) else if n = 7 then (((-427:ℚ)/(4000)), ((2953:ℚ)/(20000))) else if n = 8 then (((-858:ℚ)/(15625)), ((152523:ℚ)/(1000000))) else if n = 9 then (((-14343:ℚ)/(1000000)), ((72763:ℚ)/(500000))) else if n = 10 then (((8181:ℚ)/(500000)), ((26469:ℚ)/(200000))) else if n = 11 then (((487:ℚ)/(12500)), ((116331:ℚ)/(1000000))) else if n = 12 then (((13773:ℚ)/(250000)), ((12431:ℚ)/(125000))) else if n = 13 then (((33077:ℚ)/(500000)), ((4141:ℚ)/(50000))) else if n = 14 then (((73281:ℚ)/(1000000)), ((1048:ℚ)/(15625))) else if n = 15 then (((77381:ℚ)/(1000000)), ((52521:ℚ)/(1000000))) else if n = 16 then (((1237:ℚ)/(15625)), ((39299:ℚ)/(1000000))) else if n = 17 then (((19801:ℚ)/(250000)), ((27437:ℚ)/(1000000))) else if n = 18 then (((38961:ℚ)/(500000)), ((16889:ℚ)/(1000000))) else if n = 19 then (((18917:ℚ)/(250000)), ((7583:ℚ)/(1000000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-6393:ℚ)/(500000)), ((-109021:ℚ)/(200000))) else if n = 3 then (((-312387:ℚ)/(1000000)), ((-110281:ℚ)/(500000))) else if n = 4 then (((-296979:ℚ)/(1000000)), ((6967:ℚ)/(500000))) else if n = 5 then (((-207201:ℚ)/(1000000)), ((25987:ℚ)/(200000))) else if n = 6 then (((-116239:ℚ)/(1000000)), ((1731:ℚ)/(10000))) else if n = 7 then (((-8549:ℚ)/(200000)), ((22139:ℚ)/(125000))) else if n = 8 then (((2847:ℚ)/(250000)), ((80853:ℚ)/(500000))) else if n = 9 then (((48931:ℚ)/(1000000)), ((137801:ℚ)/(1000000))) else if n = 10 then (((73473:ℚ)/(1000000)), ((55643:ℚ)/(500000))) else if n = 11 then (((1103:ℚ)/(12500)), ((85231:ℚ)/(1000000))) else if n = 12 then (((95841:ℚ)/(1000000)), ((1223:ℚ)/(20000))) else if n = 13 then (((19657:ℚ)/(200000)), ((9923:ℚ)/(250000))) else if n = 14 then (((1517:ℚ)/(15625)), ((5259:ℚ)/(250000))) else if n = 15 then (((93381:ℚ)/(1000000)), ((5113:ℚ)/(1000000))) else if n = 16 then (((87997:ℚ)/(1000000)), ((-331:ℚ)/(40000))) else if n = 17 then (((81553:ℚ)/(1000000)), ((-19369:ℚ)/(1000000))) else if n = 18 then (((74489:ℚ)/(1000000)), ((-28433:ℚ)/(1000000))) else if n = 19 then (((33567:ℚ)/(500000)), ((-8931:ℚ)/(250000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-8799:ℚ)/(100000)), ((-538109:ℚ)/(1000000))) else if n = 3 then (((-7059:ℚ)/(20000)), ((-36793:ℚ)/(250000))) else if n = 4 then (((-8807:ℚ)/(31250)), ((9469:ℚ)/(100000))) else if n = 5 then (((-77727:ℚ)/(500000)), ((188811:ℚ)/(1000000))) else if n = 6 then (((-3009:ℚ)/(62500)), ((25359:ℚ)/(125000))) else if n = 7 then (((27653:ℚ)/(1000000)), ((90043:ℚ)/(500000))) else if n = 8 then (((37873:ℚ)/(500000)), ((3583:ℚ)/(25000))) else if n = 9 then (((102907:ℚ)/(1000000)), ((103891:ℚ)/(1000000))) else if n = 10 then (((4611:ℚ)/(40000)), ((419:ℚ)/(6250))) else if n = 11 then (((117611:ℚ)/(1000000)), ((34901:ℚ)/(1000000))) else if n = 12 then (((113401:ℚ)/(1000000)), ((8057:ℚ)/(1000000))) else if n = 13 then (((52557:ℚ)/(500000)), ((-6827:ℚ)/(500000))) else if n = 14 then (((9447:ℚ)/(100000)), ((-1229:ℚ)/(40000))) else if n = 15 then (((20663:ℚ)/(250000)), ((-43759:ℚ)/(1000000))) else if n = 16 then (((70453:ℚ)/(1000000)), ((-53369:ℚ)/(1000000))) else if n = 17 then (((58409:ℚ)/(1000000)), ((-1503:ℚ)/(25000))) else if n = 18 then (((46849:ℚ)/(1000000)), ((-12903:ℚ)/(200000))) else if n = 19 then (((35983:ℚ)/(1000000)), ((-16749:ℚ)/(250000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-32301:ℚ)/(200000)), ((-130197:ℚ)/(250000))) else if n = 3 then (((-188271:ℚ)/(500000)), ((-33353:ℚ)/(500000))) else if n = 4 then (((-245143:ℚ)/(1000000)), ((84107:ℚ)/(500000))) else if n = 5 then (((-87739:ℚ)/(1000000)), ((57073:ℚ)/(250000))) else if n = 6 then (((26067:ℚ)/(1000000)), ((20687:ℚ)/(100000))) else if n = 7 then (((18783:ℚ)/(200000)), ((78063:ℚ)/(500000))) else if n = 8 then (((12719:ℚ)/(100000)), ((100501:ℚ)/(1000000))) else if n = 9 then (((8583:ℚ)/(62500)), ((50239:ℚ)/(1000000))) else if n = 10 then (((133059:ℚ)/(1000000)), ((4413:ℚ)/(500000))) else if n = 11 then (((60223:ℚ)/(500000)), ((-23303:ℚ)/(1000000))) else if n = 12 then (((103523:ℚ)/(1000000)), ((-9397:ℚ)/(200000))) else if n = 13 then (((42441:ℚ)/(500000)), ((-12697:ℚ)/(200000))) else if n = 14 then (((66139:ℚ)/(1000000)), ((-74123:ℚ)/(1000000))) else if n = 15 then (((6033:ℚ)/(125000)), ((-16021:ℚ)/(200000))) else if n = 16 then (((6359:ℚ)/(200000)), ((-20617:ℚ)/(250000))) else if n = 17 then (((17007:ℚ)/(1000000)), ((-41039:ℚ)/(500000))) else if n = 18 then (((797:ℚ)/(200000)), ((-4977:ℚ)/(62500))) else if n = 19 then (((-7291:ℚ)/(1000000)), ((-37849:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-115961:ℚ)/(500000)), ((-246737:ℚ)/(500000))) else if n = 3 then (((-382029:ℚ)/(1000000)), ((2121:ℚ)/(125000))) else if n = 4 then (((-94869:ℚ)/(500000)), ((22889:ℚ)/(100000))) else if n = 5 then (((-11011:ℚ)/(1000000)), ((244323:ℚ)/(1000000))) else if n = 6 then (((48483:ℚ)/(500000)), ((92293:ℚ)/(500000))) else if n = 7 then (((146131:ℚ)/(1000000)), ((6801:ℚ)/(62500))) else if n = 8 then (((3139:ℚ)/(20000)), ((10137:ℚ)/(250000))) else if n = 9 then (((145653:ℚ)/(1000000)), ((-12959:ℚ)/(1000000))) else if n = 10 then (((123119:ℚ)/(1000000)), ((-51227:ℚ)/(1000000))) else if n = 11 then (((48053:ℚ)/(500000)), ((-76249:ℚ)/(1000000))) else if n = 12 then (((34299:ℚ)/(500000)), ((-90659:ℚ)/(1000000))) else if n = 13 then (((21399:ℚ)/(500000)), ((-96973:ℚ)/(1000000))) else if n = 14 then (((9903:ℚ)/(500000)), ((-97347:ℚ)/(1000000))) else if n = 15 then (((61:ℚ)/(1000000)), ((-46761:ℚ)/(500000))) else if n = 16 then (((-2049:ℚ)/(125000)), ((-21713:ℚ)/(250000))) else if n = 17 then (((-29711:ℚ)/(1000000)), ((-3919:ℚ)/(50000))) else if n = 18 then (((-1607:ℚ)/(40000)), ((-68871:ℚ)/(1000000))) else if n = 19 then (((-48109:ℚ)/(1000000)), ((-29449:ℚ)/(500000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-297889:ℚ)/(1000000)), ((-114173:ℚ)/(250000))) else if n = 3 then (((-184573:ℚ)/(500000)), ((49913:ℚ)/(500000))) else if n = 4 then (((-749:ℚ)/(6250)), ((272083:ℚ)/(1000000))) else if n = 5 then (((66847:ℚ)/(1000000)), ((235257:ℚ)/(1000000))) else if n = 6 then (((77773:ℚ)/(500000)), ((138851:ℚ)/(1000000))) else if n = 7 then (((176491:ℚ)/(1000000)), ((45231:ℚ)/(1000000))) else if n = 8 then (((9997:ℚ)/(62500)), ((-26317:ℚ)/(1000000))) else if n = 9 then (((1263:ℚ)/(10000)), ((-36847:ℚ)/(500000))) else if n = 10 then (((43763:ℚ)/(500000)), ((-50303:ℚ)/(500000))) else if n = 11 then (((25041:ℚ)/(500000)), ((-13999:ℚ)/(125000))) else if n = 12 then (((683:ℚ)/(40000)), ((-56199:ℚ)/(500000))) else if n = 13 then (((-161:ℚ)/(15625)), ((-13187:ℚ)/(125000))) else if n = 14 then (((-15959:ℚ)/(500000)), ((-3763:ℚ)/(40000))) else if n = 15 then (((-301:ℚ)/(6250)), ((-80169:ℚ)/(1000000))) else if n = 16 then (((-59667:ℚ)/(1000000)), ((-65207:ℚ)/(1000000))) else if n = 17 then (((-33571:ℚ)/(500000)), ((-50181:ℚ)/(1000000))) else if n = 18 then (((-891:ℚ)/(12500)), ((-35729:ℚ)/(1000000))) else if n = 19 then (((-909:ℚ)/(12500)), ((-1391:ℚ)/(62500))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-17907:ℚ)/(50000)), ((-411147:ℚ)/(1000000))) else if n = 3 then (((-338513:ℚ)/(1000000)), ((44471:ℚ)/(250000))) else if n = 4 then (((-40789:ℚ)/(1000000)), ((147247:ℚ)/(500000))) else if n = 5 then (((137839:ℚ)/(1000000)), ((101013:ℚ)/(500000))) else if n = 6 then (((48591:ℚ)/(250000)), ((3019:ℚ)/(40000))) else if n = 7 then (((90227:ℚ)/(500000)), ((-12559:ℚ)/(500000))) else if n = 8 then (((27137:ℚ)/(200000)), ((-17739:ℚ)/(200000))) else if n = 9 then (((82947:ℚ)/(1000000)), ((-4817:ℚ)/(40000))) else if n = 10 then (((33697:ℚ)/(1000000)), ((-129023:ℚ)/(1000000))) else if n = 11 then (((-3621:ℚ)/(500000)), ((-122467:ℚ)/(1000000))) else if n = 12 then (((-1929:ℚ)/(50000)), ((-53471:ℚ)/(500000))) else if n = 13 then (((-30377:ℚ)/(500000)), ((-4343:ℚ)/(50000))) else if n = 14 then (((-14991:ℚ)/(200000)), ((-32599:ℚ)/(500000))) else if n = 15 then (((-20649:ℚ)/(250000)), ((-10967:ℚ)/(250000))) else if n = 16 then (((-4253:ℚ)/(50000)), ((-1201:ℚ)/(50000))) else if n = 17 then (((-41793:ℚ)/(500000)), ((-6297:ℚ)/(1000000))) else if n = 18 then (((-79221:ℚ)/(1000000)), ((141:ℚ)/(15625))) else if n = 19 then (((-72833:ℚ)/(1000000)), ((5471:ℚ)/(250000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-411519:ℚ)/(1000000)), ((-357713:ℚ)/(1000000))) else if n = 3 then (((-291603:ℚ)/(1000000)), ((247389:ℚ)/(1000000))) else if n = 4 then (((41377:ℚ)/(1000000)), ((294411:ℚ)/(1000000))) else if n = 5 then (((12167:ℚ)/(62500)), ((148043:ℚ)/(1000000))) else if n = 6 then (((26061:ℚ)/(125000)), ((251:ℚ)/(100000))) else if n = 7 then (((39357:ℚ)/(250000)), ((-9171:ℚ)/(100000))) else if n = 8 then (((17657:ℚ)/(200000)), ((-8497:ℚ)/(62500))) else if n = 9 then (((2979:ℚ)/(125000)), ((-9017:ℚ)/(62500))) else if n = 10 then (((-27153:ℚ)/(1000000)), ((-65279:ℚ)/(500000))) else if n = 11 then (((-15733:ℚ)/(250000)), ((-10531:ℚ)/(100000))) else if n = 12 then (((-849:ℚ)/(10000)), ((-75611:ℚ)/(1000000))) else if n = 13 then (((-23891:ℚ)/(250000)), ((-45863:ℚ)/(1000000))) else if n = 14 then (((-12199:ℚ)/(125000)), ((-743:ℚ)/(40000))) else if n = 15 then (((-9339:ℚ)/(100000)), ((4989:ℚ)/(1000000))) else if n = 16 then (((-42481:ℚ)/(500000)), ((12183:ℚ)/(500000))) else if n = 17 then (((-73903:ℚ)/(1000000)), ((9889:ℚ)/(250000))) else if n = 18 then (((-61419:ℚ)/(1000000)), ((10169:ℚ)/(200000))) else if n = 19 then (((-4841:ℚ)/(100000)), ((58651:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-228501:ℚ)/(500000)), ((-37177:ℚ)/(125000))) else if n = 3 then (((-14417:ℚ)/(62500)), ((152499:ℚ)/(500000))) else if n = 4 then (((120383:ℚ)/(1000000)), ((271841:ℚ)/(1000000))) else if n = 5 then (((57877:ℚ)/(250000)), ((78853:ℚ)/(1000000))) else if n = 6 then (((49031:ℚ)/(250000)), ((-70773:ℚ)/(1000000))) else if n = 7 then (((110857:ℚ)/(1000000)), ((-72293:ℚ)/(500000))) else if n = 8 then (((12917:ℚ)/(500000)), ((-160031:ℚ)/(1000000))) else if n = 9 then (((-39811:ℚ)/(1000000)), ((-4397:ℚ)/(31250))) else if n = 10 then (((-41173:ℚ)/(500000)), ((-10489:ℚ)/(100000))) else if n = 11 then (((-13053:ℚ)/(125000)), ((-64393:ℚ)/(1000000))) else if n = 12 then (((-110679:ℚ)/(1000000)), ((-12993:ℚ)/(500000))) else if n = 13 then (((-26443:ℚ)/(250000)), ((6941:ℚ)/(1000000))) else if n = 14 then (((-46833:ℚ)/(500000)), ((2069:ℚ)/(62500))) else if n = 15 then (((-77453:ℚ)/(1000000)), ((52419:ℚ)/(1000000))) else if n = 16 then (((-29701:ℚ)/(500000)), ((1309:ℚ)/(20000))) else if n = 17 then (((-41119:ℚ)/(1000000)), ((18261:ℚ)/(250000))) else if n = 18 then (((-11829:ℚ)/(500000)), ((76143:ℚ)/(1000000))) else if n = 19 then (((-7679:ℚ)/(1000000)), ((3783:ℚ)/(50000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-493717:ℚ)/(1000000)), ((-57853:ℚ)/(250000))) else if n = 3 then (((-3173:ℚ)/(20000)), ((173971:ℚ)/(500000))) else if n = 4 then (((190193:ℚ)/(1000000)), ((228507:ℚ)/(1000000))) else if n = 5 then (((244563:ℚ)/(1000000)), ((1563:ℚ)/(1000000))) else if n = 6 then (((158843:ℚ)/(1000000)), ((-27013:ℚ)/(200000))) else if n = 7 then (((23853:ℚ)/(500000)), ((-175837:ℚ)/(1000000))) else if n = 8 then (((-20511:ℚ)/(500000)), ((-156827:ℚ)/(1000000))) else if n = 9 then (((-9589:ℚ)/(100000)), ((-110399:ℚ)/(1000000))) else if n = 10 then (((-60191:ℚ)/(500000)), ((-7171:ℚ)/(125000))) else if n = 11 then (((-30589:ℚ)/(250000)), ((-8947:ℚ)/(1000000))) else if n = 12 then (((-1371:ℚ)/(12500)), ((14963:ℚ)/(500000))) else if n = 13 then (((-88751:ℚ)/(1000000)), ((28979:ℚ)/(500000))) else if n = 14 then (((-64247:ℚ)/(1000000)), ((75773:ℚ)/(1000000))) else if n = 15 then (((-19673:ℚ)/(500000)), ((16969:ℚ)/(200000))) else if n = 16 then (((-401:ℚ)/(25000)), ((86919:ℚ)/(1000000))) else if n = 17 then (((4517:ℚ)/(1000000)), ((837:ℚ)/(10000))) else if n = 18 then (((21791:ℚ)/(1000000)), ((38349:ℚ)/(500000))) else if n = 19 then (((17819:ℚ)/(500000)), ((3359:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-520959:ℚ)/(1000000)), ((-20121:ℚ)/(125000))) else if n = 3 then (((-78999:ℚ)/(1000000)), ((74831:ℚ)/(200000))) else if n = 4 then (((61369:ℚ)/(250000)), ((4193:ℚ)/(25000))) else if n = 5 then (((14531:ℚ)/(62500)), ((-75887:ℚ)/(1000000))) else if n = 6 then (((101381:ℚ)/(1000000)), ((-182197:ℚ)/(1000000))) else if n = 7 then (((-1129:ℚ)/(50000)), ((-180789:ℚ)/(1000000))) else if n = 8 then (((-25221:ℚ)/(250000)), ((-63443:ℚ)/(500000))) else if n = 9 then (((-33437:ℚ)/(250000)), ((-11823:ℚ)/(200000))) else if n = 10 then (((-16667:ℚ)/(125000)), ((2107:ℚ)/(1000000))) else if n = 11 then (((-56341:ℚ)/(500000)), ((24259:ℚ)/(500000))) else if n = 12 then (((-2567:ℚ)/(31250)), ((39299:ℚ)/(500000))) else if n = 13 then (((-48883:ℚ)/(1000000)), ((18811:ℚ)/(200000))) else if n = 14 then (((-8671:ℚ)/(500000)), ((48909:ℚ)/(500000))) else if n = 15 then (((1253:ℚ)/(125000)), ((18597:ℚ)/(200000))) else if n = 16 then (((32129:ℚ)/(1000000)), ((4117:ℚ)/(50000))) else if n = 17 then (((48741:ℚ)/(1000000)), ((68193:ℚ)/(1000000))) else if n = 18 then (((60159:ℚ)/(1000000)), ((6541:ℚ)/(125000))) else if n = 19 then (((66949:ℚ)/(1000000)), ((36069:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-107641:ℚ)/(200000)), ((-17487:ℚ)/(200000))) else if n = 3 then (((89:ℚ)/(20000)), ((382377:ℚ)/(1000000))) else if n = 4 then (((282009:ℚ)/(1000000)), ((47061:ℚ)/(500000))) else if n = 5 then (((196547:ℚ)/(1000000)), ((-72771:ℚ)/(500000))) else if n = 6 then (((15519:ℚ)/(500000)), ((-206181:ℚ)/(1000000))) else if n = 7 then (((-89489:ℚ)/(1000000)), ((-79351:ℚ)/(500000))) else if n = 8 then (((-143547:ℚ)/(1000000)), ((-75313:ℚ)/(1000000))) else if n = 9 then (((-14619:ℚ)/(100000)), ((3403:ℚ)/(1000000))) else if n = 10 then (((-11851:ℚ)/(100000)), ((61143:ℚ)/(1000000))) else if n = 11 then (((-4849:ℚ)/(62500)), ((23759:ℚ)/(250000))) else if n = 12 then (((-17367:ℚ)/(500000)), ((108253:ℚ)/(1000000))) else if n = 13 then (((3569:ℚ)/(1000000)), ((105939:ℚ)/(1000000))) else if n = 14 then (((34283:ℚ)/(1000000)), ((2331:ℚ)/(25000))) else if n = 15 then (((14131:ℚ)/(250000)), ((74509:ℚ)/(1000000))) else if n = 16 then (((70669:ℚ)/(1000000)), ((13271:ℚ)/(250000))) else if n = 17 then (((77729:ℚ)/(1000000)), ((3137:ℚ)/(100000))) else if n = 18 then (((1234:ℚ)/(15625)), ((10953:ℚ)/(1000000))) else if n = 19 then (((37853:ℚ)/(500000)), ((-7193:ℚ)/(1000000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-136281:ℚ)/(250000)), ((-191:ℚ)/(15625))) else if n = 3 then (((17537:ℚ)/(200000)), ((372213:ℚ)/(1000000))) else if n = 4 then (((297001:ℚ)/(1000000)), ((2667:ℚ)/(200000))) else if n = 5 then (((17551:ℚ)/(125000)), ((-200247:ℚ)/(1000000))) else if n = 6 then (((-2703:ℚ)/(62500)), ((-20397:ℚ)/(100000))) else if n = 7 then (((-71507:ℚ)/(500000)), ((-1411:ℚ)/(12500))) else if n = 8 then (((-80869:ℚ)/(500000)), ((-109:ℚ)/(10000))) else if n = 9 then (((-130853:ℚ)/(1000000)), ((32637:ℚ)/(500000))) else if n = 10 then (((-4937:ℚ)/(62500)), ((1343:ℚ)/(12500))) else if n = 11 then (((-12491:ℚ)/(500000)), ((7507:ℚ)/(62500))) else if n = 12 then (((527:ℚ)/(25000)), ((111717:ℚ)/(1000000))) else if n = 13 then (((27551:ℚ)/(500000)), ((1811:ℚ)/(20000))) else if n = 14 then (((76577:ℚ)/(1000000)), ((15821:ℚ)/(250000))) else if n = 15 then (((21711:ℚ)/(250000)), ((17353:ℚ)/(500000))) else if n = 16 then (((8803:ℚ)/(100000)), ((99:ℚ)/(12500))) else if n = 17 then (((4121:ℚ)/(50000)), ((-7629:ℚ)/(500000))) else if n = 18 then (((1127:ℚ)/(15625)), ((-33981:ℚ)/(1000000))) else if n = 19 then (((29479:ℚ)/(500000)), ((-1501:ℚ)/(31250))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-33849:ℚ)/(62500)), ((63221:ℚ)/(1000000))) else if n = 3 then (((166703:ℚ)/(1000000)), ((43019:ℚ)/(125000))) else if n = 4 then (((72327:ℚ)/(250000)), ((-6847:ℚ)/(100000))) else if n = 5 then (((34923:ℚ)/(500000)), ((-117191:ℚ)/(500000))) else if n = 6 then (((-2801:ℚ)/(25000)), ((-35169:ℚ)/(200000))) else if n = 7 then (((-3503:ℚ)/(20000)), ((-2007:ℚ)/(40000))) else if n = 8 then (((-30471:ℚ)/(200000)), ((55371:ℚ)/(1000000))) else if n = 9 then (((-90651:ℚ)/(1000000)), ((114741:ℚ)/(1000000))) else if n = 10 then (((-2877:ℚ)/(125000)), ((16419:ℚ)/(125000))) else if n = 11 then (((4157:ℚ)/(125000)), ((14761:ℚ)/(125000))) else if n = 12 then (((71793:ℚ)/(1000000)), ((88151:ℚ)/(1000000))) else if n = 13 then (((92449:ℚ)/(1000000)), ((51851:ℚ)/(1000000))) else if n = 14 then (((24507:ℚ)/(250000)), ((2013:ℚ)/(125000))) else if n = 15 then (((46153:ℚ)/(500000)), ((-15031:ℚ)/(1000000))) else if n = 16 then (((79009:ℚ)/(1000000)), ((-19809:ℚ)/(500000))) else if n = 17 then (((61347:ℚ)/(1000000)), ((-57117:ℚ)/(1000000))) else if n = 18 then (((523:ℚ)/(12500)), ((-2121:ℚ)/(31250))) else if n = 19 then (((5587:ℚ)/(250000)), ((-72689:ℚ)/(1000000))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-131913:ℚ)/(250000)), ((137453:ℚ)/(1000000))) else if n = 3 then (((47541:ℚ)/(200000)), ((299543:ℚ)/(1000000))) else if n = 4 then (((259517:ℚ)/(1000000)), ((-29009:ℚ)/(200000))) else if n = 5 then (((-789:ℚ)/(100000)), ((-244441:ℚ)/(1000000))) else if n = 6 then (((-83299:ℚ)/(500000)), ((-125379:ℚ)/(1000000))) else if n = 7 then (((-181091:ℚ)/(1000000)), ((10017:ℚ)/(500000))) else if n = 8 then (((-58499:ℚ)/(500000)), ((56101:ℚ)/(500000))) else if n = 9 then (((-33223:ℚ)/(1000000)), ((28481:ℚ)/(200000))) else if n = 10 then (((9439:ℚ)/(250000)), ((15987:ℚ)/(125000))) else if n = 11 then (((8399:ℚ)/(100000)), ((89421:ℚ)/(1000000))) else if n = 12 then (((21027:ℚ)/(200000)), ((43257:ℚ)/(1000000))) else if n = 13 then (((26499:ℚ)/(250000)), ((-49:ℚ)/(250000))) else if n = 14 then (((46399:ℚ)/(500000)), ((-35459:ℚ)/(1000000))) else if n = 15 then (((35673:ℚ)/(500000)), ((-12093:ℚ)/(200000))) else if n = 16 then (((46309:ℚ)/(1000000)), ((-75283:ℚ)/(1000000))) else if n = 17 then (((10549:ℚ)/(500000)), ((-40561:ℚ)/(500000))) else if n = 18 then (((-409:ℚ)/(200000)), ((-39853:ℚ)/(500000))) else if n = 19 then (((-21791:ℚ)/(1000000)), ((-72859:ℚ)/(1000000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125899:ℚ)/(250000)), ((26131:ℚ)/(125000))) else if n = 3 then (((148639:ℚ)/(500000)), ((240531:ℚ)/(1000000))) else if n = 4 then (((13119:ℚ)/(62500)), ((-210541:ℚ)/(1000000))) else if n = 5 then (((-5301:ℚ)/(62500)), ((-229391:ℚ)/(1000000))) else if n = 6 then (((-19999:ℚ)/(100000)), ((-7373:ℚ)/(125000))) else if n = 7 then (((-39987:ℚ)/(250000)), ((87247:ℚ)/(1000000))) else if n = 8 then (((-12339:ℚ)/(200000)), ((29981:ℚ)/(200000))) else if n = 9 then (((30517:ℚ)/(1000000)), ((143009:ℚ)/(1000000))) else if n = 10 then (((90661:ℚ)/(1000000)), ((1528:ℚ)/(15625))) else if n = 11 then (((57887:ℚ)/(500000)), ((40579:ℚ)/(1000000))) else if n = 12 then (((1413:ℚ)/(12500)), ((-6051:ℚ)/(500000))) else if n = 13 then (((2883:ℚ)/(31250)), ((-1631:ℚ)/(31250))) else if n = 14 then (((6231:ℚ)/(100000)), ((-77371:ℚ)/(1000000))) else if n = 15 then (((7491:ℚ)/(250000)), ((-5537:ℚ)/(62500))) else if n = 16 then (((-27:ℚ)/(100000)), ((-44193:ℚ)/(500000))) else if n = 17 then (((-12873:ℚ)/(500000)), ((-79769:ℚ)/(1000000))) else if n = 18 then (((-22633:ℚ)/(500000)), ((-32819:ℚ)/(500000))) else if n = 19 then (((-5859:ℚ)/(100000)), ((-12121:ℚ)/(250000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-234939:ℚ)/(500000)), ((34579:ℚ)/(125000))) else if n = 3 then (((85639:ℚ)/(250000)), ((169953:ℚ)/(1000000))) else if n = 4 then (((72129:ℚ)/(500000)), ((-64989:ℚ)/(250000))) else if n = 5 then (((-15303:ℚ)/(100000)), ((-95389:ℚ)/(500000))) else if n = 6 then (((-103987:ℚ)/(500000)), ((2981:ℚ)/(200000))) else if n = 7 then (((-114883:ℚ)/(1000000)), ((141411:ℚ)/(1000000))) else if n = 8 then (((2063:ℚ)/(500000)), ((162051:ℚ)/(1000000))) else if n = 9 then (((44229:ℚ)/(500000)), ((58219:ℚ)/(500000))) else if n = 10 then (((31169:ℚ)/(250000)), ((47313:ℚ)/(1000000))) else if n = 11 then (((30359:ℚ)/(250000)), ((-8709:ℚ)/(500000))) else if n = 12 then (((18719:ℚ)/(200000)), ((-64533:ℚ)/(1000000))) else if n = 13 then (((10953:ℚ)/(200000)), ((-1418:ℚ)/(15625))) else if n = 14 then (((7431:ℚ)/(500000)), ((-6139:ℚ)/(62500))) else if n = 15 then (((-4999:ℚ)/(250000)), ((-571:ℚ)/(6250))) else if n = 16 then (((-2923:ℚ)/(62500)), ((-3:ℚ)/(40))) else if n = 17 then (((-64543:ℚ)/(1000000)), ((-26741:ℚ)/(500000))) else if n = 18 then (((-73777:ℚ)/(1000000)), ((-30239:ℚ)/(1000000))) else if n = 19 then (((-75651:ℚ)/(1000000)), ((-311:ℚ)/(40000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-53393:ℚ)/(125000)), ((84727:ℚ)/(250000))) else if n = 3 then (((185681:ℚ)/(500000)), ((91203:ℚ)/(1000000))) else if n = 4 then (((67593:ℚ)/(1000000)), ((-57903:ℚ)/(200000))) else if n = 5 then (((-8221:ℚ)/(40000)), ((-16571:ℚ)/(125000))) else if n = 6 then (((-37907:ℚ)/(200000)), ((86901:ℚ)/(1000000))) else if n = 7 then (((-52637:ℚ)/(1000000)), ((87213:ℚ)/(500000))) else if n = 8 then (((69243:ℚ)/(1000000)), ((14657:ℚ)/(100000))) else if n = 9 then (((12959:ℚ)/(100000)), ((67741:ℚ)/(1000000))) else if n = 10 then (((132713:ℚ)/(1000000)), ((-407:ℚ)/(31250))) else if n = 11 then (((99699:ℚ)/(1000000)), ((-14297:ℚ)/(200000))) else if n = 12 then (((3219:ℚ)/(62500)), ((-2027:ℚ)/(20000))) else if n = 13 then (((397:ℚ)/(125000)), ((-105949:ℚ)/(1000000))) else if n = 14 then (((-36631:ℚ)/(1000000)), ((-46171:ℚ)/(500000))) else if n = 15 then (((-8029:ℚ)/(125000)), ((-67977:ℚ)/(1000000))) else if n = 16 then (((-79251:ℚ)/(1000000)), ((-39137:ℚ)/(1000000))) else if n = 17 then (((-16633:ℚ)/(200000)), ((-10477:ℚ)/(1000000))) else if n = 18 then (((-78313:ℚ)/(1000000)), ((7493:ℚ)/(500000))) else if n = 19 then (((-67227:ℚ)/(1000000)), ((35553:ℚ)/(1000000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-188107:ℚ)/(500000)), ((394681:ℚ)/(1000000))) else if n = 3 then (((47789:ℚ)/(125000)), ((2017:ℚ)/(250000))) else if n = 4 then (((-2847:ℚ)/(200000)), ((-928:ℚ)/(3125))) else if n = 5 then (((-236909:ℚ)/(1000000)), ((-3037:ℚ)/(50000))) else if n = 6 then (((-147017:ℚ)/(1000000)), ((9241:ℚ)/(62500))) else if n = 7 then (((17481:ℚ)/(1000000)), ((90677:ℚ)/(500000))) else if n = 8 then (((24511:ℚ)/(200000)), ((106101:ℚ)/(1000000))) else if n = 9 then (((9131:ℚ)/(62500)), ((1543:ℚ)/(250000))) else if n = 10 then (((113099:ℚ)/(1000000)), ((-70647:ℚ)/(1000000))) else if n = 11 then (((13867:ℚ)/(250000)), ((-109423:ℚ)/(1000000))) else if n = 12 then (((-381:ℚ)/(125000)), ((-56823:ℚ)/(500000))) else if n = 13 then (((-49231:ℚ)/(1000000)), ((-93871:ℚ)/(1000000))) else if n = 14 then (((-39077:ℚ)/(500000)), ((-61327:ℚ)/(1000000))) else if n = 15 then (((-90083:ℚ)/(1000000)), ((-1571:ℚ)/(62500))) else if n = 16 then (((-87983:ℚ)/(1000000)), ((1691:ℚ)/(200000))) else if n = 17 then (((-4737:ℚ)/(62500)), ((35803:ℚ)/(1000000))) else if n = 18 then (((-287:ℚ)/(5000)), ((27671:ℚ)/(500000))) else if n = 19 then (((-9039:ℚ)/(250000)), ((8363:ℚ)/(125000))) else (0,0)) n else (0,0));
  ∀ (i : Fin 2) (k : Fin 24) (j : Fin 5),
    (if j.val = 0 then 23 else if j.val = 1 then 16 else 12) ≥ k.val →
    checkCase (qOf j.val) (wOf j.val) (BtabAll i.val k.val) (sigOf i.val) (tOf k.val) (tbOf j.val) (csigOf i.val) (sumUOf j.val) = true := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sum4 Rcoef Tcoef Acoef hrhs checkCase qOf wOf sigOf tOf tbOf csigOf sumUOf BtabAll i k j hk; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp at hk; all_goals decide +kernel
open Complex
private lemma LFunction_sub_Tactual_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : ‖DirichletCharacter.LFunction χ s - ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ)))))‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hEM := LFunction_EM2_bound χ hs h1 3; have hqpos : 0 < q := NeZero.pos q; have heq : (q:ℂ)^(-s) * (∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
        (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
        s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
      = ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have hsingle := EM2_single_eq q hqpos a ha1 s h1; have hsingle' : (q:ℂ)^(-s) * (
        ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)))
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(1-s)/(s-1)
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s)/2
          + s * (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s-1)/12)
        = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s)))
          + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
      simpa using hsingle
    calc (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
        = χ a * ((q:ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12)) := by ring
      _ = χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by rw [hsingle']
  rw [heq] at hEM; exact hEM
private theorem LFunction_ne_zero_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3 ∨ q = 4 ∨ q = 5) {s : ℂ} (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im) (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) : DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero; have hqpos : 0 < q := NeZero.pos q; have hq_ne1 : q ≠ 1 := by rcases hq with rfl|rfl|rfl <;> decide
  have hχne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hq_ne1; let qOf := fun j : ℕ => if j = 0 then 3 else if j = 1 then 4 else 5; let wOf : ℕ → ℕ → ℚ × ℚ := fun j a => if j = 0 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else (0,0)) else if j = 1 then (if a = 1 then (1,0) else if a = 3 then (-1,0) else (0,0)) else if j = 2 then (if a = 1 then (1,0) else if a = 2 then (-1,0) else if a = 3 then (-1,0) else if a = 4 then (1,0) else (0,0)) else if j = 3 then (if a = 1 then (1,0) else if a = 2 then (0,1) else if a = 3 then (0,-1) else if a = 4 then (-1,0) else (0,0)) else (if a = 1 then (1,0) else if a = 2 then (0,-1) else if a = 3 then (0,1) else if a = 4 then (-1,0) else (0,0)); have hrow : ∃ j : Fin 5, qOf j.val = q ∧ ∀ a ∈ Finset.Icc 1 q,
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a := character_row_rat χ hχne hq
  obtain ⟨j, hqj, hχw⟩ := hrow; subst q; have hq3 : 3 ≤ qOf j.val := by fin_cases j <;> simp [qOf]
  have hq5 : qOf j.val ≤ 5 := by fin_cases j <;> simp [qOf]
  have hsimTb : s.im ≤ ((if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ) : ℚ) : ℝ) := by refine hsimT.trans ?_; simpa [qOf] using height_le_tbOf j
  have htb57 : ((if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ) : ℚ) : ℝ) ≤ 57/10 := tbOf_le j; have hsim57 : s.im ≤ 57/10 := hsimTb.trans htb57; set i : Fin 2 := if s.re ≤ 3/4 then ⟨0, by decide⟩ else ⟨1, by decide⟩ with hi_def; set x : ℝ := s.im - 1 with hx_def; have hx0 : 0 < x := by rw [hx_def]; linarith
  have hxbound : x ≤ ((if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ) : ℚ) : ℝ) - 1 := by rw [hx_def]; linarith [hsimTb]
  have hkmax : ⌊5*x⌋₊ ≤ (if j.val = 0 then 23 else if j.val = 1 then 16 else 12) := maxk_bound_j j x hx0 hxbound; set k : ℕ := ⌊5*x⌋₊ with hk_def; have hkmax' : k ≤ (if j.val = 0 then 23 else if j.val = 1 then 16 else 12) := hkmax; have hklt : k < 24 := by have := hkmax'; split_ifs at this <;> omega
  set kf : Fin 24 := ⟨k, hklt⟩ with hkf_def; have hi_re : (i.val = 0 ∧ s.re ≤ 3/4) ∨ (i.val = 1 ∧ 3/4 < s.re) := by
    by_cases h : s.re ≤ 3/4
    · left; constructor
      · rw [hi_def]; simp [h]
      · exact h
    · right; constructor
      · rw [hi_def]; simp [h]
      · exact lt_of_not_ge h
  have hσ0 : (1/2:ℚ) ≤ (if i.val = 0 then (5/8:ℚ) else (7/8:ℚ)) := by rcases hi_re with ⟨hiv,hle⟩ | ⟨hiv,hgt⟩ <;> rw [hiv] <;> norm_num
  have hσ1 : (if i.val = 0 then (5/8:ℚ) else (7/8:ℚ)) ≤ 7/8 := by rcases hi_re with ⟨hiv,hle⟩ | ⟨hiv,hgt⟩ <;> rw [hiv] <;> norm_num
  have hσc0 : (((if i.val = 0 then (5/8:ℚ) else (7/8:ℚ) : ℚ) : ℝ)) - 1/8 ≤ s.re := by
    rcases hi_re with ⟨hiv,hle⟩ | ⟨hiv,hgt⟩
    · rw [hiv]; norm_num; linarith [hsre0]
    · rw [hiv]; norm_num; linarith
  have hσc1 : s.re ≤ (((if i.val = 0 then (5/8:ℚ) else (7/8:ℚ) : ℚ) : ℝ)) + 1/8 := by
    rcases hi_re with ⟨hiv,hle⟩ | ⟨hiv,hgt⟩
    · rw [hiv]; norm_num; linarith
    · rw [hiv]; norm_num; linarith [hsre1]
  have ht1 : (11/10:ℚ) ≤ ((11/10:ℚ) + (kf.val:ℚ)/5) := by
    have hk0 : (0:ℚ) ≤ (kf.val:ℚ) := by positivity
    linarith
  have ht6 : ((11/10:ℚ) + (kf.val:ℚ)/5) ≤ 57/10 := by
    have hk23 : (kf.val:ℚ) ≤ 23 := by exact_mod_cast (by have := kf.isLt; omega)
    linarith
  have hkfval : kf.val = k := rfl; have hk_le : (kf.val : ℝ) ≤ 5*x := by rw [hkfval, hk_def]; exact Nat.floor_le (by positivity)
  have hk_lt : 5*x < (kf.val : ℝ) + 1 := by rw [hkfval, hk_def]; exact Nat.lt_floor_add_one (5*x)
  have htc0 : (((11/10:ℚ) + (kf.val:ℚ)/5 : ℚ) : ℝ) - 1/10 ≤ s.im := by rw [hx_def] at hk_le; push_cast at hk_le ⊢; linarith
  have htc1 : s.im ≤ (((11/10:ℚ) + (kf.val:ℚ)/5 : ℚ) : ℝ) + 1/10 := by rw [hx_def] at hk_lt; push_cast at hk_lt ⊢; linarith
  have hcell : ‖s - ((((if i.val = 0 then (5/8:ℚ) else (7/8:ℚ) : ℚ) : ℂ)) + ((((11/10:ℚ) + (kf.val:ℚ)/5 : ℚ) : ℂ)) * Complex.I)‖ ≤ 161/1000 :=
    norm_cell_le s (if i.val = 0 then (5/8:ℚ) else (7/8:ℚ)) ((11/10:ℚ) + (kf.val:ℚ)/5) hσc0 hσc1 htc0 htc1
  have hCσ : 1/(s.re + 1) ≤ (((if i.val = 0 then (2/3:ℚ) else (4/7:ℚ) : ℚ) : ℝ)) := by
    rcases hi_re with ⟨hiv,hle⟩ | ⟨hiv,hgt⟩
    · rw [hiv]
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith [hsre0]
    · rw [hiv]
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith
  have hsumU0q : (0:ℚ) ≤ (if j.val ≤ 1 then (3/50:ℚ) else (29/500:ℚ)) := by fin_cases j <;> norm_num
  have hsumU0 : 0 ≤ (((if j.val ≤ 1 then (3/50:ℚ) else (29/500:ℚ) : ℚ) : ℝ)) := sumUOf_nonneg j; let BtabAll : ℕ → ℕ → ℕ → ℚ × ℚ := fun i k n : ℕ => if i = 0 then (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((14653:ℚ)/(31250)), ((-223933:ℚ)/(500000))) else if n = 3 then (((178381:ℚ)/(1000000)), ((-235297:ℚ)/(500000))) else if n = 4 then (((241:ℚ)/(12500)), ((-210003:ℚ)/(500000))) else if n = 5 then (((-18127:ℚ)/(250000)), ((-44807:ℚ)/(125000))) else if n = 6 then (((-127121:ℚ)/(1000000)), ((-300551:ℚ)/(1000000))) else if n = 7 then (((-3197:ℚ)/(20000)), ((-4991:ℚ)/(20000))) else if n = 8 then (((-89533:ℚ)/(500000)), ((-8223:ℚ)/(40000))) else if n = 9 then (((-189639:ℚ)/(1000000)), ((-167891:ℚ)/(1000000))) else if n = 10 then (((-194539:ℚ)/(1000000)), ((-27121:ℚ)/(200000))) else if n = 11 then (((-195653:ℚ)/(1000000)), ((-107881:ℚ)/(1000000))) else if n = 12 then (((-194213:ℚ)/(1000000)), ((-16799:ℚ)/(200000))) else if n = 13 then (((-95523:ℚ)/(500000)), ((-63343:ℚ)/(1000000))) else if n = 14 then (((-93359:ℚ)/(500000)), ((-22711:ℚ)/(500000))) else if n = 15 then (((-90811:ℚ)/(500000)), ((-29821:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(500000)), ((-4049:ℚ)/(250000))) else if n = 17 then (((-170151:ℚ)/(1000000)), ((-853:ℚ)/(200000))) else if n = 18 then (((-82057:ℚ)/(500000)), ((6209:ℚ)/(1000000))) else if n = 19 then (((-158023:ℚ)/(1000000)), ((7711:ℚ)/(500000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((100627:ℚ)/(250000)), ((-127091:ℚ)/(250000))) else if n = 3 then (((35761:ℚ)/(500000)), ((-6227:ℚ)/(12500))) else if n = 4 then (((-96421:ℚ)/(1000000)), ((-409243:ℚ)/(1000000))) else if n = 5 then (((-36437:ℚ)/(200000)), ((-79277:ℚ)/(250000))) else if n = 6 then (((-224459:ℚ)/(1000000)), ((-118437:ℚ)/(500000))) else if n = 7 then (((-30323:ℚ)/(125000)), ((-170237:ℚ)/(1000000))) else if n = 8 then (((-49371:ℚ)/(200000)), ((-115709:ℚ)/(1000000))) else if n = 9 then (((-30381:ℚ)/(125000)), ((-3563:ℚ)/(50000))) else if n = 10 then (((-234537:ℚ)/(1000000)), ((-35023:ℚ)/(1000000))) else if n = 11 then (((-223359:ℚ)/(1000000)), ((-1359:ℚ)/(250000))) else if n = 12 then (((-42153:ℚ)/(200000)), ((18761:ℚ)/(1000000))) else if n = 13 then (((-197543:ℚ)/(1000000)), ((9643:ℚ)/(250000))) else if n = 14 then (((-36837:ℚ)/(200000)), ((27399:ℚ)/(500000))) else if n = 15 then (((-85501:ℚ)/(500000)), ((17019:ℚ)/(250000))) else if n = 16 then (((-19773:ℚ)/(125000)), ((39459:ℚ)/(500000))) else if n = 17 then (((-18231:ℚ)/(125000)), ((87739:ℚ)/(1000000))) else if n = 18 then (((-16757:ℚ)/(125000)), ((94873:ℚ)/(1000000))) else if n = 19 then (((-3071:ℚ)/(25000)), ((25149:ℚ)/(250000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((328397:ℚ)/(1000000)), ((-139777:ℚ)/(250000))) else if n = 3 then (((-4847:ℚ)/(125000)), ((-125443:ℚ)/(250000))) else if n = 4 then (((-204757:ℚ)/(1000000)), ((-183611:ℚ)/(500000))) else if n = 5 then (((-68287:ℚ)/(250000)), ((-121593:ℚ)/(500000))) else if n = 6 then (((-1833:ℚ)/(6250)), ((-71551:ℚ)/(500000))) else if n = 7 then (((-289037:ℚ)/(1000000)), ((-65463:ℚ)/(1000000))) else if n = 8 then (((-3407:ℚ)/(12500)), ((-1529:ℚ)/(250000))) else if n = 9 then (((-250273:ℚ)/(1000000)), ((608:ℚ)/(15625))) else if n = 10 then (((-225669:ℚ)/(1000000)), ((9107:ℚ)/(125000))) else if n = 11 then (((-20067:ℚ)/(100000)), ((24559:ℚ)/(250000))) else if n = 12 then (((-44081:ℚ)/(250000)), ((58489:ℚ)/(500000))) else if n = 13 then (((-30637:ℚ)/(200000)), ((65279:ℚ)/(500000))) else if n = 14 then (((-131521:ℚ)/(1000000)), ((17513:ℚ)/(125000))) else if n = 15 then (((-55717:ℚ)/(500000)), ((146487:ℚ)/(1000000))) else if n = 16 then (((-1452:ℚ)/(15625)), ((150381:ℚ)/(1000000))) else if n = 17 then (((-15191:ℚ)/(200000)), ((152317:ℚ)/(1000000))) else if n = 18 then (((-12087:ℚ)/(200000)), ((152707:ℚ)/(1000000))) else if n = 19 then (((-23137:ℚ)/(500000)), ((151881:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((49597:ℚ)/(200000)), ((-149781:ℚ)/(250000))) else if n = 3 then (((-14721:ℚ)/(100000)), ((-481257:ℚ)/(1000000))) else if n = 4 then (((-148727:ℚ)/(500000)), ((-4643:ℚ)/(15625))) else if n = 5 then (((-336053:ℚ)/(1000000)), ((-36071:ℚ)/(250000))) else if n = 6 then (((-8121:ℚ)/(25000)), ((-623:ℚ)/(20000))) else if n = 7 then (((-146131:ℚ)/(500000)), ((24551:ℚ)/(500000))) else if n = 8 then (((-125899:ℚ)/(500000)), ((2613:ℚ)/(25000))) else if n = 9 then (((-10497:ℚ)/(50000)), ((14169:ℚ)/(100000))) else if n = 10 then (((-84891:ℚ)/(500000)), ((33111:ℚ)/(200000))) else if n = 11 then (((-66353:ℚ)/(500000)), ((5617:ℚ)/(31250))) else if n = 12 then (((-49611:ℚ)/(500000)), ((186893:ℚ)/(1000000))) else if n = 13 then (((-4337:ℚ)/(62500)), ((188933:ℚ)/(1000000))) else if n = 14 then (((-2153:ℚ)/(50000)), ((187277:ℚ)/(1000000))) else if n = 15 then (((-1997:ℚ)/(100000)), ((182967:ℚ)/(1000000))) else if n = 16 then (((177:ℚ)/(1000000)), ((22097:ℚ)/(125000))) else if n = 17 then (((221:ℚ)/(12500)), ((169283:ℚ)/(1000000))) else if n = 18 then (((1313:ℚ)/(40000)), ((40229:ℚ)/(250000))) else if n = 19 then (((1147:ℚ)/(25000)), ((19:ℚ)/(125))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((32563:ℚ)/(200000)), ((-125529:ℚ)/(200000))) else if n = 3 then (((-49713:ℚ)/(200000)), ((-437601:ℚ)/(1000000))) else if n = 4 then (((-367431:ℚ)/(1000000)), ((-40877:ℚ)/(200000))) else if n = 5 then (((-364439:ℚ)/(1000000)), ((-30561:ℚ)/(1000000))) else if n = 6 then (((-315131:ℚ)/(1000000)), ((2119:ℚ)/(25000))) else if n = 7 then (((-3934:ℚ)/(15625)), ((156323:ℚ)/(1000000))) else if n = 8 then (((-47027:ℚ)/(250000)), ((197337:ℚ)/(1000000))) else if n = 9 then (((-129713:ℚ)/(1000000)), ((217543:ℚ)/(1000000))) else if n = 10 then (((-78521:ℚ)/(1000000)), ((2797:ℚ)/(12500))) else if n = 11 then (((-34801:ℚ)/(1000000)), ((110349:ℚ)/(500000))) else if n = 12 then (((1887:ℚ)/(1000000)), ((21159:ℚ)/(100000))) else if n = 13 then (((6453:ℚ)/(200000)), ((19867:ℚ)/(100000))) else if n = 14 then (((357:ℚ)/(6250)), ((183477:ℚ)/(1000000))) else if n = 15 then (((7721:ℚ)/(100000)), ((6683:ℚ)/(40000))) else if n = 16 then (((23307:ℚ)/(250000)), ((150193:ℚ)/(1000000))) else if n = 17 then (((26447:ℚ)/(250000)), ((66667:ℚ)/(500000))) else if n = 18 then (((115417:ℚ)/(1000000)), ((116833:ℚ)/(1000000))) else if n = 19 then (((61289:ℚ)/(500000)), ((100913:ℚ)/(1000000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((74521:ℚ)/(1000000)), ((-644123:ℚ)/(1000000))) else if n = 3 then (((-21123:ℚ)/(62500)), ((-46613:ℚ)/(125000))) else if n = 4 then (((-409343:ℚ)/(1000000)), ((-96007:ℚ)/(1000000))) else if n = 5 then (((-35539:ℚ)/(100000)), ((86301:ℚ)/(1000000))) else if n = 6 then (((-53077:ℚ)/(200000)), ((189901:ℚ)/(1000000))) else if n = 7 then (((-34727:ℚ)/(200000)), ((60041:ℚ)/(250000))) else if n = 8 then (((-92349:ℚ)/(1000000)), ((256511:ℚ)/(1000000))) else if n = 9 then (((-12419:ℚ)/(500000)), ((126029:ℚ)/(500000))) else if n = 10 then (((291:ℚ)/(10000)), ((14709:ℚ)/(62500))) else if n = 11 then (((17739:ℚ)/(250000)), ((105929:ℚ)/(500000))) else if n = 12 then (((102539:ℚ)/(1000000)), ((185093:ℚ)/(1000000))) else if n = 13 then (((25123:ℚ)/(200000)), ((78631:ℚ)/(500000))) else if n = 14 then (((141753:ℚ)/(1000000)), ((129739:ℚ)/(1000000))) else if n = 15 then (((152289:ℚ)/(1000000)), ((323:ℚ)/(3125))) else if n = 16 then (((158339:ℚ)/(1000000)), ((78599:ℚ)/(1000000))) else if n = 17 then (((40207:ℚ)/(250000)), ((55707:ℚ)/(1000000))) else if n = 18 then (((80251:ℚ)/(500000)), ((1087:ℚ)/(31250))) else if n = 19 then (((157981:ℚ)/(1000000)), ((1583:ℚ)/(100000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-15203:ℚ)/(1000000)), ((-324121:ℚ)/(500000))) else if n = 3 then (((-411121:ℚ)/(1000000)), ((-72569:ℚ)/(250000))) else if n = 4 then (((-419989:ℚ)/(1000000)), ((3941:ℚ)/(200000))) else if n = 5 then (((-77459:ℚ)/(250000)), ((97149:ℚ)/(500000))) else if n = 6 then (((-181923:ℚ)/(1000000)), ((67729:ℚ)/(250000))) else if n = 7 then (((-2781:ℚ)/(40000)), ((288087:ℚ)/(1000000))) else if n = 8 then (((9577:ℚ)/(500000)), ((135977:ℚ)/(500000))) else if n = 9 then (((21189:ℚ)/(250000)), ((59669:ℚ)/(250000))) else if n = 10 then (((130657:ℚ)/(1000000)), ((98947:ℚ)/(500000))) else if n = 11 then (((160703:ℚ)/(1000000)), ((77609:ℚ)/(500000))) else if n = 12 then (((178381:ℚ)/(1000000)), ((113813:ℚ)/(1000000))) else if n = 13 then (((186627:ℚ)/(1000000)), ((75369:ℚ)/(1000000))) else if n = 14 then (((46951:ℚ)/(250000)), ((40689:ℚ)/(1000000))) else if n = 15 then (((183777:ℚ)/(1000000)), ((10059:ℚ)/(1000000))) else if n = 16 then (((175997:ℚ)/(1000000)), ((-331:ℚ)/(20000))) else if n = 17 then (((33119:ℚ)/(200000)), ((-39333:ℚ)/(1000000))) else if n = 18 then (((153429:ℚ)/(1000000)), ((-58569:ℚ)/(1000000))) else if n = 19 then (((140163:ℚ)/(1000000)), ((-14917:ℚ)/(200000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-20927:ℚ)/(200000)), ((-319961:ℚ)/(500000))) else if n = 3 then (((-92901:ℚ)/(200000)), ((-19369:ℚ)/(100000))) else if n = 4 then (((-99639:ℚ)/(250000)), ((133911:ℚ)/(1000000))) else if n = 5 then (((-29057:ℚ)/(125000)), ((282337:ℚ)/(1000000))) else if n = 6 then (((-18837:ℚ)/(250000)), ((39689:ℚ)/(125000))) else if n = 7 then (((44983:ℚ)/(1000000)), ((292923:ℚ)/(1000000))) else if n = 8 then (((127391:ℚ)/(1000000)), ((241033:ℚ)/(1000000))) else if n = 9 then (((44561:ℚ)/(250000)), ((8997:ℚ)/(50000))) else if n = 10 then (((204991:ℚ)/(1000000)), ((29803:ℚ)/(250000))) else if n = 11 then (((13387:ℚ)/(62500)), ((31779:ℚ)/(500000))) else if n = 12 then (((26383:ℚ)/(125000)), ((14997:ℚ)/(1000000))) else if n = 13 then (((99797:ℚ)/(500000)), ((-25927:ℚ)/(1000000))) else if n = 14 then (((91369:ℚ)/(500000)), ((-11887:ℚ)/(200000))) else if n = 15 then (((8133:ℚ)/(50000)), ((-86121:ℚ)/(1000000))) else if n = 16 then (((14091:ℚ)/(100000)), ((-106739:ℚ)/(1000000))) else if n = 17 then (((118599:ℚ)/(1000000)), ((-61039:ℚ)/(500000))) else if n = 18 then (((6031:ℚ)/(62500)), ((-16611:ℚ)/(125000))) else if n = 19 then (((37563:ℚ)/(500000)), ((-69937:ℚ)/(500000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-9603:ℚ)/(50000)), ((-154831:ℚ)/(250000))) else if n = 3 then (((-247777:ℚ)/(500000)), ((-87791:ℚ)/(1000000))) else if n = 4 then (((-346681:ℚ)/(1000000)), ((237889:ℚ)/(1000000))) else if n = 5 then (((-65599:ℚ)/(500000)), ((2731:ℚ)/(8000))) else if n = 6 then (((40799:ℚ)/(1000000)), ((323769:ℚ)/(1000000))) else if n = 7 then (((152763:ℚ)/(1000000)), ((5079:ℚ)/(20000))) else if n = 8 then (((213909:ℚ)/(1000000)), ((8451:ℚ)/(50000))) else if n = 9 then (((237861:ℚ)/(1000000)), ((87011:ℚ)/(1000000))) else if n = 10 then (((118307:ℚ)/(500000)), ((3923:ℚ)/(250000))) else if n = 11 then (((109677:ℚ)/(500000)), ((-21221:ℚ)/(500000))) else if n = 12 then (((4817:ℚ)/(25000)), ((-10931:ℚ)/(125000))) else if n = 13 then (((161177:ℚ)/(1000000)), ((-30137:ℚ)/(250000))) else if n = 14 then (((25587:ℚ)/(200000)), ((-71691:ℚ)/(500000))) else if n = 15 then (((94983:ℚ)/(1000000)), ((-3153:ℚ)/(20000))) else if n = 16 then (((63593:ℚ)/(1000000)), ((-164939:ℚ)/(1000000))) else if n = 17 then (((34531:ℚ)/(1000000)), ((-166663:ℚ)/(1000000))) else if n = 18 then (((1641:ℚ)/(200000)), ((-164023:ℚ)/(1000000))) else if n = 19 then (((-761:ℚ)/(50000)), ((-79021:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-1379:ℚ)/(5000)), ((-586843:ℚ)/(1000000))) else if n = 3 then (((-20111:ℚ)/(40000)), ((2233:ℚ)/(100000))) else if n = 4 then (((-134163:ℚ)/(500000)), ((323697:ℚ)/(1000000))) else if n = 5 then (((-1029:ℚ)/(62500)), ((365347:ℚ)/(1000000))) else if n = 6 then (((151763:ℚ)/(1000000)), ((72223:ℚ)/(250000))) else if n = 7 then (((47539:ℚ)/(200000)), ((44249:ℚ)/(250000))) else if n = 8 then (((263959:ℚ)/(1000000)), ((2131:ℚ)/(31250))) else if n = 9 then (((126139:ℚ)/(500000)), ((-5613:ℚ)/(250000))) else if n = 10 then (((218937:ℚ)/(1000000)), ((-91097:ℚ)/(1000000))) else if n = 11 then (((7001:ℚ)/(40000)), ((-69433:ℚ)/(500000))) else if n = 12 then (((127677:ℚ)/(1000000)), ((-84367:ℚ)/(500000))) else if n = 13 then (((81267:ℚ)/(1000000)), ((-36827:ℚ)/(200000))) else if n = 14 then (((38311:ℚ)/(1000000)), ((-188303:ℚ)/(1000000))) else if n = 15 then (((117:ℚ)/(1000000)), ((-184053:ℚ)/(1000000))) else if n = 16 then (((-32783:ℚ)/(1000000)), ((-43427:ℚ)/(250000))) else if n = 17 then (((-15083:ℚ)/(250000)), ((-9947:ℚ)/(62500))) else if n = 18 then (((-82753:ℚ)/(1000000)), ((-4433:ℚ)/(31250))) else if n = 19 then (((-100439:ℚ)/(1000000)), ((-15371:ℚ)/(125000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-44281:ℚ)/(125000)), ((-271551:ℚ)/(500000))) else if n = 3 then (((-485821:ℚ)/(1000000)), ((131377:ℚ)/(1000000))) else if n = 4 then (((-42369:ℚ)/(250000)), ((19239:ℚ)/(50000))) else if n = 5 then (((99961:ℚ)/(1000000)), ((351791:ℚ)/(1000000))) else if n = 6 then (((48689:ℚ)/(200000)), ((6791:ℚ)/(31250))) else if n = 7 then (((287077:ℚ)/(1000000)), ((73571:ℚ)/(1000000))) else if n = 8 then (((16813:ℚ)/(62500)), ((-44261:ℚ)/(1000000))) else if n = 9 then (((54689:ℚ)/(250000)), ((-3989:ℚ)/(31250))) else if n = 10 then (((38911:ℚ)/(250000)), ((-35781:ℚ)/(200000))) else if n = 11 then (((45603:ℚ)/(500000)), ((-101979:ℚ)/(500000))) else if n = 12 then (((31783:ℚ)/(1000000)), ((-41839:ℚ)/(200000))) else if n = 13 then (((-3913:ℚ)/(200000)), ((-100159:ℚ)/(500000))) else if n = 14 then (((-61741:ℚ)/(1000000)), ((-181973:ℚ)/(1000000))) else if n = 15 then (((-94783:ℚ)/(1000000)), ((-39443:ℚ)/(250000))) else if n = 16 then (((-59667:ℚ)/(500000)), ((-65209:ℚ)/(500000))) else if n = 17 then (((-8521:ℚ)/(62500)), ((-25473:ℚ)/(250000))) else if n = 18 then (((-146819:ℚ)/(1000000)), ((-7359:ℚ)/(100000))) else if n = 19 then (((-75911:ℚ)/(500000)), ((-11617:ℚ)/(250000))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-425899:ℚ)/(1000000)), ((-24447:ℚ)/(50000))) else if n = 3 then (((-222753:ℚ)/(500000)), ((234107:ℚ)/(1000000))) else if n = 4 then (((-28841:ℚ)/(500000)), ((416473:ℚ)/(1000000))) else if n = 5 then (((103059:ℚ)/(500000)), ((302099:ℚ)/(1000000))) else if n = 6 then (((152099:ℚ)/(500000)), ((118123:ℚ)/(1000000))) else if n = 7 then (((73381:ℚ)/(250000)), ((-40857:ℚ)/(1000000))) else if n = 8 then (((45639:ℚ)/(200000)), ((-149169:ℚ)/(1000000))) else if n = 9 then (((28733:ℚ)/(200000)), ((-208587:ℚ)/(1000000))) else if n = 10 then (((29961:ℚ)/(500000)), ((-114719:ℚ)/(500000))) else if n = 11 then (((-13191:ℚ)/(1000000)), ((-223033:ℚ)/(1000000))) else if n = 12 then (((-71801:ℚ)/(1000000)), ((-99521:ℚ)/(500000))) else if n = 13 then (((-721:ℚ)/(6250)), ((-41233:ℚ)/(250000))) else if n = 14 then (((-144989:ℚ)/(1000000)), ((-63057:ℚ)/(500000))) else if n = 15 then (((-20319:ℚ)/(125000)), ((-8633:ℚ)/(100000))) else if n = 16 then (((-85061:ℚ)/(500000)), ((-48043:ℚ)/(1000000))) else if n = 17 then (((-42431:ℚ)/(250000)), ((-6391:ℚ)/(500000))) else if n = 18 then (((-81587:ℚ)/(500000)), ((1859:ℚ)/(100000))) else if n = 19 then (((-152059:ℚ)/(1000000)), ((22843:ℚ)/(500000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-244689:ℚ)/(500000)), ((-106349:ℚ)/(250000))) else if n = 3 then (((-38377:ℚ)/(100000)), ((16279:ℚ)/(50000))) else if n = 4 then (((58517:ℚ)/(1000000)), ((104089:ℚ)/(250000))) else if n = 5 then (((291103:ℚ)/(1000000)), ((3459:ℚ)/(15625))) else if n = 6 then (((326303:ℚ)/(1000000)), ((3927:ℚ)/(1000000))) else if n = 7 then (((256071:ℚ)/(1000000)), ((-74587:ℚ)/(500000))) else if n = 8 then (((74239:ℚ)/(500000)), ((-45729:ℚ)/(200000))) else if n = 9 then (((20637:ℚ)/(500000)), ((-24989:ℚ)/(100000))) else if n = 10 then (((-24143:ℚ)/(500000)), ((-116083:ℚ)/(500000))) else if n = 11 then (((-28653:ℚ)/(250000)), ((-191787:ℚ)/(1000000))) else if n = 12 then (((-158013:ℚ)/(1000000)), ((-140731:ℚ)/(1000000))) else if n = 13 then (((-181457:ℚ)/(1000000)), ((-43543:ℚ)/(500000))) else if n = 14 then (((-7551:ℚ)/(40000)), ((-35929:ℚ)/(1000000))) else if n = 15 then (((-11487:ℚ)/(62500)), ((9823:ℚ)/(1000000))) else if n = 16 then (((-169927:ℚ)/(1000000)), ((4873:ℚ)/(100000))) else if n = 17 then (((-150059:ℚ)/(1000000)), ((80323:ℚ)/(1000000))) else if n = 18 then (((-15813:ℚ)/(125000)), ((104729:ℚ)/(1000000))) else if n = 19 then (((-101071:ℚ)/(1000000)), ((122449:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-543467:ℚ)/(1000000)), ((-35369:ℚ)/(100000))) else if n = 3 then (((-303581:ℚ)/(1000000)), ((200699:ℚ)/(500000))) else if n = 4 then (((170247:ℚ)/(1000000)), ((384437:ℚ)/(1000000))) else if n = 5 then (((69237:ℚ)/(200000)), ((117913:ℚ)/(1000000))) else if n = 6 then (((38369:ℚ)/(125000)), ((-6923:ℚ)/(62500))) else if n = 7 then (((1127:ℚ)/(6250)), ((-235181:ℚ)/(1000000))) else if n = 8 then (((5431:ℚ)/(125000)), ((-269141:ℚ)/(1000000))) else if n = 9 then (((-68961:ℚ)/(1000000)), ((-243707:ℚ)/(1000000))) else if n = 10 then (((-146433:ℚ)/(1000000)), ((-186521:ℚ)/(1000000))) else if n = 11 then (((-7607:ℚ)/(40000)), ((-117269:ℚ)/(1000000))) else if n = 12 then (((-41199:ℚ)/(200000)), ((-4837:ℚ)/(100000))) else if n = 13 then (((-200841:ℚ)/(1000000)), ((13179:ℚ)/(1000000))) else if n = 14 then (((-181181:ℚ)/(1000000)), ((12807:ℚ)/(200000))) else if n = 15 then (((-19053:ℚ)/(125000)), ((25791:ℚ)/(250000))) else if n = 16 then (((-118807:ℚ)/(1000000)), ((1309:ℚ)/(10000))) else if n = 17 then (((-83489:ℚ)/(1000000)), ((148321:ℚ)/(1000000))) else if n = 18 then (((-12181:ℚ)/(250000)), ((31367:ℚ)/(200000))) else if n = 19 then (((-8017:ℚ)/(500000)), ((78981:ℚ)/(500000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-73391:ℚ)/(125000)), ((-137599:ℚ)/(500000))) else if n = 3 then (((-104397:ℚ)/(500000)), ((91583:ℚ)/(200000))) else if n = 4 then (((268973:ℚ)/(1000000)), ((161577:ℚ)/(500000))) else if n = 5 then (((365707:ℚ)/(1000000)), ((1169:ℚ)/(500000))) else if n = 6 then (((248603:ℚ)/(1000000)), ((-21139:ℚ)/(100000))) else if n = 7 then (((97:ℚ)/(1250)), ((-143007:ℚ)/(500000))) else if n = 8 then (((-6899:ℚ)/(100000)), ((-32969:ℚ)/(125000))) else if n = 9 then (((-166091:ℚ)/(1000000)), ((-95607:ℚ)/(500000))) else if n = 10 then (((-214071:ℚ)/(1000000)), ((-51007:ℚ)/(500000))) else if n = 11 then (((-22283:ℚ)/(100000)), ((-4073:ℚ)/(250000))) else if n = 12 then (((-204137:ℚ)/(1000000)), ((27847:ℚ)/(500000))) else if n = 13 then (((-168521:ℚ)/(1000000)), ((27513:ℚ)/(250000))) else if n = 14 then (((-62137:ℚ)/(500000)), ((146571:ℚ)/(1000000))) else if n = 15 then (((-77427:ℚ)/(1000000)), ((2609:ℚ)/(15625))) else if n = 16 then (((-16041:ℚ)/(500000)), ((173841:ℚ)/(1000000))) else if n = 17 then (((4589:ℚ)/(500000)), ((42489:ℚ)/(250000))) else if n = 18 then (((44889:ℚ)/(1000000)), ((6319:ℚ)/(40000))) else if n = 19 then (((18601:ℚ)/(250000)), ((7013:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-154881:ℚ)/(250000)), ((-7657:ℚ)/(40000))) else if n = 3 then (((-3249:ℚ)/(31250)), ((246207:ℚ)/(500000))) else if n = 4 then (((173577:ℚ)/(500000)), ((237189:ℚ)/(1000000))) else if n = 5 then (((347663:ℚ)/(1000000)), ((-113477:ℚ)/(1000000))) else if n = 6 then (((158669:ℚ)/(1000000)), ((-57031:ℚ)/(200000))) else if n = 7 then (((-18363:ℚ)/(500000)), ((-29407:ℚ)/(100000))) else if n = 8 then (((-84833:ℚ)/(500000)), ((-213397:ℚ)/(1000000))) else if n = 9 then (((-11583:ℚ)/(50000)), ((-51193:ℚ)/(500000))) else if n = 10 then (((-118553:ℚ)/(500000)), ((3749:ℚ)/(1000000))) else if n = 11 then (((-20521:ℚ)/(100000)), ((2209:ℚ)/(25000))) else if n = 12 then (((-152889:ℚ)/(1000000)), ((146283:ℚ)/(1000000))) else if n = 13 then (((-46409:ℚ)/(500000)), ((178593:ℚ)/(1000000))) else if n = 14 then (((-33543:ℚ)/(1000000)), ((94607:ℚ)/(500000))) else if n = 15 then (((19733:ℚ)/(1000000)), ((182993:ℚ)/(1000000))) else if n = 16 then (((32129:ℚ)/(500000)), ((164683:ℚ)/(1000000))) else if n = 17 then (((3093:ℚ)/(31250)), ((69233:ℚ)/(500000))) else if n = 18 then (((61957:ℚ)/(500000)), ((53889:ℚ)/(500000))) else if n = 19 then (((2184:ℚ)/(15625)), ((75307:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-640033:ℚ)/(1000000)), ((-5199:ℚ)/(50000))) else if n = 3 then (((5857:ℚ)/(1000000)), ((100647:ℚ)/(200000))) else if n = 4 then (((398819:ℚ)/(1000000)), ((133107:ℚ)/(1000000))) else if n = 5 then (((293907:ℚ)/(1000000)), ((-43527:ℚ)/(200000))) else if n = 6 then (((759:ℚ)/(15625)), ((-322691:ℚ)/(1000000))) else if n = 7 then (((-3639:ℚ)/(25000)), ((-51629:ℚ)/(200000))) else if n = 8 then (((-241417:ℚ)/(1000000)), ((-63331:ℚ)/(500000))) else if n = 9 then (((-253209:ℚ)/(1000000)), ((2949:ℚ)/(500000))) else if n = 10 then (((-210739:ℚ)/(1000000)), ((10873:ℚ)/(100000))) else if n = 11 then (((-141291:ℚ)/(1000000)), ((173077:ℚ)/(1000000))) else if n = 12 then (((-1293:ℚ)/(20000)), ((201479:ℚ)/(1000000))) else if n = 13 then (((339:ℚ)/(50000)), ((100579:ℚ)/(500000))) else if n = 14 then (((33159:ℚ)/(500000)), ((180357:ℚ)/(1000000))) else if n = 15 then (((27811:ℚ)/(250000)), ((14663:ℚ)/(100000))) else if n = 16 then (((7067:ℚ)/(50000)), ((106171:ℚ)/(1000000))) else if n = 17 then (((31567:ℚ)/(200000)), ((31847:ℚ)/(500000))) else if n = 18 then (((162671:ℚ)/(1000000)), ((22557:ℚ)/(1000000))) else if n = 19 then (((7903:ℚ)/(50000)), ((-3003:ℚ)/(200000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-324131:ℚ)/(500000)), ((-14539:ℚ)/(1000000))) else if n = 3 then (((577:ℚ)/(5000)), ((489859:ℚ)/(1000000))) else if n = 4 then (((420021:ℚ)/(1000000)), ((9429:ℚ)/(500000))) else if n = 5 then (((209961:ℚ)/(1000000)), ((-299437:ℚ)/(1000000))) else if n = 6 then (((-8461:ℚ)/(125000)), ((-31923:ℚ)/(100000))) else if n = 7 then (((-14539:ℚ)/(62500)), ((-183611:ℚ)/(1000000))) else if n = 8 then (((-27201:ℚ)/(100000)), ((-4583:ℚ)/(250000))) else if n = 9 then (((-113321:ℚ)/(500000)), ((56531:ℚ)/(500000))) else if n = 10 then (((-8779:ℚ)/(62500)), ((191057:ℚ)/(1000000))) else if n = 11 then (((-22747:ℚ)/(500000)), ((27343:ℚ)/(125000))) else if n = 12 then (((3923:ℚ)/(100000)), ((25991:ℚ)/(125000))) else if n = 13 then (((13079:ℚ)/(125000)), ((171937:ℚ)/(1000000))) else if n = 14 then (((4629:ℚ)/(31250)), ((122411:ℚ)/(1000000))) else if n = 15 then (((5341:ℚ)/(31250)), ((8537:ℚ)/(125000))) else if n = 16 then (((176063:ℚ)/(1000000)), ((15841:ℚ)/(1000000))) else if n = 17 then (((167357:ℚ)/(1000000)), ((-7747:ℚ)/(250000))) else if n = 18 then (((37141:ℚ)/(250000)), ((-34997:ℚ)/(500000))) else if n = 19 then (((15387:ℚ)/(125000)), ((-100279:ℚ)/(1000000))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-161013:ℚ)/(250000)), ((75181:ℚ)/(1000000))) else if n = 3 then (((109697:ℚ)/(500000)), ((452929:ℚ)/(1000000))) else if n = 4 then (((409141:ℚ)/(1000000)), ((-96831:ℚ)/(1000000))) else if n = 5 then (((1632:ℚ)/(15625)), ((-350481:ℚ)/(1000000))) else if n = 6 then (((-175353:ℚ)/(1000000)), ((-275211:ℚ)/(1000000))) else if n = 7 then (((-284897:ℚ)/(1000000)), ((-5101:ℚ)/(62500))) else if n = 8 then (((-25623:ℚ)/(100000)), ((93123:ℚ)/(1000000))) else if n = 9 then (((-9813:ℚ)/(62500)), ((198741:ℚ)/(1000000))) else if n = 10 then (((-40923:ℚ)/(1000000)), ((29197:ℚ)/(125000))) else if n = 11 then (((60567:ℚ)/(1000000)), ((107529:ℚ)/(500000))) else if n = 12 then (((66809:ℚ)/(500000)), ((16407:ℚ)/(100000))) else if n = 13 then (((175547:ℚ)/(1000000)), ((98453:ℚ)/(1000000))) else if n = 14 then (((9481:ℚ)/(50000)), ((7787:ℚ)/(250000))) else if n = 15 then (((90829:ℚ)/(500000)), ((-29587:ℚ)/(1000000))) else if n = 16 then (((158021:ℚ)/(1000000)), ((-19809:ℚ)/(250000))) else if n = 17 then (((24913:ℚ)/(200000)), ((-115983:ℚ)/(1000000))) else if n = 18 then (((86179:ℚ)/(1000000)), ((-139799:ℚ)/(1000000))) else if n = 19 then (((23331:ℚ)/(500000)), ((-1897:ℚ)/(12500))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125497:ℚ)/(200000)), ((81729:ℚ)/(500000))) else if n = 3 then (((312839:ℚ)/(1000000)), ((19711:ℚ)/(50000))) else if n = 4 then (((36701:ℚ)/(100000)), ((-51281:ℚ)/(250000))) else if n = 5 then (((-5897:ℚ)/(500000)), ((-91381:ℚ)/(250000))) else if n = 6 then (((-260739:ℚ)/(1000000)), ((-196227:ℚ)/(1000000))) else if n = 7 then (((-1841:ℚ)/(6250)), ((16293:ℚ)/(500000))) else if n = 8 then (((-196767:ℚ)/(1000000)), ((94351:ℚ)/(500000))) else if n = 9 then (((-57539:ℚ)/(1000000)), ((49331:ℚ)/(200000))) else if n = 10 then (((8393:ℚ)/(125000)), ((227429:ℚ)/(1000000))) else if n = 11 then (((152963:ℚ)/(1000000)), ((162851:ℚ)/(1000000))) else if n = 12 then (((195677:ℚ)/(1000000)), ((20129:ℚ)/(250000))) else if n = 13 then (((201269:ℚ)/(1000000)), ((-47:ℚ)/(125000))) else if n = 14 then (((89751:ℚ)/(500000)), ((-4287:ℚ)/(62500))) else if n = 15 then (((70203:ℚ)/(500000)), ((-119001:ℚ)/(1000000))) else if n = 16 then (((92621:ℚ)/(1000000)), ((-150567:ℚ)/(1000000))) else if n = 17 then (((10709:ℚ)/(250000)), ((-164723:ℚ)/(1000000))) else if n = 18 then (((-1053:ℚ)/(250000)), ((-82087:ℚ)/(500000))) else if n = 19 then (((-45491:ℚ)/(1000000)), ((-38029:ℚ)/(250000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-299439:ℚ)/(500000)), ((248599:ℚ)/(1000000))) else if n = 3 then (((391241:ℚ)/(1000000)), ((79139:ℚ)/(250000))) else if n = 4 then (((148423:ℚ)/(500000)), ((-297749:ℚ)/(1000000))) else if n = 5 then (((-5073:ℚ)/(40000)), ((-17151:ℚ)/(50000))) else if n = 6 then (((-312999:ℚ)/(1000000)), ((-92313:ℚ)/(1000000))) else if n = 7 then (((-260169:ℚ)/(1000000)), ((70957:ℚ)/(500000))) else if n = 8 then (((-51879:ℚ)/(500000)), ((25211:ℚ)/(100000))) else if n = 9 then (((826:ℚ)/(15625)), ((123849:ℚ)/(500000))) else if n = 10 then (((161221:ℚ)/(1000000)), ((21737:ℚ)/(125000))) else if n = 11 then (((210847:ℚ)/(1000000)), ((73901:ℚ)/(1000000))) else if n = 12 then (((210393:ℚ)/(1000000)), ((-22519:ℚ)/(1000000))) else if n = 13 then (((175177:ℚ)/(1000000)), ((-24777:ℚ)/(250000))) else if n = 14 then (((120527:ℚ)/(1000000)), ((-149663:ℚ)/(1000000))) else if n = 15 then (((14741:ℚ)/(250000)), ((-10897:ℚ)/(62500))) else if n = 16 then (((-537:ℚ)/(1000000)), ((-88387:ℚ)/(500000))) else if n = 17 then (((-52283:ℚ)/(1000000)), ((-161973:ℚ)/(1000000))) else if n = 18 then (((-18647:ℚ)/(200000)), ((-135197:ℚ)/(1000000))) else if n = 19 then (((-1529:ℚ)/(12500)), ((-101227:ℚ)/(1000000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-27939:ℚ)/(50000)), ((32897:ℚ)/(100000))) else if n = 3 then (((45083:ℚ)/(100000)), ((22367:ℚ)/(100000))) else if n = 4 then (((204009:ℚ)/(1000000)), ((-367631:ℚ)/(1000000))) else if n = 5 then (((-228829:ℚ)/(1000000)), ((-285281:ℚ)/(1000000))) else if n = 6 then (((-162747:ℚ)/(500000)), ((23329:ℚ)/(1000000))) else if n = 7 then (((-186867:ℚ)/(1000000)), ((230017:ℚ)/(1000000))) else if n = 8 then (((6939:ℚ)/(1000000)), ((136269:ℚ)/(500000))) else if n = 9 then (((153221:ℚ)/(1000000)), ((201673:ℚ)/(1000000))) else if n = 10 then (((110853:ℚ)/(500000)), ((84131:ℚ)/(1000000))) else if n = 11 then (((221159:ℚ)/(1000000)), ((-15861:ℚ)/(500000))) else if n = 12 then (((43551:ℚ)/(250000)), ((-24021:ℚ)/(200000))) else if n = 13 then (((103987:ℚ)/(1000000)), ((-86163:ℚ)/(500000))) else if n = 14 then (((28747:ℚ)/(1000000)), ((-189999:ℚ)/(1000000))) else if n = 15 then (((-39357:ℚ)/(1000000)), ((-44949:ℚ)/(250000))) else if n = 16 then (((-46767:ℚ)/(500000)), ((-150003:ℚ)/(1000000))) else if n = 17 then (((-6553:ℚ)/(50000)), ((-108593:ℚ)/(1000000))) else if n = 18 then (((-3799:ℚ)/(25000)), ((-12457:ℚ)/(200000))) else if n = 19 then (((-78971:ℚ)/(500000)), ((-4059:ℚ)/(250000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-507961:ℚ)/(1000000)), ((403029:ℚ)/(1000000))) else if n = 3 then (((488741:ℚ)/(1000000)), ((12003:ℚ)/(100000))) else if n = 4 then (((95589:ℚ)/(1000000)), ((-409433:ℚ)/(1000000))) else if n = 5 then (((-4802:ℚ)/(15625)), ((-99119:ℚ)/(500000))) else if n = 6 then (((-74159:ℚ)/(250000)), ((136007:ℚ)/(1000000))) else if n = 7 then (((-42809:ℚ)/(500000)), ((283719:ℚ)/(1000000))) else if n = 8 then (((116453:ℚ)/(1000000)), ((123251:ℚ)/(500000))) else if n = 9 then (((112231:ℚ)/(500000)), ((4693:ℚ)/(40000))) else if n = 10 then (((235997:ℚ)/(1000000)), ((-23163:ℚ)/(1000000))) else if n = 11 then (((181573:ℚ)/(1000000)), ((-32547:ℚ)/(250000))) else if n = 12 then (((47933:ℚ)/(500000)), ((-23579:ℚ)/(125000))) else if n = 13 then (((3013:ℚ)/(500000)), ((-10059:ℚ)/(50000))) else if n = 14 then (((-70857:ℚ)/(1000000)), ((-178621:ℚ)/(1000000))) else if n = 15 then (((-31603:ℚ)/(250000)), ((-5351:ℚ)/(40000))) else if n = 16 then (((-317:ℚ)/(2000)), ((-78277:ℚ)/(1000000))) else if n = 17 then (((-16887:ℚ)/(100000)), ((-5317:ℚ)/(250000))) else if n = 18 then (((-161303:ℚ)/(1000000)), ((7717:ℚ)/(250000))) else if n = 19 then (((-140357:ℚ)/(1000000)), ((2969:ℚ)/(40000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-89479:ℚ)/(200000)), ((93871:ℚ)/(200000))) else if n = 3 then (((31447:ℚ)/(62500)), ((5309:ℚ)/(500000))) else if n = 4 then (((-5033:ℚ)/(250000)), ((-419961:ℚ)/(1000000))) else if n = 5 then (((-177129:ℚ)/(500000)), ((-90831:ℚ)/(1000000))) else if n = 6 then (((-230091:ℚ)/(1000000)), ((115703:ℚ)/(500000))) else if n = 7 then (((7109:ℚ)/(250000)), ((73747:ℚ)/(250000))) else if n = 8 then (((206113:ℚ)/(1000000)), ((89221:ℚ)/(500000))) else if n = 9 then (((253049:ℚ)/(1000000)), ((10683:ℚ)/(1000000))) else if n = 10 then (((201117:ℚ)/(1000000)), ((-12563:ℚ)/(100000))) else if n = 11 then (((5051:ℚ)/(50000)), ((-199281:ℚ)/(1000000))) else if n = 12 then (((-5667:ℚ)/(1000000)), ((-211519:ℚ)/(1000000))) else if n = 13 then (((-46743:ℚ)/(500000)), ((-89121:ℚ)/(500000))) else if n = 14 then (((-18897:ℚ)/(125000)), ((-59313:ℚ)/(500000))) else if n = 15 then (((-44321:ℚ)/(250000)), ((-24731:ℚ)/(500000))) else if n = 16 then (((-35193:ℚ)/(200000)), ((16907:ℚ)/(1000000))) else if n = 17 then (((-76947:ℚ)/(500000)), ((14541:ℚ)/(200000))) else if n = 18 then (((-29557:ℚ)/(250000)), ((11399:ℚ)/(100000))) else if n = 19 then (((-2359:ℚ)/(31250)), ((139681:ℚ)/(1000000))) else (0,0)) n else (0,0)) else (if k = 0 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((394293:ℚ)/(1000000)), ((-376609:ℚ)/(1000000))) else if n = 3 then (((6777:ℚ)/(50000)), ((-178787:ℚ)/(500000))) else if n = 4 then (((13633:ℚ)/(1000000)), ((-296989:ℚ)/(1000000))) else if n = 5 then (((-48489:ℚ)/(1000000)), ((-119857:ℚ)/(500000))) else if n = 6 then (((-81223:ℚ)/(1000000)), ((-38407:ℚ)/(200000))) else if n = 7 then (((-49137:ℚ)/(500000)), ((-153421:ℚ)/(1000000))) else if n = 8 then (((-53237:ℚ)/(500000)), ((-30559:ℚ)/(250000))) else if n = 9 then (((-6843:ℚ)/(62500)), ((-24233:ℚ)/(250000))) else if n = 10 then (((-54699:ℚ)/(500000)), ((-76257:ℚ)/(1000000))) else if n = 11 then (((-53717:ℚ)/(500000)), ((-29619:ℚ)/(500000))) else if n = 12 then (((-26087:ℚ)/(250000)), ((-4513:ℚ)/(100000))) else if n = 13 then (((-100613:ℚ)/(1000000)), ((-33359:ℚ)/(1000000))) else if n = 14 then (((-96529:ℚ)/(1000000)), ((-11741:ℚ)/(500000))) else if n = 15 then (((-1442:ℚ)/(15625)), ((-15153:ℚ)/(1000000))) else if n = 16 then (((-88017:ℚ)/(1000000)), ((-4049:ℚ)/(500000))) else if n = 17 then (((-20949:ℚ)/(250000)), ((-2101:ℚ)/(1000000))) else if n = 18 then (((-19919:ℚ)/(250000)), ((1507:ℚ)/(500000))) else if n = 19 then (((-75689:ℚ)/(1000000)), ((7387:ℚ)/(1000000))) else (0,0)) n else if k = 1 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((84617:ℚ)/(250000)), ((-213741:ℚ)/(500000))) else if n = 3 then (((6793:ℚ)/(125000)), ((-9463:ℚ)/(25000))) else if n = 4 then (((-3409:ℚ)/(50000)), ((-289379:ℚ)/(1000000))) else if n = 5 then (((-60917:ℚ)/(500000)), ((-212063:ℚ)/(1000000))) else if n = 6 then (((-143417:ℚ)/(1000000)), ((-151349:ℚ)/(1000000))) else if n = 7 then (((-74569:ℚ)/(500000)), ((-5233:ℚ)/(50000))) else if n = 8 then (((-73391:ℚ)/(500000)), ((-68801:ℚ)/(1000000))) else if n = 9 then (((-35081:ℚ)/(250000)), ((-41143:ℚ)/(1000000))) else if n = 10 then (((-131891:ℚ)/(1000000)), ((-1231:ℚ)/(62500))) else if n = 11 then (((-122647:ℚ)/(1000000)), ((-597:ℚ)/(200000))) else if n = 12 then (((-56621:ℚ)/(500000)), ((63:ℚ)/(6250))) else if n = 13 then (((-20807:ℚ)/(200000)), ((10157:ℚ)/(500000))) else if n = 14 then (((-4761:ℚ)/(50000)), ((28329:ℚ)/(1000000))) else if n = 15 then (((-21723:ℚ)/(250000)), ((34591:ℚ)/(1000000))) else if n = 16 then (((-19773:ℚ)/(250000)), ((39459:ℚ)/(1000000))) else if n = 17 then (((-17957:ℚ)/(250000)), ((43209:ℚ)/(1000000))) else if n = 18 then (((-16271:ℚ)/(250000)), ((2303:ℚ)/(50000))) else if n = 19 then (((-58837:ℚ)/(1000000)), ((48183:ℚ)/(1000000))) else (0,0)) n else if k = 2 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((69037:ℚ)/(250000)), ((-470153:ℚ)/(1000000))) else if n = 3 then (((-5893:ℚ)/(200000)), ((-76253:ℚ)/(200000))) else if n = 4 then (((-72393:ℚ)/(500000)), ((-129833:ℚ)/(500000))) else if n = 5 then (((-36533:ℚ)/(200000)), ((-162629:ℚ)/(1000000))) else if n = 6 then (((-18739:ℚ)/(100000)), ((-45717:ℚ)/(500000))) else if n = 7 then (((-177697:ℚ)/(1000000)), ((-20123:ℚ)/(500000))) else if n = 8 then (((-81033:ℚ)/(500000)), ((-909:ℚ)/(250000))) else if n = 9 then (((-9031:ℚ)/(62500)), ((4493:ℚ)/(200000))) else if n = 10 then (((-25381:ℚ)/(200000)), ((40969:ℚ)/(1000000))) else if n = 11 then (((-110189:ℚ)/(1000000)), ((53941:ℚ)/(1000000))) else if n = 12 then (((-94737:ℚ)/(1000000)), ((62851:ℚ)/(1000000))) else if n = 13 then (((-40337:ℚ)/(500000)), ((68757:ℚ)/(1000000))) else if n = 14 then (((-33997:ℚ)/(500000)), ((7243:ℚ)/(100000))) else if n = 15 then (((-3539:ℚ)/(62500)), ((37217:ℚ)/(500000))) else if n = 16 then (((-726:ℚ)/(15625)), ((7519:ℚ)/(100000))) else if n = 17 then (((-1169:ℚ)/(31250)), ((75013:ℚ)/(1000000))) else if n = 18 then (((-14671:ℚ)/(500000)), ((37069:ℚ)/(500000))) else if n = 19 then (((-5541:ℚ)/(250000)), ((72747:ℚ)/(1000000))) else (0,0)) n else if k = 3 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((20853:ℚ)/(100000)), ((-503803:ℚ)/(1000000))) else if n = 3 then (((-111857:ℚ)/(1000000)), ((-365677:ℚ)/(1000000))) else if n = 4 then (((-210333:ℚ)/(1000000)), ((-210119:ℚ)/(1000000))) else if n = 5 then (((-224733:ℚ)/(1000000)), ((-96489:ℚ)/(1000000))) else if n = 6 then (((-41511:ℚ)/(200000)), ((-19903:ℚ)/(1000000))) else if n = 7 then (((-1123:ℚ)/(6250)), ((30187:ℚ)/(1000000))) else if n = 8 then (((-149721:ℚ)/(1000000)), ((62149:ℚ)/(1000000))) else if n = 9 then (((-12121:ℚ)/(100000)), ((20451:ℚ)/(250000))) else if n = 10 then (((-47739:ℚ)/(500000)), ((46549:ℚ)/(500000))) else if n = 11 then (((-7287:ℚ)/(100000)), ((98697:ℚ)/(1000000))) else if n = 12 then (((-53311:ℚ)/(1000000)), ((20083:ℚ)/(200000))) else if n = 13 then (((-7309:ℚ)/(200000)), ((199:ℚ)/(2000))) else if n = 14 then (((-11131:ℚ)/(500000)), ((96817:ℚ)/(1000000))) else if n = 15 then (((-10149:ℚ)/(1000000)), ((92971:ℚ)/(1000000))) else if n = 16 then (((11:ℚ)/(125000)), ((88387:ℚ)/(1000000))) else if n = 17 then (((1741:ℚ)/(200000)), ((83369:ℚ)/(1000000))) else if n = 18 then (((3187:ℚ)/(200000)), ((19531:ℚ)/(250000))) else if n = 19 then (((879:ℚ)/(40000)), ((18201:ℚ)/(250000))) else (0,0)) n else if k = 4 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((13691:ℚ)/(100000)), ((-263893:ℚ)/(500000))) else if n = 3 then (((-188871:ℚ)/(1000000)), ((-166253:ℚ)/(500000))) else if n = 4 then (((-129907:ℚ)/(500000)), ((-72261:ℚ)/(500000))) else if n = 5 then (((-60929:ℚ)/(250000)), ((-10219:ℚ)/(500000))) else if n = 6 then (((-201351:ℚ)/(1000000)), ((54157:ℚ)/(1000000))) else if n = 7 then (((-15479:ℚ)/(100000)), ((19221:ℚ)/(200000))) else if n = 8 then (((-111851:ℚ)/(1000000)), ((58669:ℚ)/(500000))) else if n = 9 then (((-18723:ℚ)/(250000)), ((62799:ℚ)/(500000))) else if n = 10 then (((-22079:ℚ)/(500000)), ((12583:ℚ)/(100000))) else if n = 11 then (((-19111:ℚ)/(1000000)), ((24237:ℚ)/(200000))) else if n = 12 then (((1013:ℚ)/(1000000)), ((28421:ℚ)/(250000))) else if n = 13 then (((531:ℚ)/(31250)), ((26157:ℚ)/(250000))) else if n = 14 then (((3691:ℚ)/(125000)), ((94853:ℚ)/(1000000))) else if n = 15 then (((39231:ℚ)/(1000000)), ((2653:ℚ)/(31250))) else if n = 16 then (((46613:ℚ)/(1000000)), ((9387:ℚ)/(125000))) else if n = 17 then (((52097:ℚ)/(1000000)), ((32833:ℚ)/(500000))) else if n = 18 then (((56033:ℚ)/(1000000)), ((56723:ℚ)/(1000000))) else if n = 19 then (((58711:ℚ)/(1000000)), ((9667:ℚ)/(200000))) else (0,0)) n else if k = 5 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((62663:ℚ)/(1000000)), ((-270821:ℚ)/(500000))) else if n = 3 then (((-256803:ℚ)/(1000000)), ((-141673:ℚ)/(500000))) else if n = 4 then (((-289451:ℚ)/(1000000)), ((-67887:ℚ)/(1000000))) else if n = 5 then (((-47533:ℚ)/(200000)), ((57713:ℚ)/(1000000))) else if n = 6 then (((-84783:ℚ)/(500000)), ((15167:ℚ)/(125000))) else if n = 7 then (((-427:ℚ)/(4000)), ((2953:ℚ)/(20000))) else if n = 8 then (((-858:ℚ)/(15625)), ((152523:ℚ)/(1000000))) else if n = 9 then (((-14343:ℚ)/(1000000)), ((72763:ℚ)/(500000))) else if n = 10 then (((8181:ℚ)/(500000)), ((26469:ℚ)/(200000))) else if n = 11 then (((487:ℚ)/(12500)), ((116331:ℚ)/(1000000))) else if n = 12 then (((13773:ℚ)/(250000)), ((12431:ℚ)/(125000))) else if n = 13 then (((33077:ℚ)/(500000)), ((4141:ℚ)/(50000))) else if n = 14 then (((73281:ℚ)/(1000000)), ((1048:ℚ)/(15625))) else if n = 15 then (((77381:ℚ)/(1000000)), ((52521:ℚ)/(1000000))) else if n = 16 then (((1237:ℚ)/(15625)), ((39299:ℚ)/(1000000))) else if n = 17 then (((19801:ℚ)/(250000)), ((27437:ℚ)/(1000000))) else if n = 18 then (((38961:ℚ)/(500000)), ((16889:ℚ)/(1000000))) else if n = 19 then (((18917:ℚ)/(250000)), ((7583:ℚ)/(1000000))) else (0,0)) n else if k = 6 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-6393:ℚ)/(500000)), ((-109021:ℚ)/(200000))) else if n = 3 then (((-312387:ℚ)/(1000000)), ((-110281:ℚ)/(500000))) else if n = 4 then (((-296979:ℚ)/(1000000)), ((6967:ℚ)/(500000))) else if n = 5 then (((-207201:ℚ)/(1000000)), ((25987:ℚ)/(200000))) else if n = 6 then (((-116239:ℚ)/(1000000)), ((1731:ℚ)/(10000))) else if n = 7 then (((-8549:ℚ)/(200000)), ((22139:ℚ)/(125000))) else if n = 8 then (((2847:ℚ)/(250000)), ((80853:ℚ)/(500000))) else if n = 9 then (((48931:ℚ)/(1000000)), ((137801:ℚ)/(1000000))) else if n = 10 then (((73473:ℚ)/(1000000)), ((55643:ℚ)/(500000))) else if n = 11 then (((1103:ℚ)/(12500)), ((85231:ℚ)/(1000000))) else if n = 12 then (((95841:ℚ)/(1000000)), ((1223:ℚ)/(20000))) else if n = 13 then (((19657:ℚ)/(200000)), ((9923:ℚ)/(250000))) else if n = 14 then (((1517:ℚ)/(15625)), ((5259:ℚ)/(250000))) else if n = 15 then (((93381:ℚ)/(1000000)), ((5113:ℚ)/(1000000))) else if n = 16 then (((87997:ℚ)/(1000000)), ((-331:ℚ)/(40000))) else if n = 17 then (((81553:ℚ)/(1000000)), ((-19369:ℚ)/(1000000))) else if n = 18 then (((74489:ℚ)/(1000000)), ((-28433:ℚ)/(1000000))) else if n = 19 then (((33567:ℚ)/(500000)), ((-8931:ℚ)/(250000))) else (0,0)) n else if k = 7 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-8799:ℚ)/(100000)), ((-538109:ℚ)/(1000000))) else if n = 3 then (((-7059:ℚ)/(20000)), ((-36793:ℚ)/(250000))) else if n = 4 then (((-8807:ℚ)/(31250)), ((9469:ℚ)/(100000))) else if n = 5 then (((-77727:ℚ)/(500000)), ((188811:ℚ)/(1000000))) else if n = 6 then (((-3009:ℚ)/(62500)), ((25359:ℚ)/(125000))) else if n = 7 then (((27653:ℚ)/(1000000)), ((90043:ℚ)/(500000))) else if n = 8 then (((37873:ℚ)/(500000)), ((3583:ℚ)/(25000))) else if n = 9 then (((102907:ℚ)/(1000000)), ((103891:ℚ)/(1000000))) else if n = 10 then (((4611:ℚ)/(40000)), ((419:ℚ)/(6250))) else if n = 11 then (((117611:ℚ)/(1000000)), ((34901:ℚ)/(1000000))) else if n = 12 then (((113401:ℚ)/(1000000)), ((8057:ℚ)/(1000000))) else if n = 13 then (((52557:ℚ)/(500000)), ((-6827:ℚ)/(500000))) else if n = 14 then (((9447:ℚ)/(100000)), ((-1229:ℚ)/(40000))) else if n = 15 then (((20663:ℚ)/(250000)), ((-43759:ℚ)/(1000000))) else if n = 16 then (((70453:ℚ)/(1000000)), ((-53369:ℚ)/(1000000))) else if n = 17 then (((58409:ℚ)/(1000000)), ((-1503:ℚ)/(25000))) else if n = 18 then (((46849:ℚ)/(1000000)), ((-12903:ℚ)/(200000))) else if n = 19 then (((35983:ℚ)/(1000000)), ((-16749:ℚ)/(250000))) else (0,0)) n else if k = 8 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-32301:ℚ)/(200000)), ((-130197:ℚ)/(250000))) else if n = 3 then (((-188271:ℚ)/(500000)), ((-33353:ℚ)/(500000))) else if n = 4 then (((-245143:ℚ)/(1000000)), ((84107:ℚ)/(500000))) else if n = 5 then (((-87739:ℚ)/(1000000)), ((57073:ℚ)/(250000))) else if n = 6 then (((26067:ℚ)/(1000000)), ((20687:ℚ)/(100000))) else if n = 7 then (((18783:ℚ)/(200000)), ((78063:ℚ)/(500000))) else if n = 8 then (((12719:ℚ)/(100000)), ((100501:ℚ)/(1000000))) else if n = 9 then (((8583:ℚ)/(62500)), ((50239:ℚ)/(1000000))) else if n = 10 then (((133059:ℚ)/(1000000)), ((4413:ℚ)/(500000))) else if n = 11 then (((60223:ℚ)/(500000)), ((-23303:ℚ)/(1000000))) else if n = 12 then (((103523:ℚ)/(1000000)), ((-9397:ℚ)/(200000))) else if n = 13 then (((42441:ℚ)/(500000)), ((-12697:ℚ)/(200000))) else if n = 14 then (((66139:ℚ)/(1000000)), ((-74123:ℚ)/(1000000))) else if n = 15 then (((6033:ℚ)/(125000)), ((-16021:ℚ)/(200000))) else if n = 16 then (((6359:ℚ)/(200000)), ((-20617:ℚ)/(250000))) else if n = 17 then (((17007:ℚ)/(1000000)), ((-41039:ℚ)/(500000))) else if n = 18 then (((797:ℚ)/(200000)), ((-4977:ℚ)/(62500))) else if n = 19 then (((-7291:ℚ)/(1000000)), ((-37849:ℚ)/(500000))) else (0,0)) n else if k = 9 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-115961:ℚ)/(500000)), ((-246737:ℚ)/(500000))) else if n = 3 then (((-382029:ℚ)/(1000000)), ((2121:ℚ)/(125000))) else if n = 4 then (((-94869:ℚ)/(500000)), ((22889:ℚ)/(100000))) else if n = 5 then (((-11011:ℚ)/(1000000)), ((244323:ℚ)/(1000000))) else if n = 6 then (((48483:ℚ)/(500000)), ((92293:ℚ)/(500000))) else if n = 7 then (((146131:ℚ)/(1000000)), ((6801:ℚ)/(62500))) else if n = 8 then (((3139:ℚ)/(20000)), ((10137:ℚ)/(250000))) else if n = 9 then (((145653:ℚ)/(1000000)), ((-12959:ℚ)/(1000000))) else if n = 10 then (((123119:ℚ)/(1000000)), ((-51227:ℚ)/(1000000))) else if n = 11 then (((48053:ℚ)/(500000)), ((-76249:ℚ)/(1000000))) else if n = 12 then (((34299:ℚ)/(500000)), ((-90659:ℚ)/(1000000))) else if n = 13 then (((21399:ℚ)/(500000)), ((-96973:ℚ)/(1000000))) else if n = 14 then (((9903:ℚ)/(500000)), ((-97347:ℚ)/(1000000))) else if n = 15 then (((61:ℚ)/(1000000)), ((-46761:ℚ)/(500000))) else if n = 16 then (((-2049:ℚ)/(125000)), ((-21713:ℚ)/(250000))) else if n = 17 then (((-29711:ℚ)/(1000000)), ((-3919:ℚ)/(50000))) else if n = 18 then (((-1607:ℚ)/(40000)), ((-68871:ℚ)/(1000000))) else if n = 19 then (((-48109:ℚ)/(1000000)), ((-29449:ℚ)/(500000))) else (0,0)) n else if k = 10 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-297889:ℚ)/(1000000)), ((-114173:ℚ)/(250000))) else if n = 3 then (((-184573:ℚ)/(500000)), ((49913:ℚ)/(500000))) else if n = 4 then (((-749:ℚ)/(6250)), ((272083:ℚ)/(1000000))) else if n = 5 then (((66847:ℚ)/(1000000)), ((235257:ℚ)/(1000000))) else if n = 6 then (((77773:ℚ)/(500000)), ((138851:ℚ)/(1000000))) else if n = 7 then (((176491:ℚ)/(1000000)), ((45231:ℚ)/(1000000))) else if n = 8 then (((9997:ℚ)/(62500)), ((-26317:ℚ)/(1000000))) else if n = 9 then (((1263:ℚ)/(10000)), ((-36847:ℚ)/(500000))) else if n = 10 then (((43763:ℚ)/(500000)), ((-50303:ℚ)/(500000))) else if n = 11 then (((25041:ℚ)/(500000)), ((-13999:ℚ)/(125000))) else if n = 12 then (((683:ℚ)/(40000)), ((-56199:ℚ)/(500000))) else if n = 13 then (((-161:ℚ)/(15625)), ((-13187:ℚ)/(125000))) else if n = 14 then (((-15959:ℚ)/(500000)), ((-3763:ℚ)/(40000))) else if n = 15 then (((-301:ℚ)/(6250)), ((-80169:ℚ)/(1000000))) else if n = 16 then (((-59667:ℚ)/(1000000)), ((-65207:ℚ)/(1000000))) else if n = 17 then (((-33571:ℚ)/(500000)), ((-50181:ℚ)/(1000000))) else if n = 18 then (((-891:ℚ)/(12500)), ((-35729:ℚ)/(1000000))) else if n = 19 then (((-909:ℚ)/(12500)), ((-1391:ℚ)/(62500))) else (0,0)) n else if k = 11 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-17907:ℚ)/(50000)), ((-411147:ℚ)/(1000000))) else if n = 3 then (((-338513:ℚ)/(1000000)), ((44471:ℚ)/(250000))) else if n = 4 then (((-40789:ℚ)/(1000000)), ((147247:ℚ)/(500000))) else if n = 5 then (((137839:ℚ)/(1000000)), ((101013:ℚ)/(500000))) else if n = 6 then (((48591:ℚ)/(250000)), ((3019:ℚ)/(40000))) else if n = 7 then (((90227:ℚ)/(500000)), ((-12559:ℚ)/(500000))) else if n = 8 then (((27137:ℚ)/(200000)), ((-17739:ℚ)/(200000))) else if n = 9 then (((82947:ℚ)/(1000000)), ((-4817:ℚ)/(40000))) else if n = 10 then (((33697:ℚ)/(1000000)), ((-129023:ℚ)/(1000000))) else if n = 11 then (((-3621:ℚ)/(500000)), ((-122467:ℚ)/(1000000))) else if n = 12 then (((-1929:ℚ)/(50000)), ((-53471:ℚ)/(500000))) else if n = 13 then (((-30377:ℚ)/(500000)), ((-4343:ℚ)/(50000))) else if n = 14 then (((-14991:ℚ)/(200000)), ((-32599:ℚ)/(500000))) else if n = 15 then (((-20649:ℚ)/(250000)), ((-10967:ℚ)/(250000))) else if n = 16 then (((-4253:ℚ)/(50000)), ((-1201:ℚ)/(50000))) else if n = 17 then (((-41793:ℚ)/(500000)), ((-6297:ℚ)/(1000000))) else if n = 18 then (((-79221:ℚ)/(1000000)), ((141:ℚ)/(15625))) else if n = 19 then (((-72833:ℚ)/(1000000)), ((5471:ℚ)/(250000))) else (0,0)) n else if k = 12 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-411519:ℚ)/(1000000)), ((-357713:ℚ)/(1000000))) else if n = 3 then (((-291603:ℚ)/(1000000)), ((247389:ℚ)/(1000000))) else if n = 4 then (((41377:ℚ)/(1000000)), ((294411:ℚ)/(1000000))) else if n = 5 then (((12167:ℚ)/(62500)), ((148043:ℚ)/(1000000))) else if n = 6 then (((26061:ℚ)/(125000)), ((251:ℚ)/(100000))) else if n = 7 then (((39357:ℚ)/(250000)), ((-9171:ℚ)/(100000))) else if n = 8 then (((17657:ℚ)/(200000)), ((-8497:ℚ)/(62500))) else if n = 9 then (((2979:ℚ)/(125000)), ((-9017:ℚ)/(62500))) else if n = 10 then (((-27153:ℚ)/(1000000)), ((-65279:ℚ)/(500000))) else if n = 11 then (((-15733:ℚ)/(250000)), ((-10531:ℚ)/(100000))) else if n = 12 then (((-849:ℚ)/(10000)), ((-75611:ℚ)/(1000000))) else if n = 13 then (((-23891:ℚ)/(250000)), ((-45863:ℚ)/(1000000))) else if n = 14 then (((-12199:ℚ)/(125000)), ((-743:ℚ)/(40000))) else if n = 15 then (((-9339:ℚ)/(100000)), ((4989:ℚ)/(1000000))) else if n = 16 then (((-42481:ℚ)/(500000)), ((12183:ℚ)/(500000))) else if n = 17 then (((-73903:ℚ)/(1000000)), ((9889:ℚ)/(250000))) else if n = 18 then (((-61419:ℚ)/(1000000)), ((10169:ℚ)/(200000))) else if n = 19 then (((-4841:ℚ)/(100000)), ((58651:ℚ)/(1000000))) else (0,0)) n else if k = 13 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-228501:ℚ)/(500000)), ((-37177:ℚ)/(125000))) else if n = 3 then (((-14417:ℚ)/(62500)), ((152499:ℚ)/(500000))) else if n = 4 then (((120383:ℚ)/(1000000)), ((271841:ℚ)/(1000000))) else if n = 5 then (((57877:ℚ)/(250000)), ((78853:ℚ)/(1000000))) else if n = 6 then (((49031:ℚ)/(250000)), ((-70773:ℚ)/(1000000))) else if n = 7 then (((110857:ℚ)/(1000000)), ((-72293:ℚ)/(500000))) else if n = 8 then (((12917:ℚ)/(500000)), ((-160031:ℚ)/(1000000))) else if n = 9 then (((-39811:ℚ)/(1000000)), ((-4397:ℚ)/(31250))) else if n = 10 then (((-41173:ℚ)/(500000)), ((-10489:ℚ)/(100000))) else if n = 11 then (((-13053:ℚ)/(125000)), ((-64393:ℚ)/(1000000))) else if n = 12 then (((-110679:ℚ)/(1000000)), ((-12993:ℚ)/(500000))) else if n = 13 then (((-26443:ℚ)/(250000)), ((6941:ℚ)/(1000000))) else if n = 14 then (((-46833:ℚ)/(500000)), ((2069:ℚ)/(62500))) else if n = 15 then (((-77453:ℚ)/(1000000)), ((52419:ℚ)/(1000000))) else if n = 16 then (((-29701:ℚ)/(500000)), ((1309:ℚ)/(20000))) else if n = 17 then (((-41119:ℚ)/(1000000)), ((18261:ℚ)/(250000))) else if n = 18 then (((-11829:ℚ)/(500000)), ((76143:ℚ)/(1000000))) else if n = 19 then (((-7679:ℚ)/(1000000)), ((3783:ℚ)/(50000))) else (0,0)) n else if k = 14 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-493717:ℚ)/(1000000)), ((-57853:ℚ)/(250000))) else if n = 3 then (((-3173:ℚ)/(20000)), ((173971:ℚ)/(500000))) else if n = 4 then (((190193:ℚ)/(1000000)), ((228507:ℚ)/(1000000))) else if n = 5 then (((244563:ℚ)/(1000000)), ((1563:ℚ)/(1000000))) else if n = 6 then (((158843:ℚ)/(1000000)), ((-27013:ℚ)/(200000))) else if n = 7 then (((23853:ℚ)/(500000)), ((-175837:ℚ)/(1000000))) else if n = 8 then (((-20511:ℚ)/(500000)), ((-156827:ℚ)/(1000000))) else if n = 9 then (((-9589:ℚ)/(100000)), ((-110399:ℚ)/(1000000))) else if n = 10 then (((-60191:ℚ)/(500000)), ((-7171:ℚ)/(125000))) else if n = 11 then (((-30589:ℚ)/(250000)), ((-8947:ℚ)/(1000000))) else if n = 12 then (((-1371:ℚ)/(12500)), ((14963:ℚ)/(500000))) else if n = 13 then (((-88751:ℚ)/(1000000)), ((28979:ℚ)/(500000))) else if n = 14 then (((-64247:ℚ)/(1000000)), ((75773:ℚ)/(1000000))) else if n = 15 then (((-19673:ℚ)/(500000)), ((16969:ℚ)/(200000))) else if n = 16 then (((-401:ℚ)/(25000)), ((86919:ℚ)/(1000000))) else if n = 17 then (((4517:ℚ)/(1000000)), ((837:ℚ)/(10000))) else if n = 18 then (((21791:ℚ)/(1000000)), ((38349:ℚ)/(500000))) else if n = 19 then (((17819:ℚ)/(500000)), ((3359:ℚ)/(50000))) else (0,0)) n else if k = 15 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-520959:ℚ)/(1000000)), ((-20121:ℚ)/(125000))) else if n = 3 then (((-78999:ℚ)/(1000000)), ((74831:ℚ)/(200000))) else if n = 4 then (((61369:ℚ)/(250000)), ((4193:ℚ)/(25000))) else if n = 5 then (((14531:ℚ)/(62500)), ((-75887:ℚ)/(1000000))) else if n = 6 then (((101381:ℚ)/(1000000)), ((-182197:ℚ)/(1000000))) else if n = 7 then (((-1129:ℚ)/(50000)), ((-180789:ℚ)/(1000000))) else if n = 8 then (((-25221:ℚ)/(250000)), ((-63443:ℚ)/(500000))) else if n = 9 then (((-33437:ℚ)/(250000)), ((-11823:ℚ)/(200000))) else if n = 10 then (((-16667:ℚ)/(125000)), ((2107:ℚ)/(1000000))) else if n = 11 then (((-56341:ℚ)/(500000)), ((24259:ℚ)/(500000))) else if n = 12 then (((-2567:ℚ)/(31250)), ((39299:ℚ)/(500000))) else if n = 13 then (((-48883:ℚ)/(1000000)), ((18811:ℚ)/(200000))) else if n = 14 then (((-8671:ℚ)/(500000)), ((48909:ℚ)/(500000))) else if n = 15 then (((1253:ℚ)/(125000)), ((18597:ℚ)/(200000))) else if n = 16 then (((32129:ℚ)/(1000000)), ((4117:ℚ)/(50000))) else if n = 17 then (((48741:ℚ)/(1000000)), ((68193:ℚ)/(1000000))) else if n = 18 then (((60159:ℚ)/(1000000)), ((6541:ℚ)/(125000))) else if n = 19 then (((66949:ℚ)/(1000000)), ((36069:ℚ)/(1000000))) else (0,0)) n else if k = 16 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-107641:ℚ)/(200000)), ((-17487:ℚ)/(200000))) else if n = 3 then (((89:ℚ)/(20000)), ((382377:ℚ)/(1000000))) else if n = 4 then (((282009:ℚ)/(1000000)), ((47061:ℚ)/(500000))) else if n = 5 then (((196547:ℚ)/(1000000)), ((-72771:ℚ)/(500000))) else if n = 6 then (((15519:ℚ)/(500000)), ((-206181:ℚ)/(1000000))) else if n = 7 then (((-89489:ℚ)/(1000000)), ((-79351:ℚ)/(500000))) else if n = 8 then (((-143547:ℚ)/(1000000)), ((-75313:ℚ)/(1000000))) else if n = 9 then (((-14619:ℚ)/(100000)), ((3403:ℚ)/(1000000))) else if n = 10 then (((-11851:ℚ)/(100000)), ((61143:ℚ)/(1000000))) else if n = 11 then (((-4849:ℚ)/(62500)), ((23759:ℚ)/(250000))) else if n = 12 then (((-17367:ℚ)/(500000)), ((108253:ℚ)/(1000000))) else if n = 13 then (((3569:ℚ)/(1000000)), ((105939:ℚ)/(1000000))) else if n = 14 then (((34283:ℚ)/(1000000)), ((2331:ℚ)/(25000))) else if n = 15 then (((14131:ℚ)/(250000)), ((74509:ℚ)/(1000000))) else if n = 16 then (((70669:ℚ)/(1000000)), ((13271:ℚ)/(250000))) else if n = 17 then (((77729:ℚ)/(1000000)), ((3137:ℚ)/(100000))) else if n = 18 then (((1234:ℚ)/(15625)), ((10953:ℚ)/(1000000))) else if n = 19 then (((37853:ℚ)/(500000)), ((-7193:ℚ)/(1000000))) else (0,0)) n else if k = 17 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-136281:ℚ)/(250000)), ((-191:ℚ)/(15625))) else if n = 3 then (((17537:ℚ)/(200000)), ((372213:ℚ)/(1000000))) else if n = 4 then (((297001:ℚ)/(1000000)), ((2667:ℚ)/(200000))) else if n = 5 then (((17551:ℚ)/(125000)), ((-200247:ℚ)/(1000000))) else if n = 6 then (((-2703:ℚ)/(62500)), ((-20397:ℚ)/(100000))) else if n = 7 then (((-71507:ℚ)/(500000)), ((-1411:ℚ)/(12500))) else if n = 8 then (((-80869:ℚ)/(500000)), ((-109:ℚ)/(10000))) else if n = 9 then (((-130853:ℚ)/(1000000)), ((32637:ℚ)/(500000))) else if n = 10 then (((-4937:ℚ)/(62500)), ((1343:ℚ)/(12500))) else if n = 11 then (((-12491:ℚ)/(500000)), ((7507:ℚ)/(62500))) else if n = 12 then (((527:ℚ)/(25000)), ((111717:ℚ)/(1000000))) else if n = 13 then (((27551:ℚ)/(500000)), ((1811:ℚ)/(20000))) else if n = 14 then (((76577:ℚ)/(1000000)), ((15821:ℚ)/(250000))) else if n = 15 then (((21711:ℚ)/(250000)), ((17353:ℚ)/(500000))) else if n = 16 then (((8803:ℚ)/(100000)), ((99:ℚ)/(12500))) else if n = 17 then (((4121:ℚ)/(50000)), ((-7629:ℚ)/(500000))) else if n = 18 then (((1127:ℚ)/(15625)), ((-33981:ℚ)/(1000000))) else if n = 19 then (((29479:ℚ)/(500000)), ((-1501:ℚ)/(31250))) else (0,0)) n else if k = 18 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-33849:ℚ)/(62500)), ((63221:ℚ)/(1000000))) else if n = 3 then (((166703:ℚ)/(1000000)), ((43019:ℚ)/(125000))) else if n = 4 then (((72327:ℚ)/(250000)), ((-6847:ℚ)/(100000))) else if n = 5 then (((34923:ℚ)/(500000)), ((-117191:ℚ)/(500000))) else if n = 6 then (((-2801:ℚ)/(25000)), ((-35169:ℚ)/(200000))) else if n = 7 then (((-3503:ℚ)/(20000)), ((-2007:ℚ)/(40000))) else if n = 8 then (((-30471:ℚ)/(200000)), ((55371:ℚ)/(1000000))) else if n = 9 then (((-90651:ℚ)/(1000000)), ((114741:ℚ)/(1000000))) else if n = 10 then (((-2877:ℚ)/(125000)), ((16419:ℚ)/(125000))) else if n = 11 then (((4157:ℚ)/(125000)), ((14761:ℚ)/(125000))) else if n = 12 then (((71793:ℚ)/(1000000)), ((88151:ℚ)/(1000000))) else if n = 13 then (((92449:ℚ)/(1000000)), ((51851:ℚ)/(1000000))) else if n = 14 then (((24507:ℚ)/(250000)), ((2013:ℚ)/(125000))) else if n = 15 then (((46153:ℚ)/(500000)), ((-15031:ℚ)/(1000000))) else if n = 16 then (((79009:ℚ)/(1000000)), ((-19809:ℚ)/(500000))) else if n = 17 then (((61347:ℚ)/(1000000)), ((-57117:ℚ)/(1000000))) else if n = 18 then (((523:ℚ)/(12500)), ((-2121:ℚ)/(31250))) else if n = 19 then (((5587:ℚ)/(250000)), ((-72689:ℚ)/(1000000))) else (0,0)) n else if k = 19 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-131913:ℚ)/(250000)), ((137453:ℚ)/(1000000))) else if n = 3 then (((47541:ℚ)/(200000)), ((299543:ℚ)/(1000000))) else if n = 4 then (((259517:ℚ)/(1000000)), ((-29009:ℚ)/(200000))) else if n = 5 then (((-789:ℚ)/(100000)), ((-244441:ℚ)/(1000000))) else if n = 6 then (((-83299:ℚ)/(500000)), ((-125379:ℚ)/(1000000))) else if n = 7 then (((-181091:ℚ)/(1000000)), ((10017:ℚ)/(500000))) else if n = 8 then (((-58499:ℚ)/(500000)), ((56101:ℚ)/(500000))) else if n = 9 then (((-33223:ℚ)/(1000000)), ((28481:ℚ)/(200000))) else if n = 10 then (((9439:ℚ)/(250000)), ((15987:ℚ)/(125000))) else if n = 11 then (((8399:ℚ)/(100000)), ((89421:ℚ)/(1000000))) else if n = 12 then (((21027:ℚ)/(200000)), ((43257:ℚ)/(1000000))) else if n = 13 then (((26499:ℚ)/(250000)), ((-49:ℚ)/(250000))) else if n = 14 then (((46399:ℚ)/(500000)), ((-35459:ℚ)/(1000000))) else if n = 15 then (((35673:ℚ)/(500000)), ((-12093:ℚ)/(200000))) else if n = 16 then (((46309:ℚ)/(1000000)), ((-75283:ℚ)/(1000000))) else if n = 17 then (((10549:ℚ)/(500000)), ((-40561:ℚ)/(500000))) else if n = 18 then (((-409:ℚ)/(200000)), ((-39853:ℚ)/(500000))) else if n = 19 then (((-21791:ℚ)/(1000000)), ((-72859:ℚ)/(1000000))) else (0,0)) n else if k = 20 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-125899:ℚ)/(250000)), ((26131:ℚ)/(125000))) else if n = 3 then (((148639:ℚ)/(500000)), ((240531:ℚ)/(1000000))) else if n = 4 then (((13119:ℚ)/(62500)), ((-210541:ℚ)/(1000000))) else if n = 5 then (((-5301:ℚ)/(62500)), ((-229391:ℚ)/(1000000))) else if n = 6 then (((-19999:ℚ)/(100000)), ((-7373:ℚ)/(125000))) else if n = 7 then (((-39987:ℚ)/(250000)), ((87247:ℚ)/(1000000))) else if n = 8 then (((-12339:ℚ)/(200000)), ((29981:ℚ)/(200000))) else if n = 9 then (((30517:ℚ)/(1000000)), ((143009:ℚ)/(1000000))) else if n = 10 then (((90661:ℚ)/(1000000)), ((1528:ℚ)/(15625))) else if n = 11 then (((57887:ℚ)/(500000)), ((40579:ℚ)/(1000000))) else if n = 12 then (((1413:ℚ)/(12500)), ((-6051:ℚ)/(500000))) else if n = 13 then (((2883:ℚ)/(31250)), ((-1631:ℚ)/(31250))) else if n = 14 then (((6231:ℚ)/(100000)), ((-77371:ℚ)/(1000000))) else if n = 15 then (((7491:ℚ)/(250000)), ((-5537:ℚ)/(62500))) else if n = 16 then (((-27:ℚ)/(100000)), ((-44193:ℚ)/(500000))) else if n = 17 then (((-12873:ℚ)/(500000)), ((-79769:ℚ)/(1000000))) else if n = 18 then (((-22633:ℚ)/(500000)), ((-32819:ℚ)/(500000))) else if n = 19 then (((-5859:ℚ)/(100000)), ((-12121:ℚ)/(250000))) else (0,0)) n else if k = 21 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-234939:ℚ)/(500000)), ((34579:ℚ)/(125000))) else if n = 3 then (((85639:ℚ)/(250000)), ((169953:ℚ)/(1000000))) else if n = 4 then (((72129:ℚ)/(500000)), ((-64989:ℚ)/(250000))) else if n = 5 then (((-15303:ℚ)/(100000)), ((-95389:ℚ)/(500000))) else if n = 6 then (((-103987:ℚ)/(500000)), ((2981:ℚ)/(200000))) else if n = 7 then (((-114883:ℚ)/(1000000)), ((141411:ℚ)/(1000000))) else if n = 8 then (((2063:ℚ)/(500000)), ((162051:ℚ)/(1000000))) else if n = 9 then (((44229:ℚ)/(500000)), ((58219:ℚ)/(500000))) else if n = 10 then (((31169:ℚ)/(250000)), ((47313:ℚ)/(1000000))) else if n = 11 then (((30359:ℚ)/(250000)), ((-8709:ℚ)/(500000))) else if n = 12 then (((18719:ℚ)/(200000)), ((-64533:ℚ)/(1000000))) else if n = 13 then (((10953:ℚ)/(200000)), ((-1418:ℚ)/(15625))) else if n = 14 then (((7431:ℚ)/(500000)), ((-6139:ℚ)/(62500))) else if n = 15 then (((-4999:ℚ)/(250000)), ((-571:ℚ)/(6250))) else if n = 16 then (((-2923:ℚ)/(62500)), ((-3:ℚ)/(40))) else if n = 17 then (((-64543:ℚ)/(1000000)), ((-26741:ℚ)/(500000))) else if n = 18 then (((-73777:ℚ)/(1000000)), ((-30239:ℚ)/(1000000))) else if n = 19 then (((-75651:ℚ)/(1000000)), ((-311:ℚ)/(40000))) else (0,0)) n else if k = 22 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-53393:ℚ)/(125000)), ((84727:ℚ)/(250000))) else if n = 3 then (((185681:ℚ)/(500000)), ((91203:ℚ)/(1000000))) else if n = 4 then (((67593:ℚ)/(1000000)), ((-57903:ℚ)/(200000))) else if n = 5 then (((-8221:ℚ)/(40000)), ((-16571:ℚ)/(125000))) else if n = 6 then (((-37907:ℚ)/(200000)), ((86901:ℚ)/(1000000))) else if n = 7 then (((-52637:ℚ)/(1000000)), ((87213:ℚ)/(500000))) else if n = 8 then (((69243:ℚ)/(1000000)), ((14657:ℚ)/(100000))) else if n = 9 then (((12959:ℚ)/(100000)), ((67741:ℚ)/(1000000))) else if n = 10 then (((132713:ℚ)/(1000000)), ((-407:ℚ)/(31250))) else if n = 11 then (((99699:ℚ)/(1000000)), ((-14297:ℚ)/(200000))) else if n = 12 then (((3219:ℚ)/(62500)), ((-2027:ℚ)/(20000))) else if n = 13 then (((397:ℚ)/(125000)), ((-105949:ℚ)/(1000000))) else if n = 14 then (((-36631:ℚ)/(1000000)), ((-46171:ℚ)/(500000))) else if n = 15 then (((-8029:ℚ)/(125000)), ((-67977:ℚ)/(1000000))) else if n = 16 then (((-79251:ℚ)/(1000000)), ((-39137:ℚ)/(1000000))) else if n = 17 then (((-16633:ℚ)/(200000)), ((-10477:ℚ)/(1000000))) else if n = 18 then (((-78313:ℚ)/(1000000)), ((7493:ℚ)/(500000))) else if n = 19 then (((-67227:ℚ)/(1000000)), ((35553:ℚ)/(1000000))) else (0,0)) n else if k = 23 then (fun n => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((-188107:ℚ)/(500000)), ((394681:ℚ)/(1000000))) else if n = 3 then (((47789:ℚ)/(125000)), ((2017:ℚ)/(250000))) else if n = 4 then (((-2847:ℚ)/(200000)), ((-928:ℚ)/(3125))) else if n = 5 then (((-236909:ℚ)/(1000000)), ((-3037:ℚ)/(50000))) else if n = 6 then (((-147017:ℚ)/(1000000)), ((9241:ℚ)/(62500))) else if n = 7 then (((17481:ℚ)/(1000000)), ((90677:ℚ)/(500000))) else if n = 8 then (((24511:ℚ)/(200000)), ((106101:ℚ)/(1000000))) else if n = 9 then (((9131:ℚ)/(62500)), ((1543:ℚ)/(250000))) else if n = 10 then (((113099:ℚ)/(1000000)), ((-70647:ℚ)/(1000000))) else if n = 11 then (((13867:ℚ)/(250000)), ((-109423:ℚ)/(1000000))) else if n = 12 then (((-381:ℚ)/(125000)), ((-56823:ℚ)/(500000))) else if n = 13 then (((-49231:ℚ)/(1000000)), ((-93871:ℚ)/(1000000))) else if n = 14 then (((-39077:ℚ)/(500000)), ((-61327:ℚ)/(1000000))) else if n = 15 then (((-90083:ℚ)/(1000000)), ((-1571:ℚ)/(62500))) else if n = 16 then (((-87983:ℚ)/(1000000)), ((1691:ℚ)/(200000))) else if n = 17 then (((-4737:ℚ)/(62500)), ((35803:ℚ)/(1000000))) else if n = 18 then (((-287:ℚ)/(5000)), ((27671:ℚ)/(500000))) else if n = 19 then (((-9039:ℚ)/(250000)), ((8363:ℚ)/(125000))) else (0,0)) n else (0,0)); have hB1_tab : ∀ (ii kk : ℕ), ii < 2 → kk < 24 → BtabAll ii kk 1 = (1,0) := by intro ii kk hii hkk; interval_cases ii <;> interval_cases kk <;> (dsimp only [BtabAll]; decide +kernel)
  have hB1 : (BtabAll i.val kf.val) 1 = (1,0) := hB1_tab i.val kf.val i.isLt kf.isLt; have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 19 →
      ‖(n : ℂ)^(-((((if i.val = 0 then (5/8:ℚ) else (7/8:ℚ) : ℚ) : ℂ)) + ((((11/10:ℚ) + (kf.val:ℚ)/5 : ℚ) : ℂ)) * Complex.I)) -
        ((((BtabAll i.val kf.val n).1 : ℂ) + ((BtabAll i.val kf.val n).2 : ℂ) * Complex.I))‖ ≤ 1/1000 := by
    intro n hn2 hn19; have h := B_all_approx i kf ⟨n - 2, by omega⟩; have hsub : n - 2 + 2 = n := by omega
    dsimp only [BtabAll]; simpa [hsub] using h
  have hwnorm : ∀ a ∈ Finset.Icc 1 4, ‖((( (fun a => wOf j.val a) a).1 : ℂ) + (((fun a => wOf j.val a) a).2 : ℂ) * Complex.I)‖ ≤ 1 := by intro a ha; simpa [wOf] using wOf_norm_le j a
  have hkcond : (if j.val = 0 then 23 else if j.val = 1 then 16 else 12) ≥ kf.val := by simpa [kf] using hkmax'
  have hcheck := grid_rat_all i kf j hkcond; let Ta : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => (((qOf j.val)*n+a:ℕ):ℂ)^(-s)) +
        (((3*(qOf j.val)+a:ℕ):ℂ)^(-s)) *
          ((((3*(qOf j.val)+a:ℕ):ℂ)/(qOf j.val:ℂ))*(s-1)⁻¹ + 1/2 +
            (qOf j.val:ℂ)*s/(12*(((3*(qOf j.val)+a:ℕ):ℂ))))
  have hTeq : Ta = fun a =>
      (Finset.range 3).sum (fun n => (((qOf j.val)*n+a:ℕ):ℂ)^(-s)) +
        (((3*(qOf j.val)+a:ℕ):ℂ)^(-s)) *
          ((((3*(qOf j.val)+a:ℕ):ℂ)/(qOf j.val:ℂ))*(s-1)⁻¹ + 1/2 +
            (qOf j.val:ℂ)*s/(12*(((3*(qOf j.val)+a:ℕ):ℂ)))) := rfl
  have hsumU : ((qOf j.val : ℝ))^(-s.re) * (∑ a ∈ Finset.Icc 1 (qOf j.val), ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(qOf j.val:ℝ))^(-s.re-1)) ≤ (qOf j.val : ℝ) * (((if j.val ≤ 1 then (3/50:ℚ) else (29/500:ℚ) : ℚ) : ℝ)) := by rw [q_rpow_sum_eq (q := qOf j.val) χ s.re]; refine mul_le_mul_of_nonneg_left ?_ (by positivity); have hsumle := sum_norm_rpow_le (q := qOf j.val) χ (qOf_mem j) s.re hsre0; have h2 := sumUOf_eq j; dsimp only [qOf] at hsumle ⊢; rw [← h2]; exact hsumle
  have hEM := LFunction_sub_Tactual_bound (q := qOf j.val) χ (by linarith) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith)
  have hEb := EM2_error_le_Eb (q := qOf j.val) χ s hsre0 hsre1 (le_of_lt hsim0)
    (if i.val = 0 then (5/8:ℚ) else (7/8:ℚ)) ((11/10:ℚ) + (kf.val:ℚ)/5)
    (if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ))
    (if i.val = 0 then (2/3:ℚ) else (4/7:ℚ))
    (if j.val ≤ 1 then (3/50:ℚ) else (29/500:ℚ))
    hsimTb hσc1 htc1 hCσ hsumU0 hsumU
  have hgridbound := grid_point_bound (qOf j.val) hq3 hq5
    (if i.val = 0 then (5/8:ℚ) else (7/8:ℚ)) ((11/10:ℚ) + (kf.val:ℚ)/5)
    (if j.val = 0 then (57/10:ℚ) else if j.val = 1 then (428/100:ℚ) else (342/100:ℚ))
    (if i.val = 0 then (2/3:ℚ) else (4/7:ℚ))
    (if j.val ≤ 1 then (3/50:ℚ) else (29/500:ℚ))
    (BtabAll i.val kf.val) (fun a => wOf j.val a) s
    hsre0 hsre1 (le_of_lt hsim0) hsimTb hsim57
    hσ0 hσ1 ht1 ht6 hσc0 hσc1 htc0 htc1 hcell
    hB hB1 hwnorm hsumU0q hCσ hcheck
  have hgrid_eq : (Finset.Icc 1 4).sum (fun a => ((((fun a => wOf j.val a) a).1 : ℂ) + (((fun a => wOf j.val a) a).2 : ℂ) * Complex.I) * Ta a)
      = (Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a) := by
    simpa [wOf, Ta] using grid_sum_eq j (qOf j.val) χ Ta (by dsimp [qOf]) hχw
  have hA := hgridbound; rw [hgrid_eq] at hA; have hLEA : ‖DirichletCharacter.LFunction χ s - (Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (qOf j.val : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 (qOf j.val), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / (qOf j.val : ℝ)) ^ (-s.re - 1)) /
        (s.re + 1) := by
    simpa [Ta] using hEM
  have htri : ‖(Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a)‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ + ‖DirichletCharacter.LFunction χ s -
        (Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a)‖ := by
    calc ‖(Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a)‖
        = ‖DirichletCharacter.LFunction χ s -
            (DirichletCharacter.LFunction χ s - (Finset.Icc 1 (qOf j.val)).sum (fun a => χ a * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hA2 := hA; push_cast at hA2; have hEb2 := hEb; push_cast at hEb2; have hpos : 0 < ‖DirichletCharacter.LFunction χ s‖ := by linarith
  rw [hLzero] at hpos; simp at hpos
private lemma window_empty_of (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3 ∨ q = 4 ∨ q = 5) : (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro ρ hρmem hρim; obtain ⟨hρim0, hρim1⟩ := hρim; have hmem := (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).mem_toFinset.mp hρmem; rw [stripZeros] at hmem; obtain ⟨hL, hre0, hre1, himabs⟩ := hmem; have hqne : q ≠ 1 := by rcases hq with rfl|rfl|rfl <;> decide
  have hzf : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 1 → 1 < z.im →
      z.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) → DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z h0 h1 h2 h3; exact LFunction_ne_zero_right (s := z) χ hχ hq h0 h1 h2 h3
  have hleT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := (abs_le.mp himabs).2; by_cases hhalf : 1/2 ≤ ρ.re
  · exact hzf ρ hhalf (le_of_lt hre1) hρim1 hleT hL
  · push_neg at hhalf
    have hrefl := LFunction_one_sub_conj_eq_zero χ hχ hqne hL hre0 hre1; let z : ℂ := 1 - (starRingEnd ℂ) ρ; have hzre : z.re = 1 - ρ.re := by simp [z]
    have hzim : z.im = ρ.im := by simp [z]
    exact hzf z (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      (by rw [hzim]; exact hρim1) (by rw [hzim]; exact hleT) hrefl

/-- An empty window gives the count bound: if no strip zero up to height `T` has imaginary
part above `1`, then the band filter is empty, so its card is at most one. Proved. -/
theorem band_card_le_one_of_window_free (χ : DirichletCharacter ℂ q) (T : ℝ)
    (h : ∀ ρ ∈ stripZeros χ T, ρ.im ≤ 1) :
    ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
    apply Finset.filter_false_of_mem
    intro ρ hρ hc
    have := h ρ ((stripZeros_finite χ T).mem_toFinset.mp hρ)
    linarith [hc.2]
  rw [hempty]
  simp

/-- An empty window gives the multiplicity bound, vacuously. Proved. -/
theorem band_mult_le_one_of_window_free (χ : DirichletCharacter ℂ q) (T : ℝ)
    (h : ∀ ρ ∈ stripZeros χ T, ρ.im ≤ 1) :
    ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ) ≤ 1 := by
  intro ρ hρ
  have hp := Finset.mem_filter.mp hρ
  have := h ρ ((stripZeros_finite χ T).mem_toFinset.mp hp.1)
  exact absurd hp.2.2 (not_lt.mpr this)

/-! ## Conductor `3`, window `(1, 2πe / 3]`, height below `5.70` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 3`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `3`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 3]`. The window height `2πe / 3` is below `5.70`.
Session S125 found the window empty for every primitive character of conductor `3` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_three (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  exact window_zero_free_of_empty χ (window_empty_of 3 χ hχ (Or.inl rfl))

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_three`, same statement, from the zero free LEAF of conductor `3`. -/
theorem band_above_one_card_level_three_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_three χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_three`, same statement, from the
zero free LEAF of conductor `3`. -/
theorem band_above_one_mult_level_three_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_three χ hχ hq)

/-! ## Conductor `4`, window `(1, 2πe / 4]`, height below `4.27` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 4`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `4`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 4]`. The window height `2πe / 4` is below `4.27`.
Session S125 found the window empty for every primitive character of conductor `4` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_four (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  exact window_zero_free_of_empty χ (window_empty_of 4 χ hχ (Or.inr (Or.inl rfl)))

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_four`, same statement, from the zero free LEAF of conductor `4`. -/
theorem band_above_one_card_level_four_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_four χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_four`, same statement, from the
zero free LEAF of conductor `4`. -/
theorem band_above_one_mult_level_four_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_four χ hχ hq)

/-! ## Conductor `5`, window `(1, 2πe / 5]`, height below `3.42` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 5`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `5`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 5]`. The window height `2πe / 5` is below `3.42`.
Session S125 found the window empty for every primitive character of conductor `5` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_five (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  exact window_zero_free_of_empty χ (window_empty_of 5 χ hχ (Or.inr (Or.inr rfl)))

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_five`, same statement, from the zero free LEAF of conductor `5`. -/
theorem band_above_one_card_level_five_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_five χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_five`, same statement, from the
zero free LEAF of conductor `5`. -/
theorem band_above_one_mult_level_five_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_five χ hχ hq)

/-! ## Conductor `7`, window `(1, 2πe / 7]`, height below `2.44` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 7`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `7`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 7]`. The window height `2πe / 7` is below `2.44`.
Session S125 found the window empty for every primitive character of conductor `7` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_seven (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_seven`, same statement, from the zero free LEAF of conductor `7`. -/
theorem band_above_one_card_level_seven_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_seven χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_seven`, same statement, from the
zero free LEAF of conductor `7`. -/
theorem band_above_one_mult_level_seven_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_seven χ hχ hq)

/-! ## Conductor `8`, window `(1, 2πe / 8]`, height below `2.14` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 8`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `8`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 8]`. The window height `2πe / 8` is below `2.14`.
Session S125 found the window empty for every primitive character of conductor `8` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_eight (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_eight`, same statement, from the zero free LEAF of conductor `8`. -/
theorem band_above_one_card_level_eight_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_eight χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_eight`, same statement, from the
zero free LEAF of conductor `8`. -/
theorem band_above_one_mult_level_eight_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_eight χ hχ hq)

/-! ## Conductor `9`, window `(1, 2πe / 9]`, height below `1.90` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 9`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `9`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 9]`. The window height `2πe / 9` is below `1.90`.
Session S125 found the window empty for every primitive character of conductor `9` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_nine (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_nine`, same statement, from the zero free LEAF of conductor `9`. -/
theorem band_above_one_card_level_nine_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_nine χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_nine`, same statement, from the
zero free LEAF of conductor `9`. -/
theorem band_above_one_mult_level_nine_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_nine χ hχ hq)

/-! ## Conductor `11`: NOT zero free, no LEAF here

Session S125 found a zero of the open strip in the window `(1, 2πe / 11]` for the odd primitive
character of modulus `11` of order `10` with `χ(2) = exp(-3πi/5)`: `L(1/2 + iγ, χ) = 0` with
`γ = 1.2311882409…`, inside `(1, 1.5527]`. So no zero free statement is made for conductor `11`;
its count leaf and multiplicity leaf in `Feed1122BandAboveOne.lean` stay as they are, both
consistent with this one simple zero. -/

/-! ## Conductor `12`, window `(1, 2πe / 12]`, height below `1.43` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 12`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `12`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 12]`. The window height `2πe / 12` is below `1.43`.
Session S125 found the window empty for every primitive character of conductor `12` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_twelve (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_twelve`, same statement, from the zero free LEAF of conductor `12`. -/
theorem band_above_one_card_level_twelve_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_twelve χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_twelve`, same statement, from the
zero free LEAF of conductor `12`. -/
theorem band_above_one_mult_level_twelve_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_twelve χ hχ hq)

/-! ## Conductor `13`, window `(1, 2πe / 13]`, height below `1.32` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 13`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `13`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 13]`. The window height `2πe / 13` is below `1.32`.
Session S125 found the window empty for every primitive character of conductor `13` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_thirteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_thirteen_F1607`, same statement, from the zero free LEAF of conductor `13`. -/
theorem band_above_one_card_level_thirteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_thirteen χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_thirteen`, same statement, from the
zero free LEAF of conductor `13`. -/
theorem band_above_one_mult_level_thirteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_thirteen χ hχ hq)

/-! ## Conductor `15`, window `(1, 2πe / 15]`, height below `1.14` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 15`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `15`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 15]`. The window height `2πe / 15` is below `1.14`.
Session S125 found the window empty for every primitive character of conductor `15` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_fifteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_fifteen_F1607`, same statement, from the zero free LEAF of conductor `15`. -/
theorem band_above_one_card_level_fifteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_fifteen χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_fifteen`, same statement, from the
zero free LEAF of conductor `15`. -/
theorem band_above_one_mult_level_fifteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_fifteen χ hχ hq)

/-! ## Conductor `16`, window `(1, 2πe / 16]`, height below `1.07` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 16`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `16`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 16]`. The window height `2πe / 16` is below `1.07`.
Session S125 found the window empty for every primitive character of conductor `16` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_sixteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  exact window_zero_free_of_empty χ (LEAF_window_empty_sixteen_F3164 χ hχ rfl)

/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_sixteen_F1607`, same statement, from the zero free LEAF of conductor `16`. -/
theorem band_above_one_card_level_sixteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_sixteen χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_sixteen`, same statement, from the
zero free LEAF of conductor `16`. -/
theorem band_above_one_mult_level_sixteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_sixteen χ hχ hq)

/-! ## Conductor `17`, window `(1, 2πe / 17]`, height below `1.01` -/

/-- LEAF: P0014 page 38 display 4.26 at `q = 17`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `17`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 17]`. The window height `2πe / 17` is below `1.01`.
Session S125 found the window empty for every primitive character of conductor `17` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_seventeen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry

/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_seventeen_F1607`, same statement, from the zero free LEAF of conductor `17`. -/
theorem band_above_one_card_level_seventeen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_seventeen χ hχ hq)

/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_seventeen`, same statement, from the
zero free LEAF of conductor `17`. -/
theorem band_above_one_mult_level_seventeen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_seventeen χ hχ hq)

end LeanLab.HelfgottMajor.Feed1122BandZeroFree
