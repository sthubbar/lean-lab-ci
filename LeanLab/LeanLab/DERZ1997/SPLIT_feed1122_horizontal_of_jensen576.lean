import LeanLab.DERZ1997.Decomp576a

/-!
Burst S89 burst-20261122 feed1122, split of `horizontal_of_jensen576` of
`LeanLab.DERZ1997.Decomp576a`.

Source: T. S. Trudgian, An improved upper bound for the argument of the Riemann zeta-function
on the critical line II, arXiv 1206.1844v4, pages 4 to 7, read from the arXiv PDF this run.

The paper's proof of the horizontal bound has two layers.

* At one fixed power `N`, page 4 before display 2.8 counts the zeros of `Re L(σ + iT)^N` on the
  horizontal segment: `n` zeros give `|Δ arg L| ≤ (n + 1) π / N`. Lemma 2 on page 4 and 5,
  Backlund's trick, pairs each such zero with a zero left of `1/2`, so that in Jensen's formula
  on the disc of centre `1 + η` and radius `r (1/2 + η)` every zero carries weight at least
  `2 log r`, display 3.9 with the Heath-Brown refinement on page 6. Display 4.3 then reads
  `n ≤ (1/(4π log r)) J - (1/(2 log r)) log |f(1 + η)| + 1 + N E / (2π)`. With `η = 1/4` and
  `r = 12/7` the Jensen part of `(n + 1)/N` is exactly `jensenMass576 χ T N`, whose
  normalisation `2 N log (12/7)` is the doubled weight of the pairing. The Gamma reflection
  error `E/(2π)`, display 3.14, and the move of the right endpoint from `σ₁` to `2` are covered
  by the loose budget `1.5`, as in the parent, and the two `+ 1` terms give `2/N`.
* Display 4.2, Rosser's observation, chooses powers `N_k → ∞` along which
  `f(1 + η) / |L(1 + η + iT)|^N → 1`, so that `f(1 + η) ≠ 0` and Jensen's formula applies, and
  then sends `N → ∞`.

The split below keeps the first layer as one LEAF at a single power, stated with the bare
nonvanishing `Re L(5/4 + iT)^N ≠ 0` that Jensen's formula needs, and PROVES the second layer:
`horizontal_of_jensen576_split` has the exact statement of the parent and is proved from the
leaf, from the Rosser limit `hcentre`, which forces that nonvanishing eventually, and from the
eventual mass bound, by letting the slack and `2/N_k` go to zero.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.DERZ1997.Decomp576a
open Complex Filter Topology MeasureTheory Set Decomp1529a
open scoped ComplexConjugate
open Metric MeromorphicOn

private theorem s576_continuous_log585 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) (hzero : ∀ x ∈ Icc a b, f x ≠ 0) (x₀ : ℝ) (hx₀ : x₀ ∈ Icc a b) : ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ g x₀ = Complex.log (f x₀) ∧ ∀ x ∈ Icc a b, Complex.exp (g x) = f x := by
  let F : ℝ → ℂ := IccExtend hab (fun x : Icc a b => f x)
  have hF : Continuous F := by
    exact continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have hFzero : ∀ x, F x ≠ 0 := fun x => hzero _ (projIcc a b hab x).property
  have hsc : IsSimplyConnected (univ : Set ℝ) := by
    let := (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace univ_nonempty
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set ℝ))
  obtain ⟨g, hg, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hF.continuousOn (by simpa only [mem_image, mem_univ, true_and, not_exists] using
      hFzero)
  have heq : ∀ x ∈ Icc a b, Complex.exp (g x) = f x := by
    intro x hx
    simpa only [Function.comp_apply, F, IccExtend, projIcc_of_mem hab hx]
      using hexp (mem_univ x)
  refine ⟨fun x => g x - g x₀ + Complex.log (f x₀),
    ((hg.mono (subset_univ _)).sub continuousOn_const).add continuousOn_const,
    by simp, ?_⟩
  intro x hx
  rw [Complex.exp_add, Complex.exp_sub, heq x hx, heq x₀ hx₀,
    Complex.exp_log (hzero x₀ hx₀)]
  exact div_mul_cancel₀ _ (hzero x₀ hx₀)
private theorem s576_power_re_phase585 {z w : ℂ} (h : Complex.exp w = z) (n : ℕ) : (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * w.im) := by
  rw [← h, ← Complex.exp_nat_mul, Complex.exp_re, Complex.norm_exp,
    ← Real.exp_nat_mul]
  simp
private theorem s576_first_passage585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) {c : ℝ} (ha : θ a < c) (hb : c ≤ θ b) : ∃ x ∈ Ioc a b, θ x = c ∧ ∀ y ∈ Ico a x, θ y < c := by
  have hnonempty : (Icc a b ∩ θ ⁻¹' {c}).Nonempty := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hθ ⟨ha.le, hb⟩
    exact ⟨x, hx, he⟩
  have hcompact : IsCompact (Icc a b ∩ θ ⁻¹' {c}) :=
    isCompact_Icc.of_isClosed_subset
      (hθ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isLeast hnonempty
  have hxc : θ x = c := hx.2
  have hax : a < x := by
    refine lt_of_le_of_ne hx.1.1 ?_
    intro he
    have : θ a = c := he ▸ hxc
    linarith
  refine ⟨x, ⟨hax, hx.1.2⟩, hxc, ?_⟩
  intro y hy
  by_contra h
  have hcy : c ≤ θ y := le_of_not_gt h
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hy.1
    (hθ.mono (Icc_subset_Icc le_rfl (hy.2.le.trans hx.1.2))) ⟨ha.le, hcy⟩
  have hzmin : x ≤ z := hmin ⟨⟨hz.1, hz.2.trans (hy.2.le.trans hx.1.2)⟩, he⟩
  exact (not_le_of_gt hy.2) (hzmin.trans hz.2)
private theorem s576_first_passages585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c) (ha : ∀ i, θ a < c i) (hb : ∀ i, c i ≤ θ b) : ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioc a b ∧ θ (x i) = c i ∧ ∀ y ∈ Ico a (x i), θ y < c i := by
  have hall : ∀ i, ∃ x ∈ Ioc a b, θ x = c i ∧ ∀ y ∈ Ico a x, θ y < c i :=
    fun i => s576_first_passage585 hab hθ (ha i) (hb i)
  choose x hx hval hbefore using hall
  refine ⟨x, ?_, fun i => ⟨hx i, hval i, hbefore i⟩⟩
  intro i j hij
  by_contra h
  have hji : x j ≤ x i := le_of_not_gt h
  rcases hji.eq_or_lt with heq | hlt
  · have hh := congrArg θ heq
    rw [hval j, hval i] at hh
    exact (ne_of_lt (hc hij)) hh.symm
  · have hh := hbefore i (x j) ⟨(hx j).1.le, hlt⟩
    rw [hval j] at hh
    exact (not_lt_of_gt (hc hij)) hh
private theorem s576_hasDerivAt_log_lift585 {f g : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hg : ContinuousAt g x) (hf : HasDerivAt f f' x) (hexp : Complex.exp ∘ g =ᶠ[𝓝 x] f) : HasDerivAt g (f' / f x) x := by
  have heq : Complex.exp (g x) = f x := hexp.eq_of_nhds
  have hinv : Function.LeftInverse
      ((Complex.exp (g x))⁻¹ • (1 : ℂ →L[ℝ] ℂ))
      (Complex.exp (g x) • (1 : ℂ →L[ℝ] ℂ)) := by
    intro z
    simp [Complex.exp_ne_zero]
  have hd := HasFDerivAt.of_comp_of_leftInverse hg
    (Complex.hasStrictFDerivAt_exp_real (g x)).hasFDerivAt hf.hasFDerivAt hexp hinv
  convert hd.hasDerivAt using 1
  simp [heq, div_eq_mul_inv, mul_comm]
private theorem s576_integral_log_lift585 {a b : ℝ} (hab : a ≤ b) {f f' g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hexp : ∀ x ∈ Icc a b, Complex.exp (g x) = f x) (hint : IntervalIntegrable (fun x => f' x / f x) MeasureTheory.volume a b) : (∫ x in a..b, f' x / f x) = g b - g a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg _ hint
  intro x hx
  apply s576_hasDerivAt_log_lift585
  · exact (hg x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2)
  · exact hf x hx
  · filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hexp y hy
private theorem s576_phase_zero_count585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) {n : ℕ} (hn : (n : ℝ) * Real.pi < θ b - θ a) : ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioo a b ∧ Real.cos (θ (x i)) = 0 := by
  let m : ℤ := ⌊θ a / Real.pi - 1 / 2⌋ + 1
  let c : Fin n → ℝ := fun i => Real.pi / 2 + ((m : ℝ) + (i : ℝ)) * Real.pi
  have hlo : θ a / Real.pi - 1 / 2 < (m : ℝ) := by
    simpa only [m, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (θ a / Real.pi - 1 / 2)
  have hhi : (m : ℝ) ≤ θ a / Real.pi - 1 / 2 + 1 := by
    have h := Int.floor_le (θ a / Real.pi - 1 / 2)
    dsimp [m]
    push_cast
    linarith
  have hquot : θ a / Real.pi * Real.pi = θ a := div_mul_cancel₀ _ Real.pi_ne_zero
  have hc : StrictMono c := by
    intro i j hij
    have hh : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    dsimp [c]
    nlinarith [Real.pi_pos]
  have ha : ∀ i, θ a < c i := by
    intro i
    have hh := mul_lt_mul_of_pos_right hlo Real.pi_pos
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    dsimp [c]
    nlinarith [mul_nonneg hi Real.pi_pos.le]
  have hb : ∀ i, c i ≤ θ b := by
    intro i
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hh := mul_le_mul_of_nonneg_right hhi Real.pi_pos.le
    have hi' := mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    dsimp [c]
    nlinarith
  obtain ⟨x, hx, hval⟩ := s576_first_passages585 hab hθ c hc ha hb
  refine ⟨x, hx, fun i => ⟨?_, ?_⟩⟩
  · refine ⟨(hval i).1.1, lt_of_le_of_ne (hval i).1.2 ?_⟩
    intro heq
    have hv := (hval i).2.1
    rw [heq] at hv
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hh := mul_le_mul_of_nonneg_right hhi Real.pi_pos.le
    have hi' := mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    dsimp [c] at hv
    nlinarith
  · rw [(hval i).2.1]
    have heq : c i = Real.pi / 2 + ((m + (i : ℕ) : ℤ) : ℝ) * Real.pi := by
      simp [c]
    rw [heq, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
private theorem s576_finite_zero_jensen585 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R : ℝ} (hR : 0 < R) (hc : f c ≠ 0) (S : Finset ℂ) (hS : ∀ z ∈ S, ‖c - z‖ < R ∧ f z = 0) : (∑ z ∈ S, Real.log (R / ‖c - z‖)) ≤ Real.circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  classical
  have hA : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hU : AnalyticOnNhd ℂ f (univ : Set ℂ) := fun z _ => hf.analyticAt z
  let D := MeromorphicOn.divisor f (closedBall c R)
  let W : ℂ → ℝ := fun z => (D z : ℝ) * Real.log (R / ‖c - z‖)
  have hD0 : D c = 0 := by
    rw [show D c = _ from hA.divisor_apply (by simp [hR.le]),
      (hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc]
    simp
  have hW0 : ∀ z, 0 ≤ W z := by
    intro z
    by_cases hz : z ∈ closedBall c R
    · by_cases hzc : z = c
      · simp [W, hzc, hD0]
      · have hn : 0 < ‖c - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzc))
        apply mul_nonneg (show 0 ≤ (D z : ℝ) by exact_mod_cast hA.divisor_nonneg z)
        apply Real.log_nonneg
        exact (one_le_div hn).mpr (by simpa only [mem_closedBall, dist_eq_norm'] using hz)
    · have hd : D z = 0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
      simp [W, hd]
  have hterm : ∀ z ∈ S, Real.log (R / ‖c - z‖) ≤ W z := by
    intro z hz
    have hzc : z ≠ c := by intro h; exact hc (h ▸ (hS z hz).2)
    have hzball : z ∈ closedBall c R := by
      simpa only [mem_closedBall, dist_eq_norm'] using (hS z hz).1.le
    have hord : analyticOrderAt f z ≠ ⊤ :=
      hU.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (x := c) (y := z) (by simp) (by simp)
        (by rw [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc]; simp)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord
    have hn0 : n ≠ 0 := by
      intro hn0
      have hz0 : analyticOrderAt f z = 0 := by rw [← hn, hn0]; rfl
      exact ((hf.analyticAt z).analyticOrderAt_eq_zero.mp hz0) (hS z hz).2
    have hDz : (1 : ℝ) ≤ D z := by
      dsimp [D]
      rw [hA.divisor_apply hzball, ← hn]
      simpa using (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
    have hlog0 : 0 ≤ Real.log (R / ‖c - z‖) :=
      Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzc)))).mpr
        (hS z hz).1.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hDz hlog0
  let K := (D.finiteSupport (isCompact_closedBall c R)).toFinset ∪ S
  have hsupport : Function.support W ⊆ K := by
    intro z hz
    apply Finset.mem_union_left
    apply (D.finiteSupport (isCompact_closedBall c R)).mem_toFinset.mpr
    by_contra hd
    exact hz (by simp [W, (show D z = 0 from not_not.mp hd)])
  have hsum : (∑ z ∈ S, Real.log (R / ‖c - z‖)) ≤ ∑ᶠ z, W z := by
    rw [finsum_eq_sum_of_support_subset W hsupport]
    exact (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun z _ _ => hW0 z))
  have hj := AnalyticOnNhd.circleAverage_log_norm (f := f) (c := c) (R := R) hR.ne'
    (by simpa only [abs_of_pos hR] using hA) hc
  rw [abs_of_pos hR] at hj
  have heq : (∑ᶠ z, W z) =
      Real.circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
    rw [hj]
    simp only [W, D, div_eq_mul_inv, add_sub_cancel_right]
  exact hsum.trans_eq heq
private theorem s576_phase_zero_count_abs585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) {n : ℕ} (hn : (n : ℝ) * Real.pi < |θ b - θ a|) : ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioo a b ∧ Real.cos (θ (x i)) = 0 := by
  by_cases h : 0 ≤ θ b - θ a
  · rw [abs_of_nonneg h] at hn
    exact s576_phase_zero_count585 hab hθ hn
  · have hh : (n : ℝ) * Real.pi < -θ b - -θ a := by
      rw [abs_of_neg (lt_of_not_ge h)] at hn
      linarith
    obtain ⟨x, hx, hval⟩ := s576_phase_zero_count585 hab hθ.neg hh
    exact ⟨x, hx, fun i => ⟨(hval i).1, by simpa using (hval i).2⟩⟩
private theorem s576_far_zero_weight585 {x : ℝ} (hx0 : 1 ≤ x) (hx1 : x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + 1 / 4)) (hxc : x ≠ 5 / 4) : 2 * Real.log (12 / 7 : ℝ) ≤ Real.log ((9 / 7 : ℝ) / |5 / 4 - x|) := by
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hdist : |5 / 4 - x| ≤ 7 / 16 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hd : 0 < |(5 / 4 : ℝ) - x| := abs_pos.mpr (sub_ne_zero.mpr hxc.symm)
  have hratio : (12 / 7 : ℝ) ^ 2 ≤ (9 / 7) / |5 / 4 - x| := by
    rw [le_div_iff₀ hd]
    nlinarith
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < (12 / 7) ^ 2) hratio
  simpa only [Real.log_pow, Nat.cast_ofNat] using hh
private theorem s576_jensen_mass_mean585 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) {n : ℕ} (hn : 0 < n) : (2 * (n : ℝ) * Real.log (12 / 7 : ℝ)) * jensenMass576 χ T n = Real.circleAverage (fun z => Real.log ‖realPartPower576 χ T n z‖) (5 / 4 : ℂ) (9 / 7 : ℝ) - Real.log ‖realPartPower576 χ T n (5 / 4 : ℂ)‖ := by
  have hmean : Real.circleAverage (fun z => Real.log ‖realPartPower576 χ T n z‖)
      (5 / 4 : ℂ) (9 / 7 : ℝ) =
      (1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..2 * Real.pi,
        Real.log ‖realPartPower576 χ T n
          ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖) := by
    simp [Real.circleAverage, circleMap, smul_eq_mul, one_div]
  rw [hmean]
  unfold jensenMass576
  have hd : 2 * (n : ℝ) * Real.log (12 / 7 : ℝ) ≠ 0 := by
    have : 0 < Real.log (12 / 7 : ℝ) := Real.log_pos (by norm_num)
    positivity
  exact mul_div_cancel₀ _ hd
private theorem s576_jensen_zero_weights585 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ) {n : ℕ} (hn : 0 < n) (hc : realPartPower576 χ T n (5 / 4 : ℂ) ≠ 0) (S : Finset ℂ) (hS : ∀ z ∈ S, ‖(5 / 4 : ℂ) - z‖ < 9 / 7 ∧ realPartPower576 χ T n z = 0) : (∑ z ∈ S, Real.log ((9 / 7 : ℝ) / ‖(5 / 4 : ℂ) - z‖)) ≤ (2 * (n : ℝ) * Real.log (12 / 7 : ℝ)) * jensenMass576 χ T n := by
  have hh := s576_finite_zero_jensen585 (realPartPower576 χ T n)
    (realPartPower_differentiable576 χ hne T n) (5 / 4 : ℂ) (by norm_num) hc S hS
  rw [← s576_jensen_mass_mean585 χ T hn] at hh
  exact hh
private theorem s576_GammaSeq_reflected_ratio585 (z : ℂ) (h : ℝ) (hz : z.im ≠ 0) {n : ℕ} (hn : 0 < n) : Complex.GammaSeq (z + h) n * Complex.GammaSeq (z - h) n / Complex.GammaSeq z n ^ 2 = ∏ k ∈ Finset.range (n + 1), (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹ := by
  have hzn (k : ℕ) : z + k ≠ 0 := by
    intro he
    exact hz (by simpa using congrArg Complex.im he)
  have hzp (k : ℕ) : z + h + k ≠ 0 := by
    intro he
    exact hz (by simpa using congrArg Complex.im he)
  have hzm (k : ℕ) : z - h + k ≠ 0 := by
    intro he
    exact hz (by simpa using congrArg Complex.im he)
  have hprod : (∏ k ∈ Finset.range (n + 1), (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹) =
      (∏ k ∈ Finset.range (n + 1), (z + k)) ^ 2 /
        ((∏ k ∈ Finset.range (n + 1), (z + h + k)) *
          (∏ k ∈ Finset.range (n + 1), (z - h + k))) := by
    have heq (k : ℕ) : (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹ =
        (z + k) ^ 2 / ((z + h + k) * (z - h + k)) := by
      rw [show 1 - (h : ℂ) ^ 2 / (z + k) ^ 2 =
          ((z + k) ^ 2 - (h : ℂ) ^ 2) / (z + k) ^ 2 by field_simp [hzn k], inv_div]
      congr 1
      ring
    simp_rw [heq]
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_mul_distrib]
  rw [hprod]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp : (∏ k ∈ Finset.range (n + 1), (z + k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hzn k)
  have hpp : (∏ k ∈ Finset.range (n + 1), (z + h + k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hzp k)
  have hpm : (∏ k ∈ Finset.range (n + 1), (z - h + k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hzm k)
  rw [Complex.GammaSeq, Complex.GammaSeq, Complex.GammaSeq,
    Complex.cpow_add _ _ hnc, Complex.cpow_sub _ _ hnc]
  have hpow : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  have hpowh : (n : ℂ) ^ (h : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  field_simp [hp, hpp, hpm, hpow, hpowh, hfac]
private theorem s576_Gamma_reflected_ratio_tendsto585 (z : ℂ) (h : ℝ) (hz : z.im ≠ 0) : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (n + 1), (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹) atTop (𝓝 (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)) := by
  have hΓ : Complex.Gamma z ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hh := ((Complex.GammaSeq_tendsto_Gamma (z + h)).mul
    (Complex.GammaSeq_tendsto_Gamma (z - h))).div
    ((Complex.GammaSeq_tendsto_Gamma z).pow 2) (pow_ne_zero _ hΓ)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact s576_GammaSeq_reflected_ratio585 z h hz hn
private theorem s576_reflection_log_term_bounds585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) (k : ℕ) : |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤ Real.pi / 2 ∧ (1 ≤ k → |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤ (3 / 4 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
  let u : ℂ := (h : ℂ) ^ 2 / (z + k) ^ 2
  have hnk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hy2 : (1 / 4 : ℝ) ≤ z.im ^ 2 := by
    have ht := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hy
    norm_num only [← sq, sq_abs] at ht
    exact ht
  have hnorm : ‖u‖ = h ^ 2 / ‖z + k‖ ^ 2 := by
    simp only [u, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden : ‖z + k‖ ^ 2 = (z.re + k) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hd : (5 / 16 : ℝ) ≤ ‖z + k‖ ^ 2 := by
    rw [hden]
    have hx : 1 / 4 ≤ z.re + k := by linarith
    nlinarith [sq_nonneg (z.re + (k : ℝ) - 1 / 4)]
  have hdpos : 0 < ‖z + k‖ ^ 2 := by linarith
  have hu : ‖u‖ ≤ 9 / 10 := by
    rw [hnorm, div_le_iff₀ hdpos]
    nlinarith
  have hre : 0 < (1 - u).re := by
    have hr := Complex.re_le_norm u
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨?_, ?_⟩
  · change |(Complex.log (1 - u)).im| ≤ Real.pi / 2
    rw [Complex.log_im]
    exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le
  · intro hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdtail : (25 / 16 : ℝ) ≤ ‖z + k‖ ^ 2 := by
      rw [hden]
      have hx : 5 / 4 ≤ z.re + k := by linarith
      nlinarith [sq_nonneg (z.re + (k : ℝ) - 5 / 4), sq_nonneg z.im]
    have hu2 : ‖u‖ ≤ 1 / 2 := by
      rw [hnorm, div_le_iff₀ hdpos]
      nlinarith
    have hdp : (3 / 4 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ≤ ‖z + k‖ ^ 2 := by
      rw [hden]
      have hx : (k : ℝ) + 1 / 4 ≤ z.re + k := by linarith
      have hx2 : ((k : ℝ) + 1 / 4) ^ 2 ≤ (z.re + k) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by linarith)).mpr hx
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) hnk, sq_nonneg z.im]
    have hKpos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have hnum : 2 * h ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) ≤
        (3 / 4 : ℝ) * ‖z + k‖ ^ 2 := by
      have hhm := mul_le_mul_of_nonneg_right hh (le_of_lt hKpos)
      nlinarith
    have htwo : 2 * ‖u‖ ≤ (3 / 4 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [hnorm, ← mul_div_assoc, div_le_div_iff₀ hdpos hKpos]
      exact hnum
    have hlog := Complex.norm_log_one_add_half_le_self
      (z := -u) (by simpa only [norm_neg] using hu2)
    have hlog' : ‖Complex.log (1 - u)‖ ≤ 2 * ‖u‖ := by
      simp only [norm_neg, ← sub_eq_add_neg] at hlog
      nlinarith [norm_nonneg u]
    exact (Complex.abs_im_le_norm _).trans (hlog'.trans htwo)
private theorem s576_reflection_log_sum_bound585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) (n : ℕ) : |(∑ k ∈ Finset.range (n + 1), -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤ Real.pi / 2 + 3 / 4 := by
  have htel : (∑ k ∈ Finset.range n,
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) = 1 - 1 / ((n : ℝ) + 1) := by
    have ht := Finset.sum_range_sub (fun k : ℕ => -(1 / ((k : ℝ) + 1))) n
    norm_num [sub_eq_add_neg, add_assoc] at ht
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at ht
    rw [Finset.sum_sub_distrib]
    simp only [one_div]
    linarith
  have heq (k : ℕ) : (3 / 4 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
      (3 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    push_cast
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]
    ring
  have htail : (∑ k ∈ Finset.range n,
      (3 / 4 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) ≤ 3 / 4 := by
    simp_rw [heq]
    rw [← Finset.mul_sum, htel]
    have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  calc
    _ = |∑ k ∈ Finset.range (n + 1), -(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| := by
      have ht := map_sum Complex.imCLM
        (fun k : ℕ => -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)) (Finset.range (n + 1))
      simpa only [Complex.imCLM_apply, Complex.neg_im] using congrArg (fun t : ℝ => |t|) ht
    _ ≤ ∑ k ∈ Finset.range (n + 1), |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| := by
      simpa only [abs_neg] using Finset.abs_sum_le_sum_abs
        (fun k : ℕ => -(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im) (Finset.range (n + 1))
    _ = |(Complex.log (1 - (h : ℂ) ^ 2 / z ^ 2)).im| +
        ∑ k ∈ Finset.range n, |(Complex.log (1 - (h : ℂ) ^ 2 / (z + (k + 1 : ℕ)) ^ 2)).im| := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    _ ≤ Real.pi / 2 + ∑ k ∈ Finset.range n,
        (3 / 4 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      apply add_le_add
      · simpa using (s576_reflection_log_term_bounds585 z h hc hy hh 0).1
      · exact Finset.sum_le_sum (fun k _ =>
          (s576_reflection_log_term_bounds585 z h hc hy hh (k + 1)).2 (by omega))
    _ ≤ Real.pi / 2 + 3 / 4 := by linarith
private theorem s576_Gamma_reflection_phase_bound585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) : ∃ θ : ℝ, |θ| ≤ Real.pi / 2 + 3 / 4 ∧ Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 = (‖Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2‖ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  let P : ℕ → ℂ := fun n => ∏ k ∈ Finset.range (n + 1),
    (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1),
    -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)
  let θn : ℕ → ℝ := fun n => (S n).im
  have hθn : ∀ n, θn n ∈ Icc (-(Real.pi / 2 + 3 / 4)) (Real.pi / 2 + 3 / 4) :=
    fun n => abs_le.mp (s576_reflection_log_sum_bound585 z h hc hy hh n)
  obtain ⟨θ, hθ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hθn
  have hne (k : ℕ) : 1 - (h : ℂ) ^ 2 / (z + k) ^ 2 ≠ 0 := by
    have hzn : z + k ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have hzp : z + k + h ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have hzm : z + k - h ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have heq : 1 - (h : ℂ) ^ 2 / (z + k) ^ 2 =
        ((z + k + h) * (z + k - h)) / (z + k) ^ 2 := by
      field_simp [hzn]
      ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero hzp hzm) (pow_ne_zero _ hzn)
  have hexp (n : ℕ) : Complex.exp (S n) = P n := by
    dsimp only [S, P]
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro k hk
    rw [Complex.exp_neg, Complex.exp_log (hne k)]
  have hpolar (n : ℕ) : P n = (‖P n‖ : ℂ) * Complex.exp ((θn n : ℂ) * I) := by
    rw [← hexp n, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im (S n)).symm
  have hP := (s576_Gamma_reflected_ratio_tendsto585 z h hz).comp hφ.tendsto_atTop
  have hnorm := (Complex.continuous_ofReal.tendsto _).comp hP.norm
  have hphase := ((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const I
  have hphaseExp := (Complex.continuous_exp.tendsto _).comp hphase
  have hpolarLim := hnorm.mul hphaseExp
  have heq := tendsto_nhds_unique hP (hpolarLim.congr'
    (Eventually.of_forall (fun n => (hpolar (φ n)).symm)))
  exact ⟨θ, abs_le.mpr hθ, heq⟩
private theorem s576_Gamma_reflection_arg_bound585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) : |Complex.arg (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)| ≤ Real.pi / 2 + 3 / 4 := by
  obtain ⟨θ, hθ, heq⟩ := s576_Gamma_reflection_phase_bound585 z h hc hy hh
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
  have hΓm : Complex.Gamma (z - h) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-h)
  have hratio : Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (hΓ h) hΓm) (pow_ne_zero _ hΓ0)
  have hlog := Complex.log_exp (x := (θ : ℂ) * I)
    (by simp; have ht := (abs_le.mp hθ).1; linarith [Real.pi_gt_three])
    (by simp; have ht := (abs_le.mp hθ).2; linarith [Real.pi_gt_three])
  have harg : Complex.arg (Complex.exp ((θ : ℂ) * I)) = θ := by
    rw [← Complex.log_im, hlog]
    simp
  rw [heq, Complex.arg_real_mul _ (norm_pos_iff.mpr hratio), harg]
  exact hθ
private theorem s576_Gamma_reflection_slitPlane585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) : Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  refine ⟨?_, ?_⟩
  · intro he
    have hb := s576_Gamma_reflection_arg_bound585 z h hc hy hh
    rw [he, abs_of_pos Real.pi_pos] at hb
    linarith [Real.pi_gt_three]
  · have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
    have hΓm : Complex.Gamma (z - h) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-h)
    exact div_ne_zero (mul_ne_zero (hΓ h) hΓm) (pow_ne_zero _ hΓ0)
private theorem s576_Gamma_reflection_integral_bound585 (z : ℂ) (h : ℝ) (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (h0 : 0 ≤ h) (hh : h ^ 2 ≤ 9 / 32) : |(∫ t in (0 : ℝ)..h, Complex.digamma (z + t) - Complex.digamma (z - t)).im| ≤ Real.pi / 2 + 3 / 4 := by
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  have hpole (t : ℝ) : ∀ n : ℕ, z + t ≠ -(n : ℂ) := by
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := Complex.Gamma_ne_zero (hpole t)
  have hD (t : ℝ) : DifferentiableAt ℂ Complex.Gamma (z + t) :=
    Complex.differentiableAt_Gamma _ (hpole t)
  have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
  have hΓm (t : ℝ) : Complex.Gamma (z - t) ≠ 0 := by
    simpa [sub_eq_add_neg] using hΓ (-t)
  let R : ℝ → ℂ := fun t => Complex.Gamma (z + t) * Complex.Gamma (z - t) / Complex.Gamma z ^ 2
  have hRn (t : ℝ) : R t ≠ 0 :=
    div_ne_zero (mul_ne_zero (hΓ t) (hΓm t)) (pow_ne_zero _ hΓ0)
  have hRslit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : R t ∈ Complex.slitPlane :=
    s576_Gamma_reflection_slitPlane585 z t hc hy ((sq_le_sq₀ ht.1 h0).mpr ht.2 |>.trans hh)
  have hdR (t : ℝ) : HasDerivAt R
      (R t * (Complex.digamma (z + t) - Complex.digamma (z - t))) t := by
    have hp := ((hD t).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_add z)).comp_ofReal
    have hDm : DifferentiableAt ℂ Complex.Gamma (z - t) := by
      simpa [sub_eq_add_neg] using hD (-t)
    have hm := (hDm.hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_sub z)).comp_ofReal
    have hd := (hp.mul hm).div_const (Complex.Gamma z ^ 2)
    convert hd using 1 <;>
      simp only [R, Function.comp_def, mul_one, mul_neg_one, Complex.digamma_def, logDeriv]
    · funext u
      simp only [Pi.mul_apply]
    · simp only [Pi.div_apply]
      field_simp [hΓ t, hΓm t, hΓ0]
      ring
  have hlogd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) :
      HasDerivAt (fun t => Complex.log (R t))
        (Complex.digamma (z + t) - Complex.digamma (z - t)) t := by
    have hd := (hdR t).clog_real (hRslit t ht)
    simpa only [mul_div_cancel_left₀ _ (hRn t)] using hd
  have hlogc : ContinuousOn (fun t => Complex.log (R t)) (Icc (0 : ℝ) h) :=
    fun t ht => ((hdR t).continuousAt.clog (hRslit t ht)).continuousWithinAt
  have hA (t : ℝ) : AnalyticAt ℂ Complex.Gamma (z + t) :=
    (Meromorphic.Gamma (z + t)).analyticAt (hD t).continuousAt
  have hψ (t : ℝ) : ContinuousAt Complex.digamma (z + t) := by
    simpa only [Complex.digamma_def, logDeriv] using
      (hA t).deriv.continuousAt.div (hA t).continuousAt (hΓ t)
  have hpcont : Continuous (fun t : ℝ => Complex.digamma (z + t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hψ t).comp (f := fun u : ℝ => z + (u : ℂ)) (by fun_prop)
  have hmcont : Continuous (fun t : ℝ => Complex.digamma (z - t)) := by
    simpa only [Function.comp_def, sub_eq_add_neg, Complex.ofReal_neg] using hpcont.comp (continuous_neg : Continuous fun t : ℝ => -t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hlogc
    (fun t ht => hlogd t ⟨ht.1.le, ht.2.le⟩) ((hpcont.sub hmcont).intervalIntegrable 0 h)
  have hR0 : R 0 = 1 := by
    dsimp only [R]
    simp only [Complex.ofReal_zero, add_zero, sub_zero]
    field_simp [hΓ0]
  rw [hR0, Complex.log_one, sub_zero] at hi
  have him := congrArg Complex.im hi
  rw [Complex.log_im] at him
  rw [him]
  exact s576_Gamma_reflection_arg_bound585 z h hc hy hh
private theorem s576_Gamma_reflection_parameter_bound585 (a T δ : ℝ) (ha : 0 ≤ a) (hT : 1 ≤ |T|) (hδ : 0 ≤ δ) (hδmax : δ ≤ Real.sqrt 2 * (3 / 4)) : |(∫ t in (0 : ℝ)..(δ / 2), Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + (T / 2 : ℂ) * I + t) - Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + (T / 2 : ℂ) * I - t)).im| ≤ Real.pi / 2 + 3 / 4 := by
  apply s576_Gamma_reflection_integral_bound585
  · norm_num
    linarith
  · norm_num
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · positivity
  · have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq := (sq_le_sq₀ hδ (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * (3 / 4))).mpr hδmax
    nlinarith
private lemma s576_h576_q_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) : q ≠ 1 := by
  intro hq
  subst hq
  exact hne (Subsingleton.elim _ _)
private lemma s576_h576_gammaFactor_ne_zero_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith
private lemma s576_h576_gammaFactor_ne_zero_im {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.im ≠ 0) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    intro hz
    rw [Complex.Gammaℝ_eq_zero_iff] at hz
    obtain ⟨n, hn⟩ := hz
    apply hs
    rw [hn]; simp
  · rw [h.gammaFactor_def]
    intro hz
    rw [Complex.Gammaℝ_eq_zero_iff] at hz
    obtain ⟨n, hn⟩ := hz
    apply hs
    have him := congrArg Complex.im hn
    simpa using him
private lemma s576_h576_completed_eq_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hq : q ≠ 1) (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) : DirichletCharacter.completedLFunction χ s = DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hq),
    div_mul_cancel₀ _ hΓ]
private lemma s576_h576_rootNumber_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) : DirichletCharacter.rootNumber χ ≠ 0 := by
  have hN := s576_h576_q_ne_one hne
  intro hRoot
  have hFE : ∀ s : ℂ, DirichletCharacter.completedLFunction χ (1 - s) = 0 := by
    intro s
    rw [hχ.completedLFunction_one_sub s, hRoot]
    ring
  have hZero2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    have h := hFE (-1)
    convert h using 2 <;> ring
  have hL_ne : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 := by
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num)
  have hΓ_ne : DirichletCharacter.gammaFactor χ (2 : ℂ) ≠ 0 :=
    s576_h576_gammaFactor_ne_zero_re χ (by norm_num)
  have hLam_ne : DirichletCharacter.completedLFunction χ (2 : ℂ) ≠ 0 := by
    rw [s576_h576_completed_eq_mul χ hN hΓ_ne]
    exact mul_ne_zero hL_ne hΓ_ne
  exact hLam_ne hZero2
private lemma s576_h576_LFunction_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) : DirichletCharacter.LFunction (star χ) (starRingEnd ℂ s) = starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hstar : star χ ≠ 1 := by
    rw [MulChar.star_eq_inv]
    exact inv_ne_one.mpr hne
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (star χ)) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hstar).differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hne (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) =
        DirichletCharacter.LFunction (star χ) z := by
    rw [DirichletCharacter.LFunction_eq_LSeries (star χ) hz,
      DirichletCharacter.LFunction_eq_LSeries χ (by rwa [Complex.conj_re]),
      LSeries, LSeries, conj_tsum]
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [Complex.natCast_arg]; positivity), conj_natCast]
    congr 1
  have heq : Set.EqOn (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)))
      (DirichletCharacter.LFunction (star χ)) Set.univ := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_univ (Set.mem_univ 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hgz z hz
  have h := heq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at h
  exact h.symm
private lemma s576_h576_gammaFactor_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : DirichletCharacter.gammaFactor (star χ) (starRingEnd ℂ s) = starRingEnd ℂ (DirichletCharacter.gammaFactor χ s) := by
  rcases χ.even_or_odd with hpar | hpar
  · have hp : (star χ).Even := by
      unfold DirichletCharacter.Even at hpar ⊢
      simp [MulChar.star_apply, hpar]
    rw [hpar.gammaFactor_def, hp.gammaFactor_def, Complex.Gammaℝ_conj]
  · have hp : (star χ).Odd := by
      unfold DirichletCharacter.Odd at hpar ⊢
      simp [MulChar.star_apply, hpar]
    rw [hpar.gammaFactor_def, hp.gammaFactor_def]
    have hc : starRingEnd ℂ s + 1 = starRingEnd ℂ (s + 1) := by rw [map_add, map_one]
    rw [hc, Complex.Gammaℝ_conj]
private lemma s576_h576_completedLFunction_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) : DirichletCharacter.completedLFunction (star χ) (starRingEnd ℂ s) = starRingEnd ℂ (DirichletCharacter.completedLFunction χ s) := by
  have hstar : star χ ≠ 1 := by
    rw [MulChar.star_eq_inv]
    exact inv_ne_one.mpr hne
  have hN := s576_h576_q_ne_one hne
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction (star χ)) Set.univ :=
    (DirichletCharacter.differentiable_completedLFunction hstar).differentiableOn.analyticOnNhd
      isOpen_univ
  have hg_an : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)))
      Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_completedLFunction hne
          (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) :
      DirichletCharacter.completedLFunction (star χ) z =
        starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)) := by
    have hz0 : 0 < z.re := by linarith
    have hcz : 1 < (starRingEnd ℂ z).re := by rwa [Complex.conj_re]
    have hΓ1 : DirichletCharacter.gammaFactor (star χ) z ≠ 0 :=
      s576_h576_gammaFactor_ne_zero_re (star χ) hz0
    have hΓ2 : DirichletCharacter.gammaFactor χ (starRingEnd ℂ z) ≠ 0 :=
      s576_h576_gammaFactor_ne_zero_re χ (by rw [Complex.conj_re]; linarith)
    rw [s576_h576_completed_eq_mul (star χ) hN hΓ1, s576_h576_completed_eq_mul χ hN hΓ2, map_mul]
    congr 1
    · have h := s576_h576_LFunction_star_conj χ hne (starRingEnd ℂ z)
      rwa [Complex.conj_conj] at h
    · have h := s576_h576_gammaFactor_star_conj χ (starRingEnd ℂ z)
      simpa [Complex.conj_conj] using h
  have hev : DirichletCharacter.completedLFunction (star χ) =ᶠ[nhds (2 : ℂ)]
      fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact hgz w hw
  have hEq : Set.EqOn (DirichletCharacter.completedLFunction (star χ))
      (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)))
      Set.univ :=
    hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hev
  have h := hEq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at h
  exact h
private lemma s576_h576_deriv_completed_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) : deriv (DirichletCharacter.completedLFunction (star χ)) (starRingEnd ℂ s) = starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction χ) s) := by
  have hfun : DirichletCharacter.completedLFunction (star χ) =
      fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)) := by
    funext z
    have h := s576_h576_completedLFunction_star_conj χ hne (starRingEnd ℂ z)
    rwa [Complex.conj_conj] at h
  rw [hfun]
  exact deriv_conj_conj' (DirichletCharacter.completedLFunction χ) s
private lemma s576_h576_logDeriv_completed_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) : logDeriv (DirichletCharacter.completedLFunction (star χ)) (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv (DirichletCharacter.completedLFunction χ) s) := by
  rw [logDeriv_apply, logDeriv_apply, s576_h576_deriv_completed_conj χ hne s,
    s576_h576_completedLFunction_star_conj χ hne s]
  exact (map_div₀ (starRingEnd ℂ) _ _).symm
private lemma s576_h576_logDeriv_completed_one_sub {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hΛ : DirichletCharacter.completedLFunction (star χ) s ≠ 0) : logDeriv (DirichletCharacter.completedLFunction χ) (1 - s) = -((Real.log (q : ℝ) : ℝ) : ℂ) - logDeriv (DirichletCharacter.completedLFunction (star χ)) s := by
  have hstar : star χ ≠ 1 := by
    rw [MulChar.star_eq_inv]
    exact inv_ne_one.mpr hne
  have hfe : (fun w : ℂ => DirichletCharacter.completedLFunction χ (1 - w)) =
      fun w : ℂ => (q : ℂ) ^ (w - 1 / 2) *
        (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) w) := by
    funext w
    have h := hχ.completedLFunction_one_sub w
    rw [show χ⁻¹ = star χ from (MulChar.star_eq_inv χ).symm] at h
    rw [h]
    ring
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hrn : DirichletCharacter.rootNumber χ ≠ 0 := s576_h576_rootNumber_ne_zero hχ hne
  have hpow : (q : ℂ) ^ (s - 1 / 2) ≠ 0 := by
    apply cpow_ne_zero_iff.mpr
    left
    exact hq0
  have hlogq : Complex.log ((q : ℂ)) = ((Real.log (q : ℝ) : ℝ) : ℂ) := by
    have hcast : ((q : ℝ) : ℂ) = (q : ℂ) := by push_cast; rfl
    rw [← hcast]
    exact (Complex.ofReal_log (by linarith : (0 : ℝ) ≤ (q : ℝ))).symm
  have hd1 : HasDerivAt (fun w : ℂ => DirichletCharacter.completedLFunction χ (1 - w))
      (deriv (DirichletCharacter.completedLFunction χ) (1 - s) * (-1)) s := by
    have h := (DirichletCharacter.differentiable_completedLFunction hne (1 - s)).hasDerivAt
    exact h.comp s ((hasDerivAt_id s).const_sub 1)
  have hdpow : HasDerivAt (fun w : ℂ => (q : ℂ) ^ (w - 1 / 2))
      ((q : ℂ) ^ (s - 1 / 2) * Complex.log (q : ℂ)) s := by
    have h := ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hq0)
    simpa using h
  have hdΛ : HasDerivAt (fun w : ℂ => DirichletCharacter.rootNumber χ *
      DirichletCharacter.completedLFunction (star χ) w)
      (DirichletCharacter.rootNumber χ *
        deriv (DirichletCharacter.completedLFunction (star χ)) s) s :=
    ((DirichletCharacter.differentiable_completedLFunction hstar s).hasDerivAt).const_mul
      (DirichletCharacter.rootNumber χ)
  have hd2 : HasDerivAt (fun w : ℂ => (q : ℂ) ^ (w - 1 / 2) *
      (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) w))
      ((q : ℂ) ^ (s - 1 / 2) * Complex.log (q : ℂ) *
          (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) s) +
        (q : ℂ) ^ (s - 1 / 2) *
          (DirichletCharacter.rootNumber χ *
            deriv (DirichletCharacter.completedLFunction (star χ)) s)) s := hdpow.mul hdΛ
  have hd1' : HasDerivAt (fun w : ℂ => (q : ℂ) ^ (w - 1 / 2) *
      (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) w))
      (deriv (DirichletCharacter.completedLFunction χ) (1 - s) * (-1)) s := by
    rw [← hfe]
    exact hd1
  have huniq := hd1'.unique hd2
  have hval : DirichletCharacter.completedLFunction χ (1 - s) =
      (q : ℂ) ^ (s - 1 / 2) *
        (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) s) :=
    congrFun hfe s
  rw [logDeriv_apply, logDeriv_apply, hval]
  have hnum : deriv (DirichletCharacter.completedLFunction χ) (1 - s) =
      -((q : ℂ) ^ (s - 1 / 2) * Complex.log (q : ℂ) *
          (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction (star χ) s) +
        (q : ℂ) ^ (s - 1 / 2) *
          (DirichletCharacter.rootNumber χ *
            deriv (DirichletCharacter.completedLFunction (star χ)) s)) := by
    linear_combination -huniq
  rw [hnum, hlogq]
  have key : ∀ P L E Λ0 Λ1 : ℂ, P ≠ 0 → E ≠ 0 → Λ0 ≠ 0 →
      -(P * L * (E * Λ0) + P * (E * Λ1)) / (P * (E * Λ0)) = -L - Λ1 / Λ0 := by
    intro P L E Λ0 Λ1 hP hE hΛ0
    field_simp
    ring
  exact key _ _ _ _ _ hpow hrn hΛ
private lemma s576_h576_im_logDeriv_completed_symm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {u T : ℝ} (hT : T ≠ 0) (hL1 : DirichletCharacter.LFunction χ ((u : ℂ) + (T : ℂ) * I) ≠ 0) (hL2 : DirichletCharacter.LFunction χ (((1 - u : ℝ) : ℂ) + (T : ℂ) * I) ≠ 0) : (logDeriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + (T : ℂ) * I)).im = (logDeriv (DirichletCharacter.completedLFunction χ) (((1 - u : ℝ) : ℂ) + (T : ℂ) * I)).im := by
  let z : ℂ := (u : ℂ) + (T : ℂ) * I
  let w : ℂ := ((1 - u : ℝ) : ℂ) + (T : ℂ) * I
  have hN := s576_h576_q_ne_one hne
  have hzim : z.im = T := by simp [z]
  have hwim : w.im = T := by simp [w]
  have hg1 : DirichletCharacter.gammaFactor χ z ≠ 0 :=
    s576_h576_gammaFactor_ne_zero_im χ (by rw [hzim]; exact hT)
  have hgw : DirichletCharacter.gammaFactor χ w ≠ 0 :=
    s576_h576_gammaFactor_ne_zero_im χ (by rw [hwim]; exact hT)
  have hLamw : DirichletCharacter.completedLFunction χ w ≠ 0 := by
    rw [s576_h576_completed_eq_mul χ hN hgw]
    exact mul_ne_zero hL2 hgw
  have hstarw : DirichletCharacter.completedLFunction (star χ) (starRingEnd ℂ w) ≠ 0 := by
    rw [s576_h576_completedLFunction_star_conj χ hne w]
    simpa using hLamw
  have hwconj : starRingEnd ℂ w = 1 - z := by
    dsimp [z, w]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hFE := s576_h576_logDeriv_completed_one_sub hχ hne (s := starRingEnd ℂ w) hstarw
  have h1 : 1 - starRingEnd ℂ w = z := by rw [hwconj]; ring
  rw [h1] at hFE
  rw [hFE, s576_h576_logDeriv_completed_star_conj χ hne w]
  have hw' : w = ((1 - u : ℝ) : ℂ) + (T : ℂ) * I := by dsimp [w]
  rw [← hw']
  have hlogqim : (Complex.log ((q : ℕ) : ℂ)).im = 0 := by
    rw [Complex.log_im]
    have hcast : ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
  simp [Complex.neg_im, Complex.conj_im, hlogqim]
private lemma s576_h576_differentiableAt_Gammaℝ {w : ℂ} (hw : w.im ≠ 0) : DifferentiableAt ℂ Complex.Gammaℝ w := by
  unfold Complex.Gammaℝ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w := by
    exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w := by
    have hd : DifferentiableAt ℂ Complex.Gamma (w / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have him : w.im / 2 = 0 := by
        have := congrArg Complex.im hm
        simpa using this
      exact hw (by linarith)
    exact hd.comp w (by fun_prop)
  exact h1.mul h2
private lemma s576_h576_differentiableAt_gammaFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.im ≠ 0) : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with h | h
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      funext z; exact h.gammaFactor_def z
    rw [hfun]
    exact s576_h576_differentiableAt_Gammaℝ hs
  · have hfun : DirichletCharacter.gammaFactor χ = fun z => Complex.Gammaℝ (z + 1) := by
      funext z; exact h.gammaFactor_def z
    rw [hfun]
    have hcomp : DifferentiableAt ℂ (fun z => Complex.Gammaℝ (z + 1)) s := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z + 1) s := by fun_prop
      exact (s576_h576_differentiableAt_Gammaℝ (w := s + 1) (by simpa using hs)).comp s h1
    exact hcomp
private lemma s576_h576_logDeriv_Gammaℝ {w : ℂ} (hw : w.im ≠ 0) : logDeriv Complex.Gammaℝ w = -((Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2) * Complex.digamma (w / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw2_ne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
    intro m hm
    have him : w.im / 2 = 0 := by
      have := congrArg Complex.im hm
      simpa using this
    exact hw (by linarith)
  let g : ℂ → ℂ := fun z => (Real.pi : ℂ) ^ (-z / 2)
  let h : ℂ → ℂ := fun z => Complex.Gamma (z / 2)
  have hg_ne : g w ≠ 0 := by
    dsimp [g]
    exact cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hh_ne : h w ≠ 0 := by
    dsimp [h]
    exact Complex.Gamma_ne_zero (fun m hm => hw2_ne m hm)
  have hg_d : DifferentiableAt ℂ g w := by
    dsimp [g]
    exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi))
  have hh_d : DifferentiableAt ℂ h w := by
    dsimp [h]
    exact (Complex.differentiableAt_Gamma _ (fun m hm => hw2_ne m hm)).comp w (by fun_prop)
  have hfun : Complex.Gammaℝ = g * h := by
    funext z
    rfl
  rw [hfun, logDeriv_mul w hg_ne hh_ne hg_d hh_d]
  have hlogpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) := by
    rw [Complex.ofReal_log Real.pi_pos.le]
  have hg_deriv : HasDerivAt g (g w * (Complex.log (Real.pi : ℂ) * (-1 / 2))) w := by
    dsimp [g]
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) w := by
      simpa using ((hasDerivAt_id w).neg).div_const 2
    have hh := hlin.const_cpow (Or.inl hpi)
    convert hh using 1
    ring
  have hg_log : logDeriv g w = -((Real.log Real.pi / 2 : ℝ) : ℂ) := by
    rw [logDeriv_apply, hg_deriv.deriv]
    field_simp [hg_ne]
    rw [hlogpi]
    push_cast
    ring
  have hcomp : logDeriv h w = (1 / 2) * Complex.digamma (w / 2) := by
    dsimp [h]
    have hgd : DifferentiableAt ℂ (fun z : ℂ => z / 2) w := by fun_prop
    have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2)
      (Complex.differentiableAt_Gamma _ (fun m hm => hw2_ne m hm)) hgd
    have hder : deriv (fun z : ℂ => z / 2) w = 1 / 2 := by
      have hh := ((hasDerivAt_id w).div_const 2).deriv
      simpa using hh
    rw [Function.comp_def] at hcomp
    rw [hcomp, hder, Complex.digamma_def]
    ring
  rw [hg_log, hcomp]
private lemma s576_h576_logDeriv_gammaFactor_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a : ℝ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {u T : ℝ} (hT : T ≠ 0) : (logDeriv (DirichletCharacter.gammaFactor χ) ((u : ℂ) + (T : ℂ) * I)).im = (1 / 2) * (Complex.digamma ((((u + a) / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).im := by
  have him : ((u : ℂ) + (T : ℂ) * I).im = T := by simp
  rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      funext z; exact he.gammaFactor_def z
    rw [hfun, s576_h576_logDeriv_Gammaℝ (by rw [him]; exact hT)]
    have h2 : (((u : ℂ) + (T : ℂ) * I) / 2) =
        (((u / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h2]
    simp
  · have hfun : DirichletCharacter.gammaFactor χ = fun z => Complex.Gammaℝ (z + 1) := by
      funext z; exact ho.gammaFactor_def z
    rw [hfun]
    have hcomp := logDeriv_comp (f := Complex.Gammaℝ) (g := fun z : ℂ => z + 1)
      (s576_h576_differentiableAt_Gammaℝ (w := ((u : ℂ) + (T : ℂ) * I) + 1)
        (by rw [Complex.add_im, him]; simpa using hT)) (by fun_prop)
    have hder : deriv (fun z : ℂ => z + 1) ((u : ℂ) + (T : ℂ) * I) = 1 := by
      simpa using (hasDerivAt_id ((u : ℂ) + (T : ℂ) * I)).add_const 1 |>.deriv
    rw [show (fun z => Complex.Gammaℝ (z + 1)) =
        Complex.Gammaℝ ∘ (fun z : ℂ => z + 1) from rfl, hcomp, hder]
    rw [s576_h576_logDeriv_Gammaℝ (w := ((u : ℂ) + (T : ℂ) * I) + 1)
      (by rw [Complex.add_im, him]; simpa using hT)]
    have h2 : ((((u : ℂ) + (T : ℂ) * I) + 1) / 2) =
        ((((u + 1) / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h2]
    simp
private lemma s576_h576_logDeriv_L_eq_completed_sub_gamma {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {s : ℂ} (hΓ : s.im ≠ 0) (hL : DirichletCharacter.LFunction χ s ≠ 0) : logDeriv (DirichletCharacter.LFunction χ) s = logDeriv (DirichletCharacter.completedLFunction χ) s - logDeriv (DirichletCharacter.gammaFactor χ) s := by
  have hN := s576_h576_q_ne_one hne
  have hγ : DirichletCharacter.gammaFactor χ s ≠ 0 := s576_h576_gammaFactor_ne_zero_im χ hΓ
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
      fun z => DirichletCharacter.LFunction χ z * DirichletCharacter.gammaFactor χ z := by
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} :=
      isOpen_ne_fun Complex.continuous_im continuous_const
    filter_upwards [hopen.mem_nhds hΓ] with z hz
    exact s576_h576_completed_eq_mul χ hN (s576_h576_gammaFactor_ne_zero_im χ hz)
  have hcongr := logDeriv_congr_nhds hev
  have hval : logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (fun z => DirichletCharacter.LFunction χ z *
        DirichletCharacter.gammaFactor χ z) s := hcongr.self_of_nhds
  rw [hval]
  rw [show (fun z => DirichletCharacter.LFunction χ z *
        DirichletCharacter.gammaFactor χ z) =
      (DirichletCharacter.LFunction χ * DirichletCharacter.gammaFactor χ) from rfl]
  rw [logDeriv_mul s hL hγ (DirichletCharacter.differentiable_LFunction hne s)
    (s576_h576_differentiableAt_gammaFactor χ hΓ)]
  ring
private lemma s576_h576_LFunction_zero_iff_reflect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : T ≠ 0) (σ : ℝ) : DirichletCharacter.LFunction χ (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) = 0 ↔ DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) = 0 := by
  let z : ℂ := (σ : ℂ) + (T : ℂ) * I
  let w : ℂ := ((1 - σ : ℝ) : ℂ) + (T : ℂ) * I
  have hN := s576_h576_q_ne_one hne
  have hzim : z.im = T := by simp [z]
  have hwim : w.im = T := by simp [w]
  have hgz : DirichletCharacter.gammaFactor χ z ≠ 0 :=
    s576_h576_gammaFactor_ne_zero_im χ (by rw [hzim]; exact hT)
  have hgw : DirichletCharacter.gammaFactor χ w ≠ 0 :=
    s576_h576_gammaFactor_ne_zero_im χ (by rw [hwim]; exact hT)
  have hLz : DirichletCharacter.completedLFunction χ z = 0 ↔
      DirichletCharacter.LFunction χ z = 0 := by
    rw [s576_h576_completed_eq_mul χ hN hgz, mul_eq_zero]
    simp [hgz]
  have hLw : DirichletCharacter.completedLFunction χ w = 0 ↔
      DirichletCharacter.LFunction χ w = 0 := by
    rw [s576_h576_completed_eq_mul χ hN hgw, mul_eq_zero]
    simp [hgw]
  have hwconj : w = 1 - starRingEnd ℂ z := by
    dsimp [z, w]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hFE := hχ.completedLFunction_one_sub (1 - z)
  have hFE' : DirichletCharacter.completedLFunction χ z =
      (q : ℂ) ^ ((1 - z) - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - z) := by
    simpa using hFE
  have hstar_eq : χ⁻¹ = star χ := (MulChar.star_eq_inv χ).symm
  rw [hstar_eq] at hFE'
  have hsc := s576_h576_completedLFunction_star_conj χ hne w
  have h1z : 1 - z = starRingEnd ℂ w := by
    dsimp [z, w]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [h1z, hsc] at hFE'
  have hqne : (q : ℂ) ^ (starRingEnd ℂ w - 1 / 2) ≠ 0 := by
    apply cpow_ne_zero_iff.mpr
    left
    exact_mod_cast NeZero.ne q
  have hrn := s576_h576_rootNumber_ne_zero hχ hne
  have hif : DirichletCharacter.completedLFunction χ z = 0 ↔
      DirichletCharacter.completedLFunction χ w = 0 := by
    rw [hFE']
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hqne
        · exact absurd h4 hrn
      · exact (map_eq_zero (starRingEnd ℂ)).mp h3
    · intro h
      rw [h]
      simp
  rw [← hLw, ← hLz, hif]
private lemma s576_h576_intervalIntegral_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) : (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) (f := f) (a := a) (b := b) hf
  simpa using h.symm
private lemma s576_h576_digamma_continuousAt {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt Complex.digamma z := by
  have hd : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have him : z.im = 0 := by
      have := congrArg Complex.im hm
      simpa using this
    exact hz him
  have hne : Complex.Gamma z ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have him : z.im = 0 := by
      have := congrArg Complex.im hm
      simpa using this
    exact hz him
  have hA : AnalyticAt ℂ Complex.Gamma z := (Meromorphic.Gamma z).analyticAt hd.continuousAt
  simpa only [Complex.digamma_def, logDeriv] using hA.deriv.continuousAt.div hA.continuousAt hne
private lemma s576_h576_hasDerivAt_theta {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {T : ℝ} {g : ℝ → ℂ} {x : ℝ} (hgcont : ContinuousAt g x) (hgexp : Complex.exp ∘ g =ᶠ[𝓝 x] fun y : ℝ => DirichletCharacter.LFunction χ ((y : ℂ) + (T : ℂ) * I)) : HasDerivAt (fun y : ℝ => (g y).im) ((logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im) x := by
  let f : ℝ → ℂ := fun y : ℝ => DirichletCharacter.LFunction χ ((y : ℂ) + (T : ℂ) * I)
  have hLd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I) :=
    DirichletCharacter.differentiable_LFunction hne _
  have hf' : HasDerivAt f
      (deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) x := by
    have hd := ((hLd.hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I))).comp_ofReal)
    simpa [f] using hd
  have hgexp' : Complex.exp ∘ g =ᶠ[𝓝 x] f := hgexp
  have hderiv : HasDerivAt g
      (deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I) / f x) x :=
    s576_hasDerivAt_log_lift585 hgcont hf' hgexp'
  have hderiv' : HasDerivAt g
      (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) x := by
    simpa only [logDeriv_apply, f] using hderiv
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hderiv'
  have hEqfun : (⇑Complex.imCLM ∘ g) = fun y : ℝ => (g y).im := by
    funext y
    simp [Complex.imCLM_apply]
  rw [hEqfun] at him
  exact him
private lemma s576_h576_phase_reflection {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : T ≠ 0) (hzero : ∀ σ ∈ Icc (-1/2 : ℝ) 2, DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0) {g : ℝ → ℂ} (hgcont : ContinuousOn g (Icc (-1/2 : ℝ) 2)) (hgexp : ∀ x ∈ Icc (-1/2 : ℝ) 2, Complex.exp (g x) = DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)) {a : ℝ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {σ : ℝ} (hσ1 : 1/2 ≤ σ) (hσ2 : σ ≤ 3/2) : (g σ).im + (g (1 - σ)).im - 2 * (g (1 / 2)).im = -(∫ t in (0 : ℝ)..((σ - 1 / 2) / 2), (Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I + (t : ℂ)) - Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I - (t : ℂ))).im) := by
  let L := DirichletCharacter.LFunction χ
  let F : ℝ → ℂ := fun u => logDeriv L ((u : ℂ) + (T : ℂ) * I)
  let θ : ℝ → ℝ := fun u => (g u).im
  let z0 : ℂ := ((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I
  let H : ℝ → ℝ := fun t => (Complex.digamma (z0 + (t : ℂ)) - Complex.digamma (z0 - (t : ℂ))).im
  have hHcont : Continuous H := by
    have hcontz : ∀ t : ℝ, z0.im ≠ 0 := by
      intro t
      have : z0.im = T / 2 := by simp [z0]
      rw [this]; exact div_ne_zero hT (by norm_num)
    have hcontp : Continuous (fun t : ℝ => Complex.digamma (z0 + (t : ℂ))) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hd := s576_h576_digamma_continuousAt (z := z0 + (t : ℂ)) (by
        simpa using hcontz t)
      have hline : ContinuousAt (fun s : ℝ => z0 + (s : ℂ)) t := by fun_prop
      exact ContinuousAt.comp hd hline
    have hcontm : Continuous (fun t : ℝ => Complex.digamma (z0 - (t : ℂ))) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hd := s576_h576_digamma_continuousAt (z := z0 - (t : ℂ)) (by
        simpa using hcontz t)
      have hline : ContinuousAt (fun s : ℝ => z0 - (s : ℂ)) t := by fun_prop
      exact ContinuousAt.comp hd hline
    exact Complex.continuous_im.comp (hcontp.sub hcontm)
  have hgexp_nhds : ∀ y : ℝ, -1 / 2 < y → y < 2 →
      Complex.exp ∘ g =ᶠ[𝓝 y] fun z : ℝ => L ((z : ℂ) + (T : ℂ) * I) := by
    intro y hy1 hy2
    filter_upwards [Icc_mem_nhds hy1 hy2] with z hz
    simpa [Function.comp_def, L] using hgexp z hz
  have hgcont_nhds : ∀ y : ℝ, -1 / 2 < y → y < 2 → ContinuousAt g y := by
    intro y hy1 hy2
    exact hgcont.continuousAt (Icc_mem_nhds hy1 hy2)
  have hderiv_theta : ∀ y : ℝ, -1 / 2 < y → y < 2 →
      HasDerivAt θ (F y).im y := by
    intro y hy1 hy2
    exact s576_h576_hasDerivAt_theta hne (hgcont_nhds y hy1 hy2) (hgexp_nhds y hy1 hy2)
  have hderiv_zero : ∀ u ∈ Ioo (1 / 2 : ℝ) σ,
      HasDerivAt (fun s : ℝ => (θ s + θ (1 - s) - 2 * θ (1 / 2)) +
        ∫ t in (0 : ℝ)..((s - 1 / 2) / 2), H t) 0 u := by
    intro u hu
    have hu_lo : -1 / 2 < u := by linarith [hu.1]
    have hu_hi : u < 2 := by linarith [hu.2, hσ2]
    have hu1_lo : -1 / 2 < 1 - u := by linarith [hu.2, hσ2]
    have hu1_hi : 1 - u < 2 := by linarith [hu.1]
    have hθu : HasDerivAt θ (F u).im u := hderiv_theta u hu_lo hu_hi
    have hθ1u : HasDerivAt θ (F (1 - u)).im (1 - u) :=
      hderiv_theta (1 - u) hu1_lo hu1_hi
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
      (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => θ (1 - s)) (-(F (1 - u)).im) u := by
      have hc := hθ1u.comp u hlin
      simpa [Function.comp_def] using hc
    have hG : HasDerivAt (fun s : ℝ => θ s + θ (1 - s) - 2 * θ (1 / 2))
        ((F u).im - (F (1 - u)).im) u := by
      have h := (hθu.add h2).sub (hasDerivAt_const u (2 * θ (1 / 2)))
      convert h using 1
      ring
    have hlin2 : HasDerivAt (fun s : ℝ => (s - 1 / 2) / 2) (1 / 2) u := by
      have h := ((hasDerivAt_id u).sub_const (1 / 2)).div_const 2
      simpa using h
    have hJbase : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..s, H t)
        (H ((u - 1 / 2) / 2)) ((u - 1 / 2) / 2) :=
      (hHcont.integral_hasStrictDerivAt (0 : ℝ) ((u - 1 / 2) / 2)).hasDerivAt
    have hI : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..((s - 1 / 2) / 2), H t)
        (H ((u - 1 / 2) / 2) * (1 / 2)) u := by
      have hc := hJbase.comp u hlin2
      simpa [Function.comp_def, mul_comm] using hc
    have hsum := hG.add hI
    have hpt : (F u).im - (F (1 - u)).im = -(H ((u - 1 / 2) / 2) * (1 / 2)) := by
      have hzim : (((u : ℂ) + (T : ℂ) * I)).im = T := by simp
      have hz1im : ((((1 - u : ℝ) : ℂ) + (T : ℂ) * I)).im = T := by simp
      have hLu : L ((u : ℂ) + (T : ℂ) * I) ≠ 0 := by
        apply hzero u
        constructor <;> linarith [hu.1, hu.2, hσ2]
      have hL1u : L (((1 - u : ℝ) : ℂ) + (T : ℂ) * I) ≠ 0 := by
        apply hzero (1 - u)
        constructor <;> linarith [hu.1, hu.2, hσ2]
      have hEq1 := s576_h576_logDeriv_L_eq_completed_sub_gamma hne (by rw [hzim]; exact hT) hLu
      have hEq2 := s576_h576_logDeriv_L_eq_completed_sub_gamma hne (by rw [hz1im]; exact hT) hL1u
      have hsym := s576_h576_im_logDeriv_completed_symm hχ hne hT hLu hL1u
      have hg1 := s576_h576_logDeriv_gammaFactor_im (χ := χ) ha (u := u) hT
      have hg2 := s576_h576_logDeriv_gammaFactor_im (χ := χ) ha (u := 1 - u) hT
      have h1 : (F u).im =
          (logDeriv (DirichletCharacter.completedLFunction χ)
            ((u : ℂ) + (T : ℂ) * I)).im -
          (logDeriv (DirichletCharacter.gammaFactor χ) ((u : ℂ) + (T : ℂ) * I)).im := by
        dsimp [F]
        rw [hEq1]
        simp
      have h2 : (F (1 - u)).im =
          (logDeriv (DirichletCharacter.completedLFunction χ)
            (((1 - u : ℝ) : ℂ) + (T : ℂ) * I)).im -
          (logDeriv (DirichletCharacter.gammaFactor χ)
            (((1 - u : ℝ) : ℂ) + (T : ℂ) * I)).im := by
        dsimp [F]
        rw [hEq2]
        simp
      have hzp : (((u + a) / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I =
          z0 + (((u - 1 / 2) / 2 : ℝ) : ℂ) := by
        dsimp [z0]; push_cast; ring
      have hzm : ((((1 - u) + a) / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I =
          z0 - (((u - 1 / 2) / 2 : ℝ) : ℂ) := by
        dsimp [z0]; push_cast; ring
      rw [h1, h2, hsym, hg1, hg2, hzp, hzm]
      simp only [H, Complex.sub_im]
      ring
    rw [hpt] at hsum
    convert hsum using 1
    ring
  have hFcont : ContinuousOn (fun s : ℝ => (θ s + θ (1 - s) - 2 * θ (1 / 2)) +
      ∫ t in (0 : ℝ)..((s - 1 / 2) / 2), H t) (Icc (1 / 2 : ℝ) σ) := by
    have hgim : ContinuousOn (fun x : ℝ => (g x).im) (Icc (-1 / 2 : ℝ) 2) :=
      Complex.continuous_im.comp_continuousOn hgcont
    have hθcont : ContinuousOn θ (Icc (1 / 2 : ℝ) σ) :=
      hgim.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hσ2]⟩)
    have hGcont : ContinuousOn (fun s : ℝ => θ s + θ (1 - s) - 2 * θ (1 / 2)) (Icc (1 / 2 : ℝ) σ) := by
      have hθ1 : ContinuousOn (fun s : ℝ => θ (1 - s)) (Icc (1 / 2 : ℝ) σ) := by
        refine hgim.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro s hs
        exact ⟨by linarith [hs.2, hσ2], by linarith [hs.1]⟩
      exact (hθcont.add hθ1).sub continuousOn_const
    have hJcont : ContinuousOn (fun s : ℝ => ∫ t in (0 : ℝ)..((s - 1 / 2) / 2), H t)
        (Icc (1 / 2 : ℝ) σ) := by
      have hdiff : Differentiable ℝ (fun s : ℝ => ∫ t in (0 : ℝ)..((s - 1 / 2) / 2), H t) := by
        intro u
        have hlin2 : HasDerivAt (fun s : ℝ => (s - 1 / 2) / 2) (1 / 2) u := by
          have h := ((hasDerivAt_id u).sub_const (1 / 2)).div_const 2
          simpa using h
        have hJbase : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..s, H t)
            (H ((u - 1 / 2) / 2)) ((u - 1 / 2) / 2) :=
          (hHcont.integral_hasStrictDerivAt (0 : ℝ) ((u - 1 / 2) / 2)).hasDerivAt
        exact (hJbase.comp u hlin2).differentiableAt
      exact hdiff.continuous.continuousOn
    exact hGcont.add hJcont
  have hzeroF : (∫ s in (1 / 2 : ℝ)..σ, (0 : ℝ)) =
      ((θ σ + θ (1 - σ) - 2 * θ (1 / 2)) +
        ∫ t in (0 : ℝ)..((σ - 1 / 2) / 2), H t) -
      ((θ (1 / 2) + θ (1 - 1 / 2) - 2 * θ (1 / 2)) +
        ∫ t in (0 : ℝ)..(((1 / 2) - 1 / 2) / 2), H t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ1 hFcont
      (fun u hu => hderiv_zero u hu) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, sub_zero] at hzeroF
  have hkeys : θ σ + θ (1 - σ) - 2 * θ (1 / 2) =
      - (∫ t in (0 : ℝ)..((σ - 1 / 2) / 2), H t) := by
    have h01 : θ (1 / 2) + θ (1 - 1 / 2) - 2 * θ (1 / 2) = 0 := by ring_nf
    have hint0 : ∫ t in (0 : ℝ)..(((1 / 2 : ℝ) - 1 / 2) / 2), H t = 0 := by simp
    rw [h01, hint0, add_zero] at hzeroF
    linarith
  simpa [θ, H, z0] using hkeys
private lemma s576_h576_zeta_re_eq_tsum_rpow {σ : ℝ} (hσ : 1 < σ) : (riemannZeta ((σ : ℝ) : ℂ)).re = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  have hs : (1 : ℝ) < (((σ : ℝ)) : ℂ).re := by simpa using hσ
  have hσ0 : ¬ (σ = 0) := by linarith
  have hsumm : Summable fun n : ℕ => 1 / (n : ℂ) ^ ((σ : ℝ) : ℂ) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs, Complex.re_tsum hsumm]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : ¬ ((σ : ℝ) : ℂ) = 0 := by simpa using hσ0
    simp [Complex.zero_cpow h1, Real.zero_rpow (by linarith : (-σ : ℝ) ≠ 0)]
  · have h1 : (n : ℂ) ^ ((σ : ℝ) : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [h1, one_div, ← Complex.ofReal_inv, Complex.ofReal_re,
      Real.rpow_neg (Nat.cast_nonneg n)]
private lemma s576_h576_hasSum_sub_shift_of_antitone {g : ℕ → ℝ} (hanti : Antitone g) (hg : Tendsto g atTop (𝓝 0)) : HasSum (fun n : ℕ => g n - g (n + 1)) (g 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ g n - g (n + 1) :=
    fun n => sub_nonneg.mpr (hanti (Nat.le_succ n))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpartial : ∀ n : ℕ, ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, (g i - g (i + 1))
        = -∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_range_sub]
    ring
  simp only [hpartial]
  simpa using tendsto_const_nhds.sub hg
private lemma s576_h576_rpow_neg_half_diff_ge {x : ℝ} (hx : 1 ≤ x) : (1 / 2) * (x + 1) ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) - (x + 1) ^ (-(1 / 2 : ℝ)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hab : x < x + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Icc x (x + 1)) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : 0 < t := by linarith [ht.1]
      linarith
    exact (Real.continuousAt_rpow_const t (-(1 / 2)) (Or.inl ht0)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo x (x + 1),
      HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact Real.hasDerivAt_rpow_const (Or.inl ht0)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
    (fun t : ℝ => (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) hab hcont hderiv
  have hone : (x + 1) - x = (1 : ℝ) := by ring
  rw [hone, div_one] at hslope
  have hcpos : (0 : ℝ) < c := by linarith [hc.1]
  have hcle : c ≤ x + 1 := le_of_lt hc.2
  have hmono : (x + 1) ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hcpos hcle (by norm_num)
  have hrewrite : (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ) - 1) =
      -((1 / 2) * c ^ (-(3 / 2 : ℝ))) := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
    ring
  rw [hrewrite] at hslope
  linarith
private lemma s576_h576_zeta_three_halves_le_three : (riemannZeta (((3 : ℝ) / 2 : ℝ) : ℂ)).re ≤ 3 := by
  have hσ : (1 : ℝ) < 3 / 2 := by norm_num
  rw [s576_h576_zeta_re_eq_tsum_rpow hσ]
  have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ Finset.range 2, (((i : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
    norm_num [Finset.sum_range_succ]
  have hshift : Summable fun i : ℕ => (((i + 2 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (summable_nat_add_iff 2).mpr hsumm
  set G : ℕ → ℝ := fun i => ((((i : ℕ)) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) with hG
  have hanti : Antitone G := by
    intro a b hab
    have h1 : ((a : ℝ) + 1) ≤ ((b : ℝ) + 1) := by
      have h2 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have hGtend : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun i : ℕ => ((i : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.comp h2
  have htel : HasSum (fun i : ℕ => G i - G (i + 1)) (G 0) :=
    s576_h576_hasSum_sub_shift_of_antitone hanti hGtend
  have htel2 : HasSum (fun i : ℕ => 2 * (G i - G (i + 1))) 2 := by
    have h := htel.mul_left 2
    rw [show G 0 = 1 by norm_num [hG]] at h
    simpa using h
  have hkey : ∀ i : ℕ, (((i + 2 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (G i - G (i + 1)) := by
    intro i
    have hx : (1 : ℝ) ≤ ((i : ℝ) + 1) := by
      have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have h := s576_h576_rpow_neg_half_diff_ge hx
    have hG0 : G i = ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := rfl
    have hG1 : G (i + 1) = ((i : ℝ) + 1 + 1) ^ (-(1 / 2 : ℝ)) := by
      simp only [hG]
      push_cast
      ring_nf
    have hcast : (((i + 2 : ℕ)) : ℝ) = ((i : ℝ) + 1 + 1) := by push_cast; ring
    rw [hG0, hG1, hcast]
    calc ((i : ℝ) + 1 + 1) ^ (-(3 / 2 : ℝ))
        = 2 * ((1 / 2) * (((i : ℝ) + 1 + 1) ^ (-(3 / 2 : ℝ)))) := by ring
      _ ≤ 2 * ((((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) -
            (((i : ℝ) + 1 + 1) ^ (-(1 / 2 : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left h (by norm_num)
  have htail : ∑' i : ℕ, (((i + 2 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 :=
    (hshift.tsum_le_tsum hkey htel2.summable).trans_eq htel2.tsum_eq
  rw [← hsplit, hhead]
  linarith
private lemma s576_h576_zeta_two_le_two : (riemannZeta (((2 : ℝ) : ℂ))).re ≤ 2 := by
  rw [s576_h576_zeta_re_eq_tsum_rpow (by norm_num : (1:ℝ) < 2)]
  have ht : (∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))) = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    refine tsum_congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h | hn
    · subst h; simp
    · rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
      field_simp
  rw [ht]
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  nlinarith
private lemma s576_h576_zeta_two_pos : 0 < (riemannZeta (((2 : ℝ) : ℂ))).re := by
  rw [s576_h576_zeta_re_eq_tsum_rpow (by norm_num : (1:ℝ) < 2)]
  have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
    fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpos : 0 < (1 : ℝ) ^ (-(2 : ℝ)) := by norm_num
  have hle0 := hsumm.le_tsum 1 (fun n _ => hnonneg n)
  have hle : (1 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
    have h1 : (1 : ℝ) ^ (-(2 : ℝ)) = 1 := by norm_num
    simpa [h1] using hle0
  exact lt_of_lt_of_le zero_lt_one hle
private lemma s576_h576_zeta_three_halves_pos : 0 < (riemannZeta (((3 : ℝ) / 2 : ℝ) : ℂ)).re := by
  rw [s576_h576_zeta_re_eq_tsum_rpow (by norm_num : (1:ℝ) < 3/2)]
  have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpos : 0 < (1 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
  have hle0 := hsumm.le_tsum 1 (fun n _ => hnonneg n)
  have hle : (1 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (1 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by norm_num
    simpa [h1] using hle0
  exact lt_of_lt_of_le zero_lt_one hle
private lemma s576_h576_neg_log_one_sub_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : -Real.log (1 - r) ≤ 2 * r := by
  have hpos : 0 < 1 - r := by linarith
  have heq : -Real.log (1 - r) = Real.log ((1 - r)⁻¹) := by
    rw [Real.log_inv]
  rw [heq, Real.log_le_iff_le_exp (inv_pos.mpr hpos)]
  have hexp : 1 + 2 * r ≤ Real.exp (2 * r) := by
    simpa [add_comm] using (Real.add_one_le_exp (2 * r))
  have hfrac : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  linarith
private lemma s576_h576_norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ < 1) : ‖Complex.log (1 - z)‖ ≤ -Real.log (1 - ‖z‖) := by
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz
  have hreal : HasSum (fun n : ℕ => r ^ n / (n : ℝ)) (-Real.log (1 - r)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := r)
      (by simpa [abs_of_nonneg hr0] using hr1)
    have h' : HasSum (fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) (n + 1))
        (-Real.log (1 - r)) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hsumm' : Summable (fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) (n + 1)) :=
      h'.summable
    have hsumm : Summable (fun n : ℕ => r ^ n / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp hsumm'
    have h2 := hsumm.tsum_eq_zero_add
    simp only [Nat.cast_zero, pow_zero, div_zero, zero_add] at h2
    rw [← h'.tsum_eq, ← h2]
    exact hsumm.hasSum
  have heqnorm : (fun n : ℕ => ‖z ^ n / (n : ℂ)‖) =
      fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) n := by
    funext n
    simp [r, Complex.norm_natCast]
  have hsumm_norm : Summable (fun n : ℕ => ‖z ^ n / (n : ℂ)‖) := by
    rw [heqnorm]; exact hreal.summable
  have hcs := Complex.hasSum_taylorSeries_neg_log hz
  have hts := hcs.tsum_eq
  have hlog : Complex.log (1 - z) = -(∑' n : ℕ, z ^ n / (n : ℂ)) := by
    rw [hts]
    ring
  rw [hlog, norm_neg]
  calc ‖∑' n : ℕ, z ^ n / (n : ℂ)‖
      ≤ ∑' n : ℕ, ‖z ^ n / (n : ℂ)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℕ, r ^ n / (n : ℝ) := by rw [heqnorm]
    _ = -Real.log (1 - r) := hreal.tsum_eq
private lemma s576_h576_summable_neg_log_prime {σ : ℝ} (hσ : 3 / 2 ≤ σ) : Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-σ))) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((Nat.Primes.summable_rpow.mpr (by linarith : -σ < -1)).mul_left 2)
  · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    have hlt1 : (p : ℝ) ^ (-σ) ≤ 1 / 2 := h1.trans (h2.trans_eq h3)
    have hnn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    have hhalf : (p : ℝ) ^ (-σ) ≤ 1 / 2 := h1.trans (h2.trans_eq h3)
    have hnonneg : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have := s576_h576_neg_log_one_sub_le_two_mul hnonneg hhalf
    simpa [mul_comm] using this
private lemma s576_h576_tsum_neg_log_prime_eq_log_zeta {σ : ℝ} (hσ : 1 < σ) : (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) = Real.log ((riemannZeta ((σ : ℝ) : ℂ)).re) := by
  have hp_lt (p : Nat.Primes) : (p : ℝ) ^ (-σ) < 1 := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by
      have := p.prop.one_lt
      exact_mod_cast this
    have hpow : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (lt_trans zero_lt_one hσ)
    have h := inv_lt_one_of_one_lt₀ hpow
    rw [Real.rpow_neg hp0.le]
    simpa using h
  have hterm (p : Nat.Primes) :
      -Complex.log (1 - (p : ℂ) ^ (-((σ : ℝ) : ℂ))) =
        ((-Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hbase : (1 : ℂ) - (p : ℂ) ^ (-((σ : ℝ) : ℂ)) =
        ((1 - (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      have hexp : -((σ : ℝ) : ℂ) = ((-σ : ℝ) : ℂ) := by push_cast; ring
      rw [hexp]
      have hcast : (p : ℂ) = (((p : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ))]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [hbase]
    have hpos : 0 ≤ 1 - (p : ℝ) ^ (-σ) := by linarith [hp_lt p]
    rw [← Complex.ofReal_log hpos, Complex.ofReal_neg]
  have hnonneg (p : Nat.Primes) : 0 ≤ -Real.log (1 - (p : ℝ) ^ (-σ)) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith [hp_lt p]
    have hle1 : 1 - (p : ℝ) ^ (-σ) ≤ 1 := by
      have hppos : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp0.le _
      linarith
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  have hsumR : Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-σ))) := by
    refine Summable.of_nonneg_of_le hnonneg (fun p => ?_)
      ((Nat.Primes.summable_rpow.mpr (by linarith : -σ < -1)).mul_left 2)
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by
      have := p.prop.one_lt
      exact_mod_cast this
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hpow : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (lt_trans zero_lt_one hσ)
    have hr : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have h := inv_lt_one_of_one_lt₀ hpow
      have h2 : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
      have h3 : (p : ℝ) ^ (-1 : ℝ) = (p : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
      have h4 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      linarith
    have h := s576_h576_neg_log_one_sub_le_two_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr
    simpa [mul_comm] using h
  have hsumC : Summable (fun p : Nat.Primes =>
      -Complex.log (1 - (p : ℂ) ^ (-((σ : ℝ) : ℂ)))) := by
    refine Summable.of_norm ?_
    have hnorm_eq : (fun p : Nat.Primes =>
        ‖-Complex.log (1 - (p : ℂ) ^ (-((σ : ℝ) : ℂ)))‖) =
        fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-σ)) := by
      funext p
      rw [hterm p, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg p)]
    rw [hnorm_eq]
    exact hsumR
  have htsumC : (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-((σ : ℝ) : ℂ)))) =
      ∑' p : Nat.Primes, -((Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    exact tsum_congr fun p => by rw [hterm p, Complex.ofReal_neg]
  have htsumC' : (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-((σ : ℝ) : ℂ)))) =
      Complex.ofReal (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
    rw [htsumC, Complex.ofReal_tsum]
    exact tsum_congr fun p => (Complex.ofReal_neg _).symm
  have hexp := riemannZeta_eulerProduct_exp_log (s := ((σ : ℝ) : ℂ)) (by simpa using hσ)
  rw [htsumC'] at hexp
  have hre : (riemannZeta ((σ : ℝ) : ℂ)).re =
      Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
    have h := congrArg Complex.re hexp.symm
    rw [Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, mul_one] at h
    exact h
  rw [hre, Real.log_exp]
private lemma s576_h576_norm_eulerLog_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T σ : ℝ} (hσ : 3 / 2 ≤ σ) : ‖(∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))) )‖ ≤ Real.log ((riemannZeta ((σ : ℝ) : ℂ)).re) := by
  have hσ1 : 1 < σ := by linarith
  let s : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsumC : Summable (fun p : Nat.Primes => -Complex.log (1 - χ p * (p : ℂ) ^ (-s))) :=
    DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ (by rw [hsre]; linarith)
  have hsumR := s576_h576_summable_neg_log_prime (σ := σ) hσ
  have hterm (p : Nat.Primes) :
      ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖ ≤
        -Real.log (1 - (p : ℝ) ^ (-σ)) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    have hhalf : (p : ℝ) ^ (-σ) ≤ 1 / 2 := h1.trans (h2.trans_eq h3)
    have hnormp : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-σ) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
      simp [s]
    have hu : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ) := by
      rw [norm_mul, hnormp]
      calc ‖χ p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) := by
            gcongr
            exact DirichletCharacter.norm_le_one χ p
        _ = (p : ℝ) ^ (-σ) := one_mul _
    have hult : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 :=
      lt_of_le_of_lt (hu.trans hhalf) (by norm_num)
    have hlog := s576_h576_norm_log_one_sub_le hult
    have hmono : -Real.log (1 - ‖χ p * (p : ℂ) ^ (-s)‖) ≤
        -Real.log (1 - (p : ℝ) ^ (-σ)) := by
      apply neg_le_neg
      apply Real.log_le_log
      · have := Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-σ)
        linarith [hu.trans hhalf]
      · linarith [hu]
    have := hlog.trans hmono
    simpa only [norm_neg] using this
  have hsummNorm : Summable (fun p : Nat.Primes =>
      ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumR
  calc ‖∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖
      ≤ ∑' p : Nat.Primes, ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsummNorm
    _ ≤ ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)) :=
        hsummNorm.tsum_le_tsum hterm hsumR
    _ = Real.log ((riemannZeta ((σ : ℝ) : ℂ)).re) :=
        s576_h576_tsum_neg_log_prime_eq_log_zeta hσ1
private lemma s576_h576_continuousOn_eulerLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ContinuousOn (fun σ : ℝ => ∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))) (Icc (3 / 2 : ℝ) 2) := by
  let f : Nat.Primes → ℝ → ℂ := fun p σ =>
    -Complex.log (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))
  have hsumR := s576_h576_summable_neg_log_prime (σ := (3 / 2 : ℝ)) (le_refl _)
  refine continuousOn_tsum ?_ hsumR ?_
  · intro p
    have hcont_pow : Continuous (fun σ : ℝ => (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))) := by
      have hcpj : Continuous (fun z : ℂ => (p : ℂ) ^ z) :=
        continuous_const_cpow' (by exact_mod_cast p.prop.ne_zero)
      have hlin : Continuous (fun σ : ℝ => -(((σ : ℂ) + (T : ℂ) * I))) := by fun_prop
      exact hcpj.comp hlin
    have hcont_u : Continuous (fun σ : ℝ =>
        1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))) :=
      continuous_const.sub (continuous_const.mul hcont_pow)
    apply ContinuousOn.neg
    intro σ hσ
    have hσ1 : (3 / 2 : ℝ) ≤ σ := hσ.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h3 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show -(3 / 2 : ℝ) ≤ -1 by norm_num)
      norm_num at this ⊢
      linarith
    have hhalf : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by linarith
    have hnormp : ‖(p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖ = (p : ℝ) ^ (-σ) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
      simp
    have hu : ‖χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖ ≤ 1 / 2 := by
      rw [norm_mul, hnormp]
      calc ‖χ p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) := by
            gcongr; exact DirichletCharacter.norm_le_one χ p
        _ ≤ 1 / 2 := by simpa using hhalf
    have hre : 0 < (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))).re := by
      have h := Complex.abs_re_le_norm (χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))
      have hle := (abs_le.mp h).2
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hmem : (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl hre
    have hcont_log : ContinuousAt Complex.log
        (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))) :=
      continuousAt_clog hmem
    have hcont_at : ContinuousAt (fun σ : ℝ =>
        Complex.log (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))) σ :=
      ContinuousAt.comp (g := Complex.log)
        (f := fun σ : ℝ => 1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))
        hcont_log hcont_u.continuousAt
    exact hcont_at.continuousWithinAt
  · intro p σ hσ
    have hσ1 : (3 / 2 : ℝ) ≤ σ := hσ.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have h3 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show -(3 / 2 : ℝ) ≤ -1 by norm_num)
      norm_num at this ⊢
      linarith
    have hhalf : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by linarith
    have hnormp : ‖(p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖ = (p : ℝ) ^ (-σ) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
      simp
    have hu : ‖χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖ ≤ (p : ℝ) ^ (-σ) := by
      rw [norm_mul, hnormp]
      calc ‖χ p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) := by
            gcongr; exact DirichletCharacter.norm_le_one χ p
        _ = (p : ℝ) ^ (-σ) := one_mul _
    have hult : ‖χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖ < 1 :=
      lt_of_le_of_lt (hu.trans hhalf) (by norm_num)
    have hlog := s576_h576_norm_log_one_sub_le hult
    have hle_exp : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hp2]) (by linarith [hσ1])
    have hp32 : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have h1' : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by norm_num)
      have h2' : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show -(3 / 2 : ℝ) ≤ -1 by norm_num)
        norm_num at this ⊢
        linarith
      linarith
    have hmono : -Real.log (1 - ‖χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I)))‖) ≤
        -Real.log (1 - (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      apply neg_le_neg
      apply Real.log_le_log
      · linarith [hp32]
      · linarith [hu, hle_exp]
    have := hlog.trans hmono
    simpa [f, norm_neg] using this
private lemma s576_h576_first_passages_inc {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc (1/2 : ℝ) (3/2))) {k : ℕ} (hk : (k : ℝ) * Real.pi ≤ θ (3/2) - θ (1/2)) : ∃ x : Fin k → ℝ, StrictMono x ∧ (∀ i : Fin k, x i ∈ Ioc (1 / 2 : ℝ) (3 / 2)) ∧ (∀ i : Fin k, Real.cos (θ (x i)) = 0) ∧ (∀ i : Fin k, (i : ℝ) * Real.pi < θ (x i) - θ (1 / 2)) := by
  let m : ℤ := ⌊θ (1 / 2) / Real.pi - 1 / 2⌋ + 1
  let c : Fin k → ℝ := fun i => Real.pi / 2 + ((m : ℝ) + (i : ℝ)) * Real.pi
  have hlo : θ (1 / 2) / Real.pi - 1 / 2 < (m : ℝ) := by
    simpa only [m, Int.cast_add, Int.cast_one] using
      Int.lt_floor_add_one (θ (1 / 2) / Real.pi - 1 / 2)
  have hhi : (m : ℝ) ≤ θ (1 / 2) / Real.pi - 1 / 2 + 1 := by
    have h := Int.floor_le (θ (1 / 2) / Real.pi - 1 / 2)
    dsimp [m]
    push_cast
    linarith
  have hc : StrictMono c := by
    intro i j hij
    have hh : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    dsimp [c]
    nlinarith [Real.pi_pos]
  have hquot : θ (1 / 2) / Real.pi * Real.pi = θ (1 / 2) :=
    div_mul_cancel₀ _ Real.pi_ne_zero
  have ha : ∀ i : Fin k, θ (1 / 2) < c i := by
    intro i
    have hh := mul_lt_mul_of_pos_right hlo Real.pi_pos
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hmul := mul_nonneg hi Real.pi_pos.le
    have hh' : θ (1 / 2) - Real.pi / 2 < (m : ℝ) * Real.pi := by
      have : (θ (1 / 2) / Real.pi - 1 / 2) * Real.pi = θ (1 / 2) - Real.pi / 2 := by
        field_simp [Real.pi_ne_zero] <;> ring
      linarith
    dsimp [c]
    nlinarith [Real.pi_pos]
  have hb : ∀ i : Fin k, c i ≤ θ (3 / 2) := by
    intro i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    have hh := mul_le_mul_of_nonneg_right hhi Real.pi_pos.le
    have hi' := mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    have hk' : (k : ℝ) * Real.pi ≤ θ (3 / 2) - θ (1 / 2) := hk
    have hh' : (m : ℝ) * Real.pi ≤ θ (1 / 2) + Real.pi / 2 := by
      have : (θ (1 / 2) / Real.pi - 1 / 2 + 1) * Real.pi = θ (1 / 2) + Real.pi / 2 := by
        field_simp [Real.pi_ne_zero] <;> ring
      linarith
    dsimp [c]
    nlinarith [Real.pi_pos]
  obtain ⟨x, hx, hval⟩ := s576_first_passages585 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) hθ c hc ha hb
  refine ⟨x, hx, fun i => (hval i).1, ?_, ?_⟩
  · intro i
    rw [show θ (x i) = c i from (hval i).2.1]
    have heq : c i = Real.pi / 2 + ((m + (i : ℕ) : ℤ) : ℝ) * Real.pi := by
      simp [c]
    rw [heq, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  · intro i
    rw [show θ (x i) = c i from (hval i).2.1]
    have hh := mul_lt_mul_of_pos_right hlo Real.pi_pos
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hmul := mul_nonneg hi Real.pi_pos.le
    have hh' : θ (1 / 2) - Real.pi / 2 < (m : ℝ) * Real.pi := by
      have : (θ (1 / 2) / Real.pi - 1 / 2) * Real.pi = θ (1 / 2) - Real.pi / 2 := by
        field_simp [Real.pi_ne_zero] <;> ring
      linarith
    dsimp [c]
    nlinarith [Real.pi_pos]
private lemma s576_h576_first_passages_abs {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc (1/2 : ℝ) (3/2))) {k : ℕ} (hk : (k : ℝ) * Real.pi ≤ |ψ (3/2) - ψ (1/2)|) : ∃ x : Fin k → ℝ, StrictMono x ∧ (∀ i : Fin k, x i ∈ Ioc (1 / 2 : ℝ) (3 / 2)) ∧ (∀ i : Fin k, Real.cos (ψ (x i)) = 0) ∧ (∀ i : Fin k, (i : ℝ) * Real.pi < |ψ (x i) - ψ (1/2)|) := by
  by_cases hsign : 0 ≤ ψ (3 / 2) - ψ (1 / 2)
  · have hk' : (k : ℝ) * Real.pi ≤ ψ (3 / 2) - ψ (1 / 2) := by
      rwa [abs_of_nonneg hsign] at hk
    obtain ⟨x, hx, hxi, hxc, hxd⟩ := s576_h576_first_passages_inc hψ hk'
    refine ⟨x, hx, hxi, hxc, fun i => ?_⟩
    have hd := hxd i
    have hnonneg : 0 ≤ ψ (x i) - ψ (1 / 2) := by
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
      have := mul_nonneg hi Real.pi_pos.le
      linarith
    rwa [abs_of_nonneg hnonneg]
  · have hlt : ψ (3 / 2) - ψ (1 / 2) < 0 := lt_of_not_ge hsign
    have hψneg : ContinuousOn (fun s : ℝ => -ψ s) (Icc (1/2 : ℝ) (3/2)) := hψ.neg
    have hk' : (k : ℝ) * Real.pi ≤ (-ψ (3 / 2)) - (-ψ (1 / 2)) := by
      rw [abs_of_neg hlt] at hk
      linarith
    obtain ⟨x, hx, hxi, hxc, hxd⟩ := s576_h576_first_passages_inc hψneg hk'
    refine ⟨x, hx, hxi, fun i => by simpa using hxc i, fun i => ?_⟩
    have hd := hxd i
    have hnonpos : ψ (x i) - ψ (1 / 2) ≤ 0 := by
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
      have := mul_nonneg hi Real.pi_pos.le
      linarith
    rw [abs_of_nonpos hnonpos]
    linarith
private lemma s576_h576_partner_construct {k C : ℕ} {x : Fin k → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {E0 : ℝ} (hE0 : 0 ≤ E0) (hxmono : StrictMono x) (hxIoc : ∀ i : Fin k, x i ∈ Ioc (1 / 2 : ℝ) (3 / 2)) (hxphase : ∀ i : Fin k, (i : ℝ) * Real.pi < |ψ (x i) - ψ (1 / 2)|) (hψcont : ContinuousOn ψ (Icc (0 : ℝ) (1 / 2))) (hreflect : ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 2), |ψ σ + ψ (1 - σ) - 2 * ψ (1 / 2)| ≤ (n : ℝ) * E0) (hC : (n : ℝ) * E0 / Real.pi + 1 < (C : ℝ)) : ∃ y : (i : Fin k) → C ≤ i.val → x i < 1 → ℝ, (∀ i : Fin k, ∀ hC hi, y i hC hi ∈ Ioo (1 - x i) (1 / 2)) ∧ (∀ i : Fin k, ∀ hC hi, Real.cos (ψ (y i hC hi)) = 0) ∧ (∀ i : Fin k, ∀ hC hi j hCj hj, y i hC hi = y j hCj hj → i = j) := by
  classical
  have hstep : ∀ (m : ℕ) (hm : m < k) (hCm : C ≤ m) (hlt : x ⟨m, hm⟩ < 1)
      (prev : (j : ℕ) → j < m → ℝ),
      (∀ j (hj : j < m) (hjk : j < k) (hCj : C ≤ j) (hltj : x ⟨j, hjk⟩ < 1),
        prev j hj ∈ Ioo (1 - x ⟨j, hjk⟩) (1 / 2) ∧
        Real.cos (ψ (prev j hj)) = 0 ∧
        ∀ l (hl : l < j) (hlk : l < k) (hCl : C ≤ l) (hltl : x ⟨l, hlk⟩ < 1),
          prev l (lt_trans hl hj) ≠ prev j hj) →
      ∃ yv : ℝ, yv ∈ Ioo (1 - x ⟨m, hm⟩) (1 / 2) ∧
        Real.cos (ψ yv) = 0 ∧
        ∀ j (hj : j < m) (hjk : j < k) (hCj : C ≤ j) (hltj : x ⟨j, hjk⟩ < 1),
          prev j hj ≠ yv := by
    intro m hm hCm hlt prev hprev
    let t : ℝ := 1 - x ⟨m, hm⟩
    have hxmem := hxIoc ⟨m, hm⟩
    have hxle : x ⟨m, hm⟩ ≤ 1 := le_of_lt hlt
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [hxmem.2]
    have ht_le : t ≤ 1 / 2 := by dsimp [t]; linarith [hxmem.1]
    have hMineq : (((m - C + 1 : ℕ)) : ℝ) * Real.pi < |ψ (1 / 2) - ψ t| := by
      have hxIcc : x ⟨m, hm⟩ ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
        ⟨le_of_lt hxmem.1, hxmem.2⟩
      have hrefl := hreflect (x ⟨m, hm⟩) hxIcc
      have hphase := hxphase ⟨m, hm⟩
      have ht_eq : t = 1 - x ⟨m, hm⟩ := rfl
      have htri : |ψ (x ⟨m, hm⟩) - ψ (1 / 2)| -
          |ψ (1 / 2) - ψ t| ≤
          |(ψ (x ⟨m, hm⟩) - ψ (1 / 2)) - (ψ (1 / 2) - ψ t)| := by
        have h1 := abs_sub_abs_le_abs_sub (ψ (x ⟨m, hm⟩) - ψ (1 / 2))
          (ψ (1 / 2) - ψ t)
        have h2 := le_abs_self (|ψ (x ⟨m, hm⟩) - ψ (1 / 2)| - |ψ (1 / 2) - ψ t|)
        linarith
      have hmid : |ψ (x ⟨m, hm⟩) - ψ (1 / 2)| - |ψ (1 / 2) - ψ t| ≤
          |ψ (x ⟨m, hm⟩) + ψ (1 - x ⟨m, hm⟩) - 2 * ψ (1 / 2)| := by
        have heq2 : (ψ (x ⟨m, hm⟩) - ψ (1 / 2)) - (ψ (1 / 2) - ψ t) =
            ψ (x ⟨m, hm⟩) + ψ (1 - x ⟨m, hm⟩) - 2 * ψ (1 / 2) := by
          rw [ht_eq]; ring
        rwa [heq2] at htri
      have hlow : (m : ℝ) * Real.pi - (n : ℝ) * E0 < |ψ (1 / 2) - ψ t| := by
        linarith [hphase, hrefl, hmid]
      have hmC : C ≤ m := hCm
      have hcast : (((m - C + 1 : ℕ)) : ℝ) = (m : ℝ) - (C : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hmC]
        push_cast
        ring
      have hq : (n : ℝ) * E0 / Real.pi < (C : ℝ) - 1 := by linarith [hC]
      have hmul := mul_lt_mul_of_pos_right hq Real.pi_pos
      have hpi_eq : (n : ℝ) * E0 = ((n : ℝ) * E0 / Real.pi) * Real.pi := by
        field_simp [Real.pi_ne_zero] <;> ring
      rw [hcast]
      nlinarith [hmul, hlow, hpi_eq]
    have hcont_sub : ContinuousOn ψ (Icc t (1 / 2)) :=
      hψcont.mono (fun s hs => ⟨by linarith [hs.1, ht0], hs.2⟩)
    obtain ⟨z, hzmono, hzint⟩ :=
      s576_phase_zero_count_abs585 (a := t) (b := (1 / 2 : ℝ)) (by linarith)
        hcont_sub hMineq (n := m - C + 1)
    let prevFn : ℕ → ℝ := fun j =>
      if hjm : j < m then
        if hjk : j < k then
          if hltj : x ⟨j, hjk⟩ < 1 then prev j hjm else 0
        else 0
      else 0
    let prevSet : Finset ℝ := (Finset.Ico C m).image prevFn
    let Z : Finset ℝ := Finset.univ.image z
    have hZcard : Z.card = m - C + 1 := by
      rw [Finset.card_image_of_injective _ hzmono.injective]
      simp
    have hprevcard : prevSet.card ≤ m - C := by
      calc prevSet.card ≤ (Finset.Ico C m).card := Finset.card_image_le
        _ = m - C := by simp [Nat.card_Ico]
    have hnotsub : ¬ Z ⊆ prevSet := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨yv, hyvZ, hyvNot⟩ := Finset.not_subset.mp hnotsub
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyvZ
    have hyvIoo : yv ∈ Ioo t (1 / 2) := by
      have := (hzint j).1
      rwa [← hj]
    have hyvcos : Real.cos (ψ yv) = 0 := by
      have := (hzint j).2
      rwa [← hj]
    refine ⟨yv, hyvIoo, hyvcos, ?_⟩
    intro j hj jk hCj hltj
    intro heq
    apply hyvNot
    apply Finset.mem_image.mpr
    refine ⟨j, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨hCj, hj⟩
    · simp [prevFn, hj, jk, hltj, heq]
  have hprefix : ∀ m : ℕ, m ≤ k →
      ∃ y : (i : Fin k) → i.val < m → C ≤ i.val → x i < 1 → ℝ,
        (∀ i him hC hi, y i him hC hi ∈ Ioo (1 - x i) (1 / 2) ∧
          Real.cos (ψ (y i him hC hi)) = 0) ∧
        (∀ i him hC hi j hjm hCj hj,
          y i him hC hi = y j hjm hCj hj → i = j) := by
    intro m
    induction m with
    | zero =>
      intro hmk
      refine ⟨fun i him => absurd him (Nat.not_lt_zero _), ?_, ?_⟩
      · intro i him; exact absurd him (Nat.not_lt_zero _)
      · intro i him; exact absurd him (Nat.not_lt_zero _)
    | succ m ih =>
      intro hmk
      obtain ⟨y, hyprop, hyinj⟩ := ih (by omega)
      by_cases hmk' : m < k
      · by_cases hCm' : C ≤ m
        · by_cases hxm' : x ⟨m, hmk'⟩ < 1
          · let prev : (j : ℕ) → j < m → ℝ := fun j hj =>
              if hjk : j < k then
                if hCj : C ≤ j then
                  if hltj : x ⟨j, hjk⟩ < 1 then y ⟨j, hjk⟩ hj hCj hltj else 0
                else 0
              else 0
            have hprev : ∀ j (hj : j < m) (hjk : j < k) (hCj : C ≤ j)
                (hltj : x ⟨j, hjk⟩ < 1),
                prev j hj ∈ Ioo (1 - x ⟨j, hjk⟩) (1 / 2) ∧
                Real.cos (ψ (prev j hj)) = 0 ∧
                ∀ l (hl : l < j) (hlk : l < k) (hCl : C ≤ l)
                  (hltl : x ⟨l, hlk⟩ < 1),
                  prev l (lt_trans hl hj) ≠ prev j hj := by
              intro j hj hjk hCj hltj
              have hpj : prev j hj = y ⟨j, hjk⟩ hj hCj hltj := by
                simp [prev, hjk, hCj, hltj]
              have hspj := hyprop ⟨j, hjk⟩ hj hCj hltj
              refine ⟨by rw [hpj]; exact hspj.1, by rw [hpj]; exact hspj.2,
                fun l hl hlk hCl hltl hEq => ?_⟩
              have hpl : prev l (lt_trans hl hj) =
                  y ⟨l, hlk⟩ (lt_trans hl hj) hCl hltl := by
                simp [prev, hlk, hCl, hltl]
              rw [hpl, hpj] at hEq
              have hij := hyinj ⟨l, hlk⟩ (lt_trans hl hj) hCl hltl
                ⟨j, hjk⟩ hj hCj hltj hEq
              have : l = j := congrArg Fin.val hij
              omega
            obtain ⟨yv, hyvIoo, hyvcos, hyvne⟩ :=
              hstep m hmk' hCm' hxm' prev hprev
            let ynew : (i : Fin k) → i.val < m + 1 → C ≤ i.val → x i < 1 → ℝ :=
              fun i him hC hi =>
                if hlt : i.val < m then y i hlt hC hi else yv
            refine ⟨ynew, ?_, ?_⟩
            · intro i him hC hi
              by_cases hlt : i.val < m
              · have hvp : ynew i him hC hi = y i hlt hC hi := by
                  dsimp [ynew]; rw [dif_pos hlt]
                rw [hvp]
                exact hyprop i hlt hC hi
              · have him_eq : i.val = m := by omega
                have hieq : i = ⟨m, hmk'⟩ := Fin.ext him_eq
                have hvp : ynew i him hC hi = yv := by
                  dsimp [ynew]; rw [dif_neg hlt]
                rw [hvp]
                refine ⟨?_, hyvcos⟩
                have hxeq : x i = x ⟨m, hmk'⟩ := by rw [hieq]
                rw [hxeq]
                exact hyvIoo
            · intro i him hC hi j hjm hCj hj hEq
              by_cases hlti : i.val < m
              · by_cases hltj : j.val < m
                · have hvi : ynew i him hC hi = y i hlti hC hi := by
                    dsimp [ynew]; rw [dif_pos hlti]
                  have hvj : ynew j hjm hCj hj = y j hltj hCj hj := by
                    dsimp [ynew]; rw [dif_pos hltj]
                  rw [hvi, hvj] at hEq
                  exact hyinj i hlti hC hi j hltj hCj hj hEq
                · have hjeq : j.val = m := by omega
                  have hvi : ynew i him hC hi = y i hlti hC hi := by
                    dsimp [ynew]; rw [dif_pos hlti]
                  have hvj : ynew j hjm hCj hj = yv := by
                    dsimp [ynew]; rw [dif_neg hltj]
                  rw [hvi, hvj] at hEq
                  have hne := hyvne i hlti i.isLt hC hi
                  have hprev_i : prev i hlti = y i hlti hC hi := by
                    dsimp [prev]
                    rw [dif_pos i.isLt, dif_pos hC, dif_pos hi]
                  rw [hprev_i] at hne
                  exfalso
                  exact hne hEq
              · have hieq : i.val = m := by omega
                by_cases hltj : j.val < m
                · have hvi : ynew i him hC hi = yv := by
                    dsimp [ynew]; rw [dif_neg hlti]
                  have hvj : ynew j hjm hCj hj = y j hltj hCj hj := by
                    dsimp [ynew]; rw [dif_pos hltj]
                  rw [hvi, hvj] at hEq
                  have hne := hyvne j hltj j.isLt hCj hj
                  have hprev_j : prev j hltj = y j hltj hCj hj := by
                    dsimp [prev]
                    rw [dif_pos j.isLt, dif_pos hCj, dif_pos hj]
                  rw [hprev_j] at hne
                  exfalso
                  exact hne hEq.symm
                · have hjeq : j.val = m := by omega
                  exact Fin.ext (by omega)
          · -- invalid: x m is not below 1
            let ynew : (i : Fin k) → i.val < m + 1 → C ≤ i.val → x i < 1 → ℝ :=
              fun i him hC hi =>
                if hlt : i.val < m then y i hlt hC hi
                else
                  absurd (by
                    have hieq : i.val = m := by omega
                    have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
                    rwa [hifin] at hi) hxm'
            refine ⟨ynew, ?_, ?_⟩
            · intro i him hC hi
              by_cases hlt : i.val < m
              · have hvp : ynew i him hC hi = y i hlt hC hi := by
                  dsimp [ynew]; rw [dif_pos hlt]
                rw [hvp]; exact hyprop i hlt hC hi
              · exfalso
                have hieq : i.val = m := by omega
                have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
                exact hxm' (by rwa [hifin] at hi)
            · intro i him hC hi j hjm hCj hj hEq
              by_cases hlti : i.val < m
              · by_cases hltj : j.val < m
                · have hvi : ynew i him hC hi = y i hlti hC hi := by
                    dsimp [ynew]; rw [dif_pos hlti]
                  have hvj : ynew j hjm hCj hj = y j hltj hCj hj := by
                    dsimp [ynew]; rw [dif_pos hltj]
                  rw [hvi, hvj] at hEq
                  exact hyinj i hlti hC hi j hltj hCj hj hEq
                · exfalso
                  have hjeq : j.val = m := by omega
                  have hjfin : j = ⟨m, hmk'⟩ := Fin.ext hjeq
                  exact hxm' (by rwa [hjfin] at hj)
              · exfalso
                have hieq : i.val = m := by omega
                have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
                exact hxm' (by rwa [hifin] at hi)
        · -- invalid: C > m
          let ynew : (i : Fin k) → i.val < m + 1 → C ≤ i.val → x i < 1 → ℝ :=
            fun i him hC hi =>
              if hlt : i.val < m then y i hlt hC hi
              else
                absurd (by
                  have hieq : i.val = m := by omega
                  have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
                  have := hC
                  rw [hifin] at this
                  exact this) hCm'
          refine ⟨ynew, ?_, ?_⟩
          · intro i him hC hi
            by_cases hlt : i.val < m
            · have hvp : ynew i him hC hi = y i hlt hC hi := by
                dsimp [ynew]; rw [dif_pos hlt]
              rw [hvp]; exact hyprop i hlt hC hi
            · exfalso
              have hieq : i.val = m := by omega
              have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
              have := hC
              rw [hifin] at this
              exact hCm' this
          · intro i him hC hi j hjm hCj hj hEq
            by_cases hlti : i.val < m
            · by_cases hltj : j.val < m
              · have hvi : ynew i him hC hi = y i hlti hC hi := by
                  dsimp [ynew]; rw [dif_pos hlti]
                have hvj : ynew j hjm hCj hj = y j hltj hCj hj := by
                  dsimp [ynew]; rw [dif_pos hltj]
                rw [hvi, hvj] at hEq
                exact hyinj i hlti hC hi j hltj hCj hj hEq
              · exfalso
                have hjeq : j.val = m := by omega
                have hjfin : j = ⟨m, hmk'⟩ := Fin.ext hjeq
                have := hCj
                rw [hjfin] at this
                exact hCm' this
            · exfalso
              have hieq : i.val = m := by omega
              have hifin : i = ⟨m, hmk'⟩ := Fin.ext hieq
              have := hC
              rw [hifin] at this
              exact hCm' this
      · -- invalid: m ≥ k
        let ynew : (i : Fin k) → i.val < m + 1 → C ≤ i.val → x i < 1 → ℝ :=
          fun i him hC hi =>
            if hlt : i.val < m then y i hlt hC hi
            else
              absurd (by
                have hieq : i.val = m := by omega
                have := i.isLt
                omega) hmk'
        refine ⟨ynew, ?_, ?_⟩
        · intro i him hC hi
          by_cases hlt : i.val < m
          · have hvp : ynew i him hC hi = y i hlt hC hi := by
              dsimp [ynew]; rw [dif_pos hlt]
            rw [hvp]; exact hyprop i hlt hC hi
          · exfalso
            have hieq : i.val = m := by omega
            have := i.isLt
            omega
        · intro i him hC hi j hjm hCj hj hEq
          by_cases hlti : i.val < m
          · by_cases hltj : j.val < m
            · have hvi : ynew i him hC hi = y i hlti hC hi := by
                dsimp [ynew]; rw [dif_pos hlti]
              have hvj : ynew j hjm hCj hj = y j hltj hCj hj := by
                dsimp [ynew]; rw [dif_pos hltj]
              rw [hvi, hvj] at hEq
              exact hyinj i hlti hC hi j hltj hCj hj hEq
            · exfalso
              have hjeq : j.val = m := by omega
              have := j.isLt
              omega
          · exfalso
            have hieq : i.val = m := by omega
            have := i.isLt
            omega
  obtain ⟨yall, hyallprop, hyallinj⟩ := hprefix k le_rfl
  refine ⟨fun i hC hi => yall i i.isLt hC hi, ?_, ?_, ?_⟩
  · intro i hC hi; exact (hyallprop i i.isLt hC hi).1
  · intro i hC hi; exact (hyallprop i i.isLt hC hi).2
  · intro i hC hi j hCj hj heq
    exact hyallinj i i.isLt hC hi j j.isLt hCj hj heq
private lemma s576_h576_weight_x_ge {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) (hxc : x ≠ 5 / 4) : Real.log (12 / 7 : ℝ) ≤ Real.log ((9 / 7 : ℝ) / |(5 / 4 : ℝ) - x|) := by
  have hdist : |(5 / 4 : ℝ) - x| ≤ 3 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have hpos : 0 < |(5 / 4 : ℝ) - x| := by
    apply abs_pos.mpr
    intro heq
    exact hxc (by linarith [sub_eq_zero.mp heq])
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hpos]
  nlinarith
private lemma s576_h576_norm_real_sub (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [show (a : ℂ) - (b : ℂ) = ((a - b : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_real (a - b)
private lemma s576_h576_norm_quarter (b : ℝ) : ‖(5 / 4 : ℂ) - (b : ℂ)‖ = |(5 / 4 : ℝ) - b| := by
  have h := s576_h576_norm_real_sub (5 / 4 : ℝ) b
  simpa using h
private lemma s576_h576_count_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {T : ℝ} {n C k : ℕ} {x : Fin k → ℝ} {y : (i : Fin k) → C ≤ i.val → x i < 1 → ℝ} (hn : 0 < n) (hc : realPartPower576 χ T n (5 / 4 : ℂ) ≠ 0) (hxmono : StrictMono x) (hxIoc : ∀ i, x i ∈ Ioc (1 / 2 : ℝ) (3 / 2)) (hfx : ∀ i, realPartPower576 χ T n (x i : ℂ) = 0) (hyIoo : ∀ i hC hi, y i hC hi ∈ Ioo (1 - x i) (1 / 2)) (hfy : ∀ i hC hi, realPartPower576 χ T n (y i hC hi : ℂ) = 0) (hyinj : ∀ i hC hi j hCj hj, y i hC hi = y j hCj hj → i = j) : (k : ℝ) ≤ (n : ℝ) * jensenMass576 χ T n + (C : ℝ) / 2 := by
  classical
  let P : Finset (Fin k) := Finset.univ.filter (fun i => C ≤ i.val ∧ x i < 1)
  let yfun : Fin k → ℝ := fun i =>
    if h : C ≤ i.val ∧ x i < 1 then y i h.1 h.2 else 0
  let wx : Fin k → ℝ := fun i => Real.log ((9 / 7 : ℝ) / |(5 / 4 : ℝ) - x i|)
  let wy : Fin k → ℝ := fun i => Real.log ((9 / 7 : ℝ) / |(5 / 4 : ℝ) - yfun i|)
  let X : Finset ℂ := Finset.univ.image (fun i : Fin k => (x i : ℂ))
  let Y : Finset ℂ := P.image (fun i : Fin k => (yfun i : ℂ))
  let S : Finset ℂ := X ∪ Y
  have hPX {i : Fin k} (hi : i ∈ P) : C ≤ i.val ∧ x i < 1 :=
    (Finset.mem_filter.mp hi).2
  have hyfun_of_mem {i : Fin k} (hi : i ∈ P) : yfun i = y i (hPX hi).1 (hPX hi).2 := by
    dsimp [yfun]
    rw [dif_pos (hPX hi)]
  have hxy_disj : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzX
    obtain ⟨j, hjP, hj⟩ := Finset.mem_image.mp hzY
    have heq : (x i : ℂ) = (yfun j : ℂ) := by rw [hi, hj]
    have hr : x i = yfun j := Complex.ofReal_injective heq
    have hxj : x i > 1 / 2 := (hxIoc i).1
    have hyj : yfun j < 1 / 2 := by
      rw [hyfun_of_mem hjP]
      exact (hyIoo j (hPX hjP).1 (hPX hjP).2).2
    linarith
  have hS : ∀ z ∈ S, ‖(5 / 4 : ℂ) - z‖ < 9 / 7 ∧ realPartPower576 χ T n z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzY
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzX
      refine ⟨?_, hfx i⟩
      rw [s576_h576_norm_quarter]
      have hx := hxIoc i
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hzY
      refine ⟨?_, ?_⟩
      · rw [s576_h576_norm_quarter]
        rw [hyfun_of_mem hiP]
        have hxi := hxIoc i
        have hxlt := (hPX hiP).2
        have hy := hyIoo i (hPX hiP).1 (hPX hiP).2
        have hy0 : 0 < y i (hPX hiP).1 (hPX hiP).2 := by linarith [hy.1]
        rw [abs_lt]
        constructor <;> linarith [hxi.1, hxi.2, hy.1, hy.2]
      · rw [hyfun_of_mem hiP]
        exact hfy i (hPX hiP).1 (hPX hiP).2
  have hJ := s576_jensen_zero_weights585 χ hne T hn hc S hS
  have hsumX : ∑ z ∈ X, Real.log ((9 / 7 : ℝ) / ‖(5 / 4 : ℂ) - z‖) =
      ∑ i : Fin k, wx i := by
    dsimp [X]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [wx]
      rw [s576_h576_norm_quarter]
    · intro i _ j _ hij
      exact hxmono.injective (Complex.ofReal_injective hij)
  have hsumY : ∑ z ∈ Y, Real.log ((9 / 7 : ℝ) / ‖(5 / 4 : ℂ) - z‖) =
      ∑ i ∈ P, wy i := by
    dsimp [Y]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [wy]
      rw [s576_h576_norm_quarter]
    · intro i hi j hj hij
      have hiP : i ∈ P := hi
      have hjP : j ∈ P := hj
      have hr : yfun i = yfun j := Complex.ofReal_injective hij
      rw [hyfun_of_mem hiP] at hr
      rw [hyfun_of_mem hjP] at hr
      exact hyinj i (hPX hiP).1 (hPX hiP).2 j (hPX hjP).1 (hPX hjP).2 hr
  have hsumS : ∑ z ∈ S, Real.log ((9 / 7 : ℝ) / ‖(5 / 4 : ℂ) - z‖) =
      (∑ i : Fin k, wx i) + ∑ i ∈ P, wy i := by
    dsimp [S]
    rw [Finset.sum_union hxy_disj, hsumX, hsumY]
  have hwx_ge (i : Fin k) : Real.log (12 / 7 : ℝ) ≤ wx i := by
    dsimp [wx]
    apply s576_h576_weight_x_ge (le_of_lt (hxIoc i).1) (hxIoc i).2
    intro hxe
    have hc0 : realPartPower576 χ T n (5 / 4 : ℂ) = 0 := by
      have : (x i : ℂ) = (5 / 4 : ℂ) := by rw [hxe]; norm_num
      rw [← this]; exact hfx i
    exact hc hc0
  have hwx_far (i : Fin k) (hi : 1 ≤ x i) :
      2 * Real.log (12 / 7 : ℝ) ≤ wx i := by
    dsimp [wx]
    have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hxup : x i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + 1 / 4) := by
      have hx2 := (hxIoc i).2
      nlinarith
    have hxc : x i ≠ 5 / 4 := by
      intro hxe
      have hc0 : realPartPower576 χ T n (5 / 4 : ℂ) = 0 := by
        have : (x i : ℂ) = (5 / 4 : ℂ) := by rw [hxe]; norm_num
        rw [← this]; exact hfx i
      exact hc hc0
    have hfar := s576_far_zero_weight585 (x := x i) hi hxup hxc
    simpa [wx, s576_h576_norm_real_sub] using hfar
  have hpair_weight (i : Fin k) (hi : i ∈ P) :
      2 * Real.log (12 / 7 : ℝ) ≤ wx i + wy i := by
    have hP := hPX hi
    have hx := hxIoc i
    have hy := hyIoo i hP.1 hP.2
    have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hxup : x i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + 1 / 4) := by
      have hx2 := hx.2
      nlinarith
    have hprod := Decomp576b.paired_distance576 (η := 1 / 4) (x := x i)
      (y := y i hP.1 hP.2) (by norm_num) (le_of_lt hx.1) hxup
      (le_of_lt hy.2) (le_of_lt hy.1)
    have hprod2 : |(5 / 4 : ℝ) - x i| * |(5 / 4 : ℝ) - y i hP.1 hP.2| ≤ (3 / 4 : ℝ) ^ 2 := by
      simpa [show (1 : ℝ) + 4⁻¹ = 5 / 4 by norm_num,
        show (2 : ℝ)⁻¹ + 4⁻¹ = 3 / 4 by norm_num] using hprod
    have hd : 0 < |(5 / 4 : ℝ) - x i| := by
      apply abs_pos.mpr
      intro heq
      have hxe : x i = 5 / 4 := by linarith [sub_eq_zero.mp heq]
      have hc0 : realPartPower576 χ T n (5 / 4 : ℂ) = 0 := by
        have : (x i : ℂ) = (5 / 4 : ℂ) := by rw [hxe]; norm_num
        rw [← this]; exact hfx i
      exact hc hc0
    have he : 0 < |(5 / 4 : ℝ) - y i hP.1 hP.2| := by
      apply abs_pos.mpr
      intro heq
      linarith [sub_eq_zero.mp heq, hy.2]
    have hw := Decomp576b.paired_jensen_weight576 (r := 12 / 7) (a := 3 / 4)
      (d := |(5 / 4 : ℝ) - x i|) (e := |(5 / 4 : ℝ) - y i hP.1 hP.2|)
      (by norm_num) (by norm_num) hd he hprod2
    have hwx : wx i = Real.log ((12 / 7) * (3 / 4) / |(5 / 4 : ℝ) - x i|) := by
      dsimp [wx]; congr 1; norm_num
    have hwy : wy i = Real.log ((12 / 7) * (3 / 4) / |(5 / 4 : ℝ) - y i hP.1 hP.2|) := by
      dsimp [wy]
      rw [hyfun_of_mem hi]
      congr 1; norm_num
    rw [hwx, hwy]
    exact hw
  have hcardE : (Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C)).card ≤ C := by
    let E : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C)
    have hinj : Function.Injective (fun i : {i : Fin k // i ∈ E} =>
        (⟨i.1.val, (Finset.mem_filter.mp i.2).2.2⟩ : Fin C)) := by
      intro a b hab
      apply Subtype.ext
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hle := Fintype.card_le_of_injective (fun i : {i : Fin k // i ∈ E} =>
        (⟨i.1.val, (Finset.mem_filter.mp i.2).2.2⟩ : Fin C)) hinj
    change E.card ≤ C
    rw [← Fintype.card_coe E]
    simpa using hle
  have hsum_lower : (2 * (k : ℝ) - (C : ℝ)) * Real.log (12 / 7 : ℝ) ≤
      (∑ i : Fin k, wx i) + ∑ i ∈ P, wy i := by
    have hsplit : (∑ i : Fin k, wx i) + ∑ i ∈ P, wy i =
        (∑ i ∈ P, (wx i + wy i)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P), wx i := by
      have hnot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun i => i ∈ P) wx
      have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ P) = P := by
        ext i; simp
      rw [hfilt] at hnot
      have hsum : (∑ i : Fin k, wx i) = (∑ i ∈ P, wx i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P), wx i := hnot.symm
      rw [hsum, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have h1 : ∑ i ∈ P, (wx i + wy i) ≥
        ∑ _i ∈ P, (2 * Real.log (12 / 7 : ℝ)) :=
      Finset.sum_le_sum fun i hi => hpair_weight i hi
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P), wx i ≥
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P),
          (Real.log (12 / 7 : ℝ) + if 1 ≤ x i then Real.log (12 / 7 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hnotP : i ∉ P := (Finset.mem_filter.mp hi).2
      by_cases hfar : 1 ≤ x i
      · rw [if_pos hfar]
        have := hwx_far i hfar
        linarith
      · rw [if_neg hfar]
        have := hwx_ge i
        linarith
    have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P),
          (Real.log (12 / 7 : ℝ) + if 1 ≤ x i then Real.log (12 / 7 : ℝ) else 0) =
        (((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ)) *
            Real.log (12 / 7 : ℝ) := by
      let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i ∉ P)
      have hconst1 : ∑ _i ∈ S, Real.log (12 / 7 : ℝ) =
          (S.card : ℝ) * Real.log (12 / 7 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hconst2 : ∑ i ∈ S, (if 1 ≤ x i then Real.log (12 / 7 : ℝ) else 0) =
          ((S.filter (fun i => 1 ≤ x i)).card : ℝ) * Real.log (12 / 7 : ℝ) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hSf : S.filter (fun i : Fin k => 1 ≤ x i) =
          Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i) := by
        ext i; simp [S]
      rw [Finset.sum_add_distrib, hconst1, hconst2, hSf]
      ring
    have hcard_split : (P.card : ℕ) +
        (Finset.univ.filter (fun i : Fin k => i ∉ P)).card = k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i => i ∈ P)
      simp at this
      omega
    have hfar_split : (Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card =
        (Finset.univ.filter (fun i : Fin k => 1 ≤ x i)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨?_, h⟩
        intro hiP
        have hxlt := (Finset.mem_filter.mp hiP).2.2
        linarith
    have hEcard : (Finset.univ.filter (fun i : Fin k => i ∉ P)).card =
        (Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C)).card +
        (Finset.univ.filter (fun i : Fin k => 1 ≤ x i)).card := by
      rw [← hfar_split]
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C))
          (Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)) := by
        apply Finset.disjoint_left.mpr
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        linarith
      have hunion : Finset.univ.filter (fun i : Fin k => i ∉ P) =
          Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C) ∪
          Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hnot
          by_cases hx : x i < 1
          · left
            refine ⟨hx, ?_⟩
            by_contra hge
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge, hx⟩)
          · right
            exact ⟨hnot, le_of_not_gt hx⟩
        · rintro (⟨hx, hlt⟩ | ⟨hnot, _⟩)
          · intro hiP
            have := (Finset.mem_filter.mp hiP).2
            omega
          · exact hnot
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hPsum : ∑ _i ∈ P, (2 * Real.log (12 / 7 : ℝ)) =
        (P.card : ℝ) * (2 * Real.log (12 / 7 : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hPbound : (P.card : ℝ) * (2 * Real.log (12 / 7 : ℝ)) ≤
        ∑ i ∈ P, (wx i + wy i) := by
      rwa [hPsum] at h1
    have hBbound : (((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ)) *
            Real.log (12 / 7 : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ P), wx i := by
      rw [← h3]
      exact h2
    have hEbound : ((Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C)).card : ℝ) ≤
        (C : ℝ) := by
      exact_mod_cast hcardE
    have hcard_split' : (P.card : ℝ) +
        ((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) = (k : ℝ) := by
      exact_mod_cast hcard_split
    have hEcard' : ((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) =
        ((Finset.univ.filter (fun i : Fin k => x i < 1 ∧ i.val < C)).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin k => 1 ≤ x i)).card : ℝ) := by
      exact_mod_cast hEcard
    have hfar_split' : ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ) =
        ((Finset.univ.filter (fun i : Fin k => 1 ≤ x i)).card : ℝ) := by
      exact_mod_cast hfar_split
    have hlin : 2 * (k : ℝ) - (C : ℝ) ≤
        (P.card : ℝ) * 2 +
        (((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ)) := by
      rw [hfar_split', hEcard']
      linarith [hcard_split', hEbound]
    have hlogpos : 0 ≤ Real.log (12 / 7 : ℝ) := Real.log_nonneg (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hlin hlogpos
    have hrew : ((P.card : ℝ) * 2 +
        (((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ))) *
          Real.log (12 / 7 : ℝ) =
        (P.card : ℝ) * (2 * Real.log (12 / 7 : ℝ)) +
        (((Finset.univ.filter (fun i : Fin k => i ∉ P)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin k => i ∉ P ∧ 1 ≤ x i)).card : ℝ)) *
          Real.log (12 / 7 : ℝ) := by ring
    rw [hrew] at hmul
    linarith [hmul, hPbound, hBbound]
  have hlogpos : 0 < Real.log (12 / 7 : ℝ) := Real.log_pos (by norm_num)
  have hJ' := hJ
  rw [hsumS] at hJ'
  have h2 : (2 * (k : ℝ) - (C : ℝ)) * Real.log (12 / 7 : ℝ) ≤
      2 * (n : ℝ) * Real.log (12 / 7 : ℝ) * jensenMass576 χ T n := by
    exact hsum_lower.trans hJ'
  have h2' : (2 * (k : ℝ) - (C : ℝ)) * Real.log (12 / 7 : ℝ) ≤
      (2 * (n : ℝ) * jensenMass576 χ T n) * Real.log (12 / 7 : ℝ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h2
  have : 2 * (k : ℝ) - (C : ℝ) ≤ 2 * (n : ℝ) * jensenMass576 χ T n :=
    le_of_mul_le_mul_right h2' hlogpos
  linarith
private lemma s576_h576_gamma_reflection_parameter_bound585_real (a T δ : ℝ) (ha : 0 ≤ a) (hT : 1 ≤ |T|) (hδ : 0 ≤ δ) (hδmax : δ ≤ Real.sqrt 2 * (3 / 4)) : |∫ t in (0 : ℝ)..(δ / 2), (Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I + (t : ℂ)) - Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I - (t : ℂ))).im| ≤ Real.pi / 2 + 3 / 4 := by
  have hTne : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    linarith
  let z0 : ℂ := ((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I
  have hzim : z0.im = T / 2 := by simp [z0]
  have hne : z0.im ≠ 0 := by
    rw [hzim]
    exact div_ne_zero hTne (by norm_num)
  have hcont : Continuous (fun t : ℝ =>
      Complex.digamma (z0 + (t : ℂ)) - Complex.digamma (z0 - (t : ℂ))) := by
    apply Continuous.sub
    · apply continuous_iff_continuousAt.mpr
      intro t
      have hd : ContinuousAt Complex.digamma (z0 + (t : ℂ)) := by
        apply s576_h576_digamma_continuousAt
        simpa using hne
      have hl : ContinuousAt (fun s : ℝ => z0 + (s : ℂ)) t := by fun_prop
      exact ContinuousAt.comp (g := Complex.digamma)
        (f := fun s : ℝ => z0 + (s : ℂ)) hd hl
    · apply continuous_iff_continuousAt.mpr
      intro t
      have hd : ContinuousAt Complex.digamma (z0 - (t : ℂ)) := by
        apply s576_h576_digamma_continuousAt
        simpa using hne
      have hl : ContinuousAt (fun s : ℝ => z0 - (s : ℂ)) t := by fun_prop
      exact ContinuousAt.comp (g := Complex.digamma)
        (f := fun s : ℝ => z0 - (s : ℂ)) hd hl
  have hEq : (∫ t in (0 : ℝ)..(δ / 2),
        (Complex.digamma (z0 + (t : ℂ)) - Complex.digamma (z0 - (t : ℂ)))).im =
      ∫ t in (0 : ℝ)..(δ / 2),
        (Complex.digamma (z0 + (t : ℂ)) - Complex.digamma (z0 - (t : ℂ))).im :=
    s576_h576_intervalIntegral_im (hcont.intervalIntegrable _ _)
  have hcomplex := s576_Gamma_reflection_parameter_bound585 a T δ ha hT hδ hδmax
  have hz0eq : ((1 / 4 + a / 2 : ℝ) : ℂ) + (T / 2 : ℂ) * I = z0 := rfl
  rw [hz0eq] at hcomplex
  rw [← hEq]
  exact hcomplex
private lemma s576_h576_phase_power_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ} {g : ℝ → ℂ} {x : ℝ} {n : ℕ} (hgexp : Complex.exp (g x) = DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)) (hcos : Real.cos ((n : ℝ) * (g x).im) = 0) : realPartPower576 χ T n (x : ℂ) = 0 := by
  rw [realPartPower_real576]
  have hpow := s576_power_re_phase585 hgexp n
  have hre : (DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I) ^ n).re = 0 := by
    rw [hpow, hcos, mul_zero]
  rw [hre]
  simp
private lemma s576_h576_log6_le_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6)]
  have h1 : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by
    nlinarith [Real.exp_pos 1]
  have h3 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    ring
  rw [h3]
  nlinarith
private lemma s576_h576_single_power_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ |T|) (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hc : (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ n).re ≠ 0) : |horizontal576 χ T| ≤ jensenMass576 χ T n + 1.5 + 2 / (n : ℝ) := by
  classical
  have hnpos : 0 < n := by omega
  have hTne : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    linarith
  have hzero : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro σ hσ hL0
    by_cases hσ1 : 1 / 2 ≤ σ
    · exact hgood σ ⟨hσ1, hσ.2⟩ hL0
    · have h1σ : (1 / 2 : ℝ) ≤ 1 - σ := by linarith
      have h1σ2 : 1 - σ ≤ 2 := by linarith [hσ.1]
      have hrefl := (s576_h576_LFunction_zero_iff_reflect χ hχ hne hTne σ).mpr hL0
      exact hgood (1 - σ) ⟨h1σ, h1σ2⟩ hrefl
  have hLcont : ContinuousOn (fun x : ℝ =>
      DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)) (Icc (-1 / 2 : ℝ) 2) :=
    (DirichletCharacter.differentiable_LFunction hne).continuous.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (T : ℂ) * I) |>.continuousOn
  obtain ⟨g, hgcont, hg2, hgexp⟩ :=
    s576_continuous_log585 (a := (-1 / 2 : ℝ)) (b := (2 : ℝ)) (by norm_num)
      hLcont hzero 2 ⟨by norm_num, by norm_num⟩
  let θ : ℝ → ℝ := fun x => (g x).im
  have hθcont : ContinuousOn θ (Icc (-1 / 2 : ℝ) 2) :=
    Complex.continuous_im.comp_continuousOn hgcont
  have hhoriz : horizontal576 χ T = (θ (1 / 2) - θ 2) / Real.pi := by
    have hcontLD : ContinuousOn (fun x : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I))
        (Icc (1 / 2 : ℝ) 2) := by
      intro x hx
      have hxI : x ∈ Icc (-1 / 2 : ℝ) 2 := ⟨by linarith [hx.1], hx.2⟩
      have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ)
          ((x : ℂ) + (T : ℂ) * I) :=
        DirichletCharacter.differentiable_LFunction hne _
      have hln : ContinuousAt (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I) :=
        hd.continuousAt
      have hca : ContinuousAt (logDeriv (DirichletCharacter.LFunction χ))
          ((x : ℂ) + (T : ℂ) * I) :=
        ((DirichletCharacter.differentiable_LFunction hne).analyticAt _).deriv.continuousAt.div
          hln (hzero x hxI)
      exact (hca.comp (f := fun y : ℝ => (y : ℂ) + (T : ℂ) * I) (by fun_prop)).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo (1 / 2 : ℝ) 2,
        HasDerivAt (fun y : ℝ => DirichletCharacter.LFunction χ ((y : ℂ) + (T : ℂ) * I))
          (deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) x := by
      intro x _
      have hd := ((DirichletCharacter.differentiable_LFunction hne
        ((x : ℂ) + (T : ℂ) * I)).hasDerivAt.comp (x : ℂ)
          ((hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I))).comp_ofReal
      simpa using hd
    have hintLD : IntervalIntegrable (fun x : ℝ =>
        deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I) /
          DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I))
        volume (1 / 2 : ℝ) 2 := by
      have := hcontLD.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 2)
      simpa [logDeriv_apply] using this
    have hint := s576_integral_log_lift585 (a := (1 / 2 : ℝ)) (b := (2 : ℝ)) (by norm_num)
      (hgcont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)) hderiv
      (fun x hx => hgexp x ⟨by linarith [hx.1], hx.2⟩) hintLD
    have him : (∫ x in (1 / 2 : ℝ)..2,
        logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im =
        (g 2).im - (g (1 / 2)).im := by
      have h := congrArg Complex.im hint
      simpa [Complex.sub_im, logDeriv_apply] using h
    unfold horizontal576
    have hsym : (∫ σ in (2 : ℝ)..(1 / 2 : ℝ),
        logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * I)).im =
        -((∫ σ in (1 / 2 : ℝ)..2,
          logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * I)).im) := by
      rw [intervalIntegral.integral_symm (a := (2 : ℝ)) (b := (1 / 2 : ℝ))]
      simp
    rw [hsym, him]
    dsimp [θ]
    ring
  let E0 : ℝ := Real.pi / 2 + 3 / 4
  have hE0 : 0 ≤ E0 := by dsimp [E0]; positivity
  let a : ℝ := if χ.Even then 0 else 1
  have ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    by_cases he : χ.Even
    · left; exact ⟨he, by simp [a, he]⟩
    · right
      have ho : χ.Odd := by
        rcases χ.even_or_odd with h | h
        · exact absurd h he
        · exact h
      exact ⟨ho, by simp [a, he]⟩
  have hreflect_bound : ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |θ σ + θ (1 - σ) - 2 * θ (1 / 2)| ≤ E0 := by
    intro σ hσ
    have hid := s576_h576_phase_reflection hχ hne hTne hzero hgcont hgexp ha hσ.1 hσ.2
    have hgamma := s576_h576_gamma_reflection_parameter_bound585_real a T (σ - 1 / 2)
      (by
        rcases ha with ⟨_, ha0⟩ | ⟨_, ha1⟩
        · linarith
        · linarith)
      hT (by linarith [hσ.1]) (by
        have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        nlinarith [hσ.2, hs])
    have hEq : θ σ + θ (1 - σ) - 2 * θ (1 / 2) =
        -(∫ t in (0 : ℝ)..((σ - 1 / 2) / 2),
          (Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I + (t : ℂ)) -
           Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + ((T : ℂ) / 2) * I - (t : ℂ))).im) := by
      simpa [θ] using hid
    rw [hEq, abs_neg]
    simpa [E0] using hgamma
  let Gfun : ℝ → ℂ := fun σ => ∑' p : Nat.Primes,
    -Complex.log (1 - χ p * (p : ℂ) ^ (-(((σ : ℂ) + (T : ℂ) * I))))
  have hGcont : ContinuousOn Gfun (Icc (3 / 2 : ℝ) 2) :=
    s576_h576_continuousOn_eulerLog χ T
  have hexpG : ∀ σ ∈ Icc (3 / 2 : ℝ) 2,
      Complex.exp (Gfun σ) = DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) := by
    intro σ hσ
    have hs : 1 < ((((σ : ℂ) + (T : ℂ) * I)).re) := by simp; linarith [hσ.1]
    have h1 := DirichletCharacter.LSeries_eulerProduct_exp_log χ hs
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at h1
    simpa [Gfun] using h1
  have hDcont : ContinuousOn (fun σ : ℝ => g σ - Gfun σ) (Icc (3 / 2 : ℝ) 2) :=
    (hgcont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)).sub hGcont
  have hDmaps : MapsTo (fun σ : ℝ => g σ - Gfun σ) (Icc (3 / 2 : ℝ) 2)
      (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) := by
    intro σ hσ
    have hexp1 : Complex.exp (g σ - Gfun σ) = 1 := by
      rw [Complex.exp_sub, hgexp σ ⟨by linarith [hσ.1], hσ.2⟩, hexpG σ hσ]
      rw [div_eq_one_iff_eq (hzero σ ⟨by linarith [hσ.1], hσ.2⟩)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (by simpa using hexp1 : Complex.exp (g σ - Gfun σ) = Complex.exp 0)
    change g σ - Gfun σ ∈ AddSubgroup.zmultiples (2 * Real.pi * I)
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    rw [hk]
    simp
  have hDconst : (fun σ : ℝ => g σ - Gfun σ) 2 = (fun σ : ℝ => g σ - Gfun σ) (3 / 2) :=
    isPreconnected_Icc.constant_of_mapsTo
      (T := (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ))
      (isDiscrete_iff_discreteTopology.mpr
        (NormedSpace.discreteTopology_zmultiples (E := ℂ) (2 * Real.pi * I))) hDcont hDmaps
      (x := (2 : ℝ)) (y := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hright : |θ 2 - θ (3 / 2)| ≤ Real.log 6 := by
    have htheta : θ 2 - θ (3 / 2) = (Gfun 2).im - (Gfun (3 / 2)).im := by
      have := congrArg Complex.im hDconst
      simp only [Complex.sub_im] at this
      dsimp [θ]
      linarith
    rw [htheta]
    have hG2 := s576_h576_norm_eulerLog_le χ (T := T) (σ := 2) (by norm_num)
    have hG32 := s576_h576_norm_eulerLog_le χ (T := T) (σ := 3 / 2) (le_refl _)
    have hpos2 := s576_h576_zeta_two_pos
    have hpos32 := s576_h576_zeta_three_halves_pos
    have hle2 := Real.log_le_log hpos2 s576_h576_zeta_two_le_two
    have hle32 := Real.log_le_log hpos32 s576_h576_zeta_three_halves_le_three
    have hlog6 : Real.log 2 + Real.log 3 = Real.log 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    calc |(Gfun 2).im - (Gfun (3 / 2)).im|
        ≤ |(Gfun 2).im| + |(Gfun (3 / 2)).im| := abs_sub _ _
      _ ≤ ‖Gfun 2‖ + ‖Gfun (3 / 2)‖ := by
          gcongr
          · exact Complex.abs_im_le_norm _
          · exact Complex.abs_im_le_norm _
      _ ≤ Real.log ((riemannZeta ((2 : ℝ) : ℂ)).re) +
            Real.log ((riemannZeta (((3 : ℝ) / 2 : ℝ) : ℂ)).re) := add_le_add hG2 hG32
      _ ≤ Real.log 2 + Real.log 3 := add_le_add hle2 hle32
      _ = Real.log 6 := hlog6
  let ψ : ℝ → ℝ := fun σ => (n : ℝ) * θ σ
  have hψcont : ContinuousOn ψ (Icc (1 / 2 : ℝ) (3 / 2)) :=
    (continuousOn_const.mul hθcont).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let Δ : ℝ := |ψ (3 / 2) - ψ (1 / 2)|
  let k : ℕ := (⌊Δ / Real.pi⌋).toNat
  have hΔ0 : 0 ≤ Δ / Real.pi := div_nonneg (abs_nonneg _) Real.pi_pos.le
  have hk_nonneg : 0 ≤ ⌊Δ / Real.pi⌋ := Int.floor_nonneg.mpr hΔ0
  have hk_cast : (k : ℤ) = ⌊Δ / Real.pi⌋ := Int.toNat_of_nonneg hk_nonneg
  have hk_le : (k : ℝ) * Real.pi ≤ Δ := by
    have h := Int.floor_le (Δ / Real.pi)
    rw [← hk_cast] at h
    have h' : (k : ℝ) ≤ Δ / Real.pi := by exact_mod_cast h
    rwa [le_div_iff₀ Real.pi_pos] at h'
  have hk_lt : Δ < ((k : ℝ) + 1) * Real.pi := by
    have h := Int.lt_floor_add_one (Δ / Real.pi)
    rw [← hk_cast] at h
    have h' : Δ / Real.pi < (k : ℝ) + 1 := by exact_mod_cast h
    rwa [div_lt_iff₀ Real.pi_pos] at h'
  obtain ⟨x, hxmono, hxIoc, hxcos, hxphase⟩ := s576_h576_first_passages_abs hψcont hk_le
  have hxcos' : ∀ i, Real.cos ((n : ℝ) * (g (x i)).im) = 0 := by
    intro i
    have := hxcos i
    simpa [ψ, θ] using this
  have hfx : ∀ i, realPartPower576 χ T n (x i : ℂ) = 0 := by
    intro i
    apply s576_h576_phase_power_zero (g := g) (x := x i) (n := n)
    · exact hgexp (x i) ⟨by linarith [(hxIoc i).1], by linarith [(hxIoc i).2]⟩
    · exact hxcos' i
  let C : ℕ := (⌊(n : ℝ) * E0 / Real.pi⌋).toNat + 2
  have hC : (n : ℝ) * E0 / Real.pi + 1 < (C : ℝ) := by
    have hq0 : 0 ≤ (n : ℝ) * E0 / Real.pi := by positivity
    have hfl0 : 0 ≤ ⌊(n : ℝ) * E0 / Real.pi⌋ := Int.floor_nonneg.mpr hq0
    have hCeq : (C : ℤ) = ⌊(n : ℝ) * E0 / Real.pi⌋ + 2 := by
      dsimp [C]
      push_cast
      rw [Int.toNat_of_nonneg hfl0]
    have hlt := Int.lt_floor_add_one ((n : ℝ) * E0 / Real.pi)
    have hCreal : (C : ℝ) = (⌊(n : ℝ) * E0 / Real.pi⌋ : ℝ) + 2 := by
      exact_mod_cast hCeq
    have hfl : (⌊(n : ℝ) * E0 / Real.pi⌋ : ℝ) ≤ (n : ℝ) * E0 / Real.pi := by
      exact_mod_cast Int.floor_le ((n : ℝ) * E0 / Real.pi)
    have hlt' : (n : ℝ) * E0 / Real.pi < (⌊(n : ℝ) * E0 / Real.pi⌋ : ℝ) + 1 := by
      exact_mod_cast hlt
    linarith
  obtain ⟨y, hyIoo, hycos, hyinj⟩ :=
    s576_h576_partner_construct (k := k) (C := C) (x := x) (ψ := ψ) (n := n) (E0 := E0)
      hE0 hxmono hxIoc hxphase
      (by
        have hθ0 : ContinuousOn θ (Icc (0 : ℝ) (1 / 2)) :=
          hθcont.mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hmul : Continuous (fun z : ℝ => (n : ℝ) * z) := by fun_prop
        have hfun : (fun z : ℝ => (n : ℝ) * z) ∘ θ = ψ := by
          funext x; simp [ψ]
        rw [← hfun]
        exact hmul.comp_continuousOn hθ0)
      (by
        intro σ hσ
        have hreflθ := hreflect_bound σ hσ
        have heqψ : ψ σ + ψ (1 - σ) - 2 * ψ (1 / 2) =
            (n : ℝ) * (θ σ + θ (1 - σ) - 2 * θ (1 / 2)) := by
          dsimp [ψ]; ring
        rw [heqψ, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left hreflθ (Nat.cast_nonneg n))
      hC
  have hfy : ∀ i hC hi, realPartPower576 χ T n (y i hC hi : ℂ) = 0 := by
    intro i hC hi
    have hy_mem := hyIoo i hC hi
    apply s576_h576_phase_power_zero (g := g) (x := y i hC hi) (n := n)
    · exact hgexp (y i hC hi) ⟨by linarith [hy_mem.1, (hxIoc i).2], by linarith [hy_mem.2]⟩
    · have hcos := hycos i hC hi
      dsimp [ψ] at hcos
      simpa [θ] using hcos
  have hc' : realPartPower576 χ T n (5 / 4 : ℂ) ≠ 0 := by
    intro h0
    have h0' : realPartPower576 χ T n ((5 / 4 : ℝ) : ℂ) = 0 := by
      have hcast : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; norm_num
      rw [hcast]
      exact h0
    rw [realPartPower_real576] at h0'
    exact hc (by simpa using congrArg Complex.re h0')
  have hCbound := s576_h576_count_zeros χ hne (T := T) (n := n) (C := C) (k := k)
    (x := x) (y := y) hnpos hc' hxmono hxIoc hfx hyIoo hfy hyinj
  have hmiddle : |θ (1 / 2) - θ (3 / 2)| / Real.pi ≤
      jensenMass576 χ T n + 3 / 4 + 2 / (n : ℝ) := by
    have hΔeq : Δ = (n : ℝ) * |θ (3 / 2) - θ (1 / 2)| := by
      dsimp [Δ, ψ]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hk_lt' : Δ / Real.pi < (k : ℝ) + 1 := by
      rwa [div_lt_iff₀ Real.pi_pos]
    have hnposR : (0 : ℝ) < n := by positivity
    have hk1 : |θ (1 / 2) - θ (3 / 2)| / Real.pi < ((k : ℝ) + 1) / (n : ℝ) := by
      have h1 : |θ (1 / 2) - θ (3 / 2)| / Real.pi =
          (Δ / Real.pi) / (n : ℝ) := by
        rw [abs_sub_comm, hΔeq]
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      rw [h1]
      exact div_lt_div_of_pos_right hk_lt' hnposR
    have hbound_kn : ((k : ℝ) + 1) / (n : ℝ) ≤ jensenMass576 χ T n + 3 / 4 + 2 / (n : ℝ) := by
      have hq0 : 0 ≤ (n : ℝ) * E0 / Real.pi := by positivity
      have hfl0 : 0 ≤ ⌊(n : ℝ) * E0 / Real.pi⌋ := Int.floor_nonneg.mpr hq0
      have hCeq : (C : ℤ) = ⌊(n : ℝ) * E0 / Real.pi⌋ + 2 := by
        dsimp [C]
        push_cast
        rw [Int.toNat_of_nonneg hfl0]
      have hCreal : (C : ℝ) = (⌊(n : ℝ) * E0 / Real.pi⌋ : ℝ) + 2 := by
        exact_mod_cast hCeq
      have hfl : (⌊(n : ℝ) * E0 / Real.pi⌋ : ℝ) ≤ (n : ℝ) * E0 / Real.pi := by
        exact_mod_cast Int.floor_le ((n : ℝ) * E0 / Real.pi)
      have hC_le : (C : ℝ) ≤ (n : ℝ) * E0 / Real.pi + 2 := by linarith
      have hE0_le : E0 ≤ 3 * Real.pi / 4 := by
        dsimp [E0]
        nlinarith [Real.pi_gt_three]
      have hratio : E0 / (2 * Real.pi) ≤ 3 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hE0_le, Real.pi_pos]
      have hCfin : (C : ℝ) / 2 + 1 ≤ 3 * (n : ℝ) / 4 + 2 := by
        have h1 : (C : ℝ) / 2 ≤ ((n : ℝ) * E0 / Real.pi) / 2 + 1 := by linarith
        have h2 : ((n : ℝ) * E0 / Real.pi) / 2 = (n : ℝ) * (E0 / (2 * Real.pi)) := by
          field_simp
        have h3 : (n : ℝ) * (E0 / (2 * Real.pi)) ≤ (n : ℝ) * (3 / 8) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        nlinarith [h1, h2, h3, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      have hkC : (k : ℝ) ≤ (n : ℝ) * jensenMass576 χ T n + (C : ℝ) / 2 := hCbound
      rw [div_le_iff₀ hnposR]
      have hmul2 : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp
      nlinarith [hkC, hCfin, hmul2]
    exact (le_of_lt hk1).trans hbound_kn
  have hfinal : |horizontal576 χ T| ≤ jensenMass576 χ T n + 1.5 + 2 / (n : ℝ) := by
    have hright_pi : |θ (3 / 2) - θ 2| / Real.pi ≤ 2 / 3 := by
      have h1 : |θ 2 - θ (3 / 2)| ≤ Real.log 6 := hright
      have h2 : |θ (3 / 2) - θ 2| = |θ 2 - θ (3 / 2)| := abs_sub_comm _ _
      have hlog6 := s576_h576_log6_le_two
      have hpi := Real.pi_gt_three
      rw [h2, div_le_iff₀ Real.pi_pos]
      nlinarith [h1, hlog6, hpi]
    rw [hhoriz, abs_div, abs_of_pos Real.pi_pos]
    have hsplit : |θ (1 / 2) - θ 2| / Real.pi ≤
        |θ (1 / 2) - θ (3 / 2)| / Real.pi + |θ (3 / 2) - θ 2| / Real.pi := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) Real.pi_pos.le
    have hsum := hsplit.trans (add_le_add hmiddle hright_pi)
    linarith
  exact hfinal

/-- LEAF: Trudgian arXiv 1206.1844v4 page 4 the zero count before display 2.8, pages 4 and 5
Lemma 2 Backlund's trick, page 6 display 3.9, page 7 display 4.3, at one fixed power `N`.
For a primitive nonprincipal character at a height `|T| ≥ 1` with no zero of `L` on the
horizontal segment, and a power `N ≥ 1` with `Re L(5/4 + iT)^N ≠ 0`, the horizontal argument
divided by `π` is at most the Jensen mass at that power plus the loose budget `1.5`, which
covers `E/(2π)` of display 3.14 and the right endpoint, plus `2/N` from the two `+ 1` terms.
HARD: the first passage phase count, the Backlund pairing through the functional equation and
Jensen's formula on the disc of centre `5/4` and radius `9/7`. -/
theorem leaf_horizontal_one_power576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0)
    (N : ℕ) (hN : 1 ≤ N)
    (hc : (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N).re ≠ 0) :
    |horizontal576 χ T| ≤ jensenMass576 χ T N + 1.5 + 2 / (N : ℝ) := by
  exact s576_h576_single_power_bound χ hχ hne hT hgood hN hc

/-- Trudgian page 7 display 4.2, Rosser's observation: along the chosen powers the ratio
`Re L(5/4 + iT)^N / |L(5/4 + iT)|^N` tends to `1`, so eventually `Re L(5/4 + iT)^N ≠ 0`.
PROVED. -/
theorem rosser_eventually_ne576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ → ℕ)
    (hcentre : Tendsto (fun k =>
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ N k)
      atTop (𝓝 1)) :
    ∀ᶠ k in atTop,
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re ≠ 0 := by
  have hev := hcentre.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hev] with k hk h0
  rw [h0, zero_div] at hk
  norm_num at hk

/-- Trudgian page 7, sending `N → ∞` after display 4.7: along a strictly increasing sequence of
powers, `2/N_k ≤ ε` eventually and `N_k ≥ 1` eventually. PROVED. -/
theorem powers_eventually_large576 (N : ℕ → ℕ) (hN : StrictMono N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, 1 ≤ N k ∧ 2 / (N k : ℝ) ≤ ε := by
  have hNt : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop
  filter_upwards [hNt.eventually_ge_atTop (2 / ε + 1)] with k hk
  have hpos : 0 < (N k : ℝ) := lt_of_lt_of_le (by positivity) hk
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ N k := le_trans (by linarith [div_pos two_pos hε]) hk
    exact_mod_cast h1
  · rw [div_le_iff₀ hpos]
    have h2 : 2 / ε * ε = 2 := by field_simp
    nlinarith

/-- Assembly of `horizontal_of_jensen576`, the exact statement of the parent. The single power
leaf applies at every late power of the Rosser sequence, where the mass is at most `B + ε/2`
and `2/N_k ≤ ε/2`; letting `ε → 0` gives the bound. CONDITIONAL ON
`leaf_horizontal_one_power576` only. -/
theorem horizontal_of_jensen576_split {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0)
    (N : ℕ → ℕ) (hN : StrictMono N)
    (hcentre : Tendsto (fun k =>
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ N k)
      atTop (𝓝 1))
    {B : ℝ} (hB : ∀ ε > 0, ∀ᶠ k in atTop, jensenMass576 χ T (N k) ≤ B + ε) :
    |horizontal576 χ T| ≤ B + 1.5 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h1 := hB (ε / 2) (by linarith)
  have h2 := powers_eventually_large576 N hN (ε := ε / 2) (by linarith)
  have h3 := rosser_eventually_ne576 χ T N hcentre
  obtain ⟨k, hk1, ⟨hk2, hk3⟩, hk4⟩ := (h1.and (h2.and h3)).exists
  have hleaf := leaf_horizontal_one_power576 χ hχ hne hT hgood (N k) hk2 hk4
  linarith

/-- Twin check: the assembly has exactly the type of the parent declaration. -/
example : type_of% @horizontal_of_jensen576 := @horizontal_of_jensen576_split

end LeanLab.DERZ1997.Decomp576a
