import Mathlib
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import LeanLab.PNTPort.ZetaZeros.LogDerivZero
import LeanLab.RamareSaouter2003.Lemma1Zeta

/-! Private helper module for Decomp359g: generic phase, Jensen and pairing lemmas,
ported from the proved generic section of Decomp576a/Decomp576b. AI wrote this code. -/

namespace LeanLab.RamareSaouter2003.HelpersBacklund_r8m4

open MeromorphicOn Metric Complex Set Filter Topology MeasureTheory

namespace Decomp576b
theorem paired_distance_left576 {η x y : ℝ} (hη : 0 ≤ η)
    (hx : 1 / 2 ≤ x) (hxc : x ≤ 1 + η) (hy : y ≤ 1 / 2)
    (hpair : 1 - x ≤ y) :
    |1 + η - x| * |1 + η - y| ≤ (1 / 2 + η) ^ 2 := by
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + η - x),
    abs_of_nonneg (by linarith : 0 ≤ 1 + η - y)]
  have hprod : (1 + η - x) * (1 + η - y) ≤ (1 + η - x) * (η + x) := by
    gcongr
    linarith
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Backlund's paired distance product on the right of the Jensen centre.
Trudgian page 5, display 3.8, before fixing the outer endpoint.
-/
theorem paired_distance_right576 {η x y σ : ℝ} (hη : 0 ≤ η)
    (hx : 1 + η ≤ x) (hxσ : x ≤ σ) (hy : y ≤ 1 / 2)
    (hpair : 1 - x ≤ y) :
    |1 + η - x| * |1 + η - y| ≤ σ ^ 2 - σ - η * (1 + η) := by
  rw [abs_of_nonpos (by linarith : 1 + η - x ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 1 + η - y)]
  have hp : (-(1 + η - x)) * (1 + η - y) ≤ (x - 1 - η) * (η + x) := by
    have heq : -(1 + η - x) = x - 1 - η := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hmono : x ^ 2 - x ≤ σ ^ 2 - σ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ σ - x)
      (by linarith : 0 ≤ σ + x - 1)]
  nlinarith

/-- The product bound for a reflected pair yields two log-radius weights.
Trudgian page 6, display 3.11. Both distances are positive, so no central zero
is hidden by the totalized real logarithm.
-/
theorem paired_jensen_weight576 {r a d e : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hd : 0 < d) (he : 0 < e) (hprod : d * e ≤ a ^ 2) :
    2 * Real.log r ≤ Real.log (r * a / d) + Real.log (r * a / e) := by
  have hratio : r ^ 2 ≤ (r * a / d) * (r * a / e) := by
    have heq : (r * a / d) * (r * a / e) = r ^ 2 * a ^ 2 / (d * e) := by ring
    rw [heq, le_div_iff₀ (mul_pos hd he)]
    nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg r)]
  have hlog := Real.log_le_log (sq_pos_of_pos hr) hratio
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hlog
  simpa using hlog

/-- The two distance cases agree at Backlund's chosen endpoint.
Trudgian page 5, displays 3.7 and 3.8 and the sentence following them.
-/
theorem paired_distance576 {η x y : ℝ} (hη : 0 ≤ η)
    (hx : 1 / 2 ≤ x) (hxσ : x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η))
    (hy : y ≤ 1 / 2) (hpair : 1 - x ≤ y) :
    |1 + η - x| * |1 + η - y| ≤ (1 / 2 + η) ^ 2 := by
  by_cases hxc : x ≤ 1 + η
  · exact paired_distance_left576 hη hx hxc hy hpair
  · have h := paired_distance_right576 hη (le_of_not_ge hxc) hxσ hy hpair
    have hs :
        (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) ^ 2 -
          (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - η * (1 + η) =
            (1 / 2 + η) ^ 2 := by
      calc
        _ = ((Real.sqrt 2) ^ 2 - 1) * (1 / 2 + η) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rwa [hs] at h

/-- Every unpaired right zero has distance at most the base radius.
Trudgian page 5, sentence after display 3.8.
-/
theorem unpaired_distance576 {η x : ℝ} (hη : 0 ≤ η)
    (hx : 1 / 2 ≤ x) (hxσ : x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η)) :
    |1 + η - x| ≤ 1 / 2 + η := by
  have hs : Real.sqrt 2 ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have ha : 0 ≤ 1 / 2 + η := by linarith
  have hm := mul_le_mul_of_nonneg_right hs ha
  rw [abs_le]
  constructor <;> linarith

/-- The finite paired product in Backlund's Jensen lower bound.
Trudgian page 5, display 3.3. The indexing sets record paired and unpaired zeros.
-/
theorem backlund_product576 {ι κ : Type*} (P : Finset ι) (U : Finset κ)
    {η : ℝ} (hη : 0 ≤ η) (x y : ι → ℝ) (u : κ → ℝ)
    (hx : ∀ i ∈ P, 1 / 2 ≤ x i ∧ x i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η))
    (hy : ∀ i ∈ P, y i ≤ 1 / 2 ∧ 1 - x i ≤ y i)
    (hu : ∀ i ∈ U, 1 / 2 ≤ u i ∧ u i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η)) :
    (∏ i ∈ P, |1 + η - x i| * |1 + η - y i|) *
      (∏ i ∈ U, |1 + η - u i|) ≤ (1 / 2 + η) ^ (2 * P.card + U.card) := by
  have hp : (∏ i ∈ P, |1 + η - x i| * |1 + η - y i|) ≤
      ∏ _i ∈ P, (1 / 2 + η) ^ 2 := by
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      exact paired_distance576 hη (hx i hi).1 (hx i hi).2 (hy i hi).1 (hy i hi).2
  have hu' : (∏ i ∈ U, |1 + η - u i|) ≤ ∏ _i ∈ U, (1 / 2 + η) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact abs_nonneg _
    · intro i hi
      exact unpaired_distance576 hη (hu i hi).1 (hu i hi).2
  have hm := mul_le_mul hp hu' (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
  simpa only [Finset.prod_const, ← pow_mul, ← pow_add] using hm

/-- The finite logarithmic Jensen weight supplied by paired and unpaired distances.
Trudgian page 6, display 3.9, with arbitrary finite indexing sets.
-/
theorem backlund_log_weight576 {ι κ : Type*} (P : Finset ι) (U : Finset κ)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (d e : ι → ℝ) (u : κ → ℝ)
    (hd : ∀ i ∈ P, 0 < d i) (he : ∀ i ∈ P, 0 < e i)
    (hp : ∀ i ∈ P, d i * e i ≤ a ^ 2)
    (hu : ∀ i ∈ U, 0 < u i ∧ u i ≤ a) :
    (2 * (P.card : ℝ) + (U.card : ℝ)) * Real.log r ≤
      (∑ i ∈ P, (Real.log (r * a / d i) + Real.log (r * a / e i))) +
        ∑ i ∈ U, Real.log (r * a / u i) := by
  have hP := Finset.sum_le_sum (s := P) (fun i hi =>
    paired_jensen_weight576 hr ha (hd i hi) (he i hi) (hp i hi))
  have hU : (∑ _i ∈ U, Real.log r) ≤ ∑ i ∈ U, Real.log (r * a / u i) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.log_le_log hr
    rw [le_div_iff₀ (hu i hi).1]
    exact mul_le_mul_of_nonneg_left (hu i hi).2 hr.le
  have h := add_le_add hP hU
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  nlinarith

end Decomp576b

namespace Backlund585
open MeromorphicOn Metric

theorem continuous_log585 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hzero : ∀ x ∈ Icc a b, f x ≠ 0)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Icc a b) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ g x₀ = Complex.log (f x₀) ∧
      ∀ x ∈ Icc a b, Complex.exp (g x) = f x := by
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

/-- The real part of a power is its norm power times the cosine of the multiplied lifted phase.
Trudgian page 4, display 2.7, with the exponential lift written explicitly.
-/
theorem power_re_phase585 {z w : ℂ} (h : Complex.exp w = z) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * w.im) := by
  rw [← h, ← Complex.exp_nat_mul, Complex.exp_re, Complex.norm_exp,
    ← Real.exp_nat_mul]
  simp

/-- LEAF. A continuous phase reaches an intermediate level for the first time.
Trudgian pages 4 and 5, Lemma 2 and display 3.1.
Every preceding parameter has strictly smaller phase. No monotonicity is assumed.
-/
theorem first_passage585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) {c : ℝ} (ha : θ a < c) (hb : c ≤ θ b) :
    ∃ x ∈ Ioc a b, θ x = c ∧ ∀ y ∈ Ico a x, θ y < c := by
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

/-- First passages through strictly increasing levels occur in strict order.
Trudgian page 5, the ordered zero selection preceding display 3.4.
-/
theorem first_passages585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) {n : ℕ} (c : Fin n → ℝ)
    (hc : StrictMono c) (ha : ∀ i, θ a < c i) (hb : ∀ i, c i ≤ θ b) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ i, x i ∈ Ioc a b ∧ θ (x i) = c i ∧ ∀ y ∈ Ico a (x i), θ y < c i := by
  have hall : ∀ i, ∃ x ∈ Ioc a b, θ x = c i ∧ ∀ y ∈ Ico a x, θ y < c i :=
    fun i => first_passage585 hab hθ (ha i) (hb i)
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

/-- Half-integer phase levels give zeros of the real part power.
Trudgian page 4, display 2.7 and the phase counting before display 2.8.
-/
theorem power_re_zero_of_level585 {z w : ℂ} (h : Complex.exp w = z) (n : ℕ) (m : ℤ)
    (hlevel : (n : ℝ) * w.im = Real.pi / 2 + (m : ℝ) * Real.pi) :
    (z ^ n).re = 0 := by
  rw [power_re_phase585 h n, hlevel, Real.cos_add_int_mul_pi, Real.cos_pi_div_two,
    mul_zero, mul_zero]

/-- A continuous exponential lift differentiates to the logarithmic derivative.
Trudgian pages 3 and 4, display 2.3 and segment C3.
Mathlib supplies the inverse derivative rule over the real scalars.
-/
theorem hasDerivAt_log_lift585 {f g : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hg : ContinuousAt g x) (hf : HasDerivAt f f' x)
    (hexp : Complex.exp ∘ g =ᶠ[𝓝 x] f) :
    HasDerivAt g (f' / f x) x := by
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

/-- The logarithmic derivative integral equals the endpoint difference of a continuous logarithm.
Trudgian pages 3 and 4, display 2.3 and the oriented segment C3.
-/
theorem integral_log_lift585 {a b : ℝ} (hab : a ≤ b) {f f' g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hexp : ∀ x ∈ Icc a b, Complex.exp (g x) = f x)
    (hint : IntervalIntegrable (fun x => f' x / f x)
      MeasureTheory.volume a b) :
    (∫ x in a..b, f' x / f x) = g b - g a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg _ hint
  intro x hx
  apply hasDerivAt_log_lift585
  · exact (hg x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2)
  · exact hf x hx
  · filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hexp y hy

/-- LEAF. An entire function nonzero on a horizontal segment has a continuous real phase.
Trudgian pages 3 and 4, displays 2.3 and 2.7 to 2.8.
The right endpoint phase is the principal argument. Its variation equals the
imaginary logarithmic derivative integral. Every power has the expected cosine formula.
-/
theorem holomorphic_segment_phase585 {a b : ℝ} (hab : a ≤ b)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (w : ℂ)
    (hzero : ∀ x ∈ Icc a b, f ((x : ℂ) + w) ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      θ b = Complex.arg (f ((b : ℂ) + w)) ∧
      (∀ x ∈ Icc a b, ∀ n : ℕ,
        (f ((x : ℂ) + w) ^ n).re =
          ‖f ((x : ℂ) + w)‖ ^ n * Real.cos ((n : ℝ) * θ x)) ∧
      (∫ x in a..b, logDeriv f ((x : ℂ) + w)).im = θ b - θ a := by
  have hcont : Continuous (fun x : ℝ => f ((x : ℂ) + w)) :=
    hf.continuous.comp (by fun_prop)
  obtain ⟨g, hg, hgb, hexp⟩ := continuous_log585 hab hcont.continuousOn hzero b
    (right_mem_Icc.mpr hab)
  refine ⟨fun x => (g x).im, Complex.continuous_im.comp_continuousOn hg,
    by simp only [hgb, Complex.log_im], ?_, ?_⟩
  · intro x hx n
    exact power_re_phase585 (hexp x hx) n
  · have hlogc : ContinuousOn (fun x : ℝ => logDeriv f ((x : ℂ) + w)) (Icc a b) := by
      intro x hx
      have hc : ContinuousAt (logDeriv f) ((x : ℂ) + w) :=
        ((hf.analyticAt _).deriv).continuousAt.div (hf.continuous.continuousAt) (hzero x hx)
      exact (hc.comp (f := fun y : ℝ => (y : ℂ) + w) (by fun_prop)).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo a b,
        HasDerivAt (fun y : ℝ => f ((y : ℂ) + w)) (deriv f ((x : ℂ) + w)) x := by
      intro x _
      have hd := ((hf ((x : ℂ) + w)).hasDerivAt.comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const w)).comp_ofReal
      simpa using hd
    have hi := integral_log_lift585 hab hg hderiv hexp
      (by simpa only [logDeriv_apply] using
        hlogc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
    simpa only [Complex.sub_im, logDeriv_apply] using congrArg Complex.im hi

/-- A phase increase greater than n pi produces n distinct interior cosine zeros.
Trudgian page 4, the inequality preceding display 2.8.
Half-integer levels are chosen with the floor function and ordered first passages.
-/
theorem phase_zero_count585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) {n : ℕ}
    (hn : (n : ℝ) * Real.pi < θ b - θ a) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ i, x i ∈ Ioo a b ∧ Real.cos (θ (x i)) = 0 := by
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
  obtain ⟨x, hx, hval⟩ := first_passages585 hab hθ c hc ha hb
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

/-- LEAF. The logarithmic weights of any finite set of distinct zeros are bounded by the Jensen mean difference.
Trudgian page 4 display 2.9 and page 7 display 4.3.
The function is entire and nonzero at the centre. Analytic zero orders are at least one.
Mathlib supplies Jensen formula. This statement does not construct reflected partners.
-/
theorem finite_zero_jensen585 (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hc : f c ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, ‖c - z‖ < R ∧ f z = 0) :
    (∑ z ∈ S, Real.log (R / ‖c - z‖)) ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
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


/-- The normalized path exp of i t has nonzero real part at its first full pi turn.
Trudgian page 4, Lemma 2 wording after display 3.1.
This is evidence for a source QUESTION about literal threshold attainment.
It does not refute the sealed horizontal argument bound.
-/
theorem integer_first_passage_not_zero585 :
    (∀ t ∈ Ico (0 : ℝ) Real.pi, |t| < Real.pi) ∧
    |Real.pi| = Real.pi ∧ (Complex.exp ((Real.pi : ℂ) * I)).re ≠ 0 := by
  refine ⟨fun t ht => ?_, abs_of_pos Real.pi_pos, ?_⟩
  · simpa only [abs_of_nonneg ht.1] using ht.2
  · simp

/-- An absolute phase change greater than n pi gives n distinct interior cosine zeros.
Trudgian page 4, the absolute variation inequality before display 2.8.
The negative variation case uses cosine symmetry.
-/
theorem phase_zero_count_abs585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) {n : ℕ}
    (hn : (n : ℝ) * Real.pi < |θ b - θ a|) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ i, x i ∈ Ioo a b ∧ Real.cos (θ (x i)) = 0 := by
  by_cases h : 0 ≤ θ b - θ a
  · rw [abs_of_nonneg h] at hn
    exact phase_zero_count585 hab hθ hn
  · have hh : (n : ℝ) * Real.pi < -θ b - -θ a := by
      rw [abs_of_neg (lt_of_not_ge h)] at hn
      linarith
    obtain ⟨x, hx, hval⟩ := phase_zero_count585 hab hθ.neg hh
    exact ⟨x, hx, fun i => ⟨(hval i).1, by simpa using (hval i).2⟩⟩

/-- A far right zero has at least two log-radius weights at the fixed circle parameters.
Trudgian page 6, display 3.10 and the threshold argument after display 3.11.
The threshold is one, the centre is five quarters and the radius is nine sevenths.
-/
theorem far_zero_weight585 {x : ℝ} (hx0 : 1 ≤ x)
    (hx1 : x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + 1 / 4))
    (hxc : x ≠ 5 / 4) :
    2 * Real.log (12 / 7 : ℝ) ≤ Real.log ((9 / 7 : ℝ) / |5 / 4 - x|) := by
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

/-- The reflected partner of a right zero below the threshold one lies inside the Jensen circle.
Trudgian page 6, the paragraph before display 3.11.
The reflection inequality is explicit. No partner is constructed by this geometric step.
-/
theorem near_partner_in_circle585 {x y : ℝ} (hx1 : x < 1)
    (hy : y ≤ 1 / 2) (hpair : 1 - x ≤ y) :
    |(5 / 4 : ℝ) - y| < 9 / 7 := by
  rw [abs_of_nonneg (by linarith : 0 ≤ (5 / 4 : ℝ) - y)]
  linarith

/-- A finite set covering the cosine zeros bounds continuous phase variation by its cardinality plus one times pi.
Trudgian page 4, the inequality before display 2.8.
The proof uses the strict ordered crossing construction and finite cardinality.
-/
theorem phase_variation_le_card585 {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (S : Finset ℝ)
    (hS : ∀ x ∈ Ioo a b, Real.cos (θ x) = 0 → x ∈ S) :
    |θ b - θ a| ≤ ((S.card : ℝ) + 1) * Real.pi := by
  classical
  by_contra hn
  have hn' : ((S.card + 1 : ℕ) : ℝ) * Real.pi < |θ b - θ a| := by
    push_cast
    exact lt_of_not_ge hn
  obtain ⟨x, hx, hval⟩ := phase_zero_count_abs585 hab hθ hn'
  let e : Fin (S.card + 1) → S := fun i => ⟨x i, hS (x i) (hval i).1 (hval i).2⟩
  have he : Function.Injective e := by
    intro i j hij
    exact hx.injective (congrArg Subtype.val hij)
  have hh := Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin, Fintype.card_coe] at hh
  omega

/-- LEAF. Distinct paired and unpaired zeros inside the Jensen circle give the Backlund count budget.
Trudgian page 6 display 3.9 and page 7 display 4.3.
The pair distance product and unpaired distance bounds remain explicit.
The proved Backlund log weight and finite-zero Jensen theorem are reused.
-/
theorem paired_zero_jensen585 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {r a : ℝ}
    (hr : 1 < r) (ha : 0 < a) (hc : f c ≠ 0)
    (x y : ι → ℂ) (u : κ → ℂ)
    (hinj : Function.Injective (Sum.elim (Sum.elim x y) u))
    (hx : ∀ i, ‖c - x i‖ < r * a ∧ f (x i) = 0)
    (hy : ∀ i, ‖c - y i‖ < r * a ∧ f (y i) = 0)
    (hu : ∀ i, ‖c - u i‖ < r * a ∧ f (u i) = 0)
    (hp : ∀ i, ‖c - x i‖ * ‖c - y i‖ ≤ a ^ 2)
    (hu' : ∀ i, ‖c - u i‖ ≤ a) :
    (2 * (Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * Real.log r ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c (r * a) - Real.log ‖f c‖ := by
  classical
  let z : (ι ⊕ ι) ⊕ κ → ℂ := Sum.elim (Sum.elim x y) u
  let S : Finset ℂ := Finset.univ.image z
  have hS : ∀ v ∈ S, ‖c - v‖ < r * a ∧ f v = 0 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases i with (i | i) | i
    · exact hx i
    · exact hy i
    · exact hu i
  have hj := finite_zero_jensen585 f hf c (mul_pos (by linarith) ha) hc S hS
  have hsum : (∑ v ∈ S, Real.log (r * a / ‖c - v‖)) =
      (∑ i, Real.log (r * a / ‖c - x i‖)) +
      (∑ i, Real.log (r * a / ‖c - y i‖)) +
      ∑ i, Real.log (r * a / ‖c - u i‖) := by
    dsimp only [S]
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hsum] at hj
  have hpos {v : ℂ} (hv : f v = 0) : 0 < ‖c - v‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have heq' : c = v := sub_eq_zero.mp heq
    exact hc (heq' ▸ hv)
  have hw := Decomp576b.backlund_log_weight576 (Finset.univ : Finset ι) (Finset.univ : Finset κ)
    (by linarith : 0 < r) ha (fun i => ‖c - x i‖) (fun i => ‖c - y i‖)
    (fun i => ‖c - u i‖) (fun i _ => hpos (hx i).2) (fun i _ => hpos (hy i).2)
    (fun i _ => hp i) (fun i _ => ⟨hpos (hu i).2, hu' i⟩)
  simp only [Finset.card_univ, Finset.sum_add_distrib] at hw
  exact hw.trans hj

theorem finite_zero_jensen_analytic (f : ℂ → ℂ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hA : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, ‖c - z‖ < R ∧ f z = 0) :
    (∑ z ∈ S, Real.log (R / ‖c - z‖)) ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  classical
  have hcball : c ∈ closedBall c R := by
    simpa only [mem_closedBall, dist_self] using hR.le
  let D := MeromorphicOn.divisor f (closedBall c R)
  let W : ℂ → ℝ := fun z => (D z : ℝ) * Real.log (R / ‖c - z‖)
  have hD0 : D c = 0 := by
    rw [show D c = _ from hA.divisor_apply hcball,
      (hA c hcball).analyticOrderAt_eq_zero.mpr hc]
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
    have hord : analyticOrderAt f z ≠ ⊤ := by
      refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall
        hcball hzball ?_
      rw [(hA c hcball).analyticOrderAt_eq_zero.mpr hc]
      exact ENat.zero_ne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord
    have hn0 : n ≠ 0 := by
      intro hn0
      have hz0 : analyticOrderAt f z = 0 := by rw [← hn, hn0]; rfl
      exact ((hA z hzball).analyticOrderAt_eq_zero.mp hz0) (hS z hz).2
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

theorem paired_zero_jensen_analytic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ℂ → ℂ) (c : ℂ) {r a : ℝ}
    (hr : 1 < r) (ha : 0 < a) (hc : f c ≠ 0)
    (hA : AnalyticOnNhd ℂ f (closedBall c (r * a)))
    (x y : ι → ℂ) (u : κ → ℂ)
    (hinj : Function.Injective (Sum.elim (Sum.elim x y) u))
    (hx : ∀ i, ‖c - x i‖ < r * a ∧ f (x i) = 0)
    (hy : ∀ i, ‖c - y i‖ < r * a ∧ f (y i) = 0)
    (hu : ∀ i, ‖c - u i‖ < r * a ∧ f (u i) = 0)
    (hp : ∀ i, ‖c - x i‖ * ‖c - y i‖ ≤ a ^ 2)
    (hu' : ∀ i, ‖c - u i‖ ≤ a) :
    (2 * (Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * Real.log r ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c (r * a) - Real.log ‖f c‖ := by
  classical
  let z : (ι ⊕ ι) ⊕ κ → ℂ := Sum.elim (Sum.elim x y) u
  let S : Finset ℂ := Finset.univ.image z
  have hS : ∀ v ∈ S, ‖c - v‖ < r * a ∧ f v = 0 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases i with (i | i) | i
    · exact hx i
    · exact hy i
    · exact hu i
  have hj := finite_zero_jensen_analytic f c (mul_pos (by linarith) ha) hA hc S hS
  have hsum : (∑ v ∈ S, Real.log (r * a / ‖c - v‖)) =
      (∑ i, Real.log (r * a / ‖c - x i‖)) +
      (∑ i, Real.log (r * a / ‖c - y i‖)) +
      ∑ i, Real.log (r * a / ‖c - u i‖) := by
    dsimp only [S]
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hsum] at hj
  have hpos {v : ℂ} (hv : f v = 0) : 0 < ‖c - v‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have heq' : c = v := sub_eq_zero.mp heq
    exact hc (heq' ▸ hv)
  have hw := Decomp576b.backlund_log_weight576 (Finset.univ : Finset ι) (Finset.univ : Finset κ)
    (by linarith : 0 < r) ha (fun i => ‖c - x i‖) (fun i => ‖c - y i‖)
    (fun i => ‖c - u i‖) (fun i _ => hpos (hx i).2) (fun i _ => hpos (hy i).2)
    (fun i _ => hp i) (fun i _ => ⟨hpos (hu i).2, hu' i⟩)
  simp only [Finset.card_univ, Finset.sum_add_distrib] at hw
  exact hw.trans hj

end Backlund585

namespace GammaSharp
open Complex Filter Topology Set MeasureTheory

theorem GammaSeq_reflected_ratio (z : ℂ) (h : ℝ) (hz : z.im ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    Complex.GammaSeq (z + h) n * Complex.GammaSeq (z - h) n /
        Complex.GammaSeq z n ^ 2 =
      ∏ k ∈ Finset.range (n + 1), (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹ := by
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

theorem Gamma_reflected_ratio_tendsto (z : ℂ) (h : ℝ) (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (n + 1),
      (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹) atTop
      (𝓝 (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)) := by
  have hΓ : Complex.Gamma z ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hh := ((Complex.GammaSeq_tendsto_Gamma (z + h)).mul
    (Complex.GammaSeq_tendsto_Gamma (z - h))).div
    ((Complex.GammaSeq_tendsto_Gamma z).pow 2) (pow_ne_zero _ hΓ)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact GammaSeq_reflected_ratio z h hz hn

lemma log_im_term_bound (z : ℂ) (h : ℝ) (hzr : 1 / 4 ≤ z.re) (hzim : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) (k : ℕ) :
    ‖(h : ℂ) ^ 2 / (z + k) ^ 2‖ ≤ 1 / 2 ∧
      |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
        (3 / 2 : ℝ) * ‖(h : ℂ) ^ 2 / (z + k) ^ 2‖ := by
  set u : ℂ := (h : ℂ) ^ 2 / (z + k) ^ 2 with hu
  have hnorm : ‖u‖ = h ^ 2 / ‖z + k‖ ^ 2 := by
    simp only [u, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden : ‖z + k‖ ^ 2 = (z.re + k) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hy : (700 : ℝ) ≤ z.im := hzim
  have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden_ge : ((k : ℝ) + 1 / 4) ^ 2 + 700 ^ 2 ≤ ‖z + k‖ ^ 2 := by
    rw [hden]
    have hx : (k : ℝ) + 1 / 4 ≤ z.re + k := by linarith
    have hx2 : ((k : ℝ) + 1 / 4) ^ 2 ≤ (z.re + k) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hx
    have hy2 : (700 : ℝ) ^ 2 ≤ z.im ^ 2 := by
      have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 700) (by linarith : 0 ≤ z.im)
      exact this.mpr hy
    linarith
  have hden_pos : 0 < ‖z + k‖ ^ 2 := by
    have : (0 : ℝ) < ((k : ℝ) + 1 / 4) ^ 2 + 700 ^ 2 := by positivity
    linarith
  have hh2 : h ^ 2 ≤ (3 / 8) ^ 2 := by
    have := sq_le_sq₀ hh0 (by norm_num : (0 : ℝ) ≤ 3 / 8)
    exact this.mpr hh
  have hu_le : ‖u‖ ≤ (h ^ 2) / 700 ^ 2 := by
    rw [hnorm]
    have h700 : 700 ^ 2 ≤ ‖z + k‖ ^ 2 := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) + 1 / 4 := by positivity
      have h2 : 0 ≤ ((k : ℝ) + 1 / 4) ^ 2 := sq_nonneg _
      linarith
    have hpos : (0 : ℝ) < 700 ^ 2 := by norm_num
    exact div_le_div_of_nonneg_left (sq_nonneg h) hpos h700
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    refine hu_le.trans ?_
    have hle : (3 / 8 : ℝ) ^ 2 / 700 ^ 2 ≤ 1 / 2 := by norm_num
    have hdiv : h ^ 2 / 700 ^ 2 ≤ (3 / 8 : ℝ) ^ 2 / 700 ^ 2 :=
      div_le_div_of_nonneg_right hh2 (by norm_num)
    exact hdiv.trans hle
  refine ⟨hu_half, ?_⟩
  have hlog := Complex.norm_log_one_add_half_le_self (z := -u) (by simpa only [norm_neg] using hu_half)
  rw [norm_neg] at hlog
  have hlog' : ‖Complex.log (1 - u)‖ ≤ (3 / 2 : ℝ) * ‖u‖ := by
    simpa only [sub_eq_add_neg] using hlog
  exact (Complex.abs_im_le_norm _).trans hlog'

lemma reflection_sum_bound (z : ℂ) (h : ℝ) (hzr : 1 / 4 ≤ z.re) (hzim : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) (n : ℕ) :
    |(∑ k ∈ Finset.range (n + 1),
      -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤ 1 / 1000 := by
  set y : ℝ := z.im with hydef
  have hy : 700 ≤ y := hzim
  have hypos : 0 < y := by linarith
  have hterm (k : ℕ) :
      |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
        (3 / 2 : ℝ) * (h ^ 2 / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := by
    have hb := log_im_term_bound z h hzr hzim hh0 hh k
    have hnorm : ‖(h : ℂ) ^ 2 / (z + k) ^ 2‖ =
        h ^ 2 / ‖z + k‖ ^ 2 := by
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hden : ‖z + k‖ ^ 2 = (z.re + k) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    rw [hnorm, hden] at hb
    have hden_ge : ((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 ≤ (z.re + k) ^ 2 + z.im ^ 2 := by
      have hx : (k : ℝ) + 1 / 4 ≤ z.re + k := by linarith
      have hx2 : ((k : ℝ) + 1 / 4) ^ 2 ≤ (z.re + k) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by linarith)).mpr hx
      have hyy : y = z.im := rfl
      rw [hyy]; linarith
    have hdpos : 0 < ((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 := by positivity
    have hfrac : h ^ 2 / ((z.re + k) ^ 2 + z.im ^ 2) ≤
        h ^ 2 / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg h) hdpos hden_ge
    rw [Complex.neg_im, abs_neg]
    exact hb.2.trans (mul_le_mul_of_nonneg_left hfrac (by norm_num))
  have hsum_abs : |(∑ k ∈ Finset.range (n + 1),
      -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      ∑ k ∈ Finset.range (n + 1),
        |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| := by
    rw [← Complex.imCLM_apply, map_sum]
    exact Finset.abs_sum_le_sum_abs _ _
  refine hsum_abs.trans ?_
  have hsum_term : ∑ k ∈ Finset.range (n + 1),
      |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      (3 / 2 : ℝ) * h ^ 2 *
        (1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
    rw [Finset.sum_range_succ']
    have h0 : |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + 0) ^ 2)).im| ≤
        (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) := by
      have ht := hterm 0
      have hfrac0 : h ^ 2 / ((((0 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2) ≤ h ^ 2 / y ^ 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg h) (by positivity : (0 : ℝ) < y ^ 2)
        have hq : 0 ≤ (((0 : ℕ) : ℝ) + 1 / 4) ^ 2 := sq_nonneg _
        linarith
      have hle := ht.trans (mul_le_mul_of_nonneg_left hfrac0 (by norm_num : (0 : ℝ) ≤ 3 / 2))
      have heq : (3 / 2 : ℝ) * (h ^ 2 / y ^ 2) = (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) := by
        field_simp [hypos.ne']
      linarith
    have htail : ∑ i ∈ Finset.range n,
        |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + (i + 1 : ℕ)) ^ 2)).im| ≤
        (3 / 2 : ℝ) * h ^ 2 *
          ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have ht := hterm (i + 1)
      have hle : h ^ 2 / ((((i + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2) ≤
          h ^ 2 / (((i : ℝ) + 1) ^ 2 + y ^ 2) := by
        apply div_le_div_of_nonneg_left (sq_nonneg h) (by positivity)
        have hcast : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
        nlinarith
      have hle' := ht.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3 / 2))
      calc |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + (i + 1 : ℕ)) ^ 2)).im|
          ≤ (3 / 2 : ℝ) * (h ^ 2 / ((((i + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := ht
        _ ≤ (3 / 2 : ℝ) * (h ^ 2 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3 / 2)
        _ = (3 / 2 : ℝ) * h ^ 2 * (1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
              field_simp
    have hle := add_le_add htail h0
    have hR : (3 / 2 : ℝ) * h ^ 2 *
          (∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) +
        (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) =
        (3 / 2 : ℝ) * h ^ 2 *
          (1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
      rw [mul_add, add_comm]
    rw [hR] at hle
    simpa only [Nat.cast_zero, add_zero] using hle
  refine hsum_term.trans ?_
  have hanti : AntitoneOn (fun t : ℝ => 1 / (t ^ 2 + y ^ 2)) (Icc (0 : ℝ) (0 + (n : ℝ))) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha.1
    have hb0 : 0 ≤ b := hb.1
    have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hd1 : 0 < a ^ 2 + y ^ 2 := by positivity
    have hd2 : 0 < b ^ 2 + y ^ 2 := by positivity
    have hd12 : a ^ 2 + y ^ 2 ≤ b ^ 2 + y ^ 2 := by linarith
    exact one_div_le_one_div_of_le hd1 hd12
  have hsum_int : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤
      ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) := by
    have h := hanti.sum_le_integral (x₀ := 0) (a := n)
    simpa [zero_add, one_div] using h
  have hint_val : ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) ≤ Real.pi / (2 * y) := by
    have h1 : ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) =
        ∫ x in (0 : ℝ)..(n : ℝ), (y ^ 2 + x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x _
      change 1 / (x ^ 2 + y ^ 2) = (y ^ 2 + x ^ 2)⁻¹
      rw [inv_eq_one_div]
      congr 1
      ring
    rw [h1, integral_inv_sq_add_sq hypos.ne']
    have hval : ((0 : ℝ) / y) = 0 := by simp
    rw [hval, Real.arctan_zero, sub_zero]
    have harctan : Real.arctan ((n : ℝ) / y) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hle2 : y⁻¹ * Real.arctan ((n : ℝ) / y) ≤ y⁻¹ * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left harctan (inv_nonneg.mpr hypos.le)
    refine hle2.trans ?_
    rw [show y⁻¹ * (Real.pi / 2) = Real.pi / (2 * y) by field_simp [hypos.ne']]
  have hsum_le : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤ Real.pi / (2 * y) :=
    hsum_int.trans hint_val
  have hh2 : h ^ 2 ≤ (3 / 8) ^ 2 := by
    have := sq_le_sq₀ hh0 (by norm_num : (0 : ℝ) ≤ 3 / 8)
    exact this.mpr hh
  have hmain : (3 / 2 : ℝ) * h ^ 2 *
      (1 / y ^ 2 + Real.pi / (2 * y)) ≤ 1 / 1000 := by
    have hy2 : (700 : ℝ) ^ 2 ≤ y ^ 2 := by
      have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 700) (by linarith : 0 ≤ y)
      exact this.mpr hy
    have h1 : 1 / y ^ 2 ≤ 1 / 700 ^ 2 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 700 ^ 2) hy2
    have h2 : Real.pi / (2 * y) ≤ Real.pi / (2 * 700) := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hcomb : 1 / y ^ 2 + Real.pi / (2 * y) ≤ 1 / 700 ^ 2 + 3.1416 / (2 * 700) := by
      have h3 : Real.pi / (2 * 700) ≤ 3.1416 / (2 * 700) := by
        have hden : (0 : ℝ) < 2 * 700 := by norm_num
        rw [div_le_div_iff₀ hden hden]
        nlinarith [Real.pi_lt_d4]
      linarith
    have hmul : (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2 + Real.pi / (2 * y)) ≤
        (3 / 2 : ℝ) * ((3 / 8) ^ 2) * (1 / 700 ^ 2 + 3.1416 / (2 * 700)) := by
      gcongr
    have hnum : (3 / 2 : ℝ) * ((3 / 8) ^ 2) * (1 / 700 ^ 2 + 3.1416 / (2 * 700)) ≤ 1 / 1000 := by
      norm_num
    exact hmul.trans hnum
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤
      1 / y ^ 2 + Real.pi / (2 * y) by linarith [hsum_le])
    (show (0 : ℝ) ≤ (3 / 2) * h ^ 2 by positivity)
  exact hmul.trans hmain

theorem Gamma_reflection_phase_bound_sharp (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    ∃ θ : ℝ, |θ| ≤ 1 / 1000 ∧
      Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 =
        (‖Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2‖ : ℂ) *
          Complex.exp ((θ : ℂ) * I) := by
  have hz : z.im ≠ 0 := by linarith
  let P : ℕ → ℂ := fun n => ∏ k ∈ Finset.range (n + 1),
    (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1),
    -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)
  let θn : ℕ → ℝ := fun n => (S n).im
  have hθn : ∀ n, θn n ∈ Icc (-(1 / 1000)) (1 / 1000) :=
    fun n => abs_le.mp (reflection_sum_bound z h hc hy hh0 hh n)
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
  have hP := (Gamma_reflected_ratio_tendsto z h hz).comp hφ.tendsto_atTop
  have hnorm := (Complex.continuous_ofReal.tendsto _).comp hP.norm
  have hphase := ((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const I
  have hphaseExp := (Complex.continuous_exp.tendsto _).comp hphase
  have hpolarLim := hnorm.mul hphaseExp
  have heq := tendsto_nhds_unique hP (hpolarLim.congr'
    (Eventually.of_forall (fun n => (hpolar (φ n)).symm)))
  exact ⟨θ, abs_le.mpr hθ, heq⟩

theorem Gamma_reflection_arg_bound_sharp (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    |Complex.arg (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)| ≤
      1 / 1000 := by
  obtain ⟨θ, hθ, heq⟩ := Gamma_reflection_phase_bound_sharp z h hc hy hh0 hh
  have hz : z.im ≠ 0 := by linarith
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

theorem Gamma_reflection_slitPlane_sharp (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  have hz : z.im ≠ 0 := by linarith
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  refine ⟨?_, ?_⟩
  · intro he
    have hb := Gamma_reflection_arg_bound_sharp z h hc hy hh0 hh
    rw [he, abs_of_pos Real.pi_pos] at hb
    linarith [Real.pi_gt_three]
  · have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
    have hΓm : Complex.Gamma (z - h) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-h)
    exact div_ne_zero (mul_ne_zero (hΓ h) hΓm) (pow_ne_zero _ hΓ0)

theorem Gamma_reflection_integral_bound_sharp (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im) (h0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    |(∫ t in (0 : ℝ)..h, Complex.digamma (z + t) - Complex.digamma (z - t)).im| ≤
      1 / 1000 := by
  have hz : z.im ≠ 0 := by linarith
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
    Gamma_reflection_slitPlane_sharp z t hc hy ht.1 (ht.2.trans hh)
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
  exact Gamma_reflection_arg_bound_sharp z h hc hy h0 hh

theorem Gamma_reflection_parameter_bound_sharp
    (T δ : ℝ) (hT : 1400 ≤ T) (hδ : 0 ≤ δ) (hδmax : δ ≤ 3 / 4) :
    |(∫ t in (0 : ℝ)..(δ / 2),
      Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
      Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im| ≤
      1 / 1000 := by
  have hzre : (1 / 4 : ℝ) ≤ (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I).re := by simp
  have hzim : (700 : ℝ) ≤ (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I).im := by
    simp; linarith
  exact Gamma_reflection_integral_bound_sharp
    (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) (δ / 2) hzre hzim (by positivity)
    (by linarith)

end GammaSharp

end LeanLab.RamareSaouter2003.HelpersBacklund_r8m4

/-! Private helper module for Decomp359g: argument principle and count identity. -/

namespace LeanLab.RamareSaouter2003.HelpersArg359g
open Complex Set Filter Topology MeasureTheory Real
open scoped Topology ComplexConjugate

private theorem eta_cpow_neg_sub_le_r8m4 {s : ℂ} {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s.re) :
    ‖((x + 1 : ℝ) : ℂ) ^ (-s) - ((x : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have hx0 : 0 < x := by linarith
  have hd : ∀ y ∈ Icc x (x + 1), HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
      (-s * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc x (x + 1)) y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hslit : ((y : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy0
    exact ((Complex.hasStrictDerivAt_cpow_const (c := -s) hslit).hasDerivAt.comp_ofReal
      ).hasDerivWithinAt
  have hb : ∀ y ∈ Ico x (x + 1), ‖-s * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hx0 hy.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (x + 1)
    ⟨by linarith, le_rfl⟩
  simpa using this

/-- The k-th term of the alternating series, as `(2k+1)^(-s) - (2k+2)^(-s)` in the shape
`f (2k) - f (2k+1)` with `f n = (n+1)^(-s)`. -/
lemma term_eq_r8m4 (s : ℂ) (k : ℕ) :
    (((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) =
      -((((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) : ℝ) : ℂ) ^ (-s)) := by
  push_cast
  ring_nf

/-- Bound on the k-th term, summable in k for Re s above 0. -/
theorem eta_term_norm_le_r8m4 {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖(((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  rw [term_eq_r8m4, norm_neg]
  have h1 : (1 : ℝ) ≤ 2 * k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
  refine (eta_cpow_neg_sub_le_r8m4 h1 hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  have := k.cast_nonneg (α := ℝ); linarith

lemma summable_shift_rpow_r8m4 {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa using h

/-- The alternating series is differentiable on the half plane Re s above 0. -/
theorem eta_diffOn_r8m4 :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)))
      {s | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set δ := s.re / 2 with hδ
  set R := ‖s‖ + 1 with hR
  let U : Set ℂ := {w | δ < w.re} ∩ {w | ‖w‖ < R}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨show δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_shift_rpow_r8m4 (p := -δ - 1) (by linarith)).mul_left R) ?_ hU ?_
    · intro k w _
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
    · intro k w hw
      have hw1 : δ < w.re := hw.1
      have hw2 : ‖w‖ < R := hw.2
      refine (eta_term_norm_le_r8m4 (by linarith) k).trans ?_
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
      have hpow : ((k : ℝ) + 1) ^ (-w.re - 1) ≤ ((k : ℝ) + 1) ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      exact mul_le_mul hw2.le hpow (by positivity) (by linarith [norm_nonneg s])
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- For Re s above 1 the alternating series is (1 - 2 * 2^(-s)) zeta of s. -/
theorem eta_eq_one_lt_r8m4 {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) =
      (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-s) with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hf]; dsimp only; rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hsum : Summable f := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact summable_shift_rpow_r8m4 (by linarith)
  have he : Summable (fun k => f (2 * k)) :=
    hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hz : riemannZeta s = ∑' n, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1; ext n
    rw [hf]; dsimp only; rw [cpow_neg, one_div]
  have hodd : (∑' k, f (2 * k + 1)) = (2 : ℂ) ^ (-s) * ∑' n, f n := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [hf]; dsimp only
    have h2 : ((((2 * k + 1 : ℕ) : ℂ)) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    push_cast
    ring_nf
  have hsplit := tsum_even_add_odd he ho
  have hterm : (∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) =
      (∑' k, f (2 * k)) - ∑' k, f (2 * k + 1) := by
    rw [← he.tsum_sub ho]
  rw [hterm, hz]
  have : (∑' k, f (2 * k)) = (∑' n, f n) - ∑' k, f (2 * k + 1) := by
    rw [← hsplit]; ring
  rw [this, hodd]
  ring

/-- The domain Re s above 0 minus the ray from 1 to the right. -/
lemma starConvex_dom_r8m4 :
    StarConvex ℝ (1 / 2 : ℂ) ({s : ℂ | 0 < s.re} \ {s : ℂ | 1 ≤ s.re ∧ s.im = 0}) := by
  intro y hy a b ha hb hab
  obtain ⟨hy1, hy2⟩ := hy
  have hy1' : 0 < y.re := hy1
  simp only [Set.mem_ofPred_eq, not_and] at hy2
  refine ⟨?_, ?_⟩
  · show 0 < (a • (1 / 2 : ℂ) + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    norm_num
    rcases eq_or_lt_of_le hb with h | h
    · rw [← h]; simp; linarith
    · nlinarith
  · simp only [Set.mem_ofPred_eq, not_and]
    intro h1 h2
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.add_re,
      Complex.re_ofReal_mul] at h1 h2
    norm_num at h1 h2
    rcases eq_or_lt_of_le hb with h | h
    · rw [← h] at h1; simp at h1; linarith
    · have hyim : y.im = 0 := by
        rcases h2 with h' | h'
        · linarith
        · exact h'
      by_cases hr : 1 ≤ y.re
      · exact absurd hyim (hy2 hr)
      · push Not at hr
        nlinarith

/-- Zeta has no zero at a real point of the open interval from 0 to 1. PROVED, no input. -/
theorem zeta_ne_zero_real_r8m4 {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  set D : Set ℂ := {s : ℂ | 0 < s.re} \ {s : ℂ | 1 ≤ s.re ∧ s.im = 0} with hD
  have hDo : IsOpen D := by
    refine (isOpen_lt continuous_const Complex.continuous_re).sdiff ?_
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hDc : IsPreconnected D :=
    (starConvex_dom_r8m4.isPathConnected (by simp; norm_num)).isConnected.isPreconnected
  have h1D : ∀ s ∈ D, s ≠ 1 := by
    intro s hs h; apply hs.2; rw [h]; simp
  have hG : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) D := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hDo
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · apply DifferentiableAt.sub (differentiableAt_const _)
      exact (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)).const_mul _
    · exact differentiableAt_riemannZeta (h1D s hs)
  have hE : AnalyticOnNhd ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) D :=
    (eta_diffOn_r8m4.mono sdiff_subset).analyticOnNhd hDo
  have hz0 : (2 + I : ℂ) ∈ D := by
    refine ⟨by simp, ?_⟩
    simp
  have heq : EqOn (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)))
      (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) D := by
    refine hE.eqOn_of_preconnected_of_eventuallyEq hG hDc hz0 ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 + I : ℂ).re by simp)] with z hz
    exact eta_eq_one_lt_r8m4 hz
  have hσD : (σ : ℂ) ∈ D := by
    refine ⟨by simpa using h0, ?_⟩
    simp only [Set.mem_ofPred_eq, ofReal_re, not_and]
    intro h; linarith
  intro hz
  have hval := heq hσD
  simp only [hz, mul_zero] at hval
  -- every term is a positive real
  have hterm : ∀ k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-(σ : ℂ)) -
      (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-(σ : ℂ)) =
      (((2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro k
    have ha : (((2 * k : ℕ) : ℂ) + 1) = (((2 * k + 1 : ℝ)) : ℂ) := by push_cast; ring
    have hb : (((2 * k + 1 : ℕ) : ℂ) + 1) = (((2 * k + 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [ha, hb, ← ofReal_neg, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity)]
    push_cast
    ring
  have hpos : ∀ k : ℕ, 0 < (2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ) := by
    intro k
    have : (2 * k + 2 : ℝ) ^ (-σ) < (2 * k + 1 : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    linarith
  have hsr : Summable (fun k : ℕ => (2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ)) := by
    refine Summable.of_nonneg_of_le (fun k => (hpos k).le) (fun k => ?_)
      ((summable_shift_rpow_r8m4 (p := -σ - 1) (by linarith)).mul_left ‖(σ : ℂ)‖)
    have h := eta_term_norm_le_r8m4 (s := (σ : ℂ)) (by simpa using h0) k
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)] at h
    simpa using h
  simp_rw [hterm] at hval
  rw [← ofReal_tsum] at hval
  have := hsr.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
  have h0' := ofReal_eq_zero.mp hval
  linarith

private theorem ord_logDeriv_zero_r8m4 {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (htop : analyticOrderAt f u ≠ ⊤) (h : f u = 0) :
    meromorphicOrderAt (logDeriv f) u = -1 := by
  have hm : analyticOrderAt f u = ((analyticOrderNatAt f u : ℕ) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt htop).symm
  have hpos : analyticOrderNatAt f u ≠ 0 := by
    intro hc
    exact (hf.analyticOrderAt_ne_zero.mpr h) (by rw [hm, hc]; simp)
  have h1 : meromorphicOrderAt f u ≠ 0 := by
    rw [hf.meromorphicOrderAt_eq, hm]
    simp only [ENat.map_natCast]
    intro hc
    exact hpos (by exact_mod_cast hc)
  have h2 : meromorphicOrderAt f u ≠ ⊤ := by
    rw [hf.meromorphicOrderAt_eq, hm]; simp
  exact meromorphicOrderAt_logDeriv_eq_neg_one hf.meromorphicAt h1 h2

/-- Away from the zeros of an analytic function the logarithmic derivative is analytic
(hence has nonnegative order). -/
private theorem ord_logDeriv_nonneg_r8m4 {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u) (h : f u ≠ 0) :
    0 ≤ meromorphicOrderAt (logDeriv f) u := by
  have haz : analyticOrderAt f u = 0 := hf.analyticOrderAt_eq_zero.mpr h
  refine meromorphicOrderAt_logDeriv_nonneg hf.meromorphicAt ?_
  rw [hf.meromorphicOrderAt_eq, haz]; simp

/-- The residue of `f'/f` at a point of analyticity of `f` is the multiplicity. -/
private theorem residue_logDeriv_eq_r8m4 {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (htop : analyticOrderAt f u ≠ ⊤) :
    residue (logDeriv f) u = (analyticOrderNatAt f u : ℂ) := by
  refine residue_eq_of_tendsto ?_
  have h := LeanLab.PNTPort.ZetaZeros.tendsto_mul_logDeriv hf (Nat.cast_analyticOrderNatAt htop).symm
  simpa [logDeriv] using h

/-- **Argument principle on a rectangle, residue form.** -/
theorem rect_logDeriv_eq_sum_mult_r8m4 {f : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hf : ∀ u ∈ Complex.Rectangle z w, AnalyticAt ℂ f u)
    (hntop : ∀ u ∈ Complex.Rectangle z w, analyticOrderAt f u ≠ ⊤)
    (hb : ∀ u ∈ RectangleBorder z w, f u ≠ 0)
    (hfin : (Complex.Rectangle z w ∩ {u | f u = 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w
      = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt f ρ : ℂ) := by
  classical
  have hbz : RectangleBorder z w ⊆ Complex.Rectangle z w := rectangleBorder_subset_rectangle z w
  have hzeros : (Complex.Rectangle z w ∩ {u | meromorphicOrderAt (logDeriv f) u < 0})
      = (Complex.Rectangle z w ∩ {u | f u = 0}) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huR, hlt⟩
      refine ⟨huR, ?_⟩
      by_contra hne
      exact absurd hlt (not_lt.mpr (ord_logDeriv_nonneg_r8m4 (hf u huR) hne))
    · rintro ⟨huR, h0⟩
      refine ⟨huR, ?_⟩
      rw [ord_logDeriv_zero_r8m4 (hf u huR) (hntop u huR) h0]
      decide
  have hmero : MeromorphicOn (logDeriv f) (Complex.Rectangle z w) :=
    fun u hu => (hf u hu).meromorphicAt.logDeriv
  have hdisj : Disjoint (RectangleBorder z w) {u | meromorphicOrderAt (logDeriv f) u < 0} := by
    rw [Set.disjoint_left]
    intro u hub hlt
    have h0 := ord_logDeriv_nonneg_r8m4 (hf u (hbz hub)) (hb u hub)
    exact absurd hlt (not_lt.mpr h0)
  have hsimple : HasSimplePolesOn (logDeriv f) (Complex.Rectangle z w) := by
    intro u hu
    by_cases h : f u = 0
    · rw [ord_logDeriv_zero_r8m4 (hf u hu) (hntop u hu) h]
      exact le_rfl
    · exact le_trans (by decide) (ord_logDeriv_nonneg_r8m4 (hf u hu) h)
  have hpol : (Complex.Rectangle z w ∩ {u | meromorphicOrderAt (logDeriv f) u < 0}).Finite := by
    rw [hzeros]; exact hfin
  rw [RectangleIntegral'_eq_sumResiduesIn hzw hzw' hmero hdisj hpol hsimple, hzeros,
    sumResiduesIn, tsum_subtype, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hx),
      residue_logDeriv_eq_r8m4 (hf x (hfin.mem_toFinset.mp hx).1) (hntop x (hfin.mem_toFinset.mp hx).1)]
  · intro x hx
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hx (hfin.mem_toFinset.mpr hmem)

/-- With conjugation and reflection, the rectangle integral on the symmetric
rectangle `[-1/4, 5/4] x [0, T]` is twice the imaginary part of the upper right path. -/
theorem rect_im_eq_twice_r8m4 (g : ℂ → ℂ) (T : ℝ)
    (hconj : ∀ s : ℂ, g (conj s) = conj (g s))
    (hreflect : ∀ s : ℂ, g (1 - conj s) = -conj (g s))
    (hleft : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (-1 / 4) (1 / 2))
    (hright : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (1 / 2) (5 / 4)) :
    ((∫ σ in (-1 / 4 : ℝ)..(5 / 4), g (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, g ((5 / 4 : ℝ) + (t : ℂ) * I) * I) -
        (∫ σ in (-1 / 4 : ℝ)..(5 / 4), g ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, g ((-1 / 4 : ℝ) + (t : ℂ) * I) * I).im =
      2 * ((∫ t in (0 : ℝ)..T, g ((5 / 4 : ℝ) + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4), g ((σ : ℂ) + (T : ℂ) * I)).im := by
  have hBottom : (∫ σ in (-1 / 4 : ℝ)..(5 / 4), g (σ : ℂ)).im = 0 := by
    have heq : (∫ σ in (-1 / 4 : ℝ)..(5 / 4), g (σ : ℂ)) =
        conj (∫ σ in (-1 / 4 : ℝ)..(5 / 4), g (σ : ℂ)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      apply intervalIntegral.integral_congr
      intro σ _
      beta_reduce
      rw [← hconj, conj_ofReal]
    have him := congrArg Complex.im heq
    rw [conj_im] at him
    linarith
  have hLeft : (∫ t in (0 : ℝ)..T, g ((-1 / 4 : ℝ) + (t : ℂ) * I) * I) =
      conj (∫ t in (0 : ℝ)..T, g ((5 / 4 : ℝ) + (t : ℂ) * I) * I) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro t _
    have hc : conj (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) = ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hp : ((-1 / 4 : ℝ) + (t : ℂ) * I) = 1 - conj (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) := by
      rw [hc]; push_cast; ring
    beta_reduce
    rw [hp, hreflect, map_mul, conj_I]
    ring
  have hHalf : (∫ σ in (-1 / 4 : ℝ)..(1 / 2), g ((σ : ℂ) + (T : ℂ) * I)) =
      -conj (∫ σ in (1 / 2 : ℝ)..(5 / 4), g ((σ : ℂ) + (T : ℂ) * I)) := by
    calc
      _ = ∫ σ in (-1 / 4 : ℝ)..(1 / 2), -conj (g (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)) := by
        apply intervalIntegral.integral_congr
        intro σ _
        have hp : (σ : ℂ) + (T : ℂ) * I =
            1 - conj (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) := by
          apply Complex.ext <;> simp
        beta_reduce
        rw [hp, hreflect]
      _ = _ := by
        rw [intervalIntegral.integral_neg, intervalIntegral.intervalIntegral_conj,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => g ((x : ℂ) + (T : ℂ) * I)) 1]
        norm_num
  have hTop : (∫ σ in (-1 / 4 : ℝ)..(5 / 4), g ((σ : ℂ) + (T : ℂ) * I)).im =
      2 * (∫ σ in (1 / 2 : ℝ)..(5 / 4), g ((σ : ℂ) + (T : ℂ) * I)).im := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hHalf,
      Complex.add_im, Complex.neg_im, Complex.conj_im]
    ring
  rw [Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.sub_im, hBottom, hLeft,
    Complex.conj_im, hTop]
  ring

end LeanLab.RamareSaouter2003.HelpersArg359g

/-! Private helper module for Decomp359g: the xi argument principle count identity. -/

namespace LeanLab.RamareSaouter2003.HelpersCount359g
open Complex Set Filter Topology MeasureTheory Real
open scoped Topology ComplexConjugate

open LeanLab.RamareSaouter2003.HelpersArg359g
open LeanLab.RamareSaouter2003.L1Zeta LeanLab.RamareSaouter2003.L3Zeta
open LeanLab.PNTPort.ExplicitPsi1

/-- The upper right xi path count identity on the symmetric rectangle
`[-1/4, 5/4] x [0, T]`, for heights `T >= 1400` off zero ordinates. -/
theorem xi_rightPath_count_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ((∫ t in (0 : ℝ)..T,
        logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)
          ((5 / 4 : ℝ) + (t : ℂ) * I) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4),
        logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)
          ((σ : ℂ) + (T : ℂ) * I)).im =
      Real.pi * L1Zeta.NZr T := by
  classical
  let xi : ℂ → ℂ := fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
  change ((∫ t in (0 : ℝ)..T, logDeriv xi ((5 / 4 : ℝ) + (t : ℂ) * I) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv xi ((σ : ℂ) + (T : ℂ) * I)).im =
    Real.pi * L1Zeta.NZr T
  have hT0 : 0 < T := by linarith
  -- basic xi facts
  have xi_analytic : ∀ s : ℂ, AnalyticAt ℂ xi s := by
    intro s
    have : AnalyticAt ℂ completedRiemannZeta₀ s := (differentiable_completedZeta₀.analyticAt s)
    dsimp only [xi]
    fun_prop
  have xi_eq_inline : ∀ {s : ℂ}, -2 < s.re → s ≠ 0 → s ≠ 1 →
      xi s = (s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s) := by
    intro s hre h0 h1
    have hΓ : Complex.Gamma (s / 2) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun n hn => ?_
      cases n with
      | zero =>
        have hh : s / 2 = 0 := by simpa using hn
        exact h0 ((div_eq_zero_iff.mp hh).resolve_right (by norm_num))
      | succ n =>
        have hh := congrArg Complex.re hn
        simp only [div_ofNat_re, neg_re, add_re, natCast_re, Nat.cast_succ, one_re] at hh
        have hn0 := Nat.cast_nonneg (α := ℝ) n
        linarith
    have hπ : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    dsimp only [xi]
    rw [riemannZeta_eq_completedRiemannZeta₀ h0]
    have h' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
    field_simp
    ring
  have xi_reflection : ∀ s : ℂ, xi (1 - s) = xi s := by
    intro s
    dsimp only [xi]
    rw [completedRiemannZeta₀_one_sub]
    ring
  have xi_conj : ∀ s : ℂ, xi (conj s) = conj (xi s) := by
    intro s
    have h₀ (z : ℂ) : completedRiemannZeta₀ z =
        completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
      rw [completedRiemannZeta_eq]
      ring
    dsimp only [xi]
    simp only [h₀, completedRiemannZeta_conj, map_add, map_mul, map_sub, map_div₀, map_one,
      map_ofNat]
  have xi_zero_iff : ∀ s : ℂ, xi s = 0 ↔
      riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
    intro s
    have nonzeroRight (w : ℂ) (hw : 1 ≤ w.re) : xi w ≠ 0 := by
      by_cases h1 : w = 1
      · subst w
        dsimp only [xi]; norm_num
      have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
      rw [xi_eq_inline (by linarith) hw0 h1]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hw0 (sub_ne_zero.mpr h1)) (by norm_num))
          (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
          (Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.div_ofNat_re]; linarith)))
        (riemannZeta_ne_zero_of_one_le_re hw)
    by_cases hs0 : 0 < s.re
    · by_cases hs1 : s.re < 1
      · have h0 : s ≠ 0 := by intro h; simp [h] at hs0
        have h1 : s ≠ 1 := by intro h; simp [h] at hs1
        rw [xi_eq_inline (by linarith) h0 h1]
        have hfac : s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
            (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
            (Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.div_ofNat_re]; linarith))
        simp [hfac, hs0, hs1]
      · simp [hs1, nonzeroRight s (le_of_not_gt hs1)]
    · have hs' : 1 ≤ (1 - s).re := by simp; linarith
      have hh : xi s ≠ 0 := by rw [← xi_reflection]; exact nonzeroRight (1 - s) hs'
      simp [hs0, hh]
  have xi_order_eq : ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
      analyticOrderNatAt xi s = analyticOrderNatAt riemannZeta s := by
    intro s hs0 hs1
    let A (w : ℂ) := w * (w - 1) / 2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)
    have h0 : s ≠ 0 := by intro h; simp [h] at hs0
    have h1 : s ≠ 1 := by intro h; simp [h] at hs1
    have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hga : AnalyticAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s := by
      have hdiff : DifferentiableOn ℂ Complex.Gamma {w | 0 < w.re} := by
        intro w hw
        apply (differentiableAt_Gamma w _).differentiableWithinAt
        intro n hn
        have hwr := congrArg Complex.re hn
        simp only [neg_re, natCast_re] at hwr
        have hn0 := Nat.cast_nonneg (α := ℝ) n
        change 0 < w.re at hw
        linarith
      have hmem : s / 2 ∈ {w : ℂ | 0 < w.re} := by
        show 0 < (s / 2).re
        rw [show (s / 2).re = s.re / 2 by simp]
        linarith
      have hcomp : AnalyticAt ℂ (fun w : ℂ => w / 2) s :=
        analyticAt_id.div analyticAt_const (by norm_num)
      exact (hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re) (s / 2) hmem).comp
        (f := fun w : ℂ => w / 2) hcomp
    have hpow : AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
      have hpow' : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
          fun w => Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) := by
        funext w
        rw [cpow_def_of_ne_zero hpio]
      rw [hpow']
      fun_prop
    have hA : AnalyticAt ℂ A s := by dsimp [A]; fun_prop
    have hA0 : A s ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
        (cpow_ne_zero_iff.mpr (Or.inl hpio)))
        (Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.div_ofNat_re]; linarith))
    have heq : xi =ᶠ[𝓝 s] A * riemannZeta := by
      have hh : ∀ᶠ w : ℂ in 𝓝 s, -2 < w.re :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (show -2 < s.re by linarith)
      filter_upwards [hh, eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw hw0 hw1
      exact xi_eq_inline hw hw0 hw1
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul hA (analyticOn_riemannZeta s h1),
      hA.analyticOrderAt_eq_zero.mpr hA0, zero_add]
  have xi_logDeriv_conj : ∀ s : ℂ, logDeriv xi (conj s) = conj (logDeriv xi s) := by
    intro s
    have he : xi = conj ∘ xi ∘ conj := by
      funext z
      simp [Function.comp_def, xi_conj]
    have hd : deriv xi (conj s) = conj (deriv xi s) := by
      have h := congrFun (deriv_conj_conj (f := xi)) s
      rw [← he] at h
      simp only [Function.comp_apply] at h
      rw [h, conj_conj]
    rw [logDeriv_apply, logDeriv_apply, xi_conj s, hd]
    exact (map_div₀ (starRingEnd ℂ) (deriv xi s) (xi s)).symm
  have xi_logDeriv_reflect : ∀ s : ℂ,
      logDeriv xi (1 - conj s) = -conj (logDeriv xi s) := by
    intro s
    have hs : ∀ z : ℂ, logDeriv xi (1 - z) = -logDeriv xi z := by
      intro z
      have heq : (fun w => xi (1 - w)) = xi := funext xi_reflection
      have hd := congrArg (fun f : ℂ → ℂ => deriv f z) heq
      change deriv (fun w => xi (1 - w)) z = deriv xi z at hd
      rw [deriv_comp_const_sub] at hd
      rw [logDeriv_apply, logDeriv_apply, xi_reflection, ← hd]
      ring
    rw [hs, xi_logDeriv_conj]
  -- analytic order positivity for zeta zeros
  have horder_pos : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re < 1 → 1 ≤ analyticOrderNatAt riemannZeta ρ := by
    intro ρ hz hre1
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hre1; norm_num at hre1
    have hA : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
    have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      refine hA.analyticOrderAt_ne_top_of_isPreconnected
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
        (by simp : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) (by simpa using hρ1) ?_
      rw [(analyticOn_riemannZeta (2 : ℂ) (by simp)).analyticOrderAt_eq_zero.mpr
        (by rw [riemannZeta_two]; norm_num)]
      exact ENat.zero_ne_top
    have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 :=
      (analyticOn_riemannZeta ρ (by simpa using hρ1)).analyticOrderAt_ne_zero.mpr hz
    have hcast : analyticOrderAt riemannZeta ρ =
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt hntop).symm
    have hn0 : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
      intro h0
      exact hne0 (by rw [hcast, h0]; simp)
    exact Nat.one_le_iff_ne_zero.mpr hn0
  let z : ℂ := ⟨-1 / 4, 0⟩
  let w : ℂ := ⟨5 / 4, T⟩
  have hzre : z.re = -1 / 4 := rfl
  have hzim : z.im = 0 := rfl
  have hwre : w.re = 5 / 4 := rfl
  have hwim : w.im = T := rfl
  have hzw : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have hzw' : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hmemR : ∀ s : ℂ, s ∈ Complex.Rectangle z w ↔
      (-1 / 4 ≤ s.re ∧ s.re ≤ 5 / 4) ∧ (0 ≤ s.im ∧ s.im ≤ T) := by
    intro s
    simp only [Complex.Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4),
      uIcc_of_le (by linarith : (0 : ℝ) ≤ T), Set.mem_Icc]
  have hfinite : (Complex.Rectangle z w ∩ {s | xi s = 0}).Finite := by
    have hbig := (LeanLab.PNTPort.ExplicitPsi1.zeros_rect_finite (5 / 4) T)
    refine hbig.subset ?_
    intro s hs
    obtain ⟨hrect, hxizero⟩ := hs
    have hstrip := (xi_zero_iff s).mp hxizero
    have hb := (hmemR s).mp hrect
    have hre : -1 / 2 ≤ s.re ∧ s.re ≤ 5 / 4 := ⟨by linarith [hstrip.2.1], hb.1.2⟩
    have him : -T ≤ s.im ∧ s.im ≤ T := ⟨by linarith [hb.2.1], hb.2.2⟩
    refine ⟨?_, hstrip.1⟩
    simp only [Complex.Rectangle, Complex.mem_reProdIm,
      uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 5 / 4),
      uIcc_of_le (by linarith : (-T : ℝ) ≤ T), Set.mem_Icc]
    simpa using ⟨hre, him⟩
  have hntop : ∀ s : ℂ, analyticOrderAt xi s ≠ ⊤ := by
    intro s
    have hA : AnalyticOnNhd ℂ xi Set.univ := fun u _ => xi_analytic u
    have h1 : xi 1 ≠ 0 := by
      dsimp only [xi]; norm_num
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hA isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) ?_
    rw [(xi_analytic 1).analyticOrderAt_eq_zero.mpr h1]
    exact ENat.zero_ne_top
  have hborder : ∀ s ∈ RectangleBorder z w, xi s ≠ 0 := by
    intro s hs hx
    have hstrip := (xi_zero_iff s).mp hx
    simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim, uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4),
      uIcc_of_le (by linarith : (0 : ℝ) ≤ T), Set.mem_Icc] at hs
    rcases hs with ((⟨-, hi⟩ | ⟨hr, -⟩) | ⟨-, hi⟩) | ⟨hr, -⟩
    · have him0 : s.im = 0 := hi
      have hsreal : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him0)
      have := zeta_ne_zero_real_r8m4 hstrip.2.1 hstrip.2.2
      exact this (by rw [← hsreal]; exact hstrip.1)
    · linarith [hstrip.2.1, hr]
    · exact hord s hstrip.1 hstrip.2.1 hstrip.2.2 hi
    · linarith [hstrip.2.2, hr]
  -- identify the zero set with the positive zeros counted by NZr
  let Zimg : Finset ℂ := (L1Zeta.A T).image (fun i : ZI => ((i.1 : Zall) : ℂ))
  have hfin_eq : hfinite.toFinset = Zimg := by
    ext ρ
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_image]
    constructor
    · rintro ⟨hrect, hFzero⟩
      have hstrip := (xi_zero_iff ρ).mp hFzero
      have hb := (hmemR ρ).mp hrect
      have himpos : 0 < ρ.im := by
        by_contra hle
        have him0 : ρ.im = 0 := le_antisymm (le_of_not_gt hle) hb.2.1
        have hreIcc : ρ.re ∈ uIcc z.re w.re := by
          rw [uIcc_of_le hzw]; exact ⟨hb.1.1, hb.1.2⟩
        have hbord : ρ ∈ RectangleBorder z w := by
          simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff]
          exact Or.inl (Or.inl (Or.inl ⟨hreIcc, by simpa [hzim] using him0⟩))
        exact hborder ρ hbord hFzero
      have himlt : ρ.im < T := by
        have hle : ρ.im ≤ T := hb.2.2
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          have hreIcc : ρ.re ∈ uIcc z.re w.re := by
            rw [uIcc_of_le hzw]; exact ⟨hb.1.1, hb.1.2⟩
          have hbord : ρ ∈ RectangleBorder z w := by
            simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff]
            exact Or.inl (Or.inr ⟨hreIcc, by simpa [hwim] using h⟩)
          exact hborder ρ hbord hFzero
      let vρ : Zall := ⟨ρ, by rw [Zall_eq]; exact hstrip⟩
      have hord0 : 0 < analyticOrderNatAt riemannZeta ρ :=
        Nat.lt_of_lt_of_le (by norm_num) (horder_pos ρ hstrip.1 hstrip.2.2)
      have hiA : (⟨vρ, ⟨0, hord0⟩⟩ : ZI) ∈ L1Zeta.A T := by
        rw [L1Zeta.mem_A]
        constructor
        · change 0 < ρ.im; exact himpos
        · change ρ.im ≤ T; exact hb.2.2
      refine ⟨⟨vρ, ⟨0, hord0⟩⟩, hiA, ?_⟩
      rfl
    · rintro ⟨i, hiA, rfl⟩
      have hiA' := (L1Zeta.mem_A).mp hiA
      have hstrip := L3Zeta.mem_strip i.1
      have hre := hstrip.2.1
      have hre1 := hstrip.2.2
      have himpos : 0 < (((i.1 : Zall) : ℂ)).im := hiA'.1
      have himle : (((i.1 : Zall) : ℂ)).im ≤ T := hiA'.2
      have himlt : (((i.1 : Zall) : ℂ)).im < T := by
        rcases lt_or_eq_of_le himle with h | h
        · exact h
        · exfalso
          exact hord _ hstrip.1 hre hre1 h
      refine ⟨(hmemR _).mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      exact (xi_zero_iff _).mpr ⟨hstrip.1, hre, hre1⟩
  have hsum_nat : (L1Zeta.A T).card = ∑ ρ ∈ Zimg, analyticOrderNatAt riemannZeta ρ := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := L1Zeta.A T) (t := Zimg)
      (f := fun i : ZI => ((i.1 : Zall) : ℂ))
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [hcard]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hfib : ((L1Zeta.A T).filter (fun i : ZI => ((i.1 : Zall) : ℂ) = ρ)).card =
        analyticOrderNatAt riemannZeta ρ := by
      classical
      obtain ⟨i0, hi0, hval0⟩ := Finset.mem_image.mp hρ
      have hstrip0 := L3Zeta.mem_strip i0.1
      have him0A := (L1Zeta.mem_A).mp hi0
      have hzt : riemannZeta ρ = 0 := by rw [← hval0]; exact hstrip0.1
      have hre0 : 0 < ρ.re := by rw [← hval0]; exact hstrip0.2.1
      have hre01 : ρ.re < 1 := by rw [← hval0]; exact hstrip0.2.2
      have himpos0 : 0 < ρ.im := by rw [← hval0]; exact him0A.1
      have himT0 : ρ.im ≤ T := by rw [← hval0]; exact him0A.2
      let vρ : Zall := ⟨ρ, by rw [Zall_eq]; exact ⟨hzt, hre0, hre01⟩⟩
      have himg : (Finset.univ.image (fun k : Fin (analyticOrderNatAt riemannZeta ρ) =>
            (⟨vρ, k⟩ : ZI))) =
          (L1Zeta.A T).filter (fun i : ZI => ((i.1 : Zall) : ℂ) = ρ) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨?_, rfl⟩
          rw [L1Zeta.mem_A]
          constructor
          · change 0 < ρ.im; exact himpos0
          · change ρ.im ≤ T; exact himT0
        · rintro ⟨hiA, hiρ⟩
          rcases i with ⟨ρ0, k⟩
          have hρ0 : ρ0 = vρ := by
            apply Subtype.ext
            exact hiρ
          subst hρ0
          exact ⟨k, rfl⟩
      rw [← himg]
      rw [Finset.card_image_of_injective]
      · simp
      · intro k1 k2 h
        cases h
        rfl
    exact hfib
  have hsum_order : ∑ ρ ∈ hfinite.toFinset, (analyticOrderNatAt xi ρ : ℂ) =
      (L1Zeta.NZr T : ℂ) := by
    rw [hfin_eq]
    have hForder : ∀ ρ ∈ Zimg, analyticOrderNatAt xi ρ = analyticOrderNatAt riemannZeta ρ := by
      intro ρ hρ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
      have hstrip := L3Zeta.mem_strip i.1
      exact xi_order_eq hstrip.2.1 hstrip.2.2
    calc ∑ ρ ∈ Zimg, (analyticOrderNatAt xi ρ : ℂ)
        = ∑ ρ ∈ Zimg, (analyticOrderNatAt riemannZeta ρ : ℂ) := by
            apply Finset.sum_congr rfl
            intro ρ hρ
            rw [hForder ρ hρ]
      _ = ((∑ ρ ∈ Zimg, analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) := by
            rw [Nat.cast_sum]
      _ = ((L1Zeta.A T).card : ℂ) := by
            rw [← hsum_nat]
      _ = (L1Zeta.NZr T : ℂ) := by
            simp [L1Zeta.NZr, L1Zeta.NZ]
  -- residue theorem
  have hrect := rect_logDeriv_eq_sum_mult_r8m4 hzw hzw'
    (fun u _ => xi_analytic u) (fun u _ => hntop u) hborder hfinite
  rw [hsum_order] at hrect
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hrect' : RectangleIntegral (logDeriv xi) z w =
      (2 * (Real.pi : ℂ) * I) * (L1Zeta.NZr T : ℂ) := by
    rw [RectangleIntegral', smul_eq_mul, one_div, inv_mul_eq_iff_eq_mul₀ hp] at hrect
    exact hrect
  -- integrability on the top horizontal edges
  have hcont : ContinuousOn (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I))
      (Set.Icc (-1 / 4) (5 / 4)) := by
    intro σ hσ
    let s : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hzre_s : s.re = σ := by simp [s]
    have hzim_s : s.im = T := by simp [s]
    have hs : s ∈ RectangleBorder z w := by
      simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
        hzre, hzim, hwre, hwim, uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4),
        uIcc_of_le (by linarith : (0 : ℝ) ≤ T), Set.mem_Icc]
      refine Or.inl (Or.inr ⟨⟨?_, ?_⟩, ?_⟩)
      · linarith [hσ.1]
      · linarith [hσ.2]
      · simp [hzim_s]
    have ha := xi_analytic s
    have hd : ContinuousAt (logDeriv xi) s :=
      ha.deriv.continuousAt.div ha.continuousAt (hborder s hs)
    exact (hd.comp (f := fun r : ℝ => (r : ℂ) + (T : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hiL : IntervalIntegrable (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I)) volume (-1 / 4) (1 / 2) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have hiR : IntervalIntegrable (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I)) volume (1 / 2) (5 / 4) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  have hfold := rect_im_eq_twice_r8m4 (logDeriv xi) T xi_logDeriv_conj xi_logDeriv_reflect hiL hiR
  have himage := congrArg Complex.im hrect'
  simp only [RectangleIntegral, HIntegral, VIntegral, hzre, hzim, hwre, hwim,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    at himage
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, intervalIntegral.integral_mul_const] at hfold himage ⊢
  norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im,
    show (-1 / 4 : ℝ) = -(1 / 4) by norm_num] at hfold himage ⊢
  linarith

end LeanLab.RamareSaouter2003.HelpersCount359g
