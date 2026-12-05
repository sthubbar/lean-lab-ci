import LeanLab.BHP1997.Decomp530a
import LeanLab.DERZ1997.Decomp1529a
import LeanLab.DERZ1997.Decomp576b
import LeanLab.DERZ1997.Decomp576c
import LeanLab.DERZ1997.Decomp576d

/-!
Independent supply for primitive_argument_bound370.
The target file is not imported and remains sealed.
Trudgian https://arxiv.org/abs/1206.1844v4 pages 4 to 9.
The development retains real-part powers, Backlund pairing and the right limit.
The primitive convexity input is proved. Only horizontal_of_jensen576 remains admitted.
The constants 6, 1.5 and 0.7 are derived loose budgets, not printed constants.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.DERZ1997.Decomp576a
open Complex Filter Topology MeasureTheory Set Decomp1529a
open scoped ComplexConjugate

/-- Signed horizontal L-function argument divided by pi.
Trudgian page 4, the segment C3 preceding display 2.7, with right endpoint 2.
-/
noncomputable def horizontal576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  (∫ σ in (2 : ℝ)..(1 / 2 : ℝ),
    logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * I)).im / Real.pi

/-- Signed vertical L-function argument divided by pi.
Trudgian page 4, the segment C2 at real part 2.
-/
noncomputable def vertical576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  (I * ∫ t in (-T)..T,
    logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).im / Real.pi

/-- The three-segment signed contour argument.
Trudgian page 3 display 2.3 and page 4 segment description.
This is the expanded argument370 definition, without a target-file import.
-/
noncomputable def argument576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  (1 / Real.pi) *
    ((∫ σ in (1 / 2 : ℝ)..2,
      logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) - (T : ℂ) * I)) +
     I * (∫ t in (-T)..T,
      logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)) +
     (∫ σ in (2 : ℝ)..(1 / 2 : ℝ),
      logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * I))).im

/-- The holomorphic real-part power construction.
Trudgian page 4, display 2.7. Conjugating both the argument and the value gives
an entire second summand for a nonprincipal character.
-/
noncomputable def realPartPower576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction χ (s + (T : ℂ) * I) ^ N +
    starRingEnd ℂ (DirichletCharacter.LFunction χ
      (starRingEnd ℂ s + (T : ℂ) * I) ^ N)) / 2

/-- Jensen's mean-log difference divided by twice the power and log-radius.
Trudgian page 7, display 4.3. The fixed parameters are eta equal to one quarter
and p equal to negative one twenty-eighth, so the radius is nine sevenths
and its ratio to the base radius is twelve sevenths, as in page 9 display 4.12.
-/
noncomputable def jensenMass576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ) : ℝ :=
  ((1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..2 * Real.pi,
      Real.log ‖realPartPower576 χ T N
        ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖) -
    Real.log ‖realPartPower576 χ T N (5 / 4 : ℂ)‖) /
      (2 * (N : ℝ) * Real.log (12 / 7 : ℝ))

/-- On the real line the analytic power function is the real part of L to that power.
Trudgian page 4, display 2.7.
-/
theorem realPartPower_real576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T σ : ℝ) (N : ℕ) :
    realPartPower576 χ T N (σ : ℂ) =
      (((DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ^ N).re : ℝ) : ℂ) := by
  unfold realPartPower576
  rw [Complex.conj_ofReal]
  exact (Complex.re_eq_add_conj _).symm

/-- The real-part power function is entire for a nonprincipal character.
Trudgian page 7, the sentence after display 4.2.
-/
theorem realPartPower_differentiable576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ) (N : ℕ) :
    Differentiable ℂ (realPartPower576 χ T N) := by
  let f : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ (s + (T : ℂ) * I) ^ N
  have hf : Differentiable ℂ f :=
    ((DirichletCharacter.differentiable_LFunction hne).comp
      (differentiable_id.add_const ((T : ℂ) * I))).pow N
  intro s
  have hconj : DifferentiableAt ℂ (fun s => conj (f (conj s))) s := by
    simpa [Function.comp_def] using (hf (conj s)).conj_conj
  change DifferentiableAt ℂ (fun s => (f s + conj (f (conj s))) / 2) s
  exact ((hf s).add hconj).div_const 2

/-- LEAF. The norm of the analytic real-part power is bounded by the larger shifted norm.
Trudgian pages 7 and 8, displays 4.5 and 4.7, before logarithmic integration.
Both shifted values are retained for complex characters.
-/
theorem realPartPower_norm576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ) (s : ℂ) :
    ‖realPartPower576 χ T N s‖ ≤
      (max ‖DirichletCharacter.LFunction χ (s + (T : ℂ) * I)‖
        ‖DirichletCharacter.LFunction χ (conj s + (T : ℂ) * I)‖) ^ N := by
  let a := DirichletCharacter.LFunction χ (s + (T : ℂ) * I)
  let b := DirichletCharacter.LFunction χ (conj s + (T : ℂ) * I)
  have h1 : ‖a‖ ^ N ≤ (max ‖a‖ ‖b‖) ^ N :=
    pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) N
  have h2 : ‖b‖ ^ N ≤ (max ‖a‖ ‖b‖) ^ N :=
    pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) N
  change ‖(a ^ N + conj (b ^ N)) / 2‖ ≤ (max ‖a‖ ‖b‖) ^ N
  rw [norm_div]
  norm_num only [norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have htri := norm_add_le (a ^ N) (conj (b ^ N))
  simp only [norm_pow, RCLike.norm_conj] at htri
  linarith

/-- The contour is the bottom variation, vertical variation and top variation.
Trudgian pages 3 and 4, display 2.3 and the oriented segment description.
-/
theorem argument_segments576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    argument576 χ T = -horizontal576 χ (-T) + vertical576 χ T + horizontal576 χ T := by
  unfold argument576 horizontal576 vertical576
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [intervalIntegral.integral_symm (a := (2 : ℝ)) (b := 1 / 2)]
  simp only [Complex.add_im, Complex.neg_im]
  ring

/-- LEAF. Backlund pairing turns the real-part power Jensen mass into a horizontal
signed argument bound. Trudgian pages 4 to 7, displays 2.7, 2.8, 3.9 and 4.2 to 4.3.
The geometric product inputs are proved in Decomp576b. The loose additive budget
1.5 covers the Gamma reflection error and moving the right endpoint to 2.
No assertion about a right limit or the other contour segments is made here.
-/
theorem horizontal_of_jensen576 {q : ℕ} [NeZero q]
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
  have hmass := hB (ε / 2) (by linarith)
  have hNt : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop
  have hlarge : ∀ᶠ k in atTop,
      1 ≤ N k ∧ 2 / (N k : ℝ) ≤ ε / 2 := by
    filter_upwards [hNt.eventually_ge_atTop (2 / (ε / 2) + 1)] with k hk
    have hpos : 0 < (N k : ℝ) := lt_of_lt_of_le (by positivity) hk
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ N k := le_trans (by linarith [div_pos two_pos hε]) hk
      exact_mod_cast h1
    · rw [div_le_iff₀ hpos]
      have h2 : 2 / (ε / 2) * (ε / 2) = 2 := by field_simp
      nlinarith
  have hcentre0 : ∀ᶠ k in atTop,
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re ≠ 0 := by
    have hev := hcentre.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hev] with k hk h0
    rw [h0, zero_div] at hk
    norm_num at hk
  obtain ⟨k, hk1, ⟨hk2, hk3⟩, hk4⟩ := (hmass.and (hlarge.and hcentre0)).exists
  have hleaf :
      |horizontal576 χ T| ≤ jensenMass576 χ T (N k) + 1.5 + 2 / (N k : ℝ) := by
    sorry
  linarith

/-! ### The Jensen mass bound
The mean of `log ‖realPartPower576‖` over the circle of centre `5/4` and radius
`9/7` is estimated from the convexity bound on the two shifted `L`-values, and the
value at the centre from the Euler product. The `9/(14 pi) <= 1/4` budget and the
`2 log (12/7) >= 1` normalisation are what make the constant `6` close. -/

namespace Decomp576aWip

/-- For `re s > 1` the `L`-function is dominated by the zeta series. -/
theorem LFunction_norm_le_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s.re) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsummable : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s.re) :=
    fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hterm : ∀ n : ℕ, ‖LSeries.term (χ ·) s n‖ ≤ (n : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | hn
    · subst h
      simp only [LSeries.term_zero, norm_zero]
      exact hnonneg 0
    · rw [LSeries.term_of_ne_zero hn.ne']
      simp only [norm_div, Complex.norm_natCast_cpow_of_pos hn]
      calc ‖χ n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := by
            gcongr
            exact DirichletCharacter.norm_le_one χ n
        _ = (n : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hsumm_norm : Summable fun n : ℕ => ‖LSeries.term (χ ·) s n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsummable
  calc ‖∑' n : ℕ, LSeries.term (χ ·) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (χ ·) s n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s.re) := hsumm_norm.tsum_le_tsum hterm hsummable

/-- The real zeta series in the shape `(ζ σ).re = ∑ n ^ (-σ)`. -/
theorem zeta_re_eq_tsum_rpow {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta ((σ : ℝ) : ℂ)).re = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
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

/-- For `re s > 1` the `L`-function is bounded by `ζ (re s)`. -/
theorem LFunction_norm_le_zeta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (riemannZeta ((s.re : ℝ) : ℂ)).re :=
  (LFunction_norm_le_tsum χ hs).trans_eq (zeta_re_eq_tsum_rpow hs).symm


/-- Per Euler factor: the loss in the logarithm is at most the modulus. -/
theorem log_norm_one_sub_le (z : ℂ) : Real.log ‖1 - z‖ ≤ ‖z‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (1 - z)) with h | h
  · rw [← h, Real.log_zero]
    exact norm_nonneg z
  · refine (Real.log_le_iff_le_exp h).mpr ?_
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 1 + ‖z‖ := by rw [norm_one]
      _ = ‖z‖ + 1 := by ring
      _ ≤ Real.exp ‖z‖ := Real.add_one_le_exp ‖z‖

/-- The prime series is dominated by the zeta series. -/
theorem tsum_primes_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  have hf : Summable fun p : Nat.Primes => (p : ℝ) ^ (-σ) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hg : Summable fun n : ℕ => (n : ℝ) ^ (-σ) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine hf.tsum_le_tsum_of_inj (e := fun p : Nat.Primes => (p : ℕ)) ?_ ?_ ?_ hg
  · intro a b hab
    exact Subtype.ext hab
  · intro c _
    exact Real.rpow_nonneg (Nat.cast_nonneg c) _
  · intro i
    rfl

/-- Euler-product lower bound: `exp (-ζ (re s)) ≤ ‖L s‖` for `re s > 1`. -/
theorem exp_neg_zeta_le_norm_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Real.exp (-(riemannZeta ((s.re : ℝ) : ℂ)).re) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hσ : (1 : ℝ) < s.re := hs
  have hzero : (-s).re ≠ 0 := by
    simp only [Complex.neg_re, neg_ne_zero]
    linarith
  have hsumm : Summable fun p : Nat.Primes => -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) :=
    DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs
  have hnorm : ‖DirichletCharacter.LFunction χ s‖ =
      Real.exp ((∑' p : Nat.Primes, -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs, Complex.norm_exp]
  have hre : (∑' p : Nat.Primes, -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re
      = ∑' p : Nat.Primes, (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    Complex.re_tsum hsumm
  have hresumm : Summable fun p : Nat.Primes =>
      (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    (Complex.hasSum_re hsumm.hasSum).summable
  have hterm : ∀ p : Nat.Primes,
      -(p : ℝ) ^ (-s.re) ≤ (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re := by
    intro p
    have hz : ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero (p : ℕ) hzero]
      simp only [Complex.neg_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (DirichletCharacter.norm_le_one χ (p : ℕ))
    have hlog := log_norm_one_sub_le (χ (p : ℕ) * (p : ℂ) ^ (-s))
    have hcast : (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re
        = -Real.log ‖1 - χ (p : ℕ) * (p : ℂ) ^ (-s)‖ := by
      simp only [Complex.neg_re, Complex.log_re]
    rw [hcast]
    linarith
  have hsum2 : Summable fun p : Nat.Primes => (p : ℝ) ^ (-s.re) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hkey : ∑' p : Nat.Primes, -(p : ℝ) ^ (-s.re)
      ≤ ∑' p : Nat.Primes, (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    hsum2.neg.tsum_le_tsum hterm hresumm
  have hzeta := zeta_re_eq_tsum_rpow hσ
  rw [hnorm, hre, hzeta]
  refine Real.exp_le_exp.mpr ?_
  have h4 : -(∑' p : Nat.Primes, (p : ℝ) ^ (-s.re))
      = ∑' p : Nat.Primes, -(p : ℝ) ^ (-s.re) :=
    (tsum_neg (f := fun p : Nat.Primes => (p : ℝ) ^ (-s.re))).symm
  have h5 := tsum_primes_rpow_le hσ
  linarith


/-- A telescoping series with vanishing tail has sum the first term. -/
theorem hasSum_sub_shift_of_antitone {g : ℕ → ℝ} (hanti : Antitone g)
    (hg : Tendsto g atTop (𝓝 0)) :
    HasSum (fun n : ℕ => g n - g (n + 1)) (g 0) := by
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

/-- Convexity of `x ↦ x ^ (-1/4)`: a unit gain in the antiderivative dominates the
`x ^ (-5/4)` term. -/
theorem rpow_neg_quarter_diff_ge {x : ℝ} (hx : 1 ≤ x) :
    (1 / 4) * (x + 1) ^ (-(5 / 4 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) - (x + 1) ^ (-(1 / 4 : ℝ)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hab : x < x + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Icc x (x + 1)) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : 0 < t := by linarith [ht.1]
      linarith
    exact (Real.continuousAt_rpow_const t (-(1 / 4)) (Or.inl ht0)).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun t : ℝ => t ^ (-(1 / 4 : ℝ)))
        ((-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ) - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact Real.hasDerivAt_rpow_const (Or.inl ht0)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t ^ (-(1 / 4 : ℝ)))
    (fun t : ℝ => (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ) - 1)) hab hcont hderiv
  have hone : (x + 1) - x = (1 : ℝ) := by ring
  rw [hone, div_one] at hslope
  have hcpos : (0 : ℝ) < c := by linarith [hc.1]
  have hcle : c ≤ x + 1 := le_of_lt hc.2
  have hmono : (x + 1) ^ (-(5 / 4 : ℝ)) ≤ c ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hcpos hcle (by norm_num)
  have hrewrite : (-(1 / 4 : ℝ)) * c ^ (-(1 / 4 : ℝ) - 1) = -((1 / 4) * c ^ (-(5 / 4 : ℝ))) := by
    rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) by norm_num]
    ring
  rw [hrewrite] at hslope
  linarith

/-- `ζ (5/4) ≤ 5`: the first two terms plus a telescoped tail. -/
theorem zeta_five_quarters_le_five :
    (riemannZeta (((5 : ℝ) / 4 : ℝ) : ℂ)).re ≤ 5 := by
  have hσ : (1 : ℝ) < 5 / 4 := by norm_num
  rw [zeta_re_eq_tsum_rpow hσ]
  have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ Finset.range 2, (((i : ℕ)) : ℝ) ^ (-(5 / 4 : ℝ)) = 1 := by
    norm_num [Finset.sum_range_succ]
  have hshift : Summable fun i : ℕ => (((i + 2 : ℕ)) : ℝ) ^ (-(5 / 4 : ℝ)) :=
    (summable_nat_add_iff 2).mpr hsumm
  set G : ℕ → ℝ := fun i => ((((i : ℕ)) : ℝ) + 1) ^ (-(1 / 4 : ℝ)) with hG
  have hanti : Antitone G := by
    intro a b hab
    have h1 : ((a : ℝ) + 1) ≤ ((b : ℝ) + 1) := by
      have h2 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have hGtend : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun i : ℕ => ((i : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.comp h2
  have htel : HasSum (fun i : ℕ => G i - G (i + 1)) (G 0) :=
    hasSum_sub_shift_of_antitone hanti hGtend
  have htel4 : HasSum (fun i : ℕ => 4 * (G i - G (i + 1))) 4 := by
    have h := htel.mul_left 4
    rw [show G 0 = 1 by norm_num [hG]] at h
    simpa using h
  have hkey : ∀ i : ℕ, (((i + 2 : ℕ)) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 * (G i - G (i + 1)) := by
    intro i
    have hx : (1 : ℝ) ≤ ((i : ℝ) + 1) := by
      have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have h := rpow_neg_quarter_diff_ge hx
    have hG0 : G i = ((i : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := rfl
    have hG1 : G (i + 1) = ((i : ℝ) + 1 + 1) ^ (-(1 / 4 : ℝ)) := by
      simp only [hG]
      push_cast
      ring_nf
    have hcast : (((i + 2 : ℕ)) : ℝ) = ((i : ℝ) + 1 + 1) := by push_cast; ring
    rw [hG0, hG1, hcast]
    calc ((i : ℝ) + 1 + 1) ^ (-(5 / 4 : ℝ))
        = 4 * ((1 / 4) * ((i : ℝ) + 1 + 1) ^ (-(5 / 4 : ℝ))) := by ring
      _ ≤ 4 * (((i : ℝ) + 1) ^ (-(1 / 4 : ℝ))
            - ((i : ℝ) + 1 + 1) ^ (-(1 / 4 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 * (((i : ℝ) + 1) ^ (-(1 / 4 : ℝ))
            - ((i : ℝ) + 1 + 1) ^ (-(1 / 4 : ℝ))) := by ring
  have htail : ∑' i : ℕ, (((i + 2 : ℕ)) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 :=
    (hshift.tsum_le_tsum hkey htel4.summable).trans_eq htel4.tsum_eq
  rw [← hsplit, hhead]
  linarith

/-- `ζ` is antitone on the half line `1 < σ`. -/
theorem zeta_re_le_of_le {σ τ : ℝ} (hτ : 1 < τ) (h : τ ≤ σ) :
    (riemannZeta ((σ : ℝ) : ℂ)).re ≤ (riemannZeta ((τ : ℝ) : ℂ)).re := by
  have hσ : (1 : ℝ) < σ := lt_of_lt_of_le hτ h
  rw [zeta_re_eq_tsum_rpow hσ,
    zeta_re_eq_tsum_rpow hτ]
  have hsummσ : Summable fun n : ℕ => (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  have hsummτ : Summable fun n : ℕ => (n : ℝ) ^ (-τ) := Real.summable_nat_rpow.mpr (by linarith)
  refine hsummσ.tsum_le_tsum ?_ hsummτ
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have h1 : (-σ : ℝ) ≠ 0 := by linarith
    have h2 : (-τ : ℝ) ≠ 0 := by linarith
    simp only [Nat.cast_zero, Real.zero_rpow h1, Real.zero_rpow h2]
    norm_num
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

theorem prime_cast_two_le (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℝ) := by
  have h2 : 2 ≤ (p : ℕ) := p.2.two_le
  exact_mod_cast h2

theorem prime_cast_pos (p : Nat.Primes) : (0 : ℝ) < (p : ℝ) := by
  have := prime_cast_two_le p
  linarith

theorem prime_rpow_nonneg (p : Nat.Primes) (x : ℝ) : (0 : ℝ) ≤ (p : ℝ) ^ x :=
  Real.rpow_nonneg (le_of_lt (prime_cast_pos p)) x

/-- `log (1 + u) ≤ u` for `u ≥ 0`. -/
theorem log_one_add_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u := by
  have h : (0 : ℝ) < 1 + u := by linarith
  refine (Real.log_le_iff_le_exp h).mpr ?_
  have := Real.add_one_le_exp u
  linarith

/-- `0 ≤ log (1 + u)` for `u ≥ 0`. -/
theorem log_one_add_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.log (1 + u) :=
  Real.log_nonneg (by linarith)

/-- The prime power series is dominated by `ζ σ - 1`. -/
theorem tsum_primes_rpow_le_zeta_sub_one {σ : ℝ} (hσ : 1 < σ) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) ≤ (riemannZeta (((σ : ℝ)) : ℂ)).re - 1 := by
  have hf : Summable fun p : Nat.Primes => (p : ℝ) ^ (-σ) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hnat : Summable fun n : ℕ => (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable fun n : ℕ => (((n + 2 : ℕ)) : ℝ) ^ (-σ) :=
    (summable_nat_add_iff 2).mpr hnat
  have hval : ∑' n : ℕ, (((n + 2 : ℕ)) : ℝ) ^ (-σ) = (riemannZeta (((σ : ℝ)) : ℂ)).re - 1 := by
    have hsp := hnat.sum_add_tsum_nat_add 2
    have h0 : (((0 : ℕ)) : ℝ) ^ (-σ) = 0 := by
      have h2 : (-σ : ℝ) ≠ 0 := by linarith
      simp [Real.zero_rpow h2]
    have h1 : (((1 : ℕ)) : ℝ) ^ (-σ) = 1 := by simp
    have hhead : ∑ i ∈ Finset.range 2, (((i : ℕ)) : ℝ) ^ (-σ) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
      norm_num
    rw [hhead] at hsp
    rw [zeta_re_eq_tsum_rpow hσ]
    linarith [hsp]
  rw [← hval]
  refine hf.tsum_le_tsum_of_inj (e := fun p : Nat.Primes => ((p : ℕ) - 2)) ?_ ?_ ?_ hshift
  · intro a b hab
    have ha : 2 ≤ (a : ℕ) := a.2.two_le
    have hb : 2 ≤ (b : ℕ) := b.2.two_le
    have hEq : (a : ℕ) = (b : ℕ) := by
      have hab' : (a : ℕ) - 2 = (b : ℕ) - 2 := hab
      have h1 : (a : ℕ) - 2 + 2 = (b : ℕ) - 2 + 2 := by rw [hab']
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h1
    exact Subtype.ext hEq
  · intro c _
    exact Real.rpow_nonneg (by positivity) _
  · intro p
    have hp : 2 ≤ (p : ℕ) := p.2.two_le
    have hcast : ((((p : ℕ) - 2) + 2 : ℕ)) = (p : ℕ) := Nat.sub_add_cancel hp
    rw [hcast]

/-- The sharper Euler-product lower bound: `exp (-(ζ (re s) - 1)) ≤ ‖L s‖`. -/
theorem exp_neg_zeta_sub_one_le_norm_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Real.exp (-((riemannZeta ((s.re : ℝ) : ℂ)).re - 1)) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hzero : (-s).re ≠ 0 := by
    simp only [Complex.neg_re, neg_ne_zero]
    linarith
  have hsumm : Summable fun p : Nat.Primes => -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) :=
    DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs
  have hnorm : ‖DirichletCharacter.LFunction χ s‖ =
      Real.exp ((∑' p : Nat.Primes, -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs, Complex.norm_exp]
  have hre : (∑' p : Nat.Primes, -Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re
      = ∑' p : Nat.Primes, (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    Complex.re_tsum hsumm
  have hresumm : Summable fun p : Nat.Primes =>
      (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    (Complex.hasSum_re hsumm.hasSum).summable
  have hterm : ∀ p : Nat.Primes, -Real.log (1 + (p : ℝ) ^ (-s.re))
      ≤ (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re := by
    intro p
    have hnonneg := prime_rpow_nonneg p (-s.re)
    have hz : ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero (p : ℕ) hzero]
      simp only [Complex.neg_re]
      exact mul_le_of_le_one_left hnonneg (DirichletCharacter.norm_le_one χ (p : ℕ))
    have htri : ‖1 - χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ) ^ (-s.re) := by
      have h1 := norm_sub_le (1 : ℂ) (χ (p : ℕ) * (p : ℂ) ^ (-s))
      have h1' : ‖(1 : ℂ)‖ + ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ) ^ (-s.re) := by
        rw [norm_one]
        linarith
      exact h1.trans h1'
    have hlogle : Real.log ‖1 - χ (p : ℕ) * (p : ℂ) ^ (-s)‖
        ≤ Real.log (1 + (p : ℝ) ^ (-s.re)) := by
      rcases eq_or_lt_of_le (norm_nonneg (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) with h | h
      · rw [← h, Real.log_zero]
        exact log_one_add_nonneg hnonneg
      · exact Real.log_le_log h htri
    have hcast : (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re
        = -Real.log ‖1 - χ (p : ℕ) * (p : ℂ) ^ (-s)‖ := by
      simp only [Complex.neg_re, Complex.log_re]
    rw [hcast]
    linarith
  have hsum_logpos : Summable fun p : Nat.Primes => Real.log (1 + (p : ℝ) ^ (-s.re)) :=
    Summable.of_nonneg_of_le (fun p => log_one_add_nonneg (prime_rpow_nonneg p (-s.re)))
      (fun p => log_one_add_le (prime_rpow_nonneg p (-s.re)))
      (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1))
  have hsum_log : Summable fun p : Nat.Primes => -Real.log (1 + (p : ℝ) ^ (-s.re)) :=
    hsum_logpos.neg
  have hsum_neg : Summable fun p : Nat.Primes => -(p : ℝ) ^ (-s.re) :=
    (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1)).neg
  have hstep1 : ∑' p : Nat.Primes, -(p : ℝ) ^ (-s.re)
      ≤ ∑' p : Nat.Primes, -Real.log (1 + (p : ℝ) ^ (-s.re)) :=
    hsum_neg.tsum_le_tsum (fun p => by
      have hu := prime_rpow_nonneg p (-s.re)
      linarith [log_one_add_le hu]) hsum_log
  have hstep2 : ∑' p : Nat.Primes, -Real.log (1 + (p : ℝ) ^ (-s.re))
      ≤ ∑' p : Nat.Primes, (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re :=
    hsum_log.tsum_le_tsum hterm hresumm
  have h4 : -(∑' p : Nat.Primes, (p : ℝ) ^ (-s.re))
      = ∑' p : Nat.Primes, -(p : ℝ) ^ (-s.re) :=
    (tsum_neg (f := fun p : Nat.Primes => (p : ℝ) ^ (-s.re))).symm
  have h5 := tsum_primes_rpow_le_zeta_sub_one hs
  have hkey : -((riemannZeta ((s.re : ℝ) : ℂ)).re - 1)
      ≤ ∑' p : Nat.Primes, (-Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))).re := by
    linarith
  rw [hnorm, hre]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- `log` of a maximum of two nonnegative reals. -/
theorem log_max_le (a b : ℝ) :
    Real.log (max a b) ≤ max (Real.log a) (Real.log b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

/-- The points of the Jensen circle have the stated real and imaginary parts. -/
theorem circle_re (φ : ℝ) :
    (((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))).re
      = 5 / 4 + 9 / 7 * Real.cos φ := by
  simp [Complex.exp_ofReal_mul_I_re]

theorem circle_im (φ : ℝ) :
    (((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))).im
      = 9 / 7 * Real.sin φ := by
  simp [Complex.exp_ofReal_mul_I_im]

/-- The shifted point stays inside the ball of radius `|T| + 5`. -/
theorem circle_shift_norm_le {T : ℝ} (hT : 1 ≤ |T|) (φ : ℝ) :
    ‖((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I)) + (T : ℂ) * I + 1‖
      ≤ |T| + 5 := by
  set w : ℂ := (5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I) with hw
  have hre : w.re = 5 / 4 + 9 / 7 * Real.cos φ := circle_re φ
  have him : w.im = 9 / 7 * Real.sin φ := circle_im φ
  have hc1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hc2 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hs1 : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
  have hzre : (w + (T : ℂ) * I + 1).re = w.re + 1 := by simp
  have hzim : (w + (T : ℂ) * I + 1).im = w.im + T := by simp
  have hnorm := Complex.norm_le_abs_re_add_abs_im (w + (T : ℂ) * I + 1)
  rw [hzre, hzim] at hnorm
  have h1 : |w.re + 1| ≤ 99 / 28 := by
    rw [hre, abs_le]
    constructor <;> nlinarith
  have h2 : |w.im + T| ≤ |T| + 9 / 7 := by
    rw [him, abs_le]
    have hs1 : -1 ≤ Real.sin φ := (abs_le.mp (Real.abs_sin_le_one φ)).1
    have hs2 : Real.sin φ ≤ 1 := (abs_le.mp (Real.abs_sin_le_one φ)).2
    constructor
    · nlinarith [neg_abs_le T, abs_nonneg T]
    · nlinarith [le_abs_self T, abs_nonneg T]
  linarith

/-- The pointwise logarithmic bound on the Jensen circle. -/
theorem log_realPartPower_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|) (N : ℕ) (φ : ℝ)
    (hconv : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 → ∀ (s : ℂ), -η ≤ s.re → s.re ≤ 1 + η →
      ‖DirichletCharacter.LFunction χ s‖ ≤
        ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) *
          (riemannZeta ((1 + η : ℝ) : ℂ)).re) :
    Real.log ‖realPartPower576 χ T N
        ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖
      ≤ (N : ℝ) * (max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
          + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) := by
  classical
  set w : ℂ := (5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I) with hw
  set L : ℂ → ℂ := DirichletCharacter.LFunction χ with hL
  set ζ0 : ℝ := (riemannZeta ((5 / 4 : ℝ) : ℂ)).re with hζ0
  set M : ℝ := Real.log ((q : ℝ) * |T|) with hM
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hTabs : (0 : ℝ) < |T| := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have h1 : 1 ≤ q := NeZero.one_le
    exact_mod_cast h1
  have hqT : (1 : ℝ) ≤ (q : ℝ) * |T| := by
    have h2 : (1 : ℝ) * 1 ≤ (q : ℝ) * |T| := mul_le_mul hq1 hT zero_le_one (le_of_lt hq)
    simpa using h2
  have hM0 : 0 ≤ M := Real.log_nonneg hqT
  have hζ1 : (1 : ℝ) ≤ ζ0 := by
    rw [hζ0]
    rw [zeta_re_eq_tsum_rpow (by norm_num : (1:ℝ) < 5 / 4)]
    have := Summable.le_tsum (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)) 1
      (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
    simpa using this
  have hζpos : (0 : ℝ) < ζ0 := by linarith
  have hlogζ0 : 0 ≤ Real.log ζ0 := Real.log_nonneg hζ1
  -- the bound for a single point of the circle
  have key : ∀ s : ℂ, s.re = w.re → |s.im| ≤ |T| + 9 / 7 →
      Real.log ‖L s‖ ≤ max 0 (-(9 / 14) * Real.cos φ) * M + Real.log ζ0 := by
    intro s hsre hsim
    have hzre : s.re = 5 / 4 + 9 / 7 * Real.cos φ := by rw [hsre, hw, circle_re]
    have hc1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
    have hc2 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hcre_ub : s.re ≤ 5 / 4 + 9 / 7 * 1 := by rw [hzre]; nlinarith
    have hcre_lb : 5 / 4 + 9 / 7 * (-1) ≤ s.re := by rw [hzre]; nlinarith
    -- the shifted norm
    have hnorm_le : ‖s + 1‖ ≤ |T| + 5 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s + 1)
      have hre : (s + 1).re = s.re + 1 := by simp
      have him : (s + 1).im = s.im := by simp
      rw [hre, him] at h
      have h1 : |s.re + 1| ≤ 99 / 28 := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : |s.im| ≤ |T| + 9 / 7 := hsim
      linarith
    have hpos_norm : (0 : ℝ) < ‖s + 1‖ := by
      have hre : (s + 1).re = s.re + 1 := by simp
      have h1 : |(s + 1).re| ≤ ‖s + 1‖ := Complex.abs_re_le_norm (s + 1)
      have h2 : (0 : ℝ) < (s + 1).re := by rw [hre]; linarith
      have h3 : (0 : ℝ) < |(s + 1).re| := abs_pos.mpr (by linarith)
      linarith
    have hbase_pos : (0 : ℝ) < (q : ℝ) * ‖s + 1‖ / (2 * Real.pi) := by positivity
    have hbase_le : (q : ℝ) * ‖s + 1‖ / (2 * Real.pi) ≤ (q : ℝ) * |T| := by
      have hstep : (|T| + 5) / (2 * Real.pi) ≤ |T| := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_gt_three, hTabs]
      have h2 : ‖s + 1‖ / (2 * Real.pi) ≤ (|T| + 5) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hnorm_le (by positivity)
      calc (q : ℝ) * ‖s + 1‖ / (2 * Real.pi) = (q : ℝ) * (‖s + 1‖ / (2 * Real.pi)) := by ring
        _ ≤ (q : ℝ) * ((|T| + 5) / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hq)
        _ ≤ (q : ℝ) * |T| := mul_le_mul_of_nonneg_left hstep (le_of_lt hq)
    have hlogbase : Real.log ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ≤ M := by
      rw [hM]
      exact Real.log_le_log hbase_pos hbase_le
    rcases le_total (Real.cos φ) 0 with hc | hc
    · -- the convexity branch
      have hs0 : -(1 / 4 : ℝ) ≤ s.re := by linarith
      have hs1 : s.re ≤ 1 + 1 / 4 := by linarith
      have hle := hconv (1 / 4) (by norm_num) (by norm_num) s hs0 hs1
      have hexp : (1 + 1 / 4 - s.re) / 2 = -((9 : ℝ) / 14) * Real.cos φ := by
        rw [hzre]; ring
      have hexp0 : 0 ≤ (1 + 1 / 4 - s.re) / 2 := by rw [hexp]; nlinarith
      have hexp_le : (1 + 1 / 4 - s.re) / 2 ≤ 1 := by rw [hexp]; nlinarith
      rcases eq_or_lt_of_le (norm_nonneg (L s)) with h0 | h0
      · rw [← h0, Real.log_zero]
        have h1 : 0 ≤ max 0 (-(9 / 14) * Real.cos φ) * M :=
          mul_nonneg (le_max_left 0 _) hM0
        linarith
      · have hlog := Real.log_le_log h0 hle
        have hζeq : (riemannZeta (((1 + 1 / 4 : ℝ)) : ℂ)).re = ζ0 := by
          rw [hζ0]
          norm_num
        rw [hζeq] at hlog
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hbase_pos _)) (ne_of_gt hζpos),
          Real.log_rpow hbase_pos] at hlog
        have h1 : ((1 + 1 / 4 - s.re) / 2) * Real.log ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi))
            ≤ max 0 (-(9 / 14) * Real.cos φ) * M := by
          have h3 : max 0 (-(9 / 14) * Real.cos φ) = -(9 / 14) * Real.cos φ := by
            rw [max_eq_right (by nlinarith : (0:ℝ) ≤ -(9 / 14) * Real.cos φ)]
          rw [h3, hexp]
          exact mul_le_mul_of_nonneg_left hlogbase (by nlinarith : (0:ℝ) ≤ -(9 / 14) * Real.cos φ)
        linarith [hζ0 ▸ hlogζ0]
    · -- the trivial branch
      have hre1 : (1 : ℝ) < s.re := by rw [hzre]; nlinarith
      have hup : ‖L s‖ ≤ ζ0 := by
        have h1 := LFunction_norm_le_zeta χ (s := s) hre1
        have h2 : (riemannZeta ((s.re : ℝ) : ℂ)).re ≤ ζ0 :=
          zeta_re_le_of_le (σ := s.re) (τ := 5 / 4) (by norm_num) (by linarith)
        exact h1.trans h2
      have hmax0 : max 0 (-(9 / 14) * Real.cos φ) = 0 := by
        rw [max_eq_left (by nlinarith : -(9 / 14) * Real.cos φ ≤ 0)]
      rw [hmax0, zero_mul, zero_add]
      rcases eq_or_lt_of_le (norm_nonneg (L s)) with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hlogζ0
      · exact Real.log_le_log h0 hup
  -- apply to both shifted points
  have hs1re : (w + (T : ℂ) * I).re = w.re := by simp
  have hs1im : |(w + (T : ℂ) * I).im| ≤ |T| + 9 / 7 := by
    have him : (w + (T : ℂ) * I).im = w.im + T := by simp
    rw [him, hw, circle_im]
    have h1 : |9 / 7 * Real.sin φ + T| ≤ |9 / 7 * Real.sin φ| + |T| := abs_add_le _ _
    have h2 : |9 / 7 * Real.sin φ| ≤ 9 / 7 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9 / 7)]
      nlinarith [Real.abs_sin_le_one φ]
    linarith
  have hs2re : ((starRingEnd ℂ w) + (T : ℂ) * I).re = w.re := by
    simp [Complex.conj_re]
  have hs2im : |((starRingEnd ℂ w) + (T : ℂ) * I).im| ≤ |T| + 9 / 7 := by
    have him : ((starRingEnd ℂ w) + (T : ℂ) * I).im = -w.im + T := by
      simp [Complex.conj_im]
    rw [him, hw, circle_im]
    have h1 : |-(9 / 7 * Real.sin φ) + T| ≤ |-(9 / 7 * Real.sin φ)| + |T| := abs_add_le _ _
    have h2 : |-(9 / 7 * Real.sin φ)| ≤ 9 / 7 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9 / 7)]
      nlinarith [Real.abs_sin_le_one φ]
    linarith
  have h1 := key _ hs1re hs1im
  have h2 := key _ hs2re hs2im
  -- the power bound
  have hmax : ‖realPartPower576 χ T N w‖ ≤ (max ‖L (w + (T : ℂ) * I)‖
      ‖L ((starRingEnd ℂ w) + (T : ℂ) * I)‖) ^ N := realPartPower_norm576 χ T N w
  rcases eq_or_lt_of_le (norm_nonneg (realPartPower576 χ T N w)) with h0 | h0
  · rw [← h0, Real.log_zero]
    refine mul_nonneg (Nat.cast_nonneg N) ?_
    have hA : 0 ≤ max 0 (-(9 / 14) * Real.cos φ) * M :=
      mul_nonneg (le_max_left 0 _) hM0
    linarith
  · have hlog := Real.log_le_log h0 hmax
    rw [Real.log_pow] at hlog
    have hmaxle : Real.log (max ‖L (w + (T : ℂ) * I)‖ ‖L ((starRingEnd ℂ w) + (T : ℂ) * I)‖)
        ≤ max 0 (-(9 / 14) * Real.cos φ) * M + Real.log ζ0 :=
      (log_max_le _ _).trans (max_le h1 h2)
    have : (N : ℝ) * Real.log (max ‖L (w + (T : ℂ) * I)‖
        ‖L ((starRingEnd ℂ w) + (T : ℂ) * I)‖)
        ≤ (N : ℝ) * (max 0 (-(9 / 14) * Real.cos φ) * M + Real.log ζ0) :=
      mul_le_mul_of_nonneg_left hmaxle (Nat.cast_nonneg N)
    linarith

/-- The mean of the positive part of `-(9/14) cos` over a full period. -/
theorem integral_max_neg_cos_mul :
    (∫ φ in (0:ℝ)..(2 * Real.pi), max 0 (-(9 / 14) * Real.cos φ)) = 9 / 7 := by
  have hc : Continuous fun φ : ℝ => max 0 (-(9 / 14) * Real.cos φ) := by fun_prop
  have hleft : (∫ φ in (0:ℝ)..(Real.pi / 2), max 0 (-(9 / 14) * Real.cos φ)) = 0 := by
    have hzero : ∀ φ ∈ Set.uIcc (0:ℝ) (Real.pi / 2), max 0 (-(9 / 14) * Real.cos φ) = 0 := by
      intro φ hφ
      rw [Set.uIcc_of_le (by nlinarith [Real.pi_pos])] at hφ
      have h1 : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos],
          by linarith [hφ.2, Real.pi_pos]⟩
      rw [max_eq_left (by nlinarith : -(9 / 14) * Real.cos φ ≤ 0)]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hmid : (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), max 0 (-(9 / 14) * Real.cos φ))
      = 2 * (9 / 14) := by
    have hpos : ∀ φ ∈ Set.uIcc (Real.pi / 2) (3 * Real.pi / 2),
        max 0 (-(9 / 14) * Real.cos φ) = -(9 / 14) * Real.cos φ := by
      intro φ hφ
      rw [Set.uIcc_of_le (by nlinarith [Real.pi_pos])] at hφ
      have h1 : φ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [Set.mem_Icc]
        constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
      have h2 : 0 ≤ Real.cos (φ - Real.pi) := Real.cos_nonneg_of_mem_Icc h1
      have h3 : Real.cos φ = -Real.cos (φ - Real.pi) := by
        have h4 := Real.cos_add_pi (φ - Real.pi)
        rw [show (φ - Real.pi) + Real.pi = φ by ring] at h4
        exact h4
      have h5 : Real.cos φ ≤ 0 := by rw [h3]; linarith
      rw [max_eq_right (by nlinarith : (0:ℝ) ≤ -(9 / 14) * Real.cos φ)]
    rw [intervalIntegral.integral_congr hpos, intervalIntegral.integral_const_mul, integral_cos]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have h4 := Real.sin_add_pi (Real.pi / 2)
      rw [show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at h4
      rw [h4, Real.sin_pi_div_two]
    rw [hs3, Real.sin_pi_div_two]
    norm_num
  have hright : (∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), max 0 (-(9 / 14) * Real.cos φ)) = 0 := by
    have hzero : ∀ φ ∈ Set.uIcc (3 * Real.pi / 2) (2 * Real.pi),
        max 0 (-(9 / 14) * Real.cos φ) = 0 := by
      intro φ hφ
      rw [Set.uIcc_of_le (by nlinarith [Real.pi_pos])] at hφ
      set ψ : ℝ := φ - 3 * Real.pi / 2 with hψ
      have hψ0 : 0 ≤ ψ := by rw [hψ]; linarith [hφ.1]
      have hψ1 : ψ ≤ Real.pi / 2 := by rw [hψ]; linarith [hφ.2]
      have hcos : Real.cos φ = Real.sin ψ := by
        have e1 : φ = (ψ + Real.pi / 2) + Real.pi := by rw [hψ]; ring
        rw [e1, Real.cos_add_pi, Real.cos_add_pi_div_two]
        ring
      have hsin : 0 ≤ Real.sin ψ :=
        Real.sin_nonneg_of_mem_Icc ⟨hψ0, by linarith [hψ1, Real.pi_pos]⟩
      rw [hcos, max_eq_left (by nlinarith : -(9 / 14) * Real.sin ψ ≤ 0)]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have i1 : IntervalIntegrable (fun φ : ℝ => max 0 (-(9 / 14) * Real.cos φ))
      volume 0 (Real.pi / 2) := hc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ : ℝ => max 0 (-(9 / 14) * Real.cos φ))
      volume (Real.pi / 2) (3 * Real.pi / 2) := hc.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun φ : ℝ => max 0 (-(9 / 14) * Real.cos φ))
      volume (3 * Real.pi / 2) (2 * Real.pi) := hc.intervalIntegrable _ _
  have i021 : IntervalIntegrable (fun φ : ℝ => max 0 (-(9 / 14) * Real.cos φ))
      volume 0 (3 * Real.pi / 2) := hc.intervalIntegrable _ _
  have e12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e123 := intervalIntegral.integral_add_adjacent_intervals i021 i3
  rw [← e123, ← e12, hleft, hmid, hright]
  norm_num

/-- The zeta value at `5/4` is at least one. -/
theorem one_le_zeta_five_quarters : (1 : ℝ) ≤ (riemannZeta ((5 / 4 : ℝ) : ℂ)).re := by
  rw [zeta_re_eq_tsum_rpow (by norm_num : (1:ℝ) < 5 / 4)]
  have := Summable.le_tsum (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)) 1
    (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
  simpa using this

/-- `ζ (5/4) ≤ 5` gives `log ζ (5/4) ≤ 2`. -/
theorem log_zeta_five_quarters_le_two :
    Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re) ≤ 2 := by
  have h1 : (riemannZeta ((5 / 4 : ℝ) : ℂ)).re ≤ 5 := zeta_five_quarters_le_five
  have h2 : (0 : ℝ) < (riemannZeta ((5 / 4 : ℝ) : ℂ)).re := by
    linarith [one_le_zeta_five_quarters]
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he : (5 : ℝ) ≤ Real.exp 2 := by
    have h4 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h5 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [h3]
    nlinarith
  refine (Real.log_le_iff_le_exp h2).mpr ?_
  linarith

/-- LEAF. The integrated logarithm mean on the Jensen circle has the explicit growth budget.
Trudgian pages 7 to 9, displays 4.5, 4.7 to 4.9 and 4.12.
Both shifted norms and actual circle logarithm integrability are used.
-/
theorem integral_log_realPartPower_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ |T|) (n : ℕ)
    (hconv : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 → ∀ (s : ℂ), -η ≤ s.re → s.re ≤ 1 + η →
      ‖DirichletCharacter.LFunction χ s‖ ≤
        ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) *
          (riemannZeta ((1 + η : ℝ) : ℂ)).re) :
    (∫ φ in (0:ℝ)..(2 * Real.pi), Real.log ‖realPartPower576 χ T n
        ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖)
      ≤ (n : ℝ) * (Real.log ((q : ℝ) * |T|) * (9 / 7)
          + 2 * Real.pi * Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) := by
  have hpoint : ∀ φ ∈ Set.Icc (0:ℝ) (2 * Real.pi),
      Real.log ‖realPartPower576 χ T n ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖
        ≤ (n : ℝ) * (max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
            + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) := by
    intro φ _
    exact log_realPartPower_le χ hne hT n φ hconv
  have hg_cont : Continuous fun φ : ℝ =>
      (n : ℝ) * (max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
        + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) := by fun_prop
  have hg_int : IntervalIntegrable (fun φ : ℝ =>
      (n : ℝ) * (max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
        + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re))) volume 0 (2 * Real.pi) :=
    hg_cont.intervalIntegrable _ _
  have hgval : (∫ φ in (0:ℝ)..(2 * Real.pi), (n : ℝ) *
      (max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
        + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)))
      = (n : ℝ) * (Real.log ((q : ℝ) * |T|) * (9 / 7)
          + 2 * Real.pi * Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have e1 : ∀ φ : ℝ, max 0 (-(9 / 14) * Real.cos φ) * Real.log ((q : ℝ) * |T|)
        + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)
        = Real.log ((q : ℝ) * |T|) * max 0 (-(9 / 14) * Real.cos φ)
          + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re) := by
      intro φ
      ring
    rw [intervalIntegral.integral_congr (g := fun φ : ℝ =>
      Real.log ((q : ℝ) * |T|) * max 0 (-(9 / 14) * Real.cos φ)
        + Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re)) (fun φ _ => e1 φ)]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun φ : ℝ =>
        Real.log ((q : ℝ) * |T|) * max 0 (-(9 / 14) * Real.cos φ)).intervalIntegrable _ _)
        intervalIntegrable_const]
    rw [intervalIntegral.integral_const_mul, integral_max_neg_cos_mul,
      intervalIntegral.integral_const]
    simp
  have hint : IntervalIntegrable (fun φ : ℝ =>
      Real.log ‖realPartPower576 χ T n
        ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖)
      volume 0 (2 * Real.pi) := by
    have hm : MeromorphicOn (realPartPower576 χ T n)
        (Metric.sphere (5 / 4 : ℂ) |(9 / 7 : ℝ)|) :=
      fun z _ => ((realPartPower_differentiable576 χ hne T n).analyticAt z).meromorphicAt
    simpa [CircleIntegrable, circleMap] using hm.circleIntegrable_log_norm
  have hmono := intervalIntegral.integral_mono_on
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hint hg_int hpoint
  rw [hgval] at hmono
  exact hmono

/-- The centre value of the Jensen mass is not small when the power argument
tends to a real direction. -/
theorem centre_log_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (n : ℕ)
    (hratio : (1 / 2 : ℝ) ≤
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ n).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ n) :
    -Real.log ‖realPartPower576 χ T n (5 / 4 : ℂ)‖ ≤ Real.log 2 + (n : ℝ) * 4 := by
  set z : ℂ := DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) with hz
  set ζ0 : ℝ := (riemannZeta ((5 / 4 : ℝ) : ℂ)).re with hζ0
  have hζ5 : ζ0 ≤ 5 := zeta_five_quarters_le_five
  have hval : realPartPower576 χ T n (5 / 4 : ℂ) = ((((z ^ n).re : ℝ)) : ℂ) := by
    rw [show (5 / 4 : ℂ) = (((5 : ℝ) / 4 : ℝ) : ℂ) by norm_num]
    rw [realPartPower_real576]
    simp [hz]
  have hkey : (1 / 2) * ‖z‖ ^ n ≤ (z ^ n).re := by
    have h3 : ‖z‖ ^ n = ‖z‖ ^ n := rfl
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
    · have hz0 : z = 0 := norm_eq_zero.mp h0.symm
      rw [hz0]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        norm_num
      · simp [zero_pow hn.ne']
    · have h1 : (0 : ℝ) < ‖z‖ ^ n := pow_pos h0 n
      rw [le_div_iff₀ h1] at hratio
      linarith
  have hzlow : Real.exp (-(4 : ℝ)) ≤ ‖z‖ := by
    have h1 := exp_neg_zeta_sub_one_le_norm_LFunction χ
      (s := ((5 / 4 : ℂ) + (T : ℂ) * I)) (by simp; norm_num)
    have hsre : (((5 / 4 : ℂ) + (T : ℂ) * I)).re = 5 / 4 := by simp
    rw [hsre] at h1
    have h2 : -(4 : ℝ) ≤ -(ζ0 - 1) := by
      rw [hζ0]
      linarith [zeta_five_quarters_le_five]
    have h3 : Real.exp (-(ζ0 - 1)) ≤ ‖z‖ := by
      simpa [hz, hζ0] using h1
    exact (Real.exp_le_exp.mpr h2).trans h3
  have hzlow_n : Real.exp (-(4 * (n : ℝ))) ≤ ‖z‖ ^ n := by
    have h1 : Real.exp (-(4 * (n : ℝ))) = (Real.exp (-(4 : ℝ))) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hzlow n
  have hpos : (0 : ℝ) < (z ^ n).re := by
    have hA : (0 : ℝ) < (1 / 2) * Real.exp (-(4 * (n : ℝ))) := by positivity
    have hB : (1 / 2) * Real.exp (-(4 * (n : ℝ))) ≤ (1 / 2) * ‖z‖ ^ n := by
      have hC := hzlow_n
      nlinarith
    linarith [hB, hkey]
  have hnorm : ‖realPartPower576 χ T n (5 / 4 : ℂ)‖ = (z ^ n).re := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  rw [hnorm]
  have h1 : (1 / 2) * Real.exp (-(4 * (n : ℝ))) ≤ (z ^ n).re := by
    have h2 : (1 / 2) * Real.exp (-(4 * (n : ℝ))) ≤ (1 / 2) * ‖z‖ ^ n := by
      have := hzlow_n
      nlinarith
    linarith
  have h2 : Real.log ((1 / 2) * Real.exp (-(4 * (n : ℝ)))) ≤ Real.log ((z ^ n).re) :=
    Real.log_le_log (by positivity) h1
  have h3 : Real.log ((1 / 2) * Real.exp (-(4 * (n : ℝ)))) = -(Real.log 2) - 4 * (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h4 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    rw [h4]
    ring
  linarith

/-- `2 log (12/7) ≥ 1`. -/
theorem two_log_twelve_sevenths_ge_one : (1 : ℝ) ≤ 2 * Real.log (12 / 7 : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.log (12 / 7 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 12 / 7)]
    have he1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hk : Real.exp (1 / 2) < 1.65 := by nlinarith
    linarith
  linarith

/-- `9 / (14 π) ≤ 1 / 4`. -/
theorem nine_div_fourteen_pi_le_quarter : 9 / (14 * Real.pi) ≤ (1 / 4 : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 14 * Real.pi)]
  nlinarith [Real.pi_gt_three]

/-- The final arithmetic of the Jensen mass budget. -/
theorem jensen_arith {n M zl ε : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hzl : zl ≤ 2) (hε : 0 < ε)
    (hd : (1 : ℝ) ≤ 2 * Real.log (12 / 7 : ℝ)) (hlog2 : Real.log 2 ≤ ε * n) :
    n * (M * (9 / (14 * Real.pi)) + zl) + (Real.log 2 + 4 * n)
      ≤ (0.25 * M + 6 + ε) * (2 * n * Real.log (12 / 7 : ℝ)) := by
  have hK : 9 / (14 * Real.pi) ≤ (1 / 4 : ℝ) := nine_div_fourteen_pi_le_quarter
  have h1 : n * (M * (9 / (14 * Real.pi))) ≤ n * (M * (1 / 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hn)
    exact mul_le_mul_of_nonneg_left hK hM
  have h6 : n * zl ≤ n * 2 := mul_le_mul_of_nonneg_left hzl (le_of_lt hn)
  have hdp : (1 : ℝ) ≤ 2 * Real.log (12 / 7 : ℝ) := hd
  have hcn : (0 : ℝ) < 0.25 * M + 6 + ε := by linarith
  have h4 : (0.25 * M + 6 + ε) * n ≤ (0.25 * M + 6 + ε) * n * (2 * Real.log (12 / 7 : ℝ)) := by
    have hp : (0 : ℝ) ≤ (0.25 * M + 6 + ε) * n := by
      have h1 : (0:ℝ) ≤ 0.25 * M + 6 + ε := by linarith
      exact mul_nonneg h1 (le_of_lt hn)
    calc (0.25 * M + 6 + ε) * n = ((0.25 * M + 6 + ε) * n) * 1 := by ring
      _ ≤ ((0.25 * M + 6 + ε) * n) * (2 * Real.log (12 / 7 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdp hp
  have h5 : n * (M * (9 / (14 * Real.pi))) + (n * zl + 4 * n + Real.log 2)
      ≤ (0.25 * M + 6 + ε) * n := by
    nlinarith [h1, h6, hlog2]
  nlinarith [h4, h5]

/-- The leaf `jensen_mass_bound576`, proved. -/
theorem jensen_mass_bound576_wip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|) (N : ℕ → ℕ) (hN : StrictMono N)
    (hcentre : Tendsto (fun k =>
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ N k)
      atTop (𝓝 1))
    (hconv : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 → ∀ (s : ℂ),
      -η ≤ s.re → s.re ≤ 1 + η →
      ‖DirichletCharacter.LFunction χ s‖ ≤
        ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) *
          (riemannZeta ((1 + η : ℝ) : ℂ)).re) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      jensenMass576 χ T (N k) ≤ 0.25 * Real.log ((q : ℝ) * |T|) + 6 + ε := by
  intro ε hε
  set M : ℝ := Real.log ((q : ℝ) * |T|) with hM
  set ζ0 : ℝ := (riemannZeta ((5 / 4 : ℝ) : ℂ)).re with hζ0
  set z : ℂ := DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) with hz
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have h1 : 1 ≤ q := NeZero.one_le
    exact_mod_cast h1
  have hM0 : 0 ≤ M := by
    rw [hM]
    refine Real.log_nonneg ?_
    have h2 : (1 : ℝ) * 1 ≤ (q : ℝ) * |T| := mul_le_mul hq1 hT zero_le_one (le_of_lt hq)
    simpa using h2
  have hlogζ : Real.log ζ0 ≤ 2 := log_zeta_five_quarters_le_two
  have hd : (1 : ℝ) ≤ 2 * Real.log (12 / 7 : ℝ) := two_log_twelve_sevenths_ge_one
  have hev1 : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ (z ^ N k).re / ‖z‖ ^ N k := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 (1:ℝ), (1 / 2 : ℝ) ≤ x := by
      filter_upwards [Metric.ball_mem_nhds (1:ℝ) (by norm_num : (0:ℝ) < 1/2)] with x hx
      have h2 : |x - 1| < 1/2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        rw [← Real.dist_eq]
        simpa [Real.dist_eq] using hx
      linarith [(abs_lt.mp h2).1]
    exact hcentre.eventually h1
  have hev2 : ∀ᶠ k in atTop, Real.log 2 / ε ≤ (N k : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (Real.log 2 / ε)
    refine eventually_atTop.mpr ⟨m, fun b hb => ?_⟩
    have h3 : m ≤ N m := hN.id_le m
    have h4 : N m ≤ N b := hN.monotone hb
    have h5 : m ≤ N b := le_trans h3 h4
    have h2 : (m : ℝ) ≤ (N b : ℝ) := by exact_mod_cast h5
    linarith
  have hev3 : ∀ᶠ k in atTop, 1 ≤ N k := by
    refine eventually_atTop.mpr ⟨1, fun b hb => ?_⟩
    have h1 : N 1 ≤ N b := hN.monotone hb
    have h2 : N 0 < N 1 := hN (by norm_num)
    omega
  filter_upwards [hev1, hev2, hev3] with k hratio hlog2 hNk1
  have hNpos : (0 : ℝ) < (N k : ℝ) := by
    have h0 : (0 : ℕ) < N k := by omega
    exact_mod_cast h0
  set intA : ℝ := (∫ φ in (0:ℝ)..(2 * Real.pi), Real.log ‖realPartPower576 χ T (N k)
    ((5 / 4 : ℂ) + (9 / 7 : ℂ) * Complex.exp ((φ : ℂ) * I))‖) with hA
  set Cv : ℝ := Real.log ‖realPartPower576 χ T (N k) (5 / 4 : ℂ)‖ with hC
  have hint := integral_log_realPartPower_le χ hne hT (N k) hconv
  have hcen := centre_log_bound χ (n := N k) (by simpa [hz] using hratio)
  have hstep2 : -Cv ≤ Real.log 2 + 4 * (N k : ℝ) := by
    simpa [hC, mul_comm] using hcen
  have hstep1 : (1 / (2 * Real.pi)) * intA
      ≤ (N k : ℝ) * (M * (9 / (14 * Real.pi)) + Real.log ζ0) := by
    have h1 : (1 / (2 * Real.pi)) * intA ≤ (1 / (2 * Real.pi)) * ((N k : ℝ) *
        (Real.log ((q : ℝ) * |T|) * (9 / 7)
          + 2 * Real.pi * Real.log ((riemannZeta ((5 / 4 : ℝ) : ℂ)).re))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 1 / (2 * Real.pi))
      rw [hA]
      exact hint
    refine h1.trans_eq ?_
    field_simp
    ring
  have hlog2' : Real.log 2 ≤ ε * (N k : ℝ) := by
    have h := hlog2
    rw [div_le_iff₀ hε] at h
    linarith
  have hstep3 := jensen_arith (n := (N k : ℝ)) (M := M) (zl := Real.log ζ0) (ε := ε)
    hNpos hM0 hlogζ hε hd hlog2'
  rw [jensenMass576]
  have hden : (0 : ℝ) < 2 * (N k : ℝ) * Real.log (12 / 7 : ℝ) := by
    have h1 : (0 : ℝ) < Real.log (12 / 7 : ℝ) := Real.log_pos (by norm_num)
    positivity
  rw [div_le_iff₀ hden]
  have hgoal : (1 / (2 * Real.pi)) * intA - Cv
      ≤ (0.25 * M + 6 + ε) * (2 * (N k : ℝ) * Real.log (12 / 7 : ℝ)) := by
    linarith [hstep1, hstep2, hstep3]
  exact hgoal


end Decomp576aWip


/-- LEAF. Convexity bounds the mean log on the real-part power Jensen circle.
Trudgian pages 7 to 9, displays 4.4 to 4.9 and 4.12, at eta equal to one quarter
and p equal to negative one twenty-eighth. The derived budget 6 is deliberately
loose. This is an estimate for Jensen mass, not for zeros of L or its argument.
-/
theorem jensen_mass_bound576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|) (N : ℕ → ℕ) (hN : StrictMono N)
    (hcentre : Tendsto (fun k =>
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ N k)
      atTop (𝓝 1))
    (hconv : ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 → ∀ (s : ℂ),
      -η ≤ s.re → s.re ≤ 1 + η →
      ‖DirichletCharacter.LFunction χ s‖ ≤
        ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) *
          (riemannZeta ((1 + η : ℝ) : ℂ)).re) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      jensenMass576 χ T (N k) ≤ 0.25 * Real.log ((q : ℝ) * |T|) + 6 + ε := by
  exact Decomp576aWip.jensen_mass_bound576_wip χ hχ hne hT N hN hcentre hconv

/-- The vertical signed variation is bounded by the absolutely convergent
Euler-product logarithm. Trudgian page 4, the bound for C2 before display 2.7.
At real part 2, twice log zeta of 2 divided by pi is less than the loose budget 0.7.
-/
theorem vertical_bound576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T) :
    |vertical576 χ T| ≤ 0.7 := by
  exact (Decomp576d.vertical_half_bound576 χ T).trans (by norm_num)


/-! ### Helpers for the right limit of the contour argument
Trudgian pages 3 to 9, displays 2.3, 2.8, 4.2 to 4.12. These are the tube
bounds, the Poisson kernel limits and the dominated convergence steps used
to pass the three segment integrals to the right limit. -/

namespace Decomp576aWip

open Filter Topology MeasureTheory intervalIntegral Set Complex
open LeanLab.DERZ1997.Decomp1529a LeanLab.DERZ1997.Decomp576a

/-! ### Poisson kernel integrals on an interval -/

/-- Antiderivative of a shifted Poisson kernel. -/
private lemma hasDerivAt_arctan_shift {eps c : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / eps)) (eps / ((x - c) ^ 2 + eps ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - c) / eps) (1 / eps) x := by
    simpa using ((hasDerivAt_id x).sub_const c).div_const eps
  have h2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / eps))
      (1 / (1 + ((x - c) / eps) ^ 2) * (1 / eps)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((x - c) / eps)).comp x h1
  have h3 : eps / ((x - c) ^ 2 + eps ^ 2) = 1 / (1 + ((x - c) / eps) ^ 2) * (1 / eps) := by
    field_simp
    ring
  rw [h3]
  exact h2

/-- The Poisson kernel integrates to the difference of two arctangents. -/
theorem integral_kernel_interval {a b c eps : ℝ} (heps : eps ≠ 0) :
    (∫ σ in a..b, eps / ((σ - c) ^ 2 + eps ^ 2))
      = Real.arctan ((b - c) / eps) - Real.arctan ((a - c) / eps) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / eps)) (eps / ((x - c) ^ 2 + eps ^ 2)) x :=
    fun x _ => hasDerivAt_arctan_shift heps x
  have hcont : Continuous fun x : ℝ => eps / ((x - c) ^ 2 + eps ^ 2) := by
    have hbase : Continuous fun x : ℝ => (x - c) ^ 2 + eps ^ 2 := by fun_prop
    refine Continuous.div continuous_const hbase ?_
    intro x
    have hpos : 0 < (x - c) ^ 2 + eps ^ 2 := by positivity
    exact hpos.ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)

/-- `x / eps` tends to `+∞` as `eps` tends to zero from above, for `x > 0`. -/
theorem tendsto_div_eps_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun eps : ℝ => x / eps) (𝓝[>] (0 : ℝ)) atTop := by
  have hinv : Tendsto (fun eps : ℝ => eps⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun eps : ℝ => x * eps⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_const_mul_atTop_of_pos (f := fun eps : ℝ => eps⁻¹) hx).mpr hinv
  simpa [div_eq_mul_inv] using hmul

/-- `x / eps` tends to `-∞` as `eps` tends to zero from below, for `x > 0`. -/
theorem tendsto_div_eps_atBot {x : ℝ} (hx : 0 < x) :
    Tendsto (fun eps : ℝ => x / eps) (𝓝[<] (0 : ℝ)) atBot := by
  have hinv : Tendsto (fun eps : ℝ => eps⁻¹) (𝓝[<] (0 : ℝ)) atBot := tendsto_inv_nhdsLT_zero
  have hmul : Tendsto (fun eps : ℝ => x * eps⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_pos (f := fun eps : ℝ => eps⁻¹) hx).mpr hinv
  simpa [div_eq_mul_inv] using hmul

/-- The signed full kernel has limit `-m * π` when the pole is strictly inside. -/
theorem tendsto_pole_integral_interior {a b c m : ℝ} (hac : a < c) (hcb : c < b) :
    Tendsto (fun eps : ℝ => ∫ σ in a..b, -(m * (eps / ((σ - c) ^ 2 + eps ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(m * Real.pi))) := by
  have hbc : 0 < b - c := by linarith
  have hca : 0 < c - a := by linarith
  have h1 : Tendsto (fun eps : ℝ => Real.arctan ((b - c) / eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_div_eps_atTop hbc)
  have h2p : Tendsto (fun eps : ℝ => Real.arctan ((c - a) / eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_div_eps_atTop hca)
  have h2 : Tendsto (fun eps : ℝ => Real.arctan ((a - c) / eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
    have heq : (fun eps : ℝ => Real.arctan ((a - c) / eps))
        = (fun eps : ℝ => -Real.arctan ((c - a) / eps)) := by
      funext eps
      rw [show a - c = -(c - a) by ring, neg_div, Real.arctan_neg]
    rw [heq]
    exact h2p.neg
  have h3 : Tendsto
      (fun eps : ℝ => -(m * (Real.arctan ((b - c) / eps) - Real.arctan ((a - c) / eps))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(m * (Real.pi / 2 - -(Real.pi / 2))))) :=
    ((h1.sub h2).const_mul m).neg
  have h4 : -(m * (Real.pi / 2 - -(Real.pi / 2))) = -(m * Real.pi) := by ring
  rw [h4] at h3
  refine Tendsto.congr' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have hpos : 0 < eps := heps
  rw [show (fun σ : ℝ => -(m * (eps / ((σ - c) ^ 2 + eps ^ 2))))
      = (fun σ : ℝ => (-m) * (eps / ((σ - c) ^ 2 + eps ^ 2))) from by funext σ; ring]
  rw [intervalIntegral.integral_const_mul, integral_kernel_interval hpos.ne']
  ring

/-- The signed half kernel has limit `-m * π / 2` at the left endpoint. -/
theorem tendsto_pole_integral_edge_left {a b m : ℝ} (hab : a < b) :
    Tendsto (fun eps : ℝ => ∫ σ in a..b, -(m * (eps / ((σ - a) ^ 2 + eps ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(m * (Real.pi / 2)))) := by
  have hba : 0 < b - a := by linarith
  have h1 : Tendsto (fun eps : ℝ => Real.arctan ((b - a) / eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_div_eps_atTop hba)
  have h2 : Tendsto (fun eps : ℝ => Real.arctan ((a - a) / eps)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hzero : (fun eps : ℝ => Real.arctan ((a - a) / eps)) = fun _ => (0 : ℝ) := by
      funext eps
      simp
    rw [hzero]
    exact tendsto_const_nhds
  have h3 : Tendsto
      (fun eps : ℝ => -(m * (Real.arctan ((b - a) / eps) - Real.arctan ((a - a) / eps))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(m * (Real.pi / 2 - 0)))) :=
    ((h1.sub h2).const_mul m).neg
  have h4 : -(m * (Real.pi / 2 - 0)) = -(m * (Real.pi / 2)) := by ring
  rw [h4] at h3
  refine Tendsto.congr' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have hpos : 0 < eps := heps
  rw [show (fun σ : ℝ => -(m * (eps / ((σ - a) ^ 2 + eps ^ 2))))
      = (fun σ : ℝ => (-m) * (eps / ((σ - a) ^ 2 + eps ^ 2))) from by funext σ; ring]
  rw [intervalIntegral.integral_const_mul, integral_kernel_interval hpos.ne']
  ring

/-- The signed full kernel has limit `m * π` from below when the pole is strictly inside. -/
theorem tendsto_pole_integral_interior_left {a b c m : ℝ} (hac : a < c) (hcb : c < b) :
    Tendsto (fun eps : ℝ => ∫ σ in a..b, -(m * (eps / ((σ - c) ^ 2 + eps ^ 2))))
      (𝓝[<] (0 : ℝ)) (𝓝 (m * Real.pi)) := by
  have hbc : 0 < b - c := by linarith
  have hca : 0 < c - a := by linarith
  have h1 : Tendsto (fun eps : ℝ => Real.arctan ((b - c) / eps))
      (𝓝[<] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (tendsto_div_eps_atBot hbc)
  have h2p : Tendsto (fun eps : ℝ => Real.arctan ((c - a) / eps))
      (𝓝[<] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (tendsto_div_eps_atBot hca)
  have h2 : Tendsto (fun eps : ℝ => Real.arctan ((a - c) / eps))
      (𝓝[<] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have heq : (fun eps : ℝ => Real.arctan ((a - c) / eps))
        = (fun eps : ℝ => -Real.arctan ((c - a) / eps)) := by
      funext eps
      rw [show a - c = -(c - a) by ring, neg_div, Real.arctan_neg]
    rw [heq]
    simpa using h2p.neg
  have h3 : Tendsto
      (fun eps : ℝ => -(m * (Real.arctan ((b - c) / eps) - Real.arctan ((a - c) / eps))))
      (𝓝[<] (0 : ℝ)) (𝓝 (-(m * (-(Real.pi / 2) - Real.pi / 2)))) :=
    ((h1.sub h2).const_mul m).neg
  have h4 : -(m * (-(Real.pi / 2) - Real.pi / 2)) = m * Real.pi := by ring
  rw [h4] at h3
  refine Tendsto.congr' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have hne : eps ≠ 0 := heps.ne
  rw [show (fun σ : ℝ => -(m * (eps / ((σ - c) ^ 2 + eps ^ 2))))
      = (fun σ : ℝ => (-m) * (eps / ((σ - c) ^ 2 + eps ^ 2))) from by funext σ; ring]
  rw [intervalIntegral.integral_const_mul, integral_kernel_interval hne]
  ring

/-- The signed half kernel has limit `m * π / 2` from below at the left endpoint. -/
theorem tendsto_pole_integral_edge_left' {a b m : ℝ} (hab : a < b) :
    Tendsto (fun eps : ℝ => ∫ σ in a..b, -(m * (eps / ((σ - a) ^ 2 + eps ^ 2))))
      (𝓝[<] (0 : ℝ)) (𝓝 (m * (Real.pi / 2))) := by
  have hba : 0 < b - a := by linarith
  have h1 : Tendsto (fun eps : ℝ => Real.arctan ((b - a) / eps))
      (𝓝[<] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (tendsto_div_eps_atBot hba)
  have h2 : Tendsto (fun eps : ℝ => Real.arctan ((a - a) / eps)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hzero : (fun eps : ℝ => Real.arctan ((a - a) / eps)) = fun _ => (0 : ℝ) := by
      funext eps
      simp
    rw [hzero]
    exact tendsto_const_nhds
  have h3 : Tendsto
      (fun eps : ℝ => -(m * (Real.arctan ((b - a) / eps) - Real.arctan ((a - a) / eps))))
      (𝓝[<] (0 : ℝ)) (𝓝 (-(m * (-(Real.pi / 2) - 0)))) :=
    ((h1.sub h2).const_mul m).neg
  have h4 : -(m * (-(Real.pi / 2) - 0)) = m * (Real.pi / 2) := by ring
  rw [h4] at h3
  refine Tendsto.congr' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have hne : eps ≠ 0 := heps.ne
  rw [show (fun σ : ℝ => -(m * (eps / ((σ - a) ^ 2 + eps ^ 2))))
      = (fun σ : ℝ => (-m) * (eps / ((σ - a) ^ 2 + eps ^ 2))) from by funext σ; ring]
  rw [intervalIntegral.integral_const_mul, integral_kernel_interval hne]
  ring

/-- The imaginary part of a model pole on a horizontal line is a shifted Poisson kernel. -/
theorem im_model_pole576 {m : ℝ} (ρ : ℂ) (x t : ℝ) :
    ((m : ℂ) / (((x : ℂ) + (t : ℂ) * I) - ρ)).im
      = -(m * ((t - ρ.im) / ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2))) := by
  have hre : (((x : ℂ) + (t : ℂ) * I) - ρ).re = x - ρ.re := by simp
  have him : (((x : ℂ) + (t : ℂ) * I) - ρ).im = t - ρ.im := by simp
  rw [Complex.div_im, hre, him, Complex.normSq_apply, hre, him]
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul]
  field_simp
  ring

/-- The imaginary part of an interval integral is the integral of the imaginary parts. -/
theorem intervalIntegral_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) (f := f) (a := a) (b := b) hf
  simpa using h.symm

/-- The real part of an interval integral is the integral of the real parts. -/
theorem intervalIntegral_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (f := f) (a := a) (b := b) hf
  simpa using h.symm


/-- The logarithmic derivative near an isolated zero, with the vanishing order
carried as a natural number. -/
theorem exists_logDeriv_factor576' {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hfin : analyticOrderAt f ρ ≠ ⊤) :
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = (n : ℂ) / (z - ρ) + logDeriv g z := by
  have hnv : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0 := fun hzero =>
    hfin (analyticOrderAt_eq_top.mpr hzero)
  obtain ⟨n, g, hg, hg0, hfeq⟩ := AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff hf |>.mpr hnv
  have hsmul : f =ᶠ[𝓝 ρ] (fun z => (z - ρ) ^ n * g z) := by
    filter_upwards [hfeq] with z hz
    simpa [smul_eq_mul] using hz
  refine ⟨n, g, hg, hg0, ?_⟩
  obtain ⟨U, hU, hUeq⟩ := Filter.eventually_iff_exists_mem.mp hsmul
  have hUnb : interior U ∈ 𝓝 ρ := interior_mem_nhds.mpr hU
  have hUeq' : ∀ z ∈ interior U, f z = (z - ρ) ^ n * g z :=
    fun z hz => hUeq z (interior_subset hz)
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hgdiff : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z :=
    hg.eventually_analyticAt.mono fun _ hw => hw.differentiableAt
  filter_upwards [nhdsWithin_le_nhds hUnb, nhdsWithin_le_nhds hgne,
    nhdsWithin_le_nhds hgdiff, self_mem_nhdsWithin] with z hzU hgz hgdz hzρ
  have hval : f z = (z - ρ) ^ n * g z := hUeq' z hzU
  have heqNear : f =ᶠ[𝓝 z] (fun w => (w - ρ) ^ n * g w) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hzU) hUeq'
  have hpow : logDeriv (fun w : ℂ => (w - ρ) ^ n) z = (n : ℂ) / (z - ρ) := by
    have hd : DifferentiableAt ℂ (fun w : ℂ => w - ρ) z := differentiableAt_id.sub_const ρ
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (x := z) hd n
    have hid : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
      simp [logDeriv_apply]
    rw [hp, hid, mul_one_div]
  have hprod : logDeriv (fun w : ℂ => (w - ρ) ^ n * g w) z
      = (n : ℂ) / (z - ρ) + logDeriv g z := by
    have hmul' : logDeriv (fun w : ℂ => (w - ρ) ^ n * g w) z
        = logDeriv (fun w : ℂ => (w - ρ) ^ n) z + logDeriv g z :=
      logDeriv_mul (f := fun w : ℂ => (w - ρ) ^ n) (g := g) z
        (pow_ne_zero n (sub_ne_zero.mpr hzρ)) hgz
        ((differentiableAt_id.sub_const ρ).pow n) hgdz
    rw [hmul', hpow]
  have hfl : logDeriv f z = logDeriv (fun w : ℂ => (w - ρ) ^ n * g w) z := by
    simp only [logDeriv_apply]
    rw [Filter.EventuallyEq.deriv_eq heqNear, hval]
  rw [hfl, hprod]

/-! ### Continuity of a parameter integral on a tube -/

/-- The horizontal slice of a jointly continuous tube integrand is continuous. -/
theorem continuousOn_slice_of_continuousOn {F : ℝ → ℝ → ℝ} {a b T δ t : ℝ}
    (ht : |t - T| < δ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (T - δ) (T + δ) ×ˢ uIcc a b)) :
    ContinuousOn (F t) (uIcc a b) := by
  have ht1 := (abs_lt.mp ht).1
  have ht2 := (abs_lt.mp ht).2
  have hg : ContinuousOn (fun σ : ℝ => (t, σ)) (uIcc a b) := by fun_prop
  have hmaps : MapsTo (fun σ : ℝ => (t, σ)) (uIcc a b)
      (Icc (T - δ) (T + δ) ×ˢ uIcc a b) := by
    intro σ hσ
    exact ⟨⟨by linarith, by linarith⟩, hσ⟩
  have h := hcont.comp hg hmaps
  simpa [Function.comp_def] using h

/-- If the integrand is jointly continuous on a tube around the segment, the
parameter integral is continuous at the base height. -/
theorem continuousAt_integral_of_continuousOn {F : ℝ → ℝ → ℝ} {a b T δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Icc (T - δ) (T + δ) ×ˢ uIcc a b)) :
    ContinuousAt (fun t : ℝ => ∫ σ in a..b, F t σ) T := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hcont
  have hnear : ∀ᶠ t : ℝ in 𝓝 T, |t - T| < δ := by
    filter_upwards [Metric.ball_mem_nhds T hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    exact ht
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (t : ℝ) (σ : ℝ) => F t σ) (x₀ := T) (bound := fun _ => C) (a := a) (b := b)
    (μ := volume) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnear] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    exact (continuousOn_slice_of_continuousOn ht hcont).mono Set.uIoc_subset_uIcc
  · filter_upwards [hnear] with t ht
    have ht1 := (abs_lt.mp ht).1
    have ht2 := (abs_lt.mp ht).2
    refine Eventually.of_forall fun σ hσ => ?_
    exact hC (t, σ) ⟨⟨by linarith, by linarith⟩, Set.uIoc_subset_uIcc hσ⟩
  · refine Eventually.of_forall fun σ hσ => ?_
    have hmem : (T, σ) ∈ Icc (T - δ) (T + δ) ×ˢ uIcc a b :=
      ⟨⟨by linarith, by linarith⟩, Set.uIoc_subset_uIcc hσ⟩
    have hpair : Tendsto (fun x : ℝ => (x, σ)) (𝓝 T)
        (𝓝[Icc (T - δ) (T + δ) ×ˢ uIcc a b] (T, σ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(by fun_prop : ContinuousAt (fun x : ℝ => (x, σ)) T).tendsto, ?_⟩
      filter_upwards [hnear] with x hx
      exact ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
        Set.uIoc_subset_uIcc hσ⟩
    have hcomp : ContinuousAt ((fun p : ℝ × ℝ => F p.1 p.2) ∘ (fun x : ℝ => (x, σ))) T :=
      Filter.Tendsto.comp (hcont.continuousWithinAt hmem) hpair
    exact hcomp


/-! ### The remainder after subtracting the model poles -/

/-- A continuous function is bounded on a neighbourhood of its centre. -/
theorem exists_bound_nhds_of_continuousAt {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContinuousAt F p) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ, ∀ q ∈ U, ‖F q‖ ≤ C := by
  obtain ⟨eps, heps, hball⟩ := (Metric.continuousAt_iff.mp h) 1 one_pos
  refine ⟨Metric.ball p eps, Metric.ball_mem_nhds p heps, ‖F p‖ + 1, fun q hq => ?_⟩
  have h1 : dist (F q) (F p) < 1 := hball hq
  have h2 : ‖F q‖ - ‖F p‖ ≤ ‖F q - F p‖ := norm_sub_norm_le _ _
  have h3 : dist (F q) (F p) = ‖F q - F p‖ := dist_eq_norm _ _
  rw [h3] at h1
  linarith

/-- Away from the finite zero list the subtracted remainder is continuous. -/
theorem continuousAt_remainder {a b T δ : ℝ} (hab : a ≤ b)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (s : Finset ℂ) (ord : ℂ → ℕ) (R : ℝ × ℝ → ℝ)
    (hcover : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im - T| ≤ δ → f z = 0 → z ∈ s)
    (hR : ∀ p : ℝ × ℝ, R p = (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im))
    {p : ℝ × ℝ} (hp1 : p.1 ∈ uIcc a b) (hp2 : p.2 ∈ Icc (T - δ) (T + δ))
    (hpz : ((p.1 : ℂ) + (p.2 : ℂ) * I) ∉ (s : Set ℂ)) :
    ContinuousAt R p := by
  rw [uIcc_of_le hab] at hp1
  have him : (((p.1 : ℂ) + (p.2 : ℂ) * I)).im = p.2 := by simp
  have hfz : f ((p.1 : ℂ) + (p.2 : ℂ) * I) ≠ 0 := by
    intro h0
    refine hpz (hcover _ (by simpa using hp1.1) (by simpa using hp1.2) ?_ h0)
    rw [him, abs_le]
    exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
  have hld : ContinuousAt (logDeriv f) ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have hd : ContinuousAt (deriv f) ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
      ((hf.analyticAt _).deriv).continuousAt
    have hc : ContinuousAt f ((p.1 : ℂ) + (p.2 : ℂ) * I) := hf.continuous.continuousAt
    simpa [logDeriv] using hd.div hc hfz
  have hzfun : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) p := by fun_prop
  have hcomp : ContinuousAt (fun p : ℝ × ℝ => logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)) p := by
    have hcomp' : ContinuousAt ((fun z : ℂ => logDeriv f z) ∘
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I)) p :=
      ContinuousAt.comp hld hzfun
    simpa [Function.comp_def] using hcomp'
  have h1 : ContinuousAt (fun p : ℝ × ℝ => (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im) p := by
    have h2' : ContinuousAt ((fun z : ℂ => (logDeriv f z).im) ∘
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I)) p :=
      ContinuousAt.comp (Complex.continuous_im.continuousAt.comp hld) hzfun
    simpa [Function.comp_def] using h2'
  have h2 : ContinuousAt (fun p : ℝ × ℝ =>
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im)) p := by
    refine tendsto_finsetSum s ?_
    intro ρ hρ
    have hne : ((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ ≠ 0 := by
      intro h0
      have hz : ((p.1 : ℂ) + (p.2 : ℂ) * I) = ρ := sub_eq_zero.mp h0
      exact hpz (by rw [hz]; exact hρ)
    have hsub : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ) p := by fun_prop
    have hdiv : ContinuousAt (fun p : ℝ × ℝ =>
        ((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ))) p := by
      have hcomp' : ContinuousAt ((fun z : ℂ => ((ord ρ : ℂ)) / z) ∘
          (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)) p :=
        ContinuousAt.comp (continuousAt_const.div continuousAt_id hne) hsub
      simpa [Function.comp_def] using hcomp'
    have hfin : ContinuousAt ((fun z : ℂ => z.im) ∘
        (fun p : ℝ × ℝ => ((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)))) p :=
      ContinuousAt.comp Complex.continuous_im.continuousAt hdiv
    exact hfin
  have hgoal : R = fun p : ℝ × ℝ => (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im) := funext hR
  rw [hgoal]
  exact h1.sub h2

/-- At a zero of the list the subtracted remainder is locally bounded: the model
pole of that zero cancels and only the zero-free factor survives. -/
theorem locallyBounded_remainder_at_zero
    (f : ℂ → ℂ) (s : Finset ℂ) (ord : ℂ → ℕ) (g : ℂ → ℂ → ℂ) (R : ℝ × ℝ → ℝ)
    (hR : ∀ p : ℝ × ℝ, R p = (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im))
    {ρ : ℂ} (hρ : ρ ∈ s)
    (hfac : AnalyticAt ℂ (g ρ) ρ ∧ (g ρ) ρ ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = (ord ρ : ℂ) / (z - ρ) + logDeriv (g ρ) z)) :
    ∃ U ∈ 𝓝 ((ρ.re, ρ.im) : ℝ × ℝ), ∃ C : ℝ, ∀ q ∈ U, ‖R q‖ ≤ C := by
  classical
  obtain ⟨hgan, hgne, hfacq⟩ := hfac
  set A : ℂ → ℝ := fun z => (logDeriv (g ρ) z).im -
    ∑ μ ∈ s.erase ρ, (((ord μ : ℂ) / (z - μ)).im) with hA
  have hAcont : ContinuousAt A ρ := by
    have hld : ContinuousAt (logDeriv (g ρ)) ρ := by
      have hd : ContinuousAt (deriv (g ρ)) ρ := hgan.deriv.continuousAt
      have hc : ContinuousAt (g ρ) ρ := hgan.continuousAt
      simpa [logDeriv] using hd.div hc hgne
    have hsum : ContinuousAt (fun z : ℂ => ∑ μ ∈ s.erase ρ, (((ord μ : ℂ) / (z - μ)).im)) ρ := by
      refine tendsto_finsetSum _ ?_
      intro μ hμ
      have hne : ρ - μ ≠ 0 := by
        intro h0
        exact (Finset.ne_of_mem_erase hμ) (sub_eq_zero.mp h0).symm
      exact Complex.continuous_im.continuousAt.comp
        (continuousAt_const.div (by fun_prop : ContinuousAt (fun z : ℂ => z - μ) ρ) hne)
    exact (Complex.continuous_im.continuousAt.comp hld).sub hsum
  obtain ⟨epsA, hepsA, hballA⟩ : ∃ epsA > 0, ∀ w : ℂ, dist w ρ < epsA → ‖A w‖ ≤ ‖A ρ‖ + 1 := by
    obtain ⟨eps, heps, hb⟩ := (Metric.continuousAt_iff.mp hAcont) 1 one_pos
    refine ⟨eps, heps, fun w hw => ?_⟩
    have h1 : dist (A w) (A ρ) < 1 := hb hw
    have h2 : ‖A w‖ - ‖A ρ‖ ≤ ‖A w - A ρ‖ := norm_sub_norm_le _ _
    have h3 : dist (A w) (A ρ) = ‖A w - A ρ‖ := dist_eq_norm _ _
    rw [h3] at h1
    linarith
  have hVmem : Metric.ball ρ epsA ∈ 𝓝 ρ := Metric.ball_mem_nhds ρ hepsA
  have hCV : ∀ w ∈ Metric.ball ρ epsA, ‖A w‖ ≤ ‖A ρ‖ + 1 := hballA
  obtain ⟨W, hW, hWeq⟩ := Filter.eventually_iff_exists_mem.mp hfacq
  obtain ⟨W0, hW0mem, hW0sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
  refine ⟨{q : ℝ × ℝ | (q.1 : ℂ) + (q.2 : ℂ) * I ∈ Metric.ball ρ epsA ∩ W0}, ?_,
    max (‖A ρ‖ + 1) ‖R (ρ.re, ρ.im)‖, ?_⟩
  · have hcont : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I) (ρ.re, ρ.im) := by
      fun_prop
    have hpt : ((ρ.re : ℂ) + (ρ.im : ℂ) * I) = ρ := by
      apply Complex.ext <;> simp
    have hmem : Metric.ball ρ epsA ∩ W0 ∈ 𝓝 ρ := Filter.inter_mem hVmem hW0mem
    exact hcont.preimage_mem_nhds (by rwa [hpt])
  · intro q hq
    have hqV : (q.1 : ℂ) + (q.2 : ℂ) * I ∈ Metric.ball ρ epsA := hq.1
    have hAb : ‖A ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ ≤ ‖A ρ‖ + 1 := hCV _ hqV
    by_cases hz : (q.1 : ℂ) + (q.2 : ℂ) * I = ρ
    · have hq1 : q.1 = ρ.re := by simpa using congrArg Complex.re hz
      have hq2 : q.2 = ρ.im := by simpa using congrArg Complex.im hz
      have hqeq : q = (ρ.re, ρ.im) := Prod.ext hq1 hq2
      rw [hqeq]
      exact le_max_right _ _
    · have hzW : (q.1 : ℂ) + (q.2 : ℂ) * I ∈ W := by
        refine hW0sub ⟨hq.2, ?_⟩
        simpa using hz
      have hseq := hWeq _ hzW
      have herase : ∑ μ ∈ s, (((ord μ : ℂ) / ((q.1 : ℂ) + (q.2 : ℂ) * I - μ)).im)
          = (((ord ρ : ℂ) / ((q.1 : ℂ) + (q.2 : ℂ) * I - ρ)).im)
            + ∑ μ ∈ s.erase ρ, (((ord μ : ℂ) / ((q.1 : ℂ) + (q.2 : ℂ) * I - μ)).im) :=
        (Finset.add_sum_erase s
          (fun μ => (((ord μ : ℂ) / ((q.1 : ℂ) + (q.2 : ℂ) * I - μ)).im)) hρ).symm
      have hRq : R q = A ((q.1 : ℂ) + (q.2 : ℂ) * I) := by
        rw [hR q, hseq, Complex.add_im, herase]
        simp only [hA]
        ring
      rw [hRq]
      exact hAb.trans (le_max_left _ _)

/-- Locally bounded on a compact set implies bounded. -/
theorem exists_bound_of_locallyBounded {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {F : ℝ × ℝ → ℝ}
    (h : ∀ p ∈ K, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ, ∀ q ∈ U, ‖F q‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ‖F p‖ ≤ C := by
  classical
  have h' : ∀ p : K, ∃ (U : Set (ℝ × ℝ)) (_ : IsOpen U) (_ : (p : ℝ × ℝ) ∈ U) (C : ℝ),
      ∀ q ∈ U, ‖F q‖ ≤ C := fun p => by
    obtain ⟨U, hUo, hpm, C, hC⟩ := h p.1 p.2
    exact ⟨U, hUo, hpm, C, hC⟩
  choose U hUo hmem C hC using h'
  have hcover : K ⊆ ⋃ p : K, U p := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcover
  refine ⟨t.sum fun p => max 0 (C p), Finset.sum_nonneg fun p _ => le_max_left _ _, fun p hp => ?_⟩
  obtain ⟨i, hit, hpi⟩ := Set.mem_iUnion₂.mp (ht hp)
  exact (hC i p hpi).trans ((le_max_right 0 (C i)).trans
    (Finset.single_le_sum (f := fun p => max 0 (C p)) (fun p _ => le_max_left _ _) hit))

/-- The subtracted remainder of the logarithmic derivative is bounded on the tube. -/
theorem exists_bound_tube_remainder
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {a b T δ : ℝ} (hab : a ≤ b)
    (s : Finset ℂ) (ord : ℂ → ℕ) (g : ℂ → ℂ → ℂ)
    (hcover : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im - T| ≤ δ → f z = 0 → z ∈ s)
    (hfac : ∀ ρ ∈ s, AnalyticAt ℂ (g ρ) ρ ∧ (g ρ) ρ ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = (ord ρ : ℂ) / (z - ρ) + logDeriv (g ρ) z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (T - δ) (T + δ), ∀ σ ∈ uIcc a b,
      ‖(logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im -
        ∑ ρ ∈ s, (((ord ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ)).im)‖ ≤ C := by
  classical
  let R : ℝ × ℝ → ℝ := fun p => (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
    ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im)
  have hRq : ∀ p : ℝ × ℝ, R p = (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im) := fun p => rfl
  have hloc : ∀ p ∈ (uIcc a b ×ˢ Icc (T - δ) (T + δ)), ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ, ∀ q ∈ U, ‖R q‖ ≤ C := by
    intro p hp
    by_cases hz : ∃ ρ ∈ s, (p.1 : ℂ) + (p.2 : ℂ) * I = ρ
    · obtain ⟨ρ, hρs, hρeq⟩ := hz
      obtain ⟨U, hU, C', hC'⟩ := locallyBounded_remainder_at_zero f s ord g R hRq hρs
        (hfac ρ hρs)
      have hp1 : p.1 = ρ.re := by simpa using congrArg Complex.re hρeq
      have hp2 : p.2 = ρ.im := by simpa using congrArg Complex.im hρeq
      have hpeq : p = (ρ.re, ρ.im) := Prod.ext hp1 hp2
      have hU' : U ∈ 𝓝 p := by rw [hpeq]; exact hU
      exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU', C',
        fun q hq => hC' q (interior_subset hq)⟩
    · push_neg at hz
      obtain ⟨U, hU, C', hC'⟩ := exists_bound_nhds_of_continuousAt
        (continuousAt_remainder hab f hf s ord R hcover hRq hp.1 hp.2
          (fun hmem => hz _ hmem rfl))
      exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, C',
        fun q hq => hC' q (interior_subset hq)⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_locallyBounded (isCompact_uIcc.prod isCompact_Icc)
    (F := R) hloc
  exact ⟨C, hC0, fun t ht σ hσ => hC (σ, t) ⟨hσ, ht⟩⟩


/-- The Poisson kernel identity for a natural-number pole weight. -/
theorem im_model_pole_nat576 (m : ℕ) (ρ : ℂ) (x t : ℝ) :
    (((m : ℂ)) / (((x : ℂ) + (t : ℂ) * I) - ρ)).im
      = -(((m : ℝ)) * ((t - ρ.im) / ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2))) := by
  have hcast : ((m : ℂ)) = (((m : ℝ)) : ℂ) := by norm_cast
  rw [hcast, im_model_pole576]

/-! ### Horizontal argument integral: existence of the one-sided limit -/

/-- Dominated convergence for interval integrals along an arbitrary filter. -/
theorem tendsto_integral_of_dominated {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (l : Filter ℝ) [l.IsCountablyGenerated]
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (F t) (volume.restrict (Ioc a b)))
    (hbound : ∀ᶠ t in l, ∀ᵐ σ ∂(volume : Measure ℝ), σ ∈ Ioc a b → ‖F t σ‖ ≤ C)
    (hlim : ∀ᵐ σ ∂(volume : Measure ℝ), σ ∈ Ioc a b → Tendsto (fun t => F t σ) l (𝓝 (G σ))) :
    Tendsto (fun t : ℝ => ∫ σ in a..b, F t σ) l (𝓝 (∫ σ in a..b, G σ)) := by
  have hmain : Tendsto (fun t : ℝ => ∫ σ, F t σ ∂(volume.restrict (Ioc a b))) l
      (𝓝 (∫ σ, G σ ∂(volume.restrict (Ioc a b)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc a b)) (l := l) (bound := fun _ : ℝ => C) hmeas ?_
      (integrable_const C) ?_
    · filter_upwards [hbound] with t ht
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc (p := fun σ : ℝ => ‖F t σ‖ ≤ C)]
      exact ht
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc
        (p := fun σ : ℝ => Tendsto (fun t => F t σ) l (𝓝 (G σ)))]
      exact hlim
  have hgoal : Tendsto (fun t : ℝ => ∫ σ in a..b, F t σ) l (𝓝 (∫ σ in a..b, G σ)) := by
    simpa [intervalIntegral.integral_of_le hab] using hmain
  exact hgoal

/-- For an entire function whose zeros in a tube are listed in `s`, the imaginary
part of the horizontal logarithmic-derivative integral has a one-sided limit at
`T`, along any filter contained in `𝓝 T` whose heights stay in the tube. -/
theorem exists_limit_horizontal_im
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {a b T δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (s : Finset ℂ) (ord : ℂ → ℕ) (g : ℂ → ℂ → ℂ)
    (hcover : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im - T| ≤ δ → f z = 0 → z ∈ s)
    (hfac : ∀ ρ ∈ s, AnalyticAt ℂ (g ρ) ρ ∧ (g ρ) ρ ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = (ord ρ : ℂ) / (z - ρ) + logDeriv (g ρ) z))
    (l : Filter ℝ) [l.IsCountablyGenerated] (hlT : l ≤ 𝓝 T)
    (htube : ∀ᶠ t in l, |t - T| < δ)
    (hpole : ∀ ρ ∈ s, ∃ A : ℝ, Tendsto (fun t : ℝ => ∫ σ in a..b,
        -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) l (𝓝 A)) :
    ∃ A : ℝ, Tendsto (fun t : ℝ => ∫ σ in a..b,
        (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im) l (𝓝 A) := by
  classical
  let R : ℝ × ℝ → ℝ := fun p => (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
    ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im)
  have hRq : ∀ p : ℝ × ℝ, R p = (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im -
      ∑ ρ ∈ s, (((ord ρ : ℂ) / (((p.1 : ℂ) + (p.2 : ℂ) * I) - ρ)).im) := fun p => rfl
  obtain ⟨C, hC0, hC⟩ := exists_bound_tube_remainder f hf hab s ord g hcover hfac
  have hderiv_cont : Continuous (deriv f) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hf.analyticAt z).deriv).continuousAt
  have hld_meas : Measurable (logDeriv f) := by
    simpa [logDeriv] using hderiv_cont.measurable.div hf.continuous.measurable
  have hRmeas : ∀ t : ℝ, Measurable (fun σ : ℝ => R (σ, t)) := by
    intro t
    have hzfun : Measurable (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * I) := by fun_prop
    have h1 : Measurable (fun σ : ℝ => (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im) :=
      Complex.continuous_im.measurable.comp (hld_meas.comp hzfun)
    have h2 : Measurable (fun σ : ℝ =>
        ∑ ρ ∈ s, (((ord ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ)).im)) := by
      refine Finset.measurable_sum _ ?_
      intro ρ hρ
      have hsub : Measurable (fun σ : ℝ => ((σ : ℂ) + (t : ℂ) * I) - ρ) := by fun_prop
      exact Complex.continuous_im.measurable.comp (measurable_const.div hsub)
    have heq : (fun σ : ℝ => R (σ, t)) = fun σ : ℝ =>
        (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im -
          ∑ ρ ∈ s, (((ord ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ)).im) := by
      funext σ
      rw [hRq]
    rw [heq]
    exact h1.sub h2
  set B : Finset ℝ := (s.filter (fun ρ => ρ.im = T)).image (fun ρ => ρ.re) with hB
  have haeB : ∀ᵐ σ : ℝ ∂(volume : Measure ℝ), σ ∉ (B : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using B.finite_toSet.measure_zero (volume : Measure ℝ)
  have hRlim : Tendsto (fun t : ℝ => ∫ σ in a..b, R (σ, t)) l
      (𝓝 (∫ σ in a..b, R (σ, T))) := by
    refine tendsto_integral_of_dominated (C := C) hab l ?_ ?_ ?_
    · filter_upwards with t
      exact (hRmeas t).aestronglyMeasurable
    · filter_upwards [htube] with t ht
      refine Eventually.of_forall fun σ hσ => ?_
      have htmem : t ∈ Icc (T - δ) (T + δ) := by
        rw [abs_lt] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hC t htmem σ ((Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc) hσ)
    · filter_upwards [haeB] with σ hσB hσ
      have hzmem : ((σ : ℂ) + (T : ℂ) * I) ∉ (s : Set ℂ) := by
        intro hmem
        apply hσB
        refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, by simp⟩, ?_⟩
        simp
      have hcont2 : ContinuousAt R (σ, T) :=
        continuousAt_remainder hab f hf s ord R hcover hRq
          ((Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc) hσ)
          ⟨by linarith, by linarith⟩ hzmem
      have hpair : ContinuousAt (fun t : ℝ => (σ, t)) T := by fun_prop
      exact ((hcont2.comp hpair).mono_left hlT)
  have hEx : ∀ ρ : ℂ, ∃ A : ℝ, ρ ∈ s → Tendsto (fun t : ℝ => ∫ σ in a..b,
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) l (𝓝 A) := by
    intro ρ
    by_cases hρ : ρ ∈ s
    · obtain ⟨A, hA₀⟩ := hpole ρ hρ
      exact ⟨A, fun _ => hA₀⟩
    · exact ⟨0, fun h => absurd h hρ⟩
  choose A hA using hEx
  have hpoles : Tendsto (fun t : ℝ => ∑ ρ ∈ s, ∫ σ in a..b,
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) l
      (𝓝 (∑ ρ ∈ s, A ρ)) :=
    tendsto_finsetSum s fun ρ hρ => hA ρ hρ
  refine ⟨(∫ σ in a..b, R (σ, T)) + ∑ ρ ∈ s, A ρ, (hRlim.add hpoles).congr' ?_⟩
  filter_upwards [htube] with t ht
  have htmem : t ∈ Icc (T - δ) (T + δ) := by
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpolecont : ∀ ρ ∈ s, Continuous fun σ : ℝ =>
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2))) := by
    intro ρ hρ
    by_cases hcase : t - ρ.im = 0
    · simpa [hcase] using continuous_const
    · have hsq : 0 < (t - ρ.im) ^ 2 := by
        rcases lt_or_gt_of_ne hcase with h | h
        · nlinarith
        · nlinarith
      refine Continuous.neg (continuous_const.mul (Continuous.div continuous_const ?_ ?_))
      · fun_prop
      · intro σ
        have h1 : 0 ≤ (σ - ρ.re) ^ 2 := sq_nonneg _
        exact (by linarith : 0 < (σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2).ne'
  have hRbound : ∀ σ ∈ uIcc a b, ‖R (σ, t)‖ ≤ C := fun σ hσ => hC t htmem σ hσ
  have hRleft : IntegrableOn (fun σ : ℝ => R (σ, t)) (Ioc a b) volume := by
    refine Integrable.of_bound
      ((hRmeas t).aestronglyMeasurable (μ := volume.restrict (Ioc a b))) C ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with σ hσ
    exact hRbound σ ((Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc) hσ)
  have hRright : IntegrableOn (fun σ : ℝ => R (σ, t)) (Ioc b a) volume := by
    refine Integrable.of_bound
      ((hRmeas t).aestronglyMeasurable (μ := volume.restrict (Ioc b a))) C ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with σ hσ
    refine hRbound σ ?_
    rw [uIcc_of_le hab]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hRint : IntervalIntegrable (fun σ : ℝ => R (σ, t)) volume a b := ⟨hRleft, hRright⟩
  have hpoleInt : ∀ ρ ∈ s, IntervalIntegrable (fun σ : ℝ =>
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) volume a b :=
    fun ρ hρ => (hpolecont ρ hρ).continuousOn.intervalIntegrable
  have hpoint : ∀ σ : ℝ, R (σ, t) + ∑ ρ ∈ s,
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))
      = (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im := by
    intro σ
    have herase : ∀ ρ ∈ s, -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))
        = (((ord ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ)).im) := by
      intro ρ hρ
      rw [im_model_pole_nat576]
    rw [hRq (σ, t), Finset.sum_congr rfl herase]
    ring
  have hsumcont : Continuous (fun σ : ℝ => ∑ ρ ∈ s,
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) := by
    refine continuous_finsetSum (s := s)
      (f := fun ρ σ => -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) ?_
    intro ρ hρ
    exact hpolecont ρ hρ
  have hsumInt : IntervalIntegrable (fun σ : ℝ => ∑ ρ ∈ s,
      -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) volume a b :=
    hsumcont.continuousOn.intervalIntegrable
  have hsplit : (∫ σ in a..b, (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im)
      = (∫ σ in a..b, R (σ, t)) + ∑ ρ ∈ s, ∫ σ in a..b,
        -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2))) := by
    have h1 : (∫ σ in a..b, (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im)
        = ∫ σ in a..b, (R (σ, t) + ∑ ρ ∈ s,
          -(((ord ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2)))) := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [hpoint σ]
    rw [h1, intervalIntegral.integral_add hRint hsumInt, intervalIntegral.integral_finsetSum hpoleInt]
  rw [hsplit]
  try ring


/-! ### The symmetric vertical integral -/

/-- The symmetric vertical integral converges as the height tends to `T`. -/
theorem tendsto_interval_symmetric {g : ℝ → ℝ} {C T : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hcont : ContinuousOn g (uIcc (-(T + 1)) (T + 1)))
    (hbound : ∀ τ ∈ uIcc (-(T + 1)) (T + 1), ‖g τ‖ ≤ C) :
    Tendsto (fun t : ℝ => ∫ τ in (-t)..t, g τ) (𝓝[>] T) (𝓝 (∫ τ in (-T)..T, g τ)) := by
  have hle : ∀ᶠ t : ℝ in 𝓝[>] T, T < t ∧ t < T + 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + 1), self_mem_nhdsWithin]
      with t ht htT
    exact ⟨htT, ht.2⟩
  have hwide : -(T + 1) ≤ T + 1 := by linarith
  have hmem_wide : ∀ x : ℝ, x ∈ uIcc (-(T + 1)) (T + 1) ↔ -(T + 1) ≤ x ∧ x ≤ T + 1 := by
    intro x
    rw [uIcc_of_le hwide]
    rfl
  have hinter : ∀ a b : ℝ, -(T + 1) ≤ a → -(T + 1) ≤ b → a ≤ T + 1 → b ≤ T + 1 →
      IntervalIntegrable g volume a b := by
    intro a b ha hb ha' hb'
    refine ContinuousOn.intervalIntegrable ?_
    refine hcont.mono ?_
    intro x hx
    rw [hmem_wide]
    have hlow : -(T + 1) ≤ x := by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have hhigh : x ≤ T + 1 := by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.2]
      · rw [uIcc_of_ge h] at hx; linarith [hx.2]
    exact ⟨hlow, hhigh⟩
  have hsplit : (fun t : ℝ => ∫ τ in (-t)..t, g τ) =ᶠ[𝓝[>] T]
      (fun t : ℝ => (∫ τ in (-t)..(-T), g τ) + (∫ τ in (-T)..T, g τ) + (∫ τ in T..t, g τ)) := by
    filter_upwards [hle] with t ht
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hinter (-t) (-T) (by linarith [ht.2]) (by linarith [hT])
        (by linarith [ht.1]) (by linarith [hT]))
      (hinter (-T) T (by linarith [hT]) (by linarith [hT])
        (by linarith [hT]) (by linarith [hT]))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hinter (-t) T (by linarith [ht.2]) (by linarith [hT])
        (by linarith [ht.1]) (by linarith [hT]))
      (hinter T t (by linarith [hT]) (by linarith [hT])
        (by linarith [hT]) (by linarith [ht.2]))
    linarith [h1, h2]
  have hsmall : Tendsto (fun t : ℝ => C * |t - T|) (𝓝[>] T) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t - T) (𝓝[>] T) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => t - T) (𝓝 T) (𝓝 (T - T)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t : ℝ => |t - T|) (𝓝[>] T) (𝓝 0) := by
      have h4 : Tendsto (fun t : ℝ => |t - T|) (𝓝[>] T) (𝓝 |(0 : ℝ)|) :=
        (continuous_abs.tendsto 0).comp h1
      simpa using h4
    have h5 : Tendsto (fun t : ℝ => C * |t - T|) (𝓝[>] T) (𝓝 (C * 0)) := h3.const_mul C
    simpa using h5
  have hzeroleft : Tendsto (fun t : ℝ => ∫ τ in (-t)..(-T), g τ) (𝓝[>] T) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hsmall)
    · filter_upwards with t
      exact norm_nonneg _
    · filter_upwards [hle] with t ht
      have hb : ∀ τ ∈ uIoc (-t) (-T), ‖g τ‖ ≤ C := by
        intro τ hτ
        refine hbound τ ?_
        rw [hmem_wide]
        rw [uIoc_of_le (by linarith [ht.1] : -t ≤ -T)] at hτ
        exact ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, hT]⟩
      have hb' := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have habs : |(-T) - (-t)| = |t - T| := by
        rw [show -T - -t = t - T by ring]
      rwa [habs] at hb'
  have hzeroright : Tendsto (fun t : ℝ => ∫ τ in T..t, g τ) (𝓝[>] T) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hsmall)
    · filter_upwards with t
      exact norm_nonneg _
    · filter_upwards [hle] with t ht
      have hb : ∀ τ ∈ uIoc T t, ‖g τ‖ ≤ C := by
        intro τ hτ
        refine hbound τ ?_
        rw [hmem_wide]
        rw [uIoc_of_le (by linarith [ht.1] : T ≤ t)] at hτ
        exact ⟨by linarith [hτ.1, hT], by linarith [hτ.2, ht.2]⟩
      exact intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hmiddle : Tendsto (fun _ : ℝ => ∫ τ in (-T)..T, g τ) (𝓝[>] T)
      (𝓝 (∫ τ in (-T)..T, g τ)) := tendsto_const_nhds
  exact Tendsto.congr' hsplit.symm (by
    have h := (hzeroleft.add hmiddle).add hzeroright
    simpa only [zero_add, add_zero] using h)


/-- Transport of a limit along the height reflection. -/
theorem tendsto_reflect_iff {F : ℝ → ℝ} {A T : ℝ} :
    Tendsto F (Filter.map (fun t : ℝ => -t) (𝓝[>] T)) (𝓝 A) ↔
      Tendsto (fun t : ℝ => F (-t)) (𝓝[>] T) (𝓝 A) := by
  constructor
  · intro h
    exact h.comp (Filter.tendsto_map (f := fun t : ℝ => -t))
  · intro h
    show Filter.map F (Filter.map (fun t : ℝ => -t) (𝓝[>] T)) ≤ 𝓝 A
    rw [Filter.map_map]
    exact h

/-- Negation maps the right filter at `T` to the left filter at `-T`. -/
theorem tendsto_neg_nhdsGT {T : ℝ} :
    Tendsto (fun t : ℝ => -t) (𝓝[>] T) (𝓝[<] (-T)) := by
  have h1 : Tendsto (fun t : ℝ => -t) (𝓝 T) (𝓝 (-T)) :=
    (continuousAt_id.neg).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 : T < t := ht
  show -t < -T
  linarith

/-- The right limit of the three-segment contour argument at a positive height. -/
theorem exists_argument_limit576 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    ∃ A : ℝ, Tendsto (argument576 χ) (𝓝[>] T) (𝓝 A) := by
  classical
  have hLdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hne
  have hLcont : Continuous (DirichletCharacter.LFunction χ) := hLdiff.continuous
  have hderiv_cont : Continuous (deriv (DirichletCharacter.LFunction χ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hLdiff.analyticAt z).deriv).continuousAt
  set s : Finset ℂ := ((LZeros_finite χ (T + 2)).toFinset).filter (fun ρ => 1 / 2 ≤ ρ.re) with hsdef
  have hs_mem : ∀ ρ ∈ s, ρ ∈ (LZeros_finite χ (T + 2)).toFinset :=
    fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hs_zero : ∀ ρ ∈ s, DirichletCharacter.LFunction χ ρ = 0 :=
    fun ρ hρ => ((LZeros_finite χ (T + 2)).mem_toFinset.mp (hs_mem ρ hρ)).1
  have hs_re : ∀ ρ ∈ s, 1 / 2 ≤ ρ.re := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hs_re1 : ∀ ρ ∈ s, ρ.re < 1 :=
    fun ρ hρ => ((LZeros_finite χ (T + 2)).mem_toFinset.mp (hs_mem ρ hρ)).2.2.1
  have hnotop : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro ρ hρ htop
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
      fun z _ => hLdiff.analyticAt z
    have heq : DirichletCharacter.LFunction χ 2 = 0 := by
      have h := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ ρ) hev
      simpa using h (Set.mem_univ (2 : ℂ))
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num) heq
  have hex : ∀ ρ : ℂ, ∃ (m : ℕ) (g : ℂ → ℂ), ρ ∈ s →
      (AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] ρ, logDeriv (DirichletCharacter.LFunction χ) z
          = (m : ℂ) / (z - ρ) + logDeriv g z) := by
    intro ρ
    by_cases hρ : ρ ∈ s
    · obtain ⟨m, g, h1, h2, h3⟩ :=
        exists_logDeriv_factor576' (hLdiff.analyticAt ρ) (hnotop ρ (hs_zero ρ hρ))
      exact ⟨m, g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun _ => 1, fun h => absurd h hρ⟩
  choose m gm hm using hex
  have hcover : ∀ (S : ℝ), |S| ≤ T → ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → |z.im - S| ≤ 1 / 2 →
      DirichletCharacter.LFunction χ z = 0 → z ∈ s := by
    intro S hS z hz1 hz2 hzim hz0
    have him2 : |z.im| ≤ T + 2 := by
      have h1 : z.im = (z.im - S) + S := by ring
      have h2 : |(z.im - S) + S| ≤ |z.im - S| + |S| := abs_add_le _ _
      rw [h1]
      linarith
    refine Finset.mem_filter.mpr ⟨?_, hz1⟩
    refine (LZeros_finite χ (T + 2)).mem_toFinset.mpr ⟨hz0, by linarith, ?_, him2⟩
    by_contra hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
      (not_lt.mp hge) hz0
  have hshift_plus : Tendsto (fun t : ℝ => t - T) (𝓝[>] T) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => t - T) (𝓝 T) (𝓝 (T - T)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : T < t := ht
      have h2 : (0 : ℝ) < t - T := by linarith
      exact h2
  have hshift_minus : Tendsto (fun h : ℝ => h + T) (𝓝[<] (-T)) (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun h : ℝ => h + T) (𝓝 (-T)) (𝓝 (-T + T)) :=
        (continuousAt_id.add continuousAt_const).tendsto
      rw [neg_add_cancel] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have h1 : h < -T := hh
      have h2 : h + T < 0 := by linarith
      exact h2
  have hpole_plus : ∀ ρ ∈ s, ∃ A : ℝ, Tendsto (fun t : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
      -(((m ρ : ℝ)) * ((t - ρ.im) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2))))
      (𝓝[>] T) (𝓝 A) := by
    intro ρ hρ
    by_cases him : ρ.im = T
    · have hker : ∃ W : ℝ, Tendsto (fun eps : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
          -(((m ρ : ℝ)) * (eps / ((σ - ρ.re) ^ 2 + eps ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 W) := by
        rcases lt_or_eq_of_le (hs_re ρ hρ) with hlt | heq
        · exact ⟨_, tendsto_pole_integral_interior hlt (by linarith [hs_re1 ρ hρ])⟩
        · rw [← heq]
          exact ⟨_, tendsto_pole_integral_edge_left (by norm_num)⟩
      obtain ⟨W, hW⟩ := hker
      refine ⟨W, ?_⟩
      have h := hW.comp hshift_plus
      simpa [him, Function.comp_def] using h
    · set dd : ℝ := |T - ρ.im| with hdd
      have hddpos : 0 < dd := by
        rw [hdd, abs_pos]
        exact sub_ne_zero.mpr (Ne.symm him)
      have hδ'pos : 0 < min (1 / 2 : ℝ) (dd / 2) := lt_min (by norm_num) (by positivity)
      have hcont : ContinuousOn (fun p : ℝ × ℝ => -(((m ρ : ℝ)) *
          ((p.1 - ρ.im) / ((p.2 - ρ.re) ^ 2 + (p.1 - ρ.im) ^ 2))))
          (Icc (T - min (1 / 2 : ℝ) (dd / 2)) (T + min (1 / 2 : ℝ) (dd / 2)) ×ˢ
            uIcc (1 / 2 : ℝ) 2) := by
        refine ContinuousOn.neg (ContinuousOn.mul continuousOn_const ?_)
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro p hp
        have hlt : |p.1 - T| ≤ min (1 / 2 : ℝ) (dd / 2) := by
          rw [abs_le]
          exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have hge : dd / 2 ≤ |p.1 - ρ.im| := by
          have h2 : |T - ρ.im| ≤ |p.1 - ρ.im| + |p.1 - T| := by
            have heq : T - ρ.im = (p.1 - ρ.im) - (p.1 - T) := by ring
            rw [heq]
            exact abs_sub _ _
          have h3 : min (1 / 2 : ℝ) (dd / 2) ≤ dd / 2 := min_le_right _ _
          rw [hdd] at *
          linarith
        have hpos : 0 < |p.1 - ρ.im| := by linarith [hddpos]
        have hsq : 0 < (p.1 - ρ.im) ^ 2 := by rw [← sq_abs]; exact pow_pos hpos 2
        have hsq2 : 0 ≤ (p.2 - ρ.re) ^ 2 := sq_nonneg _
        exact (by linarith : 0 < (p.2 - ρ.re) ^ 2 + (p.1 - ρ.im) ^ 2).ne'
      exact ⟨_, (continuousAt_integral_of_continuousOn hδ'pos hcont).tendsto.mono_left
        nhdsWithin_le_nhds⟩
  have hpole_minus : ∀ ρ ∈ s, ∃ A : ℝ, Tendsto (fun h : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
      -(((m ρ : ℝ)) * ((h - ρ.im) / ((σ - ρ.re) ^ 2 + (h - ρ.im) ^ 2))))
      (Filter.map (fun t : ℝ => -t) (𝓝[>] T)) (𝓝 A) := by
    intro ρ hρ
    by_cases him : ρ.im = -T
    · have hker : ∃ W : ℝ, Tendsto (fun eps : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
          -(((m ρ : ℝ)) * (eps / ((σ - ρ.re) ^ 2 + eps ^ 2)))) (𝓝[<] (0 : ℝ)) (𝓝 W) := by
        rcases lt_or_eq_of_le (hs_re ρ hρ) with hlt | heq
        · exact ⟨_, tendsto_pole_integral_interior_left hlt (by linarith [hs_re1 ρ hρ])⟩
        · rw [← heq]
          exact ⟨_, tendsto_pole_integral_edge_left' (by norm_num)⟩
      obtain ⟨W, hW⟩ := hker
      have hleft : Tendsto (fun h : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
          -(((m ρ : ℝ)) * ((h + T) / ((σ - ρ.re) ^ 2 + (h + T) ^ 2))))
          (𝓝[<] (-T)) (𝓝 W) := by
        have h := hW.comp hshift_minus
        simpa [Function.comp_def] using h
      refine ⟨W, ?_⟩
      rw [tendsto_reflect_iff]
      have h := hleft.comp (tendsto_neg_nhdsGT (T := T))
      simpa [him, Function.comp_def] using h
    · set dd : ℝ := |-T - ρ.im| with hdd
      have hddpos : 0 < dd := by
        rw [hdd, abs_pos, sub_ne_zero]
        exact Ne.symm him
      have hδ'pos : 0 < min (1 / 2 : ℝ) (dd / 2) := lt_min (by norm_num) (by positivity)
      have hcont : ContinuousOn (fun p : ℝ × ℝ => -(((m ρ : ℝ)) *
          ((p.1 - ρ.im) / ((p.2 - ρ.re) ^ 2 + (p.1 - ρ.im) ^ 2))))
          (Icc (-T - min (1 / 2 : ℝ) (dd / 2)) (-T + min (1 / 2 : ℝ) (dd / 2)) ×ˢ
            uIcc (1 / 2 : ℝ) 2) := by
        refine ContinuousOn.neg (ContinuousOn.mul continuousOn_const ?_)
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro p hp
        have hlt : |p.1 - -T| ≤ min (1 / 2 : ℝ) (dd / 2) := by
          rw [abs_le]
          exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have hge : dd / 2 ≤ |p.1 - ρ.im| := by
          have h2 : |-T - ρ.im| ≤ |p.1 - ρ.im| + |p.1 - -T| := by
            have heq : -T - ρ.im = (p.1 - ρ.im) - (p.1 - -T) := by ring
            rw [heq]
            exact abs_sub _ _
          have h3 : min (1 / 2 : ℝ) (dd / 2) ≤ dd / 2 := min_le_right _ _
          rw [hdd] at *
          linarith
        have hpos : 0 < |p.1 - ρ.im| := by linarith [hddpos]
        have hsq : 0 < (p.1 - ρ.im) ^ 2 := by rw [← sq_abs]; exact pow_pos hpos 2
        have hsq2 : 0 ≤ (p.2 - ρ.re) ^ 2 := sq_nonneg _
        exact (by linarith : 0 < (p.2 - ρ.re) ^ 2 + (p.1 - ρ.im) ^ 2).ne'
      have hlT : Filter.map (fun t : ℝ => -t) (𝓝[>] T) ≤ 𝓝 (-T) :=
        (tendsto_neg_nhdsGT (T := T)).mono_right nhdsWithin_le_nhds
      exact ⟨_, (continuousAt_integral_of_continuousOn hδ'pos hcont).tendsto.mono_left hlT⟩
  have htube_plus : ∀ᶠ t : ℝ in 𝓝[>] T, |t - T| < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + 1 / 2), self_mem_nhdsWithin]
      with t ht htT
    rw [abs_lt]
    exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have htube_minus : ∀ᶠ h : ℝ in Filter.map (fun t : ℝ => -t) (𝓝[>] T), |h - -T| < 1 / 2 := by
    rw [Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + 1 / 2), self_mem_nhdsWithin]
      with t ht htT
    rw [abs_lt]
    exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  obtain ⟨Aplus, hAplus⟩ := exists_limit_horizontal_im (DirichletCharacter.LFunction χ) hLdiff
    (a := 1 / 2) (b := 2) (T := T) (δ := 1 / 2) (by norm_num) (by norm_num) s m gm
    (hcover T (abs_le.mpr ⟨by linarith, le_refl T⟩)) (fun ρ hρ => hm ρ hρ) (𝓝[>] T) nhdsWithin_le_nhds
    htube_plus hpole_plus
  obtain ⟨Aminus, hAminus⟩ := exists_limit_horizontal_im (DirichletCharacter.LFunction χ) hLdiff
    (a := 1 / 2) (b := 2) (T := -T) (δ := 1 / 2) (by norm_num) (by norm_num) s m gm
    (hcover (-T) (abs_le.mpr ⟨by linarith, by linarith⟩)) (fun ρ hρ => hm ρ hρ)
    (Filter.map (fun t : ℝ => -t) (𝓝[>] T))
    ((tendsto_neg_nhdsGT (T := T)).mono_right nhdsWithin_le_nhds) htube_minus hpole_minus
  have hminus' : Tendsto (fun t : ℝ => ∫ σ in (1 / 2 : ℝ)..2,
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) - (t : ℂ) * I)).im)
      (𝓝[>] T) (𝓝 Aminus) := by
    rw [tendsto_reflect_iff] at hAminus
    simpa [Complex.ofReal_neg, sub_eq_add_neg, neg_mul, mul_neg] using hAminus
  have hplus' : Tendsto (fun t : ℝ => ∫ σ in (2 : ℝ)..(1 / 2),
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I)).im)
      (𝓝[>] T) (𝓝 (-Aplus)) := by
    refine Tendsto.congr' (Eventually.of_forall fun t : ℝ => ?_) (hAplus.neg)
    dsimp only
    rw [intervalIntegral.integral_symm (a := (1 / 2 : ℝ)) (b := (2 : ℝ))]
  have hvert : Tendsto (fun t : ℝ => ∫ τ in (-t)..t,
      (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re) (𝓝[>] T)
      (𝓝 (∫ τ in (-T)..T,
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re)) := by
    have hne2 : ∀ τ : ℝ, DirichletCharacter.LFunction χ ((2 : ℂ) + (τ : ℂ) * I) ≠ 0 := by
      intro τ h0
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num) h0
    have hldcont : Continuous (fun τ : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)) := by
      refine Continuous.div (hderiv_cont.comp (by fun_prop)) (hLcont.comp (by fun_prop)) ?_
      intro τ
      exact hne2 τ
    have hcont_re : ContinuousOn (fun τ : ℝ =>
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re)
        (uIcc (-(T + 1)) (T + 1)) := (Complex.continuous_re.comp hldcont).continuousOn
    obtain ⟨C0, hC0⟩ := (isCompact_uIcc).exists_bound_of_continuousOn hcont_re
    exact tendsto_interval_symmetric (g := fun τ : ℝ =>
      (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re) hT
      (le_max_right C0 0) hcont_re (fun τ hτ => (hC0 τ hτ).trans (le_max_left C0 0))
  set Vh : Finset ℝ := (s.image (fun ρ => |ρ.im|)).filter (fun x => T < x) with hVh
  set V2 : Finset ℝ := Vh.image (fun x => (x - T) / 2) with hV2
  set δ0 : ℝ := if h : V2.Nonempty then min (1 / 2) (V2.min' h) else 1 / 2 with hδ0
  have hδ0pos : 0 < δ0 := by
    rw [hδ0]
    split_ifs with h
    · refine lt_min (by norm_num) ?_
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (V2.min'_mem h)
      have hx' := Finset.mem_filter.mp hx
      rw [← hxeq]
      linarith [hx'.2]
    · norm_num
  have hδ0le_half : δ0 ≤ 1 / 2 := by
    rw [hδ0]
    split_ifs with h
    · exact min_le_left _ _
    · norm_num
  have hδ0le : ∀ x ∈ V2, δ0 ≤ x := by
    intro x hx
    rw [hδ0]
    split_ifs with h
    · exact (min_le_right _ _).trans (V2.min'_le x hx)
    · exact absurd ⟨x, hx⟩ h
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] T,
      (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → z.im = t →
        DirichletCharacter.LFunction χ z ≠ 0) ∧
      (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → z.im = -t →
        DirichletCharacter.LFunction χ z ≠ 0) ∧
      T < t ∧ t < T + δ0 := by
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] T, t < T + δ0 := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + δ0)] with t ht
      exact ht.2
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht htT
    have ht1 : T < t := htT
    have htpos : 0 < t := by linarith
    have hzmem : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → |z.im| = t →
        DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz1 hz2 hzim hz0
      have him : |z.im| ≤ T + 2 := by rw [hzim]; linarith
      have hzs : z ∈ s := by
        refine Finset.mem_filter.mpr ⟨?_, hz1⟩
        refine (LZeros_finite χ (T + 2)).mem_toFinset.mpr ⟨hz0, by linarith, ?_, him⟩
        by_contra hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
          (not_lt.mp hge) hz0
      have hV : |z.im| ∈ Vh := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨z, hzs, rfl⟩, by rw [hzim]; exact htT⟩
      have h2 : (|z.im| - T) / 2 ∈ V2 := Finset.mem_image.mpr ⟨_, hV, rfl⟩
      have h3 := hδ0le _ h2
      rw [hzim] at h3
      linarith
    refine ⟨?_, ?_, htT, ht⟩
    · intro z hz1 hz2 hzim
      exact hzmem z hz1 hz2 (by rw [hzim, abs_of_pos htpos])
    · intro z hz1 hz2 hzim
      exact hzmem z hz1 hz2 (by rw [hzim, abs_neg, abs_of_pos htpos])
  have hident : argument576 χ =ᶠ[𝓝[>] T] fun t : ℝ => (1 / Real.pi) *
      ((∫ σ in (1 / 2 : ℝ)..2,
        (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) - (t : ℂ) * I)).im)
       + (∫ τ in (-t)..t,
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re)
       + (∫ σ in (2 : ℝ)..(1 / 2),
        (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I)).im)) := by
    filter_upwards [hgood] with t ht
    obtain ⟨hg1, hg2, ht1, ht2⟩ := ht
    have hI1 : IntervalIntegrable (fun σ : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) - (t : ℂ) * I)) volume (1 / 2) 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div
        (hderiv_cont.comp_continuousOn (by fun_prop)) (hLcont.comp_continuousOn (by fun_prop)) ?_
      intro σ hσ
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
      have hre : (((σ : ℂ) - (t : ℂ) * I)).re = σ := by simp
      have him : (((σ : ℂ) - (t : ℂ) * I)).im = -t := by simp
      have hne := hg2 _ (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2) him
      simpa [logDeriv] using hne
    have hI3 : IntervalIntegrable (fun σ : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I)) volume 2 (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div
        (hderiv_cont.comp_continuousOn (by fun_prop)) (hLcont.comp_continuousOn (by fun_prop)) ?_
      intro σ hσ
      rw [uIcc_comm, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
      have hre : (((σ : ℂ) + (t : ℂ) * I)).re = σ := by simp
      have him : (((σ : ℂ) + (t : ℂ) * I)).im = t := by simp
      have hne := hg1 _ (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2) him
      simpa [logDeriv] using hne
    have hI2 : IntervalIntegrable (fun τ : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)) volume (-t) t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div
        (hderiv_cont.comp_continuousOn (by fun_prop)) (hLcont.comp_continuousOn (by fun_prop)) ?_
      intro τ hτ
      have hne2 : DirichletCharacter.LFunction χ ((2 : ℂ) + (τ : ℂ) * I) ≠ 0 := by
        intro h0
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num) h0
      simpa [logDeriv] using hne2
    unfold argument576
    simp only [Complex.add_im, Complex.I_mul_im]
    rw [intervalIntegral_im hI1, intervalIntegral_re hI2, intervalIntegral_im hI3]
    try ring
  have hsum : Tendsto (fun t : ℝ =>
      (∫ σ in (1 / 2 : ℝ)..2,
        (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) - (t : ℂ) * I)).im)
      + (∫ τ in (-t)..t,
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re)
      + (∫ σ in (2 : ℝ)..(1 / 2),
        (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I)).im))
      (𝓝[>] T) (𝓝 (Aminus + (∫ τ in (-T)..T,
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re) + (-Aplus))) :=
    (hminus'.add hvert).add hplus'
  exact ⟨(1 / Real.pi) * (Aminus + (∫ τ in (-T)..T,
      (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (τ : ℂ) * I)).re) + (-Aplus)),
    Tendsto.congr' hident.symm (hsum.const_mul (1 / Real.pi))⟩

end Decomp576aWip

/-- LEAF. The contour argument has a finite limit from above at every positive
cutoff. Trudgian page 1 inclusive height convention and page 3 display 2.3.
This is endpoint regularity only and gives no bound for the limit.
-/
theorem argument_right_limit576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ A : ℝ, Tendsto (argument576 χ) (𝓝[>] T) (𝓝 A) := by
  exact Decomp576aWip.exists_argument_limit576 χ hne hT

/-- At heights tending down to T, neither horizontal segment contains a zero.
Trudgian page 1 inclusive cutoff and page 3 contour, using the proved zero finiteness.
-/
theorem eventually_good_height576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    ∀ᶠ (t : ℝ) in 𝓝[>] T, ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      DirichletCharacter.LFunction χ ((σ : ℂ) - (t : ℂ) * I) ≠ 0 := by
  classical
  let H : Finset ℝ := (LZeros_finite χ (T + 1)).toFinset.image (fun ρ => |ρ.im|)
  have hev : ∀ᶠ (t : ℝ) in 𝓝[>] T, ∀ s ∈ H, t ≠ s := by
    rw [Filter.eventually_all_finset]
    intro s hs
    by_cases h : T = s
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ne_of_gt (h ▸ ht)
    · exact eventually_ne_nhdsWithin h
  filter_upwards [hev, Ioo_mem_nhdsGT (show T < T + 1 by linarith)] with t ht htime
  intro σ hσ
  have ht0 : 0 < t := by linarith [htime.1]
  have nozero {z : ℂ} (hzre : z.re = σ) (hzim : |z.im| = t) :
      DirichletCharacter.LFunction χ z ≠ 0 := by
    by_cases hσ1 : 1 ≤ σ
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
        (by rw [hzre]; exact hσ1)
    · intro hz
      have hzmem : z ∈ LZeros χ (T + 1) := by
        refine ⟨hz, ?_, ?_, ?_⟩
        · rw [hzre]; linarith [hσ.1]
        · rw [hzre]; exact lt_of_not_ge hσ1
        · rw [hzim]; exact htime.2.le
      have hm : t ∈ H := by
        apply Finset.mem_image.mpr
        exact ⟨z, (LZeros_finite χ (T + 1)).mem_toFinset.mpr hzmem, hzim⟩
      exact ht t hm rfl
  constructor
  · apply nozero
    · simp
    · simp [abs_of_pos ht0]
  · apply nozero
    · simp
    · simp [abs_of_pos ht0]

namespace Convexity585
open Asymptotics
open LeanLab.BHP1997.Decomp560a LeanLab.BHP1997.Decomp530a Decomp576aWip

/-- The full Archimedean quotient has the exact conductor-free Rademacher bound.
Rademacher printed pages 197 and 198, Lemmas 1 and 2, displays 5.1 and 5.3.
The even case uses the ordinary Gamma ratio. The odd case uses its sharp
shift-zero tangent bound. Both parities retain the factor two pi.
-/
theorem gamma_factor_bound585 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs0 : -(1 / 2 : ℝ) ≤ s.re) (hs1 : s.re ≤ 1 / 2) :
    ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤
      (‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  have haux (Q : ℝ)
      (hg : ‖Complex.Gamma ((Q : ℂ) / 2 + (1 - s) / 2) /
          Complex.Gamma ((Q : ℂ) / 2 + s / 2)‖ ≤
        (‖s + 1‖ / 2) ^ (1 / 2 - s.re)) :
      ‖Complex.Gammaℝ ((Q : ℂ) + 1 - s) / Complex.Gammaℝ ((Q : ℂ) + s)‖ ≤
        (‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm,
      ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    rw [show -((Q : ℂ) + 1 - s) / 2 - (-((Q : ℂ) + s) / 2) = s - 1 / 2 by ring]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    rw [show (s - 1 / 2).re = s.re - 1 / 2 by simp]
    rw [show ((Q : ℂ) + 1 - s) / 2 = (Q : ℂ) / 2 + (1 - s) / 2 by ring,
      show ((Q : ℂ) + s) / 2 = (Q : ℂ) / 2 + s / 2 by ring]
    calc
      _ ≤ Real.pi ^ (s.re - 1 / 2) * (‖s + 1‖ / 2) ^ (1 / 2 - s.re) :=
        mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg Real.pi_pos.le _)
      _ = (‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
        rw [show s.re - 1 / 2 = -(1 / 2 - s.re) by ring,
          Real.rpow_neg Real.pi_pos.le]
        rw [show ‖s + 1‖ / (2 * Real.pi) = (‖s + 1‖ / 2) / Real.pi by ring,
          Real.div_rpow (by positivity) Real.pi_pos.le]
        ring
  have hi : χ⁻¹.Even ↔ χ.Even := by
    simp only [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', inv_eq_one]
  by_cases he : χ.Even
  · simp only [DirichletCharacter.gammaFactor, ite_eq_left he, ite_eq_left (hi.mpr he)]
    have hg := rademacher_gamma_ratio_proved 0 (by norm_num) s hs0 hs1
    have hh := haux 0 (by simpa [add_comm] using hg)
    simpa using hh
  · have hin : ¬χ⁻¹.Even := fun h => he (hi.mp h)
    simp only [DirichletCharacter.gammaFactor, ite_eq_right he, ite_eq_right hin]
    have hg := gammaRatio_tangent_bound (P := 1) (c := 0) (by norm_num) (by norm_num)
      (fun z hz => by
        have hh := gammaRatio_succ_left_edge_eq (Q := 0) (by norm_num) hz
        simpa using hh.le) s hs0 hs1
    have hh := haux 1 (by simpa [gammaRatio, add_comm] using hg)
    simpa only [Complex.ofReal_one, add_comm s 1, sub_add_eq_add_sub] using hh

/-- The primitive functional equation gives an exact norm identity on real part below one.
Rademacher printed pages 198 and 199, the equation preceding display 6.2.
The nonprincipal modulus restriction also handles the value at zero.
The proved Gauss sum norm supplies a root number of norm one.
-/
theorem primitive_norm_functional585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (s : ℂ) (hs : s.re < 1) :
    ‖χ.LFunction s‖ = (q : ℝ) ^ (1 / 2 - s.re) *
      ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ * ‖χ⁻¹.LFunction (1 - s)‖ := by
  have hN : q ≠ 1 := fun h => hne (DirichletCharacter.level_one' χ h)
  have hg : χ⁻¹.gammaFactor (1 - s) ≠ 0 := by
    classical
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have he := hχ.completedLFunction_one_sub (1 - s)
  simp only [sub_sub_cancel] at he
  have hright : χ⁻¹.completedLFunction (1 - s) =
      χ⁻¹.LFunction (1 - s) * χ⁻¹.gammaFactor (1 - s) := by
    exact ((eq_div_iff hg).mp
      (χ⁻¹.LFunction_eq_completed_div_gammaFactor (1 - s) (Or.inr hN))).symm
  have hval : χ.LFunction s = (q : ℂ) ^ (1 / 2 - s) * χ.rootNumber *
      (χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s) * χ⁻¹.LFunction (1 - s) := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr hN), he, hright]
    rw [show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring]
    ring
  rw [hval, norm_mul, norm_mul, norm_mul, rootNumber_norm χ hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
  simp

/-- Rademacher exact left boundary bound for primitive nonprincipal characters.
Printed page 199, display 6.2, including eta equal to one half.
The right boundary series majorant and exact Gamma quotient are proved inputs.
-/
theorem primitive_left_boundary585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (s : ℂ) (hs : s.re = -η) :
    ‖χ.LFunction s‖ ≤
      ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 + η) *
        (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
  have hfe := primitive_norm_functional585 χ hχ hne s (by rw [hs]; linarith)
  have hγ := gamma_factor_bound585 χ s (by rw [hs]; linarith) (by rw [hs]; linarith)
  have hL := LFunction_norm_le_zeta χ⁻¹ (s := 1 - s) (by simp [hs]; linarith)
  have hL' : ‖χ⁻¹.LFunction (1 - s)‖ ≤ (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
    simpa only [Complex.sub_re, Complex.one_re, hs, sub_neg_eq_add] using hL
  rw [hs, sub_neg_eq_add] at hfe hγ
  rw [hfe]
  calc
    _ ≤ (q : ℝ) ^ (1 / 2 + η) *
        ((‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 + η) *
          (riemannZeta ((1 + η : ℝ) : ℂ)).re) := by
      have hh := mul_le_mul hγ hL' (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ = ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ (1 / 2 + η) *
        (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
      rw [show (q : ℝ) * ‖s + 1‖ / (2 * Real.pi) =
          (q : ℝ) * (‖s + 1‖ / (2 * Real.pi)) by ring,
        Real.mul_rpow (Nat.cast_nonneg q) (by positivity)]
      ring

/-- Primitive nonprincipal L-functions have a proved linear exponential majorant on the whole working strip.
Rademacher printed page 195 display 3.1, the growth condition used on page 199.
The explicit derived budget is sixty-four times q squared times exp of twice
the absolute imaginary part. The positive half-plane bound and the
functional equation give this without a cited finite-order input.
-/
theorem primitive_strip_growth585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖χ.LFunction s‖ ≤ C * Real.exp (2 * |s.im|) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  have hright {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) (z : ℂ)
      (hz0 : 1 / 4 ≤ z.re) (hz1 : z.re ≤ 3 / 2) :
      ‖ψ.LFunction z‖ ≤ 4 * (q : ℝ) * (|z.im| + 2) := by
    have hzpos : 0 < z.re := by linarith
    have hn : ‖z‖ ≤ |z.im| + 2 := by
      have hh := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hzpos] at hh
      linarith
    have hh := LeanLab.PNTPort.DirichletZF.norm_LFunction_le hψ hzpos
    apply hh.trans
    rw [div_le_iff₀ hzpos]
    calc
      _ ≤ (q : ℝ) * (|z.im| + 2) := mul_le_mul_of_nonneg_left hn hq.le
      _ ≤ 4 * (q : ℝ) * (|z.im| + 2) * z.re := by
        have hh' := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * z.re by linarith)
          (show 0 ≤ (q : ℝ) * (|z.im| + 2) by positivity)
        nlinarith
  have hpoly (s : ℂ) (hs0 : -(1 / 2 : ℝ) ≤ s.re) (hs1 : s.re ≤ 3 / 2) :
      ‖χ.LFunction s‖ ≤ 4 * (q : ℝ) ^ 2 * (|s.im| + 4) ^ 2 := by
    by_cases hs : 1 / 4 ≤ s.re
    · have hh := hright hne s hs hs1
      apply hh.trans
      have hu := abs_nonneg s.im
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have ha : |s.im| + 2 ≤ (|s.im| + 4) ^ 2 := by nlinarith
      calc
        _ ≤ 4 * (q : ℝ) ^ 2 * (|s.im| + 2) := by gcongr
        _ ≤ _ := by gcongr
    · have hs' : s.re < 1 / 4 := lt_of_not_ge hs
      have hfe := primitive_norm_functional585 χ hχ hne s (by linarith)
      have hγ := gamma_factor_bound585 χ s hs0 (by linarith)
      have hqpow : (q : ℝ) ^ (1 / 2 - s.re) ≤ q :=
        Real.rpow_le_self_of_one_le hq1 (by linarith)
      have hn : ‖s + 1‖ ≤ |s.im| + 4 := by
        have hh := Complex.norm_le_abs_re_add_abs_im (s + 1)
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hh
        rw [abs_of_pos (by linarith : 0 < s.re + 1)] at hh
        linarith
      have hbase : ‖s + 1‖ / (2 * Real.pi) ≤ |s.im| + 4 :=
        (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hn
      have hγ' : ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤ |s.im| + 4 := by
        apply hγ.trans
        apply (Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans
        exact Real.rpow_le_self_of_one_le (by linarith [abs_nonneg s.im]) (by linarith)
      have hL := hright (inv_ne_one.mpr hne) (1 - s)
        (by simp only [Complex.sub_re, Complex.one_re]; linarith)
        (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      have hL' : ‖χ⁻¹.LFunction (1 - s)‖ ≤ 4 * (q : ℝ) * (|s.im| + 4) := by
        simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hL
        exact hL.trans (by nlinarith)
      rw [hfe]
      calc
        _ ≤ (q : ℝ) * (|s.im| + 4) * (4 * (q : ℝ) * (|s.im| + 4)) := by gcongr
        _ = _ := by ring
  refine ⟨64 * (q : ℝ) ^ 2, by positivity, ?_⟩
  intro s hs0 hs1
  have hu : 0 ≤ |s.im| := abs_nonneg _
  have he : |s.im| + 4 ≤ 4 * Real.exp |s.im| := by
    have hh := Real.add_one_le_exp |s.im|
    linarith
  have he2 : (|s.im| + 4) ^ 2 ≤ 16 * Real.exp (2 * |s.im|) := by
    calc
      _ ≤ (4 * Real.exp |s.im|) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr he
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  apply (hpoly s hs0 hs1).trans
  calc
    _ ≤ 4 * (q : ℝ) ^ 2 * (16 * Real.exp (2 * |s.im|)) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    _ = _ := by ring

/-- LEAF. The exact variable norm envelope follows from both boundary bounds and linear exponential growth.
Rademacher printed page 195, Theorem 2 display 3.4, specialized to the L-function strip.
A supporting line for t times arctan t corrects the variable-power modulus loss.
Its exponential is at most one everywhere and equals one at the target point.
Mathlib Phragmen-Lindelof then supplies the closed-strip bound.
-/
theorem weighted_strip_bound585 {η K A C B : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 < K) (_hA : 0 < A)
    (hC : 0 < C) (hB : 0 < B) (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo (-η) (1 + η)))
    (hg : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 + η → ‖f s‖ ≤ C * Real.exp (B * |s.im|))
    (hl : ∀ s : ℂ, s.re = -η → ‖f s‖ ≤ A * (K * ‖s + 1‖) ^ (1 / 2 + η))
    (hr : ∀ s : ℂ, s.re = 1 + η → ‖f s‖ ≤ A)
    (s0 : ℂ) (hs0 : -η ≤ s0.re) (hs1 : s0.re ≤ 1 + η) :
    ‖f s0‖ ≤ A * (K * ‖s0 + 1‖) ^ ((1 + η - s0.re) / 2) := by
  let b : ℝ := 1 + η
  let τ : ℝ := s0.im / (1 + s0.re)
  let α : ℝ := -(τ ^ 2 / (1 + τ ^ 2))
  let β : ℝ := Real.arctan τ + τ / (1 + τ ^ 2)
  let m : ℂ → ℂ := fun s => ((K : ℂ) * (s + 1)) ^ ((s - (b : ℂ)) / 2) *
    Complex.exp (((α : ℂ) * (s + 1) - I * (β : ℂ) * s) / 2)
  have hX {s : ℂ} (hs : -η ≤ s.re) : 0 < 1 + s.re := by linarith
  have hbase {s : ℂ} (hs : -η ≤ s.re) : 0 < K * ‖s + 1‖ := by
    apply mul_pos hK
    apply norm_pos_iff.mpr
    apply Complex.ne_zero_of_re_pos
    simpa [add_comm] using hX hs
  have hnorm (s : ℂ) (hs : -η ≤ s.re) :
      ‖m s‖ = (K * ‖s + 1‖) ^ ((s.re - b) / 2) *
        Real.exp ((α * (1 + s.re) + β * s.im - s.im * Real.arctan (s.im / (1 + s.re))) / 2) := by
    have harg : Complex.arg ((K : ℂ) * (s + 1)) = Real.arctan (s.im / (1 + s.re)) := by
      rw [Complex.arg_real_mul _ hK]
      have hh : |Complex.arg (s + 1)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [add_comm] using hX hs))
      have ht := Real.arctan_tan (abs_lt.mp hh).1 (abs_lt.mp hh).2
      rw [Complex.tan_arg] at ht
      simpa [add_comm] using ht.symm
    have hn : (K : ℂ) * (s + 1) ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hK.ne')
      (Complex.ne_zero_of_re_pos (by simpa [add_comm] using hX hs))
    have he1 : ((s - (b : ℂ)) / 2).re = (s.re - b) / 2 := by simp
    have he2 : ((s - (b : ℂ)) / 2).im = s.im / 2 := by simp
    have he3 : (((α : ℂ) * (s + 1) - I * (β : ℂ) * s) / 2).re =
        (α * (1 + s.re) + β * s.im) / 2 := by
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
      ring
    dsimp only [m]
    rw [norm_mul, Complex.norm_cpow_of_ne_zero hn, harg, he1, he2,
      Complex.norm_exp, he3, norm_mul, Complex.norm_of_nonneg hK.le]
    have he : (α * (1 + s.re) + β * s.im - s.im * Real.arctan (s.im / (1 + s.re))) / 2 =
        (α * (1 + s.re) + β * s.im) / 2 - Real.arctan (s.im / (1 + s.re)) * (s.im / 2) := by ring
    rw [he, Real.exp_sub]
    ring
  have hE (s : ℂ) (hs : -η ≤ s.re) :
      α * (1 + s.re) + β * s.im - s.im * Real.arctan (s.im / (1 + s.re)) ≤ 0 := by
    have hh := arctan_supporting_line τ (s.im / (1 + s.re))
    change α + β * (s.im / (1 + s.re)) ≤
      (s.im / (1 + s.re)) * Real.arctan (s.im / (1 + s.re)) at hh
    have hh' := mul_le_mul_of_nonneg_right hh (hX hs).le
    have he1 : (α + β * (s.im / (1 + s.re))) * (1 + s.re) =
        α * (1 + s.re) + β * s.im := by field_simp [(hX hs).ne']
    have he2 : (s.im / (1 + s.re)) * Real.arctan (s.im / (1 + s.re)) * (1 + s.re) =
        s.im * Real.arctan (s.im / (1 + s.re)) := by field_simp [(hX hs).ne']
    linarith
  have hE0 : α * (1 + s0.re) + β * s0.im - s0.im * Real.arctan (s0.im / (1 + s0.re)) = 0 := by
    have ht : τ * (1 + s0.re) = s0.im := div_mul_cancel₀ _ (hX hs0).ne'
    change α * (1 + s0.re) + β * s0.im - s0.im * Real.arctan τ = 0
    have he : α + β * τ - τ * Real.arctan τ = 0 := by
      dsimp [α, β]
      field_simp
      ring
    calc
      _ = (α + β * τ - τ * Real.arctan τ) * (1 + s0.re) := by rw [← ht]; ring
      _ = 0 := by rw [he, zero_mul]
  have hml (s : ℂ) (hs : -η ≤ s.re) :
      ‖m s‖ ≤ (K * ‖s + 1‖) ^ ((s.re - b) / 2) := by
    rw [hnorm s hs]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (Real.exp_le_one_iff.mpr (by linarith [hE s hs]))
  let M : ℝ := 1 + (K * (1 - η))⁻¹
  have hlow : 0 < K * (1 - η) := mul_pos hK (by linarith)
  have hM : 0 < M := by dsimp [M]; positivity
  have hmb (s : ℂ) (hsl : -η ≤ s.re) (hsu : s.re ≤ b) : ‖m s‖ ≤ M := by
    have he0 : (s.re - b) / 2 ≤ 0 := by linarith
    have he1 : -(1 : ℝ) ≤ (s.re - b) / 2 := by dsimp [b]; linarith
    have hbaselow : K * (1 - η) ≤ K * ‖s + 1‖ := by
      have hh := Complex.abs_re_le_norm (s + 1)
      rw [abs_of_pos (by simpa [add_comm] using hX hsl)] at hh
      apply mul_le_mul_of_nonneg_left _ hK.le
      simp only [Complex.add_re, Complex.one_re] at hh
      linarith
    by_cases hb : 1 ≤ K * ‖s + 1‖
    · have hh := Real.rpow_le_one_of_one_le_of_nonpos hb he0
      exact (hml s hsl).trans (hh.trans (by dsimp [M]; linarith [inv_nonneg.mpr hlow.le]))
    · have hh := Real.rpow_le_rpow_of_exponent_ge (hbase hsl) (le_of_not_ge hb) he1
      rw [Real.rpow_neg_one] at hh
      have hi := inv_anti₀ hlow hbaselow
      exact (hml s hsl).trans (hh.trans (hi.trans (by dsimp [M]; linarith)))
  have hmd : DiffContOnCl ℂ m (Complex.re ⁻¹' Ioo (-η) b) := by
    apply DifferentiableOn.diffContOnCl
    intro s hs
    have hcl : closure (Complex.re ⁻¹' Ioo (-η) b) ⊆ Complex.re ⁻¹' Icc (-η) b :=
      closure_minimal (by intro z hz; exact ⟨hz.1.le, hz.2.le⟩)
        (isClosed_Icc.preimage Complex.continuous_re)
    have hsr := (hcl hs).1
    have hp : (K : ℂ) * (s + 1) ∈ Complex.slitPlane := by
      apply Or.inl
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.one_re, zero_mul, sub_zero]
      exact mul_pos hK (by linarith [hX hsr])
    change DifferentiableWithinAt ℂ (fun s : ℂ =>
      ((K : ℂ) * (s + 1)) ^ ((s - (b : ℂ)) / 2) *
        Complex.exp (((α : ℂ) * (s + 1) - I * (β : ℂ) * s) / 2)) _ s
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) hp
    · fun_prop
  let F : ℂ → ℂ := fun s => m s * f s
  have hFd : DiffContOnCl ℂ F (Complex.re ⁻¹' Ioo (-η) b) := by
    simpa only [F, b, smul_eq_mul] using hmd.smul hf
  have hFg (s : ℂ) (hsl : -η ≤ s.re) (hsu : s.re ≤ b) :
      ‖F s‖ ≤ (M * C) * Real.exp (B * |s.im|) := by
    dsimp only [F]
    rw [norm_mul]
    exact (mul_le_mul (hmb s hsl hsu) (hg s hsl hsu) (norm_nonneg _) hM.le).trans_eq (by ring)
  have hFl (s : ℂ) (hs : s.re = -η) : ‖F s‖ ≤ A := by
    have hb0 := hbase (s := s) (by rw [hs])
    have hm' := hml s (by rw [hs])
    have hpow : (s.re - b) / 2 = -(1 / 2 + η) := by dsimp [b]; rw [hs]; ring
    rw [hpow] at hm'
    have hp : (K * ‖s + 1‖) ^ (-(1 / 2 + η)) * (K * ‖s + 1‖) ^ (1 / 2 + η) = 1 := by
      rw [← Real.rpow_add hb0, neg_add_cancel, Real.rpow_zero]
    change ‖m s * f s‖ ≤ A
    rw [norm_mul]
    calc
      _ ≤ (K * ‖s + 1‖) ^ (-(1 / 2 + η)) * (A * (K * ‖s + 1‖) ^ (1 / 2 + η)) :=
        mul_le_mul hm' (hl s hs) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
      _ = A * ((K * ‖s + 1‖) ^ (-(1 / 2 + η)) * (K * ‖s + 1‖) ^ (1 / 2 + η)) := by ring
      _ = A := by rw [hp, mul_one]
  have hFr (s : ℂ) (hs : s.re = b) : ‖F s‖ ≤ A := by
    have hm' := hml s (by dsimp [b] at hs; linarith)
    rw [hs, sub_self, zero_div, Real.rpow_zero] at hm'
    change ‖m s * f s‖ ≤ A
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hm' (norm_nonneg _)).trans (by simpa only [one_mul] using hr s hs)
  have hd : 0 < b - -η := by dsimp [b]; linarith
  let c : ℝ := (Real.pi / (b - -η)) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hclt : c < Real.pi / (b - -η) := by dsimp [c]; have := div_pos Real.pi_pos hd; linarith
  have he : ∀ᶠ t : ℝ in atTop, t ≤ Real.exp (c * t) := by
    have hh := (isLittleO_rpow_exp_pos_mul_atTop (1 : ℝ) hc).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hh] with t ht
    simp only [Real.rpow_one, Real.norm_eq_abs, Real.abs_exp, one_mul] at ht
    exact (le_abs_self t).trans ht
  have hbound : ∃ d < Real.pi / (b - -η), ∃ E : ℝ,
      F =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-η) b)]
        fun z => Real.exp (E * Real.exp (d * |z.im|)) := by
    refine ⟨c, hclt, B, Asymptotics.IsBigO.of_bound (M * C) ?_⟩
    have he' : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop,
        |z.im| ≤ Real.exp (c * |z.im|) := tendsto_comap.eventually he
    have hs' : ∀ᶠ z : ℂ in 𝓟 (Complex.re ⁻¹' Ioo (-η) b), z.re ∈ Ioo (-η) b :=
      Filter.eventually_principal.mpr (by intro z hz; exact hz)
    filter_upwards [he'.filter_mono inf_le_left, hs'.filter_mono inf_le_right] with z hz hs
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact (hFg z hs.1.le hs.2.le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hB.le))
        (mul_pos hM hC).le)
  have hmax := PhragmenLindelof.vertical_strip hFd hbound hFl hFr hs0 hs1
  have hm0 : ‖m s0‖ = (K * ‖s0 + 1‖) ^ ((s0.re - b) / 2) := by
    rw [hnorm s0 hs0, hE0, zero_div, Real.exp_zero, mul_one]
  change ‖m s0 * f s0‖ ≤ A at hmax
  rw [norm_mul, hm0] at hmax
  rw [show (1 + η - s0.re) / 2 = -((s0.re - b) / 2) by dsimp [b]; ring,
    Real.rpow_neg (hbase hs0).le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (hbase hs0) _)).mpr (by nlinarith)

end Convexity585

/-- LEAF. Rademacher 1959 Theorem 3, printed page 199,
the unnumbered display following 6.2. The positive-eta range matches the source.
Trudgian page 8, display 4.6, cites this same bound.
The Gamma quotient, primitive strip growth and exact supporting-line
interpolation are proved here. No cited analytic premise remains.
This is a modulus bound only, with no Jensen count or contour argument.
-/
theorem primitive_convexity576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (s : ℂ)
    (hs0 : -η ≤ s.re) (hs1 : s.re ≤ 1 + η) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      ((q : ℝ) * ‖s + 1‖ / (2 * Real.pi)) ^ ((1 + η - s.re) / 2) *
        (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
  obtain ⟨C, hC, hg⟩ := Convexity585.primitive_strip_growth585 χ hχ hne
  let K : ℝ := (q : ℝ) / (2 * Real.pi)
  let A : ℝ := (riemannZeta ((1 + η : ℝ) : ℂ)).re
  have hK : 0 < K := by dsimp [K]; have : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q); positivity
  have hA : 0 < A := by
    have hz : χ.LFunction ((1 + η : ℝ) : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by simp; linarith)
    have hh := Decomp576aWip.LFunction_norm_le_zeta χ (s := ((1 + η : ℝ) : ℂ)) (by simp; linarith)
    exact (norm_pos_iff.mpr hz).trans_le (by simpa [A] using hh)
  have he (z : ℂ) : K * ‖z + 1‖ = (q : ℝ) * ‖z + 1‖ / (2 * Real.pi) := by dsimp [K]; ring
  have hl : ∀ z : ℂ, z.re = -η → ‖χ.LFunction z‖ ≤ A * (K * ‖z + 1‖) ^ (1 / 2 + η) := by
    intro z hz
    rw [he, mul_comm A]
    exact Convexity585.primitive_left_boundary585 χ hχ hne hη0 hη1 z hz
  have hr : ∀ z : ℂ, z.re = 1 + η → ‖χ.LFunction z‖ ≤ A := by
    intro z hz
    have hh := Decomp576aWip.LFunction_norm_le_zeta χ (s := z) (by rw [hz]; linarith)
    simpa only [hz] using hh
  have hf : DiffContOnCl ℂ (DirichletCharacter.LFunction χ)
      (Complex.re ⁻¹' Ioo (-η) (1 + η)) :=
    (DirichletCharacter.differentiable_LFunction hne).differentiableOn.diffContOnCl
  have hh := Convexity585.weighted_strip_bound585 hη0 hη1 hK hA hC (by norm_num : (0 : ℝ) < 2)
    (DirichletCharacter.LFunction χ) hf (fun z hz0 hz1 => hg z (by linarith) (by linarith))
    hl hr s hs0 hs1
  apply hh.trans_eq
  rw [he]
  ring

/-- The Jensen mass budget now follows without a cited convexity premise.
Trudgian pages 7 to 9, displays 4.4 to 4.9 and 4.12.
The centre recurrence remains explicit. Rademacher Theorem 3 is proved above.
-/
theorem jensen_mass_unconditional585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|) (N : ℕ → ℕ) (hN : StrictMono N)
    (hcentre : Tendsto (fun k =>
      (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ^ N k).re /
        ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I)‖ ^ N k)
      atTop (𝓝 1))
 :
    ∀ ε > 0, ∀ᶠ k in atTop,
      jensenMass576 χ T (N k) ≤ 0.25 * Real.log ((q : ℝ) * |T|) + 6 + ε := by
  exact jensen_mass_bound576 χ hχ hne hT N hN hcentre
    (fun η hη0 hη1 s hs0 hs1 => primitive_convexity576 χ hχ hne hη0 hη1 s hs0 hs1)

/-- A single good horizontal segment has the derived loose budget.
Trudgian pages 4 to 9, displays 2.8, 3.9 and 4.2 to 4.12.
CONDITIONAL ON horizontal_of_jensen576. The Jensen mass and convexity inputs are proved.
-/
theorem horizontal_bound576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ |T|)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |horizontal576 χ T| ≤ 0.25 * Real.log ((q : ℝ) * |T|) + 7.5 := by
  have hz : DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + (T : ℂ) * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num)
  obtain ⟨N, hN, hcentre⟩ := Decomp576c.rosser_power_sequence576 hz
  have hm := jensen_mass_bound576 χ hχ hne hT N hN hcentre
    (fun η hη0 hη1 s hs0 hs1 => primitive_convexity576 χ hχ hne hη0 hη1 s hs0 hs1)
  have h := horizontal_of_jensen576 χ hχ hne hT hgood N hN hcentre hm
  convert h using 1 <;> ring

/-- The good-height contour bound adds the two horizontal budgets and the vertical budget.
Trudgian pages 3 to 9, displays 2.3 and 4.12.
CONDITIONAL ON horizontal_of_jensen576. The Jensen mass and vertical inputs are proved.
-/
theorem argument_good_bound576 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0 ∧
      DirichletCharacter.LFunction χ ((σ : ℂ) - (T : ℂ) * I) ≠ 0) :
    |argument576 χ T| ≤ 0.5 * Real.log ((q : ℝ) * T) + 15.7 := by
  have ht0 : 0 < T := by linarith
  have hplus := horizontal_bound576 χ hχ hne
    (by simpa [abs_of_pos ht0] using hT) (fun σ hσ => (hgood σ hσ).1)
  have hminus := horizontal_bound576 χ hχ hne
    (T := -T) (by simpa [abs_of_pos ht0] using hT) (by
      intro σ hσ
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using (hgood σ hσ).2)
  have hv := vertical_bound576 χ hT
  rw [argument_segments576]
  have htri := (abs_add_le (-horizontal576 χ (-T) + vertical576 χ T)
    (horizontal576 χ T)).trans
      (add_le_add (abs_add_le (-horizontal576 χ (-T)) (vertical576 χ T)) (le_refl _))
  simp only [abs_neg] at htri
  simp only [abs_of_pos ht0, abs_neg] at hplus hminus
  linarith

/-- The argument estimate passes to any genuine finite right limit.
Trudgian page 1 inclusive cutoff and pages 4 to 9, displays 2.8 and 4.12.
CONDITIONAL ON the three power-Jensen inputs. The convergence premise can be
supplied by the existing primitive_count_identity370 when integrating the supply.
-/
theorem argument_bound_of_limit576 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T)
    {A : ℝ} (hA : Tendsto (argument576 χ) (𝓝[>] T) (𝓝 A)) :
    |Filter.limUnder (𝓝[>] T) (argument576 χ)| ≤ 0.5 * Real.log (q * T) + 15.7 := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ht0 : 0 < T := by linarith
  have hbudget : Tendsto (fun t : ℝ => 0.5 * Real.log ((q : ℝ) * t) + 15.7)
      (𝓝[>] T) (𝓝 (0.5 * Real.log ((q : ℝ) * T) + 15.7)) := by
    have hc : ContinuousAt (fun t : ℝ => 0.5 * Real.log ((q : ℝ) * t) + 15.7) T := by
      have hmul : ContinuousAt (fun t : ℝ => (q : ℝ) * t) T :=
        continuousAt_const.mul continuousAt_id
      exact (continuousAt_const.mul (hmul.log (mul_ne_zero hq.ne' ht0.ne'))).add continuousAt_const
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : |A| ≤ 0.5 * Real.log ((q : ℝ) * T) + 15.7 := by
    apply le_of_tendsto_of_tendsto hA.abs hbudget
    filter_upwards [eventually_good_height576 χ hne hT, self_mem_nhdsWithin] with t ht htT
    exact argument_good_bound576 χ hχ hne (hT.trans (le_of_lt htT)) ht
  rw [hA.limUnder_eq]
  exact hbound


/-- The exact independent supply for primitive_argument_bound370, with the contour
expanded through argument576. Trudgian pages 4 to 9, displays 2.8 and 4.12.
CONDITIONAL ON the four smaller analytic leaves above. No zero-count estimate is used.
-/
theorem primitive_argument_bound576 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    |Filter.limUnder (𝓝[>] T) (argument576 χ)| ≤ 0.5 * Real.log (q * T) + 15.7 := by
  obtain ⟨A, hA⟩ := argument_right_limit576 χ hχ hne hT
  exact argument_bound_of_limit576 χ hχ hne hT hA


/-! ### Continuous phases and finite Jensen weights
Trudgian pages 3 to 7. These helpers use no open analytic leaf.
-/

namespace Backlund585
open MeromorphicOn Metric

/-- A nonzero continuous complex curve on a closed real interval has a continuous logarithm with a prescribed endpoint value.
Trudgian page 4, the continuous argument used before display 2.8.
The anchor is any point of the interval. Mathlib supplies the covering lift.
-/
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


/-- LEAF. A zero-free horizontal L-function segment has a continuous lifted phase with the power cosine formula.
Trudgian pages 3 and 4, displays 2.3 and 2.7 to 2.8.
The phase is anchored to the principal argument at real part two.
Its oriented endpoint difference is exactly horizontal576 times pi.
-/
theorem horizontal_phase_lift585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (1 / 2 : ℝ) 2) ∧
      θ 2 = Complex.arg (DirichletCharacter.LFunction χ ((2 : ℂ) + (T : ℂ) * I)) ∧
      (∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ n : ℕ,
        realPartPower576 χ T n (σ : ℂ) =
          ((‖DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I)‖ ^ n *
            Real.cos ((n : ℝ) * θ σ) : ℝ) : ℂ)) ∧
      horizontal576 χ T = (θ (1 / 2) - θ 2) / Real.pi := by
  obtain ⟨θ, hθ, hright, hpow, hint⟩ := holomorphic_segment_phase585
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction hne) ((T : ℂ) * I) hgood
  refine ⟨θ, hθ, hright, ?_, ?_⟩
  · intro σ hσ n
    rw [realPartPower_real576, hpow σ hσ n]
  · unfold horizontal576
    rw [intervalIntegral.integral_symm (a := (1 / 2 : ℝ)) (b := 2), Complex.neg_im, hint]
    ring

/-- The horizontal signed argument is bounded by the number of real-part power zeros plus one divided by the power.
Trudgian page 4, the inequality before display 2.8.
Any finite set covering the interior zeros suffices. No reflected pairing is used.
-/
theorem horizontal_card_bound585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ)
    (hgood : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0)
    {N : ℕ} (hN : 0 < N) (S : Finset ℝ)
    (hS : ∀ σ ∈ Ioo (1 / 2 : ℝ) 2,
      realPartPower576 χ T N (σ : ℂ) = 0 → σ ∈ S) :
    |horizontal576 χ T| ≤ ((S.card : ℝ) + 1) / N := by
  obtain ⟨θ, hθ, _, hpow, hint⟩ := horizontal_phase_lift585 χ hne T hgood
  have hzeros : ∀ σ ∈ Ioo (1 / 2 : ℝ) 2,
      Real.cos ((N : ℝ) * θ σ) = 0 → σ ∈ S := by
    intro σ hσ hz
    apply hS σ hσ
    rw [hpow σ ⟨hσ.1.le, hσ.2.le⟩ N, hz, mul_zero, Complex.ofReal_zero]
  have hh := phase_variation_le_card585 (by norm_num : (1 / 2 : ℝ) ≤ 2)
    (hθ.const_mul (N : ℝ)) S hzeros
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [hint, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hNreal).mpr
  have hphase : |(N : ℝ) * θ 2 - (N : ℝ) * θ (1 / 2)| =
      (N : ℝ) * |θ (1 / 2) - θ 2| := by
    rw [← mul_sub, abs_mul, abs_of_pos hNreal, abs_sub_comm]
  rw [hphase] at hh
  nlinarith

/-- The fixed Jensen mass has exactly the circle mean normalization from the source.
Trudgian page 7 display 4.3 and page 9 display 4.12.
The power is positive, so the normalization denominator is nonzero.
-/
theorem jensen_mass_mean585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    (2 * (n : ℝ) * Real.log (12 / 7 : ℝ)) * jensenMass576 χ T n =
      Real.circleAverage (fun z => Real.log ‖realPartPower576 χ T n z‖)
        (5 / 4 : ℂ) (9 / 7 : ℝ) -
      Real.log ‖realPartPower576 χ T n (5 / 4 : ℂ)‖ := by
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

open MeromorphicOn Metric

/-- The fixed Jensen mass bounds the finite zero weights with its exact factor of twice the power times log radius.
Trudgian page 7 display 4.3 and page 9 display 4.12.
The real-part power is nonzero at the centre. No phase crossing or reflected partner is assumed silently.
-/
theorem jensen_zero_weights585 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (T : ℝ) {n : ℕ} (hn : 0 < n)
    (hc : realPartPower576 χ T n (5 / 4 : ℂ) ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, ‖(5 / 4 : ℂ) - z‖ < 9 / 7 ∧ realPartPower576 χ T n z = 0) :
    (∑ z ∈ S, Real.log ((9 / 7 : ℝ) / ‖(5 / 4 : ℂ) - z‖)) ≤
      (2 * (n : ℝ) * Real.log (12 / 7 : ℝ)) * jensenMass576 χ T n := by
  have hh := finite_zero_jensen585 (realPartPower576 χ T n)
    (realPartPower_differentiable576 χ hne T n) (5 / 4 : ℂ) (by norm_num) hc S hS
  rw [← jensen_mass_mean585 χ T hn] at hh
  exact hh

/-- LEAF. Heath-Brown's partial-radius pairing still gives two log-radius weights per right zero.
Trudgian page 6, displays 3.10 and 3.11 and their concluding sum.
The fixed threshold is one. Only partners of zeros below that threshold are
selected inside the circle. Far right zeros receive the same weight alone.
The reflected zeros are supplied explicitly and are pairwise distinct.
-/
theorem partial_paired_zero_jensen585 {ι : Type*} [Fintype ι]
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hc : f (5 / 4 : ℂ) ≠ 0)
    (x y : ι → ℝ) (hinj : Function.Injective (Sum.elim x y))
    (hx : ∀ i, 1 / 2 ≤ x i ∧ x i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + 1 / 4))
    (hy : ∀ i, y i ≤ 1 / 2 ∧ 1 - x i ≤ y i)
    (hfx : ∀ i, f (x i : ℂ) = 0) (hfy : ∀ i, f (y i : ℂ) = 0) :
    2 * (Fintype.card ι : ℝ) * Real.log (12 / 7 : ℝ) ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) (9 / 7 : ℝ) -
        Real.log ‖f (5 / 4 : ℂ)‖ := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => x i < 1)
  let X : Finset ℂ := Finset.univ.image (fun i => (x i : ℂ))
  let Y : Finset ℂ := P.image (fun i => (y i : ℂ))
  have hnorm (v : ℝ) : ‖(5 / 4 : ℂ) - (v : ℂ)‖ = |(5 / 4 : ℝ) - v| := by
    have heq : (5 / 4 : ℂ) - (v : ℂ) = (((5 / 4 : ℝ) - v : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hxinj : Function.Injective (fun i => (x i : ℂ)) := by
    intro i j h
    exact Sum.inl_injective (hinj (show Sum.elim x y (.inl i) = Sum.elim x y (.inl j) from
      Complex.ofReal_injective h))
  have hyinj : Function.Injective (fun i => (y i : ℂ)) := by
    intro i j h
    exact Sum.inr_injective (hinj (show Sum.elim x y (.inr i) = Sum.elim x y (.inr j) from
      Complex.ofReal_injective h))
  have hdisj : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzX
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzY
    have heq := hinj (show Sum.elim x y (.inl i) = Sum.elim x y (.inr j) from
      Complex.ofReal_injective (hi.trans hj.symm))
    cases heq
  have hS : ∀ z ∈ X ∪ Y, ‖(5 / 4 : ℂ) - z‖ < 9 / 7 ∧ f z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨?_, hfx i⟩
      rw [hnorm]
      have hh := Decomp576b.unpaired_distance576 (by norm_num : (0 : ℝ) ≤ 1 / 4) (hx i).1 (hx i).2
      norm_num at hh
      linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨?_, hfy i⟩
      rw [hnorm]
      exact near_partner_in_circle585 (Finset.mem_filter.mp hi).2 (hy i).1 (hy i).2
  have hj := finite_zero_jensen585 f hf (5 / 4 : ℂ) (by norm_num : (0 : ℝ) < 9 / 7)
    hc (X ∪ Y) hS
  rw [Finset.sum_union hdisj] at hj
  dsimp only [X, Y] at hj
  rw [Finset.sum_image (fun i _ j _ h => hxinj h),
    Finset.sum_image (fun i _ j _ h => hyinj h)] at hj
  simp only [hnorm] at hj
  have hpos (v : ℝ) (hv : f (v : ℂ) = 0) : 0 < |(5 / 4 : ℝ) - v| := by
    apply abs_pos.mpr
    intro heq
    have hv' : (v : ℂ) = 5 / 4 := by
      have : v = 5 / 4 := (sub_eq_zero.mp heq).symm
      rw [this]
      norm_num
    exact hc (hv' ▸ hv)
  have hweights : ∀ i, 2 * Real.log (12 / 7 : ℝ) ≤
      Real.log ((9 / 7 : ℝ) / |5 / 4 - x i|) +
        if i ∈ P then Real.log ((9 / 7 : ℝ) / |5 / 4 - y i|) else 0 := by
    intro i
    by_cases hi : i ∈ P
    · rw [ite_eq_left hi]
      have hp := Decomp576b.paired_distance576 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (hx i).1 (hx i).2 (hy i).1 (hy i).2
      have hh := Decomp576b.paired_jensen_weight576 (by norm_num : (0 : ℝ) < 12 / 7)
        (by norm_num : (0 : ℝ) < 3 / 4) (hpos _ (hfx i)) (hpos _ (hfy i))
        (by norm_num at hp ⊢; exact hp)
      norm_num at hh
      exact hh
    · rw [ite_eq_right hi, add_zero]
      apply far_zero_weight585 (by simpa [P] using hi) (hx i).2
      exact fun h => (hpos _ (hfx i)).ne' (by rw [h]; norm_num)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hweights i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hfilter : (∑ i, if i ∈ P then Real.log ((9 / 7 : ℝ) / |5 / 4 - y i|) else 0) =
      ∑ i ∈ P, Real.log ((9 / 7 : ℝ) / |5 / 4 - y i|) := by
    rw [← Finset.sum_filter]
    simp
  rw [hfilter] at hh
  nlinarith

/-- A direct variable complex-power normalization has a strict modulus loss.
Rademacher printed pages 193 to 195, displays 2.3 and 3.4, auxiliary route check.
At s equal to i and eta equal to one quarter its modulus exceeds the printed
norm power. This is an obstruction to that normalization, not to Theorem 3.
-/
theorem naive_envelope_loss585 :
    ‖(1 + I : ℂ) ^ (((5 / 4 : ℂ) - I) / 2)‖ >
      ‖(1 + I : ℂ)‖ ^ (5 / 8 : ℝ) := by
  have hz : (1 + I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num at this
  rw [Complex.norm_cpow_of_ne_zero hz]
  have hre : ((((5 / 4 : ℂ) - I) / 2)).re = 5 / 8 := by norm_num
  have him : ((((5 / 4 : ℂ) - I) / 2)).im = -(1 / 2 : ℝ) := by norm_num
  rw [hre, him]
  have hp : 0 < Complex.arg (1 + I) := by
    have hnonneg : 0 ≤ Complex.arg (1 + I) := Complex.arg_nonneg_iff.mpr (by norm_num)
    have hne : Complex.arg (1 + I) ≠ 0 := by
      intro heq
      have hh := Complex.arg_eq_zero_iff.mp heq
      norm_num at hh
    exact lt_of_le_of_ne hnonneg hne.symm
  have he : Real.exp (Complex.arg (1 + I) * (-(1 / 2 : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hn : 0 < ‖(1 + I : ℂ)‖ ^ (5 / 8 : ℝ) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  exact (lt_div_iff₀ (Real.exp_pos _)).mpr (by nlinarith)

/-- A concrete reflected pair with nonzero centre and an included partner. -/

example :
    2 * Real.log (12 / 7 : ℝ) ≤
      Real.circleAverage (fun z : ℂ => Real.log ‖(z - 3 / 4) * (z - 1 / 4)‖)
        (5 / 4 : ℂ) (9 / 7 : ℝ) - Real.log ‖((5 / 4 : ℂ) - 3 / 4) * (5 / 4 - 1 / 4)‖ := by
  have hinj : Function.Injective
      (Sum.elim (fun _ : Fin 1 => (3 / 4 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))) := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · norm_num at h
    · norm_num at h
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hh := partial_paired_zero_jensen585
    (fun z : ℂ => (z - 3 / 4) * (z - 1 / 4)) (by fun_prop) (by norm_num)
    (fun _ : Fin 1 => (3 / 4 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ)) hinj
    (by intro i; constructor; norm_num; have := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2); nlinarith)
    (by intro i; norm_num) (by intro i; norm_num) (by intro i; norm_num)
  simpa using hh

end Backlund585

namespace GammaPhase585

open Complex Filter Topology Set

/-- Finite symmetric Gamma approximants equal their reflected Euler product.
Trudgian pages 6 and 7, auxiliary identity for the Gamma phase in display 3.12.
Mathlib supplies GammaSeq and its limit.
-/
theorem GammaSeq_reflected_ratio585 (z : ℂ) (h : ℝ) (hz : z.im ≠ 0)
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

/-- The symmetric reflected Euler products converge to the symmetric Gamma ratio.
Trudgian pages 6 and 7, auxiliary limit for display 3.12.
-/
theorem Gamma_reflected_ratio_tendsto585 (z : ℂ) (h : ℝ) (hz : z.im ≠ 0) :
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
  exact GammaSeq_reflected_ratio585 z h hz hn

/-- Each reflected logarithm has phase at most pi divided by two.
Terms beyond the first have the summable three-quarters rational bound.
Trudgian pages 6 and 7, derived auxiliary estimate for display 3.12.
This is a coarse independent bound and does not assert display 3.13.
-/
theorem reflection_log_term_bounds585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) (k : ℕ) :
    |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤ Real.pi / 2 ∧
      (1 ≤ k → |(Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
        (3 / 4 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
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

/-- The finite reflected logarithm sum has absolute phase at most pi over two plus three quarters.
Trudgian pages 6 and 7, derived auxiliary estimate for display 3.12.
The rational tail telescopes exactly.
-/
theorem reflection_log_sum_bound585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) (n : ℕ) :
    |(∑ k ∈ Finset.range (n + 1), -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      Real.pi / 2 + 3 / 4 := by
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
      · simpa using (reflection_log_term_bounds585 z h hc hy hh 0).1
      · exact Finset.sum_le_sum (fun k _ =>
          (reflection_log_term_bounds585 z h hc hy hh (k + 1)).2 (by omega))
    _ ≤ Real.pi / 2 + 3 / 4 := by linarith

/-- The symmetric Gamma ratio has a phase within pi over two plus three quarters.
Trudgian pages 6 and 7, derived auxiliary estimate for display 3.12.
A compact subsequence passes the finite phase estimate to the Gamma limit.
-/
theorem Gamma_reflection_phase_bound585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) :
    ∃ θ : ℝ, |θ| ≤ Real.pi / 2 + 3 / 4 ∧
      Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 =
        (‖Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2‖ : ℂ) *
          Complex.exp ((θ : ℂ) * I) := by
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  let P : ℕ → ℂ := fun n => ∏ k ∈ Finset.range (n + 1),
    (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1),
    -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)
  let θn : ℕ → ℝ := fun n => (S n).im
  have hθn : ∀ n, θn n ∈ Icc (-(Real.pi / 2 + 3 / 4)) (Real.pi / 2 + 3 / 4) :=
    fun n => abs_le.mp (reflection_log_sum_bound585 z h hc hy hh n)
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
  have hP := (Gamma_reflected_ratio_tendsto585 z h hz).comp hφ.tendsto_atTop
  have hnorm := (Complex.continuous_ofReal.tendsto _).comp hP.norm
  have hphase := ((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const I
  have hphaseExp := (Complex.continuous_exp.tendsto _).comp hphase
  have hpolarLim := hnorm.mul hphaseExp
  have heq := tendsto_nhds_unique hP (hpolarLim.congr'
    (Eventually.of_forall (fun n => (hpolar (φ n)).symm)))
  exact ⟨θ, abs_le.mpr hθ, heq⟩

/-- The principal argument of the symmetric Gamma ratio has the same coarse bound.
Trudgian pages 6 and 7, derived auxiliary estimate for display 3.12.
The estimate is strictly less than pi, so no branch ambiguity remains.
-/
theorem Gamma_reflection_arg_bound585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) :
    |Complex.arg (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)| ≤
      Real.pi / 2 + 3 / 4 := by
  obtain ⟨θ, hθ, heq⟩ := Gamma_reflection_phase_bound585 z h hc hy hh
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

/-- The symmetric Gamma ratio stays in the principal logarithm slit plane.
Trudgian pages 6 and 7, branch control for the phase in display 3.12.
-/
theorem Gamma_reflection_slitPlane585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (hh : h ^ 2 ≤ 9 / 32) :
    Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  have hz : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hy; linarith
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  refine ⟨?_, ?_⟩
  · intro he
    have hb := Gamma_reflection_arg_bound585 z h hc hy hh
    rw [he, abs_of_pos Real.pi_pos] at hb
    linarith [Real.pi_gt_three]
  · have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
    have hΓm : Complex.Gamma (z - h) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-h)
    exact div_ne_zero (mul_ne_zero (hΓ h) hΓm) (pow_ne_zero _ hΓ0)

/-- The continuous symmetric Gamma phase has absolute value at most pi over two plus three quarters.
Trudgian pages 6 and 7, derived auxiliary estimate for display 3.12.
The digamma integral equals the principal logarithm of the symmetric Gamma ratio.
-/
theorem Gamma_reflection_integral_bound585 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 1 / 2 ≤ |z.im|) (h0 : 0 ≤ h) (hh : h ^ 2 ≤ 9 / 32) :
    |(∫ t in (0 : ℝ)..h, Complex.digamma (z + t) - Complex.digamma (z - t)).im| ≤
      Real.pi / 2 + 3 / 4 := by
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
    Gamma_reflection_slitPlane585 z t hc hy ((sq_le_sq₀ ht.1 h0).mpr ht.2 |>.trans hh)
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
  exact Gamma_reflection_arg_bound585 z h hc hy hh

/-- At the Backlund parameters the continuous symmetric Gamma phase obeys the coarse bound.
Trudgian pages 6 and 7, displays 3.12 and 3.14 with eta one quarter.
This proves an independent uniform estimate, not the sharper printed G formula.
-/
theorem Gamma_reflection_parameter_bound585 (a T δ : ℝ)
    (ha : 0 ≤ a) (hT : 1 ≤ |T|) (hδ : 0 ≤ δ)
    (hδmax : δ ≤ Real.sqrt 2 * (3 / 4)) :
    |(∫ t in (0 : ℝ)..(δ / 2),
      Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + (T / 2 : ℂ) * I + t) -
      Complex.digamma (((1 / 4 + a / 2 : ℝ) : ℂ) + (T / 2 : ℂ) * I - t)).im| ≤
      Real.pi / 2 + 3 / 4 := by
  apply Gamma_reflection_integral_bound585
  · norm_num
    linarith
  · norm_num
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · positivity
  · have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq := (sq_le_sq₀ hδ (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * (3 / 4))).mpr hδmax
    nlinarith

end GammaPhase585

end LeanLab.DERZ1997.Decomp576a
