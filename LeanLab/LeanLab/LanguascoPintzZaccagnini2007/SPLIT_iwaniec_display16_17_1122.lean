import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_centre_lower1122

/-!
A further split of the two HARD leaves `iwaniec_display16_1122` and `iwaniec_display17_1122` of
`SPLIT_iwaniec_no_zero_open_strip481_steps`, along the two lines of page 103 of
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, 97 to 104, that derive
displays (16) and (17), read on the page image of `papers/Iwaniec1974.pdf`.

Each display comes from three inputs:
* Lemma 9, page 102: `|L(s, χ)| < M` in the circle about `s₀ = 1 + 5θ + iγ`, and the same for
  `χ²` about `s₁ = 1 + 5θ + 2iγ` with `2M`, as page 103 uses it;
* the lower bound at the centre, page 103: `|L(s₀, χ)|⁻¹ ≤ Σ |μ(n)| n^(-σ₀) < 1 / 5θ`;
* Lemma 10, page 102: the Landau type lower bound for `Re F'/F (s₀)`.

The assemblies below prove the exact statements of the two parent leaves from these four
leaves. The geometry, that the zero `ρ` lies in the circle of radius `η/2` about `s₀` because
`12θ < η`, that every zero of `L` has real part below one, and the algebra turning
`4 / (η/2)` into `8 / η`, is proved here.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-! Helpers for the proof of `iwaniec_lemma10_1122` (see
`results/LPZ2007-SPLIT_iwaniec_display16_17_1122-lemma10-PROOF.md` for the proof they serve).
Statement, proof and imports of the target file are unchanged. -/

open scoped Topology

/-- `logDeriv (fun z : ℂ => ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z) / ((R : ℂ) * (z - w))) 0 = ((R² - ‖w‖²)/R²) · w⁻¹`. -/
lemma cf_logDeriv_eq {R : ℝ} (hR : 0 < R) {w : ℂ} (hw0 : 0 < ‖w‖) :
    logDeriv (fun z : ℂ => ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z) / ((R : ℂ) * (z - w))) 0 = ((R ^ 2 - ‖w‖ ^ 2) / R ^ 2 : ℝ) * w⁻¹ := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hwc : w ≠ 0 := by rintro rfl; simp at hw0
  have hwR : (R : ℂ) * w ≠ 0 := mul_ne_zero hRc hwc
  have hD0 : (R : ℂ) * (0 - w) ≠ 0 := by
    rw [zero_sub, mul_neg]; exact neg_ne_zero.mpr hwR
  have hconj : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.normSq_eq_conj_mul_self).symm
  rw [logDeriv_apply]
  have hN : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) w * z)
      (-((starRingEnd ℂ) w)) 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) w)
    simpa using h1.const_sub ((R : ℂ) ^ 2)
  have hD : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - w)) (R : ℂ) 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).sub_const w
    simpa using h1.const_mul (R : ℂ)
  have hd : HasDerivAt (fun z : ℂ => ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z) / ((R : ℂ) * (z - w)))
      ((-((starRingEnd ℂ) w) * ((R : ℂ) * (0 - w)) - ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * 0) *
        (R : ℂ)) / ((R : ℂ) * (0 - w)) ^ 2) 0 := hN.div hD hD0
  rw [hd.deriv]
  simp only [mul_zero, sub_zero, zero_sub]
  field_simp
  rw [hconj]
  push_cast
  field_simp
  ring

/-- The real part of the logarithmic derivative at the centre of the canonical factor. -/
lemma cf_logDeriv_re {R : ℝ} (hR : 0 < R) {w : ℂ} (hw0 : 0 < ‖w‖) :
    (logDeriv (fun z : ℂ => ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z) / ((R : ℂ) * (z - w))) 0).re = w.re * (1 / ‖w‖ ^ 2 - 1 / R ^ 2) := by
  rw [cf_logDeriv_eq hR hw0, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.inv_re, ← Complex.normSq_eq_norm_sq]
  have h1 : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hns : Complex.normSq w ≠ 0 := by
    simpa using h1
  field_simp

/-- The norm of a canonical factor at the centre. -/
lemma cf_norm_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw0 : 0 < ‖w‖) :
    ‖((R : ℂ) ^ 2 - (starRingEnd ℂ) w * 0) / ((R : ℂ) * (0 - w))‖ = R / ‖w‖ := by
  simp only [mul_zero, sub_zero, zero_sub]
  have hR2 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [norm_div, norm_mul, norm_neg, hR2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  field_simp




/-! ## Helpers for the proof of Lemma 10 (Iwaniec 1974, page 102)

The lemma is proved by removing the zeros of `F` inside a disc with the canonical factors
`Complex.canonicalFactor` of Mathlib, taking two radii so that the canonical factors do not lose
on the circle: `r/2` for the Borel–Carathéodory step and `3r/4` for the normalisation.  See
`results/LPZ2007-SPLIT_iwaniec_display16_17_1122-lemma10-PROOF.md`. -/

/-- LEAF: Iwaniec 1974 page 101, Lemma 8, as page 102 uses it for Lemma 9 and page 103 in the circle before display (16).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 101, Lemma 8: for a
nonprincipal primitive `χ*` and `Re s > 1 - η`, `η |L(s, χ*)| < d^(100η) + exp (60 l^(1/4))`.
Stated for the primitive character inducing `χ`, in the circle `|s - s₀| < η`,
`s₀ = 1 + 5θ + iγ`, with `d`, `l`, `η` those of the modulus `q` at the height `γ`, as page 103
uses them; see the QUESTION in the notes. -/
theorem iwaniec_lemma8_circle16_1122 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    η * ‖Lfun481 χ.primitiveCharacter s‖ ≤
      ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  sorry

/-- LEAF: Iwaniec 1974 page 101, Lemma 8, as page 103 uses it in the circle before display (17).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 101, Lemma 8, for the
primitive character inducing a nonprincipal `ψ`, here `χ²`, in the circle `|s - s₁| < η/2`,
`s₁ = 1 + 5θ + 2iγ`, with `d`, `l`, `η` of the modulus `q` at the height `γ` and the factor `2`
that page 103 puts in `2M`; see the QUESTION in the notes. -/
theorem iwaniec_lemma8_circle17_1122 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    η * ‖Lfun481 ψ.primitiveCharacter s‖ ≤
      2 * (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) +
        Real.exp (60 * l ^ (1 / 4 : ℝ))) := by
  sorry

open Metric Filter
open scoped Topology



open Finset Real Metric
open scoped Topology

/-! ### Log existence on a zero-free disc -/

/-- A holomorphic function without zeros on an open disc has a holomorphic logarithm there,
normalized to vanish at the centre. -/
lemma iwl10_exists_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hz : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ ball c R, f z = f c * Complex.exp (g z) := by
  have hdf : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hz
  obtain ⟨g, hg0, hg⟩ := hdf.isExactOn_ball.with_val_at c 0
  refine ⟨g, hg0, hg, ?_⟩
  set k : ℂ → ℂ := fun z => f z * Complex.exp (-g z) with hk
  have hkd : ∀ z ∈ ball c R, HasDerivAt k 0 z := by
    intro z hzb
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
    have he : HasDerivAt (fun z => Complex.exp (-g z))
        (Complex.exp (-g z) * -(deriv f z / f z)) z := ((hg z hzb).neg).cexp
    have := hfz.mul he
    refine this.congr_deriv ?_
    have := hz z hzb
    field_simp
    ring
  have hkdiff : DifferentiableOn ℂ k (ball c R) := fun z hzb =>
    (hkd z hzb).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball c R, k z = k c := fun z hzb =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hkdiff
      (fun w hw => (hkd w hw).deriv) hzb (mem_ball_self hR)
  intro z hzb
  have h1 := hconst z hzb
  simp only [hk, hg0, neg_zero, Complex.exp_zero, mul_one] at h1
  rw [← h1, mul_assoc, ← Complex.exp_add]
  simp

/-- The centre derivative bound for a map of the disc into a half plane, zero at the centre:
if `g` is holomorphic on `ball 0 R`, `g 0 = 0` and `Re g ≤ M`, then `‖g'(0)‖ ≤ 2M/R`. -/
lemma iwl10_halfplane_deriv_bound {g : ℂ → ℂ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hg0 : g 0 = 0)
    (hre : ∀ z ∈ ball 0 R, (g z).re ≤ M) :
    ‖deriv g 0‖ ≤ 2 * M / R := by
  have hden : ∀ z ∈ ball 0 R, (2 * M : ℂ) - g z ≠ 0 := by
    intro z hz h
    have h2 : ((2 * M : ℂ) - g z).re = 2 * M - (g z).re := by simp
    rw [h] at h2
    simp at h2
    linarith [hre z hz]
  have hdiff : DifferentiableOn ℂ (fun z => g z / ((2 * M : ℂ) - g z)) (ball 0 R) :=
    hg.div (hg.const_sub _) hden
  have hmap : Set.MapsTo (fun z => g z / ((2 * M : ℂ) - g z)) (ball 0 R) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, norm_div,
      div_le_one (norm_pos_iff.mpr (hden z hz))]
    have hr : (g z).re ≤ M := hre z hz
    have hkey : ‖(2 * M : ℂ) - g z‖ ^ 2 - ‖g z‖ ^ 2 = 4 * M * (M - (g z).re) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    have hge : ‖g z‖ ^ 2 ≤ ‖(2 * M : ℂ) - g z‖ ^ 2 := by
      have : 0 ≤ 4 * M * (M - (g z).re) := by
        have : 0 ≤ M - (g z).re := by linarith
        positivity
      linarith
    by_contra hcon
    push_neg at hcon
    nlinarith [norm_nonneg (g z), norm_nonneg ((2 * M : ℂ) - g z)]
  have hψ0 : (fun z => g z / ((2 * M : ℂ) - g z)) 0 = 0 := by
    simp [hg0]
  have hmap' : Set.MapsTo (fun z => g z / ((2 * M : ℂ) - g z)) (ball 0 R)
      (closedBall ((fun z => g z / ((2 * M : ℂ) - g z)) 0) 1) := by
    rw [hψ0]
    exact hmap
  have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball (f := fun z => g z / ((2 * M : ℂ) - g z))
    (c := 0) (R₁ := R) (R₂ := 1) hdiff hmap' hR
  have hg0d : HasDerivAt g (deriv g 0) 0 :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
  have hD : HasDerivAt (fun z => (2 * M : ℂ) - g z) (-(deriv g 0)) 0 := hg0d.const_sub _
  have hnum : ((2 * M : ℂ) - g 0) ≠ 0 := hden 0 (mem_ball_self hR)
  have hdiv := hg0d.div hD hnum
  have h2Mne : (2 * (M : ℂ)) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero h2 (by exact_mod_cast hM.ne')
  have hψ' : HasDerivAt (fun z => g z / ((2 * M : ℂ) - g z)) (deriv g 0 / (2 * M)) 0 := by
    refine hdiv.congr_deriv ?_
    rw [hg0, zero_mul, sub_zero, sub_zero, pow_two]
    rw [mul_comm (deriv g 0) (2 * (M : ℂ))]
    exact mul_div_mul_left _ _ h2Mne
  rw [hψ'.deriv, norm_div] at hsch
  have h2Mnorm : ‖(2 * (M : ℂ))‖ = 2 * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    norm_num
  rw [h2Mnorm] at hsch
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * M)] at hsch
  calc ‖deriv g 0‖ ≤ (1 / R) * (2 * M) := hsch
    _ = 2 * M / R := by ring

/-- **Borel–Carathéodory at the centre for a zero-free function**: if `h` is holomorphic and
zero free on `ball 0 R` with `‖h z‖ ≤ C ‖h 0‖` there, then
`Re (h'/h)(0) ≥ -(2/R) log C`. -/
lemma iwl10_logderiv_lower_of_bound {h : ℂ → ℂ} {C R : ℝ} (hR : 0 < R) (hC : 1 ≤ C)
    (hd : DifferentiableOn ℂ h (ball 0 R)) (h0 : h 0 ≠ 0)
    (hz : ∀ z ∈ ball 0 R, h z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, ‖h z‖ ≤ C * ‖h 0‖) :
    -(2 / R) * Real.log C ≤ (logDeriv h 0).re := by
  obtain ⟨g, hg0, hgderiv, hgexp⟩ := iwl10_exists_log_on_ball hR hd hz
  have hpos0 : 0 < ‖h 0‖ := norm_pos_iff.mpr h0
  have hre : ∀ z ∈ ball 0 R, (g z).re ≤ Real.log C := by
    intro z hzb
    have h1 : ‖h z‖ = ‖h 0‖ * Real.exp ((g z).re) := by
      rw [hgexp z hzb, norm_mul, Complex.norm_exp]
    have h2 := hb z hzb
    rw [h1] at h2
    have h3 : Real.exp ((g z).re) ≤ C := by
      have h2' : ‖h 0‖ * Real.exp ((g z).re) ≤ ‖h 0‖ * C := by
        calc ‖h 0‖ * Real.exp ((g z).re) ≤ C * ‖h 0‖ := h2
          _ = ‖h 0‖ * C := by ring
      exact le_of_mul_le_mul_left h2' hpos0
    exact (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < C)).mpr h3
  have hC2 : 0 ≤ Real.log C := Real.log_nonneg hC
  have key : ∀ ε : ℝ, 0 < ε → ‖deriv g 0‖ ≤ 2 * (Real.log C + ε) / R := by
    intro ε hε
    refine iwl10_halfplane_deriv_bound (by linarith : 0 < Real.log C + ε) hR ?_ hg0 ?_
    · intro x hx
      exact (hgderiv x hx).differentiableAt.differentiableWithinAt
    · intro z hzb
      have := hre z hzb
      linarith
  have hbd : ‖deriv g 0‖ ≤ 2 * Real.log C / R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε * R / 2 := by positivity
    have h1 := key (ε * R / 2) hε'
    have h2 : 2 * (Real.log C + ε * R / 2) / R = 2 * Real.log C / R + ε := by
      field_simp
    rw [h2] at h1
    linarith
  have hld : logDeriv h 0 = deriv g 0 := by
    rw [logDeriv_apply, ← (hgderiv 0 (mem_ball_self hR)).deriv]
  rw [hld]
  have h4 : -‖deriv g 0‖ ≤ (deriv g 0).re := by
    have h := Complex.abs_re_le_norm (deriv g 0)
    have h' := neg_abs_le ((deriv g 0).re)
    linarith
  have h5 : -(2 / R) * Real.log C = -(2 * Real.log C / R) := by ring
  rw [h5]
  linarith


/-- norm of the canonical factor at the centre -/
lemma iwl10_norm_canonicalFactor_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∈ ball 0 R)
    (hw0 : w ≠ 0) : ‖Complex.canonicalFactor R w 0‖ = R / ‖w‖ := by
  rw [Complex.canonicalFactor_apply]
  simp only [mul_zero, sub_zero, zero_sub]
  have h1 : ‖((R : ℂ)) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h2 : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [norm_div, norm_mul, norm_neg, h1, h2]
  field_simp

lemma iwl10_canonicalFactor_eq1122 (R : ℝ) (w : ℂ) :
    Complex.canonicalFactor R w =
      fun z : ℂ => ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z) / ((R : ℂ) * (z - w)) := rfl

lemma iwl10_logDeriv_canonicalFactor_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∈ ball 0 R)
    (hw0 : w ≠ 0) :
    (logDeriv (Complex.canonicalFactor R w) 0).re = w.re * (1 / ‖w‖ ^ 2 - 1 / R ^ 2) := by
  rw [iwl10_canonicalFactor_eq1122]
  exact cf_logDeriv_re hR (norm_pos_iff.mpr hw0)




open Finset Real Metric Filter
open scoped Topology

/-- `toMeromorphicNFAt` does not change the value of an analytic function. -/
lemma iwl10_toMeromorphicNFAt_apply_self {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    toMeromorphicNFAt f w w = f w := by
  have hana : AnalyticAt ℂ (toMeromorphicNFAt f w) w :=
    (MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt
      hf.meromorphicAt).mp hf.meromorphicOrderAt_nonneg
  have h1 : Tendsto (toMeromorphicNFAt f w) (𝓝[≠] w) (𝓝 (toMeromorphicNFAt f w w)) :=
    hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (toMeromorphicNFAt f w) (𝓝[≠] w) (𝓝 (f w)) :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (MeromorphicAt.eq_nhdsNE_toMeromorphicNFAt hf.meromorphicAt)
  exact tendsto_nhds_unique h1 h2

/-- `u ≤ 3 log(1/u)` on `(0, 3/4]`. -/
lemma iwl10_three_log_inv_ge {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 3 / 4) :
    u ≤ 3 * Real.log (1 / u) := by
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h2 : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
  rw [h2]
  nlinarith

/-- `t / R ^ 2 ≤ (3 / R) log (R / t)` for `0 < t < R`, `t/R ≤ 3/4`. -/
lemma iwl10_t_div_sq_le {R t : ℝ} (ht : 0 < t) (htR : t < R) (hle : t / R ≤ 3 / 4) :
    t / R ^ 2 ≤ (3 / R) * Real.log (R / t) := by
  have hR : 0 < R := lt_trans ht htR
  have h3 : t / R ≤ 3 * Real.log (1 / (t / R)) := iwl10_three_log_inv_ge (by positivity) hle
  have hδ : R / t = 1 / (t / R) := by field_simp
  have e : t / R ^ 2 = (t / R) / R := by field_simp
  have e2 : (3 / R) * Real.log (R / t) = 3 * Real.log (1 / (t / R)) / R := by rw [hδ]; ring
  rw [e, e2, div_le_div_iff_of_pos_right hR]
  exact h3

/-- `0 ≤ 3 log(1/δ) - 1/δ + δ` on `[2/3, 1]`. -/
lemma iwl10_three_log_inv_sub_inv_add {δ : ℝ} (h1 : 2 / 3 ≤ δ) (h2 : δ ≤ 1) :
    0 ≤ 3 * Real.log (1 / δ) - 1 / δ + δ := by
  have hδ0 : 0 < δ := by linarith
  have hlog : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos hδ0
  have hl : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [hl]
  have key : 3 * (1 - δ) - 1 / δ + δ = (2 * δ - 1) * (1 - δ) / δ := by
    field_simp
    ring
  have hnn : 0 ≤ (2 * δ - 1) * (1 - δ) / δ := by
    apply div_nonneg _ hδ0.le
    exact mul_nonneg (by linarith) (by linarith)
  have h3 : 3 * (1 - δ) ≤ 3 * (-Real.log δ) := by linarith
  linarith [key ▸ hnn]

/-- A positive integer power of an analytic function is analytic, without a nonvanishing
hypothesis. -/
lemma iwl10_analyticAt_fun_zpow_of_pos {f : ℂ → ℂ} {n : ℤ} (hn : 0 < n) {z : ℂ}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (f ^ n) z := by
  set m := n.toNat with hm
  have hn' : ((m : ℕ) : ℤ) = n := by rw [hm]; exact Int.toNat_of_nonneg hn.le
  have h : (f ^ n) = (f ^ m) := by
    funext a
    show f a ^ n = f a ^ m
    rw [← hn', zpow_natCast]
  rw [h]
  exact hf.pow m

/-- The bracket is nonnegative when `Re ρ ≤ 0`. -/
lemma iwl10_bracket_nonneg {R : ℝ} (hR : 0 < R) {z : ℂ} (hz0 : 0 < ‖z‖) (hlt : ‖z‖ < R)
    (hre : z.re ≤ 0) :
    0 ≤ (3 / R) * Real.log (R / ‖z‖) - z.re * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
  have hlog : 0 < Real.log (R / ‖z‖) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hz0, one_mul]
    exact hlt
  have h2 : 0 < 1 / ‖z‖ ^ 2 - 1 / R ^ 2 := by
    have : ‖z‖ ^ 2 < R ^ 2 := by nlinarith
    have : 0 < ‖z‖ ^ 2 := by positivity
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    apply div_pos
    · linarith
    · positivity
  have h1 : 0 ≤ (3 / R) * Real.log (R / ‖z‖) := by
    have : 0 < 3 / R := by positivity
    positivity
  have h3 : 0 ≤ -z.re * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
    have : 0 ≤ -z.re := by linarith
    positivity
  linarith

/-- The bracket dominates `Re 1/(0 - ρ)` for `ρ` with `Re ρ ≤ 0` and `‖ρ‖/R ≤ 3/4`. -/
lemma iwl10_bracket_ge_goal {R : ℝ} (hR : 0 < R) {z : ℂ} (hz0 : 0 < ‖z‖) (hlt : ‖z‖ < R)
    (hre : z.re ≤ 0) (hδ : ‖z‖ / R ≤ 3 / 4) :
    -(z.re) / ‖z‖ ^ 2 ≤ (3 / R) * Real.log (R / ‖z‖) - z.re * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
  have hat : -z.re ≤ ‖z‖ := by
    have h1 := Complex.abs_re_le_norm z
    have h2 := neg_le_abs z.re
    linarith
  have h1 : ‖z‖ / R ^ 2 ≤ (3 / R) * Real.log (R / ‖z‖) := iwl10_t_div_sq_le hz0 hlt hδ
  have h2 : -z.re / R ^ 2 ≤ ‖z‖ / R ^ 2 := div_le_div_of_nonneg_right hat (by positivity)
  have hX : (0:ℝ) < 1 / ‖z‖ ^ 2 - 1 / R ^ 2 := by
    have hsq : ‖z‖ ^ 2 < R ^ 2 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    apply div_pos
    · linarith
    · positivity
  have key : -z.re / ‖z‖ ^ 2 = -z.re / R ^ 2 + (-z.re) * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
    field_simp
    ring
  rw [key]
  linarith [h1, h2, hX]

/-- The bracket is nonnegative when `Re ρ > 0` and `2/3 ≤ ‖ρ‖/R`. -/
lemma iwl10_bracket_nonneg_pos {R : ℝ} (hR : 0 < R) {z : ℂ} (hz0 : 0 < ‖z‖) (hlt : ‖z‖ < R)
    (hrep : 0 < z.re) (hδ : 2 / 3 ≤ ‖z‖ / R) :
    0 ≤ (3 / R) * Real.log (R / ‖z‖) - z.re * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
  have hδ1 : ‖z‖ / R ≤ 1 := by
    rw [div_le_one hR]; linarith
  have hRt : R / ‖z‖ = 1 / (‖z‖ / R) := by field_simp
  have hzt : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hX : 0 < 1 / ‖z‖ ^ 2 - 1 / R ^ 2 := by
    have hsq : ‖z‖ ^ 2 < R ^ 2 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    apply div_pos
    · linarith
    · positivity
  have step : z.re * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) ≤ ‖z‖ * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) :=
    mul_le_mul_of_nonneg_right hzt hX.le
  have key : (3 / R) * Real.log (R / ‖z‖) - ‖z‖ * (1 / ‖z‖ ^ 2 - 1 / R ^ 2)
      = (1 / R) * (3 * Real.log (1 / (‖z‖ / R)) - 1 / (‖z‖ / R) + ‖z‖ / R) := by
    rw [hRt]
    field_simp
    ring
  have hg : 0 ≤ 3 * Real.log (1 / (‖z‖ / R)) - 1 / (‖z‖ / R) + ‖z‖ / R :=
    iwl10_three_log_inv_sub_inv_add hδ hδ1
  have hpos : (0:ℝ) < 1 / R := by positivity
  have hg'' : 0 ≤ (3 / R) * Real.log (R / ‖z‖) - ‖z‖ * (1 / ‖z‖ ^ 2 - 1 / R ^ 2) := by
    rw [key]
    exact mul_nonneg hpos.le hg
  linarith [hg'', step]




open Finset Real Metric
open scoped Topology

lemma iwl10_core (F : ℂ → ℂ) (r B : ℝ) (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hF0 : F 0 ≠ 0)
    (hB : ∀ s ∈ ball 0 r, ‖F s‖ ≤ B * ‖F 0‖)
    (hzeros : ∀ z ∈ ball 0 (r / 2), F z = 0 → z.re ≤ 0)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ ball 0 (r / 2) ∧ F ρ = 0) :
    -(4 / r) * Real.log B + ∑ ρ ∈ Z, (1 / (0 - ρ)).re ≤ (logDeriv F 0).re := by
  have hF0pos : 0 < ‖F 0‖ := norm_pos_iff.mpr hF0
  have hB1 : 1 ≤ B := by
    have h := hB 0 (mem_ball_self hr)
    nlinarith
  have hFana : AnalyticOnNhd ℂ F (ball 0 r) := hF.analyticOnNhd isOpen_ball
  have hana0 : AnalyticAt ℂ F 0 := hFana 0 (mem_ball_self hr)
  -- radii
  have hR1pos : 0 < r / 2 := by linarith
  have hR2pos : 0 < 3 * r / 4 := by linarith
  have h12 : r / 2 < 3 * r / 4 := by linarith
  have h2r : 3 * r / 4 < r := by linarith
  have hsub : closedBall (0 : ℂ) (3 * r / 4) ⊆ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hmer_closed : MeromorphicOn F (closedBall 0 (3 * r / 4)) :=
    (hFana.mono hsub).meromorphicOn
  have hmer_ball : MeromorphicOn F (ball 0 (3 * r / 4)) :=
    (hFana.mono (ball_subset_ball h2r.le)).meromorphicOn
  -- the order of F at 0 vanishes
  have hord0 : meromorphicOrderAt F 0 = 0 := by
    rw [hana0.meromorphicOrderAt_eq, (hana0.analyticOrderAt_eq_zero).mpr hF0]
    simp
  have hord : ∀ z ∈ ball 0 (3 * r / 4), meromorphicOrderAt F z ≠ ⊤ := by
    intro z hz
    exact hmer_ball.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball 0 _).isPreconnected
      (mem_ball_self hR2pos) hz (by rw [hord0]; exact WithTop.zero_ne_top)
  -- divisor on the ball of radius 3r/4
  set D := MeromorphicOn.divisor F (ball 0 (3 * r / 4)) with hDdef
  have hfin : D.support.Finite := hmer_closed.divisor_ball_support_finite
  set S : Finset ℂ := hfin.toFinset with hSdef
  have hmemS : ∀ ρ ∈ S, ρ ∈ ball 0 (3 * r / 4) := by
    intro ρ hρ
    exact D.supportWithinDomain (hfin.mem_toFinset.mp hρ)
  have hDapply : ∀ z ∈ ball 0 (3 * r / 4), D z = (meromorphicOrderAt F z).untop₀ :=
    fun z hz => MeromorphicOn.divisor_apply hmer_ball hz
  have hDpos : ∀ ρ ∈ S, 0 < D ρ := by
    intro ρ hρ
    have hne : D ρ ≠ 0 := by
      intro h0
      have h1 : ρ ∉ D.support := by simpa [Function.mem_support] using h0
      exact h1 (hfin.mem_toFinset.mp hρ)
    have hnn : (0 : ℤ) ≤ D ρ := by
      rw [hDapply ρ (hmemS ρ hρ)]
      exact WithTop.untop₀_nonneg.mpr
        ((hFana ρ (ball_subset_ball h2r.le (hmemS ρ hρ))).meromorphicOrderAt_nonneg)
    omega
  -- every zero in the small ball lies in the support
  have hZsub : ∀ ρ ∈ Z, ρ ∈ S := by
    intro ρ hρ
    obtain ⟨hball, hzero⟩ := hZ ρ hρ
    have hball' : ρ ∈ ball 0 (3 * r / 4) := by
      rw [mem_ball, dist_zero_right] at hball ⊢
      linarith
    have hana : AnalyticAt ℂ F ρ := hFana ρ (ball_subset_ball h2r.le hball')
    have h2 : analyticOrderAt F ρ ≠ 0 := by
      simp only [Ne, hana.analyticOrderAt_eq_zero, not_not]
      exact hzero
    have hpos : meromorphicOrderAt F ρ ≠ 0 := by
      rw [hana.meromorphicOrderAt_eq]
      exact fun h => h2 ((ENat.map_natCast_eq_zero (α := ℤ)).mp h)
    have hne : D ρ ≠ 0 := by
      rw [hDapply ρ hball']
      intro h0
      exact hpos (by rw [← WithTop.coe_untop₀_of_ne_top (hord ρ hball'), h0]; rfl)
    exact hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using hne)
  have hFzeroS : ∀ ρ ∈ S, F ρ = 0 := by
    intro ρ hρ
    have hne : D ρ ≠ 0 := by
      intro h0
      exact (hfin.mem_toFinset.mp hρ) (by simpa [Function.mem_support] using h0)
    rw [hDapply ρ (hmemS ρ hρ)] at hne
    by_contra hFne
    have hana := hFana ρ (ball_subset_ball h2r.le (hmemS ρ hρ))
    have hz : meromorphicOrderAt F ρ = 0 := by
      rw [hana.meromorphicOrderAt_eq, ENat.map_natCast_eq_zero, hana.analyticOrderAt_eq_zero]
      exact hFne
    rw [hz] at hne
    exact hne rfl
  -- the canonical product and the corrected function
  set P : ℂ → ℂ := fun z => ∏ ρ ∈ S, (Complex.canonicalFactor (3 * r / 4) ρ z) ^ (D ρ) with hP
  set W : ℂ → ℂ := F * P with hW
  have hcfmer : ∀ ρ, MeromorphicOn (Complex.canonicalFactor (3 * r / 4) ρ) (ball 0 r) :=
    fun ρ => fun z _ => (Complex.meromorphic_canonicalFactor (3 * r / 4) ρ) z
  have hPmer : MeromorphicOn P (ball 0 r) := by
    rw [hP]
    exact MeromorphicOn.fun_prod (fun ρ _ => (hcfmer ρ).zpow (D ρ))
  have hWmer : MeromorphicOn W (ball 0 r) := by
    rw [hW]; exact hFana.meromorphicOn.mul hPmer
  have hne0 : ∀ ρ ∈ S, ρ ≠ 0 := by
    intro ρ hρ h
    have hD0 : D (0 : ℂ) = 0 := by
      rw [hDapply 0 (mem_ball_self hR2pos), hord0]
      rfl
    have hzero : D ρ = 0 := by rw [h]; exact hD0
    exact (hfin.mem_toFinset.mp hρ) (by simpa [Function.mem_support] using hzero)
  have hcf_pos : ∀ ρ ∈ S, 0 < ‖ρ‖ := fun ρ hρ => norm_pos_iff.mpr (hne0 ρ hρ)
  have hordcf_ne : ∀ (ρ : ℂ) (_ : ρ ∈ S) {z : ℂ}, z ∈ ball 0 (3 * r / 4) → ρ ≠ z →
      meromorphicOrderAt (Complex.canonicalFactor (3 * r / 4) ρ) z = 0 := by
    intro ρ hρ z hz h
    refine (Complex.meromorphicNFOn_canonicalFactor (hmemS ρ hρ) (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mpr ?_
    exact Complex.canonicalFactor_ne_zero (hmemS ρ hρ) (ball_subset_closedBall hz) (Ne.symm h)
  have hPord : ∀ z ∈ ball 0 (3 * r / 4), meromorphicOrderAt P z = ((-D z : ℤ) : WithTop ℤ) := by
    intro z hz
    have hterm : ∀ ρ ∈ S, meromorphicOrderAt (Complex.canonicalFactor (3 * r / 4) ρ ^ (D ρ)) z
        = if ρ = z then ((-D z : ℤ) : WithTop ℤ) else 0 := by
      intro ρ hρ
      rw [meromorphicOrderAt_zpow ((Complex.meromorphic_canonicalFactor (3 * r / 4) ρ) z)]
      by_cases hρz : ρ = z
      · subst hρz
        rw [Complex.meromorphicOrderAt_canonicalFactor (hmemS ρ hρ)]
        rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by simp, ← WithTop.coe_mul,
          show D ρ * -1 = -D ρ by ring]
        simp
      · rw [hordcf_ne ρ hρ hz hρz, mul_zero]
        simp [if_neg hρz]
    have hPeq : P = fun a => ∏ ρ ∈ S, (Complex.canonicalFactor (3 * r / 4) ρ ^ (D ρ)) a := by
      funext a
      simp only [hP, Pi.pow_apply]
    rw [hPeq, meromorphicOrderAt_fun_prod (fun ρ _ =>
      MeromorphicAt.zpow ((Complex.meromorphic_canonicalFactor (3 * r / 4) ρ) z) (D ρ)),
      Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hzS : z ∈ S
    · simp [hzS]
    · have hDz : D z = 0 := by
        by_contra h
        exact hzS (hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using h))
      simp [hzS, hDz]
  have hWord : ∀ z ∈ ball 0 (3 * r / 4), meromorphicOrderAt W z = 0 := by
    intro z hz
    rw [hW, meromorphicOrderAt_mul (hFana.meromorphicOn z (ball_subset_ball h2r.le hz))
      (hPmer z (ball_subset_ball h2r.le hz)), hPord z hz]
    have hFz : meromorphicOrderAt F z = ((D z : ℤ) : WithTop ℤ) := by
      rw [hDapply z hz, WithTop.coe_untop₀_of_ne_top (hord z hz)]
    rw [hFz, ← WithTop.coe_add]
    simp
  have hPana : ∀ z ∈ ball 0 r, z ∉ S → AnalyticAt ℂ P z := by
    intro z hz hzS
    simp only [hP]
    refine Finset.analyticAt_fun_prod S (fun ρ hρ => ?_)
    exact iwl10_analyticAt_fun_zpow_of_pos (hDpos ρ hρ)
      (Complex.analyticOnNhd_canonicalFactor (3 * r / 4) ρ z
        (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact fun h => hzS (h ▸ hρ)))
  -- W is analytic off S
  have hWana : ∀ z ∈ ball 0 r, z ∉ S → AnalyticAt ℂ W z := by
    intro z hz hzS
    rw [hW]
    exact (hFana z hz).mul (hPana z hz hzS)
  have hWnn : ∀ z ∈ ball 0 r, 0 ≤ meromorphicOrderAt W z := by
    intro z hz
    by_cases hzS : z ∈ S
    · rw [hWord z (hmemS z hzS)]
    · exact (hWana z hz hzS).meromorphicOrderAt_nonneg
  -- the corrected function
  set h : ℂ → ℂ := toMeromorphicNFOn W (ball 0 r) with hh
  have hNF : MeromorphicNFOn h (ball 0 r) := by
    rw [hh]
    exact meromorphicNFOn_toMeromorphicNFOn W (ball 0 r)
  have hordh : ∀ z ∈ ball 0 r, meromorphicOrderAt h z = meromorphicOrderAt W z := by
    intro z hz
    rw [hh]
    exact (meromorphicOrderAt_congr
      ((toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hWmer hz).filter_mono
        nhdsWithin_le_nhds)).trans
      (MeromorphicAt.meromorphicOrderAt_toMeromorphicNFAt (hWmer z hz))
  have hhan : ∀ z ∈ ball 0 r, AnalyticAt ℂ h z := by
    intro z hz
    exact (hNF hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [hordh z hz]; exact hWnn z hz)
  have hWval : ∀ z ∈ ball 0 r, z ∉ S → h z = W z := by
    intro z hz hzS
    rw [hh, toMeromorphicNFOn_eq_toMeromorphicNFAt hWmer hz]
    exact iwl10_toMeromorphicNFAt_apply_self (hWana z hz hzS)
  -- norm on the circle of radius 3r/4
  have hsphere : ∀ z ∈ sphere 0 (3 * r / 4), ‖h z‖ = ‖F z‖ := by
    intro z hz
    have hzr : ‖z‖ = 3 * r / 4 := by rwa [mem_sphere, dist_zero_right] at hz
    have hzS : z ∉ S := by
      intro h
      have h1 := hmemS z h
      rw [mem_ball, dist_zero_right] at h1
      linarith
    have hzr' : z ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right]; linarith
    rw [hWval z hzr' hzS, hW, Pi.mul_apply, hP]
    simp only [Pi.pow_apply, norm_mul, norm_prod, norm_zpow]
    have hone : ∀ ρ ∈ S, (‖Complex.canonicalFactor (3 * r / 4) ρ z‖ : ℝ) ^ (D ρ) = 1 := by
      intro ρ hρ
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one (hmemS ρ hρ) hz, one_zpow]
    rw [Finset.prod_congr rfl hone, Finset.prod_const_one, mul_one]
  -- h and W agree on a neighbourhood of any point off S
  have hevW : ∀ z ∈ ball 0 r, z ∉ S → h =ᶠ[𝓝 z] W := by
    intro z hz hzS
    have hclosed : IsClosed (S : Set ℂ) := Set.Finite.isClosed S.finite_toSet
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hzS
    filter_upwards [ball_mem_nhds z hε] with w hw
    have hwS : w ∉ S := hsub hw
    by_cases hwr : w ∈ ball 0 r
    · exact hWval w hwr hwS
    · rw [hh]
      simp only [toMeromorphicNFOn, hWmer, hwr, ↓reduceDIte]
  -- continuity on the closed disc
  have hcont : ContinuousOn h (closedBall 0 (3 * r / 4)) := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · have hz2 : z ∈ ball 0 (3 * r / 4) := by rwa [mem_ball_zero_iff]
      exact (hhan z (ball_subset_ball h2r.le hz2)).continuousAt.continuousWithinAt
    · have hzS : z ∉ S := by
        intro h
        have h1 := hmemS z h
        rw [mem_ball_zero_iff] at h1
        rw [heq] at h1
        linarith
      have hzr : z ∈ ball 0 r := by
        rw [mem_ball_zero_iff, heq]; linarith
      exact ((continuousAt_congr (hevW z hzr hzS)).mpr
        (hWana z hzr hzS).continuousAt).continuousWithinAt
  have hdcc : DiffContOnCl ℂ h (ball 0 (3 * r / 4)) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · exact (hhan z (ball_subset_ball h2r.le hz)).differentiableAt.differentiableWithinAt
    · rw [closure_ball 0 hR2pos.ne']
      exact hcont
  have hmax : ∀ z ∈ closedBall 0 (3 * r / 4), ‖h z‖ ≤ B * ‖F 0‖ := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdcc ?_ ?_
    · intro w hw
      rw [frontier_ball 0 hR2pos.ne'] at hw
      rw [hsphere w hw]
      refine hB w ?_
      rw [mem_ball_zero_iff]
      rw [mem_sphere] at hw
      rw [dist_zero_right] at hw
      linarith
    · rw [closure_ball 0 hR2pos.ne']
      exact hz
  -- values at the centre
  have h0S : (0 : ℂ) ∉ S := by
    intro h
    have hD0 : D (0 : ℂ) = 0 := by
      rw [hDapply 0 (mem_ball_self hR2pos), hord0]
      rfl
    exact (hfin.mem_toFinset.mp h) (by simpa [Function.mem_support] using hD0)
  have hh0 : h 0 = F 0 * P 0 := by
    rw [hWval 0 (mem_ball_self hr) h0S, hW, Pi.mul_apply]
  have hP0 : P 0 ≠ 0 := by
    simp only [hP]
    refine Finset.prod_ne_zero_iff.mpr (fun ρ hρ => zpow_ne_zero _ ?_)
    have hnorm := iwl10_norm_canonicalFactor_zero hR2pos (hmemS ρ hρ) (hne0 ρ hρ)
    rw [← norm_pos_iff, hnorm]
    exact div_pos (by linarith) (hcf_pos ρ hρ)
  have hh0ne : h 0 ≠ 0 := by
    rw [hh0]; exact mul_ne_zero hF0 hP0
  have hh0pos : 0 < ‖h 0‖ := norm_pos_iff.mpr hh0ne
  have hC1 : 1 ≤ B * ‖F 0‖ / ‖h 0‖ := by
    rw [le_div_iff₀ hh0pos]
    simpa using hmax 0 (mem_closedBall_self hR2pos.le)
  -- Borel–Carathéodory on the disc of radius r/2
  have hbc : -(2 / (r / 2)) * Real.log (B * ‖F 0‖ / ‖h 0‖) ≤ (logDeriv h 0).re := by
    refine iwl10_logderiv_lower_of_bound hR1pos hC1 ?_ hh0ne ?_ ?_
    · intro z hz
      have hz2 : z ∈ ball 0 (3 * r / 4) := ball_subset_ball h12.le hz
      exact (hhan z (ball_subset_ball h2r.le hz2)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz2 : z ∈ ball 0 (3 * r / 4) := ball_subset_ball h12.le hz
      exact (hNF (ball_subset_ball h2r.le hz2)).meromorphicOrderAt_eq_zero_iff.mp (by
        rw [hordh z (ball_subset_ball h2r.le hz2), hWord z hz2])
    · intro z hz
      have hz2 : z ∈ closedBall 0 (3 * r / 4) :=
        mem_closedBall.mpr (le_trans (mem_ball.mp hz).le h12.le)
      calc ‖h z‖ ≤ B * ‖F 0‖ := hmax z hz2
        _ = B * ‖F 0‖ / ‖h 0‖ * ‖h 0‖ := by field_simp
  -- log-derivatives
  have hlogderiv : logDeriv W 0 = logDeriv F 0 +
      ∑ ρ ∈ S, ((D ρ : ℂ) * logDeriv (Complex.canonicalFactor (3 * r / 4) ρ) 0) := by
    rw [hW, logDeriv_mul 0 hF0 hP0
      ((hFana 0 (mem_ball_self hr)).differentiableAt)
      (hPana 0 (mem_ball_self hr) h0S).differentiableAt]
    congr 1
    have hcf0 : ∀ ρ ∈ S, Complex.canonicalFactor (3 * r / 4) ρ 0 ≠ 0 := by
      intro ρ hρ
      have hnorm := iwl10_norm_canonicalFactor_zero hR2pos (hmemS ρ hρ) (hne0 ρ hρ)
      rw [← norm_pos_iff, hnorm]
      exact div_pos (by linarith) (hcf_pos ρ hρ)
    have hcfana : ∀ ρ ∈ S, AnalyticAt ℂ (Complex.canonicalFactor (3 * r / 4) ρ) 0 := by
      intro ρ hρ
      exact Complex.analyticOnNhd_canonicalFactor (3 * r / 4) ρ 0
        (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact (hne0 ρ hρ).symm)
    have hcfd : ∀ ρ ∈ S, DifferentiableAt ℂ (Complex.canonicalFactor (3 * r / 4) ρ) 0 :=
      fun ρ hρ => (hcfana ρ hρ).differentiableAt
    have hne' : ∀ ρ ∈ S, ((Complex.canonicalFactor (3 * r / 4) ρ) ^ (D ρ)) 0 ≠ 0 :=
      fun ρ hρ => zpow_ne_zero _ (hcf0 ρ hρ)
    have hd' : ∀ ρ ∈ S, DifferentiableAt ℂ ((Complex.canonicalFactor (3 * r / 4) ρ) ^ (D ρ)) 0 :=
      fun ρ hρ =>
        (iwl10_analyticAt_fun_zpow_of_pos (hDpos ρ hρ) (hcfana ρ hρ)).differentiableAt
    have hfeq : (fun a => ∏ c ∈ S, ((Complex.canonicalFactor (3 * r / 4) c) ^ (D c)) a)
        = (fun z => ∏ ρ ∈ S, Complex.canonicalFactor (3 * r / 4) ρ z ^ (D ρ)) := by
      funext a
      simp only [Pi.pow_apply]
    simp only [hP]
    rw [← hfeq, logDeriv_fun_prod hne' hd']
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have h1 : (Complex.canonicalFactor (3 * r / 4) ρ ^ (D ρ))
        = (fun x => Complex.canonicalFactor (3 * r / 4) ρ x ^ (D ρ)) := by
      funext x
      simp only [Pi.pow_apply]
    rw [h1, logDeriv_fun_zpow (hcfd ρ hρ) (D ρ)]
  have hldh : logDeriv h 0 = logDeriv W 0 := by
    have hev := hevW 0 (mem_ball_self hr) h0S
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  -- sums
  set BR : ℂ → ℝ := fun ρ => (3 / (3 * r / 4)) * Real.log ((3 * r / 4) / ‖ρ‖) -
    ρ.re * (1 / ‖ρ‖ ^ 2 - 1 / (3 * r / 4) ^ 2) with hBR
  set Sig : ℝ := ∑ ρ ∈ S, (D ρ : ℝ) * (ρ.re * (1 / ‖ρ‖ ^ 2 - 1 / (3 * r / 4) ^ 2)) with hSig
  set Lam : ℝ := ∑ ρ ∈ S, (D ρ : ℝ) * Real.log ((3 * r / 4) / ‖ρ‖) with hLam
  set Goal : ℝ := ∑ ρ ∈ Z, (-(ρ.re) / ‖ρ‖ ^ 2) with hGoal
  have hRe_sum : (logDeriv W 0).re = (logDeriv F 0).re + Sig := by
    rw [hlogderiv, Complex.add_re, Complex.re_sum, hSig]
    congr 1
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    rw [Complex.mul_re, iwl10_logDeriv_canonicalFactor_zero hR2pos (hmemS ρ hρ) (hne0 ρ hρ)]
    simp
  have hnormh0 : ‖h 0‖ = ‖F 0‖ * ∏ ρ ∈ S, ((3 * r / 4) / ‖ρ‖) ^ (D ρ) := by
    rw [hh0, norm_mul, hP, norm_prod]
    congr 1
    refine Finset.prod_congr rfl (fun ρ hρ => ?_)
    simp only [Pi.pow_apply, norm_zpow,
      iwl10_norm_canonicalFactor_zero hR2pos (hmemS ρ hρ) (hne0 ρ hρ)]
  have hbase_ne : ∀ ρ ∈ S, ((3 * r / 4) / ‖ρ‖) ≠ 0 := by
    intro ρ hρ
    rw [div_ne_zero_iff]
    exact ⟨by linarith, (hcf_pos ρ hρ).ne'⟩
  have hprodne : (∏ ρ ∈ S, ((3 * r / 4) / ‖ρ‖) ^ (D ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun ρ hρ => zpow_ne_zero _ (hbase_ne ρ hρ))
  have hlogprod : Real.log (∏ ρ ∈ S, ((3 * r / 4) / ‖ρ‖) ^ (D ρ))
      = ∑ ρ ∈ S, (D ρ : ℝ) * Real.log ((3 * r / 4) / ‖ρ‖) := by
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rw [Real.log_zpow]
    · intro ρ hρ
      exact zpow_ne_zero _ (hbase_ne ρ hρ)
  have hlogh0 : Real.log ‖h 0‖ = Real.log ‖F 0‖ + Lam := by
    rw [hnormh0, Real.log_mul hF0pos.ne' hprodne, hlogprod, hLam]
  have hlogC : Real.log (B * ‖F 0‖ / ‖h 0‖) = Real.log B - Lam := by
    have hBpos : (0 : ℝ) < B := by linarith
    rw [Real.log_div (mul_ne_zero hBpos.ne' hF0pos.ne') hh0pos.ne',
      Real.log_mul hBpos.ne' hF0pos.ne', hlogh0]
    ring
  have hBr : Sig + ∑ ρ ∈ S, (D ρ : ℝ) * BR ρ = (3 / (3 * r / 4)) * Lam := by
    rw [hSig, hLam, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    simp only [hBR]
    ring
  -- the per-zero comparison
  have hGoal_le : Goal ≤ ∑ ρ ∈ S, (D ρ : ℝ) * BR ρ := by
    rw [hGoal]
    have h1 : ∑ ρ ∈ Z, (-(ρ.re) / ‖ρ‖ ^ 2) ≤ ∑ ρ ∈ Z, BR ρ := by
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      obtain ⟨hball, hzero⟩ := hZ ρ hρ
      have hmem : ρ ∈ ball 0 (3 * r / 4) := by
        rw [mem_ball_zero_iff]; linarith [mem_ball_zero_iff.mp hball]
      have hre : ρ.re ≤ 0 := hzeros ρ hball hzero
      have hδ : ‖ρ‖ / (3 * r / 4) ≤ 3 / 4 := by
        rw [div_le_iff₀ (by linarith : (0:ℝ) < 3 * r / 4)]
        have he : (3:ℝ)/4 * (3 * r / 4) = 9 * r / 16 := by ring
        linarith [mem_ball_zero_iff.mp hball]
      exact iwl10_bracket_ge_goal (by linarith) (norm_pos_iff.mpr (hne0 ρ (hZsub ρ hρ)))
        (mem_ball_zero_iff.mp hmem) hre hδ
    refine h1.trans ?_
    have h2 : ∑ ρ ∈ Z, BR ρ ≤ ∑ ρ ∈ Z, (D ρ : ℝ) * BR ρ := by
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      have hD1 : (1 : ℝ) ≤ (D ρ : ℝ) := by
        have := hDpos ρ (hZsub ρ hρ)
        have h2 : (1 : ℤ) ≤ D ρ := this
        exact_mod_cast h2
      have hbr : 0 ≤ BR ρ := by
        obtain ⟨hball, hzero⟩ := hZ ρ hρ
        have hmem : ρ ∈ ball 0 (3 * r / 4) := by
          rw [mem_ball_zero_iff]; linarith [mem_ball_zero_iff.mp hball]
        exact iwl10_bracket_nonneg (by linarith) (norm_pos_iff.mpr (hne0 ρ (hZsub ρ hρ)))
          (mem_ball_zero_iff.mp hmem) (hzeros ρ hball hzero)
      exact le_mul_of_one_le_left hbr hD1
    refine h2.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hZsub (fun ρ hρ _ => ?_)
    have hD1 : (0 : ℝ) ≤ (D ρ : ℝ) := by exact_mod_cast (hDpos ρ hρ).le
    have hbr : 0 ≤ BR ρ := by
      by_cases h : ρ.re ≤ 0
      · exact iwl10_bracket_nonneg (by linarith) (hcf_pos ρ hρ)
          (mem_ball_zero_iff.mp (hmemS ρ hρ)) h
      · -- ρ.re > 0: the zero-free hypothesis forces ‖ρ‖ ≥ r/2
        have hrep : 0 < ρ.re := lt_of_not_ge h
        have hmem : ρ ∈ ball 0 (3 * r / 4) := hmemS ρ hρ
        have hge : 2 / 3 ≤ ‖ρ‖ / (3 * r / 4) := by
          by_contra hcon
          rw [not_le, div_lt_iff₀ (by linarith : (0:ℝ) < 3 * r / 4)] at hcon
          have hsmall : ρ ∈ ball 0 (r / 2) := by
            rw [mem_ball_zero_iff]; linarith
          have := hzeros ρ hsmall (hFzeroS ρ hρ)
          linarith
        exact iwl10_bracket_nonneg_pos (by linarith) (hcf_pos ρ hρ)
          (mem_ball_zero_iff.mp hmem) hrep hge
    exact mul_nonneg hD1 hbr
  -- the goal term
  have hgoal_term : ∀ ρ ∈ Z, (1 / (0 - ρ)).re = -(ρ.re) / ‖ρ‖ ^ 2 := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := hne0 ρ (hZsub ρ hρ)
    have e : (1 : ℂ) / (0 - ρ) = -((ρ : ℂ)⁻¹) := by
      rw [zero_sub, div_neg, one_div]
    rw [e, Complex.neg_re, Complex.inv_re, neg_div, ← Complex.normSq_eq_norm_sq]
  have hGoalZ : (∑ ρ ∈ Z, (1 / (0 - ρ)).re) = Goal := by
    rw [hGoal]
    exact Finset.sum_congr rfl hgoal_term
  -- assemble
  have hbc' : -(4 / r) * Real.log (B * ‖F 0‖ / ‖h 0‖) ≤ (logDeriv h 0).re := by
    have e : (2 : ℝ) / (r / 2) = 4 / r := by field_simp; ring
    rwa [e] at hbc
  have hbase : -(4 / r) * Real.log B + ∑ ρ ∈ S, (D ρ : ℝ) * BR ρ ≤ (logDeriv F 0).re := by
    have hre_eq : (logDeriv h 0).re = (logDeriv W 0).re := by rw [hldh]
    rw [hre_eq, hRe_sum, hlogC] at hbc'
    have e2 : -(4 / r) * (Real.log B - Lam) = -(4 / r) * Real.log B + (4 / r) * Lam := by ring
    rw [e2] at hbc'
    have e3 : (4 : ℝ) / r = 3 / (3 * r / 4) := by field_simp
    rw [e3] at hbc' ⊢
    linarith [hBr]
  have step2 : -(4 / r) * Real.log B + Goal ≤
      -(4 / r) * Real.log B + ∑ ρ ∈ S, (D ρ : ℝ) * BR ρ := by
    linarith [hGoal_le]
  rw [hGoalZ]
  exact le_trans step2 hbase


/-- LEAF: Iwaniec 1974 page 102, Lemma 10.
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102, Lemma 10, a
consequence of the maximum principle: if `F` is regular in `|s - s₀| < r` and there
`|F(s)| ≤ B |F(s₀)|`, then `Re F'/F (s₀) ≥ -(4/r) log B + Σ_ρ Re 1/(s₀ - ρ)`, the sum over the
zeros in `|s - s₀| < r/2`. Stated here for any finite set `Z` of distinct zeros in that circle,
which is weaker than the printed sum since every omitted term `Re 1/(s₀ - ρ)` is nonnegative
under the hypothesis that the zeros in the circle have real part at most `re s₀`. -/
theorem iwaniec_lemma10_1122 (F : ℂ → ℂ) (s₀ : ℂ) (r B : ℝ) (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball s₀ r)) (hF0 : F s₀ ≠ 0)
    (hB : ∀ s ∈ Metric.ball s₀ r, ‖F s‖ ≤ B * ‖F s₀‖)
    (hzeros : ∀ z ∈ Metric.ball s₀ (r / 2), F z = 0 → z.re ≤ s₀.re)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.ball s₀ (r / 2) ∧ F ρ = 0) :
    -(4 / r) * Real.log B + ∑ ρ ∈ Z, (1 / (s₀ - ρ)).re ≤ (logDeriv F s₀).re := by
  set G : ℂ → ℂ := fun w => F (s₀ + w) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 r) := by
    rw [hG]
    refine DifferentiableOn.comp hF ?_ ?_
    · exact (differentiable_const s₀).add differentiable_id |>.differentiableOn
    · intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_ball]
      simpa using hw
  have hG0 : G 0 = F s₀ := by
    rw [hG]; simp
  have hGB : ∀ s ∈ ball 0 r, ‖G s‖ ≤ B * ‖G 0‖ := by
    intro s hs
    have hs' : s₀ + s ∈ ball s₀ r := by
      rw [mem_ball]
      simpa using (mem_ball_zero_iff.mp hs)
    rw [hG]
    simpa using hB (s₀ + s) hs'
  have hGzeros : ∀ z ∈ ball 0 (r / 2), G z = 0 → z.re ≤ 0 := by
    intro z hz hz0
    rw [mem_ball_zero_iff] at hz
    have hz' : s₀ + z ∈ ball s₀ (r / 2) := by
      rw [mem_ball]
      simpa using hz
    have hz0' : F (s₀ + z) = 0 := by simpa [hG] using hz0
    have h1 := hzeros (s₀ + z) hz' hz0'
    simpa using h1
  have hZ' : ∀ z ∈ Z.image (fun ρ => ρ - s₀), z ∈ ball 0 (r / 2) ∧ G z = 0 := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hball, hzero⟩ := hZ ρ hρ
    rw [mem_ball] at hball
    rw [hG]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      simpa only [dist_eq_norm] using hball
    · simp [hzero]
  have hG0ne : G 0 ≠ 0 := by rw [hG0]; exact hF0
  have key := iwl10_core G r B hr hGd hG0ne hGB hGzeros _ hZ'
  have hld : logDeriv G 0 = logDeriv F s₀ := by
    have h1 : G = F ∘ (fun w => s₀ + w) := by
      funext w
      rw [hG]
      rfl
    rw [h1, logDeriv_comp (f := F) (g := fun w => s₀ + w)]
    · simp
    · exact hF.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball]
        simpa using hr))
    · exact (differentiableAt_const s₀).add differentiableAt_id
  rw [hld] at key
  have hsum : ∑ z ∈ Z.image (fun ρ => ρ - s₀), (1 / (0 - z)).re =
      ∑ ρ ∈ Z, (1 / (s₀ - ρ)).re := by
    have hinj : ∀ x ∈ Z, ∀ y ∈ Z, x - s₀ = y - s₀ → x = y := by
      intro x _ y _ h
      simpa using congrArg (fun w => w + s₀) h
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    congr 1
    ring
  rw [← hsum]
  exact key

/-- Iwaniec 1974 page 103, the bound at the centre used for displays (16) and (17), formerly a
MEDIUM leaf, now proved from Mathlib's `LSeries.mul_mu_eq_one` and the leaf
`iwaniec_inverse_series_bound1122` of `SPLIT_iwaniec_centre_lower1122`.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103, the line before
display (16): `|L(s₀, χ)|⁻¹ ≤ Σ |μ(n)| n^(-σ₀) < 1 / (σ₀ - 1)`, from the Euler product, with
`σ₀ = 1 + 5θ`. Stated for every character and `1 < σ ≤ 6/5`; on that range
`ζ(σ) / ζ(2σ) ≤ 1 / (σ - 1)`. -/
theorem iwaniec_centre_lower1122 (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q)
    (σ t : ℝ) (hσ : 1 < σ) (hσ' : σ ≤ 6 / 5) :
    σ - 1 ≤ ‖Lfun481 ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : 1 < s.re := by simp [hs, hσ]
  have hL : Lfun481 ψ s = LSeries (fun n => ψ n) s := by
    simp only [Lfun481, dif_neg hq0]
    exact DirichletCharacter.LFunction_eq_LSeries ψ hre
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one ψ hre
  have hb := iwaniec_inverse_series_bound1122 q ψ σ t hσ hσ'
  set A := LSeries (fun n => ψ n) s with hA
  set B := LSeries (fun n : ℕ => ψ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s with hB
  have hmul' : A * B = 1 := by
    rw [hA, hB]; convert hmul using 2
  have hn : ‖A‖ * ‖B‖ = 1 := by rw [← norm_mul, hmul', norm_one]
  have hσ1 : 0 < σ - 1 := by linarith
  rw [hL]
  have h1 : ‖B‖ * (σ - 1) ≤ 1 := by
    rw [le_div_iff₀ hσ1] at hb; exact hb
  nlinarith [norm_nonneg A, norm_nonneg B]

/-- LEAF: Iwaniec 1974 page 102, Lemma 9, as page 103 applies it before display (16).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102, Lemma 9, from
Theorem 1 of page 97: for a nonprincipal `χ` modulo `q ≥ 3`, `|L(s, χ)| < M` where
`Re s > 1 - η`. Page 103 uses it in the circle `|s - s₀| < η`, `s₀ = 1 + 5θ + iγ`, with `l`, `η`,
`M` taken at the height `γ`; see the QUESTION in the notes on this choice of height. -/
theorem iwaniec_lemma9_circle16_1122 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    ‖Lfun481 χ s‖ ≤ M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 χ hχ η s hre
  have h8 := iwaniec_lemma8_circle16_1122 q hq χ hχ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 χ.primitiveCharacter s‖ ≤ η⁻¹ * A := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 χ s‖ ≤ ‖Lfun481 χ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * A * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = η⁻¹ * P * A := by ring
    _ ≤ M := hN

/-- LEAF: Iwaniec 1974 page 103, Lemma 9 as applied before display (17).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103, the sentence
before display (17): for a nonprincipal `ψ`, here `χ²`, `L(s, ψ)` satisfies
`|L(s, ψ)| ≤ 2M` in the circle `|s - s₁| < η/2`, `s₁ = 1 + 5θ + 2iγ`, with `l`, `η`, `M` taken at
the height `γ`. From Lemma 9 of page 102; see the QUESTION in the notes on the factor `2`. -/
theorem iwaniec_lemma9_circle17_1122 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    ‖Lfun481 ψ s‖ ≤ 2 * M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 ψ hψ η s hre
  have h8 := iwaniec_lemma8_circle17_1122 q hq ψ hψ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 ψ.primitiveCharacter s‖ ≤ η⁻¹ * (2 * A) := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 ψ s‖ ≤ ‖Lfun481 ψ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * (2 * A) * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = 2 * (η⁻¹ * P * A) := by ring
    _ ≤ 2 * M := by linarith

/-- The size facts of page 102 for the parameters: `0 < θ ≤ 1/25`, `0 < η` and `12 θ < η`,
the last because `θ = η / (400 log M)` and `log M ≥ 100`. -/
theorem iwaniec_params1122 (q : ℕ) (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    0 < θ ∧ θ ≤ 1 / 25 ∧ 0 < η ∧ 12 * θ < η := by
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ht : 0 ≤ |γ| := abs_nonneg _
  have hbase : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hL1 : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  set L := Real.log (2 * l) with hL
  have hd : (1 : ℝ) ≤ ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact_mod_cast this
  have hlogd : 0 ≤ Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := Real.log_nonneg hd
  set D := Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) with hD
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hsplit : (l * L) ^ (3 / 4 : ℝ) = l ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
    Real.mul_rpow hl0 hL0
  have hlpow : l ^ (1 / 2 : ℝ) ≤ l ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : Real.sqrt l = l ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow l
  have hLpow : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hlhalf : 1 ≤ l ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl34 : 1 ≤ l ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hP : 1 ≤ (l * L) ^ (3 / 4 : ℝ) := by
    rw [hsplit]; exact one_le_mul_of_one_le_of_one_le hl34 hLpow
  have hden : 1 ≤ D + (l * L) ^ (3 / 4 : ℝ) := by linarith
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθle : θ ≤ 1 / 25 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set E := l ^ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) with hE
  have hEpos : 1 ≤ E := by rw [hE]; exact one_le_mul_of_one_le_of_one_le hlhalf hLpow
  have hηE : η = 1 / E := by rw [hη, hsqrt, hE]; exact (one_div _).symm
  have hηpos : 0 < η := by rw [hηE]; positivity
  have hEle : E ≤ (l * L) ^ (3 / 4 : ℝ) := by
    rw [hsplit, hE]
    exact mul_le_mul_of_nonneg_right hlpow (by linarith)
  refine ⟨hθpos, hθle, hηpos, ?_⟩
  rw [hθ, hηE, mul_one_div, div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

/-- `Lfun481` agrees with Mathlib's `LFunction` for a positive modulus. -/
theorem iwaniec_Lfun_eq1122 {q : ℕ} (hq : q ≠ 0) (ψ : DirichletCharacter ℂ q) :
    Lfun481 ψ = (haveI : NeZero q := ⟨hq⟩; DirichletCharacter.LFunction ψ) := by
  funext s
  simp only [Lfun481, dif_neg hq]

/-- For a nonprincipal character the zeros of `Lfun481` have real part below one, and the
function is differentiable everywhere. -/
theorem iwaniec_Lfun_facts1122 {q : ℕ} (hq : q ≠ 0) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) :
    Differentiable ℂ (Lfun481 ψ) ∧ ∀ z : ℂ, Lfun481 ψ z = 0 → z.re < 1 := by
  haveI : NeZero q := ⟨hq⟩
  rw [iwaniec_Lfun_eq1122 hq ψ]
  refine ⟨DirichletCharacter.differentiable_LFunction hψ, ?_⟩
  intro z hz
  by_contra h
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp h) hz

/-- A character with a nonreal value is nonprincipal. -/
theorem iwaniec_ne_one_of_nonreal1122 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) : χ ≠ 1 := by
  rintro rfl
  obtain ⟨a, ha⟩ := hnonreal
  apply ha
  by_cases hu : IsUnit a
  · simp [MulChar.one_apply hu]
  · simp [MulChar.map_nonunit _ hu]

/-- Display (16) of page 103, the exact statement of `iwaniec_display16_1122`, from Lemma 9 in
the circle about `s₀`, the bound at the centre, and Lemma 10 with the zero `ρ = s`. -/
theorem iwaniec_display16_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (s : ℂ) (l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|s.im| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (hzero : Lfun481 χ s = 0) (hreg : 1 - θ < s.re) (hlt : s.re < 1) :
    -(4 / η) * Real.log (M / (5 * θ)) + 1 / (1 + 5 * θ - s.re) ≤
      (logDeriv (Lfun481 χ) (((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, h12⟩ := iwaniec_params1122 q hq s.im l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hχ := iwaniec_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 χ hχ
  set s₀ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I with hs₀
  have hc := iwaniec_centre_lower1122 q (by omega) χ (1 + 5 * θ) s.im (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 χ s₀‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 χ s₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₀ η, ‖Lfun481 χ z‖ ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle16_1122 q hq χ hχ s.im l η M θ hl hη hM hθ z hz
    have h2 : M ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' hMnn
    linarith
  have hdiffS : s₀ - s = (((1 + 5 * θ - s.re : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp [hs₀]
  have hsball : s ∈ Metric.ball s₀ (η / 2) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hdiffS, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₀ (η / 2), Lfun481 χ z = 0 → z.re ≤ s₀.re := by
    intro z _ hz
    have := hre z hz
    have : s₀.re = 1 + 5 * θ := by simp [hs₀]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 χ) s₀ η (M / (5 * θ)) hηpos
    hdiff.differentiableOn hF0 hB hzeros {s} (by
      intro ρ hρ
      rw [Finset.mem_singleton] at hρ
      subst hρ
      exact ⟨hsball, hzero⟩)
  rw [Finset.sum_singleton, hdiffS] at key
  have hre1 : (1 / (((1 + 5 * θ - s.re : ℝ)) : ℂ)).re = 1 / (1 + 5 * θ - s.re) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at key
  exact key

/-- Display (17) of page 103, the exact statement of `iwaniec_display17_1122`, from Lemma 9 in
the circle about `s₁` for `χ²`, the bound at the centre, and Lemma 10 with no zero. -/
theorem iwaniec_display17_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    -(8 / η) * Real.log (2 * M / (5 * θ)) ≤
      (logDeriv (Lfun481 (χ ^ 2)) (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hψ := iwaniec_sq_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 (χ ^ 2) hψ
  set s₁ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I with hs₁
  have hc := iwaniec_centre_lower1122 q (by omega) (χ ^ 2) (1 + 5 * θ) (2 * γ) (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 (χ ^ 2) s₁‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 (χ ^ 2) s₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₁ (η / 2),
      ‖Lfun481 (χ ^ 2) z‖ ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle17_1122 q hq (χ ^ 2) hψ γ l η M θ hl hη hM hθ z hz
    have h2 : 2 * M ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' (by linarith)
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₁ (η / 2 / 2), Lfun481 (χ ^ 2) z = 0 → z.re ≤ s₁.re := by
    intro z _ hz
    have := hre z hz
    have : s₁.re = 1 + 5 * θ := by simp [hs₁]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 (χ ^ 2)) s₁ (η / 2) (2 * M / (5 * θ))
    (by linarith) hdiff.differentiableOn hF0 hB hzeros ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at key
  have h48 : 4 / (η / 2) = 8 / η := by field_simp; ring
  rw [h48] at key
  exact key


/- verification block (scratch only, not for the lab tree) -/
#print axioms LeanLab.LPZ2007.cf_logDeriv_eq
#print axioms LeanLab.LPZ2007.cf_logDeriv_re
#print axioms LeanLab.LPZ2007.cf_norm_zero
#print axioms LeanLab.LPZ2007.iwaniec_centre_lower1122
#print axioms LeanLab.LPZ2007.iwaniec_params1122
#print axioms LeanLab.LPZ2007.iwaniec_Lfun_facts1122
#print axioms LeanLab.LPZ2007.iwaniec_display17_1122_split

end

end LeanLab.LPZ2007
