/-
Montgomery and Vaughan 1974 pages 79 to 81. Matrix form of the real line cancellation.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795HilbertQuadratic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Pi.Bounds

namespace LeanLab.BHP1997.Task795

open Classical Complex Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {ι : Type*}

private noncomputable def invGap (lam : ι → ℝ) (i j : ι) : ℝ := (lam i - lam j)⁻¹

private theorem invGap_self (lam : ι → ℝ) (i : ι) : invGap lam i i = 0 := by
  simp [invGap]

private theorem invGap_skew (lam : ι → ℝ) (i j : ι) : invGap lam i j = - invGap lam j i := by
  unfold invGap
  rw [show lam i - lam j = -(lam j - lam i) by ring, inv_neg]

private noncomputable def hilbertMatrix (lam δ : ι → ℝ) : Matrix ι ι ℂ :=
  of fun i j => ((Real.sqrt (δ i) * Real.sqrt (δ j) * invGap lam i j : ℝ) : ℂ) * Complex.I

private theorem hilbertMatrix_isHermitian (lam δ : ι → ℝ) : (hilbertMatrix lam δ).IsHermitian := by
  ext i j
  simp only [hilbertMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul,
    RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [invGap_skew lam j i]
  push_cast
  ring

variable [Fintype ι] [DecidableEq ι]

private noncomputable def gapPotential (lam δ : ι → ℝ) (i : ι) : ℝ :=
  ∑ r, δ r * invGap lam i r

private theorem sum_gap_erase_pair (lam δ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ r ∈ (Finset.univ.erase i).erase j, δ r * invGap lam i r) =
      gapPotential lam δ i - δ j * invGap lam i j := by
  unfold gapPotential
  conv_rhs => rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    invGap_self, mul_zero, add_zero]
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  conv_rhs => rw [← Finset.sum_erase_add (Finset.univ.erase i) _ hj, add_sub_cancel_right]

private theorem gap_product_offdiag (lam δ : ι → ℝ) (hlam : Function.Injective lam)
    {i j : ι} (hij : i ≠ j) :
    (∑ r, δ r * invGap lam i r * invGap lam r j) =
      (gapPotential lam δ i - gapPotential lam δ j -
        (δ i + δ j) * invGap lam i j) * invGap lam i j := by
  let T := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have h₁ := sum_gap_erase_pair lam δ hij
  have h₂ := sum_gap_erase_pair lam δ hij.symm
  have he : (Finset.univ.erase j).erase i = T := by
    unfold T
    ext r
    simp [and_comm]
  rw [he, invGap_skew lam j i] at h₂
  have hT₂ : (∑ r ∈ T, δ r * invGap lam r j) =
      -gapPotential lam δ j - δ i * invGap lam i j := by
    calc
      _ = -∑ r ∈ T, δ r * invGap lam j r := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [invGap_skew lam r j, mul_neg]
      _ = _ := by rw [h₂]; ring
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), invGap_self, mul_zero, zero_mul,
    add_zero, ← Finset.sum_erase_add (Finset.univ.erase i) _ hj, invGap_self, mul_zero, add_zero]
  change (∑ r ∈ T, δ r * invGap lam i r * invGap lam r j) = _
  calc
    _ = (∑ r ∈ T, δ r * (invGap lam i r + invGap lam r j)) * invGap lam i j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hrj, hri⟩ := by simpa only [T, Finset.mem_erase, Finset.mem_univ, and_true] using hr
      have h₁ : lam i - lam r ≠ 0 := sub_ne_zero.mpr (hlam.ne hri.symm)
      have h₂ : lam r - lam j ≠ 0 := sub_ne_zero.mpr (hlam.ne hrj)
      have h₃ : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hlam.ne hij)
      unfold invGap
      field_simp [h₁, h₂, h₃]
      ring
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [h₁, hT₂]
      ring

private noncomputable def gapMajorant (lam δ : ι → ℝ) : Matrix ι ι ℂ :=
  of fun i j => if i = j then
    ((δ i * ∑ r, δ r * (invGap lam r i) ^ 2 : ℝ) : ℂ)
  else
    ((Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) * (invGap lam i j) ^ 2 : ℝ) : ℂ)

omit [DecidableEq ι] in
private theorem hilbertMatrix_square_apply (lam δ : ι → ℝ) (hδ : ∀ r, 0 ≤ δ r) (i j : ι) :
    (hilbertMatrix lam δ * hilbertMatrix lam δ) i j =
      -((Real.sqrt (δ i) * Real.sqrt (δ j) : ℝ) : ℂ) *
        ((∑ r, δ r * invGap lam i r * invGap lam r j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [hilbertMatrix, Matrix.of_apply, Complex.ofReal_mul]
  have hs : ((Real.sqrt (δ r) : ℝ) : ℂ) ^ 2 = (δ r : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hδ r)
  linear_combination
    (((Real.sqrt (δ i) : ℝ) : ℂ) * ((Real.sqrt (δ j) : ℝ) : ℂ) *
      (invGap lam i r : ℂ) * (invGap lam r j : ℂ)) *
      (Complex.I ^ 2 * hs + (δ r : ℂ) * Complex.I_sq)

private theorem hilbertMatrix_square (lam δ : ι → ℝ) (hlam : Function.Injective lam)
    (hδ : ∀ r, 0 ≤ δ r) :
    let A := hilbertMatrix lam δ
    let P := Matrix.diagonal (fun i => (gapPotential lam δ i : ℂ))
    A * A = gapMajorant lam δ + Complex.I • (P * A - A * P) := by
  dsimp only
  ext i j
  rw [hilbertMatrix_square_apply lam δ hδ]
  have hd : ((Matrix.diagonal fun i => (gapPotential lam δ i : ℂ)) * hilbertMatrix lam δ -
         hilbertMatrix lam δ * Matrix.diagonal fun i => (gapPotential lam δ i : ℂ)) i j =
       ((gapPotential lam δ i : ℂ) - gapPotential lam δ j) * hilbertMatrix lam δ i j := by
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul]
    ring
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd]
  by_cases he : i = j
  · subst j
    have hn : (∑ r, δ r * invGap lam i r * invGap lam r i) =
        -∑ r, δ r * (invGap lam r i) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [invGap_skew lam i r]
      ring
    rw [hn, ← pow_two, Real.sq_sqrt (hδ i)]
    simp only [gapMajorant, Matrix.of_apply, ite_true, sub_self, zero_mul, mul_zero,
      add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  · rw [gap_product_offdiag lam δ hlam he]
    simp only [gapMajorant, hilbertMatrix, Matrix.of_apply, ite_eq_right he, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow]
    linear_combination
      -(((Real.sqrt (δ i) : ℝ) : ℂ) * ((Real.sqrt (δ j) : ℝ) : ℂ) *
        ((gapPotential lam δ i : ℂ) - gapPotential lam δ j) * (invGap lam i j : ℂ)) *
        Complex.I_sq


private theorem gapMajorant_energy_bound (lam δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hgap : ∀ r s, r ≠ s → δ r ≤ |lam r - lam s|) (v : ι → ℂ) :
    ‖star v ⬝ᵥ gapMajorant lam δ *ᵥ v‖ ≤ 21 * ∑ i, ‖v i‖ ^ 2 := by
  let z (i : ι) := Real.sqrt (δ i) * ‖v i‖
  have hz (i : ι) : 0 ≤ z i := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hzenergy (i : ι) : z i ^ 2 / δ i = ‖v i‖ ^ 2 := by
    rw [show z i ^ 2 = δ i * ‖v i‖ ^ 2 by
      dsimp only [z]
      rw [mul_pow, Real.sq_sqrt (hδ i).le]]
    field_simp [(hδ i).ne']
  have hK (i j : ι) : (invGap lam i j) ^ 2 = squaredGapKernel lam i j := by
    simp only [invGap, squaredGapKernel, one_div, inv_pow]
  have hdiag (i : ι) : δ i * (∑ r, δ r * (invGap lam r i) ^ 2) ≤ 4 := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), invGap_self]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have hb := weighted_inverse_square_gap_bound Finset.univ lam δ i (Finset.mem_univ i)
      (fun r _ => hδ r) (fun r _ s _ => hgap r s)
    have hconv : (∑ r ∈ Finset.univ.erase i, δ r * (invGap lam r i) ^ 2) =
        ∑ r ∈ Finset.univ.erase i, δ r / |lam r - lam i| ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [sq_abs, hK]
      simp [squaredGapKernel, div_eq_mul_inv]
    rw [hconv]
    calc
      _ ≤ δ i * (4 / δ i) := mul_le_mul_of_nonneg_left hb (hδ i).le
      _ = 4 := by field_simp [(hδ i).ne']
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  calc
    _ ≤ ∑ i, ∑ j, ‖star v i * gapMajorant lam δ i j * v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ((if i = j then 4 * ‖v i‖ ^ 2 else 0) +
        z i * z j * (δ i + δ j) * squaredGapKernel lam i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp only [gapMajorant, Matrix.of_apply, ite_true, norm_mul, Pi.star_apply,
          norm_star, Complex.norm_real, Real.norm_eq_abs, squaredGapKernel, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
          div_zero, mul_zero, add_zero]
        have hp : 0 ≤ ∑ r, δ r * (invGap lam r i) ^ 2 :=
          Finset.sum_nonneg fun r _ => mul_nonneg (hδ r).le (sq_nonneg _)
        rw [abs_of_nonneg (hδ i).le, abs_of_nonneg hp]
        nlinarith [mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg ‖v i‖)]
      · simp only [gapMajorant, Matrix.of_apply, ite_eq_right hij, norm_mul, Pi.star_apply,
          norm_star, Complex.norm_real, Real.norm_eq_abs, zero_add]
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (add_nonneg (hδ i).le (hδ j).le), abs_of_nonneg (sq_nonneg _), ← hK]
        dsimp only [z]
        exact le_of_eq (by ring)
    _ ≤ 21 * ∑ i, ‖v i‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum]
      have hb := weighted_squared_gap_quadratic_bound lam δ z hδ hgap hz
      simp only [hzenergy] at hb
      linarith

private theorem norm_hilbertMatrix_le (lam δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hgap : ∀ r s, r ≠ s → δ r ≤ |lam r - lam s|) :
    ‖hilbertMatrix lam δ‖ ≤ 3 * Real.pi / 2 := by
  let A := hilbertMatrix lam δ
  let P := Matrix.diagonal (fun i => (gapPotential lam δ i : ℂ))
  have hA : A.IsHermitian := hilbertMatrix_isHermitian lam δ
  have hlam : Function.Injective lam := by
    intro i j he
    by_contra hne
    have h := hgap i j hne
    rw [he, sub_self, abs_zero] at h
    exact (not_le_of_gt (hδ i)) h
  have hSquare : A * A = gapMajorant lam δ + Complex.I • (P * A - A * P) :=
    hilbertMatrix_square lam δ hlam (fun i => (hδ i).le)
  have hroot (i : ι) : |hA.eigenvalues i| ≤ 3 * Real.pi / 2 := by
    let μ := hA.eigenvalues i
    let v := ⇑(hA.eigenvectorBasis i)
    have he : A *ᵥ v = (μ : ℂ) • v := by
      ext j
      exact congrFun (hA.mulVec_eigenvectorBasis i) j
    have hleft : star v ᵥ* A = (μ : ℂ) • star v := by
      have hs := congrArg star he
      simpa only [Matrix.star_mulVec, hA.eq, star_smul, RCLike.star_def, Complex.conj_ofReal] using hs
    have hcomm : star v ⬝ᵥ (P * A - A * P) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec v P A, he,
        Matrix.mulVec_smul, dotProduct_smul, ← Matrix.mulVec_mulVec v A P,
        Matrix.dotProduct_mulVec (star v) A (P *ᵥ v), hleft, smul_dotProduct,
        sub_self]
    have hvnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hvenergy : ∑ r, ‖v r‖ ^ 2 = 1 := by
      change (∑ r, ‖(hA.eigenvectorBasis i).ofLp r‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq, hvnorm, one_pow]
    have hvdot : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm]
      simp only [v, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hvnorm, one_pow, RCLike.ofReal_one]
    have hsquareDot : (μ : ℂ) ^ 2 = star v ⬝ᵥ gapMajorant lam δ *ᵥ v := by
      have hh := congrArg (fun B : Matrix ι ι ℂ => star v ⬝ᵥ B *ᵥ v) hSquare
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, dotProduct_smul,
        dotProduct_smul, hvdot, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, hcomm] at hh
      simpa only [smul_eq_mul, pow_two, mul_one, mul_zero, add_zero] using hh
    have hb := gapMajorant_energy_bound lam δ hδ hgap v
    rw [← hsquareDot, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hvenergy, mul_one] at hb
    by_contra hnot
    have hh := lt_of_not_ge hnot
    have hpi := Real.pi_gt_d2
    nlinarith [sq_abs μ, sq_nonneg (Real.pi - 3.14),
      mul_pos (sub_pos.mpr hh) (show 0 < |μ| + 3 * Real.pi / 2 by linarith [abs_nonneg μ])]
  change ‖A‖ ≤ 3 * Real.pi / 2
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
  change ‖(hA.eigenvalues i : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hroot i


private theorem hilbert_inequality_univ (lam δ : ι → ℝ) (x : ι → ℂ)
    (hδ : ∀ i, 0 < δ i) (hgap : ∀ r s, r ≠ s → δ r ≤ |lam r - lam s|) :
    ‖∑ r, ∑ s, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤
      3 * Real.pi / 2 * ∑ r, ‖x r‖ ^ 2 / δ r := by
  let v (r : ι) := (starRingEnd ℂ) (x r) / (Real.sqrt (δ r) : ℂ)
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  let A := hilbertMatrix lam δ
  have hs (r : ι) : ((Real.sqrt (δ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hδ r)).ne'
  have hform : star v ⬝ᵥ A *ᵥ v =
      Complex.I * ∑ r, ∑ s, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) := by
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.star_apply, v, A, hilbertMatrix, Matrix.of_apply, RCLike.star_def, map_div₀,
      Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul, invGap, Complex.ofReal_inv]
    simp only [div_eq_mul_inv]
    calc
      _ = (((Real.sqrt (δ r) : ℝ) : ℂ) * ((Real.sqrt (δ r) : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt (δ s) : ℝ) : ℂ) * ((Real.sqrt (δ s) : ℝ) : ℂ)⁻¹) *
          (Complex.I * (x r * (starRingEnd ℂ) (x s) * (((lam r - lam s : ℝ) : ℂ))⁻¹)) := by ring
      _ = _ := by simp [hs]
  have hwenergy : ‖w‖ ^ 2 = ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro r _
    change ‖v r‖ ^ 2 = _
    rw [show ‖v r‖ = ‖x r‖ / Real.sqrt (δ r) by
      simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]]
    rw [div_pow, Real.sq_sqrt (hδ r).le]
  have hdot : ‖star v ⬝ᵥ A *ᵥ v‖ ≤ 3 * Real.pi / 2 * ‖w‖ ^ 2 := by
    let Aw := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ w)
    have heq : star v ⬝ᵥ A *ᵥ v = inner ℂ w Aw := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [heq]
    calc
      _ ≤ ‖w‖ * ‖Aw‖ := norm_inner_le_norm w Aw
      _ ≤ ‖w‖ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A w) (norm_nonneg _)
      _ ≤ ‖w‖ * (3 * Real.pi / 2 * ‖w‖) := by
        gcongr
        exact norm_hilbertMatrix_le lam δ hδ hgap
      _ = _ := by ring
  simpa only [hform, norm_mul, Complex.norm_I, one_mul, hwenergy] using hdot

/-- Montgomery and Vaughan 1974 page 74, Theorem 2 and display 1.7.
This is the exact cited statement behind P0069 page 52 display 5.21. -/
theorem mv_hilbert_inequality (S : Finset ℕ) (lam δ : ℕ → ℝ) (x : ℕ → ℂ)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ r ≤ |lam r - lam s|) :
    ‖∑ r ∈ S, ∑ s ∈ S.erase r, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤
      3 * Real.pi / 2 * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r := by
  have h := hilbert_inequality_univ (ι := S) (lam ∘ Subtype.val) (δ ∘ Subtype.val)
    (x ∘ Subtype.val) (fun i => hδ i i.property)
    (fun r s hrs => hgap r r.property s s.property (fun he => hrs (Subtype.ext he)))
  simp only [Function.comp_apply] at h
  have hE : (∑ r : S, ‖x (r : ℕ)‖ ^ 2 / δ r) = ∑ r ∈ S, ‖x r‖ ^ 2 / δ r :=
    (Finset.sum_subtype S (fun _ => Iff.rfl) (fun r => ‖x r‖ ^ 2 / δ r)).symm
  have hFull : (∑ r : S, ∑ s : S, x r * (starRingEnd ℂ) (x s) /
      ((lam r - lam s : ℝ) : ℂ)) = ∑ r ∈ S, ∑ s ∈ S.erase r,
        x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) := by
    calc
      _ = ∑ r : S, ∑ s ∈ S, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro r _
        exact (Finset.sum_subtype S (fun _ => Iff.rfl)
          (fun s => x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ))).symm
      _ = ∑ r ∈ S, ∑ s ∈ S, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) :=
        (Finset.sum_subtype S (fun _ => Iff.rfl)
          (fun r => ∑ s ∈ S, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [← Finset.sum_erase_add S _ hr]
        simp
  rwa [← hFull, ← hE]

end LeanLab.BHP1997.Task795
