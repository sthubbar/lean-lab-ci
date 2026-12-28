import LeanLab.LPZ2007.SPLIT_P08_eq25

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real
open Classical

/-- LEAF: Step 1 of the proof: on the reduced arc cells, expand the
squared difference of two continuous mode families and apply the
weighted two-square inequality with parameter tau, then sum over all
cells. -/
theorem p08_leaf_cell_energy_comparison (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ t, Continuous (f t)) (hg : ∀ t, Continuous (g t))
    {tau : ℝ} (htau : 0 < tau) :
    ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
      (tau * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) +
        tau⁻¹ * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2)) / 2 := by
  classical
  have he (α : ℝ) : ‖e (-(n * α))‖ = 1 := by
    calc
      ‖e (-(n * α))‖ = ‖Complex.exp (2 * π * Complex.I * (-(n * α) : ℝ))‖ := rfl
      _ = Real.exp ((2 * π * Complex.I * (-(n * α) : ℝ) : ℂ).re) := by
        rw [Complex.norm_exp]
      _ = Real.exp 0 := by
        simp [Complex.ext_iff, Complex.I_re_zero, Complex.I_im_one, Complex.mul_re, Complex.mul_im]
        <;> ring_nf <;> norm_num
      _ = 1 := by norm_num [Real.exp_zero]
  have hphase : Continuous (fun α : ℝ => e (-(n * α))) := by
    unfold e
    fun_prop
  let d (a : ℕ × ℕ) (α : ℝ) := ‖f a α - g a α‖ ^ 2
  let u (a : ℕ × ℕ) (α : ℝ) := ‖f a α + g a α‖ ^ 2
  have hd (a : ℕ × ℕ) : Continuous (d a) := ((hf a).sub (hg a)).norm.pow 2
  have hu (a : ℕ × ℕ) : Continuous (u a) := ((hf a).add (hg a)).norm.pow 2
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ eq25ArcIndices P,
        (tau * (∫ α in eq25ArcCell X P a, d a α) +
          tau⁻¹ * (∫ α in eq25ArcCell X P a, u a α)) / 2 := by
      apply sum_le_sum
      intro a _
      have hfi : IntegrableOn (fun α => f a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hf a).pow 2).mul hphase).integrableOn_Icc
      have hgi : IntegrableOn (fun α => g a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hg a).pow 2).mul hphase).integrableOn_Icc
      have hpoint (α : ℝ) :
          f a α ^ 2 * e (-(n * α)) - g a α ^ 2 * e (-(n * α)) =
            (f a α - g a α) * (f a α + g a α) * e (-(n * α)) := by ring
      rw [← integral_sub hfi hgi]
      simp_rw [hpoint]
      calc
        _ ≤ ∫ α in eq25ArcCell X P a, ‖(f a α - g a α) * (f a α + g a α) * e (-(n * α))‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ * ‖f a α + g a α‖ := by
          simp only [norm_mul, he, mul_one]
        _ ≤ ∫ α in eq25ArcCell X P a, (tau * d a α + tau⁻¹ * u a α) / 2 := by
          apply setIntegral_mono_on
            (((hf a).sub (hg a)).norm.mul ((hf a).add (hg a)).norm).integrableOn_Icc
            (((continuous_const.mul (hd a)).add (continuous_const.mul (hu a))).div_const 2).integrableOn_Icc
            measurableSet_Icc
          intro α _
          let x := ‖f a α - g a α‖
          let y := ‖f a α + g a α‖
          change x * y ≤ (tau * x ^ 2 + tau⁻¹ * y ^ 2) / 2
          have hsq := mul_nonneg (inv_nonneg.mpr htau.le) (sq_nonneg (tau * x - y))
          have hid : tau⁻¹ * (tau * x - y) ^ 2 = tau * x ^ 2 - 2 * x * y + tau⁻¹ * y ^ 2 := by
            field_simp
            ring
          linarith only [hsq, hid]
        _ = _ := by
          rw [integral_div, integral_add, integral_const_mul, integral_const_mul]
          · exact (continuous_const.mul (hd a)).integrableOn_Icc
          · exact (continuous_const.mul (hu a)).integrableOn_Icc
    _ = _ := by rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]

/-- LEAF: Step 2 of the proof: dissecting the primitive prime arc and
applying Parseval on the enclosed interval bounds the squared norm of
the prime arc sum over all reduced cells by a constant times X log X. -/
theorem p08_leaf_prime_arc_energy {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ (X : ℝ)) (hsep : 2 * P ^ 2 < (X : ℝ)) (hcut : P ≤ Y) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
        (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
      18 * (X : ℝ) * Real.log (X : ℝ) := by
  sorry

/-- LEAF: Step 3 of the proof: expanding the companion squared norm
bounds its cell energy by eight times the prime arc energy plus twice
the residual energy. -/
theorem p08_leaf_companion_energy {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ (X : ℝ)) (hsep : 2 * P ^ 2 < (X : ℝ)) (hcut : P ≤ Y)
    (g : ℕ × ℕ → ℝ → ℂ) (hg : ∀ t, Continuous (g t)) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
          (α - (t.2 : ℝ) / (t.1 + 1)) + g t α‖ ^ 2) ≤
      8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) +
      2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1)) - g t α‖ ^ 2) := by
  sorry

/-- LEAF: Step 4 of the proof: explicit formula truncation, tall-mode
energy bounds, the zero-family count and the conductor gap give a far
residual energy estimate with exponential decay in H, a square-root
height factor and a power saving. -/
theorem p08_leaf_far_residual_energy :
    ∃ c A H0 T0 : ℝ, 0 < c ∧ 0 < A ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T →
        ∀ (κ : ℝ) (M : ℕ), 0 < κ →
          ∃ (ε σ : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧
            ∀ X : ℕ, X0 ≤ X → ∀ P : ℝ,
              ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                        (α - (t.2 : ℝ) / (t.1 + 1)) -
                      ∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
                    A * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) *
                      (X : ℝ) ^ (-σ) / Real.log (X : ℝ) := by
  sorry

private theorem p08_cont_prime_arc (q : ℕ) [NeZero q] (a X : ℕ) (Y : ℝ) :
    Continuous (fun η : ℝ => eq25PrimitivePrimeArc q a X Y η) := by
  unfold eq25PrimitivePrimeArc e
  fun_prop

private theorem p08_cont_zero_mode (X : ℕ) (ε : ℝ) (ρ : ℂ) :
    Continuous (fun η : ℝ => eq25ZeroMode836 X ε ρ η) := by
  unfold eq25ZeroMode836 e
  fun_prop

private theorem p08_sing_nonneg (n : ℕ) : 0 ≤ sing n := by
  unfold sing
  refine tprod_nonneg fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  split_ifs
  · exact div_nonneg (by linarith) (by linarith)
  · have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith

private theorem p08_sep_of_range {X : ℕ} (hX64n : 64 ≤ X) {P : ℝ}
    (hPlo : ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P) (hPhi : P ≤ (X : ℝ) ^ (0.41 : ℝ)) :
    2 * P ^ 2 < (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hX1
  have hX64 : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX64n
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le ?_ hPlo
    exact Real.rpow_pos_of_pos (by positivity) _
  have hPow2 : (2 : ℝ) < (X : ℝ) ^ (0.18 : ℝ) := by
    have h1 : (2 : ℝ) < (2 : ℝ) ^ (1.08 : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (1 : ℝ) < 1.08)
    have h2 : ((2 : ℝ) ^ (1.08 : ℝ)) = (64 : ℝ) ^ (0.18 : ℝ) := by
      rw [show (1.08 : ℝ) = ((6 : ℕ) : ℝ) * 0.18 by norm_num,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2six : (2 : ℝ) ^ (((6 : ℕ) : ℝ)) = 64 := by
        rw [Real.rpow_natCast]
        norm_num
      rw [h2six]
    calc (2 : ℝ) < (2 : ℝ) ^ (1.08 : ℝ) := h1
      _ = (64 : ℝ) ^ (0.18 : ℝ) := h2
      _ ≤ (X : ℝ) ^ (0.18 : ℝ) := Real.rpow_le_rpow (by norm_num) hX64 (by norm_num)
  have hP2 : P ^ 2 ≤ ((X : ℝ) ^ (0.41 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hPpos.le hPhi 2
  have hP2' : P ^ 2 ≤ (X : ℝ) ^ (0.82 : ℝ) := by
    calc P ^ 2 = P ^ ((2 : ℝ)) := (Real.rpow_natCast P 2).symm
      _ ≤ ((X : ℝ) ^ (0.41 : ℝ)) ^ ((2 : ℝ)) :=
          Real.rpow_le_rpow hPpos.le hPhi (by norm_num)
      _ = (X : ℝ) ^ (0.41 * (2 : ℝ)) := (Real.rpow_mul hXpos.le 0.41 2).symm
      _ = (X : ℝ) ^ (0.82 : ℝ) := by norm_num
  have hmul : 2 * (X : ℝ) ^ (0.82 : ℝ) < (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) := by
    exact mul_lt_mul_of_pos_right hPow2 (Real.rpow_pos_of_pos hXpos _)
  have hsum : (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos (0.18 : ℝ) (0.82 : ℝ)]
    norm_num
  calc 2 * P ^ 2 ≤ 2 * (X : ℝ) ^ (0.82 : ℝ) :=
        mul_le_mul_of_nonneg_left hP2' (by norm_num)
    _ < (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) := hmul
    _ = (X : ℝ) := hsum

private theorem p08_scalar_algebra (X σ A W Efar Esum tau : ℝ)
    (hX : (1 : ℝ) ≤ X) (hσ : 0 < σ) (hlog1 : (1 : ℝ) ≤ Real.log X)
    (hA : 0 < A) (hW : 0 ≤ W)
    (htau : tau = X ^ σ * Real.log X)
    (hEfar : Efar ≤ A * W * X ^ (-σ) / Real.log X)
    (hEsum : Esum ≤ 144 * X * Real.log X + 2 * Efar) :
    (tau * Efar + tau⁻¹ * Esum) / 2 ≤ 3 * A / 2 * W + 72 * X ^ (1 - σ) := by
  rw [htau]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
  have hsigpos : 0 < X ^ σ := Real.rpow_pos_of_pos hXpos σ
  have htau_pos : 0 < X ^ σ * Real.log X := mul_pos hsigpos hlogpos
  have hXmulneg : X ^ σ * X ^ (-σ) = 1 := by
    rw [Real.rpow_neg hXpos.le σ]
    field_simp [ne_of_gt hsigpos]
  have hTerm1 : (X ^ σ * Real.log X) * (A * W * X ^ (-σ) / Real.log X) = A * W := by
    calc (X ^ σ * Real.log X) * (A * W * X ^ (-σ) / Real.log X)
        = (A * W) * (X ^ σ * X ^ (-σ)) * (Real.log X / Real.log X) := by ring
      _ = (A * W) * 1 * 1 := by rw [hXmulneg, div_self hlogpos.ne']
      _ = A * W := by ring
  have hfarTerm : (X ^ σ * Real.log X) * Efar ≤ A * W := by
    have hm := mul_le_mul_of_nonneg_left hEfar htau_pos.le
    exact hm.trans_eq hTerm1
  have hX1sub : X ^ (1 - σ) = X * X ^ (-σ) := by
    rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add hXpos 1 (-σ), Real.rpow_one]
  have hlogsq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
    have hl0 : 0 ≤ Real.log X := hlogpos.le
    have := mul_le_mul hlog1 hlog1 (by norm_num : (0 : ℝ) ≤ 1) hl0
    simpa [pow_two] using this
  have hXneg2 : X ^ (-2 * σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by nlinarith [hσ])
  have hfrac : X ^ (-2 * σ) / (Real.log X) ^ 2 ≤ 1 := by
    rw [div_le_one (by linarith [hlogsq])]
    exact hXneg2.trans hlogsq
  have hnonneg : 0 ≤ 2 * A * W :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) hW
  have hW2 : 2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) ≤ 2 * A * W := by
    have := mul_le_mul_of_nonneg_left hfrac hnonneg
    simpa [mul_assoc] using this
  have hfirst : (X ^ σ * Real.log X)⁻¹ * (144 * X * Real.log X) =
      144 * X ^ (1 - σ) := by
    rw [mul_inv_rev]
    calc ((Real.log X)⁻¹ * (X ^ σ)⁻¹) * (144 * X * Real.log X)
        = 144 * (X * (X ^ σ)⁻¹) * ((Real.log X)⁻¹ * Real.log X) := by ring
      _ = 144 * (X * (X ^ σ)⁻¹) * 1 := by rw [inv_mul_cancel₀ hlogpos.ne']
      _ = 144 * (X * X ^ (-σ)) := by
            rw [← Real.rpow_neg hXpos.le σ]
            ring
      _ = 144 * X ^ (1 - σ) := by rw [hX1sub]
  have heq : (X ^ σ * Real.log X)⁻¹ *
      (2 * (A * W * X ^ (-σ) / Real.log X)) =
      2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) := by
    rw [mul_inv_rev]
    have hpow : (X ^ σ)⁻¹ = X ^ (-σ) := (Real.rpow_neg hXpos.le σ).symm
    rw [hpow]
    simp_rw [div_eq_mul_inv]
    have hlog2 : ((Real.log X) ^ 2)⁻¹ =
        (Real.log X)⁻¹ * (Real.log X)⁻¹ := by
      rw [show (Real.log X) ^ 2 = Real.log X * Real.log X by ring,
        mul_inv_rev, mul_comm]
    have hpow2 : X ^ (-2 * σ) = X ^ (-σ) * X ^ (-σ) := by
      rw [← Real.rpow_add hXpos (-σ) (-σ)]
      congr 1
      ring
    rw [hlog2, hpow2]
    ring
  have hsumTerm : (X ^ σ * Real.log X)⁻¹ * Esum ≤ 144 * X ^ (1 - σ) + 2 * A * W := by
    have hm := mul_le_mul_of_nonneg_left hEsum (inv_nonneg.mpr htau_pos.le)
    have hsplit : (X ^ σ * Real.log X)⁻¹ *
        (144 * X * Real.log X + 2 * Efar) =
        (X ^ σ * Real.log X)⁻¹ * (144 * X * Real.log X) +
        (X ^ σ * Real.log X)⁻¹ * (2 * Efar) := by ring
    have hsecond : (X ^ σ * Real.log X)⁻¹ * (2 * Efar) ≤ 2 * A * W := by
      have h2 : 2 * Efar ≤ 2 * (A * W * X ^ (-σ) / Real.log X) := by linarith
      have hm2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr htau_pos.le)
      have heq2 : (X ^ σ * Real.log X)⁻¹ *
          (2 * (A * W * X ^ (-σ) / Real.log X)) =
          2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) := by
        simpa [mul_assoc] using heq
      refine hm2.trans ?_
      rw [heq2]
      exact hW2
    refine hm.trans ?_
    rw [hsplit, hfirst]
    exact add_le_add (le_refl (144 * X ^ (1 - σ))) hsecond
  calc ((X ^ σ * Real.log X) * Efar + (X ^ σ * Real.log X)⁻¹ * Esum) / 2
      ≤ (A * W + (144 * X ^ (1 - σ) + 2 * A * W)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact add_le_add hfarTerm hsumTerm
    _ = 3 * A / 2 * W + 72 * X ^ (1 - σ) := by ring

/-- CONDITIONAL ON the four LEAF sorries above. The split assembly: the
target statement follows from the four leaves by the cell energy
comparison, the companion and prime energy bounds, and the far residual
estimate. -/
theorem p08_truncation_estimate_split :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∀ (κ : ℝ) (M : ℕ), 0 < κ →
        ∃ (ε σ D : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ 0 ≤ D ∧
          ∀ X : ℕ, X0 ≤ X →
            ∀ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                      (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
                    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
                          e (-(n * α))‖ ≤
                    B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  obtain ⟨c, A, H0, T0, hc, hA, hfar⟩ := p08_leaf_far_residual_energy
  refine ⟨c, 3 * A / 2, H0, T0, hc, ?_⟩
  intro H T hH hT κ M hκ
  obtain ⟨ε, σ, Xr, hε, hε2, hσ, hfar'⟩ := hfar H T hH hT κ M hκ
  refine ⟨ε, σ, 72, max Xr 64, hε, hε2, hσ, by norm_num, ?_⟩
  intro X hX P hPlo hPhi K r χ ρ hr0 hχ0 hρ0 hmem hfib hKM hgap n heven hnlo hnhi
  have hXr : Xr ≤ X := (le_max_left _ _).trans hX
  have hX64n : 64 ≤ X := (le_max_right _ _).trans hX
  have hX1n : 1 ≤ X := by omega
  have hX3n : 3 ≤ X := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1n
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hX1
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3n
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3X
    simpa using hlog3.trans this
  let Y : ℝ := (X : ℝ) ^ (1 - ε)
  let f : ℕ × ℕ → ℝ → ℂ := fun t α =>
    eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y (α - (t.2 : ℝ) / (t.1 + 1))
  let g : ℕ × ℕ → ℝ → ℂ := fun t α =>
    ∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
      eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))
  have hf : ∀ t, Continuous (f t) := by
    intro t
    dsimp [f]
    exact (p08_cont_prime_arc (t.1 + 1) t.2 X Y).comp (by fun_prop)
  have hg : ∀ t, Continuous (g t) := by
    intro t
    dsimp [g]
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul ((p08_cont_zero_mode X ε (ρ i)).comp (by fun_prop))
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le ?_ hPlo
    exact Real.rpow_pos_of_pos (by positivity) _
  have hPX : P ≤ (X : ℝ) := by
    have hpow : (X : ℝ) ^ (0.41 : ℝ) ≤ (X : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (0.41 : ℝ) ≤ 1)
    exact hPhi.trans hpow
  have hcut : P ≤ Y := by
    have hexp : (0.41 : ℝ) ≤ 1 - ε := by linarith
    have hpow : (X : ℝ) ^ (0.41 : ℝ) ≤ (X : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp
    exact hPhi.trans hpow
  have hsep : 2 * P ^ 2 < (X : ℝ) := p08_sep_of_range hX64n hPlo hPhi
  have hPrime := p08_leaf_prime_arc_energy hX1n hPpos hPX hsep hcut
  have hComp := p08_leaf_companion_energy hX1n hPpos hPX hsep hcut g hg
  have hEsum : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
      144 * (X : ℝ) * Real.log (X : ℝ) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
    have hp8 : 8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
        8 * (18 * (X : ℝ) * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hPrime (by norm_num)
    have hComp' : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
        8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
          ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
              (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := hComp
    linarith
  have hFarE : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) ≤
      A * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) *
        (X : ℝ) ^ (-σ) / Real.log (X : ℝ) :=
    hfar' X hXr P hPlo hPhi K r χ ρ hr0 hχ0 hρ0 hmem hfib hKM hgap n heven hnlo hnhi
  let W : ℝ := (1 + sing n) * ((X : ℝ) * Real.exp (-c * H) + (X : ℝ) / √T)
  have hW : 0 ≤ W := by
    have hs : 0 ≤ 1 + sing n := by linarith [p08_sing_nonneg n]
    have hf0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) + (X : ℝ) / √T := by
      have he : 0 ≤ Real.exp (-c * H) := (Real.exp_pos _).le
      have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
      have hsqrt : 0 ≤ √T := Real.sqrt_nonneg T
      have hdiv : 0 ≤ (X : ℝ) / √T := div_nonneg hX0 hsqrt
      exact add_nonneg (mul_nonneg hX0 he) hdiv
    exact mul_nonneg hs hf0
  have hEfarW : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) ≤
      A * W * (X : ℝ) ^ (-σ) / Real.log (X : ℝ) := by
    refine hFarE.trans_eq ?_
    dsimp [W]
    ring
  let tau : ℝ := (X : ℝ) ^ σ * Real.log (X : ℝ)
  have htau : 0 < tau := by
    dsimp [tau]
    exact mul_pos (Real.rpow_pos_of_pos hXpos σ) (lt_of_lt_of_le zero_lt_one hlog1)
  have hCell := p08_leaf_cell_energy_comparison (X : ℝ) P n f g hf hg htau
  have hScalar := p08_scalar_algebra (X : ℝ) σ A W
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2)
    tau hX1 hσ hlog1 hA hW rfl hEfarW hEsum
  have hmainBound : ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
      3 * A / 2 * W + 72 * (X : ℝ) ^ (1 - σ) := hCell.trans hScalar
  have hFinalEq : 3 * A / 2 * W + 72 * (X : ℝ) ^ (1 - σ) =
      3 * A / 2 * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) +
        72 * (X : ℝ) ^ (1 - σ) := by
    dsimp [W]
    ring
  have hGoal : ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
        (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
          eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
            e (-(n * α))‖ ≤
      3 * A / 2 * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) +
        72 * (X : ℝ) ^ (1 - σ) := by
    refine hmainBound.trans_eq hFinalEq
  exact hGoal

end LeanLab.LPZ2007
