import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129
import Mathlib.MeasureTheory.Integral.Average

/-!
Split of the bilinear estimate into the diagonal and the integrated off-diagonal correlation.
The logarithmic rectangle of displays 3.4 and 3.5 is parametrized by
`M = z₁ ^ u`, `N = x ^ v`, with `1 - ε ≤ u ≤ 1` and `1 ≤ v ≤ 1 + ε`.
The constant Jacobian cancels upon taking the average.
The off-diagonal estimate retains both the equal-character residues and the contour remainder.
Source: Jutila, On Linnik's constant, pages 52 to 54, displays 3.3 to 3.7.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory
open scoped ComplexConjugate Classical

noncomputable section

/-- LEAF Range estimate for the two smoothing parameters on the logarithmic rectangle. -/
theorem leaf_jutila_parameter_ranges_F6202 (ε D u v : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hD : Real.exp 1 + 1 ≤ D)
    (hu : u ∈ Set.Icc (1 - ε) 1) (hv : v ∈ Set.Icc 1 (1 + ε)) :
    0 < jutZ1_1129 ε D ^ u ∧ jutZ1_1129 ε D ^ u < jutx1129 ε D ^ v ∧
      jutZ1_1129 ε D ^ (1 - ε) ≤ jutZ1_1129 ε D ^ u ∧
      jutZ1_1129 ε D ^ u ≤ jutZ1_1129 ε D ∧
      jutx1129 ε D ≤ jutx1129 ε D ^ v ∧
      jutx1129 ε D ^ v ≤ jutx1129 ε D ^ (1 + ε) := by
  have hDexp : Real.exp 1 < D := by linarith
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hDexp
  have hlog : 1 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 1) hDexp.le
    simpa using h
  have hZ1 : 1 ≤ jutZ1_1129 ε D :=
    Real.one_le_rpow hD1.le (by positivity)
  have hZX : jutZ1_1129 ε D < jutX1129 ε D :=
    Real.rpow_lt_rpow_of_exponent_lt hD1 (by linarith)
  have hXpos : 0 < jutX1129 ε D := Real.rpow_pos_of_pos (zero_lt_one.trans hD1) _
  have hXx : jutX1129 ε D ≤ jutx1129 ε D := by
    dsimp [jutx1129]
    nlinarith [sq_nonneg (Real.log D - 1)]
  have hZx := hZX.trans_le hXx
  have hx1 : 1 ≤ jutx1129 ε D := hZ1.trans hZx.le
  have hMhi : jutZ1_1129 ε D ^ u ≤ jutZ1_1129 ε D := by
    simpa using Real.rpow_le_rpow_of_exponent_le hZ1 hu.2
  have hNlo : jutx1129 ε D ≤ jutx1129 ε D ^ v := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hv.1
  exact ⟨Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hZ1) _,
    hMhi.trans_lt (hZx.trans_le hNlo),
    Real.rpow_le_rpow_of_exponent_le hZ1 hu.1, hMhi, hNlo,
    Real.rpow_le_rpow_of_exponent_le hx1 hv.2⟩

/-- LEAF Identity separating the diagonal from distinct pairs in a finite quadratic form. -/
theorem leaf_jutila_quadratic_split_F6202 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (I : Finset ℕ) (b : ℕ → ℝ) (a : ι → ℕ → ℂ) :
    ∑ m ∈ I, b m * ‖∑ z ∈ S, a z m‖ ^ 2 =
      (∑ m ∈ I, b m * ∑ z ∈ S, ‖a z m‖ ^ 2) +
      ∑ m ∈ I, b m * ∑ z ∈ S, ∑ w ∈ S.erase z,
        (a z m * conj (a w m)).re := by
  have hsq (m : ℕ) : ‖∑ z ∈ S, a z m‖ ^ 2 =
      ∑ z ∈ S, ∑ w ∈ S, (a z m * conj (a w m)).re := by
    have h := congrArg Complex.re (Complex.mul_conj' (∑ z ∈ S, a z m))
    simp only [map_sum, sum_mul, mul_sum, Complex.re_sum, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact h.symm.trans sum_comm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  rw [← mul_add, hsq, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [← sum_erase_add _ _ hz, add_comm]
  congr 1
  have h := congrArg Complex.re (Complex.mul_conj' (a z m))
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- LEAF Mean-value estimate selecting a point where the sum is at most its two average bounds. -/
theorem leaf_jutila_average_selection_F6202 (ε A B : ℝ) (hε : 0 < ε)
    (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfint : (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε), f p) ≤ ε ^ 2 * A)
    (hgint : (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε), g p) ≤ ε ^ 2 * B) :
    ∃ u v : ℝ, u ∈ Set.Icc (1 - ε) 1 ∧ v ∈ Set.Icc 1 (1 + ε) ∧
      f (u, v) + g (u, v) ≤ A + B := by
  let K := Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hvol : volume K = ENNReal.ofReal ε * ENNReal.ofReal ε := by
    change (volume.prod volume) (Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε)) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      show (1 : ℝ) - (1 - ε) = ε by ring, show (1 + ε) - 1 = ε by ring]
  have hvol0 : volume K ≠ 0 := by rw [hvol]; positivity
  have hvolfin : volume K ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal : volume.real K = ε ^ 2 := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    ring
  have hfi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hK
  have hgi : IntegrableOn g K := hg.continuousOn.integrableOn_compact hK
  have hpos := measure_le_setAverage_pos hvol0 hvolfin (hfi.add hgi)
  obtain ⟨⟨u, v⟩, huv, havg⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨u, v, huv.1, huv.2, havg.trans ?_⟩
  rw [setAverage_eq, hreal, smul_eq_mul]
  simp only [Pi.add_apply]
  rw [integral_add hfi hgi]
  have hsum : (∫ p in K, f p) + (∫ p in K, g p) ≤ ε ^ 2 * (A + B) := by
    linarith [hfint, hgint]
  calc
    (ε ^ 2)⁻¹ * ((∫ p in K, f p) + (∫ p in K, g p)) ≤
        (ε ^ 2)⁻¹ * (ε ^ 2 * (A + B)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = A + B := by field_simp

/-- LEAF Diagonal average estimate for the squared pseudocharacter vectors, with totient weights. -/
theorem leaf_jutila_diagonal_average_F6202 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧
      ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T → D₀ ≤ Q ^ 2 * T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
      ∀ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
        (∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1) →
        (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε),
          ∑ m ∈ jutIdx1129 ε (Q ^ 2 * T),
            jutB1129 (jutZ1_1129 ε (Q ^ 2 * T) ^ p.1) (jutx1129 ε (Q ^ 2 * T) ^ p.2) m *
              ∑ z ∈ S, ‖η z * jutV1129 ε (Q ^ 2 * T) α z m‖ ^ 2) ≤
          ε ^ 2 * (C * ((S.card : ℝ) * Real.log (Q ^ 2 * T) ^ 2)) := by
  sorry

/-- LEAF Off-diagonal average estimate: spacing controls equal-character residues,
and the shifted contour controls the remaining correlations between distinct points,
including the finite-cutoff boundary terms. -/
theorem leaf_jutila_offdiagonal_average_F6202 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧
      ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T → D₀ ≤ Q ^ 2 * T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
      ∀ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
        (∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1) →
        (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε),
          ∑ m ∈ jutIdx1129 ε (Q ^ 2 * T),
            jutB1129 (jutZ1_1129 ε (Q ^ 2 * T) ^ p.1) (jutx1129 ε (Q ^ 2 * T) ^ p.2) m *
              ∑ z ∈ S, ∑ w ∈ S.erase z,
                (η z * jutV1129 ε (Q ^ 2 * T) α z m *
                  conj (η w * jutV1129 ε (Q ^ 2 * T) α w m)).re) ≤
          ε ^ 2 * (C * ((S.card : ℝ) * Real.log (Q ^ 2 * T) ^ 2 +
            (S.card : ℝ) ^ 2 * jutx1129 ε (Q ^ 2 * T) ^ (2 * α - 2))) := by
  sorry

theorem jutila_smoothing_continuous_F6202 (Z X : ℝ) (hZ : 0 < Z) (hX : 0 < X) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => jutB1129 (Z ^ p.1) (X ^ p.2) m) := by
  unfold jutB1129
  have hzp : Continuous (fun p : ℝ × ℝ => Z ^ p.1) := by fun_prop
  have hxp : Continuous (fun p : ℝ × ℝ => X ^ p.2) := by fun_prop
  exact ((Real.continuous_exp.comp
    (continuous_const.div hxp (fun _ => (Real.rpow_pos_of_pos hX _).ne')).neg).sub
    (Real.continuous_exp.comp
      (continuous_const.div hzp (fun _ => (Real.rpow_pos_of_pos hZ _).ne')).neg)).div_const _

/-- Assembly of the parameter, quadratic, mean-value, diagonal and off-diagonal steps. -/
theorem leaf_jutila_bilinear_p54_1129_F6202 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T → D₀ ≤ Q ^ 2 * T → ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ), (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) → (∀ z ∈ S, ∀ w ∈ S, z ≠ w → (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ → 1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) → ∀ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ, (∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1) → ∃ M N : ℝ, 0 < M ∧ M < N ∧ jutZ1_1129 ε (Q ^ 2 * T) ^ (1 - ε) ≤ M ∧ M ≤ jutZ1_1129 ε (Q ^ 2 * T) ∧ jutx1129 ε (Q ^ 2 * T) ≤ N ∧ N ≤ jutx1129 ε (Q ^ 2 * T) ^ (1 + ε) ∧ ∑ m ∈ jutIdx1129 ε (Q ^ 2 * T), jutB1129 M N m * ‖∑ z ∈ S, η z * jutV1129 ε (Q ^ 2 * T) α z m‖ ^ 2 ≤ C * ((S.card : ℝ) * Real.log (Q ^ 2 * T) ^ 2 + (S.card : ℝ) ^ 2 * jutx1129 ε (Q ^ 2 * T) ^ (2 * α - 2)) := by
  classical
  intro ε hε hε1
  obtain ⟨C₁, D₁, hC₁, hdiag⟩ := leaf_jutila_diagonal_average_F6202 ε hε hε1
  obtain ⟨C₂, D₂, hC₂, hoff⟩ := leaf_jutila_offdiagonal_average_F6202 ε hε hε1
  refine ⟨C₁ + C₂, max (Real.exp 1 + 1) (max D₁ D₂), add_nonneg hC₁ hC₂, ?_⟩
  intro α T Q hα hα1 hT hD S hS hspace η hη
  have hDlarge := (le_max_left (Real.exp 1 + 1) (max D₁ D₂)).trans hD
  have hD₁ := (le_max_left D₁ D₂).trans ((le_max_right _ _).trans hD)
  have hD₂ := (le_max_right D₁ D₂).trans ((le_max_right _ _).trans hD)
  let D := Q ^ 2 * T
  let I := jutIdx1129 ε D
  let a := fun z m => η z * jutV1129 ε D α z m
  let b := fun (p : ℝ × ℝ) m => jutB1129 (jutZ1_1129 ε D ^ p.1) (jutx1129 ε D ^ p.2) m
  let f := fun p => ∑ m ∈ I, b p m * ∑ z ∈ S, ‖a z m‖ ^ 2
  let g := fun p => ∑ m ∈ I, b p m * ∑ z ∈ S, ∑ w ∈ S.erase z, (a z m * conj (a w m)).re
  have hranges := leaf_jutila_parameter_ranges_F6202 ε D 1 1 hε hε1 hDlarge
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have hZ : 0 < jutZ1_1129 ε D := by simpa using hranges.1
  have hX : 0 < jutx1129 ε D := by
    have h := hranges.2.1
    simp only [Real.rpow_one] at h
    exact hZ.trans h
  have hb : ∀ m, Continuous (fun p => b p m) :=
    fun m => jutila_smoothing_continuous_F6202 _ _ hZ hX m
  have hf : Continuous f := continuous_finsetSum _ fun m _ => (hb m).mul continuous_const
  have hg : Continuous g := continuous_finsetSum _ fun m _ => (hb m).mul continuous_const
  obtain ⟨u, v, hu, hv, havg⟩ := leaf_jutila_average_selection_F6202 ε
    (C₁ * ((S.card : ℝ) * Real.log D ^ 2))
    (C₂ * ((S.card : ℝ) * Real.log D ^ 2 + (S.card : ℝ) ^ 2 * jutx1129 ε D ^ (2 * α - 2)))
    hε f g hf hg (hdiag α T Q hα hα1 hT hD₁ S hS η hη)
    (hoff α T Q hα hα1 hT hD₂ S hS hspace η hη)
  obtain ⟨hM, hMN, hMlo, hMhi, hNlo, hNhi⟩ :=
    leaf_jutila_parameter_ranges_F6202 ε D u v hε hε1 hDlarge hu hv
  refine ⟨_, _, hM, hMN, hMlo, hMhi, hNlo, hNhi, ?_⟩
  change ∑ m ∈ I, b (u, v) m * ‖∑ z ∈ S, a z m‖ ^ 2 ≤ _
  rw [leaf_jutila_quadratic_split_F6202 S I (b (u, v)) a]
  refine havg.trans ?_
  have hrem : 0 ≤ (S.card : ℝ) ^ 2 * jutx1129 ε D ^ (2 * α - 2) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX.le _)
  nlinarith [mul_nonneg hC₁ hrem]

-- Concrete checks of the parameter range, quadratic expansion and constant averages.
example :
    0 < jutZ1_1129 (1 / 100) 16 ^ (1 : ℝ) ∧
      jutZ1_1129 (1 / 100) 16 ^ (1 : ℝ) < jutx1129 (1 / 100) 16 ^ (1 : ℝ) ∧
      jutZ1_1129 (1 / 100) 16 ^ (1 - 1 / 100 : ℝ) ≤ jutZ1_1129 (1 / 100) 16 ^ (1 : ℝ) ∧
      jutZ1_1129 (1 / 100) 16 ^ (1 : ℝ) ≤ jutZ1_1129 (1 / 100) 16 ∧
      jutx1129 (1 / 100) 16 ≤ jutx1129 (1 / 100) 16 ^ (1 : ℝ) ∧
      jutx1129 (1 / 100) 16 ^ (1 : ℝ) ≤ jutx1129 (1 / 100) 16 ^ (1 + 1 / 100 : ℝ) := by
  apply leaf_jutila_parameter_ranges_F6202
  · norm_num
  · norm_num
  · linarith [Real.exp_one_lt_three]
  · constructor <;> norm_num
  · constructor <;> norm_num

#eval
  let S := Finset.range 2
  (∑ z ∈ S, (z + 1 : ℤ)) ^ 2 ==
    (∑ z ∈ S, (z + 1 : ℤ) ^ 2) +
      ∑ z ∈ S, ∑ w ∈ S.erase z, (z + 1 : ℤ) * (w + 1 : ℤ)

example :
    (∑ _m ∈ ({1} : Finset ℕ), (1 : ℝ) * ‖∑ z ∈ Finset.range 2, ((z + 1 : ℕ) : ℂ)‖ ^ 2) =
      (∑ _m ∈ ({1} : Finset ℕ), (1 : ℝ) * ∑ z ∈ Finset.range 2, ‖((z + 1 : ℕ) : ℂ)‖ ^ 2) +
      ∑ _m ∈ ({1} : Finset ℕ), (1 : ℝ) * ∑ z ∈ Finset.range 2,
        ∑ w ∈ (Finset.range 2).erase z, (((z + 1 : ℕ) : ℂ) * conj ((w + 1 : ℕ) : ℂ)).re :=
  leaf_jutila_quadratic_split_F6202 _ _ (fun _ => 1) (fun z _ => ((z + 1 : ℕ) : ℂ))

example :
    ∃ u v : ℝ, u ∈ Set.Icc (1 - 1 / 100) 1 ∧ v ∈ Set.Icc 1 (1 + 1 / 100) ∧
      (2 : ℝ) + 3 ≤ 2 + 3 := by
  have harea : volume.real (Set.Icc (1 - (1 / 100 : ℝ)) 1 ×ˢ
      Set.Icc 1 (1 + (1 / 100 : ℝ))) = (1 / 100 : ℝ) ^ 2 := by
    change ((volume.prod volume) _).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
    norm_num
  apply leaf_jutila_average_selection_F6202 (1 / 100) 2 3 (by norm_num)
    (fun _ => 2) (fun _ => 3) continuous_const continuous_const
  · rw [setIntegral_const, harea]; norm_num
  · rw [setIntegral_const, harea]; norm_num

example : jutC1129 2 3 1 = 3 / 2 := by
  norm_num [jutC1129, jutPsi1129, Finset.sum_filter, Finset.sum_range_succ,
    Nat.Coprime, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

example (ε D α : ℝ) (η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ) :
    (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε),
      ∑ m ∈ jutIdx1129 ε D, jutB1129 (jutZ1_1129 ε D ^ p.1) (jutx1129 ε D ^ p.2) m *
        ∑ z ∈ (∅ : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)),
          ‖η z * jutV1129 ε D α z m‖ ^ 2) = 0 := by
  simp

example (ε D α : ℝ) (η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ) :
    (∫ p in Set.Icc (1 - ε) 1 ×ˢ Set.Icc 1 (1 + ε),
      ∑ m ∈ jutIdx1129 ε D, jutB1129 (jutZ1_1129 ε D ^ p.1) (jutx1129 ε D ^ p.2) m *
        ∑ z ∈ (∅ : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)), ∑ w ∈
          (∅ : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)).erase z,
          (η z * jutV1129 ε D α z m * conj (η w * jutV1129 ε D α w m)).re) = 0 := by
  simp

end

#print axioms leaf_jutila_parameter_ranges_F6202
#print axioms leaf_jutila_quadratic_split_F6202
#print axioms leaf_jutila_average_selection_F6202
#print axioms jutila_smoothing_continuous_F6202
#print axioms leaf_jutila_bilinear_p54_1129_F6202

end LeanLab.LPZ2007
