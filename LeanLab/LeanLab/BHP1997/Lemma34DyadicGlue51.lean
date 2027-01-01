/-
P0069 pages 43, 44 and 49. Shared Cauchy and finite summation for display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Cauchy's inequality for the integrand of 5.1, a sum of finitely many Dirichlet polynomials.
PROVED. -/
theorem l34L_pt {ι : Type*} (s : Finset ι) (z : ι → ℂ) {d : ℝ} (hd : 0 < d) :
    ‖∑ i ∈ s, z i‖ ^ 2 / d ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 / d := by
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hd.le
  calc ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- P0069 page 43: if 5.1 with E and its size holds for each of at most `log^e x` pieces,
uniformly in the piece, and `w` is their sum on J for large x, then 5.1 holds for `w`, with E
the union of the pieces' sets taken at `A + e`. This is how the paper sums its dyadic
contributions on pages 44 and 49. PROVED. -/
theorem l34L_sum {ε : ℝ} {ι : Type*} (e : ℕ) (Ix : ℝ → Finset ι) (u : ι → ℝ → ℕ → ℝ)
    (w : ℝ → ℕ → ℝ)
    (hI : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ((Ix x).card : ℝ) ≤ Real.log x ^ e)
    (hw : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ∀ m ∈ rightInterval ε x,
      w x m = ∑ i ∈ Ix x, u i x m)
    (hu : ∃ E : ι → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ i ∈ Ix x, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E i A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E i A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨CI, hI⟩ := hI
  obtain ⟨C0, hw⟩ := hw
  obtain ⟨E, hE⟩ := hu
  refine ⟨fun A x q => (Ix x).biUnion (fun i => E i (A + e) x q), fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE (A + e) (by positivity) (A' + 2 * e) (by positivity)
  refine ⟨max (max C |C|) (max (max CI C0) (Real.exp 1)), fun x hx q hq1 hq2 => ?_⟩
  have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hCa : |C| ≤ max (max C |C|) (max (max CI C0) (Real.exp 1)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hxI : CI ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx0 : C0 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right (max CI C0) _) (le_max_right (max C |C|) _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hxe
  have hL0 : 0 < Real.log x := by linarith
  have hK : ((Ix x).card : ℝ) ≤ Real.log x ^ e := hI x hxI
  have hP : 0 < Real.log x ^ (2 * e) := pow_pos hL0 _
  have hK2 : ((Ix x).card : ℝ) ≤ Real.log x ^ (2 * e) :=
    hK.trans (pow_le_pow_right₀ hL1 (by omega))
  have hKK : ((Ix x).card : ℝ) * (Ix x).card ≤ Real.log x ^ (2 * e) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hK hK (Nat.cast_nonneg _) (pow_nonneg hL0.le _)
  have hr1 : Real.log x ^ (-2 * (A + (e : ℝ))) =
      Real.log x ^ (-2 * A) * (Real.log x ^ (2 * e))⁻¹ := by
    rw [show -2 * (A + (e : ℝ)) = -2 * A + -((2 * e : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hL0, Real.rpow_neg hL0.le, Real.rpow_natCast]
  have hr2 : Real.log x ^ (-(A' + 2 * (e : ℝ))) =
      Real.log x ^ (-A') * (Real.log x ^ (2 * e))⁻¹ := by
    rw [show -(A' + 2 * (e : ℝ)) = -A' + -((2 * e : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hL0, Real.rpow_neg hL0.le ((2 * e : ℕ) : ℝ), Real.rpow_natCast]
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hKq : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0.le _)
  have hfrac : ((Ix x).card : ℝ) * (Real.log x ^ (2 * e))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP]; exact hK2
  have hfrac2 : ((Ix x).card : ℝ) * (Ix x).card * (Real.log x ^ (2 * e))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP]; exact hKK
  constructor
  · calc (((Ix x).biUnion fun i => E i (A + e) x q).card : ℝ)
          ≤ ∑ i ∈ Ix x, ((E i (A + e) x q).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Ix x, C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * (A + (e : ℝ))) :=
          Finset.sum_le_sum (fun i hi => (hC x hxC i hi q hq1 hq2).1)
      _ = ((Ix x).card : ℝ) * (Real.log x ^ (2 * e))⁻¹ *
            (C * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hr1]; ring
      _ ≤ ((Ix x).card : ℝ) * (Real.log x ^ (2 * e))⁻¹ *
            (|C| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hKq)
            (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hP.le))
      _ ≤ 1 * (|C| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))) :=
          mul_le_mul_of_nonneg_right hfrac (mul_nonneg (abs_nonneg _) hKq)
      _ ≤ _ := by
          rw [one_mul, mul_assoc (max (max C |C|) (max (max CI C0) (Real.exp 1)))]
          exact mul_le_mul_of_nonneg_right hCa hKq
  · have hpt : ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        ((Ix x).card : ℝ) * ∑ i ∈ Ix x, ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro χ
      have e1 : (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ((Ix x).card : ℝ) * ∑ i ∈ Ix x,
            ‖∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
          ((Ix x).card : ℝ) * ∑ i ∈ Ix x, ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun i _ => (l34s_cont ε x q χ (u i x) hk).intervalIntegrable _ _)]
      rw [← e1]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((l34s_cont ε x q χ (w x) hk).intervalIntegrable _ _)
        (((continuous_finsetSum _ (fun i _ => l34s_cont ε x q χ (u i x) hk)).const_mul
          _).intervalIntegrable _ _) (fun t _ => ?_)
      have hd : 0 < (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
      have hsum : ∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
          ∑ i ∈ Ix x, ∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [hw x hx0 m hm]; push_cast; rw [Finset.sum_mul, Finset.sum_div]
      rw [hsum]
      exact l34L_pt _ _ hd
    have hsub : ∀ i ∈ Ix x,
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
          (Ix x).biUnion (fun i => E i (A + e) x q)).filter (· ≠ 1) ⊆
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E i (A + e) x q).filter (· ≠ 1) := by
      intro i hi χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
        true_and, not_exists, not_and] at hχ ⊢
      exact ⟨fun h => hχ.1 i hi h, hχ.2⟩
    have hnn : ∀ i (χ : DirichletCharacter ℂ q),
        0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (u i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro i χ
      exact intervalIntegral.integral_nonneg (by linarith)
        (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine (Finset.sum_le_sum (fun χ _ => hpt χ)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) (fun χ _ _ => hnn i χ)).trans
        (hC x hxC i hi q hq1 hq2).2)) (Nat.cast_nonneg _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hr2]
    have h1 : ((Ix x).card : ℝ) * ((Ix x).card *
        (C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          (Real.log x ^ (-A') * (Real.log x ^ (2 * e))⁻¹))) =
        ((Ix x).card * (Ix x).card * (Real.log x ^ (2 * e))⁻¹) *
          (C * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'))) := by ring
    rw [h1]
    have h5 : 0 ≤ ((Ix x).card : ℝ) * (Ix x).card * (Real.log x ^ (2 * e))⁻¹ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (inv_nonneg.2 hP.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hX) h5).trans
      ((mul_le_mul_of_nonneg_right hfrac2 (mul_nonneg (abs_nonneg _) hX)).trans ?_)
    rw [one_mul, mul_assoc (max (max C |C|) (max (max CI C0) (Real.exp 1)))]
    exact mul_le_mul_of_nonneg_right hCa hX

end LeanLab.BHP1997.DecompC165d
