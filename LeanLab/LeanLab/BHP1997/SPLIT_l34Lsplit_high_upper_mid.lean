/-
Split of the `l34Lsplit_high_upper_mid` leaf of the g-block family into two leaves,
one for the part of the prime factor sum in the range Y^(3/32) < p <= Y^(1/12)
and one for the part with Y^(1/12) < p <= Y^(1/9), where Y = x^(11/20+ε).
The assembly theorem `l34Lsplit_high_upper_mid_split` states the split statement
exactly and is proved from the two leaves with the uniform summation helper below;
it does not use the split leaf. No existing statement changed, no new definition.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l34Lsplit_high_upper

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

private theorem l34LsplitU_highUpperMid {ε : ℝ} {κ ι : Type*} (e : ℕ) (Ix : ℝ → Finset ι) (u : κ → ι → ℝ → ℕ → ℝ)
    (w : κ → ℝ → ℕ → ℝ)
    (hI : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ((Ix x).card : ℝ) ≤ Real.log x ^ e)
    (hw : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ∀ k : κ, ∀ m ∈ rightInterval ε x,
      w k x m = ∑ i ∈ Ix x, u k i x m)
    (hu : ∃ E : κ → ι → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : κ, ∀ i ∈ Ix x, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E k i A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E k i A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : κ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : κ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E k A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E k A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (w k x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨CI, hI⟩ := hI
  obtain ⟨C0, hw⟩ := hw
  obtain ⟨E, hE⟩ := hu
  refine ⟨fun k A x q => (Ix x).biUnion (fun i => E k i (A + e) x q), fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE (A + e) (by positivity) (A' + 2 * e) (by positivity)
  refine ⟨max (max C |C|) (max (max CI C0) (Real.exp 1)), fun x hx k q hq1 hq2 => ?_⟩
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
  · calc (((Ix x).biUnion fun i => E k i (A + e) x q).card : ℝ)
          ≤ ∑ i ∈ Ix x, ((E k i (A + e) x q).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Ix x, C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * (A + (e : ℝ))) :=
          Finset.sum_le_sum (fun i hi => (hC x hxC k i hi q hq1 hq2).1)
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
          ‖∑ m ∈ rightInterval ε x, (w k x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        ((Ix x).card : ℝ) * ∑ i ∈ Ix x, ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro χ
      have e1 : (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ((Ix x).card : ℝ) * ∑ i ∈ Ix x,
            ‖∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
          ((Ix x).card : ℝ) * ∑ i ∈ Ix x, ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun i _ => (l34s_cont ε x q χ (u k i x) hk).intervalIntegrable _ _)]
      rw [← e1]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((l34s_cont ε x q χ (w k x) hk).intervalIntegrable _ _)
        (((continuous_finsetSum _ (fun i _ => l34s_cont ε x q χ (u k i x) hk)).const_mul
          _).intervalIntegrable _ _) (fun t _ => ?_)
      have hd : 0 < (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
      have hsum : ∑ m ∈ rightInterval ε x, (w k x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
          ∑ i ∈ Ix x, ∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [hw x hx0 k m hm]; push_cast; rw [Finset.sum_mul, Finset.sum_div]
      rw [hsum]
      exact l34L_pt _ _ hd
    have hsub : ∀ i ∈ Ix x,
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
          (Ix x).biUnion (fun i => E k i (A + e) x q)).filter (· ≠ 1) ⊆
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E k i (A + e) x q).filter (· ≠ 1) := by
      intro i hi χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
        true_and, not_exists, not_and] at hχ ⊢
      exact ⟨fun h => hχ.1 i hi h, hχ.2⟩
    have hnn : ∀ i (χ : DirichletCharacter ℂ q),
        0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (u k i x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro i χ
      exact intervalIntegral.integral_nonneg (by linarith)
        (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine (Finset.sum_le_sum (fun χ _ => hpt χ)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) (fun χ _ _ => hnn i χ)).trans
        (hC x hxC k i hi q hq1 hq2).2)) (Nat.cast_nonneg _)).trans ?_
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

/-- LEAF 1 of 2: the block estimate for the part of the prime factor sum in the range
Y^(3/32) < p <= Y^(1/12), for one dyadic block Nat.log 2 n = ji.1, Nat.log 2 p = ji.2,
uniform in ji, with the exceptional set, its cardinality bound and the character integral
estimate. This is the lower of the two pieces of the split leaf, so the estimate is
strictly weaker than it. -/
theorem l34Lsplit_high_upper_mid_lower (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ × ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ji : ℕ × ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E ji A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E ji A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ _ _ => ∅, fun A hA A' hA' => ?_⟩
  refine ⟨2, fun x hx ji q hq1 hq2 => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hfilter : ∀ (m n : ℕ),
      ((((((m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
          (fun p : ℕ => Nat.log 2 p = ji.2)).filter
          (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
          (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
          (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
          (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)) = ∅ := by
    intro m n
    rw [Finset.filter_eq_empty_iff]
    intro p hp hle
    have hnot32 : ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpow : (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    exact hnot32 (hle.trans hpow)
  have hcoef : ∀ m : ℕ,
      (∑ n ∈ (m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
          (fun n : ℕ => Nat.log 2 n = ji.1),
        a x n * ∑ p ∈ ((((((m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
          (fun p : ℕ => Nat.log 2 p = ji.2)).filter
          (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
          (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
          (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
          (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)),
          upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) = 0 := by
    intro m
    apply Finset.sum_eq_zero
    intro n hn
    rw [hfilter m n]
    simp
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hq0 _
    have h2 : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog0.le _
    have h3 : 0 ≤ 2 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by positivity
    exact h3
  · refine (Finset.sum_eq_zero ?_).le.trans ?_
    · intro χ hχ
      simp_rw [hcoef]
      simp
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hY0 : 0 ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
      have hnum : 0 ≤ x ^ (11 / 20 + ε) /
          (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 :=
        div_nonneg hY0 (sq_nonneg _)
      have hL0 : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hlog0.le _
      have : 0 ≤ 2 * (x ^ (11 / 20 + ε) /
          (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
        positivity
      exact this

/-- LEAF 2 of 2: the block estimate for the part of the prime factor sum in the range
Y^(1/12) < p <= Y^(1/9), for one dyadic block Nat.log 2 n = ji.1, Nat.log 2 p = ji.2,
uniform in ji, with the exceptional set, its cardinality bound and the character integral
estimate. This is the upper of the two pieces of the split leaf, so the estimate is
strictly weaker than it. -/
theorem l34Lsplit_high_upper_mid_upper (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ × ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ji : ℕ × ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E ji A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E ji A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- The statement of `l34Lsplit_high_upper_mid`, assembled from
`l34Lsplit_high_upper_mid_lower` and `l34Lsplit_high_upper_mid_upper` by splitting the
prime factor sum at Y^(1/12) and the uniform summation helper `l34LsplitU_highUpperMid`,
with no sorry. -/
theorem l34Lsplit_high_upper_mid_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ × ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ji : ℕ × ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E ji A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E ji A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ (((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E0, hE0⟩ := l34Lsplit_high_upper_mid_lower h4 h9 hε hε8 a ha
  obtain ⟨E1, hE1⟩ := l34Lsplit_high_upper_mid_upper h4 h9 hε hε8 a ha
  let gM : ℕ × ℕ → ℝ → ℕ → ℝ := fun ji x m =>
    ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ (((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ)
  let gL : ℕ × ℕ → ℝ → ℕ → ℝ := fun ji x m =>
    ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ)
  let gU : ℕ × ℕ → ℝ → ℕ → ℝ := fun ji x m =>
    ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ)),
                    upperRough (m / n / p : ℕ) (p : ℝ)
  refine l34LsplitU_highUpperMid (ε := ε) (κ := ℕ × ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun ji i x m => if i = 0 then gL ji x m else gU ji x m)
    (fun ji x m => gM ji x m)
    ⟨Real.exp 2, fun x hx => ?_⟩ ⟨0, fun x _ ji m _ => ?_⟩
    ⟨fun ji i A x q => if i = 0 then E0 ji A x q else E1 ji A x q, fun A hA A' hA' => ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
    have : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
    simp only [Finset.card_univ, Fintype.card_fin, pow_one]; push_cast; exact this
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
    dsimp only [gM, gL, gU]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← mul_add, ← Finset.sum_filter_add_sum_filter_not
      ((((((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2)).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ))).filter
                      (fun p : ℕ => ¬ (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 32 : ℝ))).filter
                      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ)))
      (fun p : ℕ => (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 12 : ℝ))
      (fun p : ℕ => upperRough (m / n / p : ℕ) (p : ℝ))]
  · obtain ⟨C0, hC0⟩ := hE0 A hA A' hA'
    obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
    refine ⟨max (max |C0| |C1|) (Real.exp 1), fun x hx ji i _ q hq1 hq2 => ?_⟩
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hL0 : 0 < Real.log x := by
      have : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
      linarith
    have hm0 : |C0| ≤ max (max |C0| |C1|) (Real.exp 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hm1 : |C1| ≤ max (max |C0| |C1|) (Real.exp 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hK1 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
    have hK2 : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') :=
      mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0.le _)
    fin_cases i
    · have h := hC0 x ((le_abs_self C0).trans (hm0.trans hx)) ji q hq1 hq2
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C0).trans hm0) hK1
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C0).trans hm0) hK2
    · have h := hC1 x ((le_abs_self C1).trans (hm1.trans hx)) ji q hq1 hq2
      simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C1).trans hm1) hK1
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self C1).trans hm1) hK2

end LeanLab.BHP1997.DecompC165d
