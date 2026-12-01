import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_meansq1129

/-!
Wiring of the two further splits into the bound for a well spaced system, Jutila 1977, Math.
Scand. 41, pages 51 to 54. The proof text is that of `leaf_jutila_wellspaced_count1129_split` in
SPLIT_jutila_wellspaced1129.lean with the detection bound taken from
`leaf_jutila_detect1129_split` and the mean square step from `leaf_jutila_meansq1129_split`. No
open step is stated in this file. The result rests on four open steps stated elsewhere:
`leaf_jutila_mellin211_1129`, `leaf_jutila_graham_lemma4_upper1129`,
`leaf_jutila_bilinear_p54_1129` and `leaf_jutila_far_range1129`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 pages 51 to 54, the bound for the size `J` of a well spaced system, with the
detection bound 3.2 and the mean square step of 3.6 taken from their splits. Statement byte
identical to `leaf_jutila_wellspaced_count1129`. No open step in this proof; it rests on the
Mellin bound of display 2.11, the upper bound form of Lemma-4, the page 54 bilinear bound and the
far range step. -/
theorem leaf_jutila_wellspaced_count1129_wired1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        (S.card : ℝ) ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  classical
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ε 1 / 100 := ⟨_, rfl⟩
  have hmin0 : 0 < min ε 1 := lt_min hε one_pos
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδdef]; have := min_le_right ε 1; linarith
  have hδε : 26 * δ ≤ ε := by
    rw [hδdef]; have := min_le_left ε 1; linarith
  obtain ⟨C1, hC1, hfar⟩ := leaf_jutila_far_range1129 δ hδ
  obtain ⟨c, Da, hc, hdet⟩ := leaf_jutila_detect1129_split δ hδ hδ1
  obtain ⟨C2, Db, hC2, hms⟩ := leaf_jutila_meansq1129_split δ hδ hδ1
  obtain ⟨C3, Dc, hC3, hbil⟩ := leaf_jutila_bilinear_p54_1129 δ hδ hδ1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (C2 * C3) / c ^ 2 + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    have : 0 ≤ 2 * (C2 * C3) / c ^ 2 := by positivity
    linarith
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : ℝ, Dm = max (max Da Db) (max Dc (Real.exp K)) := ⟨_, rfl⟩
  obtain ⟨C4, hC4, hsmall⟩ := leaf_jutila_wellspaced_smallD1129 Dm
  refine ⟨C1 + C4 + 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2), by positivity, ?_⟩
  intro α T Q hα45 hαε hα1 hT S hS hsp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD] at hsp ⊢
  have hK50 : 0 ≤ 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) := by positivity
  rcases S.eq_empty_or_nonempty with hSe | ⟨z0, hz0⟩
  · rw [hSe, Finset.card_empty, Nat.cast_zero]
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    have := Real.rpow_nonneg hD0 ((2 + ε) * (1 - α))
    positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    obtain ⟨⟨h1z, hQz, -⟩, hne⟩ := hS z0 hz0
    have : 2 ≤ z0.1 := by omega
    have : (2 : ℝ) ≤ z0.1 := by exact_mod_cast this
    linarith
  have hD4 : 4 ≤ D := by
    rw [hD]
    have h4 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
    have : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hexp1 : 1 ≤ D ^ ((2 + ε) * (1 - α)) :=
    Real.one_le_rpow hD1 (mul_nonneg (by linarith) (by linarith))
  have hexp0 : 0 ≤ D ^ ((2 + ε) * (1 - α)) := by linarith
  have hJpos : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z0, hz0⟩
  have hsplit : (C1 + C4 + 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2)) * D ^ ((2 + ε) * (1 - α)) =
      C1 * D ^ ((2 + ε) * (1 - α)) + C4 * D ^ ((2 + ε) * (1 - α)) +
        2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) := by ring
  have hC1E : 0 ≤ C1 * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hC1 hexp0
  have hC4E : C4 ≤ C4 * D ^ ((2 + ε) * (1 - α)) := le_mul_of_one_le_right hC4 hexp1
  have hK5E : 0 ≤ 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) :=
    mul_nonneg hK50 hexp0
  rw [hsplit]
  -- far range, `α < 1 - δ`
  rcases lt_or_ge α (1 - δ) with hαδ | hαδ
  · have h := hfar α T Q hα45 hαδ hT S (fun z hz => (hS z hz).1)
    rw [← hD] at h
    have hcard : (S.card : ℝ) ≤ ∑ z ∈ S, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) := by
      have h1 : (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) := by simp
      rw [h1]
      refine Finset.sum_le_sum fun z hz => ?_
      exact_mod_cast jutila_rect_order_pos1129 (hS z hz).1 (hS z hz).2
    have hmono : D ^ ((2 + δ) * (1 - α)) ≤ D ^ ((2 + ε) * (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hD1
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hx1 : C1 * D ^ ((2 + δ) * (1 - α)) ≤ C1 * D ^ ((2 + ε) * (1 - α)) :=
      mul_le_mul_of_nonneg_left hmono hC1
    linarith
  -- bounded `D`
  rcases lt_or_ge D Dm with hDm | hDm
  · have h := hsmall α T Q hT (by rw [← hD]; exact hDm.le) S hS (by rw [← hD]; exact hsp)
    linarith
  -- main case
  have hDa : Da ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hDmdef ▸ hDm)
  have hDb : Db ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hDmdef ▸ hDm)
  have hDc : Dc ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hDmdef ▸ hDm)
  have hDK : Real.exp K ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hDmdef ▸ hDm)
  have hLK : K ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos K) hDK
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log D := by linarith
  -- the coefficients `η_j` of page 54
  obtain ⟨η, hη⟩ : ∃ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ, η = fun z =>
      (((z.1 : ℝ) / Nat.totient z.1 : ℝ) : ℂ) *
        (if jutG1129 δ D z = 0 then 1 else ((‖jutG1129 δ D z‖ : ℝ) : ℂ) / jutG1129 δ D z) :=
    ⟨_, rfl⟩
  have hφ : ∀ z ∈ S, (0 : ℝ) < Nat.totient z.1 ∧ (0 : ℝ) < z.1 := by
    intro z hz
    have h1 : 1 ≤ z.1 := (hS z hz).1.1
    exact ⟨by exact_mod_cast Nat.totient_pos.mpr (by omega), by exact_mod_cast h1⟩
  have hηnorm : ∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hφ z hz
    have hq : 0 ≤ (z.1 : ℝ) / Nat.totient z.1 := by positivity
    rw [hη]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
    by_cases hG : jutG1129 δ D z = 0
    · rw [ite_cond_eq_true _ _ (eq_true hG), norm_one, mul_one]
    · rw [ite_cond_eq_false _ _ (eq_false hG), norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hG),
        mul_one]
  have hηG : ∀ z ∈ S, η z * jutG1129 δ D z =
      (((z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ : ℝ) : ℂ) := by
    intro z hz
    rw [hη]
    simp only
    by_cases hG : jutG1129 δ D z = 0
    · rw [ite_cond_eq_true _ _ (eq_true hG), hG, norm_zero]; simp
    · rw [ite_cond_eq_false _ _ (eq_false hG)]
      push_cast
      field_simp
  have hsumG : ∑ z ∈ S, η z * jutG1129 δ D z =
      ((∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl hηG
  -- detection, display 3.2
  have hlow : c * Real.log D * S.card ≤
      ∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ := by
    have h1 : c * Real.log D * S.card = ∑ _z ∈ S, c * Real.log D := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hp1, hp2⟩ := hφ z hz
    have hd := hdet α T Q hαδ hα1 hT (by rw [← hD]; exact hDa) z (hS z hz).1 (hS z hz).2
    rw [← hD] at hd
    have hq : 0 ≤ (z.1 : ℝ) / Nat.totient z.1 := by positivity
    have := mul_le_mul_of_nonneg_left hd hq
    have e : (z.1 : ℝ) / Nat.totient z.1 * (c * ((Nat.totient z.1 : ℝ) / z.1) * Real.log D) =
        c * Real.log D := by
      field_simp
    linarith
  have hlow0 : 0 ≤ c * Real.log D * S.card := by positivity
  -- the bilinear bound of page 54 gives `M` and `N`
  obtain ⟨M, N, hM0, hMN, -, hMz, hxN, -, hB⟩ :=
    hbil α T Q hαδ hα1 hT (by rw [← hD]; exact hDc) S hS (by rw [← hD]; exact hsp) η hηnorm
  rw [← hD] at hMz hxN hB
  have hbpos : ∀ n ∈ jutIdx1129 δ D, 0 < jutB1129 M N n := by
    intro n hn
    have := (Finset.mem_Ioc.mp hn).1
    exact jutB_pos1129 M N hM0 hMN n (by omega)
  -- Huxley's form 3.7
  have hH := jutila_halasz37_1129 S (jutIdx1129 δ D) (fun n => ((jutAco1129 δ D α n : ℝ) : ℂ))
    (jutB1129 M N) hbpos (fun z n => jutV1129 δ D α z n) η
  have hrew : ∑ z ∈ S, η z * ∑ n ∈ jutIdx1129 δ D,
      ((jutAco1129 δ D α n : ℝ) : ℂ) * jutV1129 δ D α z n = ∑ z ∈ S, η z * jutG1129 δ D z :=
    Finset.sum_congr rfl fun z _ => by rw [jutG_eq1129 δ D α z]
  rw [hrew, hsumG, Complex.norm_real, Real.norm_eq_abs] at hH
  have hms' := hms D α M N hDb (by linarith) hα1 hM0 hMz hxN
  have hfirst : ∑ n ∈ jutIdx1129 δ D, ‖((jutAco1129 δ D α n : ℝ) : ℂ)‖ ^ 2 / jutB1129 M N n =
      ∑ n ∈ jutIdx1129 δ D, jutAco1129 δ D α n ^ 2 / jutB1129 M N n :=
    Finset.sum_congr rfl fun n _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hfirst] at hH
  have hxpos : 0 < jutx1129 δ D := by
    unfold jutx1129 jutX1129
    have := Real.rpow_pos_of_pos hD0 (1 + 12 * δ)
    positivity
  obtain ⟨Xe, hXe⟩ : ∃ Xe : ℝ, Xe = jutx1129 δ D ^ (2 - 2 * α) := ⟨_, rfl⟩
  have hXe0 : 0 ≤ Xe := by rw [hXe]; exact Real.rpow_nonneg hxpos.le _
  have hXinv : Xe * jutx1129 δ D ^ (2 * α - 2) = 1 := by
    rw [hXe, ← Real.rpow_add hxpos]
    have : 2 - 2 * α + (2 * α - 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hsecond0 : 0 ≤ ∑ m ∈ jutIdx1129 δ D, jutB1129 M N m *
      ‖∑ z ∈ S, η z * jutV1129 δ D α z m‖ ^ 2 :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hbpos m hm).le (by positivity)
  rw [← hXe] at hms'
  have hprod := mul_le_mul hms' hB hsecond0 (mul_nonneg hC2 hXe0)
  have hA : (c * Real.log D * S.card) ^ 2 ≤
      C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe + (S.card : ℝ) ^ 2) := by
    have h1 : (c * Real.log D * S.card) ^ 2 ≤
        |∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖| ^ 2 :=
      pow_le_pow_left₀ hlow0 (hlow.trans (le_abs_self _)) 2
    have h2 : C2 * Xe * (C3 * ((S.card : ℝ) * Real.log D ^ 2 +
        (S.card : ℝ) ^ 2 * jutx1129 δ D ^ (2 * α - 2))) =
        C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe + (S.card : ℝ) ^ 2) := by
      have : C2 * Xe * (C3 * ((S.card : ℝ) * Real.log D ^ 2 +
          (S.card : ℝ) ^ 2 * jutx1129 δ D ^ (2 * α - 2))) =
          C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe +
            (S.card : ℝ) ^ 2 * (Xe * jutx1129 δ D ^ (2 * α - 2))) := by ring
      rw [this, hXinv, mul_one]
    linarith [h1.trans (hH.trans hprod)]
  have hBK : 2 * (C2 * C3) ≤ c ^ 2 * Real.log D ^ 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have h1 : 2 * (C2 * C3) ≤ c ^ 2 * K := by
      rw [hKdef, mul_add, mul_div_cancel₀ _ hc2.ne']
      linarith
    have h2 : K ≤ Real.log D ^ 2 := by
      have : Real.log D * 1 ≤ Real.log D * Real.log D :=
        mul_le_mul_of_nonneg_left (by linarith) hL.le
      rw [pow_two]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc2.le)
  have hfin := jutila_final_ineq1129 c (C2 * C3) (Real.log D) S.card Xe hc hL hJpos hA hBK
  have hxe := jutila_x_pow_le1129 δ D α hδ hδ1 hD1 hαδ hα1
  rw [← hXe] at hxe
  have hmono : D ^ ((2 + 26 * δ) * (1 - α)) ≤ D ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_le_rpow_of_exponent_le hD1
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hP0 : 0 ≤ 2 * (C2 * C3) / c ^ 2 := by positivity
  have h4δ : (0 : ℝ) ≤ 4 / δ ^ 2 := by positivity
  have hstep : 2 * (C2 * C3) / c ^ 2 * Xe ≤
      2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hxe.trans (mul_le_mul_of_nonneg_left hmono h4δ)) hP0
  linarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_jutila_wellspaced_count1129_wired1129
