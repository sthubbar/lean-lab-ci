import LeanLab.LanguascoPintzZaccagnini2007.Wiring1129f
import LeanLab.LanguascoPintzZaccagnini2007.JutilaEndpointBypass1129
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_zeta1129

/-!
P0045 page 9 conclusion on J of X. WIRING step closure2 of S18, ROUTE BURST fable-20261129: the
final S18 closure, with the endpoint `α = 4/5` of Jutila 1977, Math. Scand. 41, page 46,
display 1.8 kept off the route.

P0045, journal page 774, the sentence following display 8, uses display 1.8 only at
`α = 1 - H / log X`; with the existential threshold `X ≥ exp (6 H)` this needs `5/6 ≤ α ≤ 1`
only. This file repeats, on that range, the three S14 and S18 splits that call the far range
step `leaf_jutila_far_range1129`, with `far_range_above1129` at `η = 1/30` in its place, through
the helper `far_range_from56_1129`:

* `jutila_wellspaced_count56_1129`, the proof of `leaf_jutila_wellspaced_count1129_split` of
  `SPLIT_jutila_wellspaced1129.lean`;
* `jutila_zeta_near_one56_1129`, the proof of `leaf_jutila_zeta_near_one1129_split2` of
  `SPLIT_montgomery_zeta1129.lean`;
* `jutila_nonprincipal_near_one56_1129`, the proof of `jutila_nonprincipal_near_one_wired1129f`
  of `Wiring1129f.lean`, itself that of `leaf_jutila_nonprincipal_near_one1129_split`, with the
  proved Lemma-8 `leaf_jutila_linnik_lemma8_1129_proved` and the well spaced twin above.

Each proof text is copied with the hypothesis `4 / 5 ≤ α` replaced by `5 / 6 ≤ α` and the far
range name swapped; an existing file may not be edited. Then display 1.8 on `5/6 ≤ α ≤ 1`,
`JutilaStatement481` with threshold `exp (6 H)` as in `JutilaEndpointBypass1129.lean`, and the
main statement `RepairedMainJ131`, CONDITIONAL ON `ElazTheorem10Statement1762`, CITED.

No new open step is stated in this file. The closing commands print the axioms and the open steps reached.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Huxley and Jutila 1977, Acta Arith. 32, page 297 display 1.2 with page 298 line 1, in the
shape of the far range step of Jutila 1977 page 51, first sentence of section 3, restricted to
`5/6 ≤ α < 1 - ε`: from `far_range_above1129` at `η = 1/30`, since `4/5 + 1/30 = 5/6`. For
`ε ≥ 1/5` the range is empty, since `1 - ε ≤ 4/5 < 5/6`, and the constant `0` serves.
CONDITIONAL ON `leaf_huxley_jutila1977_display12_1129`. -/
theorem far_range_from56_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  by_cases hε1 : ε < 1 / 5
  · obtain ⟨C, hC, h⟩ := far_range_above1129 ε (1 / 30) hε hε1 (by norm_num)
    exact ⟨C, hC, fun α T Q hα hαε hT F hF => h α T Q (by linarith) hαε hT F hF⟩
  · refine ⟨0, le_rfl, ?_⟩
    intro α T Q hα hαε
    exfalso
    linarith

/-- Jutila 1977 pages 51 to 54, the bound for the size `J` of a well spaced system, on the range
`5/6 ≤ α ≤ 1`: the statement of `leaf_jutila_wellspaced_count1129` with `5/6` in place of `4/5`.
Proof text of `leaf_jutila_wellspaced_count1129_split` with `far_range_from56_1129` in place of
the far range step. CONDITIONAL ON `leaf_jutila_detect1129`, `leaf_jutila_meansq1129`,
`leaf_jutila_bilinear_p54_1129` and `leaf_huxley_jutila1977_display12_1129`. -/
theorem jutila_wellspaced_count56_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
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
  obtain ⟨C1, hC1, hfar⟩ := far_range_from56_1129 δ hδ
  obtain ⟨c, Da, hc, hdet⟩ := leaf_jutila_detect1129 δ hδ hδ1
  obtain ⟨C2, Db, hC2, hms⟩ := leaf_jutila_meansq1129 δ hδ hδ1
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

/-- Jutila 1977 page 51, section 3, second sentence, the modulus one part of display 1.8 near
the line one, on the range `5/6 ≤ α ≤ 1`: the statement of `leaf_jutila_zeta_near_one1129` with
`5/6` in place of `4/5`. Proof text of `leaf_jutila_zeta_near_one1129_split2` with
`far_range_from56_1129` in place of the far range step. CONDITIONAL ON
`leaf_montgomery_thm12_3_zeta1129`, `leaf_richert_11_6_zeta1129`,
`leaf_montgomery_cor11_4_zeta1129` and `leaf_huxley_jutila1977_display12_1129`. -/
theorem jutila_zeta_near_one56_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  have hε'0 : 0 < min ε (1 / 1000000) := lt_min hε (by norm_num)
  have hε'1 : min ε (1 / 1000000) ≤ ε := min_le_left _ _
  have hε'2 : min ε (1 / 1000000) ≤ 1 / 1000000 := min_le_right _ _
  obtain ⟨C0, hC0, h0⟩ := far_range_from56_1129 (min ε (1 / 1000000)) hε'0
  generalize min ε (1 / 1000000) = ε' at hε'0 hε'1 hε'2 h0
  obtain ⟨C1, hC1, h1⟩ := montgomery_cor12_5_printed_route1129
  obtain ⟨c, hc, hzf⟩ := leaf_montgomery_cor11_4_zeta1129
  obtain ⟨σ₁, hσ₁, hbox⟩ := ZetaNoZerosInBox 1
  have p2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : 0 < min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) :=
    lt_min (by linarith) (mul_pos hc p2)
  have hc2a : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ 1 - σ₁ := min_le_left _ _
  have hc2b : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ c * 2 ^ (-(1 : ℝ) / 3) := min_le_right _ _
  generalize min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) = c2 at hc2 hc2a hc2b
  obtain ⟨K, hK, hKb⟩ := logpow_absorb18_1129 (ε * c2 / 2) (by positivity)
  have p1334 : (0 : ℝ) < 2 ^ (1334 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hCa : 0 ≤ C1 * 2 ^ (1334 : ℝ) := mul_nonneg hC1 p1334.le
  have hCb : 0 ≤ C1 * K := mul_nonneg hC1 hK
  refine ⟨C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K), add_nonneg hC0 (add_nonneg hCa hCb), ?_⟩
  intro α T Q hα hαε hα1 hT F hF
  have hu0 : 0 ≤ 1 - α := by linarith
  have hT0 : 0 < T := by linarith
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with hFe | ⟨z0, hz0⟩
  · subst hFe
    rw [Finset.sum_empty]
    exact mul_nonneg (add_nonneg hC0 (add_nonneg hCa hCb)) hB
  obtain ⟨⟨hz1, hzQ, -, hzero0, hre0, hre0', him0⟩, hmod0⟩ := hF z0 hz0
  have hQ1 : (1 : ℝ) ≤ Q := by
    rw [hmod0, Nat.cast_one] at hzQ
    exact hzQ
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hTB : T ≤ Q ^ 2 * T := by nlinarith
  have hB1 : 1 ≤ Q ^ 2 * T := by linarith
  have hexp0 : 0 ≤ (2 + ε) * (1 - α) := mul_nonneg (by linarith) hu0
  have hBge : 1 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.one_le_rpow hB1 hexp0
  by_cases hfar : α < 1 - ε'
  · have a := h0 α T Q hα hfar hT F (fun z hz => (hF z hz).1)
    have m : (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (mul_le_mul_of_nonneg_right (by linarith) hu0)
    calc (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ))
        ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) := a
      _ ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left m hC0
      _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hCa hCb)) hB
  · rw [not_lt] at hfar
    have hu1 : 1 - α ≤ 1 / 1000000 := by linarith
    have hz0zeta : riemannZeta z0.2.2 = 0 := by
      rw [← Lfun481_modOne1129 z0 hmod0]; exact hzero0
    obtain ⟨S, hS, hsum⟩ := sum_modOne_eq1129 F (fun z hz => (hF z hz).2)
    have hSprop : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      obtain ⟨z, hz, rfl⟩ := hS ρ hρ
      obtain ⟨⟨-, -, -, hzz, hr, -, hi⟩, hm⟩ := hF z hz
      exact ⟨by rw [← Lfun481_modOne1129 z hm]; exact hzz, hr, hi⟩
    rw [hsum]
    have hL1 : 1 ≤ Real.log (T + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    generalize hLdef : Real.log (T + 2) = L at hL1
    have hL0 : 0 < L := by linarith
    have hLpow : L ^ (-(5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have hLpos : 0 < L ^ (-(5 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
    have hulow : c2 * L ^ (-(5 : ℝ) / 6) ≤ 1 - α := by
      by_cases hsmall : |z0.2.2.im| ≤ 1
      · have hlt : z0.2.2.re < σ₁ := by
          by_contra hcon
          rw [not_lt] at hcon
          apply hbox z0.2.2.im hsmall z0.2.2.re hcon
          rw [Complex.re_add_im]
          exact hz0zeta
        have := mul_le_mul_of_nonneg_left hLpow hc2.le
        linarith
      · rw [not_le] at hsmall
        have a := hzf z0.2.2 hz0zeta hsmall.le
        have b := zf_lower1129 c hc |z0.2.2.im| T hsmall.le him0
        rw [hLdef] at b
        have := mul_le_mul_of_nonneg_right hc2b hLpos.le
        linarith
    have hupos : 0 < 1 - α := lt_of_lt_of_le (mul_pos hc2 hLpos) hulow
    by_cases hT2 : T < 2
    · have a := h1 α 2 (by linarith) le_rfl S
        (fun ρ hρ => ⟨(hSprop ρ hρ).1, (hSprop ρ hρ).2.1, (hSprop ρ hρ).2.2.trans hT2.le⟩)
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu0 (by linarith) (by norm_num)
      have e2 : (2 : ℝ) ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ 2 ^ (1334 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e3 : Real.log 2 ^ (18 : ℕ) ≤ 1 :=
        pow_le_one₀ (Real.log_nonneg (by norm_num))
          (by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith)
      have e5 : (0 : ℝ) < 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have e6 : C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (18 : ℕ) ≤
          C1 * 2 ^ (1334 : ℝ) := by
        calc C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (18 : ℕ)
            ≤ C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * 1 :=
              mul_le_mul_of_nonneg_left e3 (mul_nonneg hC1 e5.le)
          _ ≤ C1 * 2 ^ (1334 : ℝ) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left e2 hC1
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * 2 ^ (1334 : ℝ) := a.trans e6
        _ ≤ C1 * 2 ^ (1334 : ℝ) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            le_mul_of_one_le_right hCa hBge
        _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hC0 (le_add_of_nonneg_right hCb)) hB
    · rw [not_lt] at hT2
      have a := h1 α T (by linarith) hT2 S hSprop
      have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
      have hs : Real.sqrt (1 - α) ≤ 1 / 1000 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by norm_num; linarith⟩
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) = (1 - α) * Real.sqrt (1 - α) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hupos,
          Real.rpow_one]
      have e2 : 1334 * (1 - α) ^ ((3 : ℝ) / 2) ≤ 2 * (1 - α) := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hs hu0
        linarith
      have e3 : T ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ T ^ (2 * (1 - α)) :=
        Real.rpow_le_rpow_of_exponent_le hT e2
      have hlT : Real.log T ≤ L := by
        rw [← hLdef]; exact Real.log_le_log hT0 (by linarith)
      have e4 : Real.log T ^ (18 : ℕ) ≤ L ^ (18 : ℕ) := pow_le_pow_left₀ hlogT hlT 18
      have e5 := hKb L hL1
      have hL2 : L ≤ 2 * Real.log T := by
        have : Real.log (T + 2) ≤ Real.log (T * T) :=
          Real.log_le_log (by linarith) (by nlinarith)
        rw [Real.log_mul hT0.ne' hT0.ne', hLdef] at this
        linarith
      have e6 : L ^ ((1 : ℝ) / 6) = L ^ (-(5 : ℝ) / 6) * L := by
        have := Real.rpow_add hL0 (-(5 : ℝ) / 6) 1
        rw [Real.rpow_one] at this
        rw [← this]
        congr 1
        norm_num
      have e7 : ε * c2 / 2 * L ^ ((1 : ℝ) / 6) ≤ Real.log T * (ε * (1 - α)) := by
        rw [e6]
        have h1' : c2 * L ^ (-(5 : ℝ) / 6) * L ≤ (1 - α) * (2 * Real.log T) :=
          mul_le_mul hulow hL2 hL0.le hu0
        have := mul_le_mul_of_nonneg_left h1' (half_pos hε).le
        linarith
      have e8 : Real.exp (ε * c2 / 2 * L ^ ((1 : ℝ) / 6)) ≤ T ^ (ε * (1 - α)) := by
        rw [Real.rpow_def_of_pos hT0]
        exact Real.exp_le_exp.mpr e7
      have e9 : Real.log T ^ (18 : ℕ) ≤ K * T ^ (ε * (1 - α)) :=
        e4.trans (e5.trans (mul_le_mul_of_nonneg_left e8 hK))
      have e10 : T ^ (2 * (1 - α)) * T ^ (ε * (1 - α)) = T ^ ((2 + ε) * (1 - α)) := by
        rw [← Real.rpow_add hT0]
        congr 1
        ring
      have e11 : T ^ ((2 + ε) * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
        Real.rpow_le_rpow hT0.le hTB hexp0
      have pT2 : 0 ≤ T ^ (2 * (1 - α)) := Real.rpow_nonneg hT0.le _
      have pT3 : 0 ≤ Real.log T ^ (18 : ℕ) := pow_nonneg hlogT 18
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * T ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log T ^ (18 : ℕ) := a
        _ ≤ C1 * T ^ (2 * (1 - α)) * (K * T ^ (ε * (1 - α))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left e3 hC1) e9 pT3 (mul_nonneg hC1 pT2)
        _ = C1 * K * T ^ ((2 + ε) * (1 - α)) := by rw [← e10]; ring
        _ ≤ C1 * K * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left e11 hCb
        _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hC0 (le_add_of_nonneg_left hCa)) hB

/-- Jutila 1977 pages 51 to 54, the case of moduli at least two near `α = 1`, on the range
`5/6 ≤ α ≤ 1`: the statement of `leaf_jutila_nonprincipal_near_one1129` with `5/6` in place of
`4/5`. Proof text of `jutila_nonprincipal_near_one_wired1129f`, with the proved Lemma-8, the well
spaced bound `jutila_wellspaced_count56_1129` and `far_range_from56_1129` at `ε / 2`. -/
theorem jutila_nonprincipal_near_one56_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  classical
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C1, hC1, h1⟩ := far_range_from56_1129 (ε / 2) hε2
  obtain ⟨C8, hC8, h8⟩ := leaf_jutila_linnik_lemma8_1129_proved
  obtain ⟨CJ, hCJ, hJ⟩ := jutila_wellspaced_count56_1129 (ε / 2) hε2
  refine ⟨C1 + 2 * CJ * C8 * (4 / ε + 3), by positivity, ?_⟩
  intro α T Q hα45 hαε hα1 hT F hF
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD]
  have hT0 : 0 ≤ T := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDe0 : 0 ≤ D ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg hD0 _
  have hK0 : 0 ≤ 2 * CJ * C8 * (4 / ε + 3) := by positivity
  rcases F.eq_empty_or_nonempty with hFe | ⟨z0, hz0⟩
  · rw [hFe, Finset.sum_empty]
    positivity
  -- moduli at least two, so `Q ≥ 2` and `D ≥ 4`
  have hQ2 : (2 : ℝ) ≤ Q := by
    obtain ⟨⟨h1z, hQz, -⟩, hne⟩ := hF z0 hz0
    have : 2 ≤ z0.1 := by omega
    have : (2 : ℝ) ≤ z0.1 := by exact_mod_cast this
    linarith
  have hD4 : 4 ≤ D := by
    rw [hD]
    have : (2 : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by norm_num) hQ2 2
    have : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    nlinarith
  have hD1 : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hmono : ∀ a b : ℝ, a ≤ b → D ^ a ≤ D ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hD1 hab
  have hsum0 : 0 ≤ ∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  by_cases hfar : α < 1 - ε / 2
  · -- the strip `1 - ε ≤ α < 1 - ε / 2`, Jutila page 51 first sentence at `ε / 2`
    have a := h1 α T Q hα45 hfar hT F (fun z hz => (hF z hz).1)
    rw [← hD] at a
    have hex : (2 + ε / 2) * (1 - α) ≤ (2 + ε) * (1 - α) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have b := hmono _ _ hex
    have c : C1 * D ^ ((2 + ε / 2) * (1 - α)) ≤ C1 * D ^ ((2 + ε) * (1 - α)) :=
      mul_le_mul_of_nonneg_left b hC1
    have hK1 : 0 ≤ 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hK0 hDe0
    have e7 : (C1 + 2 * CJ * C8 * (4 / ε + 3)) * D ^ ((2 + ε) * (1 - α)) =
        C1 * D ^ ((2 + ε) * (1 - α)) + 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
      ring
    rw [e7]; linarith
  rw [not_lt] at hfar
  -- the scale `Δ = 1 / log D` of display 3.1
  have hlogD : 1 < Real.log D := by
    have he : Real.exp 1 < D := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log D := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / Real.log D := ⟨_, rfl⟩
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hΔ1 : Δ < 1 := by rw [hΔ, div_lt_one hlogpos]; exact hlogD
  have hΔlog : Δ * Real.log D = 1 := by rw [hΔ]; field_simp
  -- grouping by character and box index
  let g : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → (Σ r : ℕ, DirichletCharacter ℂ r) × ℤ :=
    fun z => (⟨z.1, z.2.1⟩, ⌊z.2.2.im / Δ⌋)
  set K := F.image g with hKdef
  -- the bound on one group, by Lemma 8
  have hgroup : ∀ κ ∈ K, (∑ z ∈ F with g z = κ, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ))
      ≤ C8 * (2 * (1 - α) * Real.log D + 3) := by
    intro κ hκ
    obtain ⟨w, hwF, hwκ⟩ := Finset.mem_image.mp hκ
    obtain ⟨⟨hw1, hwQ, -, -, -, -, hwT⟩, hwne⟩ := hF w hwF
    set α' := min α (1 - Δ) with hα'
    set t₀ := ((κ.2 : ℝ) + 1 / 2) * Δ with ht₀
    have hα'0 : 0 ≤ α' := le_min (by linarith) (by linarith)
    have hα'1 : α' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hΔα' : Δ ≤ 1 - α' := by have := min_le_right α (1 - Δ); linarith
    have key := h8 κ.1 α' t₀ hα'0 hα'1 (F.filter (fun z => g z = κ)) (by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzF, hzκ⟩ := hz
      obtain ⟨⟨hz1, -, hzp, hz0, hzα, hzr, -⟩, hzne⟩ := hF z hzF
      have hk : ⌊z.2.2.im / Δ⌋ = κ.2 := congrArg Prod.snd hzκ
      have f1 := Int.floor_le (z.2.2.im / Δ)
      have f2 := Int.lt_floor_add_one (z.2.2.im / Δ)
      rw [hk] at f1 f2
      rw [le_div_iff₀ hΔpos] at f1
      rw [div_lt_iff₀ hΔpos] at f2
      refine ⟨congrArg Prod.fst hzκ, by omega, hzp, hz0,
        le_trans (min_le_left _ _) hzα, hzr, ?_⟩
      rw [abs_le]
      constructor <;> linarith)
    refine le_trans key (mul_le_mul_of_nonneg_left ?_ hC8)
    -- `κ.1.1 = w.1`, with `2 ≤ w.1 ≤ Q`, and `|t₀| ≤ T + 1`
    have hc : κ.1.1 = w.1 := by rw [← hwκ]
    have hk : ⌊w.2.2.im / Δ⌋ = κ.2 := by rw [← hwκ]
    have f1 := Int.floor_le (w.2.2.im / Δ)
    have f2 := Int.lt_floor_add_one (w.2.2.im / Δ)
    rw [hk] at f1 f2
    rw [le_div_iff₀ hΔpos] at f1
    rw [div_lt_iff₀ hΔpos] at f2
    have hwT' := abs_le.mp hwT
    have ht₀T : |t₀| ≤ T + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hc2 : (2 : ℝ) ≤ (κ.1.1 : ℝ) := by
      rw [hc]; have : 2 ≤ w.1 := by omega
      exact_mod_cast this
    have hcQ : (κ.1.1 : ℝ) ≤ Q := by rw [hc]; exact hwQ
    have habs0 : 0 ≤ |t₀| := abs_nonneg _
    have harg1 : 1 ≤ (κ.1.1 : ℝ) * (|t₀| + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hargD : (κ.1.1 : ℝ) * (|t₀| + 1) ≤ D ^ 2 := by
      rw [hD]
      exact jutila_lemma8_arg_le1129 Q T _ _ hQ2 hT hcQ (by linarith) habs0 ht₀T
    have hL0 : 0 ≤ Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) := Real.log_nonneg harg1
    have hL : Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) ≤ 2 * Real.log D := by
      have := Real.log_le_log (by linarith) hargD
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hA0 : 0 ≤ 1 - α' := by linarith
    have hA : 1 - α' ≤ (1 - α) + Δ := by
      rcases le_total α (1 - Δ) with h | h
      · rw [min_eq_left h] at hα'; rw [hα']; linarith
      · rw [min_eq_right h] at hα'; rw [hα']; linarith
    have hmul : (1 - α') * Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) ≤
        ((1 - α) + Δ) * (2 * Real.log D) :=
      mul_le_mul hA hL hL0 (by linarith)
    have e2 : ((1 - α) + Δ) * (2 * Real.log D) = 2 * (1 - α) * Real.log D + 2 := by
      linear_combination 2 * hΔlog
    linarith
  -- the count of groups, by the parity cut and the well spaced bound
  have : Nonempty (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) := ⟨z0⟩
  let rep := Function.invFunOn g (F : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
  have hrep : ∀ κ ∈ K, rep κ ∈ F ∧ g (rep κ) = κ := by
    intro κ hκ
    obtain ⟨w, hwF, hwκ⟩ := Finset.mem_image.mp hκ
    have := Function.invFunOn_pos (f := g)
      (s := (F : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))) ⟨w, by simpa using hwF, hwκ⟩
    exact ⟨by simpa using this.1, this.2⟩
  have hpart : ∀ P : ℤ → Prop, ∀ [DecidablePred P], (∀ k k' : ℤ, P k → P k' → k % 2 = k' % 2) →
      ((K.filter (fun κ => P κ.2)).card : ℝ) ≤ CJ * D ^ ((2 + ε / 2) * (1 - α)) := by
    intro P _ hP
    set Kp := K.filter (fun κ => P κ.2)
    have hinj : Set.InjOn rep (Kp : Set _) := by
      intro a ha b hb hab
      have ha' := (hrep a (Finset.mem_filter.mp ha).1).2
      have hb' := (hrep b (Finset.mem_filter.mp hb).1).2
      rw [← ha', ← hb', hab]
    have hcard := Finset.card_image_of_injOn hinj
    rw [← hcard]
    have := hJ α T Q hα45 hfar hα1 hT (Kp.image rep) (by
      intro z hz
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hz
      exact hF _ (hrep κ (Finset.mem_filter.mp hκ).1).1) (by
      intro z hz w hw hzw hzwc
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hw
      have hκ' := Finset.mem_filter.mp hκ
      have hμ' := Finset.mem_filter.mp hμ
      have e1 := (hrep κ hκ'.1).2
      have e2 := (hrep μ hμ'.1).2
      rw [← hD, ← hΔ]
      apply jutila_parity_spacing1129 Δ _ _ hΔpos
      · have a1 : ⌊(rep κ).2.2.im / Δ⌋ = κ.2 := congrArg Prod.snd e1
        have a2 : ⌊(rep μ).2.2.im / Δ⌋ = μ.2 := congrArg Prod.snd e2
        rw [a1, a2]; exact hP _ _ hκ'.2 hμ'.2
      · intro hfl
        apply hzw
        have : κ = μ := by
          rw [← e1, ← e2]
          exact Prod.ext hzwc hfl
        rw [this])
    rw [← hD] at this
    exact this
  have hKcard : (K.card : ℝ) ≤ 2 * CJ * D ^ ((2 + ε / 2) * (1 - α)) := by
    have e := Finset.card_filter_add_card_filter_not (s := K)
      (fun κ : (Σ r : ℕ, DirichletCharacter ℂ r) × ℤ => κ.2 % 2 = 0)
    have a := hpart (fun k => k % 2 = 0) (by intro k k' hk hk'; rw [hk, hk'])
    have b := hpart (fun k => ¬ k % 2 = 0) (by intro k k' hk hk'; omega)
    have e' : ((K.filter (fun κ => κ.2 % 2 = 0)).card : ℝ) +
        ((K.filter (fun κ => ¬ κ.2 % 2 = 0)).card : ℝ) = (K.card : ℝ) := by
      exact_mod_cast e
    linarith
  -- sum over groups
  have hsplit : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) =
      ∑ κ ∈ K, ∑ z ∈ F with g z = κ, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem g hz) _).symm
  have hB0 : 0 ≤ C8 * (2 * (1 - α) * Real.log D + 3) := by
    apply mul_nonneg hC8
    have : 0 ≤ 2 * (1 - α) * Real.log D := by
      apply mul_nonneg (by linarith) hlogpos.le
    linarith
  have hsumK : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
      (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3)) := by
    rw [hsplit]
    have := Finset.sum_le_sum hgroup
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  -- absorbing the factor of Lemma 8: `(1 - α) log D ≤ (2 / ε) D^((ε / 2)(1 - α))`
  set y := (ε / 2) * (1 - α) with hy
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg hε2.le (by linarith)
  have hDy : D ^ y = Real.exp (Real.log D * y) := Real.rpow_def_of_pos hDpos y
  have hDy1 : 1 ≤ D ^ y := Real.one_le_rpow hD1 hy0
  have hlogfac : 2 * (1 - α) * Real.log D + 3 ≤ (4 / ε + 3) * D ^ y := by
    have hx := Real.add_one_le_exp (Real.log D * y)
    rw [← hDy] at hx
    have h1' : (1 - α) * Real.log D = (2 / ε) * (Real.log D * y) := by
      rw [hy]; field_simp
    have h2' : 2 * (1 - α) * Real.log D ≤ (4 / ε) * D ^ y := by
      have : (2 / ε) * (Real.log D * y) ≤ (2 / ε) * D ^ y :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e4 : (4 / ε) * D ^ y = 2 * ((2 / ε) * D ^ y) := by ring
      have e5 : 2 * (1 - α) * Real.log D = 2 * ((1 - α) * Real.log D) := by ring
      rw [e5, h1', e4]; linarith
    have e6 : (4 / ε + 3) * D ^ y = (4 / ε) * D ^ y + 3 * D ^ y := by ring
    rw [e6]; linarith
  have hexp : D ^ ((2 + ε / 2) * (1 - α)) * D ^ y = D ^ ((2 + ε) * (1 - α)) := by
    rw [← Real.rpow_add hDpos, hy]; congr 1; ring
  have hpow0 : 0 ≤ D ^ ((2 + ε / 2) * (1 - α)) := Real.rpow_nonneg hD0 _
  have hfinal : (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3)) ≤
      2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
    calc (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3))
        ≤ (2 * CJ * D ^ ((2 + ε / 2) * (1 - α))) * (C8 * ((4 / ε + 3) * D ^ y)) := by
          apply mul_le_mul hKcard (mul_le_mul_of_nonneg_left hlogfac hC8) hB0
          positivity
      _ = 2 * CJ * C8 * (4 / ε + 3) * (D ^ ((2 + ε / 2) * (1 - α)) * D ^ y) := by ring
      _ = 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by rw [hexp]
  have hC1e : 0 ≤ C1 * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hC1 hDe0
  have e7 : (C1 + 2 * CJ * C8 * (4 / ε + 3)) * D ^ ((2 + ε) * (1 - α)) =
      C1 * D ^ ((2 + ε) * (1 - α)) + 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
    ring
  rw [e7]; linarith

/-- Jutila 1977, Math. Scand. 41, page 46, display 1.8, restricted to `5/6 ≤ α ≤ 1`: same shape
and uniformity as `JutilaTheorem18_481`. Assembled as `jutilaTheorem18_from56_1129`, with the
two near one parts taken from the twins of this file. -/
theorem jutilaTheorem18_from56_wired7_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := far_range_from56_1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := jutila_zeta_near_one56_1129 ε hε
  obtain ⟨C3, hC3, h3⟩ := jutila_nonprincipal_near_one56_1129 ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

/-- P0045 journal page 774, the sentence following display 8, from display 1.8 on the range
`5/6 ≤ α ≤ 1` only, at `ε = 1/2`, `α = 1 - H / log X`, `Q = P`, with the existential threshold
`X ≥ exp (6 H)`. The proof is that of `jutilaStatement481_bypass1129`. -/
theorem jutilaStatement481_wired7_1129 : JutilaStatement481 := by
  obtain ⟨C, hC, hJ⟩ := jutilaTheorem18_from56_wired7_1129 (1 / 2) (by norm_num)
  apply jutila_of_rectangle_density481
  refine ⟨C, hC, fun H T hH hT => ?_⟩
  refine ⟨max 2 ⌈Real.exp (6 * H)⌉₊, fun X hX P _ _ F hF => ?_⟩
  have hX2 : 2 ≤ X := le_of_max_le_left hX
  have hXc : ⌈Real.exp (6 * H)⌉₊ ≤ X := le_of_max_le_right hX
  have hXe : Real.exp (6 * H) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hXc)
  have hlog : 6 * H ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hXe
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log X := by linarith
  have hq0 : 0 ≤ H / Real.log X := div_nonneg (by linarith) hlogpos.le
  have hq1 : H / Real.log X ≤ 1 / 6 := by
    rw [div_le_iff₀ hlogpos]; linarith
  have key := hJ (1 - H / Real.log X) T P (by linarith) (by linarith) hT F
    (fun z hz => zeroBox_subset_jutilaRect481 X H T P (hF z hz))
  have hexp : (2 + 1 / 2 : ℝ) * (1 - (1 - H / Real.log X)) = (5 / 2 : ℝ) * H / Real.log X := by
    ring
  rwa [hexp] at key

/-- `RepairedMainJ131`, the repaired main statement of P0045 on J of X, CONDITIONAL ON the printed
Pintz ELAZ Theorem 10, CITED, with the Iwaniec side wired as in `Wiring1129e` and `Wiring1129f`
and the Jutila side through `jutilaStatement481_wired7_1129`, which stays off the endpoint
`α = 4/5`. The open steps reached are printed by the closing command of this file. -/
theorem repaired_mainJ131_wired7_1129 (hE : ElazTheorem10Statement1762) : RepairedMainJ131 :=
  repaired_mainJ131_wired4_1129 hE jutilaStatement481_wired7_1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.far_range_from56_1129
#print axioms LeanLab.LPZ2007.jutila_wellspaced_count56_1129
#print axioms LeanLab.LPZ2007.jutila_zeta_near_one56_1129
#print axioms LeanLab.LPZ2007.jutila_nonprincipal_near_one56_1129
#print axioms LeanLab.LPZ2007.jutilaTheorem18_from56_wired7_1129
#print axioms LeanLab.LPZ2007.jutilaStatement481_wired7_1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired7_1129

#sorry_leaves1129 LeanLab.LPZ2007.repaired_mainJ131_wired7_1129
#sorry_leaves1129 LeanLab.LPZ2007.jutilaStatement481_wired7_1129
#sorry_leaves1129 LeanLab.LPZ2007.repaired_mainJ131_wired6_1129
