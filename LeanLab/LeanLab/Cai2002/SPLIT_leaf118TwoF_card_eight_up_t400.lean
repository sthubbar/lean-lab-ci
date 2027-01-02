import LeanLab.Cai2002.SPLIT_leaf118TwoF_card_eight_up_t393

open Finset Real MeasureTheory

noncomputable section
namespace LeanLab.Cai2002

/-!
# Inductive rank bound and small-prime tail for `leaf118TwoF_card_eight_up_inductive_half` (AGY task400)

AI wrote this Lean code. Binary Goldbach is open.
-/

/-! ### Section 1: Pointwise bounds for `g0`, `plFun`, `opI`, and `opT` -/

lemma g0_nonneg_t400 (u : ℝ) : 0 ≤ g0_t393 u := by
  unfold g0_t393; split_ifs <;> linarith

lemma g0_antitone_t400 : Antitone g0_t393 := by
  intro u v huv; unfold g0_t393; split_ifs <;> linarith

lemma g0_le_plFun_vQ_t400 {u : ℝ} (hu0 : 0 ≤ u) :
    g0_t393 u ≤ (3 / 2 : ℝ) * plFun_t393 vQ_t393 u := by
  by_cases hu : u < 3
  · rw [plFun_of_le_three_t393 vQ_t393 hu.le]
    have hv0 : (vQ_t393 ⟨0, by decide⟩ : ℝ) = 1 := by norm_num [vQ_t393, mkVecQ_t393]
    rw [hv0, mul_one]
    unfold g0_t393; rw [ite_eq_left_iff.mpr (fun h => absurd hu h)]
    linarith
  · unfold g0_t393; rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
    exact mul_nonneg (by norm_num) (plFun_nonneg_t393 vQ_t393 cert_v_anti_t393.2 u)

lemma g1Q_le_vQ_t400 : ∀ k : Fin 13, g1Q_t393 k ≤ vQ_t393 k := by
  intro k; fin_cases k <;> norm_num [g1Q_t393, vQ_t393, mkVecQ_t393]

lemma g2Q_le_vQ_t400 : ∀ k : Fin 13, g2Q_t393 k ≤ vQ_t393 k := by
  intro k; fin_cases k <;> norm_num [g2Q_t393, vQ_t393, mkVecQ_t393]

lemma g3Q_le_vQ_t400 : ∀ k : Fin 13, g3Q_t393 k ≤ vQ_t393 k := by
  intro k; fin_cases k <;> norm_num [g3Q_t393, vQ_t393, mkVecQ_t393]

lemma opT_plFun_g1_le_t400 (u : ℝ) : opT_t393 (plFun_t393 g1Q_t393) u ≤ plFun_t393 g2Q_t393 u :=
  (opT_plFun_le_plFun_stepQ_t393 g1Q_t393 cert_g1_anti_t393.1 cert_g1_anti_t393.2 u).trans
    (plFun_mono_vec_t393 _ _ cert_g2_t393 u)

lemma opT_plFun_g2_le_t400 (u : ℝ) : opT_t393 (plFun_t393 g2Q_t393) u ≤ plFun_t393 g3Q_t393 u :=
  (opT_plFun_le_plFun_stepQ_t393 g2Q_t393 cert_g2_anti_t393.1 cert_g2_anti_t393.2 u).trans
    (plFun_mono_vec_t393 _ _ cert_g3_t393 u)

lemma opT_plFun_g3_le_t400 (u : ℝ) : opT_t393 (plFun_t393 g3Q_t393) u ≤ plFun_t393 g4Q_t393 u :=
  (opT_plFun_le_plFun_stepQ_t393 g3Q_t393 cert_g3_anti_t393.1 cert_g3_anti_t393.2 u).trans
    (plFun_mono_vec_t393 _ _ cert_g4_t393 u)

lemma plFun_g4_le_vQ_t400 (u : ℝ) :
    plFun_t393 g4Q_t393 u ≤ (185 / 10000 : ℝ) * plFun_t393 vQ_t393 u := by
  have h := plFun_mono_vec_t393 g4Q_t393 (fun k => (185 / 10000 : ℚ) * vQ_t393 k) cert_g4_le_v_t393 u
  rw [plFun_scale_t393] at h
  simpa using h

lemma opT_plFun_vQ_le_t400 (u : ℝ) :
    opT_t393 (plFun_t393 vQ_t393) u ≤ (54 / 100 : ℝ) * plFun_t393 vQ_t393 u := by
  have h1 := opT_plFun_le_plFun_stepQ_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 u
  have h2 := plFun_mono_vec_t393 _ (fun k => (54 / 100 : ℚ) * vQ_t393 k) cert_v_step_t393 u
  rw [plFun_scale_t393] at h2
  exact h1.trans (by simpa using h2)

lemma plFun_vQ_le_one_t400 (u : ℝ) : plFun_t393 vQ_t393 u ≤ 1 := by
  by_cases hu : u ≤ 3
  · rw [plFun_of_le_three_t393 vQ_t393 hu]; norm_num [vQ_t393, mkVecQ_t393]
  · have h3 := plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 (le_of_not_ge hu)
    rw [plFun_of_le_three_t393 vQ_t393 le_rfl] at h3
    norm_num [vQ_t393, mkVecQ_t393] at h3
    exact h3

lemma plFun_vQ_pos_t400 (u : ℝ) : 0 < plFun_t393 vQ_t393 u := by
  by_cases hu7 : 7 ≤ u
  · rw [plFun_of_ge_seven_t393 vQ_t393 hu7]
    have hv12 : (0 : ℝ) < (vQ_t393 ⟨12, by decide⟩ : ℝ) := by norm_num [vQ_t393, mkVecQ_t393]
    exact mul_pos hv12 (Real.exp_pos _)
  · have hle := plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 (le_of_not_ge hu7)
    rw [plFun_of_ge_seven_t393 vQ_t393 le_rfl] at hle
    have hv12 : (0 : ℝ) < (vQ_t393 ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (7 - 7)) := by
      norm_num [vQ_t393, mkVecQ_t393]
    exact lt_of_lt_of_le hv12 hle

lemma plFun_vQ_shift_le_t400 (u : ℝ) :
    plFun_t393 vQ_t393 (max u 3 - 2) ≤ 3000 * plFun_t393 vQ_t393 u := by
  by_cases hu9 : 9 ≤ u
  · have hmax : max u 3 - 2 = u - 2 := by rw [max_eq_left (by linarith)]
    rw [hmax, plFun_of_ge_seven_t393 vQ_t393 (by linarith), plFun_of_ge_seven_t393 vQ_t393 (by linarith)]
    have hexp : Real.exp (-(6 / 5 : ℝ) * (u - 2 - 7)) =
        Real.exp (12 / 5 : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have h12 : Real.exp (12 / 5 : ℝ) ≤ 118 / 10 := exp_twelve_fifths_ub_t393
    have hv12 : (0 : ℝ) ≤ (vQ_t393 ⟨12, by decide⟩ : ℝ) := by norm_num [vQ_t393, mkVecQ_t393]
    have hepos : 0 < Real.exp (-(6 / 5 : ℝ) * (u - 7)) := Real.exp_pos _
    nlinarith
  · have hle1 : plFun_t393 vQ_t393 (max u 3 - 2) ≤ 1 := plFun_vQ_le_one_t400 _
    have hge9 : plFun_t393 vQ_t393 9 ≤ plFun_t393 vQ_t393 u :=
      plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 (le_of_not_ge hu9)
    have h9 : (1 / 3000 : ℝ) ≤ plFun_t393 vQ_t393 9 := by
      rw [plFun_of_ge_seven_t393 vQ_t393 (by norm_num)]
      have hv12 : (vQ_t393 ⟨12, by decide⟩ : ℝ) = 4 / 1000 := by norm_num [vQ_t393, mkVecQ_t393]
      rw [hv12]
      have hexp : (1 / 12 : ℝ) ≤ Real.exp (-(6 / 5 : ℝ) * (9 - 7)) := by
        have h1 : -(6 / 5 : ℝ) * (9 - 7) = -(12 / 5 : ℝ) := by ring
        rw [h1, Real.exp_neg]
        have h2 : Real.exp (12 / 5 : ℝ) ≤ 12 := (exp_twelve_fifths_ub_t393).trans (by norm_num)
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos _) h2
      linarith
    linarith

lemma opI_plFun_vQ_shift_le_t400 (u : ℝ) :
    opI_t393 (plFun_t393 vQ_t393) (max u 3 - 2) ≤ 10000 * plFun_t393 vQ_t393 u := by
  by_cases hu9 : 9 ≤ u
  · have hmax : max u 3 - 2 = u - 2 := by rw [max_eq_left (by linarith)]
    rw [hmax, plFun_of_ge_seven_t393 vQ_t393 (by linarith)]
    have htail := opI_plFun_tail_le_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 (x := u - 2) (by linarith)
    refine htail.trans ?_
    have hexp : Real.exp (-(6 / 5 : ℝ) * (u - 2 - 7)) =
        Real.exp (12 / 5 : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hceff : (plCeffQ_t393 vQ_t393 : ℝ) ≤ 1 := by
      have hq : plCeffQ_t393 vQ_t393 ≤ 1 := by
        unfold plCeffQ_t393
        have hIco : Finset.Ico 6 12 = {6, 7, 8, 9, 10, 11} := by decide
        simp only [hIco, Finset.sup'_insert, Finset.sup'_singleton, sup_eq_max,
          show (6 : ℕ) < 13 by decide, show (7 : ℕ) < 13 by decide, show (8 : ℕ) < 13 by decide,
          show (9 : ℕ) < 13 by decide, show (10 : ℕ) < 13 by decide, show (11 : ℕ) < 13 by decide,
          ↓reduceDIte]
        norm_num [vQ_t393, mkVecQ_t393]
      exact_mod_cast hq
    have hv12 : (vQ_t393 ⟨12, by decide⟩ : ℝ) = 4 / 1000 := by norm_num [vQ_t393, mkVecQ_t393]
    rw [hv12]
    have h12 : Real.exp (12 / 5 : ℝ) ≤ 12 := exp_twelve_fifths_ub_t393.trans (by norm_num)
    have hepos : 0 < Real.exp (-(6 / 5 : ℝ) * (u - 7)) := Real.exp_pos _
    nlinarith
  · have hge1 : 1 ≤ max u 3 - 2 := by linarith [le_max_right u 3]
    have hI1 : opI_t393 (plFun_t393 vQ_t393) (max u 3 - 2) ≤ opI_t393 (plFun_t393 vQ_t393) 1 :=
      opI_plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2
        (by norm_num) (by linarith) hge1
    have hI1_le : opI_t393 (plFun_t393 vQ_t393) 1 ≤ 2 := by
      have h0 := opI_plFun_minus2_le_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 0 (by omega)
      have h1 : (1 : ℝ) + ((0 : ℕ) : ℝ) / 3 = 1 := by norm_num
      rw [h1] at h0
      refine h0.trans ?_
      have hq : plIMinus2Q_t393 vQ_t393 0 ≤ 2 := by
        unfold plIMinus2Q_t393 plI1Q_t393 plI3Q_t393
        have hIco1 : Finset.Ico 0 6 = {0, 1, 2, 3, 4, 5} := by decide
        have hIco2 : Finset.Ico 0 12 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
        simp only [show (0 : ℕ) ≤ 6 by decide, ↓reduceIte, hIco1, hIco2,
          Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          OfNat.ofNat_ne_ofNat, or_self, not_false_eq_true]
        norm_num [vQ_t393, mkVecQ_t393, linIntQ_t393, logUbQ_t393, logUbList_t393]
      exact_mod_cast hq
    have hge9 : plFun_t393 vQ_t393 9 ≤ plFun_t393 vQ_t393 u :=
      plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 (le_of_not_ge hu9)
    have h9 : (1 / 3000 : ℝ) ≤ plFun_t393 vQ_t393 9 := by
      rw [plFun_of_ge_seven_t393 vQ_t393 (by norm_num)]
      have hv12 : (vQ_t393 ⟨12, by decide⟩ : ℝ) = 4 / 1000 := by norm_num [vQ_t393, mkVecQ_t393]
      rw [hv12]
      have hexp : (1 / 12 : ℝ) ≤ Real.exp (-(6 / 5 : ℝ) * (9 - 7)) := by
        have h1 : -(6 / 5 : ℝ) * (9 - 7) = -(12 / 5 : ℝ) := by ring
        rw [h1, Real.exp_neg]
        have h2 : Real.exp (12 / 5 : ℝ) ≤ 12 := exp_twelve_fifths_ub_t393.trans (by norm_num)
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos _) h2
      linarith
    linarith

/-! ### Section 2: Rosser chain height bound and small-prime residual sum -/

lemma rosser_chain_height_t400 : ∀ (r : ℕ) {Y : ℝ} {T : Finset ℕ} {q : ℕ},
    (∀ p ∈ T, 0 < p) → (0 < q) → (0 < Y) →
    rosserUpper118TwoI Y T → T.card = 2 * r →
    Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3 →
    Y ≤ (q : ℝ) ^ (3 ^ (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro Y T q _ _ _ _ hcard hY
    have hTe : T = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hTe
    simpa using hY
  | succ r ih =>
    intro Y T q hTpos hqpos hYpos hross hcard hY
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := T.max' hTne
    have hp1T : p1 ∈ T := Finset.max'_mem T hTne
    have hT1ne : (T.erase p1).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1T, hcard]; omega)
    set p2 := (T.erase p1).max' hT1ne
    have hp2e : p2 ∈ T.erase p1 := Finset.max'_mem _ hT1ne
    have hp2T : p2 ∈ T := Finset.mem_of_mem_erase hp2e
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hTpos p1 hp1T
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hTpos p2 hp2T
    have hros := rosser_erase_top_two_t393 hp1T hp2e
      (fun x hx => Finset.le_max' T x hx) (fun x hx => Finset.le_max' (T.erase p1) x hx)
      hross hp1_pos hp2_pos
    set T' := (T.erase p1).erase p2
    have hT'card : T'.card = 2 * r := by
      rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1T, hcard]; omega
    have hT'pos : ∀ p ∈ T', 0 < p := fun p hp =>
      hTpos p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hY'pos : 0 < Y / ((p1 : ℝ) * (p2 : ℝ)) := div_pos hYpos (mul_pos hp1_pos hp2_pos)
    have hY'le : Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3 := by
      rw [div_le_iff₀ (mul_pos hp1_pos hp2_pos)]
      rw [hros.2.2] at hY
      linarith
    have hih := ih hT'pos hqpos hY'pos hros.2.1 hT'card hY'le
    have hp2_lt_p1 : (p2 : ℝ) < (p1 : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (Finset.le_max' T p2 hp2T) (Finset.mem_erase.mp hp2e).1
    have hp1p2_cube : ((p1 : ℝ) * (p2 : ℝ)) ^ 3 < Y ^ 2 := by
      have h1 : (p1 : ℝ) * (p2 : ℝ) < (p1 : ℝ) ^ 2 := by nlinarith
      have h2 : ((p1 : ℝ) * (p2 : ℝ)) ^ 3 < ((p1 : ℝ) ^ 2) ^ 3 :=
        pow_lt_pow_left₀ h1 (mul_pos hp1_pos hp2_pos).le (by norm_num)
      have h3 : ((p1 : ℝ) ^ 2) ^ 3 = ((p1 : ℝ) ^ 3) ^ 2 := by ring
      have h4 : ((p1 : ℝ) ^ 3) ^ 2 < Y ^ 2 :=
        pow_lt_pow_left₀ hros.1 (pow_nonneg hp1_pos.le 3) (by norm_num)
      linarith
    have hcube : Y ≤ (Y / ((p1 : ℝ) * (p2 : ℝ))) ^ 3 := by
      rw [div_pow, le_div_iff₀ (pow_pos (mul_pos hp1_pos hp2_pos) 3)]
      nlinarith [hYpos]
    have hpow : (Y / ((p1 : ℝ) * (p2 : ℝ))) ^ 3 ≤ ((q : ℝ) ^ (3 ^ (r + 1))) ^ 3 :=
      pow_le_pow_left₀ hY'pos.le hih 3
    refine (hcube.trans hpow).trans_eq ?_
    rw [← pow_mul, ← pow_succ]

open Classical in
def smallRemSum_t400 (PP : Finset ℕ) (g : ℕ → ℝ) (M : ℝ) (s : ℕ) (Y z : ℝ) : ℝ :=
  ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
    (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ Even T.card ∧
          (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s ∧
          Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T, g p

def smallRemConst_t400 (K M : ℝ) : ℝ :=
  let N_M : ℕ := Nat.floor (Real.exp M) + 1
  let Q_M : ℝ := (Real.exp M) ^ (N_M + 3)
  (2 : ℝ) ^ (Nat.ceil Q_M + 1) * (1 / (2 * Real.log 2) * (1 + K / Real.log 2)) *
    (2 * Real.log Q_M) / plFun_t393 vQ_t393 (2 * Real.log Q_M / M)

lemma smallRemConst_pos_t400 {K M : ℝ} (hK : 0 < K) (hM : Real.log 2 ≤ M) :
    0 < smallRemConst_t400 K M := by
  unfold smallRemConst_t400
  dsimp only
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hexpM2 : 2 ≤ Real.exp M := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr hM
  have hQM1 : 1 < (Real.exp M) ^ (Nat.floor (Real.exp M) + 1 + 3) :=
    one_lt_pow₀ (by linarith) (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQM : 0 < Real.log ((Real.exp M) ^ (Nat.floor (Real.exp M) + 1 + 3)) := Real.log_pos hQM1
  have hvpos : 0 < plFun_t393 vQ_t393 _ := plFun_vQ_pos_t400 _
  positivity

open Classical in
lemma smallRemSum_zero_le_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD4 : 4 ≤ D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M Y z : ℝ} (hM : Real.log 2 ≤ M) (hY : 1 < Y) (hzM : Real.exp M ≤ z) (hzD : z ≤ Real.sqrt D) :
    smallRemSum_t400 PP g M 0 Y z ≤
      smallRemConst_t400 K M * (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
        plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hexpM2 : 2 ≤ Real.exp M := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr hM
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < Real.log D := Real.log_pos (by linarith)
  have hYpos : 0 < Real.log Y := Real.log_pos hY
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hRHS_nn : 0 ≤ smallRemConst_t400 K M * (∏ p ∈ PP, (1 - g p)) *
      (Real.log D / Real.log Y) * plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
    have hC := (smallRemConst_pos_t400 hK hM).le
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    positivity
  set N_M : ℕ := Nat.floor (Real.exp M) + 1
  set Q_M : ℝ := (Real.exp M) ^ (N_M + 3)
  have hQM_ge_expM : Real.exp M ≤ Q_M := by
    calc Real.exp M = (Real.exp M) ^ 1 := (pow_one _).symm
      _ ≤ (Real.exp M) ^ (N_M + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQM1 : 1 < Q_M := lt_of_lt_of_le (by linarith) hQM_ge_expM
  have hlogQM : 0 < Real.log Q_M := Real.log_pos hQM1
  -- For any valid (q, T) in the s = 0 sum, Y ≤ Q_M^2 and every p ∈ T has (p : ℝ) < Q_M.
  have hbound_T : ∀ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
      ∀ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ Even T.card ∧
          (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = 0 ∧
          Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        Y ≤ Q_M ^ 2 ∧ ∀ p ∈ T, (p : ℝ) < Q_M := by
    intro q hq T hT
    have hqM : (q : ℝ) < Real.exp M := (Finset.mem_filter.mp hq).2
    have hTpow := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTcond := (Finset.mem_filter.mp hT).2
    set T_sm := T.filter (fun p : ℕ => (p : ℝ) < Real.exp M)
    set T_bg := T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))
    have hT_sm_sub : T_sm ⊆ Finset.range N_M := by
      intro p hp
      have hpM : (p : ℝ) < Real.exp M := (Finset.mem_filter.mp hp).2
      have hple : p ≤ Nat.floor (Real.exp M) := Nat.le_floor hpM.le
      exact Finset.mem_range.mpr (by omega)
    have hT_sm_card : T_sm.card ≤ N_M := (Finset.card_le_card hT_sm_sub).trans (by simp)
    have hprod_sm : ((∏ p ∈ T_sm, p : ℕ) : ℝ) ≤ (Real.exp M) ^ N_M := by
      push_cast
      calc ∏ p ∈ T_sm, (p : ℝ) ≤ ∏ _p ∈ T_sm, Real.exp M :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (Finset.mem_filter.mp hp).2.le)
        _ = (Real.exp M) ^ T_sm.card := Finset.prod_const _
        _ ≤ (Real.exp M) ^ N_M := pow_le_pow_right₀ (by linarith) hT_sm_card
    have hq3 : (q : ℝ) ^ 3 ≤ (Real.exp M) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqM.le 3
    have hsm_q3 : ((∏ p ∈ T_sm, p : ℕ) : ℝ) * (q : ℝ) ^ 3 ≤ Q_M := by
      calc ((∏ p ∈ T_sm, p : ℕ) : ℝ) * (q : ℝ) ^ 3
          ≤ (Real.exp M) ^ N_M * (Real.exp M) ^ 3 :=
            mul_le_mul hprod_sm hq3 (by positivity) (by positivity)
        _ = Q_M := by rw [← pow_add]
    have hbg_card : T_bg.card ≤ 1 := by have := hTcond.2.2.1; omega
    have hsplit_prod : ((∏ p ∈ T, p : ℕ) : ℝ) = ((∏ p ∈ T_bg, p : ℕ) : ℝ) * ((∏ p ∈ T_sm, p : ℕ) : ℝ) := by
      have hdisj : Disjoint T_bg T_sm := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2; linarith [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
      have hunion : T_bg ∪ T_sm = T := by
        ext p; simp only [T_bg, T_sm, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases h : Real.exp M ≤ (p : ℝ)
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, not_le.mp h⟩
      rw [← hunion, Finset.prod_union hdisj, Nat.cast_mul]
    by_cases hbg0 : T_bg.card = 0
    · have hbg_emp : T_bg = ∅ := Finset.card_eq_zero.mp hbg0
      have hY_QM : Y ≤ Q_M := by
        have hY' := hTcond.2.2.2
        rw [hsplit_prod, hbg_emp] at hY'
        simp only [Finset.prod_empty, Nat.cast_one, one_mul] at hY'
        exact hY'.trans hsm_q3
      refine ⟨hY_QM.trans (by nlinarith), fun p hp => ?_⟩
      by_cases h : Real.exp M ≤ (p : ℝ)
      · exact absurd (Finset.mem_filter.mpr ⟨hp, h⟩) (by rw [hbg_emp]; simp)
      · exact lt_of_lt_of_le (not_le.mp h) hQM_ge_expM
    · have hbg1 : T_bg.card = 1 := by omega
      obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hbg1
      have hp1_mem : p1 ∈ T_bg := by rw [hp1_eq]; exact Finset.mem_singleton_self p1
      have hp1T : p1 ∈ T := (Finset.mem_filter.mp hp1_mem).1
      have hp1M : Real.exp M ≤ (p1 : ℝ) := (Finset.mem_filter.mp hp1_mem).2
      have hp1_max : ∀ x ∈ T, x ≤ p1 := by
        intro x hx
        by_cases hxM : Real.exp M ≤ (x : ℝ)
        · have hxbg : x ∈ T_bg := Finset.mem_filter.mpr ⟨hx, hxM⟩
          rw [hp1_eq, Finset.mem_singleton] at hxbg; omega
        · exact Nat.le_of_lt (by exact_mod_cast lt_of_lt_of_le (not_le.mp hxM) hp1M)
      have hfilt1 : T.filter (fun p => p1 ≤ p) = {p1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hle⟩ => le_antisymm (hp1_max x hx) hle, fun h => h ▸ ⟨hp1T, le_rfl⟩⟩
      have hfilt2 : T.filter (fun p => p1 < p) = ∅ :=
        Finset.filter_false_of_mem (fun x hx hlt => not_lt.mpr (hp1_max x hx) hlt)
      have hp1_cube : (p1 : ℝ) ^ 3 < Y := by
        have h := hTcond.1 p1 hp1T (by rw [hfilt1]; simp)
        rw [hfilt2] at h; simpa using h
      have hY_p1 : Y ≤ (p1 : ℝ) * Q_M := by
        have hY' := hTcond.2.2.2
        rw [hsplit_prod, hp1_eq, Finset.prod_singleton, mul_assoc] at hY'
        exact hY'.trans (mul_le_mul_of_nonneg_left hsm_q3 (Nat.cast_nonneg p1))
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp1M
      have hp1_sq : (p1 : ℝ) ^ 2 < Q_M := by nlinarith
      have hp1_lt_QM : (p1 : ℝ) < Q_M := by nlinarith
      refine ⟨hY_p1.trans (by nlinarith), fun p hp => ?_⟩
      exact lt_of_le_of_lt (by exact_mod_cast hp1_max p hp) hp1_lt_QM
  by_cases hYQM : Y ≤ Q_M ^ 2
  · -- Bound smallRemSum_t400 by 2^(Nat.ceil Q_M + 1)
    have hsum_le : smallRemSum_t400 PP g M 0 Y z ≤ (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by
      unfold smallRemSum_t400
      have hinner_le : ∀ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
          ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
              rosserUpper118TwoI Y T ∧ Even T.card ∧
              (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = 0 ∧
              Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
            ∏ p ∈ T, g p ≤ (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by
        intro q hq
        set Fq := (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
            rosserUpper118TwoI Y T ∧ Even T.card ∧
            (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = 0 ∧
            Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
        have hsub : Fq ⊆ (Finset.range (Nat.ceil Q_M + 1)).powerset := by
          intro T hT
          rw [Finset.mem_powerset]
          intro p hp
          have hp_lt := (hbound_T q hq T hT).2 p hp
          have hle : p ≤ Nat.ceil Q_M := Nat.cast_le.mp (hp_lt.le.trans (Nat.le_ceil Q_M))
          exact Finset.mem_range.mpr (by omega)
        calc ∑ T ∈ Fq, ∏ p ∈ T, g p
            ≤ ∑ T ∈ Fq, (1 : ℝ) := Finset.sum_le_sum (fun T hT => by
                have hTpow := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
                exact Finset.prod_le_one (fun p hp => (hg p (Finset.mem_filter.mp (hTpow hp)).1).1)
                  (fun p hp => (hg p (Finset.mem_filter.mp (hTpow hp)).1).2.le))
          _ = (Fq.card : ℝ) := by simp
          _ ≤ ((Finset.range (Nat.ceil Q_M + 1)).powerset.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by simp
      have htel : ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤ 1 := by
        have h1 := telescope_window_t393 PP g (w := 0) (z' := Real.exp M) (Real.exp_pos M).le
        have hfilt_eq : PP.filter (fun q : ℕ => 0 ≤ (q : ℝ) ∧ (q : ℝ) < Real.exp M) =
            PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M) := by
          ext q; simp [Nat.cast_nonneg]
        have hemp0 : PP.filter (fun p : ℕ => (p : ℝ) < 0) = ∅ :=
          Finset.filter_false_of_mem (fun p _ h => not_lt.mpr (Nat.cast_nonneg p) h)
        rw [hfilt_eq, hemp0, Finset.prod_empty] at h1
        rw [h1]
        have hprod_nn : 0 ≤ ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < Real.exp M), (1 - g p) :=
          Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
        linarith
      calc ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
            (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
              ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
                  rosserUpper118TwoI Y T ∧ Even T.card ∧
                  (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = 0 ∧
                  Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                ∏ p ∈ T, g p
          ≤ ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
              ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) * (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqP := (Finset.mem_filter.mp hq).1
            have hnn : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q :=
              mul_nonneg (Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2]))
                (hg q hqP).1
            exact mul_le_mul_of_nonneg_left (hinner_le q hq) hnn
        _ = (∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
              (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) * (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (2 : ℝ) ^ (Nat.ceil Q_M + 1) :=
            mul_le_mul_of_nonneg_right htel (by positivity)
        _ = (2 : ℝ) ^ (Nat.ceil Q_M + 1) := one_mul _
    refine hsum_le.trans ?_
    -- Now compare 2^(Nat.ceil Q_M + 1) to smallRemConst * V * (log D / log Y) * plFun vQ (log Y / log z)
    have hV_lb : 1 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log 2) * (1 + K / Real.log 2)) := by
      have h2D : (2 : ℝ) ≤ Real.sqrt D := by
        rw [Real.le_sqrt (by norm_num) hDpos.le]; linarith
      have h1 := prod_lt_div_V_le_t393 K hK hDpos hPP hg hA (z := 2) le_rfl h2D
      have hemp2 : PP.filter (fun p : ℕ => (p : ℝ) < 2) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp hlt
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPP p hp).1.two_le
        linarith
      rw [hemp2, Finset.prod_empty] at h1
      exact h1
    have hlogY_le : Real.log Y ≤ 2 * Real.log Q_M := by
      have h := Real.log_le_log (by linarith) hYQM
      rw [Real.log_pow] at h; simpa using h
    have hlogz_ge : M ≤ Real.log z := by
      have h := Real.log_le_log (Real.exp_pos M) hzM
      rwa [Real.log_exp] at h
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hMpos hlogz_ge
    have hu_le : Real.log Y / Real.log z ≤ 2 * Real.log Q_M / M :=
      div_le_div₀ (by positivity) hlogY_le hMpos hlogz_ge
    have hv_ge : plFun_t393 vQ_t393 (2 * Real.log Q_M / M) ≤ plFun_t393 vQ_t393 (Real.log Y / Real.log z) :=
      plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 hu_le
    have hv_pos : 0 < plFun_t393 vQ_t393 (2 * Real.log Q_M / M) := plFun_vQ_pos_t400 _
    have hY_ratio : 1 ≤ (2 * Real.log Q_M) / Real.log Y := by
      rw [one_le_div hYpos]; exact hlogY_le
    have hv_ratio : 1 ≤ plFun_t393 vQ_t393 (Real.log Y / Real.log z) / plFun_t393 vQ_t393 (2 * Real.log Q_M / M) := by
      rw [one_le_div hv_pos]; exact hv_ge
    unfold smallRemConst_t400
    dsimp only
    have heq : ((2 : ℝ) ^ (Nat.ceil Q_M + 1) * (1 / (2 * Real.log 2) * (1 + K / Real.log 2)) *
          (2 * Real.log Q_M) / plFun_t393 vQ_t393 (2 * Real.log Q_M / M)) *
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)
        = (2 : ℝ) ^ (Nat.ceil Q_M + 1) *
          ((∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log 2) * (1 + K / Real.log 2))) *
          ((2 * Real.log Q_M) / Real.log Y) *
          (plFun_t393 vQ_t393 (Real.log Y / Real.log z) / plFun_t393 vQ_t393 (2 * Real.log Q_M / M)) := by
      ring
    rw [heq]
    have hprod1 : 1 ≤ ((∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log 2) * (1 + K / Real.log 2))) *
        ((2 * Real.log Q_M) / Real.log Y) := by nlinarith
    have hprod2 : 1 ≤ (((∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log 2) * (1 + K / Real.log 2))) *
        ((2 * Real.log Q_M) / Real.log Y)) *
        (plFun_t393 vQ_t393 (Real.log Y / Real.log z) / plFun_t393 vQ_t393 (2 * Real.log Q_M / M)) := by
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.ceil Q_M + 1) := by positivity
    calc (2 : ℝ) ^ (Nat.ceil Q_M + 1)
        = (2 : ℝ) ^ (Nat.ceil Q_M + 1) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (Nat.ceil Q_M + 1) * _ := mul_le_mul_of_nonneg_left hprod2 h2pos.le
      _ = _ := by ring
  · -- Q_M^2 < Y: the s = 0 sum is 0
    have hzero : smallRemSum_t400 PP g M 0 Y z = 0 := by
      unfold smallRemSum_t400
      apply Finset.sum_eq_zero
      intro q hq
      have hemp : (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ Even T.card ∧
          (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = 0 ∧
          Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) = ∅ :=
        Finset.filter_false_of_mem (fun T hT hcond =>
          hYQM (hbound_T q hq T (Finset.mem_filter.mpr ⟨hT, hcond⟩)).1)
      rw [hemp, Finset.sum_empty, mul_zero]
    rw [hzero]
    exact hRHS_nn

open Classical in
lemma smallRemSum_succ_le_t400 {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime) (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (M : ℝ) (s : ℕ) {Y z : ℝ} (hY : 1 < Y) :
    smallRemSum_t400 PP g M (s + 1) Y z ≤
      ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
        g p1 *
        ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p2 * smallRemSum_t400 PP g M s (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  set P1 : Finset ℕ := PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3)))
  set Q0 : Finset ℕ := PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M)
  have hinner : ∀ q ∈ Q0,
      ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ Even T.card ∧
          (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s + 1 ∧
          Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T, g p
      ≤ ∑ p1 ∈ P1, g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 *
            ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ Even T'.card ∧
                (T'.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s ∧
                Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
              ∏ p ∈ T', g p := by
    intro q hq
    set Sq := (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
        rosserUpper118TwoI Y T ∧ Even T.card ∧
        (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s + 1 ∧
        Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
    let top2 : Finset ℕ → ℕ × ℕ := fun T =>
      if h1 : T.Nonempty then
        let p1 := T.max' h1
        if h2 : (T.erase p1).Nonempty then (p1, (T.erase p1).max' h2) else (0, 0)
      else (0, 0)
    set Pairs : Finset (ℕ × ℕ) := P1.biUnion (fun p1 =>
      (PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).image (fun p2 => (p1, p2)))
    have htop_big : ∀ T ∈ Sq, 2 ≤ (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card := by
      intro T hT
      have hdiv := (Finset.mem_filter.mp hT).2.2.2.1
      omega
    have hmaps : ∀ T ∈ Sq, top2 T ∈ Pairs := by
      intro T hT
      have hTpow := (Finset.mem_filter.mp hT).1
      have hTcond := (Finset.mem_filter.mp hT).2
      have hbig2 := htop_big T hT
      have hTcard2 : 2 ≤ T.card := le_trans hbig2 (Finset.card_le_card (Finset.filter_subset _ _))
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      set p1 := T.max' hTne
      have hp1T : p1 ∈ T := Finset.max'_mem T hTne
      have hT1ne : (T.erase p1).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1T]; omega)
      set p2 := (T.erase p1).max' hT1ne
      have hp2e : p2 ∈ T.erase p1 := Finset.max'_mem _ hT1ne
      have hp2T : p2 ∈ T := Finset.mem_of_mem_erase hp2e
      have hp1f := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hp1T)
      have hp2f := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hp2T)
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hPP p1 hp1f.1).pos
      have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hPP p2 hp2f.1).pos
      -- Both p1 and p2 must be ≥ exp M because T has ≥ 2 elements ≥ exp M
      have hp2M : Real.exp M ≤ (p2 : ℝ) := by
        by_contra hlt
        push_neg at hlt
        have hsub : T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ)) ⊆ {p1} := by
          intro x hx
          have hxT := (Finset.mem_filter.mp hx).1
          have hxM := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_singleton]
          by_contra hne
          have hxe : x ∈ T.erase p1 := Finset.mem_erase.mpr ⟨hne, hxT⟩
          have hle : (x : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast Finset.le_max' (T.erase p1) x hxe
          linarith
        have hle1 : (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        omega
      have hp2_lt_p1 : p2 < p1 :=
        lt_of_le_of_ne (Finset.le_max' T p2 hp2T) (Finset.mem_erase.mp hp2e).1
      have hp1M : Real.exp M ≤ (p1 : ℝ) := le_trans hp2M (by exact_mod_cast hp2_lt_p1.le)
      have hros := rosser_erase_top_two_t393 hp1T hp2e
        (fun x hx => Finset.le_max' T x hx) (fun x hx => Finset.le_max' (T.erase p1) x hx)
        hTcond.1 hp1_pos hp2_pos
      have hp1_lt_exp : (p1 : ℝ) < Real.exp (Real.log Y / 3) := by
        have hlog : 3 * Real.log (p1 : ℝ) < Real.log Y := by
          have h := Real.log_lt_log (by positivity) hros.1
          rw [Real.log_pow] at h; simpa using h
        calc (p1 : ℝ) = Real.exp (Real.log (p1 : ℝ)) := (Real.exp_log hp1_pos).symm
          _ < Real.exp (Real.log Y / 3) := Real.exp_lt_exp.mpr (by linarith)
      have hp1_P1 : p1 ∈ P1 := Finset.mem_filter.mpr ⟨hp1f.1, hp1M, lt_min hp1f.2.2 hp1_lt_exp⟩
      have hp2_mem : p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) :=
        Finset.mem_filter.mpr ⟨hp2f.1, hp2M, by exact_mod_cast hp2_lt_p1⟩
      have htop : top2 T = (p1, p2) := by simp only [top2, hTne, hT1ne, ↓reduceDIte, p1, p2]
      rw [htop]
      exact Finset.mem_biUnion.mpr ⟨p1, hp1_P1, Finset.mem_image.mpr ⟨p2, hp2_mem, rfl⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hPairs_sum : ∑ x ∈ Pairs, ∑ T ∈ Sq.filter (fun T => top2 T = x), ∏ p ∈ T, g p
        = ∑ p1 ∈ P1, ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ T ∈ Sq.filter (fun T => top2 T = (p1, p2)), ∏ p ∈ T, g p := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro p1 _
        rw [Finset.sum_image]
        intro a _ b _ h; exact (Prod.mk.inj h).2
      · intro a _ b _ hab
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
        exact hab (Prod.mk.inj h2).1.symm
    rw [hPairs_sum]
    apply Finset.sum_le_sum
    intro p1 hp1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p2 hp2
    have hp1P : p1 ∈ PP := (Finset.mem_filter.mp hp1).1
    have hp2P : p2 ∈ PP := (Finset.mem_filter.mp hp2).1
    have hp1M : Real.exp M ≤ (p1 : ℝ) := (Finset.mem_filter.mp hp1).2.1
    have hp2M : Real.exp M ≤ (p2 : ℝ) := (Finset.mem_filter.mp hp2).2.1
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hPP p1 hp1P).pos
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hPP p2 hp2P).pos
    set F := Sq.filter (fun T => top2 T = (p1, p2))
    have hfactor : ∑ T ∈ F, ∏ p ∈ T, g p =
        g p1 * (g p2 * ∑ T ∈ F, ∏ p ∈ (T.erase p1).erase p2, g p) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hTS := (Finset.mem_filter.mp hT).1
      have hTtop := (Finset.mem_filter.mp hT).2
      have hTcard2 : 2 ≤ T.card := le_trans (htop_big T hTS) (Finset.card_le_card (Finset.filter_subset _ _))
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne)]; omega)
      simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
      obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
      have hp1T : p1 ∈ T := by rw [← hp1eq]; exact Finset.max'_mem T hTne
      have hp2e : p2 ∈ T.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
      calc ∏ p ∈ T, g p = g p1 * ∏ p ∈ T.erase p1, g p := (Finset.mul_prod_erase T g hp1T).symm
        _ = g p1 * (g p2 * ∏ p ∈ (T.erase p1).erase p2, g p) := by
            rw [Finset.mul_prod_erase (T.erase p1) g hp2e]
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (hg p1 hp1P).1
    apply mul_le_mul_of_nonneg_left _ (hg p2 hp2P).1
    let φ : Finset ℕ → Finset ℕ := fun T => (T.erase p1).erase p2
    have hinj : Set.InjOn φ (F : Set (Finset ℕ)) := by
      intro T1 hT1 T2 hT2 hEq
      have hrec : ∀ T ∈ F, insert p1 (insert p2 (φ T)) = T := by
        intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hTtop := (Finset.mem_filter.mp hT).2
        have hTcard2 : 2 ≤ T.card := le_trans (htop_big T hTS) (Finset.card_le_card (Finset.filter_subset _ _))
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne)]; omega)
        simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
        obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
        have hp1T : p1 ∈ T := by rw [← hp1eq]; exact Finset.max'_mem T hTne
        have hp2e : p2 ∈ T.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
        simp only [φ, Finset.insert_erase hp2e, Finset.insert_erase hp1T]
      rw [← hrec T1 hT1, ← hrec T2 hT2, hEq]
    rw [← Finset.sum_image (f := fun T' => ∏ p ∈ T', g p) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T' hT'
      obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp hT'
      have hTS := (Finset.mem_filter.mp hTF).1
      have hTtop := (Finset.mem_filter.mp hTF).2
      have hTpow := (Finset.mem_filter.mp hTS).1
      have hTcond := (Finset.mem_filter.mp hTS).2
      have hTcard2 : 2 ≤ T.card := le_trans (htop_big T hTS) (Finset.card_le_card (Finset.filter_subset _ _))
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne)]; omega)
      simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
      obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
      have hp1T : p1 ∈ T := by rw [← hp1eq]; exact Finset.max'_mem T hTne
      have hp2e : p2 ∈ T.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
      have hmax1 : ∀ x ∈ T, x ≤ p1 := fun x hx => by rw [← hp1eq]; exact Finset.le_max' T x hx
      have hmax2 : ∀ x ∈ T.erase p1, x ≤ p2 := fun x hx => by
        rw [← hp2eq, ← hp1eq]; exact Finset.le_max' _ x hx
      have hros := rosser_erase_top_two_t393 hp1T hp2e hmax1 hmax2 hTcond.1 hp1_pos hp2_pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hros.2.1, ?_, ?_, ?_⟩
      · intro x hx
        have hxe1 : x ∈ T.erase p1 := Finset.mem_of_mem_erase hx
        have hxT : x ∈ T := Finset.mem_of_mem_erase hxe1
        have hxf := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hxT)
        have hx_lt_p2 : x < p2 := lt_of_le_of_ne (hmax2 x hxe1) (Finset.mem_erase.mp hx).1
        exact Finset.mem_filter.mpr ⟨hxf.1, hxf.2.1, by exact_mod_cast hx_lt_p2⟩
      · simp only [φ]
        rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1T]
        rcases hTcond.2.1 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · have hfilt_eq : (φ T).filter (fun p : ℕ => Real.exp M ≤ (p : ℝ)) =
            ((T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).erase p1).erase p2 := by
          ext x; simp [φ, Finset.mem_filter, Finset.mem_erase]; tauto
        have hp1_f : p1 ∈ T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ)) :=
          Finset.mem_filter.mpr ⟨hp1T, hp1M⟩
        have hp2_f : p2 ∈ (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).erase p1 :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp2e).1, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hp2e, hp2M⟩⟩
        rw [hfilt_eq, Finset.card_erase_of_mem hp2_f, Finset.card_erase_of_mem hp1_f]
        have := hTcond.2.2.1; omega
      · rw [div_le_iff₀ (mul_pos hp1_pos hp2_pos)]
        have hDle := hTcond.2.2.2
        rw [hros.2.2] at hDle
        linarith
    · intro T' hT' _
      apply Finset.prod_nonneg
      intro p hp
      exact (hg p (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1 hp)).1).1
  -- Swap sums over q ∈ Q0 and (p1, p2)
  unfold smallRemSum_t400
  have hstep1 : ∑ q ∈ Q0, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
            rosserUpper118TwoI Y T ∧ Even T.card ∧
            (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s + 1 ∧
            Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
          ∏ p ∈ T, g p
      ≤ ∑ q ∈ Q0, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (∑ p1 ∈ P1, g p1 *
            ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              g p2 *
              ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                  rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ Even T'.card ∧
                  (T'.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s ∧
                  Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                ∏ p ∈ T', g p) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).1
    have hVq_nn : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q :=
      mul_nonneg (Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2]))
        (hg q hqP).1
    exact mul_le_mul_of_nonneg_left (hinner q hq) hVq_nn
  refine hstep1.trans_eq ?_
  trans (∑ q ∈ Q0, ∑ p1 ∈ P1, ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
    g p1 * (g p2 * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
          rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ Even T'.card ∧
          (T'.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 = s ∧
          Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T', g p)))
  · apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p1 _
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p2 _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p1 _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p2 _
    rw [Finset.mul_sum, Finset.mul_sum]

/-! ### Section 3: Double Abel summation step and rank induction -/

lemma integral_sub_inv_le_opI_t400 {M t1 A : ℝ} (hM : 0 < M) (hMt : M < t1) (htA : t1 < A)
    {F : ℝ → ℝ} (hF_nn : ∀ v, 0 < v → 0 ≤ F v)
    (hF_int : IntegrableOn (fun v => F v / v) (Set.Ioi (A / t1 - 1)) volume) :
    (∫ t2 in M..t1, (1 / (A - t2)) * F (A / t2 - 1) / t2) ≤
      (1 / A) * opI_t393 F (A / t1 - 1) := by
  have hApos : 0 < A := by linarith
  have hlow_pos : 0 < A / t1 - 1 := by
    rw [sub_pos, one_lt_div (by linarith)]; exact htA
  rw [intervalIntegral.integral_of_le hMt.le, integral_Ioc_eq_integral_Ioo]
  let φ : ℝ → ℝ := fun t => A / t - 1
  let φ' : ℝ → ℝ := fun t => -A / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioo M t1, HasDerivWithinAt φ (φ' t) (Set.Ioo M t1) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hM ht.1)
    have h1 : HasDerivAt (fun x : ℝ => A / x) (-A / t ^ 2) t := by
      have h := ((hasDerivAt_id t).inv ht0).const_mul A
      convert h using 1
      · ext x; simp [div_eq_mul_inv]
      · simp [id_eq]; ring
    exact (h1.sub_const 1).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo M t1) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans hM hx.1)
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans hM hy.1)
    have h1 : A / x = A / y := by simp only [φ] at hxy; linarith
    have h2 : A * y = A * x := by
      have := (div_eq_div_iff hx0 hy0).mp h1; linarith
    exact (mul_left_cancel₀ hApos.ne' h2).symm
  have himg : φ '' Set.Ioo M t1 = Set.Ioo (A / t1 - 1) (A / M - 1) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨hMt', htt1⟩, rfl⟩
      exact ⟨by linarith [div_lt_div_of_pos_left hApos (lt_trans hM hMt') htt1],
             by linarith [div_lt_div_of_pos_left hApos hM hMt']⟩
    · rintro ⟨hv1, hv2⟩
      have hv1p : 0 < v + 1 := by linarith
      refine ⟨A / (v + 1), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hv1p]; have : A / M > v + 1 := by linarith
        rwa [gt_iff_lt, lt_div_iff₀ hM, mul_comm] at this
      · rw [div_lt_iff₀ hv1p]; have : A / t1 < v + 1 := by linarith
        rwa [div_lt_iff₀ (by linarith), mul_comm] at this
      · field_simp [hv1p.ne']; ring
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun v => F v / v)
  rw [himg] at hjac
  have hcongr : (∫ t in Set.Ioo M t1, |φ' t| • (F (φ t) / φ t)) =
      A * ∫ t in Set.Ioo M t1, (1 / (A - t)) * F (A / t - 1) / t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    have htpos : 0 < t := lt_trans hM ht.1
    have hAt : 0 < A - t := by linarith [ht.2]
    have habs : |φ' t| = A / t ^ 2 := by
      simp only [φ', neg_div, abs_neg]
      exact abs_of_pos (div_pos hApos (pow_pos htpos 2))
    simp only [smul_eq_mul, habs, φ]
    have hφ_eq : A / t - 1 = (A - t) / t := by field_simp [htpos.ne']
    rw [hφ_eq]
    field_simp [htpos.ne', hAt.ne']
  have hsub : Set.Ioo (A / t1 - 1) (A / M - 1) ⊆ Set.Ioi (A / t1 - 1) :=
    fun v hv => hv.1
  have hmono : (∫ v in Set.Ioo (A / t1 - 1) (A / M - 1), F v / v) ≤
      ∫ v in Set.Ioi (A / t1 - 1), F v / v := by
    refine setIntegral_mono_set hF_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact div_nonneg (hF_nn v (lt_trans hlow_pos hv.out)) (lt_trans hlow_pos hv.out).le
  rw [hcongr] at hjac
  unfold opI_t393
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hApos, mul_comm, ← hjac]
  exact hmono

lemma integral_div_le_setIntegral_t400 {M L1 s0 : ℝ} (hM : 0 < M) (hML : M < L1) (hLs : L1 < s0)
    {H : ℝ → ℝ} (hH_nn : ∀ w, s0 / L1 < w → 0 ≤ H w)
    (hH_int : IntegrableOn (fun w => H w / (w - 1)) (Set.Ioi (s0 / L1)) volume) :
    (∫ t1 in M..L1, (1 / (s0 - t1)) * H (s0 / t1) / t1) ≤
      (1 / s0) * ∫ w in Set.Ioi (s0 / L1), H w / (w - 1) := by
  have hs0 : 0 < s0 := by linarith
  have hL1 : 0 < L1 := lt_trans hM hML
  have hlow : 1 < s0 / L1 := by rw [one_lt_div hL1]; exact hLs
  rw [intervalIntegral.integral_of_le hML.le, integral_Ioc_eq_integral_Ioo]
  let φ : ℝ → ℝ := fun t => s0 / t
  let φ' : ℝ → ℝ := fun t => -s0 / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioo M L1, HasDerivWithinAt φ (φ' t) (Set.Ioo M L1) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hM ht.1)
    have h1 : HasDerivAt (fun x : ℝ => s0 / x) (-s0 / t ^ 2) t := by
      have h := ((hasDerivAt_id t).inv ht0).const_mul s0
      convert h using 1
      · ext x; simp [div_eq_mul_inv]
      · simp [id_eq]; ring
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo M L1) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans hM hx.1)
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans hM hy.1)
    have h2 : s0 * y = s0 * x := by
      have := (div_eq_div_iff hx0 hy0).mp hxy; linarith
    exact (mul_left_cancel₀ hs0.ne' h2).symm
  have himg : φ '' Set.Ioo M L1 = Set.Ioo (s0 / L1) (s0 / M) := by
    ext w; simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨hMt, htL⟩, rfl⟩
      exact ⟨div_lt_div_of_pos_left hs0 (lt_trans hM hMt) htL,
             div_lt_div_of_pos_left hs0 hM hMt⟩
    · rintro ⟨hw1, hw2⟩
      have hw0 : 0 < w := lt_trans (by linarith) hw1
      refine ⟨s0 / w, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hw0]; rwa [lt_div_iff₀ hM, mul_comm] at hw2
      · rw [div_lt_iff₀ hw0]; rwa [div_lt_iff₀ hL1, mul_comm] at hw1
      · field_simp [hw0.ne']
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun w => H w / (w - 1))
  rw [himg] at hjac
  have hcongr : (∫ t in Set.Ioo M L1, |φ' t| • (H (φ t) / (φ t - 1))) =
      s0 * ∫ t in Set.Ioo M L1, (1 / (s0 - t)) * H (s0 / t) / t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    have htpos : 0 < t := lt_trans hM ht.1
    have hst : 0 < s0 - t := by linarith [ht.2]
    have habs : |φ' t| = s0 / t ^ 2 := by
      simp only [φ', neg_div, abs_neg]
      exact abs_of_pos (div_pos hs0 (pow_pos htpos 2))
    simp only [smul_eq_mul, habs, φ]
    have hφ_eq : s0 / t - 1 = (s0 - t) / t := by field_simp [htpos.ne']
    rw [hφ_eq]
    field_simp [htpos.ne', hst.ne']
  have hsub : Set.Ioo (s0 / L1) (s0 / M) ⊆ Set.Ioi (s0 / L1) := fun w hw => hw.1
  have hmono : (∫ w in Set.Ioo (s0 / L1) (s0 / M), H w / (w - 1)) ≤
      ∫ w in Set.Ioi (s0 / L1), H w / (w - 1) := by
    refine setIntegral_mono_set hH_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact div_nonneg (hH_nn w hw.out) (by linarith [hw.out])
  rw [hcongr] at hjac
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hs0, mul_comm, ← hjac]
  exact hmono

open Classical in
lemma abel_double_step_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M Y z : ℝ} (hM : Real.log 2 ≤ M) (hY : 1 < Y) (hz0 : 0 < z) (hzD : z ≤ Real.sqrt D)
    {F : ℝ → ℝ} {C_F : ℝ} (hCF : 0 ≤ C_F)
    (hF_nn : ∀ u, 0 ≤ F u) (hF_anti : Antitone F)
    (hF_le : ∀ u, 0 < u → F u ≤ C_F * plFun_t393 vQ_t393 u)
    (hF_int : ∀ x, 0 < x → IntegrableOn (fun v => F v / v) (Set.Ioi x) volume)
    (hIF_int : ∀ a, 3 ≤ a → IntegrableOn (fun w => opI_t393 F (w - 2) / (w - 1)) (Set.Ioi a) volume) :
    ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
      g p1 *
      ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
          F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))
      ≤ (Real.log D / Real.log Y) *
          ((1 + K / M) ^ 2 * opT_t393 F (Real.log Y / Real.log z) +
            C_F * (40000 * (K / M) * (1 + K / M)) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hLpos : 0 < Real.log D := Real.log_pos hD1
  have hs0 : 0 < Real.log Y := Real.log_pos hY
  set s0 := Real.log Y
  set η := K / M
  have hη : 0 < η := div_pos hK hMpos
  have hRHS_nn : 0 ≤ (Real.log D / s0) *
      ((1 + η) ^ 2 * opT_t393 F (s0 / Real.log z) +
        C_F * (40000 * η * (1 + η)) * plFun_t393 vQ_t393 (s0 / Real.log z)) := by
    have hopT_nn : 0 ≤ opT_t393 F (s0 / Real.log z) := by
      unfold opT_t393
      refine setIntegral_nonneg measurableSet_Ioi (fun w hw => ?_)
      have hw3 : 3 < w := lt_of_le_of_lt (le_max_right _ 3) hw.out
      refine div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun v hv =>
        div_nonneg (hF_nn v) (by linarith [hv.out, hw3]))) (by linarith)
    have hv_nn := (plFun_vQ_pos_t400 (s0 / Real.log z)).le
    positivity
  set b1 := min z (Real.exp (s0 / 3))
  by_cases hb1 : Real.exp M < b1
  · have hb1_pos : 0 < b1 := lt_trans (Real.exp_pos M) hb1
    have hb1_D : b1 ≤ Real.sqrt D := le_trans (min_le_left _ _) hzD
    have hML1 : M < Real.log b1 := by
      have h := Real.log_lt_log (Real.exp_pos M) hb1
      rwa [Real.log_exp] at h
    have hL1_le_z : Real.log b1 ≤ Real.log z := Real.log_le_log hb1_pos (min_le_left _ _)
    have hL1_le_s3 : Real.log b1 ≤ s0 / 3 := by
      have h := Real.log_le_log hb1_pos (min_le_right z (Real.exp (s0 / 3)))
      rwa [Real.log_exp] at h
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (lt_trans hMpos hML1) hL1_le_z
    have hL1_eq : Real.log b1 = min (Real.log z) (s0 / 3) := by
      simp only [b1]
      by_cases h : z ≤ Real.exp (s0 / 3)
      · rw [min_eq_left h, min_eq_left]
        have := Real.log_le_log hz0 h; rwa [Real.log_exp] at this
      · push_neg at h
        rw [min_eq_right h.le, Real.log_exp, min_eq_right]
        have := Real.log_le_log (Real.exp_pos _) h.le; rwa [Real.log_exp] at this
    have hs0_div_L1 : s0 / Real.log b1 = max (s0 / Real.log z) 3 := by
      rw [hL1_eq]
      by_cases h : Real.log z ≤ s0 / 3
      · rw [min_eq_left h, max_eq_left]
        rw [le_div_iff₀ hlogz_pos]; linarith
      · push_neg at h
        rw [min_eq_right h.le, max_eq_right]
        · field_simp [hs0.ne']
        · rw [div_le_iff₀ hlogz_pos]; linarith
    -- First bound the inner p2-sum for each p1 in the outer filter
    have hIF_anti : AntitoneOn (opI_t393 F) (Set.Ioi 0) := by
      intro x hx y hy hxy
      unfold opI_t393
      refine setIntegral_mono_set (hF_int x hx.out) ?_ (Set.Ioi_subset_Ioi hxy).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact div_nonneg (hF_nn v) (lt_trans hx.out hv.out).le
    have hIF_nn : ∀ x, 0 < x → 0 ≤ opI_t393 F x := fun x hx =>
      setIntegral_nonneg measurableSet_Ioi (fun v hv => div_nonneg (hF_nn v) (lt_trans hx hv.out).le)
    let Ψ1 : ℝ → ℝ := fun t1 =>
      (1 / (s0 - t1)) * ((1 + η) * opI_t393 F (s0 / t1 - 2) + 2 * η * F (s0 / t1 - 2))
    have hinner : ∀ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b1),
        ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
            F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))
        ≤ Real.log D * Ψ1 (Real.log (p1 : ℝ)) := by
      intro p1 hp1
      have hp1P := (Finset.mem_filter.mp hp1).1
      have hp1_lo := (Finset.mem_filter.mp hp1).2.1
      have hp1_hi := (Finset.mem_filter.mp hp1).2.2
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp1_lo
      have hp1_D : (p1 : ℝ) ≤ Real.sqrt D := (hPP p1 hp1P).2.le
      set t1 := Real.log (p1 : ℝ)
      have hMt1 : M ≤ t1 := by
        have h := Real.log_le_log (Real.exp_pos M) hp1_lo; rwa [Real.log_exp] at h
      have ht1_lt_L1 : t1 < Real.log b1 := Real.log_lt_log hp1_pos hp1_hi
      have ht1_lt_s3 : t1 < s0 / 3 := lt_of_lt_of_le ht1_lt_L1 hL1_le_s3
      have hst1_pos : 0 < s0 - t1 := by linarith
      have ht1_pos : 0 < t1 := lt_of_lt_of_le hMpos hMt1
      have hs_t1_gt2 : 0 < s0 / t1 - 2 := by
        rw [sub_pos, lt_div_iff₀ ht1_pos]; linarith
      by_cases hMlt : M < t1
      · set A := s0 - t1
        have ht1A : t1 < A := by simp only [A]; linarith
        let Ψ2 : ℝ → ℝ := fun t2 => (1 / (A - t2)) * F (A / t2 - 1)
        have hΨ2_nn : ∀ t2 ∈ Set.Icc M t1, 0 ≤ Ψ2 t2 := by
          intro t2 ht2
          exact mul_nonneg (div_nonneg zero_le_one (by linarith [ht2.2])) (hF_nn _)
        have hΨ2_mono : MonotoneOn Ψ2 (Set.Icc M t1) := by
          intro x hx y hy hxy
          have hxpos : 0 < x := lt_of_lt_of_le hMpos hx.1
          have hAx : 0 < A - x := by linarith [hx.2]
          have hAy : 0 < A - y := by linarith [hy.2]
          have h1 : 1 / (A - x) ≤ 1 / (A - y) := div_le_div_of_nonneg_left zero_le_one hAy (by linarith)
          have h2 : A / y - 1 ≤ A / x - 1 := by
            have := div_le_div_of_nonneg_left (by linarith : 0 ≤ A) hxpos hxy; linarith
          exact mul_le_mul h1 (hF_anti h2) (hF_nn _) (div_nonneg zero_le_one hAy.le)
        have hrew : ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
                F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))
            = Real.log D * ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                g p2 * Ψ2 (Real.log (p2 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p2 hp2
          have hp2_pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) (Finset.mem_filter.mp hp2).2.1
          have hlogp2 : 0 < Real.log (p2 : ℝ) := by
            have h := Real.log_le_log (Real.exp_pos M) (Finset.mem_filter.mp hp2).2.1
            rw [Real.log_exp] at h; linarith
          have hlogdiv : Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) = A - Real.log (p2 : ℝ) := by
            rw [Real.log_div (by linarith) (mul_pos hp1_pos hp2_pos).ne',
              Real.log_mul hp1_pos.ne' hp2_pos.ne']
            simp only [A, s0, t1]; ring
          have harg : (A - Real.log (p2 : ℝ)) / Real.log (p2 : ℝ) = A / Real.log (p2 : ℝ) - 1 := by
            field_simp [hlogp2.ne']
          rw [hlogdiv, harg]
          simp only [Ψ2]; ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ hLpos.le
        have habel := abel_sum_g_le_t393 K hK hPP hg hA hM hp1_pos hMlt hp1_D hΨ2_nn hΨ2_mono
        refine habel.trans ?_
        have hAt1 : A / t1 - 1 = s0 / t1 - 2 := by simp only [A]; field_simp [ht1_pos.ne']; ring
        have hint := integral_sub_inv_le_opI_t400 hMpos hMlt ht1A (fun v _ => hF_nn v)
          (by rw [hAt1]; exact hF_int _ hs_t1_gt2)
        rw [hAt1] at hint
        have hbd : Ψ2 t1 ≤ (2 / A) * F (s0 / t1 - 2) := by
          simp only [Ψ2, hAt1]
          have h1 : 1 / (A - t1) ≤ 2 / A := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; simp only [A]; linarith
          exact mul_le_mul_of_nonneg_right h1 (hF_nn _)
        have h1 : (1 + η) * (∫ t2 in M..t1, Ψ2 t2 / t2) ≤ (1 + η) * ((1 / A) * opI_t393 F (s0 / t1 - 2)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
        have h2 : η * Ψ2 t1 ≤ η * ((2 / A) * F (s0 / t1 - 2)) :=
          mul_le_mul_of_nonneg_left hbd hη.le
        have h3 : (1 + η) * ((1 / A) * opI_t393 F (s0 / t1 - 2)) + η * ((2 / A) * F (s0 / t1 - 2)) = Ψ1 t1 := by
          simp only [Ψ1, A]; ring
        linarith
      · have hemp : PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) = ∅ := by
          apply Finset.filter_false_of_mem
          intro p _ h
          have hlogp : Real.log (p : ℝ) < t1 := Real.log_lt_log (lt_of_lt_of_le (Real.exp_pos M) h.1) h.2
          have hMle : M ≤ Real.log (p : ℝ) := by
            have := Real.log_le_log (Real.exp_pos M) h.1; rwa [Real.log_exp] at this
          linarith
        rw [hemp, Finset.sum_empty]
        have hΨ1_nn : 0 ≤ Ψ1 t1 := by
          simp only [Ψ1]
          exact mul_nonneg (div_nonneg zero_le_one hst1_pos.le)
            (add_nonneg (mul_nonneg (by positivity) (hIF_nn _ hs_t1_gt2)) (mul_nonneg (by positivity) (hF_nn _)))
        exact mul_nonneg hLpos.le hΨ1_nn
    -- Now apply abel_sum_g_le_t393 to the outer p1-sum
    have houter1 : ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b1),
          g p1 * ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))
        ≤ Real.log D * ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b1),
            g p1 * Ψ1 (Real.log (p1 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p1 hp1
      have hp1P := (Finset.mem_filter.mp hp1).1
      calc g p1 * _ ≤ g p1 * (Real.log D * Ψ1 (Real.log (p1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hinner p1 hp1) (hg p1 hp1P).1
        _ = Real.log D * (g p1 * Ψ1 (Real.log (p1 : ℝ))) := by ring
    refine houter1.trans ?_
    have hΨ1_nn : ∀ t1 ∈ Set.Icc M (Real.log b1), 0 ≤ Ψ1 t1 := by
      intro t1 ht1
      have ht1p : 0 < t1 := lt_of_lt_of_le hMpos ht1.1
      have ht1s : t1 ≤ s0 / 3 := le_trans ht1.2 hL1_le_s3
      have harg : 0 < s0 / t1 - 2 := by rw [sub_pos, lt_div_iff₀ ht1p]; linarith
      simp only [Ψ1]
      exact mul_nonneg (div_nonneg zero_le_one (by linarith))
        (add_nonneg (mul_nonneg (by positivity) (hIF_nn _ harg)) (mul_nonneg (by positivity) (hF_nn _)))
    have hΨ1_mono : MonotoneOn Ψ1 (Set.Icc M (Real.log b1)) := by
      intro x hx y hy hxy
      have hxp : 0 < x := lt_of_lt_of_le hMpos hx.1
      have hyp : 0 < y := lt_of_lt_of_le hxp hxy
      have hxs : x ≤ s0 / 3 := le_trans hx.2 hL1_le_s3
      have hys : y ≤ s0 / 3 := le_trans hy.2 hL1_le_s3
      have hargx : 0 < s0 / x - 2 := by rw [sub_pos, lt_div_iff₀ hxp]; linarith
      have hargy : 0 < s0 / y - 2 := by rw [sub_pos, lt_div_iff₀ hyp]; linarith
      have harg_le : s0 / y - 2 ≤ s0 / x - 2 := by
        have := div_le_div_of_nonneg_left hs0.le hxp hxy; linarith
      have h1 : 1 / (s0 - x) ≤ 1 / (s0 - y) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
      have h2 : (1 + η) * opI_t393 F (s0 / x - 2) + 2 * η * F (s0 / x - 2)
          ≤ (1 + η) * opI_t393 F (s0 / y - 2) + 2 * η * F (s0 / y - 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hIF_anti hargy hargx harg_le) (by positivity))
          (mul_le_mul_of_nonneg_left (hF_anti harg_le) (by positivity))
      exact mul_le_mul h1 h2
        (add_nonneg (mul_nonneg (by positivity) (hIF_nn _ hargx)) (mul_nonneg (by positivity) (hF_nn _)))
        (div_nonneg zero_le_one (by linarith))
    have habel1 := abel_sum_g_le_t393 K hK hPP hg hA hM hb1_pos hML1 hb1_D hΨ1_nn hΨ1_mono
    refine (mul_le_mul_of_nonneg_left habel1 hLpos.le).trans ?_
    -- Bound the outer integral and boundary term
    let H : ℝ → ℝ := fun w => (1 + η) * opI_t393 F (w - 2) + 2 * η * F (w - 2)
    have hlow3 : 3 ≤ s0 / Real.log b1 := by rw [hs0_div_L1]; exact le_max_right _ 3
    have hH_int1 : IntegrableOn (fun w => ((1 + η) * opI_t393 F (w - 2)) / (w - 1))
        (Set.Ioi (s0 / Real.log b1)) volume := by
      have h := (hIF_int (s0 / Real.log b1) hlow3).const_mul (1 + η)
      convert h using 1; ext w; ring
    have hH_int2 : IntegrableOn (fun w => (2 * η * F (w - 2)) / (w - 1))
        (Set.Ioi (s0 / Real.log b1)) volume := by
      have hshift : IntegrableOn (fun w => F (w - 2) / (w - 2)) (Set.Ioi (s0 / Real.log b1)) volume := by
        have hpre : (fun x : ℝ => x - 2) ⁻¹' Set.Ioi (s0 / Real.log b1 - 2) = Set.Ioi (s0 / Real.log b1) := by
          ext x; simp
        rw [← hpre]
        exact (hF_int (s0 / Real.log b1 - 2) (by linarith)).comp_sub_right 2
      have hdom : IntegrableOn (fun w => (2 * η) * (F (w - 2) / (w - 2))) (Set.Ioi (s0 / Real.log b1)) volume :=
        hshift.const_mul (2 * η)
      refine hdom.mono' ?_ ?_
      · have hmF : Measurable (fun w : ℝ => (2 * η * F (w - 2)) / (w - 1)) :=
          ((hF_anti.measurable.comp (measurable_id.sub_const 2)).const_mul (2 * η)).div
            (measurable_id.sub_const 1)
        exact hmF.aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have hw3 : 3 < w := lt_of_le_of_lt hlow3 hw.out
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity) (hF_nn _)) (by linarith))]
        have h1 : F (w - 2) / (w - 1) ≤ F (w - 2) / (w - 2) :=
          div_le_div_of_nonneg_left (hF_nn _) (by linarith) (by linarith)
        have h2 : (2 * η * F (w - 2)) / (w - 1) = (2 * η) * (F (w - 2) / (w - 1)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hH_int : IntegrableOn (fun w => H w / (w - 1)) (Set.Ioi (s0 / Real.log b1)) volume := by
      have h := hH_int1.add hH_int2
      convert h using 1; ext w; simp only [H]; ring
    have hint1 := integral_div_le_setIntegral_t400 hMpos hML1 (by linarith : Real.log b1 < s0)
      (fun w hw => add_nonneg (mul_nonneg (by positivity) (hIF_nn _ (by linarith [hlow3, hw])))
        (mul_nonneg (by positivity) (hF_nn _)))
      hH_int
    -- Split ∫ H(w)/(w-1) into opT F and opI F
    have hH_split : (∫ w in Set.Ioi (s0 / Real.log b1), H w / (w - 1)) =
        (1 + η) * opT_t393 F (s0 / Real.log z) +
          (2 * η) * ∫ w in Set.Ioi (s0 / Real.log b1), F (w - 2) / (w - 1) := by
      have hfun : (fun w => H w / (w - 1)) =
          (fun w => ((1 + η) * opI_t393 F (w - 2)) / (w - 1)) +
          (fun w => (2 * η * F (w - 2)) / (w - 1)) := by
        ext w; simp only [H, Pi.add_apply]; ring
      rw [hfun, integral_add hH_int1 hH_int2]
      have h1 : (∫ w in Set.Ioi (s0 / Real.log b1), ((1 + η) * opI_t393 F (w - 2)) / (w - 1))
          = (1 + η) * opT_t393 F (s0 / Real.log z) := by
        unfold opT_t393
        rw [← hs0_div_L1, ← integral_const_mul]
        congr 1; ext w; ring
      have h2 : (∫ w in Set.Ioi (s0 / Real.log b1), (2 * η * F (w - 2)) / (w - 1))
          = (2 * η) * ∫ w in Set.Ioi (s0 / Real.log b1), F (w - 2) / (w - 1) := by
        rw [← integral_const_mul]
        congr 1; ext w; ring
      rw [h1, h2]
    have hF_int_le : (∫ w in Set.Ioi (s0 / Real.log b1), F (w - 2) / (w - 1)) ≤
        opI_t393 F (max (s0 / Real.log z) 3 - 2) := by
      have hshift_int : IntegrableOn (fun w => F (w - 2) / (w - 2)) (Set.Ioi (s0 / Real.log b1)) volume := by
        have hpre : (fun x : ℝ => x - 2) ⁻¹' Set.Ioi (s0 / Real.log b1 - 2) = Set.Ioi (s0 / Real.log b1) := by
          ext x; simp
        rw [← hpre]
        exact (hF_int (s0 / Real.log b1 - 2) (by linarith)).comp_sub_right 2
      have hmono : (∫ w in Set.Ioi (s0 / Real.log b1), F (w - 2) / (w - 1)) ≤
          ∫ w in Set.Ioi (s0 / Real.log b1), F (w - 2) / (w - 2) := by
        refine setIntegral_mono_on ?_ hshift_int measurableSet_Ioi (fun w hw => ?_)
        · have h := hH_int2.const_mul (2 * η)⁻¹
          convert h using 1; ext w; field_simp [hη.ne']
        · exact div_le_div_of_nonneg_left (hF_nn _) (by linarith [hlow3, hw.out]) (by linarith)
      refine hmono.trans_eq ?_
      rw [hs0_div_L1]
      unfold opI_t393
      have himg : (fun w : ℝ => w - 2) '' Set.Ioi (max (s0 / Real.log z) 3) =
          Set.Ioi (max (s0 / Real.log z) 3 - 2) := by
        ext v; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨w, hw, hvw⟩ => by linarith, fun hv => ⟨v + 2, by linarith, by ring⟩⟩
      have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ioi (max (s0 / Real.log z) 3)) (f := fun w : ℝ => w - 2) (f' := fun _ => (1 : ℝ))
        measurableSet_Ioi (fun x _ => ((hasDerivAt_id x).sub_const 2).hasDerivWithinAt)
        (fun x _ y _ hxy => by linarith) (fun v => F v / v)
      rw [himg] at hjac
      simpa using hjac.symm
    -- Bound F and opI F at (max u 3 - 2) by C_F * plFun vQ u
    set u := s0 / Real.log z
    have hF_shift : F (max u 3 - 2) ≤ C_F * (3000 * plFun_t393 vQ_t393 u) := by
      have h1 := hF_le (max u 3 - 2) (by linarith [le_max_right u 3])
      have h2 := plFun_vQ_shift_le_t400 u
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCF)
    have hIF_shift : opI_t393 F (max u 3 - 2) ≤ C_F * (10000 * plFun_t393 vQ_t393 u) := by
      have h1 : opI_t393 F (max u 3 - 2) ≤ C_F * opI_t393 (plFun_t393 vQ_t393) (max u 3 - 2) := by
        unfold opI_t393
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hF_int _ (by linarith [le_max_right u 3]))
          ((plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2
            (by linarith [le_max_right u 3])).const_mul C_F)
          measurableSet_Ioi (fun v hv => ?_)
        have hv0 : 0 < v := by linarith [hv.out, le_max_right u 3]
        have hle := hF_le v hv0
        have heq : C_F * (plFun_t393 vQ_t393 v / v) = (C_F * plFun_t393 vQ_t393 v) / v := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right hle hv0.le
      exact h1.trans (mul_le_mul_of_nonneg_left (opI_plFun_vQ_shift_le_t400 u) hCF)
    -- Bound the boundary term η * Ψ1 (Real.log b1)
    have hbd1 : Ψ1 (Real.log b1) ≤ (3 / 2 / s0) * ((1 + η) * opI_t393 F (max u 3 - 2) + 2 * η * F (max u 3 - 2)) := by
      simp only [Ψ1, hs0_div_L1]
      have h1 : 1 / (s0 - Real.log b1) ≤ 3 / 2 / s0 := by
        rw [div_le_div_iff₀ (by linarith) hs0]; linarith
      exact mul_le_mul_of_nonneg_right h1
        (add_nonneg (mul_nonneg (by positivity) (hIF_nn _ (by linarith [le_max_right u 3])))
          (mul_nonneg (by positivity) (hF_nn _)))
    -- Combine all pieces
    have hcomb : (1 + η) * (∫ t1 in M..Real.log b1, Ψ1 t1 / t1) + η * Ψ1 (Real.log b1)
        ≤ (1 / s0) * ((1 + η) ^ 2 * opT_t393 F u +
            C_F * (40000 * η * (1 + η)) * plFun_t393 vQ_t393 u) := by
      have hpart1 : (1 + η) * (∫ t1 in M..Real.log b1, Ψ1 t1 / t1)
          ≤ (1 / s0) * ((1 + η) ^ 2 * opT_t393 F u +
              (1 + η) * (2 * η) * opI_t393 F (max u 3 - 2)) := by
        have ha : (∫ t1 in M..Real.log b1, Ψ1 t1 / t1)
            ≤ (1 / s0) * ((1 + η) * opT_t393 F u + (2 * η) * opI_t393 F (max u 3 - 2)) := by
          refine hint1.trans ?_
          rw [hH_split]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hs0.le)
          linarith [mul_le_mul_of_nonneg_left hF_int_le (by positivity : 0 ≤ 2 * η)]
        have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1 + η)
        refine hb.trans_eq ?_; ring
      have hpart2 : η * Ψ1 (Real.log b1)
          ≤ (1 / s0) * ((3 / 2) * η * (1 + η) * opI_t393 F (max u 3 - 2) +
              3 * η ^ 2 * F (max u 3 - 2)) := by
        have hb := mul_le_mul_of_nonneg_left hbd1 hη.le
        refine hb.trans_eq ?_; ring
      have herr : (1 + η) * (2 * η) * opI_t393 F (max u 3 - 2) +
            ((3 / 2) * η * (1 + η) * opI_t393 F (max u 3 - 2) + 3 * η ^ 2 * F (max u 3 - 2))
          ≤ C_F * (40000 * η * (1 + η)) * plFun_t393 vQ_t393 u := by
        have hv_nn := (plFun_vQ_pos_t400 u).le
        have h1 : ((7 / 2) * η * (1 + η)) * opI_t393 F (max u 3 - 2)
            ≤ ((7 / 2) * η * (1 + η)) * (C_F * (10000 * plFun_t393 vQ_t393 u)) :=
          mul_le_mul_of_nonneg_left hIF_shift (by positivity)
        have h2 : (3 * η ^ 2) * F (max u 3 - 2)
            ≤ (3 * η ^ 2) * (C_F * (3000 * plFun_t393 vQ_t393 u)) :=
          mul_le_mul_of_nonneg_left hF_shift (by positivity)
        have h3 : (3 * η ^ 2) * (C_F * (3000 * plFun_t393 vQ_t393 u))
            ≤ (3 * η * (1 + η)) * (C_F * (3000 * plFun_t393 vQ_t393 u)) := by
          have : η ^ 2 ≤ η * (1 + η) := by nlinarith
          nlinarith [mul_nonneg hCF hv_nn]
        linarith
      have hsum_le : (1 + η) * (∫ t1 in M..Real.log b1, Ψ1 t1 / t1) + η * Ψ1 (Real.log b1)
          ≤ (1 / s0) * ((1 + η) ^ 2 * opT_t393 F u +
              ((1 + η) * (2 * η) * opI_t393 F (max u 3 - 2) +
                ((3 / 2) * η * (1 + η) * opI_t393 F (max u 3 - 2) + 3 * η ^ 2 * F (max u 3 - 2)))) := by
        linarith
      refine hsum_le.trans ?_
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hs0.le)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hLpos.le
    refine hmul.trans_eq ?_; ring
  · have hemp : PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p _ h; linarith [h.1, h.2]
    rw [hemp, Finset.sum_empty]
    exact hRHS_nn

/-! ### Section 4: Rank induction for `cleanSum` and `smallRemSum`, and final theorem -/

lemma g0_div_integrable_t400 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v => g0_t393 v / v) (Set.Ioi x) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left x 3)]
  refine IntegrableOn.union ?_ ?_
  · have hm : Measurable (fun v => g0_t393 v / v) := g0_antitone_t400.measurable.div measurable_id
    refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable.restrict (3 / 2 / x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := lt_trans hx hv.1
    rw [Real.norm_of_nonneg (div_nonneg (g0_nonneg_t400 v) hv0.le)]
    have hle : g0_t393 v ≤ 3 / 2 := by unfold g0_t393; split_ifs <;> linarith
    exact div_le_div₀ (by norm_num) hle hx hv.1.le
  · have hzero : Set.EqOn (fun v => g0_t393 v / v) (fun _ => 0) (Set.Ioi (max x 3)) := by
      intro v hv; dsimp only; unfold g0_t393
      rw [ite_eq_right_iff.mpr (fun h => by linarith [le_max_right x 3, Set.mem_Ioi.mp hv]), zero_div]
    exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi

lemma opI_g0_div_integrable_t400 {a : ℝ} (ha : 3 ≤ a) :
    IntegrableOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (Set.Ioi a) volume := by
  have hI0_nn : ∀ x, 0 < x → 0 ≤ opI_t393 g0_t393 x := fun x hx =>
    setIntegral_nonneg measurableSet_Ioi (fun v hv => div_nonneg (g0_nonneg_t400 v) (lt_trans hx hv.out).le)
  have hI0_anti : AntitoneOn (opI_t393 g0_t393) (Set.Ioi 0) := by
    intro x hx y hy hxy
    unfold opI_t393
    refine setIntegral_mono_set (g0_div_integrable_t400 hx.out) ?_ (Set.Ioi_subset_Ioi hxy).eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact div_nonneg (g0_nonneg_t400 v) (lt_trans hx.out hv.out).le
  have hm : AEStronglyMeasurable (fun w => opI_t393 g0_t393 (w - 2) / (w - 1))
      (volume.restrict (Set.Ioi a)) := by
    let f' : ℝ → ℝ := fun w => if a < w then opI_t393 g0_t393 (w - 2) / (w - 1) else opI_t393 g0_t393 (a - 2) / (a - 1)
    have hf'_anti : Antitone f' := by
      intro w1 w2 hw12
      simp only [f']
      split_ifs with h1 h2
      · exact div_le_div₀ (hI0_nn _ (by linarith))
          (hI0_anti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))
          (by linarith) (by linarith)
      · exfalso; linarith
      · exact div_le_div₀ (hI0_nn _ (by linarith))
          (hI0_anti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))
          (by linarith) (by linarith)
      · exact le_rfl
    have heq : f' =ᵐ[volume.restrict (Set.Ioi a)] fun w => opI_t393 g0_t393 (w - 2) / (w - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      simp only [f', ite_eq_left_iff, not_lt]
      intro h; exact absurd hw.out (not_lt.mpr h)
    exact hf'_anti.measurable.aestronglyMeasurable.restrict.congr heq
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left a 5)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp)
      (hm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (opI_t393 g0_t393 1 / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw2 : 1 < w - 2 := by linarith [hw.1, ha]
    rw [Real.norm_of_nonneg (div_nonneg (hI0_nn _ (by linarith)) (by linarith [hw.1, ha]))]
    exact div_le_div₀ (hI0_nn 1 (by norm_num))
      (hI0_anti (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hw2.le)
      (by norm_num) (by linarith [hw.1, ha])
  · have hzero : Set.EqOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (fun _ => 0) (Set.Ioi (max a 5)) := by
      intro w hw; dsimp only
      have hw5 : 5 < w := lt_of_le_of_lt (le_max_right a 5) hw.out
      rw [opI_g0_eq_t393 (by linarith), ite_eq_right_iff.mpr (fun h => by linarith), zero_div]
    exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi

open Classical in
lemma abel_double_step_lincomb_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M Y z : ℝ} (hM : Real.log 2 ≤ M) (hY : 1 < Y) (hz0 : 0 < z) (hzD : z ≤ Real.sqrt D)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    {F : ℝ → ℝ} {C_F : ℝ} (hCF : 0 ≤ C_F)
    (hF_nn : ∀ u, 0 ≤ F u) (hF_anti : Antitone F)
    (hF_le : ∀ u, 0 < u → F u ≤ C_F * plFun_t393 vQ_t393 u)
    (hF_int : ∀ x, 0 < x → IntegrableOn (fun v => F v / v) (Set.Ioi x) volume)
    (hIF_int : ∀ a, 3 ≤ a → IntegrableOn (fun w => opI_t393 F (w - 2) / (w - 1)) (Set.Ioi a) volume) :
    ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
      g p1 *
      ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
          (c1 * F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)) +
            c2 * plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ))))
      ≤ (Real.log D / Real.log Y) *
          (c1 * ((1 + K / M) ^ 2 * opT_t393 F (Real.log Y / Real.log z) +
              C_F * (40000 * (K / M) * (1 + K / M)) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) +
            c2 * ((1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M)) *
              plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
  have hsplit : ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
        g p1 *
        ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
            (c1 * F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)) +
              c2 * plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ))))
      = c1 * (∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
          g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))) +
        c2 * (∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
          g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p1 _
    rw [← mul_add, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro p2 _; ring
  rw [hsplit]
  have h1 := abel_double_step_t400 K hK hD1 hPP hg hA hM hY hz0 hzD hCF hF_nn hF_anti hF_le hF_int hIF_int
  have h2 := abel_double_step_t400 K hK hD1 hPP hg hA hM hY hz0 hzD (C_F := 1) zero_le_one
    (plFun_nonneg_t393 vQ_t393 cert_v_anti_t393.2)
    (plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2)
    (fun u _ => by rw [one_mul])
    (fun x hx => plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 hx)
    (fun a ha => opI_plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 ha)
  have h2' : (Real.log D / Real.log Y) *
        ((1 + K / M) ^ 2 * opT_t393 (plFun_t393 vQ_t393) (Real.log Y / Real.log z) +
          1 * (40000 * (K / M) * (1 + K / M)) * plFun_t393 vQ_t393 (Real.log Y / Real.log z))
      ≤ (Real.log D / Real.log Y) *
        (((1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M)) *
          plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    have hD_Y : 0 ≤ Real.log D / Real.log Y := div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le
    apply mul_le_mul_of_nonneg_left _ hD_Y
    have hopT := opT_plFun_vQ_le_t400 (Real.log Y / Real.log z)
    have hsq : 0 ≤ (1 + K / M) ^ 2 := sq_nonneg _
    nlinarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left (h2.trans h2') hc2)
  refine hcomb.trans_eq ?_; ring

open Classical in
lemma cleanSum_step_from_bound_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M : ℝ} (hM : Real.log 2 ≤ M)
    (r : ℕ) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    {F : ℝ → ℝ} {C_F : ℝ} (hCF : 0 ≤ C_F)
    (hF_nn : ∀ u, 0 ≤ F u) (hF_anti : Antitone F)
    (hF_le : ∀ u, 0 < u → F u ≤ C_F * plFun_t393 vQ_t393 u)
    (hF_int : ∀ x, 0 < x → IntegrableOn (fun v => F v / v) (Set.Ioi x) volume)
    (hIF_int : ∀ a, 3 ≤ a → IntegrableOn (fun w => opI_t393 F (w - 2) / (w - 1)) (Set.Ioi a) volume)
    (hrec : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M r Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          (c1 * F (Real.log Y / Real.log z) + c2 * plFun_t393 vQ_t393 (Real.log Y / Real.log z))) :
    ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M (r + 1) Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          (c1 * ((1 + K / M) ^ 2 * opT_t393 F (Real.log Y / Real.log z) +
              C_F * (40000 * (K / M) * (1 + K / M)) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) +
            c2 * ((1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M)) *
              plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
  intro Y z hY hz0 hzD
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have h1 := cleanSum_succ_le_t393 (fun p hp => (hPP p hp).1) hg M r hY
  refine h1.trans ?_
  have h2 : ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
        g p1 *
        ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p2 * cleanSum_t393 PP g M r (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ)
      ≤ (∏ p ∈ PP, (1 - g p)) *
        ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
          g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              (c1 * F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)) +
                c2 * plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p1 hp1
    have hp1P := (Finset.mem_filter.mp hp1).1
    have hp1_lo := (Finset.mem_filter.mp hp1).2.1
    have hp1_hi := lt_of_lt_of_le (Finset.mem_filter.mp hp1).2.2 (min_le_right _ _)
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp1_lo
    rw [← mul_assoc, mul_comm (∏ p ∈ PP, (1 - g p)) (g p1), mul_assoc, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hg p1 hp1P).1
    apply Finset.sum_le_sum; intro p2 hp2
    have hp2P := (Finset.mem_filter.mp hp2).1
    have hp2_lo := (Finset.mem_filter.mp hp2).2.1
    have hp2_lt := (Finset.mem_filter.mp hp2).2.2
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp2_lo
    have hY' : 1 < Y / ((p1 : ℝ) * (p2 : ℝ)) := by
      rw [one_lt_div (mul_pos hp1_pos hp2_pos)]
      have hlog1 : Real.log (p1 : ℝ) < Real.log Y / 3 := by
        have h := Real.log_lt_log hp1_pos hp1_hi; rwa [Real.log_exp] at h
      have hlog2 : Real.log (p2 : ℝ) < Real.log (p1 : ℝ) := Real.log_lt_log hp2_pos hp2_lt
      have hlogprod : Real.log ((p1 : ℝ) * (p2 : ℝ)) < Real.log Y := by
        rw [Real.log_mul hp1_pos.ne' hp2_pos.ne']; linarith
      calc (p1 : ℝ) * (p2 : ℝ) = Real.exp (Real.log ((p1 : ℝ) * (p2 : ℝ))) := (Real.exp_log (mul_pos hp1_pos hp2_pos)).symm
        _ < Real.exp (Real.log Y) := Real.exp_lt_exp.mpr hlogprod
        _ = Y := Real.exp_log (by linarith)
    have hstep := hrec (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ) hY' hp2_pos (hPP p2 hp2P).2.le
    calc g p2 * cleanSum_t393 PP g M r (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ)
        ≤ g p2 * ((∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
            (c1 * F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)) +
              c2 * plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hstep (hg p2 hp2P).1
      _ = (∏ p ∈ PP, (1 - g p)) * (g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
            (c1 * F (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)) +
              c2 * plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ))))) := by
          ring
  refine h2.trans ?_
  have h3 := abel_double_step_lincomb_t400 K hK hD1 hPP hg hA hM hY hz0 hzD hc1 hc2 hCF hF_nn hF_anti hF_le hF_int hIF_int
  have h4 := mul_le_mul_of_nonneg_left h3 hVpos.le
  refine h4.trans_eq ?_; ring

open Classical in
lemma cleanSum_ge_four_le_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M : ℝ} (hM : Real.log 2 ≤ M) (hKM : K / M ≤ 1 / 10 ^ 10) :
    ∀ (j : ℕ) (Y z : ℝ), 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M (4 + j) Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) * plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hη_nn : 0 ≤ K / M := div_nonneg hK.le hMpos.le
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsq : (1 + K / M) ^ 2 ≤ 1 + 1 / 10 ^ 9 := by nlinarith
  have herr : 40000 * (K / M) * (1 + K / M) ≤ 1 / 10 ^ 5 := by nlinarith
  have hcontr : (1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M) ≤ 541 / 1000 := by
    nlinarith
  -- Step 0 -> 1 -> 2 -> 3 -> 4
  have h0 : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M 0 Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          ((1 + 1 / 10 ^ 5 : ℝ) * g0_t393 (Real.log Y / Real.log z) +
            (1 / 10 ^ 5 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    intro Y z hY hz0 hzD
    have h := cleanSum_zero_le_t393 K hK hD1 hPP hg hA hM hY hz0 hzD
    refine h.trans ?_
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hg0 := g0_nonneg_t400 (Real.log Y / Real.log z)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hc1 : 1 + K / M ≤ 1 + 1 / 10 ^ 5 := by linarith
    have hc2 : 3 * (1 + K / M) * (K / M) / 2 ≤ 1 / 10 ^ 5 := by nlinarith
    nlinarith
  have h1 : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M 1 Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          ((1 + 2 / 10 ^ 5 : ℝ) * plFun_t393 g1Q_t393 (Real.log Y / Real.log z) +
            (4 / 10 ^ 5 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    intro Y z hY hz0 hzD
    have h := cleanSum_step_from_bound_t400 K hK hD1 hPP hg hA hM 0 (by norm_num) (by norm_num)
      (C_F := 3 / 2) (by norm_num) g0_nonneg_t400 g0_antitone_t400 (fun u hu => g0_le_plFun_vQ_t400 hu.le)
      (fun x hx => g0_div_integrable_t400 hx) (fun a ha => opI_g0_div_integrable_t400 ha) h0 Y z hY hz0 hzD
    refine h.trans ?_
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hopT := opT_g0_le_plFun_g1_t393 (Real.log Y / Real.log z)
    have hg1 := plFun_nonneg_t393 g1Q_t393 cert_g1_anti_t393.2 (Real.log Y / Real.log z)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hopT_nn : 0 ≤ opT_t393 g0_t393 (Real.log Y / Real.log z) := by
      unfold opT_t393
      refine setIntegral_nonneg measurableSet_Ioi (fun w hw => ?_)
      have hw3 : 3 < w := lt_of_le_of_lt (le_max_right _ 3) hw.out
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun v hv' =>
        div_nonneg (g0_nonneg_t400 v) (by linarith [hv'.out, hw3]))) (by linarith)
    nlinarith
  have h2 : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M 2 Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          ((1 + 3 / 10 ^ 5 : ℝ) * plFun_t393 g2Q_t393 (Real.log Y / Real.log z) +
            (7 / 10 ^ 5 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    intro Y z hY hz0 hzD
    have h := cleanSum_step_from_bound_t400 K hK hD1 hPP hg hA hM 1 (by norm_num) (by norm_num)
      (C_F := 1) zero_le_one
      (plFun_nonneg_t393 g1Q_t393 cert_g1_anti_t393.2)
      (plFun_antitone_t393 g1Q_t393 cert_g1_anti_t393.1 cert_g1_anti_t393.2)
      (fun u _ => by rw [one_mul]; exact plFun_mono_vec_t393 g1Q_t393 vQ_t393 g1Q_le_vQ_t400 u)
      (fun x hx => plFun_div_integrable_t393 g1Q_t393 cert_g1_anti_t393.1 cert_g1_anti_t393.2 hx)
      (fun a ha => opI_plFun_div_integrable_t393 g1Q_t393 cert_g1_anti_t393.1 cert_g1_anti_t393.2 ha)
      h1 Y z hY hz0 hzD
    refine h.trans ?_
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hopT := opT_plFun_g1_le_t400 (Real.log Y / Real.log z)
    have hg2 := plFun_nonneg_t393 g2Q_t393 cert_g2_anti_t393.2 (Real.log Y / Real.log z)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hopT_nn : 0 ≤ opT_t393 (plFun_t393 g1Q_t393) (Real.log Y / Real.log z) := by
      unfold opT_t393
      refine setIntegral_nonneg measurableSet_Ioi (fun w hw => ?_)
      have hw3 : 3 < w := lt_of_le_of_lt (le_max_right _ 3) hw.out
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun v hv' =>
        div_nonneg (plFun_nonneg_t393 g1Q_t393 cert_g1_anti_t393.2 v) (by linarith [hv'.out, hw3]))) (by linarith)
    nlinarith
  have h3 : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M 3 Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          ((1 + 4 / 10 ^ 5 : ℝ) * plFun_t393 g3Q_t393 (Real.log Y / Real.log z) +
            (10 / 10 ^ 5 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    intro Y z hY hz0 hzD
    have h := cleanSum_step_from_bound_t400 K hK hD1 hPP hg hA hM 2 (by norm_num) (by norm_num)
      (C_F := 1) zero_le_one
      (plFun_nonneg_t393 g2Q_t393 cert_g2_anti_t393.2)
      (plFun_antitone_t393 g2Q_t393 cert_g2_anti_t393.1 cert_g2_anti_t393.2)
      (fun u _ => by rw [one_mul]; exact plFun_mono_vec_t393 g2Q_t393 vQ_t393 g2Q_le_vQ_t400 u)
      (fun x hx => plFun_div_integrable_t393 g2Q_t393 cert_g2_anti_t393.1 cert_g2_anti_t393.2 hx)
      (fun a ha => opI_plFun_div_integrable_t393 g2Q_t393 cert_g2_anti_t393.1 cert_g2_anti_t393.2 ha)
      h2 Y z hY hz0 hzD
    refine h.trans ?_
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hopT := opT_plFun_g2_le_t400 (Real.log Y / Real.log z)
    have hg3 := plFun_nonneg_t393 g3Q_t393 cert_g3_anti_t393.2 (Real.log Y / Real.log z)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hopT_nn : 0 ≤ opT_t393 (plFun_t393 g2Q_t393) (Real.log Y / Real.log z) := by
      unfold opT_t393
      refine setIntegral_nonneg measurableSet_Ioi (fun w hw => ?_)
      have hw3 : 3 < w := lt_of_le_of_lt (le_max_right _ 3) hw.out
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun v hv' =>
        div_nonneg (plFun_nonneg_t393 g2Q_t393 cert_g2_anti_t393.2 v) (by linarith [hv'.out, hw3]))) (by linarith)
    nlinarith
  have h4 : ∀ Y z : ℝ, 1 < Y → 0 < z → z ≤ Real.sqrt D →
      cleanSum_t393 PP g M 4 Y z ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
          (188 / 10000 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
    intro Y z hY hz0 hzD
    have h := cleanSum_step_from_bound_t400 K hK hD1 hPP hg hA hM 3 (by norm_num) (by norm_num)
      (C_F := 1) zero_le_one
      (plFun_nonneg_t393 g3Q_t393 cert_g3_anti_t393.2)
      (plFun_antitone_t393 g3Q_t393 cert_g3_anti_t393.1 cert_g3_anti_t393.2)
      (fun u _ => by rw [one_mul]; exact plFun_mono_vec_t393 g3Q_t393 vQ_t393 g3Q_le_vQ_t400 u)
      (fun x hx => plFun_div_integrable_t393 g3Q_t393 cert_g3_anti_t393.1 cert_g3_anti_t393.2 hx)
      (fun a ha => opI_plFun_div_integrable_t393 g3Q_t393 cert_g3_anti_t393.1 cert_g3_anti_t393.2 ha)
      h3 Y z hY hz0 hzD
    refine h.trans ?_
    rw [mul_assoc ((∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y))]
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hopT := (opT_plFun_g3_le_t400 (Real.log Y / Real.log z)).trans (plFun_g4_le_vQ_t400 _)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hopT_nn : 0 ≤ opT_t393 (plFun_t393 g3Q_t393) (Real.log Y / Real.log z) := by
      unfold opT_t393
      refine setIntegral_nonneg measurableSet_Ioi (fun w hw => ?_)
      have hw3 : 3 < w := lt_of_le_of_lt (le_max_right _ 3) hw.out
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun v hv' =>
        div_nonneg (plFun_nonneg_t393 g3Q_t393 cert_g3_anti_t393.2 v) (by linarith [hv'.out, hw3]))) (by linarith)
    nlinarith
  -- Induction for 4 + j
  intro j
  induction j with
  | zero =>
    intro Y z hY hz0 hzD
    simpa using h4 Y z hY hz0 hzD
  | succ j ih =>
    intro Y z hY hz0 hzD
    have hrec : ∀ Y' z' : ℝ, 1 < Y' → 0 < z' → z' ≤ Real.sqrt D →
        cleanSum_t393 PP g M (4 + j) Y' z' ≤
          (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y') *
            (0 * plFun_t393 vQ_t393 (Real.log Y' / Real.log z') +
              ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) * plFun_t393 vQ_t393 (Real.log Y' / Real.log z')) := by
      intro Y' z' hY' hz0' hzD'
      have h := ih Y' z' hY' hz0' hzD'
      linarith
    have hstep := cleanSum_step_from_bound_t400 K hK hD1 hPP hg hA hM (4 + j) le_rfl (by positivity)
      (C_F := 1) zero_le_one
      (plFun_nonneg_t393 vQ_t393 cert_v_anti_t393.2)
      (plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2)
      (fun u _ => by rw [one_mul])
      (fun x hx => plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 hx)
      (fun a ha => opI_plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 ha)
      hrec Y z hY hz0 hzD
    have hadd : 4 + (j + 1) = (4 + j) + 1 := by omega
    rw [hadd]
    refine hstep.trans ?_
    rw [mul_assoc ((∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y))]
    have hDY : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) :=
      mul_nonneg hVpos.le (div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le)
    apply mul_le_mul_of_nonneg_left _ hDY
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have hpow_nn : 0 ≤ (188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j := by positivity
    rw [zero_mul, zero_add, pow_succ]
    have hmul : ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) *
        ((1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M))
        ≤ ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) * (541 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hcontr hpow_nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul hv
    linarith

open Classical in
lemma smallRemSum_le_t400 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD4 : 4 ≤ D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M : ℝ} (hM : Real.log 2 ≤ M) (hKM : K / M ≤ 1 / 10 ^ 10) :
    ∀ (s : ℕ) (Y z : ℝ), 1 < Y → Real.exp M ≤ z → z ≤ Real.sqrt D →
      smallRemSum_t400 PP g M s Y z ≤
        smallRemConst_t400 K M * (541 / 1000 : ℝ) ^ s * (∏ p ∈ PP, (1 - g p)) *
          (Real.log D / Real.log Y) * plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
  have hD1 : 1 < D := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hη_nn : 0 ≤ K / M := div_nonneg hK.le hMpos.le
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hCpos : 0 < smallRemConst_t400 K M := smallRemConst_pos_t400 hK hM
  have hcontr : (1 + K / M) ^ 2 * (54 / 100 : ℝ) + 40000 * (K / M) * (1 + K / M) ≤ 541 / 1000 := by
    nlinarith
  intro s
  induction s with
  | zero =>
    intro Y z hY hzM hzD
    simpa using smallRemSum_zero_le_t400 K hK hD4 hPP hg hA hM hY hzM hzD
  | succ s ih =>
    intro Y z hY hzM hzD
    have h1 := smallRemSum_succ_le_t400 (fun p hp => (hPP p hp).1) hg M s hY
    refine h1.trans ?_
    set C := smallRemConst_t400 K M * (541 / 1000 : ℝ) ^ s * (∏ p ∈ PP, (1 - g p))
    have hCnn : 0 ≤ C := by positivity
    have h2 : ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
          g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 * smallRemSum_t400 PP g M s (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ)
        ≤ C * ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
            g p1 *
            ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
                plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p1 hp1
      have hp1P := (Finset.mem_filter.mp hp1).1
      have hp1_lo := (Finset.mem_filter.mp hp1).2.1
      have hp1_hi := lt_of_lt_of_le (Finset.mem_filter.mp hp1).2.2 (min_le_right _ _)
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp1_lo
      rw [← mul_assoc, mul_comm C (g p1), mul_assoc, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hg p1 hp1P).1
      apply Finset.sum_le_sum; intro p2 hp2
      have hp2P := (Finset.mem_filter.mp hp2).1
      have hp2_lo := (Finset.mem_filter.mp hp2).2.1
      have hp2_lt := (Finset.mem_filter.mp hp2).2.2
      have hp2_pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hp2_lo
      have hY' : 1 < Y / ((p1 : ℝ) * (p2 : ℝ)) := by
        rw [one_lt_div (mul_pos hp1_pos hp2_pos)]
        have hlog1 : Real.log (p1 : ℝ) < Real.log Y / 3 := by
          have h := Real.log_lt_log hp1_pos hp1_hi; rwa [Real.log_exp] at h
        have hlog2 : Real.log (p2 : ℝ) < Real.log (p1 : ℝ) := Real.log_lt_log hp2_pos hp2_lt
        have hlogprod : Real.log ((p1 : ℝ) * (p2 : ℝ)) < Real.log Y := by
          rw [Real.log_mul hp1_pos.ne' hp2_pos.ne']; linarith
        calc (p1 : ℝ) * (p2 : ℝ) = Real.exp (Real.log ((p1 : ℝ) * (p2 : ℝ))) := (Real.exp_log (mul_pos hp1_pos hp2_pos)).symm
          _ < Real.exp (Real.log Y) := Real.exp_lt_exp.mpr hlogprod
          _ = Y := Real.exp_log (by linarith)
      have hstep := ih (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ) hY' hp2_lo (hPP p2 hp2P).2.le
      calc g p2 * smallRemSum_t400 PP g M s (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ)
          ≤ g p2 * (C * (Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep (hg p2 hp2P).1
        _ = C * (g p2 * ((Real.log D / Real.log (Y / ((p1 : ℝ) * (p2 : ℝ)))) *
              plFun_t393 vQ_t393 (Real.log (Y / ((p1 : ℝ) * (p2 : ℝ))) / Real.log (p2 : ℝ)))) := by
            ring
    refine h2.trans ?_
    have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos M) hzM
    have h3 := abel_double_step_t400 K hK hD1 hPP hg hA hM hY hz0 hzD (C_F := 1) zero_le_one
      (plFun_nonneg_t393 vQ_t393 cert_v_anti_t393.2)
      (plFun_antitone_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2)
      (fun u _ => by rw [one_mul])
      (fun x hx => plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 hx)
      (fun a ha => opI_plFun_div_integrable_t393 vQ_t393 cert_v_anti_t393.1 cert_v_anti_t393.2 ha)
    refine (mul_le_mul_of_nonneg_left h3 hCnn).trans ?_
    have hDY : 0 ≤ Real.log D / Real.log Y := div_nonneg (Real.log_pos hD1).le (Real.log_pos hY).le
    have hopT := opT_plFun_vQ_le_t400 (Real.log Y / Real.log z)
    have hv := (plFun_vQ_pos_t400 (Real.log Y / Real.log z)).le
    have h4 : (1 + K / M) ^ 2 * opT_t393 (plFun_t393 vQ_t393) (Real.log Y / Real.log z) +
          1 * (40000 * (K / M) * (1 + K / M)) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)
        ≤ (541 / 1000 : ℝ) * plFun_t393 vQ_t393 (Real.log Y / Real.log z) := by
      have hsq : 0 ≤ (1 + K / M) ^ 2 := sq_nonneg _
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hDY) hCnn
    refine h5.trans_eq ?_
    simp only [C, pow_succ]; ring

open Classical in
theorem leaf118TwoF_card_eight_up_inductive_half_t400 (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8) := by
  set M : ℝ := max (Real.log 2) (10 ^ 10 * K)
  have hM : Real.log 2 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hKM : K / M ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hMpos (by positivity)]
    have : 10 ^ 10 * K ≤ M := le_max_right _ _
    linarith
  set C_rem := smallRemConst_t400 K M
  have hCrem_pos : 0 < C_rem := smallRemConst_pos_t400 hK hM
  -- Choose s_min so that C_rem * (541/1000)^s_min / (459/1000) ≤ ε / 8
  have hex_s : ∃ s_min : ℕ, C_rem * (541 / 1000 : ℝ) ^ s_min / (459 / 1000 : ℝ) ≤ ε / 8 := by
    have htend : Filter.Tendsto (fun n : ℕ => C_rem * (541 / 1000 : ℝ) ^ n / (459 / 1000 : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (541 / 1000 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := (h1.const_mul C_rem).div_const (459 / 1000 : ℝ)
      simpa using h2
    have hev := htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
    obtain ⟨s_min, hs⟩ := Filter.eventually_atTop.mp hev
    exact ⟨s_min, (hs s_min le_rfl).le⟩
  obtain ⟨s_min, hs_min⟩ := hex_s
  set N_M : ℕ := Nat.floor (Real.exp M) + 1
  set D0 : ℝ := max (max 4 (Real.exp (2 * M))) (Real.exp (M * (3 : ℝ) ^ (s_min + N_M + 1)) + 1)
  refine ⟨D0, fun D hD PP hPP hg hA => ?_⟩
  have hD4 : 4 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD1 : 1 < D := by linarith
  have hDpos : 0 < D := by linarith
  have hDexp2M : Real.exp (2 * M) ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hexpM_sqrtD : Real.exp M ≤ Real.sqrt D := by
    rw [Real.le_sqrt (Real.exp_pos M).le hDpos.le, ← Real.exp_nat_mul]
    simpa [Nat.cast_ofNat] using hDexp2M
  have hD_big : Real.exp (M * (3 : ℝ) ^ (s_min + N_M + 1)) < D :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hD)
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  -- Split q ∈ PP into q ≥ exp M (clean) and q < exp M (small)
  have hsplit_q : ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
            ∏ p ∈ T, g p
      = (∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < Real.sqrt D),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p) +
        (∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p) := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        by_cases h : Real.exp M ≤ (q : ℝ)
        · exact Or.inl ⟨hq, h, (hPP q hq).2⟩
        · exact Or.inr ⟨hq, not_le.mp h⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · rw [Finset.disjoint_left]
      intro q h1 h2; linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2]
  rw [hsplit_q]
  -- Helper: PP.filter (q < p) = PP.filter (q < p ∧ (p : ℝ) < √D)
  have hfilt_sqrt : ∀ q : ℕ, PP.filter (fun p => q < p) = PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < Real.sqrt D) := by
    intro q; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hqp⟩ => ⟨hp, hqp, (hPP p hp).2⟩, fun ⟨hp, hqp, _⟩ => ⟨hp, hqp⟩⟩
  -- Part 1: Clean part (q ≥ exp M) bounded by ∑_{j ∈ range (PP.card + 1)} cleanSum (4 + j) D √D
  have hclean_part : ∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < Real.sqrt D),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p
      ≤ (∏ p ∈ PP, (1 - g p)) * (42 / 1000 : ℝ) := by
    have hle_sum : ∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < Real.sqrt D),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p
        ≤ ∑ j ∈ Finset.range (PP.card + 1), cleanSum_t393 PP g M (4 + j) D (Real.sqrt D) := by
      unfold cleanSum_t393
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro q hq
      have hqP := (Finset.mem_filter.mp hq).1
      have hVq_nn : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q :=
        mul_nonneg (Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2]))
          (hg q hqP).1
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hVq_nn
      rw [hfilt_sqrt q]
      set Sq := (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < Real.sqrt D)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2))
      have hmaps : ∀ T ∈ Sq, T.card / 2 - 4 ∈ Finset.range (PP.card + 1) := by
        intro T hT
        have hTsub : T ⊆ PP := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hTsub
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum; intro j _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hj := (Finset.mem_filter.mp hT).2
        have hTpow := (Finset.mem_filter.mp hTS).1
        have hTcond := (Finset.mem_filter.mp hTS).2
        refine Finset.mem_filter.mpr ⟨hTpow, hTcond.1.1.1.1, ?_, hTcond.1.1.1.2.2⟩
        rcases hTcond.1.1.1.2.1 with ⟨k, hk⟩
        have h8 := hTcond.2.1
        omega
      · intro T hT _
        have hTpow := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        exact Finset.prod_nonneg (fun p hp => (hg p (Finset.mem_filter.mp (hTpow hp)).1).1)
    refine hle_sum.trans ?_
    have hterm : ∀ j ∈ Finset.range (PP.card + 1),
        cleanSum_t393 PP g M (4 + j) D (Real.sqrt D) ≤
          (∏ p ∈ PP, (1 - g p)) * ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) := by
      intro j _
      have h := cleanSum_ge_four_le_t400 K hK hD1 hPP hg hA hM hKM j D (Real.sqrt D) hD1 (Real.sqrt_pos.mpr hDpos) le_rfl
      have hlogD : Real.log D / Real.log D = 1 := div_self (Real.log_pos hD1).ne'
      have hu2 : Real.log D / Real.log (Real.sqrt D) = 2 := by
        rw [Real.log_sqrt hDpos.le]; field_simp [(Real.log_pos hD1).ne']
      have hv2 : plFun_t393 vQ_t393 2 = 1 := by
        rw [plFun_of_le_three_t393 vQ_t393 (by norm_num)]; norm_num [vQ_t393, mkVecQ_t393]
      rw [hlogD, mul_one, hu2, hv2, mul_one] at h
      exact h
    have hgeom : ∑ j ∈ Finset.range (PP.card + 1), (541 / 1000 : ℝ) ^ j ≤ 1 / (459 / 1000 : ℝ) := by
      rw [geom_sum_eq (by norm_num)]
      have hpow_nn : 0 ≤ (541 / 1000 : ℝ) ^ (PP.card + 1) := by positivity
      linarith
    calc ∑ j ∈ Finset.range (PP.card + 1), cleanSum_t393 PP g M (4 + j) D (Real.sqrt D)
        ≤ ∑ j ∈ Finset.range (PP.card + 1), (∏ p ∈ PP, (1 - g p)) * ((188 / 10000 : ℝ) * (541 / 1000 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = (∏ p ∈ PP, (1 - g p)) * ((188 / 10000 : ℝ) * ∑ j ∈ Finset.range (PP.card + 1), (541 / 1000 : ℝ) ^ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (∏ p ∈ PP, (1 - g p)) * ((188 / 10000 : ℝ) * (1 / (459 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by norm_num)) hVpos.le
      _ ≤ (∏ p ∈ PP, (1 - g p)) * (42 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (by norm_num) hVpos.le
  -- Part 2: Small part (q < exp M) bounded by (ε / 8) * V
  have hsmall_part : ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p
      ≤ (∏ p ∈ PP, (1 - g p)) * (ε / 8) := by
    have hle_sum : ∑ q ∈ PP.filter (fun q : ℕ => (q : ℝ) < Real.exp M),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (((rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
              ∏ p ∈ T, g p
        ≤ ∑ j ∈ Finset.range (PP.card + 1), smallRemSum_t400 PP g M (s_min + j) D (Real.sqrt D) := by
      unfold smallRemSum_t400
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro q hq
      have hqP := (Finset.mem_filter.mp hq).1
      have hqM := (Finset.mem_filter.mp hq).2
      have hVq_nn : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q :=
        mul_nonneg (Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2]))
          (hg q hqP).1
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hVq_nn
      rw [hfilt_sqrt q]
      set Sq := (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < Real.sqrt D)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2))
      -- Every T ∈ Sq has s = (T.filter (exp M ≤ ·)).card / 2 ≥ s_min!
      have hs_ge : ∀ T ∈ Sq, s_min ≤ (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 := by
        intro T hT
        have hTpow := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hTcond := (Finset.mem_filter.mp hT).2
        rcases hTcond.1.1.1.2.1 with ⟨r, hr⟩
        have hcard : T.card = 2 * r := by omega
        have hTpos : ∀ p ∈ T, 0 < p := fun p hp => (hPP p (Finset.mem_filter.mp (hTpow hp)).1).1.pos
        have hqpos : 0 < q := (hPP q hqP).1.pos
        have hDle := rosser_chain_height_t400 r hTpos hqpos hDpos hTcond.1.1.1.1 hcard hTcond.1.1.1.2.2
        have hpow_lt : (q : ℝ) ^ (3 ^ (r + 1)) < Real.exp (M * (3 : ℝ) ^ (r + 1)) := by
          have h1 : (q : ℝ) ^ (3 ^ (r + 1)) < (Real.exp M) ^ (3 ^ (r + 1)) :=
            pow_lt_pow_left₀ hqM (Nat.cast_nonneg q) (by positivity)
          have h2 : (Real.exp M) ^ (3 ^ (r + 1)) = Real.exp (M * (3 : ℝ) ^ (r + 1)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rwa [h2] at h1
        have hr_ge : s_min + N_M < r + 1 := by
          by_contra hle
          push_neg at hle
          have h3le : (3 : ℝ) ^ (r + 1) ≤ (3 : ℝ) ^ (s_min + N_M + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hexp_le : Real.exp (M * (3 : ℝ) ^ (r + 1)) ≤ Real.exp (M * (3 : ℝ) ^ (s_min + N_M + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3le hMpos.le)
          linarith
        -- Number of small elements of T is ≤ N_M
        have hsm_sub : T.filter (fun p : ℕ => (p : ℝ) < Real.exp M) ⊆ Finset.range N_M := by
          intro p hp
          have hpM : (p : ℝ) < Real.exp M := (Finset.mem_filter.mp hp).2
          have hple : p ≤ Nat.floor (Real.exp M) := Nat.le_floor hpM.le
          exact Finset.mem_range.mpr (by omega)
        have hsm_card : (T.filter (fun p : ℕ => (p : ℝ) < Real.exp M)).card ≤ N_M :=
          (Finset.card_le_card hsm_sub).trans (by simp)
        have hcard_split : (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card +
            (T.filter (fun p : ℕ => (p : ℝ) < Real.exp M)).card = T.card := by
          have hdisj : Disjoint (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ)))
              (T.filter (fun p : ℕ => (p : ℝ) < Real.exp M)) := by
            rw [Finset.disjoint_left]
            intro p h1 h2; linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
          · intro hp
            by_cases h : Real.exp M ≤ (p : ℝ)
            · exact Or.inl ⟨hp, h⟩
            · exact Or.inr ⟨hp, not_le.mp h⟩
        omega
      have hmaps : ∀ T ∈ Sq, (T.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ))).card / 2 - s_min ∈ Finset.range (PP.card + 1) := by
        intro T hT
        have hTsub : T ⊆ PP := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans (Finset.filter_subset _ _)
        have hle := (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hTsub)
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum; intro j _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hj := (Finset.mem_filter.mp hT).2
        have hTpow := (Finset.mem_filter.mp hTS).1
        have hTcond := (Finset.mem_filter.mp hTS).2
        have hs := hs_ge T hTS
        refine Finset.mem_filter.mpr ⟨hTpow, hTcond.1.1.1.1, hTcond.1.1.1.2.1, by omega, hTcond.1.1.1.2.2⟩
      · intro T hT _
        have hTpow := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        exact Finset.prod_nonneg (fun p hp => (hg p (Finset.mem_filter.mp (hTpow hp)).1).1)
    refine hle_sum.trans ?_
    have hterm : ∀ j ∈ Finset.range (PP.card + 1),
        smallRemSum_t400 PP g M (s_min + j) D (Real.sqrt D) ≤
          (∏ p ∈ PP, (1 - g p)) * (C_rem * (541 / 1000 : ℝ) ^ s_min * (541 / 1000 : ℝ) ^ j) := by
      intro j _
      have h := smallRemSum_le_t400 K hK hD4 hPP hg hA hM hKM (s_min + j) D (Real.sqrt D)
        hD1 hexpM_sqrtD le_rfl
      have hlogD : Real.log D / Real.log D = 1 := div_self (Real.log_pos hD1).ne'
      have hu2 : Real.log D / Real.log (Real.sqrt D) = 2 := by
        rw [Real.log_sqrt hDpos.le]; field_simp [(Real.log_pos hD1).ne']
      have hv2 : plFun_t393 vQ_t393 2 = 1 := by
        rw [plFun_of_le_three_t393 vQ_t393 (by norm_num)]; norm_num [vQ_t393, mkVecQ_t393]
      rw [hlogD, mul_one, hu2, hv2, mul_one, pow_add] at h
      refine h.trans_eq ?_; ring
    have hgeom : ∑ j ∈ Finset.range (PP.card + 1), (541 / 1000 : ℝ) ^ j ≤ 1 / (459 / 1000 : ℝ) := by
      rw [geom_sum_eq (by norm_num)]
      have hpow_nn : 0 ≤ (541 / 1000 : ℝ) ^ (PP.card + 1) := by positivity
      linarith
    calc ∑ j ∈ Finset.range (PP.card + 1), smallRemSum_t400 PP g M (s_min + j) D (Real.sqrt D)
        ≤ ∑ j ∈ Finset.range (PP.card + 1),
            (∏ p ∈ PP, (1 - g p)) * (C_rem * (541 / 1000 : ℝ) ^ s_min * (541 / 1000 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = (∏ p ∈ PP, (1 - g p)) *
            (C_rem * (541 / 1000 : ℝ) ^ s_min * ∑ j ∈ Finset.range (PP.card + 1), (541 / 1000 : ℝ) ^ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (∏ p ∈ PP, (1 - g p)) * (C_rem * (541 / 1000 : ℝ) ^ s_min * (1 / (459 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by positivity)) hVpos.le
      _ ≤ (∏ p ∈ PP, (1 - g p)) * (ε / 8) := by
          apply mul_le_mul_of_nonneg_left _ hVpos.le
          have heq : C_rem * (541 / 1000 : ℝ) ^ s_min * (1 / (459 / 1000 : ℝ)) =
              C_rem * (541 / 1000 : ℝ) ^ s_min / (459 / 1000 : ℝ) := by ring
          rw [heq]; exact hs_min
  -- Combine clean part and small part using exp_gamma_rhs_lb_t393
  have hgamma := exp_gamma_rhs_lb_t393
  have htot := add_le_add hclean_part hsmall_part
  refine htot.trans ?_
  have h1 : (∏ p ∈ PP, (1 - g p)) * (42 / 1000 : ℝ) + (∏ p ∈ PP, (1 - g p)) * (ε / 8)
      = (∏ p ∈ PP, (1 - g p)) * ((42 / 1000 : ℝ) + ε / 8) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (by linarith) hVpos.le

end
end LeanLab.Cai2002
