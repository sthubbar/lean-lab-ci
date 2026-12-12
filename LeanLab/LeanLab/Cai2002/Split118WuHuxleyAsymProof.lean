/-
Proofs of the three term LEAFs of Split118WuHuxleyAsym.lean, the asymptotic step of Huxley 1972,
Invent. Math. 15, page 164, Ingham's argument. ROUTE BURST burst-20261211, session S3, KEEP GOING
on target Cai2002, part p4 of claude/Cai2002-S3-b1211.

* PROVED `wuHuxA_count_term_proved`, `wuHuxA_half_term_proved`, `wuHuxA_region_term_proved`, with
  helper lemmas, of the exact types of `leaf_wuHuxA_count_term`, `leaf_wuHuxA_half_term` and
  `leaf_wuHuxA_region_term`, checked by the `type_of%` twins below.
* PROVED `wuHuxS_asymptotic_proved`: the exact statement of `leaf_wuHuxS_asymptotic`, with no
  sorry on its path.
* `wuHux_zero_sum_proved`: the exact statement of `leaf_wuHux_zero_sum`, CONDITIONAL ON the three
  cited LEAFs `leaf_wuHux_zero_count`, `leaf_wuHux_density`, `leaf_wuHux_zero_free` only.
* `wu_huxley_psi_short_proved`: the exact statement of `leaf_wu_huxley_psi_short`, CONDITIONAL ON
  the four cited LEAFs of Split118WuHuxleyZeros.lean only.

The proofs were written by workflow subagents and checked by the Lean kernel here.
No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuHuxleyAsym

open Filter Real
noncomputable section
namespace LeanLab.Cai2002

/-- Huxley 1972 page 164, the zeros with beta < 1/2: the term X^(-1/2) K0 T log T is at most
(1/3) / log^C X for X large, uniformly in 2 <= T <= X^(5/12 - eta). -/
theorem wuHuxA_count_term_proved :
    ∀ η C K0 : ℝ, 0 < η → 0 < C → 0 < K0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤ 1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K0 hη hC hK0
  have hlo := (isLittleO_log_rpow_rpow_atTop (C + 1) (by norm_num : (0:ℝ) < 1 / 12)).bound
    (show (0:ℝ) < 1 / (3 * K0) by positivity)
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 hlo
  refine ⟨max X1 (Real.exp 1), fun X hX T hT2 hTX => ?_⟩
  have hX1' : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hX1le : 1 ≤ X := le_trans (by have := Real.add_one_le_exp (1:ℝ); linarith) hXe
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  set L := Real.log X with hLdef
  have hLpos : 0 < L := by linarith
  have hb := hX1 X hX1'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
    abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hb
  rw [Real.rpow_add hLpos, Real.rpow_one] at hb
  set P := L ^ C with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos C
  set Y := X ^ (1 / 12 : ℝ) with hY
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  -- 3 K0 P L ≤ Y
  have key : 3 * K0 * (P * L) ≤ Y := by
    have := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 3 * K0 by positivity)
    calc 3 * K0 * (P * L) ≤ 3 * K0 * (1 / (3 * K0) * Y) := this
      _ = Y := by field_simp
  -- T bounds
  have hTpos : 0 < T := by linarith
  have hT512 : T ≤ X ^ (5 / 12 : ℝ) :=
    le_trans hTX (Real.rpow_le_rpow_of_exponent_le hX1le (by linarith))
  have hX512 : X ^ (5 / 12 : ℝ) ≤ X := by
    calc X ^ (5 / 12 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1le (by norm_num)
      _ = X := Real.rpow_one X
  have hlogT : Real.log T ≤ L := Real.log_le_log hTpos (le_trans hT512 hX512)
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hexp : X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 : ℝ) * Y = 1 := by
    rw [hY, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
  have hA : 0 < X ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hXpos _
  have h1 : X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T)
      ≤ X ^ (-(1 / 2 : ℝ)) * (K0 * X ^ (5 / 12 : ℝ) * L) := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply mul_le_mul (mul_le_mul_of_nonneg_left hT512 hK0.le) hlogT hlogT0
    exact mul_nonneg hK0.le (Real.rpow_nonneg hXpos.le _)
  refine le_trans h1 ?_
  rw [show (1:ℝ) / 3 * (1 / P) = (1 / 3) / P by ring, le_div_iff₀ hPpos]
  have hM : 0 ≤ X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 : ℝ) := by positivity
  calc X ^ (-(1 / 2 : ℝ)) * (K0 * X ^ (5 / 12 : ℝ) * L) * P
      = (X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 : ℝ)) * (K0 * (P * L)) := by ring
    _ ≤ (X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 : ℝ)) * (Y / 3) := by
        apply mul_le_mul_of_nonneg_left _ hM; linarith
    _ = (X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 : ℝ) * Y) / 3 := by ring
    _ = 1 / 3 := by rw [hexp]

/-- Huxley 1972 page 164, the density term at sigma = 1/2: X^(-1/2) K2 T^(6/5) log^B T is at most
(1/3) / log^C X for X large, uniformly in 2 <= T <= X^(5/12 - eta). -/
theorem wuHuxA_half_term_proved :
    ∀ η C K2 B : ℝ, 0 < η → 0 < C → 0 < K2 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B hη hC hK2
  obtain ⟨η', hη'pos, hη'le, hη'le2⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ 1/12 :=
    ⟨min η (1/12), lt_min hη (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he, hepos⟩ : ∃ e : ℝ, e = 6 * η' / 5 ∧ 0 < e := ⟨_, rfl, by positivity⟩
  obtain ⟨L2, hL2, hL2pos⟩ : ∃ L2 : ℝ, L2 = Real.log 2 ^ B ∧ 0 < L2 :=
    ⟨_, rfl, Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _⟩
  have h1 := (isLittleO_log_rpow_rpow_atTop (|B| + C) hepos).bound
    (c := 1 / (6 * K2)) (by positivity)
  have h2 := (isLittleO_log_rpow_rpow_atTop C hepos).bound
    (c := 1 / (6 * K2 * L2)) (by positivity)
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max X1 3, fun X hX T hT2 hTX => ?_⟩
  have hX1le : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨hA, hB'⟩ := hX1 X hX1le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlogX _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _)] at hA hB'
  have hTpos : 0 < T := by linarith
  have hT' : T ≤ X ^ (5/12 - η') :=
    le_trans hTX (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hTX' : T ≤ X := le_trans hT' (by
    calc X ^ (5/12 - η') ≤ X ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X)
  have hexp : (12 / 5 * (1 - 1 / 2 : ℝ)) = 6/5 := by norm_num
  rw [hexp]
  have hT65 : T ^ (6/5:ℝ) ≤ X ^ (1/2 - e) := by
    calc T ^ (6/5:ℝ) ≤ (X ^ (5/12 - η')) ^ (6/5:ℝ) := Real.rpow_le_rpow hTpos.le hT' (by norm_num)
      _ = X ^ (1/2 - e) := by rw [← Real.rpow_mul hXpos.le]; congr 1; rw [he]; ring
  have hlogT2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTX : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTX'
  have hLB : Real.log T ^ B ≤ L2 + Real.log X ^ |B| := by
    rcases le_or_gt 0 B with hB0 | hB0
    · have : Real.log T ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow (by linarith) hlogTX hB0
      rw [abs_of_nonneg hB0]; linarith
    · have : Real.log T ^ B ≤ L2 := hL2 ▸ Real.rpow_le_rpow_of_nonpos hlog2pos hlogT2 hB0.le
      have : 0 ≤ Real.log X ^ |B| := (Real.rpow_pos_of_pos hlogX _).le
      linarith
  have hLTnn : 0 ≤ Real.log T ^ B := (Real.rpow_pos_of_pos (by linarith) _).le
  have hXe : 0 < X ^ e := Real.rpow_pos_of_pos hXpos _
  have hXC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hlogX _
  have hkey : 3 * K2 * (L2 + Real.log X ^ |B|) * Real.log X ^ C ≤ X ^ e := by
    have hadd : Real.log X ^ (|B| + C) = Real.log X ^ |B| * Real.log X ^ C :=
      Real.rpow_add hlogX _ _
    rw [hadd] at hA
    have e1 : 3 * K2 * (Real.log X ^ |B| * Real.log X ^ C) ≤ X ^ e / 2 := by
      have := mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ 3 * K2)
      calc _ ≤ 3 * K2 * (1 / (6 * K2) * X ^ e) := this
        _ = X ^ e / 2 := by field_simp; ring
    have e2 : 3 * K2 * (L2 * Real.log X ^ C) ≤ X ^ e / 2 := by
      have := mul_le_mul_of_nonneg_left hB' (by positivity : (0:ℝ) ≤ 3 * K2 * L2)
      calc 3 * K2 * (L2 * Real.log X ^ C) = 3 * K2 * L2 * Real.log X ^ C := by ring
        _ ≤ 3 * K2 * L2 * (1 / (6 * K2 * L2) * X ^ e) := this
        _ = X ^ e / 2 := by field_simp; ring
    nlinarith
  have hsplit : X ^ (-(1/2:ℝ)) * X ^ (1/2 - e) = (X ^ e)⁻¹ := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_neg hXpos.le]; congr 1; ring
  calc X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (6/5:ℝ) * Real.log T ^ B)
      ≤ X ^ (-(1 / 2 : ℝ)) * (K2 * X ^ (1/2 - e) * (L2 + Real.log X ^ |B|)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hXpos _).le
        apply mul_le_mul (mul_le_mul_of_nonneg_left hT65 hK2.le) hLB hLTnn
        exact mul_nonneg hK2.le (Real.rpow_pos_of_pos hXpos _).le
    _ = K2 * (L2 + Real.log X ^ |B|) * (X ^ e)⁻¹ := by rw [← hsplit]; ring
    _ ≤ 1 / 3 * (1 / Real.log X ^ C) := by
        rw [show 1 / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) by field_simp]
        rw [← div_eq_mul_inv, div_le_div_iff₀ hXe (by positivity)]
        nlinarith

/-- Eventually `log (log (2X)) ≤ log (2X) ^ (1/2)`. -/
lemma wuHuxA_ev_loglog :
    ∀ᶠ X : ℝ in atTop, Real.log (Real.log (2 * X)) ≤ Real.log (2 * X) ^ ((1 : ℝ) / 2) := by
  have hT : Tendsto (fun X : ℝ => Real.log (2 * X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hb := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((1 : ℝ) / 2) := by
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact le_trans (le_abs_self _) hx
  exact hT.eventually h2

/-- Eventually `(log X)^p * exp (-(b * (log X)^(1/6))) ≤ 1/M`. -/
lemma wuHuxA_ev_decay (p b M : ℝ) (hb : 0 < b) (hM : 0 < M) :
    ∀ᶠ X : ℝ in atTop,
      Real.log X ^ p * Real.exp (-(b * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 / M := by
  have hv : Tendsto (fun X : ℝ => Real.log X ^ ((1 : ℝ) / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp Real.tendsto_log_atTop
  have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 * p) b hb).comp hv
  have hev := hg.eventually (gt_mem_nhds (one_div_pos.mpr hM))
  filter_upwards [hev, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ))]
    with X hX hl
  simp only [Function.comp] at hX
  rw [← Real.rpow_mul hl] at hX
  have : (1 : ℝ) / 6 * (6 * p) = p := by ring
  rw [this, neg_mul] at hX
  exact hX.le

/-- Lower bound for the zero-free-region width. -/
lemma wuHuxA_delta_lb (c X T : ℝ) (hc : 0 < c) (hX : 3 ≤ X) (hT2 : 2 ≤ T) (hTX : T ≤ X) :
    c / (Real.log (2 * X) ^ ((2 : ℝ) / 3) * Real.log (Real.log (2 * X)) ^ ((1 : ℝ) / 3)) ≤
      c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) := by
  have hlt1 : 1 < Real.log (T + 3) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hle : Real.log (T + 3) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hll0 : 0 < Real.log (Real.log (T + 3)) := Real.log_pos hlt1
  have hlle : Real.log (Real.log (T + 3)) ≤ Real.log (Real.log (2 * X)) :=
    Real.log_le_log (by linarith) hle
  apply div_le_div_of_nonneg_left hc.le
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hll0 _)
  · exact mul_le_mul (Real.rpow_le_rpow (by linarith) hle (by norm_num))
      (Real.rpow_le_rpow hll0.le hlle (by norm_num)) (Real.rpow_nonneg hll0.le _)
      (Real.rpow_nonneg (by linarith) _)

/-- Power bound for `log T ^ B`. -/
lemma wuHuxA_logT_pow (B T u : ℝ) (hT : 2 ≤ T) (hu : 1 ≤ u) (hTu : Real.log T ≤ u) :
    Real.log T ^ B ≤ (Real.log 2 ^ B + 1) * u ^ |B| := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have ha : 0 < Real.log 2 ^ B := Real.rpow_pos_of_pos hl2 _
  have hu1 : 1 ≤ u ^ |B| := Real.one_le_rpow hu (abs_nonneg _)
  rcases le_total 0 B with hB | hB
  · have h1 : Real.log T ^ B ≤ u ^ B := Real.rpow_le_rpow (by linarith) hTu hB
    rw [abs_of_nonneg hB] at hu1 ⊢
    nlinarith
  · have h1 : Real.log T ^ B ≤ Real.log 2 ^ B := Real.rpow_le_rpow_of_nonpos hl2 hlT hB
    nlinarith

/-- Huxley 1972 page 164, the integral term, where the Vinogradov Korobov width enters: it is at
most (1/3) / log^C X for X large, uniformly in 2 <= T <= X^(5/12 - eta). -/
theorem wuHuxA_region_term_proved :
    ∀ η C K2 B c : ℝ, 0 < η → 0 < C → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
          (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B c hη hC hK2 hc
  set a : ℝ := Real.log 2 ^ B + 1 with ha_def
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by
    have := Real.rpow_pos_of_pos hl2 B
    linarith
  set b : ℝ := 6 / 5 * η * c with hb_def
  have hb : 0 < b := by positivity
  set p : ℝ := 1 + |B| + C with hp_def
  set M : ℝ := 3 * K2 * a with hM_def
  have hM : 0 < M := by positivity
  have hev : ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ 1 ≤ Real.log X ∧
      Real.log (Real.log (2 * X)) ≤ Real.log (2 * X) ^ ((1 : ℝ) / 2) ∧
      Real.log X ^ p * Real.exp (-(b * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 / M := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      wuHuxA_ev_loglog, wuHuxA_ev_decay p b M hb hM] with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hev
  refine ⟨X0, fun X hXX0 T hT2 hTX => ?_⟩
  obtain ⟨hX3, hu1, hll, hdec⟩ := hX0 X hXX0
  set u := Real.log X with hu_def
  have hX0' : 0 < X := by linarith
  have hu0 : 0 < u := by linarith
  -- T ≤ X
  have hTX' : T ≤ X := by
    refine le_trans hTX ?_
    calc X ^ (5 / 12 - η) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hlogT : Real.log T ≤ u := Real.log_le_log (by linarith) hTX'
  -- L
  set L := Real.log (2 * X) with hL_def
  have hLeq : L = Real.log 2 + u := by
    rw [hL_def, Real.log_mul (by norm_num) hX0'.ne']
  have hl2lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hL2u : L ≤ 2 * u := by linarith
  have huL : u ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- δ lower bound
  set δ := c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) with hδ_def
  have hδ1 := wuHuxA_delta_lb c X T hc hX3 hT2 hTX'
  set A := L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 6) with hA_def
  have hA0 : 0 < A := by positivity
  have hLA : L = A * L ^ ((1 : ℝ) / 6) := by
    rw [hA_def, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have hll0 : 0 < Real.log L := Real.log_pos (by linarith)
  have hDA : L ^ ((2 : ℝ) / 3) * Real.log L ^ ((1 : ℝ) / 3) ≤ A := by
    rw [hA_def]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.log L ^ ((1 : ℝ) / 3) ≤ (L ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hll0.le hll (by norm_num)
      _ = L ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_mul hL0.le]; norm_num
  have hD0 : 0 < L ^ ((2 : ℝ) / 3) * Real.log L ^ ((1 : ℝ) / 3) := by positivity
  have hδA : c / A ≤ δ :=
    le_trans (div_le_div_of_nonneg_left hc.le hD0 hDA) hδ1
  have hδ0 : 0 < c / A := by positivity
  have hLq : u ^ ((1 : ℝ) / 6) ≤ L ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hu0.le huL (by norm_num)
  have hδu : c / 2 * u ^ ((1 : ℝ) / 6) ≤ δ * u := by
    have h1 : c / 2 * L ^ ((1 : ℝ) / 6) = c / A * (L / 2) := by
      conv_rhs => rw [hLA]
      field_simp
    have h2 : c / A * (L / 2) ≤ δ * u :=
      mul_le_mul hδA (by linarith) (by positivity) (by linarith)
    have h3 : c / 2 * u ^ ((1 : ℝ) / 6) ≤ c / 2 * L ^ ((1 : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left hLq (by positivity)
    linarith
  -- exponential bound
  have hexp : X ^ (-(12 / 5 * η * δ)) ≤ Real.exp (-(b * u ^ ((1 : ℝ) / 6))) := by
    rw [Real.rpow_def_of_pos hX0']
    apply Real.exp_le_exp.mpr
    have : b * u ^ ((1 : ℝ) / 6) = 12 / 5 * η * (c / 2 * u ^ ((1 : ℝ) / 6)) := by
      rw [hb_def]; ring
    rw [this]
    have h := mul_le_mul_of_nonneg_left hδu (by positivity : (0 : ℝ) ≤ 12 / 5 * η)
    nlinarith
  have hBT := wuHuxA_logT_pow B T u hT2 hu1 hlogT
  -- combine
  have hE0 : 0 ≤ Real.exp (-(b * u ^ ((1 : ℝ) / 6))) := (Real.exp_pos _).le
  have hX0p : 0 ≤ X ^ (-(12 / 5 * η * δ)) := Real.rpow_nonneg hX0'.le _
  have huB : 0 < u ^ |B| := Real.rpow_pos_of_pos hu0 _
  have huC : 0 < u ^ C := Real.rpow_pos_of_pos hu0 _
  have hpow : u ^ p = u * u ^ |B| * u ^ C := by
    rw [hp_def, Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one]
  have step1 : u * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * δ))) ≤
      u * (K2 * (a * u ^ |B|) * Real.exp (-(b * u ^ ((1 : ℝ) / 6)))) := by
    apply mul_le_mul_of_nonneg_left _ hu0.le
    apply mul_le_mul _ hexp hX0p (by positivity)
    exact mul_le_mul_of_nonneg_left hBT hK2.le
  have step2 : u * (K2 * (a * u ^ |B|) * Real.exp (-(b * u ^ ((1 : ℝ) / 6)))) =
      K2 * a * (u ^ p * Real.exp (-(b * u ^ ((1 : ℝ) / 6)))) / u ^ C := by
    rw [hpow]; field_simp
  have step3 : K2 * a * (u ^ p * Real.exp (-(b * u ^ ((1 : ℝ) / 6)))) / u ^ C ≤
      K2 * a * (1 / M) / u ^ C := by
    apply div_le_div_of_nonneg_right _ huC.le
    exact mul_le_mul_of_nonneg_left hdec (by positivity)
  have step4 : K2 * a * (1 / M) / u ^ C = 1 / 3 * (1 / u ^ C) := by
    rw [hM_def]; field_simp
  calc u * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * δ)))
      ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = _ := step4

/-- `leaf_wuHuxA_count_term`, exact type. -/
theorem wuHuxA_count_term_leaf_proved : type_of% @leaf_wuHuxA_count_term :=
  wuHuxA_count_term_proved

/-- `leaf_wuHuxA_half_term`, exact type. -/
theorem wuHuxA_half_term_leaf_proved : type_of% @leaf_wuHuxA_half_term :=
  wuHuxA_half_term_proved

/-- `leaf_wuHuxA_region_term`, exact type. -/
theorem wuHuxA_region_term_leaf_proved : type_of% @leaf_wuHuxA_region_term :=
  wuHuxA_region_term_proved

/-- The exact statement of `leaf_wuHuxS_asymptotic`, from the three proved terms. -/
theorem wuHuxS_asymptotic_proved : type_of% leaf_wuHuxS_asymptotic := by
  intro η C K0 K2 B c hη hC hK0 hK2 hc
  obtain ⟨X1, H1⟩ := wuHuxA_count_term_proved η C K0 hη hC hK0
  obtain ⟨X2, H2⟩ := wuHuxA_half_term_proved η C K2 B hη hC hK2
  obtain ⟨X3, H3⟩ := wuHuxA_region_term_proved η C K2 B c hη hC hK2 hc
  refine ⟨max (max X1 X2) X3, fun X hX T hT hTX => ?_⟩
  have e1 := H1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e2 := H2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e3 := H3 X ((le_max_right _ _).trans hX) T hT hTX
  linarith

/-- The exact statement of `leaf_wuHux_zero_sum`, Ingham's partial summation, CONDITIONAL ON the
cited LEAFs `leaf_wuHux_zero_count`, `leaf_wuHux_density` and `leaf_wuHux_zero_free` only. -/
theorem wuHux_zero_sum_proved : type_of% leaf_wuHux_zero_sum := by
  intro η C hη hC
  obtain ⟨K0, hK0, ZC⟩ := leaf_wuHux_zero_count
  obtain ⟨K2, B, hK2, DEN⟩ := leaf_wuHux_density
  obtain ⟨c, hc, ZF⟩ := leaf_wuHux_zero_free
  obtain ⟨X0, E⟩ := wuHuxS_asymptotic_proved η C K0 K2 B c hη hC hK0 hK2 hc
  refine ⟨1, one_pos, max X0 2, fun X hX T hT hTX => ?_⟩
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hlx : 0 < Real.log X := Real.log_pos hX1
  have h3 : (1 : ℝ) < Real.log (T + 3) := by
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) (by linarith))
  have hll : 0 < Real.log (Real.log (T + 3)) := Real.log_pos h3
  have hδ : 0 < c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) := by positivity
  have hXh : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlow := (wuHuxS_low_le X T hX1.le).trans (mul_le_mul_of_nonneg_left (ZC T hT) hXh)
  have hhalf := mul_le_mul_of_nonneg_left (DEN T (1 / 2) hT le_rfl (by norm_num)) hXh
  have hint := wuHuxS_integral
    (fun σ => ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) X T η K2 B _ hX1 hT hTX hη hK2.le hδ
    (fun σ h1 h2 => DEN T σ hT h1 h2) (fun σ hσ => wuHuxS_cutoff c hc ZF T σ hσ)
  beta_reduce at hint
  have hint' := mul_le_mul_of_nonneg_left hint hlx.le
  have hE := E X hX0 T hT hTX
  rw [← Finset.sum_filter_add_sum_filter_not (wuHux_zeros_finite T).toFinset
    (fun ρ => 1 / 2 ≤ ρ.re), wuHuxS_layer X T (by linarith)]
  linarith

/-- The exact statement of `leaf_wu_huxley_psi_short`, the short interval prime number theorem
with a log power saving used by Wu 1993 display 3.3 and Cai 2002 display 4.13, by the assembly of
`wu_huxley_psi_short_of_zeros` with `wuHux_zero_sum_proved` in place of the zero sum LEAF.
CONDITIONAL ON the cited LEAFs `leaf_wuHux_explicit_formula`, `leaf_wuHux_zero_count`,
`leaf_wuHux_density` and `leaf_wuHux_zero_free` only. -/
theorem wu_huxley_psi_short_proved : type_of% leaf_wu_huxley_psi_short := by
  intro η C hη hC
  obtain ⟨K1, hK1, EF⟩ := leaf_wuHux_explicit_formula
  set η' := min η (1 / 6) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'6 : η' ≤ 1 / 6 := min_le_right _ _
  obtain ⟨K5, hK5, X5, ZS⟩ := wuHux_zero_sum_proved (η' / 2) C (by positivity) hC
  have hlo := (isLittleO_log_rpow_rpow_atTop (C + 2) (show (0 : ℝ) < η' / 2 by positivity)).bound
    (show (0 : ℝ) < 1 / (12 * K1) by positivity)
  have hT2 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (5 / 12 - η' / 2) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 5 / 12 - η' / 2 by linarith)).eventually_ge_atTop 2
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    ((hlo.and hT2).and ((eventually_ge_atTop (3 : ℝ)).and (eventually_ge_atTop X5)))
  refine ⟨K5 + 1, by positivity, x0, fun X hX H hH1 hH2 => ?_⟩
  obtain ⟨⟨hbig, hT2X⟩, hX3, hX5⟩ := hx0 X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXe : 0 < X ^ (η' / 2) := Real.rpow_pos_of_pos hX0 _
  have hlx : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < Real.log X := by linarith
  have hbig' : 12 * K1 * Real.log X ^ (C + 2) ≤ X ^ (η' / 2) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0.le _), Real.norm_of_nonneg hXe.le] at hbig
    have := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 12 * K1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  set T := X ^ (5 / 12 - η' / 2) with hTdef
  have hT0 : 0 < T := by linarith
  have hTX : T ≤ X := by
    calc T ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hH0 : 0 ≤ H := le_trans (Real.rpow_nonneg hX0.le _) hH1
  -- X / T is at most H X^(-eta'/2)
  have hXT : X / T ≤ H / X ^ (η' / 2) := by
    have e1 : X ^ ((7 / 12 + η') - η' / 2) = X / T := by
      rw [show (7 / 12 + η') - η' / 2 = 1 - (5 / 12 - η' / 2) by ring, Real.rpow_sub hX0,
        Real.rpow_one]
    rw [Real.rpow_sub hX0] at e1
    rw [← e1]
    have hHle : X ^ (7 / 12 + η') ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hH1
    exact div_le_div_of_nonneg_right hHle hXe.le
  set L := Real.log X with hLdef
  have hLC : 0 < L ^ C := Real.rpow_pos_of_pos hlx0 C
  have hL2 : L ^ (C + 2) = L ^ C * L ^ 2 := by
    rw [Real.rpow_add hlx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- the two error terms
  have herr : 9 * K1 * X * L ^ 2 / T ≤ H / L ^ C := by
    have hk : 9 * K1 * L ^ 2 * L ^ C ≤ X ^ (η' / 2) := by
      have : 9 * K1 * L ^ 2 * L ^ C = 9 * K1 * L ^ (C + 2) := by rw [hL2]; ring
      rw [this]
      have : 0 ≤ K1 * L ^ (C + 2) := by positivity
      linarith
    calc 9 * K1 * X * L ^ 2 / T = 9 * K1 * L ^ 2 * (X / T) := by ring
      _ ≤ 9 * K1 * L ^ 2 * (H / X ^ (η' / 2)) :=
          mul_le_mul_of_nonneg_left hXT (by positivity)
      _ ≤ H / L ^ C := by
          rw [mul_div_assoc', div_le_div_iff₀ hXe hLC]
          have := mul_le_mul_of_nonneg_left hk hH0
          nlinarith
  have hlXH0 : 0 ≤ Real.log (X + H) := Real.log_nonneg (by linarith)
  have hlXH : Real.log (X + H) ≤ 2 * L := by
    have := Real.log_le_log (by linarith) (show X + H ≤ 2 * X by linarith)
    rw [Real.log_mul (by norm_num) hX0.ne'] at this
    linarith [Real.log_two_lt_d9]
  have E1 := EF (X + H) T (by linarith) hT2X (by linarith)
  have E0 := EF X T (by linarith) hT2X hTX
  have hZ := ZS X hX5 T hT2X le_rfl
  have hE1 : K1 * (X + H) * Real.log (X + H) ^ 2 / T ≤ 8 * K1 * X * L ^ 2 / T := by
    apply div_le_div_of_nonneg_right _ hT0.le
    have h1 : Real.log (X + H) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlXH0 hlXH 2
    have h2 : K1 * (X + H) ≤ K1 * (2 * X) := mul_le_mul_of_nonneg_left (by linarith) hK1.le
    calc K1 * (X + H) * Real.log (X + H) ^ 2 ≤ K1 * (2 * X) * (2 * L) ^ 2 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 8 * K1 * X * L ^ 2 := by ring
  -- the zero terms
  set S1 := ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
    (analyticOrderNatAt riemannZeta ρ : ℂ) * ((X + H : ℝ) : ℂ) ^ ρ / ρ with hS1
  set S0 := ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
    (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ with hS0
  have hS : ‖S1 - S0‖ ≤ H * (K5 / L ^ C) := by
    rw [hS1, hS0, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ hH0)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨-, h0, h1, -⟩ := (Set.Finite.mem_toFinset _).1 hρ
    rw [show (analyticOrderNatAt riemannZeta ρ : ℂ) * ((X + H : ℝ) : ℂ) ^ ρ / ρ -
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ =
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ)
        by ring, norm_mul, Complex.norm_natCast]
    calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ‖
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (H * X ^ (ρ.re - 1)) :=
          mul_le_mul_of_nonneg_left (wuHux_cpow_diff X H ρ hX0 hH0 h0 h1)
            (Nat.cast_nonneg _)
      _ = H * ((analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1)) := by ring
  have hid : ((Chebyshev.psi (X + H) - Chebyshev.psi X - H : ℝ) : ℂ) =
      ((Chebyshev.psi (X + H) : ℂ) - ((X + H : ℝ) : ℂ) + S1) -
        ((Chebyshev.psi X : ℂ) - (X : ℂ) + S0) - (S1 - S0) := by
    push_cast; ring
  have hn : |Chebyshev.psi (X + H) - Chebyshev.psi X - H| =
      ‖((Chebyshev.psi (X + H) - Chebyshev.psi X - H : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hid]
  calc _ ≤ ‖(Chebyshev.psi (X + H) : ℂ) - ((X + H : ℝ) : ℂ) + S1‖ +
        ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + S0‖ + ‖S1 - S0‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 8 * K1 * X * L ^ 2 / T + K1 * X * L ^ 2 / T + H * (K5 / L ^ C) :=
        add_le_add (add_le_add (E1.trans hE1) E0) hS
    _ = 9 * K1 * X * L ^ 2 / T + H * (K5 / L ^ C) := by ring
    _ ≤ H / L ^ C + H * (K5 / L ^ C) := by linarith
    _ = (K5 + 1) * H / L ^ C := by ring

#print axioms wuHuxA_count_term_proved
#print axioms wuHuxA_half_term_proved
#print axioms wuHuxA_region_term_proved
#print axioms wuHuxS_asymptotic_proved
#print axioms wuHux_zero_sum_proved
#print axioms wu_huxley_psi_short_proved

end LeanLab.Cai2002
