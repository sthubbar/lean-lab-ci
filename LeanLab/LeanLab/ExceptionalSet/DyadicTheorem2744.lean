import LeanLab.ExceptionalSet.DyadicPhase744
import LeanLab.ExceptionalSet.Feed1122p2_S133_hj0

/-!
P0082 page 354 Theorem 2 on arbitrary subintervals through N.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/
namespace LeanLab.ExceptionalSet.DyadicTheorem2744

open Real Finset Filter Topology
open LeanLab.ExceptionalSet.U1539 (eC expSumF calE)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539.KaracubaSplit (theorem2_of_elimination leaf_karLemma2_elimination)
open LeanLab.ExceptionalSet.UpJ200.Decomp404e (phaseSum)
open LeanLab.ExceptionalSet.Decomp553a (blockPhase)
open LeanLab.ExceptionalSet.Decomp553b

/-- P0082 page 354 Theorem 2 transfers to any half open subinterval
through N. The frequency bounds use the scale N. -/
theorem interval_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
        ∀ u v : ℕ, v ≤ N → ∀ t : ℝ, F γ N ^ (-c) ≤ |t| → |t| ≤ F γ N ^ C →
          ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc hc1 hC hCγ
  have hγ : 0 < γ := by linarith
  let p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  let c₁ := (c + 1) / 2
  let C₁ := (C + (γ - 1)) / 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  obtain ⟨η, B, hη, hsource⟩ := (theorem2_of_elimination leaf_karLemma2_elimination)
    γ h1 h2 c₁ C₁ hc₁ (by dsimp [c₁]; linarith) hC₁ (by dsimp [C₁]; linarith)
  let D := |B| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBD : B ≤ D := by dsimp [D]; linarith [le_abs_self B]
  let r := max (c / c₁) (C / C₁)
  have hr : 0 < r := (div_pos hc hc₁).trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt
    ((div_lt_one hc₁).mpr (by dsimp [c₁]; linarith))
    ((div_lt_one hC₁).mpr (by dsimp [C₁]; linarith))
  let q₀ := r ^ (1 / γ)
  have hq₀ : 0 < q₀ := Real.rpow_pos_of_pos hr _
  have hq₀1 : q₀ < 1 := Real.rpow_lt_one hr.le hr1 (one_div_pos.mpr hγ)
  have hq₀γ : q₀ ^ γ = r := by
    dsimp [q₀]
    rw [← Real.rpow_mul hr.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hc_scale : c ≤ c₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hc₁).mp (le_max_left _ _)
  have hC_scale : C ≤ C₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hC₁).mp (le_max_right _ _)
  let q := (q₀ + 1) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqGap : 0 < q - q₀ := by dsimp [q]; linarith
  let κ := η * q₀ ^ p / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have htLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htGain : Tendsto (fun N : ℕ => κ * Real.log (N : ℝ) ^ p) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp htLog).const_mul_atTop hκ
  have htCut : Tendsto (fun N : ℕ => (N : ℝ) ^ (q - q₀)) atTop atTop :=
    (tendsto_rpow_atTop hqGap).comp tendsto_natCast_atTop_atTop
  have hbudget (a L : ℝ) (ha : 0 < a) :
      ∀ᶠ N : ℕ in atTop, Real.log L + κ * Real.log (N : ℝ) ^ p ≤ a * Real.log (N : ℝ) := by
    have hlin := (htLog.const_mul_atTop (show 0 < a / 2 by positivity)).eventually_ge_atTop
      (Real.log L)
    have hpow := (((tendsto_rpow_atTop hp1).comp htLog).const_mul_atTop
      (show 0 < a / 2 by positivity)).eventually_ge_atTop κ
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlin, hpow] with N hN hlin hpow
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    change κ ≤ (a / 2) * Real.log (N : ℝ) ^ (1 - p) at hpow
    change Real.log L ≤ (a / 2) * Real.log (N : ℝ) at hlin
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le p)
    rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have hlarge : ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ, u ≤ v → v ≤ N → ∀ t : ℝ,
      F γ N ^ (-c) ≤ |t| → |t| ≤ F γ N ^ C →
        ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤ N * Real.exp (-κ * Real.log N ^ p) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), htCut.eventually_ge_atTop (4 : ℝ),
      htGain.eventually_ge_atTop (Real.log (16 * D)), hbudget (1 - q) 4 (by linarith),
      hbudget q 32 hq] with N hN hcut hgain htail hendpoint
    intro u v huv hv t htlo hthi
    have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN₁
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN₁
    have hLp : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hL.le _
    have hcut' : 4 * (N : ℝ) ^ q₀ ≤ (N : ℝ) ^ q := by
      calc
        _ ≤ (N : ℝ) ^ (q - q₀) * (N : ℝ) ^ q₀ :=
          mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hNpos.le _)
        _ = _ := by rw [← Real.rpow_add hNpos, sub_add_cancel]
    let s := Real.exp (-κ * Real.log (N : ℝ) ^ p)
    have hs : 0 < s := Real.exp_pos _
    have htare : 4 * (N : ℝ) ^ q ≤ N * s := by
      calc
        _ = Real.exp (Real.log 4 + Real.log (N : ℝ) * q) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_def_of_pos hNpos]
        _ ≤ Real.exp (Real.log (N : ℝ) + -κ * Real.log (N : ℝ) ^ p) :=
          Real.exp_le_exp.mpr (by nlinarith only [htail])
        _ = _ := by rw [Real.exp_add, Real.exp_log hNpos]
    have hsmall (m : ℕ) (hmcut : (N : ℝ) ^ q ≤ (m : ℝ)) :
        ‖phaseSum γ m t‖ ≤ (m : ℝ) * (s / 8) := by
      let m₀ := m / 2
      have hmlarge : 4 ≤ m := by
        have hOne : 1 ≤ (N : ℝ) ^ q₀ := Real.one_le_rpow hN₁.le hq₀.le
        exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by
          calc
            _ ≤ 4 * (N : ℝ) ^ q₀ := by linarith
            _ ≤ _ := hcut'.trans hmcut)
      have hm₀ : 1 ≤ m₀ := by dsimp [m₀]; omega
      have hm₀cut : (N : ℝ) ^ q₀ ≤ (m₀ : ℝ) := by
        have hm : (m : ℝ) ≤ 4 * (m₀ : ℝ) := by
          exact_mod_cast (show m ≤ 4 * m₀ by dsimp [m₀]; omega)
        linarith [(hcut'.trans hmcut).trans hm]
      have hm₀double : (N : ℝ) ^ q₀ ≤ 2 * (m₀ : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) m₀, hm₀cut]
      have hpow (x a : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (ha : 0 ≤ a) :
          q₀ ^ a * Real.log (N : ℝ) ^ a ≤ Real.log x ^ a := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos q₀) hx
        rw [Real.log_rpow hNpos] at hlog
        have hlog' : q₀ * Real.log (N : ℝ) ≤ Real.log x := by simpa [mul_comm] using hlog
        rw [← Real.mul_rpow hq₀.le hL.le]
        exact Real.rpow_le_rpow (mul_nonneg hq₀.le hL.le) hlog' ha
      have hscaledLog (x a b : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (hab : a ≤ b * q₀ ^ γ)
          (hb : 0 ≤ b) : Real.log (N : ℝ) ^ γ * a ≤ Real.log x ^ γ * b := by
        calc
          _ ≤ Real.log (N : ℝ) ^ γ * (b * q₀ ^ γ) :=
            mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hL.le _)
          _ = (q₀ ^ γ * Real.log (N : ℝ) ^ γ) * b := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hpow x γ hx hγ.le) hb
      have hlo : F γ (2 * (m₀ : ℝ)) ^ (-c₁) ≤ |t| := by
        refine le_trans ?_ htlo
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        linarith [hscaledLog _ _ _ hm₀double hc_scale hc₁.le]
      have hhi : |t| ≤ F γ m₀ ^ C₁ := by
        refine hthi.trans ?_
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        exact hscaledLog _ _ _ hm₀cut hC_scale hC₁.le
      have hcomp : D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) ≤ s / 16 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
        calc
          _ = Real.exp (-η * Real.log (m₀ : ℝ) ^ p + Real.log (16 * D)) := by
            rw [Real.exp_add, Real.exp_log (by positivity : 0 < 16 * D)]
            ring
          _ ≤ s := by
            apply Real.exp_le_exp.mpr
            have hgrow := mul_le_mul_of_nonneg_left (hpow _ p hm₀cut hp.le) hη.le
            dsimp only [κ] at hgain ⊢
            nlinarith only [hgrow, hgain]
      have htwo : (2 : ℝ) ≤ (m : ℝ) * (s / 16) := by
        have hmargin : (32 : ℝ) ≤ (N : ℝ) ^ q * s := by
          calc
            _ = Real.exp (Real.log 32) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log (N : ℝ) * q + -κ * Real.log (N : ℝ) ^ p) :=
              Real.exp_le_exp.mpr (by nlinarith only [hendpoint])
            _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hNpos]
        have h := mul_le_mul_of_nonneg_right hmcut hs.le
        linarith
      have hm₀m : (m₀ : ℝ) ≤ m := by exact_mod_cast (Nat.div_le_self m 2)
      have hmain : ‖expSumF γ t m₀‖ ≤ (m : ℝ) * (s / 16) := by
        calc
          _ ≤ B * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) :=
            hsource m₀ hm₀ t hlo hhi
          _ ≤ D * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) := by gcongr
          _ = (m₀ : ℝ) * (D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p)) := by ring
          _ ≤ (m₀ : ℝ) * (s / 16) := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hm₀m (by positivity)
      have ht' := UpJ200.PhaseInterval446.phase_interval_norm_le γ t m
      change ‖phaseSum γ m t‖ ≤ ‖expSumF γ t m₀‖ + 2 at ht'
      linarith
    have hm := DyadicPhase744.norm_interval_sum_le_of_dyadic (fun n => eC (t * F γ n))
      ((N : ℝ) ^ q) (s / 8) (by positivity) (by positivity)
      (fun n => by simp [U1539.norm_eC]) huv (fun m _ => hsmall m)
    have hvR : (v : ℝ) ≤ N := by exact_mod_cast hv
    exact le_trans hm (by nlinarith only [htare,
      mul_le_mul_of_nonneg_right hvR (show 0 ≤ s / 8 by positivity)])
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlarge
  let A := Real.exp (κ * Real.log (max N₀ 2 : ℕ) ^ p)
  have hA : 1 ≤ A := by
    apply Real.one_le_exp
    exact mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
  refine ⟨κ, A, hκ, zero_le_one.trans hA, fun N hN u v hv t htlo hthi => ?_⟩
  by_cases huv : u ≤ v
  · by_cases hNbig : N₀ ≤ N
    · exact (hN₀ N hNbig u v huv hv t htlo hthi).trans (by
        have hNexp : 0 ≤ (N : ℝ) * Real.exp (-κ * Real.log N ^ p) := by positivity
        change (N : ℝ) * Real.exp (-κ * Real.log N ^ p) ≤ A * N * Real.exp (-κ * Real.log N ^ p)
        nlinarith only [mul_le_mul_of_nonneg_right hA hNexp])
    · have hcard : ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ n ∈ Finset.Ioc u v, ‖eC (t * F γ n)‖ := norm_sum_le _ _
          _ = ((v - u : ℕ) : ℝ) := by simp [U1539.norm_eC, Nat.card_Ioc]
          _ ≤ _ := by exact_mod_cast (Nat.sub_le v u).trans hv
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hNle : (N : ℝ) ≤ (max N₀ 2 : ℕ) := by exact_mod_cast (show N ≤ max N₀ 2 by omega)
      have hmono : Real.log (N : ℝ) ^ p ≤ Real.log (max N₀ 2 : ℕ) ^ p :=
        Real.rpow_le_rpow (Real.log_natCast_nonneg _) (Real.log_le_log hNpos hNle) hp.le
      have hbudget : 1 ≤ A * Real.exp (-κ * Real.log N ^ p) := by
        dsimp [A]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith [mul_le_mul_of_nonneg_left hmono hκ.le]
      apply hcard.trans
      change (N : ℝ) ≤ A * N * Real.exp (-κ * Real.log N ^ p)
      nlinarith only [mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) N)]
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge huv), Finset.sum_empty, norm_zero]
    positivity

/-- P0082 page 354 Theorem 2, restricted to the upper half of the interval. -/
theorem upper_subblock_theorem2 : type_of% @Decomp553b.leaf_theorem2_subblock_S133hj0 := by
  intro γ h1 h2 c C hc hc1 hC hCγ
  obtain ⟨κ, A, hκ, hA, hbound⟩ := interval_theorem2 γ h1 h2 c C hc hc1 hC hCγ
  exact ⟨κ, A, hκ, hA, fun N hN u v _ hv => hbound N hN u v hv⟩

/-- P0082 page 354 Theorem 2 and page 370 Lemma 10. The upper block
plain phase bound in the frequency range for the even strip. -/
theorem high_block_phase_le : type_of% @Decomp553b.feed1122_high_j0_theorem2_block := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, H⟩ := Feed1122p2S133hj0.reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (upper_subblock_theorem2 γ h1 h2) 2 (by norm_num)
    le_rfl 2 (by norm_num) (fun δ _ N => δ * Real.log N ^ γ) (Feed1122p2S133hj0.W_F γ h1)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 β hlo hhi => ?_⟩
  rw [Feed1122p2S133hj0.upper_block]
  refine hN N hN0 β hlo ?_
  rw [← Feed1122p2S133hj0.F_rpow]
  exact hhi

/-- P0082 pages 359 and 370. The plain shifted phase bounds imply
the even phase bound by Fourier removal of parity. -/
theorem high_block_parity_removal : type_of% @Decomp553b.feed1122_high_j0_parity_removal := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, P⟩ := Feed1122p2S133hj0.parity_core γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (upper_subblock_theorem2 γ h1 h2)
    leaf_parity_detector_S133hj0 0 (Or.inl rfl)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, P2⟩ := P δ hδ hδl
  obtain ⟨N₁, h2E⟩ := Feed1122p2S133hj0.two_E_le_F γ h1 h2 δ hδ
  refine ⟨min κ₀ (δ / 2), lt_min hκ₀ (by linarith), fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, P3⟩ := P2 κ hκ (hκl.trans (min_le_left _ _))
  refine ⟨max N₀ N₁, fun N hN t hyp => ?_⟩
  rw [Feed1122p2S133hj0.blockPhase_shift_norm (indices_high_j0 γ N) (fun n => F γ n) 0 t, indices_high_j0,
    Feed1122p2S133hj0.filter_parity_comm, Feed1122p2S133hj0.upper_block]
  refine P3 N (le_trans (le_max_left _ _) hN) t (fun h hh => ?_)
  have hF := h2E κ hκ (hκl.trans (min_le_right _ _)) N (le_trans (le_max_right _ _) hN)
  have hy := hyp (-h) (by push_cast; rw [abs_neg]; exact hh.trans hF)
  rw [Feed1122p2S133hj0.upper_block] at hy
  have e : ∀ n : ℕ, (t + (((-h : ℤ) : ℝ)) / 2) * F γ n = (t - (h : ℝ) / 2) * F γ n := by
    intro n; push_cast; ring
  simp only [e] at hy
  exact hy

end LeanLab.ExceptionalSet.DyadicTheorem2744
