import LeanLab.ExceptionalSet.UpJ200.Decomp539a
import LeanLab.ExceptionalSet.Lemma9EndToEnd1129

/-!
P0082 page 368 display 36 and Lemma 9, and page 369 after display 39.
Bounds on full parity filtered dyadic blocks give bounds on any subinterval.
Decompose each prefix down to a growing cutoff and bound the rest by its length.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/
namespace LeanLab.ExceptionalSet.DyadicPhase744

open Real Finset Set Filter Topology
open LeanLab.ExceptionalSet.U1539 (nu calE eC)
open LeanLab.ExceptionalSet.U1539.KaracubaSplit (lemma9_of_elimination lemma10_of_elimination
  leaf_karLemma2_elimination)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a (oddDomain strips mem_stripIndices parityPhase
  parity_gap_of_inputs phase_window_parameters)

/-- Bounds on dyadic blocks of a sequence of norm at most one give an
interval bound. Below the cutoff, bound a prefix by its length. -/
theorem norm_interval_sum_le_of_dyadic (f : ℕ → ℂ) (R s : ℝ) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hf : ∀ n, ‖f n‖ ≤ 1) {u N : ℕ} (hu : u ≤ N)
    (hdyadic : ∀ m : ℕ, m ≤ N → R ≤ (m : ℝ) →
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ m * s) :
    ‖∑ n ∈ Ioc u N, f n‖ ≤ 4 * N * s + 2 * R := by
  have hprefix : ∀ m : ℕ, m ≤ N → ‖∑ n ∈ Ioc 0 m, f n‖ ≤ 2 * m * s + R := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm0 : m = 0
      · simpa [hm0] using hR
      by_cases hlarge : R ≤ (m : ℝ)
      · have hhalf : m / 2 ≤ m := Nat.div_le_self _ _
        have hhalfLt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
        have hhalfR : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by
          exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
        rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (m / 2)) hhalf]
        calc
          _ ≤ ‖∑ n ∈ Ioc 0 (m / 2), f n‖ + ‖∑ n ∈ Ioc (m / 2) m, f n‖ :=
            norm_add_le _ _
          _ ≤ (2 * (m / 2 : ℕ) * s + R) + m * s :=
            add_le_add (ih _ hhalfLt (hhalf.trans hm)) (hdyadic m hm hlarge)
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hhalfR hs]
      · calc
          _ ≤ ∑ n ∈ Ioc 0 m, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Ioc 0 m, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
          _ = (m : ℝ) := by simp [Nat.card_Ioc]
          _ ≤ _ := by
            have hprod : 0 ≤ 2 * (m : ℝ) * s := by positivity
            linarith
  have hsplit :
      (∑ n ∈ Ioc 0 u, f n) + (∑ n ∈ Ioc u N, f n) = ∑ n ∈ Ioc 0 N, f n :=
    Finset.sum_Ioc_consecutive f (Nat.zero_le _) hu
  have hsub : (∑ n ∈ Ioc u N, f n) = (∑ n ∈ Ioc 0 N, f n) - (∑ n ∈ Ioc 0 u, f n) := by
    rw [← hsplit]
    abel
  rw [hsub]
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 N, f n‖ + ‖∑ n ∈ Ioc 0 u, f n‖ := norm_sub_le _ _
    _ ≤ (2 * N * s + R) + (2 * u * s + R) := add_le_add (hprefix N le_rfl) (hprefix u hu)
    _ ≤ _ := by
      have huR : (u : ℝ) ≤ N := by exact_mod_cast hu
      linarith [mul_le_mul_of_nonneg_right huR hs]

/-- P0082 page 368 display 36 and Lemma 9 and page 369 after display 39.
The bound holds on a subinterval after subtraction of two dyadic prefixes. -/
theorem parity_interval_phase_le (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u v : ℕ, u ≤ v → v ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ t : ℝ, |t| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) →
            (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
              F γ N ^ (δ - 1) < |t - (h : ℝ) / 2|) →
            ‖∑ n ∈ (Finset.Ioc u v).filter (fun n => Even (nu γ n + j)),
              eC (t * (F γ n - j))‖ ≤
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  have hγ : 0 < γ := by linarith
  let p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  obtain ⟨δ₉, hδ₉, hgap⟩ := parity_gap_of_inputs
    (lemma9_of_elimination leaf_karLemma2_elimination)
    (lemma10_of_elimination leaf_karLemma2_elimination) γ h1 h2
  refine ⟨min δ₉ 1, lt_min hδ₉ one_pos, ?_⟩
  intro δ hδ hδcap
  have hδ1 : δ < 1 := hδcap.trans_le (min_le_right _ _)
  -- Use a narrower source parameter so the strips fit at smaller endpoints.
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by dsimp [η]; linarith
  have hηcap : η < δ₉ := (hηδ.trans hδcap).trans_le (min_le_left _ _)
  obtain ⟨k₉, hk₉, hgap⟩ := hgap η hη hηcap
  obtain ⟨M₉, hdyadic⟩ := hgap k₉ hk₉ le_rfl
  let q : ℝ := ((1 - δ) / (1 - η)) ^ (1 / γ)
  have hden : 0 < 1 - η := by linarith
  have hfrac : 0 < (1 - δ) / (1 - η) := div_pos (by linarith) hden
  have hq : 0 < q := Real.rpow_pos_of_pos hfrac _
  have hq1 : q < 1 :=
    Real.rpow_lt_one hfrac.le ((div_lt_one hden).mpr (by linarith))
      (one_div_pos.mpr hγ)
  have hqγ : (1 - η) * q ^ γ = 1 - δ := by
    dsimp [q]
    rw [← Real.rpow_mul hfrac.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
    field_simp
  refine ⟨k₉ * q ^ p / 5, by positivity, ?_⟩
  intro κ hκ hκcap
  let w : ℝ := η * q ^ γ
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by
    have hqpow := Real.rpow_lt_one hq.le hq1 hγ
    calc
      w ≤ η * 1 := mul_le_mul_of_nonneg_left hqpow.le hη.le
      _ ≤ 1 := by linarith
  obtain ⟨Nw, hwindow⟩ := phase_window_parameters γ w κ h1 h2 hw hw1 hκ
  have htLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htCut : Tendsto (fun N : ℕ => (N : ℝ) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
  have htGain : Tendsto (fun N : ℕ => (k₉ * q ^ p * (2 / 3)) * Real.log (N : ℝ) ^ p)
      atTop atTop :=
    ((tendsto_rpow_atTop hp).comp htLog).const_mul_atTop (by positivity)
  have htTail : Tendsto (fun N : ℕ => ((1 - q) / 2) * Real.log (N : ℝ) ^ (1 - p))
      atTop atTop :=
    ((tendsto_rpow_atTop hp1).comp htLog).const_mul_atTop (by linarith)
  have htLogTail : Tendsto (fun N : ℕ => ((1 - q) / 2) * Real.log (N : ℝ)) atTop atTop :=
    htLog.const_mul_atTop (by linarith)
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (max Nw 2),
    htCut.eventually_ge_atTop (M₉ : ℝ), htGain.eventually_ge_atTop (Real.log 8),
    htTail.eventually_ge_atTop ((5 / 6) * κ), htLogTail.eventually_ge_atTop (Real.log 4)]
    with N hN hcut hgain htail hlogtail
  have hN₂ : 2 ≤ N := (le_max_right _ _).trans hN
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN₁
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN₁
  have hLp : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hL.le _
  obtain ⟨hX, -, -, -, -, -, hfreq, hheight, -⟩ :=
    hwindow N ((le_max_left _ _).trans hN)
  have hradius : F γ N ^ (δ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have htail' : (5 / 6 : ℝ) * κ * Real.log (N : ℝ) ^ p ≤
      (1 - q) / 2 * Real.log (N : ℝ) := by
    calc
      _ ≤ ((1 - q) / 2 * Real.log (N : ℝ) ^ (1 - p)) * Real.log (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right htail hLp
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  -- The discarded prefixes have length at most N to the power q.
  have htail_bound : 4 * (N : ℝ) ^ q ≤ (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
    calc
      _ = Real.exp (Real.log 4 + Real.log (N : ℝ) * q) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
          ← Real.rpow_def_of_pos hNpos]
      _ ≤ Real.exp (Real.log (N : ℝ) + κ * Real.log (N : ℝ) ^ p * (-(5 / 6 : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [htail', hlogtail]
      _ = _ := by
        rw [Real.exp_add, Real.exp_log hNpos, Real.exp_mul]
        rfl
  intro u v huv hv j hj t ht hoff
  have hoffAll (h : ℤ) : F γ N ^ (δ - 1) < |t - (h : ℝ) / 2| := by
    by_contra! hh
    have htriangle : |(h : ℝ) / 2| ≤ |t| + |t - (h : ℝ) / 2| := by
      calc
        _ = |(h : ℝ) / 2 - 0| := by rw [sub_zero]
        _ ≤ |(h : ℝ) / 2 - t| + |t - 0| := abs_sub_le _ _ _
        _ = _ := by rw [sub_zero, abs_sub_comm ((h : ℝ) / 2) t, add_comm]
    have hhcut : (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htriangle
      linarith [ht, hh, hradius, hheight]
    exact (hoff h hhcut).not_ge hh
  let f (n : ℕ) : ℂ := if Even (nu γ n + j) then eC (t * (F γ n - j)) else 0
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    dsimp [f]
    split <;> simp [U1539.norm_eC]
  have hsmall (m : ℕ) (hmcut : (N : ℝ) ^ q ≤ (m : ℝ)) :
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * (calE γ κ N ^ (-(5 / 6 : ℝ)) / 8) := by
    have hm₉ : M₉ ≤ m := by exact_mod_cast hcut.trans hmcut
    have hlogm : q * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos q) hmcut
      simpa [Real.log_rpow, hNpos, mul_comm] using h
    have hpow (r : ℝ) (hr : 0 ≤ r) :
        q ^ r * Real.log (N : ℝ) ^ r ≤ Real.log (m : ℝ) ^ r := by
      rw [← Real.mul_rpow hq.le hL.le]
      exact Real.rpow_le_rpow (mul_nonneg hq.le hL.le) hlogm hr
    have hfreqm : |t| ≤ F γ m ^ η := by
      refine (ht.trans hfreq).trans ?_
      rw [F, F, ← Real.exp_mul, ← Real.exp_mul, Real.exp_le_exp]
      dsimp [w]
      nlinarith only [mul_le_mul_of_nonneg_right (hpow γ hγ.le) hη.le]
    have hradiusm : F γ m ^ (η - 1) ≤ F γ N ^ (δ - 1) := by
      rw [F, F, ← Real.exp_mul, ← Real.exp_mul, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonpos_right (hpow γ hγ.le) (by linarith : η - 1 ≤ 0)
      have hqγ' : q ^ γ * (η - 1) = δ - 1 := by linarith only [hqγ]
      calc
        _ ≤ q ^ γ * Real.log (N : ℝ) ^ γ * (η - 1) := hmul
        _ = _ := by rw [mul_right_comm, hqγ', mul_comm]
    have hphase : ‖parityPhase γ m j t‖ ≤ (m : ℝ) * calE γ k₉ m ^ (-(5 / 6 : ℝ)) := by
      by_contra! hbig
      obtain ⟨h, hh⟩ := hdyadic m hm₉ j hj t hfreqm hbig
      exact (hoffAll h).not_ge (hh.trans hradiusm)
    have hcompare : calE γ k₉ m ^ (-(5 / 6 : ℝ)) ≤
        calE γ κ N ^ (-(5 / 6 : ℝ)) / 8 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      calc
        _ = Real.exp (k₉ * Real.log (m : ℝ) ^ p * (-(5 / 6 : ℝ)) + Real.log 8) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8), Real.exp_mul]
          rfl
        _ ≤ Real.exp (κ * Real.log (N : ℝ) ^ p * (-(5 / 6 : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hkpow := mul_le_mul_of_nonneg_left (hpow p hp.le) hk₉.le
          have hκpow := mul_le_mul_of_nonneg_right hκcap hLp
          nlinarith only [hkpow, hκpow, hgain]
        _ = _ := by rw [Real.exp_mul]; rfl
    simpa only [parityPhase, Finset.sum_filter, f] using
      hphase.trans (mul_le_mul_of_nonneg_left hcompare (Nat.cast_nonneg m))
  have hE0 : 0 < calE γ κ N := Real.exp_pos _
  have hrate : 0 ≤ calE γ κ N ^ (-(5 / 6 : ℝ)) / 8 := by positivity
  have hinterval := norm_interval_sum_le_of_dyadic f ((N : ℝ) ^ q)
    (calE γ κ N ^ (-(5 / 6 : ℝ)) / 8) (by positivity) hrate hf huv
    (fun m _ => hsmall m)
  have hvR : (v : ℝ) ≤ N := by exact_mod_cast hv
  rw [Finset.sum_filter]
  change ‖∑ n ∈ Ioc u v, f n‖ ≤ _
  nlinarith only [hinterval, htail_bound, mul_le_mul_of_nonneg_right hvR hrate]

/-- P0082 page 369 display 39. On the truncated minor window a large phase
on a parity filtered subinterval puts the second point in a half integer strip. -/
theorem parity_interval_large_phase_strip (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u v : ℕ, u ≤ v → v ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖∑ n ∈ (Finset.Ioc u v).filter (fun n => Even (nu γ n + j)),
                    eC ((b - a) * (F γ n - j))‖ →
                b ∈ strips (calE γ κ N) (F γ N) δ a := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := parity_interval_phase_le γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨N₀, fun N hNle u v huv hv j hj a ha b hb hlarge => ?_⟩
  by_contra houtside
  have ht : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have hoff (h : ℤ) (hh : (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ)) :
      F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2| := by
    by_contra! hdist
    apply houtside
    refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices _ h hh, ?_⟩
    rw [Set.mem_Icc]
    obtain ⟨hlower, hupper⟩ := abs_le.mp hdist
    exact ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge (hN N hNle u v huv hv j hj (b - a) ht hoff)) hlarge

end LeanLab.ExceptionalSet.DyadicPhase744
