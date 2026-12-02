import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.SubintervalSum745
import LeanLab.ExceptionalSet.DyadicScale745
import LeanLab.ExceptionalSet.ParityRemoval745
import LeanLab.ExceptionalSet.Feed1122_high_j1_large_phase_localizes
import LeanLab.ExceptionalSet.Feed1122_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.Feed1122_high_j1_off_lattice_block_small

/-!
Unfiltered exponential sums on subintervals.
Brüdern and Perelli page 354 Theorem 2 and page 370 display 41.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/

namespace LeanLab.ExceptionalSet.UnfilteredBlock745

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (calE eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- The dyadic estimate of Theorem 2 supplies the required saving on arbitrary
subintervals of the first N integers. -/
theorem unfiltered_interval_small (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N → ∀ β : ℝ,
            F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
              ‖∑ n ∈ Ioc lo hi, eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) := by
  obtain ⟨d, hd, hsum⟩ := UpJ200.Decomp467a.far_phase_of_karacuba
    U1539.KaracubaSplit.lemma10_proved γ h1 h2
  refine ⟨min (4 * d) 1, lt_min (by positivity) one_pos, fun δ hδ hδcap => ?_⟩
  have hδ1 : δ ≤ 1 := (hδcap.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hsum⟩ := hsum (δ / 4) (by positivity)
    (by have := hδcap.trans_le (min_le_left _ _); linarith)
  refine ⟨k / 4, by positivity, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, M₀, hsum⟩ := hsum (4 * κ) (by positivity) (by linarith)
  -- Retain half intervals whose endpoint exceeds the chosen power of N.
  let p : ℝ := 1 - δ / 8
  have hp : 0 < p := by dsimp [p]; linarith
  have hpHalf : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hpOne : p ≤ 1 := by dsimp [p]; linarith
  have hq : 0 < 3 - 2 * γ := by linarith
  have hqOne : 3 - 2 * γ ≤ 1 := by linarith
  have hlogLim : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hELim : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_rpow_atTop hq).comp hlogLim).const_mul_atTop hκ)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M₀ : ℝ))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hELim.eventually_ge_atTop (8 * C))
  obtain ⟨N₄, hN₄⟩ := DyadicScale745.cutoff_tail_budget γ δ κ 2 h1 h2 hδ hκ
    (by norm_num)
  refine ⟨max 2 (max N₂ (max N₃ N₄)), fun N hN lo hi hlo hhi β hβlo hβhi => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
  have hE : 0 < calE γ κ N := Real.exp_pos _
  let w : ℝ := calE γ κ N ^ (-(2 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
  have hCinv : C * (calE γ κ N)⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    have h8 := hN₃ N (by omega)
    change 8 * C ≤ calE γ κ N at h8
    linarith
  let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
  -- The two omitted prefixes use at most half of the required bound.
  have htail : 2 * (L : ℝ) ≤ (N : ℝ) * w / 2 := by
    simpa only [L, p, w] using hN₄ N (by omega)
  let f : ℕ → ℂ := fun n => eC (β * F γ n)
  have hunit (n : ℕ) : ‖f n‖ ≤ 1 := (U1539.norm_eC _).le
  have hhalf (m : ℕ) (hm : L < m) (_hmN : m ≤ N) :
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * (w / 8) := by
    have hmp : (N : ℝ) ^ p ≤ m := (Nat.lt_of_floor_lt hm).le
    have hmPos : (0 : ℝ) < m := (Real.rpow_pos_of_pos hNpos p).trans_le hmp
    have hm₀ : M₀ ≤ m := by exact_mod_cast (hN₂ N (by omega)).trans hmp
    have hpγ : 1 - δ / 4 ≤ p ^ γ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hp hpOne (by linarith : γ ≤ 2)
      rw [Real.rpow_two] at h
      dsimp [p] at h
      nlinarith only [h, sq_nonneg (δ / 8)]
    have hpower : (1 - δ / 4) * Real.log (N : ℝ) ^ γ ≤ Real.log (m : ℝ) ^ γ :=
      (mul_le_mul_of_nonneg_right hpγ (Real.rpow_nonneg hlogN _)).trans
        (DyadicScale745.log_power_le_of_rpow_le N m p γ hN1R hp.le (by linarith) hmp)
    have hrad : F γ m ^ (3 * (δ / 4) - 1) ≤ F γ N ^ (δ - 1) := by
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hpower (by linarith : 3 * (δ / 4) - 1 ≤ 0)
      have hd : 0 ≤ (3 * δ ^ 2 / 16) * Real.log (N : ℝ) ^ γ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlogN _)
      nlinarith only [h, hd]
    have hfreq : |β| ≤ 2 * F γ m ^ (6 * (δ / 4)) := by
      refine hβhi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_right hpower (by positivity : 0 ≤ 6 * (δ / 4))
      have hd : 0 ≤ (1 - 3 * δ / 4) * (δ / 2) * Real.log (N : ℝ) ^ γ :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hlogN _)
      nlinarith only [hl, hd]
    have hdq : (1 / 2) * Real.log (N : ℝ) ^ (3 - 2 * γ) ≤
        Real.log (m : ℝ) ^ (3 - 2 * γ) := by
      have hqscale : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 - 2 * γ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hqOne)
      have hmhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ m :=
        (rpow_le_rpow_of_exponent_le hN1R hpHalf).trans hmp
      exact (mul_le_mul_of_nonneg_right hqscale (Real.rpow_nonneg hlogN _)).trans
        (DyadicScale745.log_power_le_of_rpow_le N m (1 / 2) (3 - 2 * γ)
          hN1R (by norm_num) hq.le hmhalf)
    have hdecay : calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) ≤
        w * (calE γ κ N)⁻¹ := by
      dsimp [w]
      rw [← Real.rpow_neg_one, ← Real.rpow_add hE]
      simp only [calE, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hdq hκ.le
      nlinarith only [h]
    have hscalar : C * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) ≤ w / 8 := by
      calc
        _ ≤ C * (w * (calE γ κ N)⁻¹) := mul_le_mul_of_nonneg_left hdecay hC.le
        _ = w * (C * (calE γ κ N)⁻¹) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hCinv hw).trans_eq (by ring)
    have hphase := hsum m hm₀ β (hrad.trans_lt hβlo) hfreq
    change ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ _ at hphase
    calc
      _ ≤ C * (m : ℝ) * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) := hphase
      _ = (m : ℝ) * (C * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscalar hmPos.le
  have hlen : (lo + hi : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show lo + hi ≤ 2 * N by omega)
  refine (SubintervalSum745.interval_norm_le_of_half_norm_le f N L (w / 8)
    (by positivity) hunit hhalf lo hi hlo hhi).trans ?_
  have hcoef := mul_le_mul_of_nonneg_right hlen hw
  change 2 * (lo + hi : ℝ) * (w / 8) + 2 * L ≤ (N : ℝ) * w
  nlinarith only [htail, hcoef]

/-- Theorem 2 on the assigned upper block with the frequency window used by
both parity estimates. -/
theorem high_block_small : type_of% @Decomp553d.feed1122_high_j1_theorem2_block := by
  intro γ h1 h2
  obtain ⟨d, hd, hsum⟩ := unfiltered_interval_small γ h1 h2
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hsum⟩ := hsum δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hsum⟩ := hsum κ hκ hκk
  refine ⟨N₀, fun N hN β hlo hhi => ?_⟩
  have hblock : (Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) =
      Ioc (3 * N / 4) N := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hblock]
  exact hsum N hN (3 * N / 4) N (by omega) le_rfl β hlo hhi

/-- The same upper block estimate at the smaller window used for the shifted
unfiltered phase. -/
theorem high_j1_subblock_theorem2 : type_of% @Decomp553d.leaf_high_j1_subblock_theorem2 := by
  intro γ h1 h2
  obtain ⟨d, hd, hsum⟩ := high_block_small γ h1 h2
  refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδd => ?_⟩
  have hδ1 := (hδd.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hsum⟩ := hsum δ hδ (hδd.trans_le (min_le_left _ _))
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hsum⟩ := hsum κ hκ hκk
  obtain ⟨Nf, hf⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 (δ / 2) h1
    (by positivity)
  obtain ⟨Nw, hw⟩ := UpJ200.Decomp539a.phase_window_parameters γ (δ / 2) κ h1 h2
    (by positivity) (by linarith) hκ
  refine ⟨max N₀ (max Nf Nw), fun N hN β hlo hhi => ?_⟩
  apply hsum N (by omega) β hlo
  refine hhi.trans ?_
  obtain ⟨-, hE, -, -, -, -, hW, -, -⟩ := hw N (by omega)
  have hscale : 1 ≤ calE γ κ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hE.le (by norm_num)
  have hXtwo : 2 ≤ F γ N ^ (δ / 2) := by linarith
  have hXpos : 0 < F γ N := Real.exp_pos _
  calc
    _ ≤ 3 * F γ N ^ (δ / 2) := mul_le_mul_of_nonneg_left (hf N (by omega)) (by norm_num)
    _ ≤ 2 * (F γ N ^ (δ / 2)) ^ (2 : ℕ) := by nlinarith
    _ = _ := by rw [← Real.rpow_mul_natCast hXpos.le]; congr 2; ring

/-- The direct Fourier route of display 41 for the upper odd-floor block. -/
theorem high_j1_localizes_from_fourier :
    type_of% @Decomp553d.leaf_high_j1_large_phase_localizes_feed := by
  intro γ h1 h2
  obtain ⟨d, hd, hsum⟩ := high_j1_subblock_theorem2 γ h1 h2
  obtain ⟨kp, hkp, hparity⟩ := ParityRemoval745.high_j1_parity_shift γ h1 h2
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨ks, hks, hsum⟩ := hsum δ hδ hδd
  refine ⟨min kp ks, lt_min hkp hks, fun κ hκ hκk => ?_⟩
  obtain ⟨Np, hparity⟩ := hparity κ hκ (hκk.trans (min_le_left _ _))
  obtain ⟨Ns, hsum⟩ := hsum κ hκ (hκk.trans (min_le_right _ _))
  refine ⟨max Np Ns, fun N hN a ha b hb hlarge => ?_⟩
  have ht : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  obtain ⟨h, hh, hbig⟩ := hparity N (by omega) (b - a) ht hlarge
  have hE1 := Decomp553d.feed1122_high_j1_calE_one_le γ κ hκ.le N
  have hr := rpow_le_rpow_of_exponent_le hE1 (by norm_num : (2 / 3 : ℝ) ≤ 2)
  have hβ : |(b - a) - (h : ℝ) / 2| ≤ 3 * calE γ κ N ^ (2 : ℝ) := by
    calc
      _ ≤ |b - a| + |(h : ℝ) / 2| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [ht, hh, hr, abs_nonneg (h : ℝ)]
  refine ⟨h, le_of_not_gt (fun hfar => ?_)⟩
  exact (not_lt_of_ge (hsum N (by omega) _ hfar hβ)) hbig

end LeanLab.ExceptionalSet.UnfilteredBlock745
