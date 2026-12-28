import LeanLab.ExceptionalSet.State1539Core
import LeanLab.ExceptionalSet.SubintervalSum745
import LeanLab.ExceptionalSet.DyadicScale745
import LeanLab.ExceptionalSet.UpJ200.Decomp539a

/-!
Localization on subintervals derived from Brüdern and Perelli Lemma 9.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.ParityInterval745

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (nu calE eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a

/-- The parity sum on a subinterval of the first N integers localizes at the
same radius and threshold as the dyadic parity argument. The proof uses
a smaller width on the retained intervals and bounds the short prefix directly. -/
theorem parity_interval_localizes (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N →
            ∀ t : ℝ, |t| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) →
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖∑ n ∈ (Ioc lo hi).filter (fun n => Even (nu γ n + j)),
                    eC (t * (F γ n - j))‖ →
                ∃ h : ℤ, |t - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
  classical
  obtain ⟨d, hd, hgap⟩ := parity_gap_of_inputs
    U1539.lemma9 U1539.lemma10 γ h1 h2
  refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδcap => ?_⟩
  have hδ1 : δ ≤ 1 := (hδcap.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hgap⟩ := hgap (δ / 2) (by positivity)
    (by have := hδcap.trans_le (min_le_left _ _); linarith)
  refine ⟨k / 4, by positivity, fun κ hκ hκcap => ?_⟩
  obtain ⟨M₀, hgap⟩ := hgap (4 * κ) (by positivity) (by linarith)
  -- Retain half intervals with endpoint above the cutoff based on p.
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
  obtain ⟨N₁, hN₁⟩ := phase_window_parameters γ (δ / 4) κ h1 h2
    (by positivity) (by linarith) hκ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M₀ : ℝ))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp hELim).eventually_ge_atTop 8)
  obtain ⟨N₄, hN₄⟩ := DyadicScale745.cutoff_tail_budget γ δ κ (5 / 6) h1 h2 hδ hκ
    (by norm_num)
  refine ⟨max 2 (max N₁ (max N₂ (max N₃ N₄))), fun N hN j hj lo hi hlo hhi t ht hlarge => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
  have hE : 0 < calE γ κ N := Real.exp_pos _
  let w : ℝ := calE γ κ N ^ (-(5 / 6 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
  have hwSmall : w ≤ 1 / 8 := by
    dsimp [w]
    rw [Real.rpow_neg hE.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hE _)]
    have h8 := hN₃ N (by omega)
    change (8 : ℝ) ≤ calE γ κ N ^ (5 / 6 : ℝ) at h8
    linarith
  let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
  -- The two omitted prefixes use at most half of the required bound.
  have htail : 2 * (L : ℝ) ≤ (N : ℝ) * w / 2 := by
    simpa only [L, p, w] using hN₄ N (by omega)
  obtain ⟨-, -, -, -, -, -, hW, -, -⟩ := hN₁ N (by omega)
  have ht' : |t| ≤ F γ N ^ (δ / 4) := ht.trans hW
  let f : ℕ → ℂ := fun n =>
    if Even (nu γ n + j) then eC (t * (F γ n - j)) else 0
  have hunit (n : ℕ) : ‖f n‖ ≤ 1 := by
    simp only [f]
    split_ifs
    · rw [U1539.norm_eC]
    · simp
  by_contra hoff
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
    -- The narrower window on the retained scales fits inside the desired radius.
    have hrad : F γ m ^ (δ / 2 - 1) ≤ F γ N ^ (δ - 1) := by
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hpower (by linarith : δ / 2 - 1 ≤ 0)
      have hd : 0 ≤ (δ / 4 + δ ^ 2 / 8) * Real.log (N : ℝ) ^ γ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlogN _)
      nlinarith only [h, hd]
    have hfreq : |t| ≤ F γ m ^ (δ / 2) := by
      refine ht'.trans ?_
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_right hpower (by positivity : 0 ≤ δ / 2)
      have hd : 0 ≤ (1 / 2 - δ / 4) * (δ / 2) * Real.log (N : ℝ) ^ γ :=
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
    have hdecay : calE γ (4 * κ) m ^ (-(5 / 6 : ℝ)) ≤ w * w := by
      dsimp [w]
      rw [← Real.rpow_add hE]
      simp only [calE, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hdq hκ.le
      nlinarith only [h]
    have hphase : ‖parityPhase γ m j t‖ ≤
        (m : ℝ) * calE γ (4 * κ) m ^ (-(5 / 6 : ℝ)) := by
      apply le_of_not_gt
      intro hz
      obtain ⟨v, hv⟩ := hgap m hm₀ j hj t hfreq hz
      exact hoff ⟨v, hv.trans hrad⟩
    have hsum : (∑ n ∈ Ioc (m / 2) m, f n) = parityPhase γ m j t := by
      simp only [parityPhase, Finset.sum_filter, f]
    rw [hsum]
    refine hphase.trans (mul_le_mul_of_nonneg_left (hdecay.trans ?_) hmPos.le)
    exact (mul_le_mul_of_nonneg_left hwSmall hw).trans_eq (by ring)
  rw [Finset.sum_filter] at hlarge
  change (N : ℝ) * w < ‖∑ n ∈ Ioc lo hi, f n‖ at hlarge
  have hlen : (lo + hi : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show lo + hi ≤ 2 * N by omega)
  have hbnd := SubintervalSum745.interval_norm_le_of_half_norm_le f N L (w / 8)
    (by positivity) hunit hhalf lo hi hlo hhi
  have hcoef := mul_le_mul_of_nonneg_right hlen hw
  nlinarith only [hbnd, htail, hcoef, hlarge]

end LeanLab.ExceptionalSet.ParityInterval745
