/-
Split of CostaSplit.dusart_theta_k2_005, FREE-cursor task8425, ROUTE R-0017.
Dusart 2010, arXiv 1002.0442v1, Theorem 5.2, row k = 2, eta_2 = 0.05,
x_2 = 122568683. The mid band 250000000 ≤ t ≤ 10^19 is proved from the shared
lab leaves Buthe 2018 Theorem 2 displays 1.6 and 1.7. The far band t > 10^19 with
log t ≤ 50000 is proved from Broadbent et al. 2026 Table 2 row log x0 = 40. Two
smaller LEAFs remain: the finite initial band below the Buthe crossover, and the
ultra-far tail where a 1/log bound no longer beats 0.05/log^2.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.ThetaInputs224

open Real Chebyshev

namespace LeanLab.KadiriLumley2014.CostaSplitLeaves

/-- LEAF: Dusart 2010 Theorem 5.2, row k = 2, eta_2 = 0.05, on the finite initial
band 122568683 ≤ t ≤ 250000000. Below the crossover where Buthe 2018 display 1.6
is strong enough for the 0.05/log^2 envelope. Class HARD, cited finite check. -/
theorem dusart_theta_k2_005_finite (t : ℝ) (hlo : 122568683 ≤ t) (hhi : t ≤ 250000000) :
    |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  sorry

/-- LEAF: Dusart 2010 Theorem 5.2, row k = 2, for t with log t ≥ 50000.
Broadbent row 40 is a 1/log bound and eventually loses to 0.05/log^2; this residual
unbounded tail stays the cited Dusart 1/log^2 wall. Class HARD, cited. -/
theorem dusart_theta_k2_005_ultra (t : ℝ) (ht : (50000 : ℝ) ≤ Real.log t) :
    |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  sorry

/-- Absolute Chebyshev error from the two Buthe displays. -/
lemma abs_theta_le_buthe {t : ℝ} (h1423 : (1423 : ℝ) ≤ t) (h19 : t ≤ 1e19) :
    |Chebyshev.theta t - t| ≤ 1.95 * Real.sqrt t := by
  have hU := LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16 t h1423 h19
  have hL := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 t (by linarith) h19
  have hθle : Chebyshev.theta t ≤ t := by nlinarith [Real.sqrt_nonneg t]
  have habs : |Chebyshev.theta t - t| = t - Chebyshev.theta t := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  exact hU

/-- If √t ≥ S > 0 and log t ≤ L > 0 and 1.95 L^2 < 0.05 S, then the Buthe gap
beats the Dusart 0.05/log^2 envelope. -/
lemma buthe_beats_envelope {t S L : ℝ}
    (ht1 : 1 < t) (hS : S ≤ Real.sqrt t) (hS0 : 0 < S)
    (hL : Real.log t ≤ L) (hL0 : 0 < L)
    (hgap : 1.95 * L ^ 2 < 0.05 * S) :
    1.95 * Real.sqrt t < 0.05 * t / Real.log t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h1 : 1.95 * Real.sqrt t < (0.05 * S / L ^ 2) * Real.sqrt t := by
    have : 1.95 < 0.05 * S / L ^ 2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    exact mul_lt_mul_of_pos_right this hs
  have h2 : (0.05 * S / L ^ 2) * Real.sqrt t ≤ 0.05 * t / L ^ 2 := by
    have : S * Real.sqrt t ≤ t := by
      calc S * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
        _ = t := hss
    calc (0.05 * S / L ^ 2) * Real.sqrt t
        = 0.05 / L ^ 2 * (S * Real.sqrt t) := by ring
      _ ≤ 0.05 / L ^ 2 * t := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 0.05 * t / L ^ 2 := by ring
  have h3 : 0.05 * t / L ^ 2 ≤ 0.05 * t / Real.log t ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hL 2)
  linarith

/-- exp n from the shared decimal lower bound. -/
lemma exp_nat_gt_of_pow {n : ℕ} {c : ℝ}
    (h : c < (2.7182818283 : ℝ) ^ n) : c < Real.exp n := by
  have hge := LeanLab.BS2022GRH.ThetaLeavesS63.exp_nat_ge n
  linarith

lemma exp20_gt_4e8 : (400000000 : ℝ) < Real.exp 20 :=
  exp_nat_gt_of_pow (by norm_num)

lemma exp21_gt_1e9 : (1e9 : ℝ) < Real.exp 21 :=
  exp_nat_gt_of_pow (by norm_num)

lemma exp28_gt_1e12 : (1e12 : ℝ) < Real.exp 28 :=
  exp_nat_gt_of_pow (by norm_num)

lemma exp44_gt_1e19 : (1e19 : ℝ) < Real.exp 44 :=
  exp_nat_gt_of_pow (by norm_num)

lemma log_lt_of_lt_exp {x L : ℝ} (hx : 0 < x) (h : x < Real.exp L) :
    Real.log x < L :=
  (Real.log_lt_iff_lt_exp hx).mpr h

/-- Mid band from Buthe: 250000000 ≤ t ≤ 10^19. -/
theorem dusart_theta_k2_005_mid (t : ℝ) (hlo : (250000000 : ℝ) ≤ t) (hhi : t ≤ 1e19) :
    |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have h1423 : (1423 : ℝ) ≤ t := by linarith
  have habs := abs_theta_le_buthe h1423 hhi
  have hgap : 1.95 * Real.sqrt t < 0.05 * t / Real.log t ^ 2 := by
    have ht1 : (1 : ℝ) < t := by linarith
    rcases le_or_gt t (400000000 : ℝ) with h1 | h1
    · refine buthe_beats_envelope (S := 15811) (L := 20) ht1 ?_ (by norm_num) ?_ (by norm_num)
        (by norm_num)
      · have : (15811 : ℝ) ^ 2 ≤ t := by
          have hsq : (15811 : ℝ) ^ 2 ≤ (250000000 : ℝ) := by norm_num
          linarith
        exact (Real.le_sqrt (by norm_num) ht0.le).mpr this
      · exact (Real.log_le_log ht0 h1).trans
          (log_lt_of_lt_exp (by norm_num) exp20_gt_4e8).le
    · rcases le_or_gt t (1e9 : ℝ) with h2 | h2
      · refine buthe_beats_envelope (S := 20000) (L := 21) ht1 ?_ (by norm_num) ?_ (by norm_num)
          (by norm_num)
        · have : (20000 : ℝ) ^ 2 ≤ t := by
            have : (20000 : ℝ) ^ 2 ≤ (400000000 : ℝ) := by norm_num
            linarith
          exact (Real.le_sqrt (by norm_num) ht0.le).mpr this
        · exact (Real.log_le_log ht0 h2).trans
            (log_lt_of_lt_exp (by norm_num) exp21_gt_1e9).le
      · rcases le_or_gt t (1e12 : ℝ) with h3 | h3
        · refine buthe_beats_envelope (S := 31622) (L := 28) ht1 ?_ (by norm_num) ?_
            (by norm_num) (by norm_num)
          · have : (31622 : ℝ) ^ 2 ≤ t := by
              have : (31622 : ℝ) ^ 2 ≤ (1e9 : ℝ) := by norm_num
              linarith
            exact (Real.le_sqrt (by norm_num) ht0.le).mpr this
          · exact (Real.log_le_log ht0 h3).trans
              (log_lt_of_lt_exp (by norm_num) exp28_gt_1e12).le
        · refine buthe_beats_envelope (S := 1000000) (L := 44) ht1 ?_ (by norm_num) ?_
            (by norm_num) (by norm_num)
          · have : (1000000 : ℝ) ^ 2 ≤ t := by
              have : (1000000 : ℝ) ^ 2 ≤ (1e12 : ℝ) := by norm_num
              linarith
            exact (Real.le_sqrt (by norm_num) ht0.le).mpr this
          · exact (Real.log_le_log ht0 hhi).trans
              (log_lt_of_lt_exp (by norm_num) exp44_gt_1e19).le
  exact lt_of_le_of_lt habs hgap

/-- Far band from Broadbent row 40: 10^19 < t and log t ≤ 50000. -/
theorem dusart_theta_k2_005_far (t : ℝ) (hlo : (1e19 : ℝ) < t) (hhi : Real.log t ≤ 50000) :
    |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1e19) hlo
  have hE : Real.exp 40 < t :=
    lt_trans LeanLab.BS2022GRH.ThetaLeavesS63.exp40_lt_1e19 hlo
  have hB := LeanLab.BS2022GRH.ThetaLeavesS63.broadbent2026_row40 t hE
  have hLpos : 0 < Real.log t := by
    have hlt : Real.log (1e19 : ℝ) < Real.log t := Real.log_lt_log (by norm_num) hlo
    have h40 : (40 : ℝ) < Real.log (1e19 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr
        LeanLab.BS2022GRH.ThetaLeavesS63.exp40_lt_1e19
    linarith
  have hcmp : (8.5536e-7 : ℝ) * t / Real.log t < 0.05 * t / Real.log t ^ 2 := by
    have hkey : (8.5536e-7 : ℝ) * Real.log t < 0.05 := by
      have hmul : (8.5536e-7 : ℝ) * Real.log t ≤ 8.5536e-7 * 50000 :=
        mul_le_mul_of_nonneg_left hhi (by norm_num)
      have hnum : (8.5536e-7 : ℝ) * 50000 < 0.05 := by norm_num
      linarith
    rw [div_lt_div_iff₀ hLpos (pow_pos hLpos 2)]
    nlinarith [hkey, mul_pos ht0 hLpos, sq_nonneg (Real.log t)]
  exact hB.trans hcmp

/-- Assembly: the sealed CostaSplit leaf from the two residual LEAFs and the proved bands. -/
theorem dusart_theta_k2_005_of_leaves (t : ℝ) (ht : 122568683 ≤ t) :
    |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  rcases le_or_gt t (250000000 : ℝ) with hs | hs
  · exact dusart_theta_k2_005_finite t ht hs
  · rcases le_or_gt t (1e19 : ℝ) with hm | hm
    · exact dusart_theta_k2_005_mid t hs.le hm
    · rcases le_or_gt (Real.log t) (50000 : ℝ) with hf | hf
      · exact dusart_theta_k2_005_far t hm hf
      · exact dusart_theta_k2_005_ultra t hf.le

end LeanLab.KadiriLumley2014.CostaSplitLeaves
