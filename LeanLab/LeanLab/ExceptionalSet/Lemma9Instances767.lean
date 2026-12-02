import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.ProgressionDisplay16732

/-!
Nonvacuity of the large-value hypothesis of P0082 Lemma 9.
Source: pages 360 and 368, displays 16 and 36, and Lemma 9.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task767

open Filter U1539
open scoped Topology
open BrudernPerelli1998 (F)

/-- The power of the logarithm in the error term of P0082 page 359 Lemma 4
gives decay for every positive coefficient. -/
private theorem decay_tendsto (γ c : ℝ) (hγ : γ < 3 / 2) (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.exp (-c * Real.log N ^ (3 - 2 * γ))) atTop (𝓝 0) := by
  have hL := log_power_tendsto (3 - 2 * γ) (by linarith)
  apply Real.tendsto_exp_atBot.comp
  simpa only [Function.comp_def, neg_mul] using
    tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop hc)

/-- P0082 pages 360 and 368, displays 16 and 36. The normalized even phase sum
at frequency zero converges in norm to one quarter. -/
theorem even_phase_zero_tendsto (γ : ℝ) (hγ1 : 1 < γ) (hγ2 : γ < 3 / 2) :
    Tendsto (fun N : ℕ => ‖Phie γ N 0‖ / N) atTop (𝓝 (1 / 4 : ℝ)) := by
  obtain ⟨κ, B, hκ, _, hcount⟩ :=
    floor_progression_discrepancy732 KaracubaSplit.lemma4_proved γ hγ1 hγ2
  have hdec : Tendsto (fun N : ℕ => B / calE γ κ N) atTop (𝓝 0) := by
    simpa only [calE, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_zero] using
      (decay_tendsto γ κ hγ2 hκ).const_mul B
  have hF := log_power_tendsto γ (by linarith)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
    (.of_forall fun N => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hF.eventually_ge_atTop (2 * Real.log 2)] with
    N hN hlarge
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdX : (2 : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := by
        rw [F, ← Real.exp_mul]
        exact Real.exp_le_exp.mpr (by linarith)
  have hcard : ‖Phie γ N 0‖ =
      (((Finset.Ioc (N / 2) N).filter (fun n : ℕ => (2 : ℤ) ∣ nu γ n - 0)).card : ℝ) := by
    simp [Phie, eC, even_iff_two_dvd]
  rw [Real.dist_eq, hcard, show (1 / 4 : ℝ) = (N / 4 : ℝ) / N by field_simp,
    ← sub_div, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have h := hcount N hN 2 (by decide) (by simpa using hdX) 0
  norm_num at h
  simp only [sub_zero]
  calc
    _ ≤ B * N / calE γ κ N := h
    _ = B / calE γ κ N * N := by ring

/-- P0082 page 368 Lemma 9. For each admissible gamma and any positive kappa,
zero frequency eventually satisfies the two large-value hypotheses. -/
theorem lemma9_zero_frequency_instance (γ κ δ : ℝ) (hγ1 : 1 < γ) (hγ2 : γ < 3 / 2)
    (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop,
      |(0 : ℝ)| ≤ F γ N ^ δ ∧
        N * calE γ κ N ^ (-(1 / 3 : ℝ)) < ‖Phie γ N 0‖ := by
  have hdec : Tendsto (fun N : ℕ => calE γ κ N ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    convert decay_tendsto γ (κ / 3) hγ2 (by positivity) using 1
    funext N
    rw [calE, ← Real.exp_mul]
    congr 1
    ring
  have hsmall : ∀ᶠ N : ℕ in atTop, calE γ κ N ^ (-(1 / 3 : ℝ)) < 1 / 8 :=
    (tendsto_order.mp hdec).2 _ (by norm_num)
  have hlarge : ∀ᶠ N : ℕ in atTop, 1 / 8 < ‖Phie γ N 0‖ / (N : ℝ) :=
    (tendsto_order.mp (even_phase_zero_tendsto γ hγ1 hγ2)).1 _ (by norm_num)
  filter_upwards [hsmall, hlarge, eventually_ge_atTop (1 : ℕ)] with N hs hl hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by rw [abs_zero]; exact Real.rpow_nonneg (Real.exp_pos _).le _, ?_⟩
  have h := (lt_div_iff₀ hNpos).mp (hs.trans hl)
  simpa only [mul_comm] using h

#print axioms decay_tendsto

end LeanLab.ExceptionalSet.Task767
