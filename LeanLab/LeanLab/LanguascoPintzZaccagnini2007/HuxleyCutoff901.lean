import LeanLab.PNTPort.StrongPNT.ZetaBounds
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Huxley 1972 display 6.10. The exclusion strip follows from Montgomery's zero-free region.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Filter Real

/-- Huxley 1972 page 169, display 6.10. Montgomery's zero-free region and the compact
low-height box exclude every zero in the stated strip for sufficiently large heights.
CONDITIONAL ON Montgomery 1971 page 87, display 11.7. -/
theorem huxley_cutoff_of_montgomery901
    (hzf : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 ≤ |ρ.im| →
      ρ.re ≤ 1 - c * log (|ρ.im| + 2) ^ (-(2 : ℝ) / 3) *
        log (log (|ρ.im| + 2)) ^ (-(1 : ℝ) / 3)) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≤ T →
      32400 * log (log T) < (1 - ρ.re) * log T := by
  have width_lower (c : ℝ) (hc : 0 < c) (g T : ℝ) (hg : 1 ≤ g) (hgT : g ≤ T) :
      c * 2 ^ (-(1 : ℝ) / 3) * Real.log (T + 2) ^ (-(5 : ℝ) / 6) ≤
        c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) * Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) := by
    have hl1 : 1 < Real.log (g + 2) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have hl0 : 0 < Real.log (g + 2) := by linarith
    have hlL : Real.log (g + 2) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
    have hll : 0 < Real.log (Real.log (g + 2)) := Real.log_pos hl1
    have h1 : Real.log (Real.log (g + 2)) ≤ 2 * Real.log (g + 2) ^ ((1 : ℝ) / 2) := by
      have := Real.log_le_rpow_div hl0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      have e : Real.log (g + 2) ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * Real.log (g + 2) ^ ((1 : ℝ) / 2) := by
        ring
      linarith
    have h2 : (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) ≤
        Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hll h1 (by norm_num)
    have e1 : ((1 : ℝ) / 2) * (-(1 : ℝ) / 3) = -(1 : ℝ) / 6 := by norm_num
    have h3 : (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) =
        2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hl0.le _), ← Real.rpow_mul hl0.le, e1]
    have e2 : -(2 : ℝ) / 3 + -(1 : ℝ) / 6 = -(5 : ℝ) / 6 := by norm_num
    have h4 : Real.log (g + 2) ^ (-(2 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6) =
        Real.log (g + 2) ^ (-(5 : ℝ) / 6) := by
      rw [← Real.rpow_add hl0, e2]
    have h5 : Real.log (T + 2) ^ (-(5 : ℝ) / 6) ≤ Real.log (g + 2) ^ (-(5 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_nonpos hl0 hlL (by norm_num)
    have p2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have p3 : 0 < Real.log (g + 2) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hl0 _
    calc c * 2 ^ (-(1 : ℝ) / 3) * Real.log (T + 2) ^ (-(5 : ℝ) / 6)
        ≤ c * 2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg hc.le p2.le)
      _ = c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
            (2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6)) := by
          rw [← h4]; ring
      _ = c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
            (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) := by rw [h3]
      _ ≤ c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
            Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le p3.le)
  obtain ⟨c, hc, hbound⟩ := hzf
  obtain ⟨σ, hσ, hbox⟩ := ZetaNoZerosInBox 1
  let c₂ := min (1 - σ) (c * (2 : ℝ) ^ (-(1 : ℝ) / 3))
  have hc₂ : 0 < c₂ := lt_min (by linarith) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).bound
      (c := c₂ / 129600) (by positivity))
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (exp R))] with T hT
  intro ρ hρ him
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  let L := log (T + 2)
  have hL1 : 1 ≤ L := by
    apply (le_log_iff_exp_le (by positivity)).2
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hlogT : 0 < log T := log_pos (by linarith)
  have hlogLT : log T ≤ L := log_le_log hT0 (by linarith)
  have hlogTL : L ≤ 2 * log T := by
    calc
      _ ≤ log (2 * T) := log_le_log (by positivity) (by linarith)
      _ = log 2 + log T := log_mul (by norm_num) hT0.ne'
      _ ≤ _ := by linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hT₂]
  have hRL : R ≤ L := by
    rw [← log_exp R]
    exact log_le_log (exp_pos _) (by linarith [(le_max_right (2 : ℝ) (exp R)).trans hT])
  have hsmall := hR L hRL
  rw [Real.norm_of_nonneg (log_nonneg hL1), Real.norm_of_nonneg (by positivity)] at hsmall
  have hwidth : c₂ * L ^ (-(5 : ℝ) / 6) ≤ 1 - ρ.re := by
    by_cases hlow : |ρ.im| ≤ 1
    · have hr : ρ.re < σ := by
        by_contra! hn
        apply hbox ρ.im hlow ρ.re hn
        rwa [Complex.re_add_im]
      refine (mul_le_of_le_one_right hc₂.le
        (rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))).trans ?_
      exact (min_le_left _ _).trans (by linarith)
    · have hg : 1 ≤ |ρ.im| := (lt_of_not_ge hlow).le
      have hmain := width_lower c hc |ρ.im| T hg him
      have hb := hbound ρ hρ hg
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (hmain.trans ?_)
      linarith
  have hp : L ^ (1 / 6 : ℝ) = L ^ (-(5 : ℝ) / 6) * L := by
    calc
      L ^ (1 / 6 : ℝ) = L ^ (-(5 : ℝ) / 6) * L ^ (1 : ℝ) := by
        rw [← rpow_add hL0]
        norm_num
      _ = _ := by rw [rpow_one]
  have hp0 : 0 < L ^ (1 / 6 : ℝ) := rpow_pos_of_pos hL0 _
  calc
    32400 * log (log T) ≤ 32400 * log L :=
      mul_le_mul_of_nonneg_left (log_le_log hlogT hlogLT) (by norm_num)
    _ ≤ (c₂ / 4) * L ^ (1 / 6 : ℝ) := by linarith
    _ < (c₂ / 2) * L ^ (1 / 6 : ℝ) := by gcongr; linarith
    _ = c₂ * L ^ (-(5 : ℝ) / 6) * (L / 2) := by rw [hp]; ring
    _ ≤ (1 - ρ.re) * log T :=
      mul_le_mul hwidth (by linarith) (by positivity)
        ((by positivity : 0 ≤ c₂ * L ^ (-(5 : ℝ) / 6)).trans hwidth)

#print axioms huxley_cutoff_of_montgomery901

end LeanLab.LPZ2007
