import LeanLab.LanguascoPintzZaccagnini2007.Cor42Recut758
import LeanLab.LanguascoPintzZaccagnini2007.PintzDecay758

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 33 to 37 and LPZ journal
page 775. The singular series inputs are supplied on this route. The
truncated major arc formula and the two zero estimates remain explicit.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

/-- The relative wide window formula and both Corollary 4.2 statements from
the truncated prime sum evaluation, with the two zero inputs explicit. -/
theorem cor42_pair_of_truncated758
    (hformula :
        ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
          ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
          ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
            ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
              ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
              ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
                z 0 = ⟨1, 1, 1⟩ ∧
                (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
                (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
                  analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
                ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
                  ‖elazMajor1762 X n P ε₁ -
                    ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                      gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                    B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                      B' * (X : ℝ) ^ (1 - ε₁ / 2))
    (hdensity : JutilaStatement481) (hregion : IwaniecStatement481) :
    Cor42OnWindow131 evenJ131 ∧
      (Cor42OnWindow131 evenJ131 → Cor42OnWindow131 evenWindow131) := by
  apply cor42_pair_of_relative758 _ hdensity hregion
  classical
  obtain ⟨ε'₀, hε'₀, hL⟩ := hformula
  obtain ⟨c, B, H₀, T₀, hc, hB, hmain⟩ :=
    hL (min ε'₀ (1 / 100)) (by positivity) (min_le_left _ _)
  obtain ⟨C, U₁, hC, hdec⟩ := pintz_sing_decay758
  obtain ⟨U₂, hU₂, hdecay⟩ := pintz_log_decay1129 C hC
  have hU₃1 : 1 ≤ max U₁ U₂ := le_trans hU₂ (le_max_right _ _)
  have hU₃0 : 0 < max U₁ U₂ := by linarith
  refine ⟨c, 1 / max U₁ U₂, B + 1, H₀, T₀, hc, by positivity, by linarith,
    fun ε => (⌈ε ^ (-3 : ℤ)⌉₊).factorial, fun ε => Nat.factorial_pos _, ?_⟩
  intro H T hH hT
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hmain H T hH hT
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε₁ / 2)).eventually_ge_atTop
      (B' * Real.exp (c * H)))
  refine ⟨ε₁, hε₁, max X₀ (max ⌈b⌉₊ 1), fun X hXge => ?_⟩
  have hX0 : X₀ ≤ X := by omega
  have hXb : b ≤ X := Nat.ceil_le.mp (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  obtain ⟨P, hP1, hP2, K, z, hz0, hbox, hmult, hrem⟩ := hX X hX0
  have hPadm : AdmissibleP131 X P := by
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_) hP1, hP2⟩
    have h1 : min ε'₀ (1 / 100 : ℝ) ≤ 1 / 100 := min_le_right _ _
    linarith
  have hP1' : (1 : ℝ) ≤ P :=
    le_trans (Real.one_le_rpow hX1 (by norm_num)) hPadm.1
  have hprim : ∀ i, 1 ≤ (z i).1 ∧ (z i).2.1.IsPrimitive := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hz0]
      exact ⟨le_rfl, DirichletCharacter.isPrimitive_one_level_one⟩
    · have h1 := hbox i hi
      exact ⟨h1.1, h1.2.2.1⟩
  refine ⟨P, hPadm, K, z, fun i j n => pintzSgCut1129 P (z i) (z j) n,
    fun i j => (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (z i).1 (z j).1) (z i).2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right (z i).1 (z j).1) (z j).2.1).conductor,
    by rw [hz0], by rw [hz0], hbox, hmult, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    show pintzSgCut1129 P (z 0) (z 0) n = (Sing n : ℂ)
    rw [hz0]
    unfold pintzSgCut1129
    have h1 : ((Nat.lcm 1 1 : ℕ) : ℝ) ≤ P := by simpa using hP1'
    exact (ite_eq_left h1).trans (pintz_sing_pole1129_closed n hev hn1)
  · intro i j n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    change ‖pintzSgCut1129 P (z i) (z j) n‖ ≤ Sing n
    unfold pintzSgCut1129
    split_ifs
    · exact pintz_sing_bound758 _ _ _ _ (hprim i).1 (hprim j).1 (hprim i).2 (hprim j).2 n hev hn1
    · rw [norm_zero]
      exact Sing_nonneg131 n
  · intro ε hε hεε₀ i j n hn hnot
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ) := by
      have h1 : max U₁ U₂ < ε⁻¹ := by
        rw [one_div] at hεε₀
        exact (lt_inv_comm₀ hε hU₃0).mp hεε₀
      have h2 : (1 : ℝ) ≤ ε⁻¹ := by linarith
      rw [pintz_zpow_neg_three1129]
      exact le_trans h1.le (le_self_pow₀ h2 (by norm_num))
    exact pintzSgCut_small1129 hdec hdecay P (z i) (z j) (hprim i) (hprim j) n hev hn1 ε hε
      hεU hnot
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have h := hrem n hn1 hnX hev
    have hE1 : 0 ≤ (X : ℝ) / Real.sqrt T := by positivity
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) := by positivity
    have hpow : B' * (X : ℝ) ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) :=
      pintz_power_absorb1129 hXpos (hb X hXb)
    have hSE : 1 * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) ≤
        Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
      mul_le_mul_of_nonneg_right hS1 (by linarith)
    calc ‖elazMajor1762 X n P ε₁ -
          ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
            gammaPair481 (z i).2.2 (z j).2.2 n‖
        ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            B' * (X : ℝ) ^ (1 - ε₁ / 2) := h
      _ ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by linarith
      _ = (B + 1) * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by ring


end LeanLab.LPZ2007
