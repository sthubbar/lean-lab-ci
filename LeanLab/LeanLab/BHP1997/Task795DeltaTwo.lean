/-
P0069 pages 38 and 41. The full standard path over Delta 2 exceeds the quoted loss.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Regions1209
import LeanLab.BHP1997.BuchstabIntegral517
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace LeanLab.BHP1997.Task795

open Set MeasureTheory
open LeanLab.ChenDoubleSieve.Wu04Functional
open scoped BigOperators ENNReal

/-- P0069 pages 38 and 41. The printed budget applies to selected discarded
regions. Including every standard depth four term over Delta 2 with prime
cutoff one tenth would exceed that budget. -/
theorem delta2_blanket_envelope_integral_gt {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    (0.0005 : ℝ) <
      ∫ a in {a : Fin 4 → ℝ | Regions1209.standardOrder4 (1 / 10) a ∧
          Regions1209.delta2Region (a 0) (a 1)},
        ω ((1 - ∑ i, a i) / a 3) / (a 0 * a 1 * a 2 * a 3 ^ 2) := by
  let S : Set (Fin 4 → ℝ) := {a | Regions1209.standardOrder4 (1 / 10) a ∧
    Regions1209.delta2Region (a 0) (a 1)}
  let B : Set (Fin 4 → ℝ) := Icc ![0.174, 0.162, 0.132, 0.101] ![0.186, 0.173, 0.160, 0.130]
  let K : Set (Fin 4 → ℝ) := Icc ![0.16, 0.15, 0.1, 0.1] ![0.21, 0.18, 0.18, 0.18]
  let q (a : Fin 4 → ℝ) := (1 - ∑ i, a i) / a 3
  let p (a : Fin 4 → ℝ) := a 0 * a 1 * a 2 * a 3 ^ 2
  let f (a : Fin 4 → ℝ) := ω (q a) / p a
  have hSmeas : MeasurableSet S := by
    unfold S Regions1209.standardOrder4 Regions1209.delta2Region
    measurability
  have hBmeas : MeasurableSet B := isCompact_Icc.measurableSet
  have hBS : B ⊆ S := by
    intro a ha
    have h0 := And.intro (ha.1 (0 : Fin 4)) (ha.2 (0 : Fin 4))
    have h1 := And.intro (ha.1 (1 : Fin 4)) (ha.2 (1 : Fin 4))
    have h2 := And.intro (ha.1 (2 : Fin 4)) (ha.2 (2 : Fin 4))
    have h3 := And.intro (ha.1 (3 : Fin 4)) (ha.2 (3 : Fin 4))
    norm_num at h0 h1 h2 h3
    change Regions1209.standardOrder4 (1 / 10) a ∧ Regions1209.delta2Region (a 0) (a 1)
    unfold Regions1209.standardOrder4 Regions1209.delta2Region
    rcases h0 with ⟨h0lo, h0hi⟩
    rcases h1 with ⟨h1lo, h1hi⟩
    rcases h2 with ⟨h2lo, h2hi⟩
    rcases h3 with ⟨h3lo, h3hi⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  have hSK : S ⊆ K := by
    intro a ha
    obtain ⟨⟨_, h10, _, h2, h21, h3, h32⟩, hc, _, hs⟩ := ha
    constructor
    · intro i
      fin_cases i <;> norm_num <;> linarith
    · intro i
      fin_cases i <;> norm_num <;> linarith
  have hKlo (a : Fin 4 → ℝ) (ha : a ∈ K) :
      0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2 ∧ 0 < a 3 := by
    have h0 := ha.1 (0 : Fin 4)
    have h1 := ha.1 (1 : Fin 4)
    have h2 := ha.1 (2 : Fin 4)
    have h3 := ha.1 (3 : Fin 4)
    norm_num at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq (a : Fin 4 → ℝ) (ha : a ∈ K) : 1 ≤ q a := by
    have h0 := ha.2 (0 : Fin 4)
    have h1 := ha.2 (1 : Fin 4)
    have h2 := ha.2 (2 : Fin 4)
    have h3 := ha.2 (3 : Fin 4)
    norm_num at h0 h1 h2 h3
    unfold q
    have hs : (∑ i, a i) = a 0 + a 1 + a 2 + a 3 := by
      simp [Fin.sum_univ_succ]
      ring
    rw [le_div_iff₀ (hKlo a ha).2.2.2, hs]
    linarith
  have hp (a : Fin 4 → ℝ) (ha : a ∈ K) : 0 < p a := by
    obtain ⟨h0, h1, h2, h3⟩ := hKlo a ha
    unfold p
    positivity
  have hfcont : ContinuousOn f K := by
    have hqcont : ContinuousOn q K := by
      unfold q
      exact (by fun_prop : ContinuousOn (fun a : Fin 4 → ℝ => 1 - ∑ i, a i) K).div
        (by fun_prop) (fun a ha => (hKlo a ha).2.2.2.ne')
    unfold f
    exact (hω.1.comp hqcont (fun a ha => hq a ha)).div (by unfold p; fun_prop)
      (fun a ha => (hp a ha).ne')
  have hfint : IntegrableOn f S := (hfcont.integrableOn_compact isCompact_Icc).mono_set hSK
  have hfB (a : Fin 4 → ℝ) (ha : a ∈ B) : (5000 : ℝ) ≤ f a := by
    have hK := hSK (hBS ha)
    obtain ⟨h0, h1, h2, h3⟩ := hKlo a hK
    have hb0 := ha.2 (0 : Fin 4)
    have hb1 := ha.2 (1 : Fin 4)
    have hb2 := ha.2 (2 : Fin 4)
    have hb3 := ha.2 (3 : Fin 4)
    norm_num at hb0 hb1 hb2 hb3
    have hpupper : p a ≤ 0.0001 := by
      calc
        p a ≤ (0.186 : ℝ) * 0.173 * 0.16 * 0.13 ^ 2 := by
          unfold p
          gcongr <;> linarith
        _ ≤ _ := by norm_num
    unfold f
    apply (le_div_iff₀ (hp a hK)).2
    have hlow := LowerShortC165.buchstab_half_le hω (hq a hK)
    linarith
  have hBvol : volume B = ENNReal.ofReal 0.000000107184 := by
    rw [show B = Icc ![0.174, 0.162, 0.132, 0.101] ![0.186, 0.173, 0.160, 0.130] from rfl,
      Real.volume_Icc_pi]
    norm_num [Fin.prod_univ_succ, ← ENNReal.ofReal_mul]
  have hconst : (∫ _a in B, (5000 : ℝ)) = 0.00053592 := by
    norm_num [measureReal_def, hBvol]
  have hm₁ : (∫ _a in B, (5000 : ℝ)) ≤ ∫ a in B, f a :=
    setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
      (hfint.mono_set hBS) hBmeas hfB
  have hnonneg : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem hSmeas] with a ha
    have h := LowerShortC165.buchstab_half_le hω (hq a (hSK ha))
    exact div_nonneg (by linarith) (hp a (hSK ha)).le
  have hm₂ : (∫ a in B, f a) ≤ ∫ a in S, f a :=
    setIntegral_mono_set hfint hnonneg (Filter.Eventually.of_forall hBS)
  change 0.0005 < ∫ a in S, f a
  linarith

end LeanLab.BHP1997.Task795
