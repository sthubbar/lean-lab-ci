import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import LeanLab.Linnik.ExplicitFormula.Page
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-- LEAF CITED. Khale, Theorem 1.1 display 1.2, and Ford's zeta region
as quoted in Khale display 1.1. The primitive modulus two case is empty.
The denominator uses a common absolute constant and is weakened by log two. -/
theorem leaf_high_height_zero_free :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| →
        ρ.re ≤ 1 - a / (Real.log (2 * (q : ℝ)) +
          Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  sorry

/-- Elementary bound: the logarithm of `Real.log y` grows slower than any
positive power of `Real.log y`. -/
private theorem log_log_le_rpow_quarter_k7q2 {C : ℝ} (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop,
      Real.log (Real.log y) ≤ C * Real.log y ^ (3 / 4 : ℝ) := by
  have hO := (isLittleO_log_rpow_atTop (r := (3 / 4 : ℝ)) (by norm_num)).bound hC
  filter_upwards [Real.tendsto_log_atTop.eventually hO,
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))] with y hy hu
  have hlogy : 0 ≤ Real.log y := by linarith
  have hloglog : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hu
  have hpow : 0 ≤ Real.log y ^ (3 / 4 : ℝ) := Real.rpow_nonneg hlogy _
  rw [Real.norm_of_nonneg hloglog, Real.norm_of_nonneg hpow] at hy
  exact hy

/-- LEAF EASY. A polylogarithmic range for the modulus contributes a
logarithm of a logarithm to the zero-free denominator. -/
theorem leaf_conductor_log_budget (B K : ℝ) (hB : 0 < B) (hK : 1 ≤ K) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ Real.log y ^ (B + 1) →
      Real.log (K * q) ≤ Real.log y ^ (3 / 4 : ℝ) := by
  have hBH : 0 < B + 1 := by linarith
  have hC : 0 < 1 / (2 * (B + 1)) := by positivity
  have hLogLog := log_log_le_rpow_quarter_k7q2 hC
  have hGrow : ∀ᶠ y : ℝ in atTop,
      2 * |Real.log K| ≤ Real.log y ^ (3 / 4 : ℝ) := by
    have hpow : Tendsto (fun y : ℝ => Real.log y ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        Real.tendsto_log_atTop
    exact hpow.eventually (eventually_ge_atTop (2 * |Real.log K|))
  filter_upwards [hLogLog, hGrow,
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))] with y hLL hKbudget hu
  intro q hq1 hq
  have hlogypos : 0 < Real.log y := by linarith
  have hqpos : 0 < q := by linarith
  have hKpos : 0 < K := by linarith
  have hlogq : Real.log q ≤ (B + 1) * Real.log (Real.log y) := by
    calc Real.log q ≤ Real.log (Real.log y ^ (B + 1)) :=
          Real.log_le_log hqpos hq
      _ = (B + 1) * Real.log (Real.log y) := Real.log_rpow hlogypos _
  have hlogmult : Real.log (K * q) = Real.log K + Real.log q := by
    rw [Real.log_mul (ne_of_gt hKpos) (ne_of_gt hqpos)]
  have hBound1 : (B + 1) * Real.log (Real.log y) ≤
      (1 / 2) * Real.log y ^ (3 / 4 : ℝ) := by
    calc (B + 1) * Real.log (Real.log y)
        ≤ (B + 1) * ((1 / (2 * (B + 1))) * Real.log y ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLL hBH.le
      _ = (1 / 2) * Real.log y ^ (3 / 4 : ℝ) := by
          field_simp [hBH.ne']
  have hKle : Real.log K ≤ (1 / 2) * Real.log y ^ (3 / 4 : ℝ) := by
    have hKleAbs : Real.log K ≤ |Real.log K| := le_abs_self _
    linarith
  rw [hlogmult]
  linarith

/-- LEAF MEDIUM. The Vinogradov Korobov height term up to height y is
eventually at most the three quarters power of log y. -/
theorem leaf_height_log_budget :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℝ, 10 ≤ t → t ≤ y →
      Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) ≤
        Real.log y ^ (3 / 4 : ℝ) := by
  have hAsym := eventually_logpow_le (1 / 12) (1 / 3) 1 (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually hAsym] with y hy
  intro t ht hty
  have ht0 : 0 < t := by linarith
  have hLog := Real.log_le_log ht0 hty
  have hLogOne : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  have hLogPos := zero_lt_one.trans_le hLogOne
  have hyLogPos := hLogPos.trans_le hLog
  have hFirst := Real.rpow_le_rpow hLogPos.le hLog (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hSecond := Real.rpow_le_rpow (Real.log_nonneg hLogOne)
    (Real.log_le_log hLogPos hLog) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hyAsym : Real.log (Real.log y) ^ (1 / 3 : ℝ) ≤ Real.log y ^ (1 / 12 : ℝ) :=
    by simpa only [one_mul] using hy
  calc
    _ ≤ Real.log y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 12 : ℝ) :=
      mul_le_mul hFirst (hSecond.trans hyAsym)
        (Real.rpow_nonneg (Real.log_nonneg hLogOne) _) (Real.rpow_nonneg hyLogPos.le _)
    _ = _ := by
      rw [← Real.rpow_add hyLogPos]
      congr 1
      norm_num

/-- CONDITIONAL on the large-height zero-free region and the conductor budget.
Use the bounded-height classical region with Siegel's theorem and
the existing zeta zero-free box. -/
theorem zero_free_log_power_from_leaves (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  let δ : ℝ := 1 / (2 * (B + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, ha, hHigh⟩ := leaf_high_height_zero_free
  obtain ⟨s, hs, hLow⟩ := zero_free_siegel δ hδ
  obtain ⟨b, hb, hZeta⟩ := LeanLab.Linnik.ExplicitFormula.page_zeta_box
  let K : ℝ := 26 * Z
  have hK : 2 ≤ K := by dsimp [K]; linarith [one_le_Z]
  let c : ℝ := min (a / 2) (min s (b / Real.log 10))
  have hc : 0 < c := by
    have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    exact lt_min (by positivity) (lt_min hs (by positivity))
  refine ⟨c, hc, ?_⟩
  filter_upwards [leaf_conductor_log_budget B K hB (by linarith),
    leaf_height_log_budget, (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))] with y hCon hHeight hL
  intro q _ hq χ hχ ρ hρ hβ0 hβ1 hγ
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLy : 0 < Real.log y := by linarith
  have hLpow : 0 < Real.log y ^ (3 / 4 : ℝ) := by positivity
  have hsC : c ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  by_cases hTall : 10 ≤ |ρ.im|
  · have hlogt : 1 < Real.log |ρ.im| := by
      rw [← Real.log_exp 1]
      apply Real.log_lt_log (Real.exp_pos _)
      linarith [Real.exp_one_lt_d9]
    have hTnonneg : 0 ≤ Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) := by
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (Real.log_nonneg hlogt.le) _)
    have hqlog : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
    have hMon : Real.log (2 * (q : ℝ)) ≤ Real.log (K * (q : ℝ)) := by
      apply Real.log_le_log (by linarith)
      exact mul_le_mul_of_nonneg_right hK (by linarith)
    have hDen : Real.log (2 * (q : ℝ)) +
        Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) ≤
          2 * Real.log y ^ (3 / 4 : ℝ) := by
      linarith [hMon.trans (hCon q hq1 hq), hHeight |ρ.im| hTall hγ]
    have hRatio : c / Real.log y ^ (3 / 4 : ℝ) ≤
        a / (Real.log (2 * (q : ℝ)) +
          Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
      calc
        _ ≤ (a / 2) / Real.log y ^ (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hLpow.le
        _ = a / (2 * Real.log y ^ (3 / 4 : ℝ)) := by rw [div_div]
        _ ≤ _ := div_le_div_of_nonneg_left ha.le (by linarith) hDen
    linarith [hHigh q χ hχ ρ hρ hβ0 hβ1 hTall]
  · have hShort : |ρ.im| ≤ 10 := le_of_lt (lt_of_not_ge hTall)
    by_cases hPrincipal : χ = 1
    · have hqeq : q = 1 := by
        rw [DirichletCharacter.isPrimitive_def, hPrincipal, DirichletCharacter.conductor_one] at hχ
        exact hχ.symm
      subst q
      rw [DirichletCharacter.LFunction_modOne_eq] at hρ
      have hz : ρ.re < 1 - b / Real.log 10 := by
        by_contra! h
        exact hZeta (T := 10) (by norm_num) ρ h hShort hρ
      have hOne : (1 : ℝ) ≤ Real.log y ^ (3 / 4 : ℝ) := by
        simpa only [Real.one_rpow] using
          (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL
            (by norm_num : (0 : ℝ) ≤ 3 / 4))
      have hcB : c ≤ b / Real.log 10 := (min_le_right _ _).trans (min_le_right _ _)
      have hRatio : c / Real.log y ^ (3 / 4 : ℝ) ≤ b / Real.log 10 :=
        (div_le_self hc.le hOne).trans hcB
      linarith
    · have hBt : Real.log (Bt q ρ.im) ≤ Real.log y ^ (3 / 4 : ℝ) := by
        apply le_trans _ (hCon q hq1 hq)
        apply Real.log_le_log (lt_trans zero_lt_one (one_lt_Bt ρ.im))
        calc
          Bt q ρ.im = (2 * (|ρ.im| + 3)) * ((q : ℝ) * Z) := by unfold Bt; ring
          _ ≤ 26 * ((q : ℝ) * Z) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith [one_le_Z]))
          _ = K * (q : ℝ) := by dsimp [K]; ring
      have hClassical : c / Real.log y ^ (3 / 4 : ℝ) ≤ s / Real.log (Bt q ρ.im) :=
        (div_le_div_of_nonneg_right hsC hLpow.le).trans
          (div_le_div_of_nonneg_left hs.le (Real.log_pos (one_lt_Bt ρ.im)) hBt)
      have hPower : (Real.log y) ^ (-(1 / 2) : ℝ) ≤ (q : ℝ) ^ (-δ) := by
        have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < q by linarith) hq
          (neg_nonpos.mpr hδ.le)
        rw [← Real.rpow_mul hLy.le] at h
        have he : (B + 1) * (-δ) = -(1 / 2 : ℝ) := by
          dsimp [δ]
          have hne : B + 1 ≠ 0 := by linarith
          field_simp [hne]
        simpa only [he] using h
      have hExceptional : c / Real.log y ^ (3 / 4 : ℝ) ≤ s * (q : ℝ) ^ (-δ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hLy.le]
        exact mul_le_mul hsC ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num)).trans hPower)
          (Real.rpow_nonneg hLy.le _) hs.le
      linarith [hLow q χ hPrincipal ρ hρ, le_min hClassical hExceptional]

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
