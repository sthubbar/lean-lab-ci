/-
P0029 page 27 display 7.8.
The off-rational term uses the inverse denominator budget of the full estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.DenominatorPower461
import LeanLab.BhowmikGrimmelt2026.MinorLogFive930

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- P0029 page 16 display 4.8 at a major rational of the ambient length.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem sphi_major_rational_log2_930 {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q : ℕ), 2 ≤ X → 1 ≤ q → (q : ℝ) ^ 2 ≤ X →
      ∀ (a : ℤ), Int.gcd a q = 1 → ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
      ∀ n ≤ X, ‖Sphi ϕ n α‖ ≤ C *
        ((X : ℝ) / Real.sqrt q + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 2 := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hϕ.compact hϕ.smooth (by simp)
  obtain ⟨C, hC, hv⟩ := leaf_vaughan_log2_feed1124
  let D : ℝ := max C 2
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right C 2)
  refine ⟨(2 * (L : ℝ)) * D, by positivity, ?_⟩
  intro X q hX hq hqX a ha α hα n hn
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hspos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hqroot : (q : ℝ) ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le hqX
  have hs : Real.sqrt ((X : ℝ) * q) ≤ (X : ℝ) / Real.sqrt q := by
    rw [le_div_iff₀ hspos, Real.sqrt_mul hX0, mul_assoc, Real.mul_self_sqrt hqpos.le]
    exact (mul_le_mul_of_nonneg_left hqroot (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hX0)
  let H : ℝ := (X : ℝ) / Real.sqrt q + (X : ℝ) ^ (4 / 5 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hpart (m : ℕ) (hm : m ≤ n) : ‖Ssum m α‖ ≤ (2 * D) * H * Real.log X ^ 2 := by
    by_cases hm2 : 2 ≤ m
    · have hmX : (m : ℝ) ≤ X := by exact_mod_cast hm.trans hn
      let V : ℝ := (m : ℝ) / Real.sqrt q + (m : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((m : ℝ) * q)
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hsmall : ‖Ssum m α‖ ≤ D * V * Real.log m ^ 2 := by
        by_cases hqm : q ≤ m
        · exact (hv m q hm2 hq hqm a ha α hα).trans (by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hV)
        · exact (vaughan_large_log2_feed1124 hm2 (le_of_not_ge hqm) α).trans (by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) hV)
      have hVbig : V ≤ 2 * H := by
        have h1 := div_le_div_of_nonneg_right hmX hspos.le
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hmX
          (by norm_num : (0 : ℝ) ≤ 4 / 5)
        have h3 := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmX hqpos.le)).trans hs
        dsimp only [V, H]
        linarith only [h1, h2, h3, Real.rpow_nonneg hX0 (4 / 5 : ℝ)]
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hlog := pow_le_pow_left₀ (Real.log_natCast_nonneg m)
        (Real.log_le_log hmpos hmX) 2
      calc
        _ ≤ D * V * Real.log m ^ 2 := hsmall
        _ ≤ D * (2 * H) * Real.log X ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVbig hD) hlog (sq_nonneg _)
            (mul_nonneg hD (mul_nonneg (by norm_num) hH))
        _ = _ := by ring
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [Ssum] <;> positivity
  calc
    _ ≤ (L : ℝ) * ((2 * D) * H * Real.log X ^ 2) :=
      Sphi_of_partial_bound261 hϕ hL (by positivity) hpart
    _ = _ := by dsimp only [H]; ring

/-- On a chosen major arc the continuous off-rational multiplier decays with the
ratio of the chosen denominator to the ambient denominator limit.
P0029 page 26 display 7.5. -/
theorem off_rational_ratio930 {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : ℕ} {R η α : ℝ}, 0 < (X : ℝ) → 1 ≤ R → 0 < η →
      10 * R ^ 2 ≤ X → R ^ 2 ≤ η * X →
      ∀ q ∈ Finset.Icc 1 ⌊R⌋₊,
      ∀ a ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun a => Int.gcd a q = 1),
      |α - (a : ℝ) / q| ≤ R / ((q : ℝ) * X) →
      ‖nearContinuous432 G X R η α -
        continuousModel405 G R (fun r => η * X * r / R) α‖ ≤ D * ((q : ℝ) / R) := by
  classical
  obtain ⟨D, hD, hb⟩ := denominator_off_sum_decay461 hG 1 zero_le_one
  refine ⟨D, hD, ?_⟩
  intro X R η α hXp hR hη hscale hK q hq a ha hclose
  have hRp : 0 < R := by linarith
  have hsep : 2 * R ^ 2 < X := by nlinarith [sq_pos_of_pos hRp]
  have hqn := Finset.mem_Icc.mp hq
  have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨b, hbq, hcop, k, heq⟩ :=
    reduced_residue_of_int (by omega : 0 < q) (Finset.mem_filter.mp ha).2
  let p₀ : Σ _ : ℕ, ℕ := ⟨q, b⟩
  have hp₀ : p₀ ∈ reducedPairs ⌊R⌋₊ :=
    (mem_reducedPairs _ _).mpr ⟨hqn.1, hqn.2, hbq, hcop⟩
  have hd : α - (a : ℝ) / q = (α - (b : ℝ) / q) + ((-k : ℤ) : ℝ) := by
    rw [heq, Int.cast_neg]
    ring
  have hnear : nearContinuous432 G X R η α =
      centeredFourier405 G (η * X * p₀.1 / R) (α - p₀.2 / p₀.1) := by
    rw [nearContinuous_eq432 hXp hRp.le hsep hq ha hclose, hd, centeredFourier_add_int432]
  have hc : (p₀.1 : ℝ) * intDist (α - p₀.2 / p₀.1) ≤ R / X := by
    have hl : intDist (α - (b : ℝ) / q) ≤ |α - (a : ℝ) / q| := by
      convert intDist_le_abs_sub (α - (b : ℝ) / q) k using 1
      congr 1
      linarith only [heq]
    change (q : ℝ) * intDist (α - (b : ℝ) / q) ≤ _
    calc
      _ ≤ (q : ℝ) * (R / ((q : ℝ) * X)) :=
        mul_le_mul_of_nonneg_left (hl.trans hclose) hqp.le
      _ = _ := by field_simp
  let A (p : Σ _ : ℕ, ℕ) : ℂ := centeredFourier405 G
    (η * X * p.1 / R) (α - p.2 / p.1)
  have hmodel : continuousModel405 G R (fun r => η * X * r / R) α =
      (∑ p ∈ (reducedPairs ⌊R⌋₊).erase p₀, A p) + A p₀ := by
    rw [Finset.sum_erase_add _ _ hp₀]
    exact (sum_reducedPairs ⌊R⌋₊ (fun q a => centeredFourier405 G
      (η * X * q / R) (α - a / q))).symm
  rw [hmodel, show nearContinuous432 G X R η α = A p₀ from hnear,
    show A p₀ - ((∑ p ∈ (reducedPairs ⌊R⌋₊).erase p₀, A p) + A p₀) =
      -(∑ p ∈ (reducedPairs ⌊R⌋₊).erase p₀, A p) by abel, norm_neg]
  simpa only [A, Real.rpow_one] using hb R X η α hR hXp hη hscale hK p₀ hp₀ hc

/-- The continuous off-rational major coefficient fits the same power budget
as the minor arcs. P0029 page 27 display 7.8.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem off_rational_minor_budget930 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖offRational432 ϕ G X N ϑ η‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  classical
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hϕ.compact hϕ.smooth (by simp)
  obtain ⟨C, hC, hS⟩ := sphi_major_rational_log2_930 hϕ
  obtain ⟨D, hD, hOff⟩ := off_rational_ratio930 hG
  refine ⟨192 * (C * D) ^ 2 * (L : ℝ) ^ 2, by positivity, ?_⟩
  intro X hX η hη hη1 hscale
  let R : ℝ := (X : ℝ) ^ ϑ
  let A (α : ℝ) : ℂ := nearContinuous432 G X R η α -
    continuousModel405 G R (fun q => η * X * q / R) α
  let W : ℝ → ℂ := (Set.Icc (0 : ℝ) 1 ∩ {α | MajorArc X R α}).indicator A
  let U : ℝ := C * D * ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 2
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXp : (0 : ℝ) < X := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hX1 hϑ.le
  have hRp : 0 < R := by linarith
  have hScaleX : 10 * R ^ 2 ≤ (X : ℝ) :=
    hscale.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hη1 hXp.le)
  have hScaleη : R ^ 2 ≤ η * X := by nlinarith only [hscale, sq_nonneg R]
  have hRX : R ≤ (X : ℝ) := by nlinarith [sq_nonneg (R - 1)]
  have hW : Measurable W :=
    ((measurable_nearContinuous432 hG X R η).sub
      (measurable_continuousModel405 hG R _)).indicator
      (measurableSet_Icc.inter (measurableSet_majorArc84 X R))
  have hloc (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1 ∩ {α | MajorArc X R α}) :
      ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ R ∧ Int.gcd a q = 1 ∧
        |α - a / q| < 1 / (q : ℝ) ^ 2 ∧ ‖A α‖ ≤ D * ((q : ℝ) / R) := by
    obtain ⟨q, hq, a, ha, hclose⟩ := majorArc_center_in_sum525 hXp hRX hα.1 hα.2
    have hqn := Finset.mem_Icc.mp hq
    have hqR := (Nat.le_floor_iff hRp.le).mp hqn.2
    have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hprod : R * (q : ℝ) < X := by
      have hh := mul_le_mul_of_nonneg_left hqR hRp.le
      nlinarith only [hh, hScaleX, sq_pos_of_pos hRp]
    have hrad : R / ((q : ℝ) * X) < 1 / (q : ℝ) ^ 2 := by
      apply (div_lt_div_iff₀ (mul_pos hqp hXp) (sq_pos_of_pos hqp)).mpr
      nlinarith only [mul_lt_mul_of_pos_right hprod hqp]
    exact ⟨q, a, hqn.1, hqR, (Finset.mem_filter.mp ha).2, hclose.trans_lt hrad,
      hOff hXp hR1 hη hScaleX hScaleη q hq a ha hclose⟩
  have hWB (α : ℝ) : ‖W α‖ ≤ D := by
    by_cases ha : α ∈ Set.Icc (0 : ℝ) 1 ∩ {α | MajorArc X R α}
    · obtain ⟨q, _, _, hqR, _, _, hA⟩ := hloc α ha
      simp only [W, Set.indicator_of_mem ha]
      exact hA.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left ((div_le_one hRp).mpr hqR) hD.le)
    · simp only [W, Set.indicator_of_notMem ha, norm_zero]
      exact hD.le
  have hprod (n : ℕ) (hn : n ≤ X) (α : ℝ) : ‖Sphi ϕ n α‖ * ‖W α‖ ≤ U := by
    by_cases ha : α ∈ Set.Icc (0 : ℝ) 1 ∩ {α | MajorArc X R α}
    · obtain ⟨q, a, hq, hqR, hcop, hclose, hA⟩ := hloc α ha
      have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hqX : (q : ℝ) ^ 2 ≤ X := by
        have hh := pow_le_pow_left₀ hqp.le hqR 2
        nlinarith only [hh, hScaleX, sq_nonneg R]
      have hratio : (q : ℝ) / R ≤ 1 := (div_le_one hRp).mpr hqR
      have hsq : (q : ℝ) / Real.sqrt q = Real.sqrt q := by
        exact (div_eq_iff (Real.sqrt_pos.2 hqp).ne').mpr (Real.mul_self_sqrt hqp.le).symm
      have hsR : Real.sqrt R / R = 1 / Real.sqrt R := by
        rw [div_eq_div_iff hRp.ne' (Real.sqrt_pos.2 hRp).ne', Real.mul_self_sqrt hRp.le, one_mul]
      have hfirst : ((q : ℝ) / R) * ((X : ℝ) / Real.sqrt q) ≤ (X : ℝ) / Real.sqrt R := by
        calc
          _ = (X : ℝ) * (((q : ℝ) / Real.sqrt q) / R) := by ring
          _ ≤ (X : ℝ) * (Real.sqrt R / R) := by
            rw [hsq]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hqR) hRp.le) hXp.le
          _ = _ := by
            rw [hsR]
            exact (div_eq_mul_one_div _ _).symm
      have hsecond : ((q : ℝ) / R) * (X : ℝ) ^ (4 / 5 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio
          (Real.rpow_nonneg hXp.le (4 / 5 : ℝ))
      have hsum : ((q : ℝ) / R) * ((X : ℝ) / Real.sqrt q + (X : ℝ) ^ (4 / 5 : ℝ)) ≤
          (X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ) := by
        rw [mul_add]
        exact add_le_add hfirst hsecond
      simp only [W, Set.indicator_of_mem ha]
      calc
        _ ≤ (C * ((X : ℝ) / Real.sqrt q + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 2) *
            (D * ((q : ℝ) / R)) :=
          mul_le_mul (hS X q hX hq hqX a hcop α hclose n hn) hA (norm_nonneg _) (by positivity)
        _ = (C * D * Real.log X ^ 2) *
            (((q : ℝ) / R) * ((X : ℝ) / Real.sqrt q + (X : ℝ) ^ (4 / 5 : ℝ))) := by ring
        _ ≤ U := by
          convert mul_le_mul_of_nonneg_left hsum
            (by positivity : 0 ≤ C * D * Real.log X ^ 2) using 1 <;> dsimp only [U] <;> ring
    · simp only [W, Set.indicator_of_notMem ha, norm_zero, mul_zero]
      dsimp [U]
      positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hfit := weighted_product_family930 hϕ hL hX hW hD.le hU hWB hprod
  have heq (N : ℕ) :
      (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * W α * ee (-(N * α))) =
        offRational432 ϕ G X N ϑ η := by
    rw [offRational_eq_integral432 hϕ hG hX N ϑ hϑ hη hη1 hscale]
    apply intervalIntegral.integral_congr
    intro α hα
    have hαI : α ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hα
    by_cases hm : MajorArc X R α <;> simp [W, A, R, Set.indicator, hαI, hm]
  simp only [heq] at hfit
  have hA2 : ((X : ℝ) / Real.sqrt R) ^ 2 = (X : ℝ) ^ 2 / R := by
    rw [div_pow, Real.sq_sqrt hRp.le]
  have hD2 : ((X : ℝ) ^ (4 / 5 : ℝ)) ^ 2 = (X : ℝ) ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
    norm_num
  have hsq : ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ)) ^ 2 ≤
      2 * ((X : ℝ) ^ 2 / R + (X : ℝ) ^ (8 / 5 : ℝ)) := by
    rw [← hA2, ← hD2]
    nlinarith only [sq_nonneg ((X : ℝ) / Real.sqrt R - (X : ℝ) ^ (4 / 5 : ℝ))]
  calc
    _ ≤ 96 * U ^ 2 * (L : ℝ) ^ 2 * X * Real.log X := hfit
    _ = 96 * (C * D) ^ 2 * (L : ℝ) ^ 2 *
        ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ)) ^ 2 * X * Real.log X ^ 5 := by
      dsimp only [U]
      ring
    _ ≤ 96 * (C * D) ^ 2 * (L : ℝ) ^ 2 *
        (2 * ((X : ℝ) ^ 2 / R + (X : ℝ) ^ (8 / 5 : ℝ))) * X * Real.log X ^ 5 := by
      gcongr
    _ = (192 * (C * D) ^ 2 * (L : ℝ) ^ 2) *
        (((X : ℝ) ^ 2 / R + (X : ℝ) ^ (8 / 5 : ℝ)) * (X : ℝ)) * Real.log X ^ 5 := by ring
    _ = _ := by
      dsimp only [R]
      rw [split_leaf_power_identity X hX ϑ]
      ring

/-- The squared major coefficient is controlled by the central, alias and off-rational terms. -/
private theorem major_budget_arithmetic930 {major central aliasEnergy selectedEnergy tail
    continuousEnergy offEnergy B Cc Co Ca Cs : ℝ}
    (hB : 0 ≤ B) (hCc : 0 ≤ Cc) (hCa : 0 ≤ Ca)
    (hmajor : major ≤ 2 * (central + tail))
    (htail : tail ≤ 2 * (aliasEnergy + continuousEnergy))
    (hcontinuous : continuousEnergy ≤ 2 * (selectedEnergy + offEnergy))
    (hc : central ≤ Cc * B) (ho : offEnergy ≤ Co * B)
    (ha : aliasEnergy ≤ 16 * Ca * B) (hs : selectedEnergy ≤ 16 * Cs * B) :
    major ≤ 8 * (Cc + Co + 16 * Ca + 16 * Cs) * B := by
  calc
    major ≤ 2 * central + 4 * aliasEnergy + 8 * selectedEnergy + 8 * offEnergy := by
      linarith only [hmajor, htail, hcontinuous]
    _ ≤ 2 * (Cc * B) + 4 * (16 * Ca * B) + 8 * (16 * Cs * B) + 8 * (Co * B) := by
      gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hCc hB, mul_nonneg hCa hB]

/-- The actual major arc family fits the combined budget in P0029 page 27 display 7.8.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem major_family_combined930 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖majorError150 ϕ G X N ϑ η‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ) + η ^ 4) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨Cc, hCc, hc⟩ := major_core_family525 hϕ hG ϑ hϑ hϑ'
  obtain ⟨Co, hCo, ho⟩ := off_rational_minor_budget930 hϕ hG ϑ hϑ
  obtain ⟨Ca, hCa, ha⟩ := alias_family405 hϕ hG ϑ hϑ
  obtain ⟨Cs, hCs, hs⟩ := central_alias_family432 hϕ hG ϑ hϑ
  let C : ℝ := 8 * (Cc + Co + 16 * Ca + 16 * Cs)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X hX η hη hη1 hscale
  let s := Finset.Icc 1 X
  let M (N : ℕ) := majorError150 ϕ G X N ϑ η
  let K (N : ℕ) := majorCore328 ϕ G X N ϑ η
  let A (N : ℕ) := aliasCoefficient405 ϕ G X N ϑ η
  let S (N : ℕ) := centralAlias432 ϕ G X N ϑ η
  let Q (N : ℕ) := offRational432 ϕ G X N ϑ η
  let T (N : ℕ) := majorTail328 ϕ G X N ϑ η
  let F (N : ℕ) := continuousTail405 ϕ G X N ϑ η
  have h₁ := coefficient_split525 s M K
  have h₂ := coefficient_split525 s T A
  have h₃ := coefficient_split525 s F S
  change _ ≤ 2 * ((_ : ℝ) + ∑ N ∈ s, ‖T N‖ ^ 2) at h₁
  change _ ≤ 2 * ((_ : ℝ) + ∑ N ∈ s, ‖F N‖ ^ 2) at h₂
  change _ ≤ 2 * ((_ : ℝ) + ∑ N ∈ s, ‖Q N‖ ^ 2) at h₃
  let P : ℝ := ((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)
  let B : ℝ := (P + η ^ 4) * (X : ℝ) ^ 3 * Real.log X ^ 5
  have hB : 0 ≤ B := by dsimp [B, P]; positivity
  have hminor : P * (X : ℝ) ^ 3 * Real.log X ^ 5 ≤ B := by
    dsimp only [B]
    gcongr <;> exact le_add_of_nonneg_right (by positivity)
  have hmajor : η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 ≤ B := by
    dsimp only [B]
    gcongr <;> exact le_add_of_nonneg_left (by dsimp [P]; positivity)
  have hc' : (∑ N ∈ s, ‖K N‖ ^ 2) ≤ Cc * B := by
    calc
      _ ≤ Cc * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := hc X hX η hη hη1 hscale
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmajor hCc
  have ho' : (∑ N ∈ s, ‖Q N‖ ^ 2) ≤ Co * B := by
    calc
      _ ≤ Co * P * (X : ℝ) ^ 3 * Real.log X ^ 5 := ho X hX η hη hη1 hscale
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hminor hCo
  have hlog (d : ℝ) (hd : 0 ≤ d) :
      d * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ≤ 16 * d * B := by
    calc
      _ ≤ d * η ^ 4 * (X : ℝ) ^ 3 * (16 * Real.log X ^ 5) :=
        mul_le_mul_of_nonneg_left (log_le_sixteen_log5_525 hX) (by positivity)
      _ = 16 * d * (η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmajor (by positivity)
  have ha' : (∑ N ∈ s, ‖A N‖ ^ 2) ≤ 16 * Ca * B :=
    (ha X hX η hη hscale).trans (hlog Ca hCa)
  have hs' : (∑ N ∈ s, ‖S N‖ ^ 2) ≤ 16 * Cs * B :=
    (hs X hX η hη hη1 hscale).trans (hlog Cs hCs)
  have hsum : (∑ N ∈ s, ‖M N‖ ^ 2) ≤ C * B :=
    major_budget_arithmetic930 hB hCc hCa h₁ h₂ h₃ hc' ho' ha' hs'
  simpa only [M, s, B, P, mul_assoc] using hsum

/-- P0029 page 27 display 7.8 with the same prime smoothing at each cutoff.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem lemma73_combined930 : Lemma73 := by
  intro ϕ G hϕ hG ϑ hϑ hϑ'
  obtain ⟨C, hC, hc⟩ := major_family_combined930 hϕ hG ϑ hϑ hϑ'
  obtain ⟨D, hD, hd⟩ := minor_family150 hϕ hG ϑ hϑ hϑ'
  refine ⟨2 * (C + D), ?_⟩
  intro X hX η hη hη1 hscale
  let E (N : ℕ) : ℂ := (rphi ϕ N : ℂ) - ∫ α in (0 : ℝ)..1,
    Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (fun q => η * X * q / (X : ℝ) ^ ϑ) α *
      ee (-(N * α))
  let s := Finset.Icc 1 X
  let M (N : ℕ) := majorError150 ϕ G X N ϑ η
  let m (N : ℕ) := minorError150 ϕ G X N ϑ η
  have hep (N : ℕ) : E N - M N = m N := by
    dsimp only [E, M, m]
    rw [error_split150 hG hX N ϑ hη]
    abel
  have hsplit := coefficient_split525 s E M
  simp only [hep] at hsplit
  let P : ℝ := ((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)
  let B : ℝ := (P + η ^ 4) * (X : ℝ) ^ 3 * Real.log X ^ 5
  have hminor : P * (X : ℝ) ^ 3 * Real.log X ^ 5 ≤ B := by
    dsimp only [B]
    gcongr <;> exact le_add_of_nonneg_right (by positivity)
  have hM : (∑ N ∈ s, ‖M N‖ ^ 2) ≤ C * B := by
    simpa only [B, P, M, s, mul_assoc] using hc X hX η hη hη1 hscale
  have hm : (∑ N ∈ s, ‖m N‖ ^ 2) ≤ D * B := by
    calc
      _ ≤ D * P * (X : ℝ) ^ 3 * Real.log X ^ 5 := hd X hX η hη hη1 hscale
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hminor hD
  have hsum : (∑ N ∈ s, ‖E N‖ ^ 2) ≤ (2 * (C + D)) * B :=
    hsplit.trans ((mul_le_mul_of_nonneg_left (add_le_add hM hm)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  simpa only [E, s, B, P, mul_assoc] using hsum

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.sphi_major_rational_log2_930
#print axioms LeanLab.BhowmikGrimmelt2026.off_rational_ratio930

#print axioms LeanLab.BhowmikGrimmelt2026.off_rational_minor_budget930
#print axioms LeanLab.BhowmikGrimmelt2026.major_budget_arithmetic930
#print axioms LeanLab.BhowmikGrimmelt2026.major_family_combined930
#print axioms LeanLab.BhowmikGrimmelt2026.lemma73_combined930
