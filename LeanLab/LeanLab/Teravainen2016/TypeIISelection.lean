/-
Teräväinen, Section 11, page 47, Cases 1 and 3 after display 11.6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIISaving
import LeanLab.Teravainen2016.SieveStability

open scoped Topology

namespace LeanLab.Teravainen2016

/-- Case 1. The intermediate level is at most the chosen sieve level.
The linear and semilinear upper bounds on M give the respective lower bounds
on the intermediate level. -/
theorem typeII_case_one_cutoff_bounds {N M ρ θ ε : ℝ} (hN : 1 ≤ N) (hM : 0 < M)
    (hθ : θ ≤ 1 / 80 - ε) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hMlo : N ^ (1 - ρ - 2 * θ - ε ^ 2) ≤ M) :
    let D := N ^ (1 - 2 * θ - ε ^ 2) / M
    D ≤ N ^ ρ ∧
      (M ≤ N ^ ((3 : ℝ) / 4) → N ^ ((1 : ℝ) / 5) ≤ D) ∧
      (M ≤ N ^ (2 / 3 + ε ^ 2) → N ^ (1 / 3 - 2 * θ - 2 * ε ^ 2) ≤ D) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  dsimp only
  constructor
  · apply (div_le_iff₀ hM).mpr
    calc
      _ = N ^ ρ * N ^ (1 - ρ - 2 * θ - ε ^ 2) := by
        rw [← Real.rpow_add hN₀]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMlo (Real.rpow_nonneg hN₀.le _)
  constructor
  · intro hMhi
    apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ N ^ ((1 : ℝ) / 5) * N ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hMhi (Real.rpow_nonneg hN₀.le _)
      _ = N ^ ((1 : ℝ) / 5 + 3 / 4) := (Real.rpow_add hN₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN
        (by nlinarith only [hθ, mul_nonneg hε (sub_nonneg.mpr hε')])
  · intro hMhi
    apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ N ^ (1 / 3 - 2 * θ - 2 * ε ^ 2) * N ^ (2 / 3 + ε ^ 2) :=
        mul_le_mul_of_nonneg_left hMhi (Real.rpow_nonneg hN₀.le _)
      _ = _ := by rw [← Real.rpow_add hN₀]; congr 1; ring

/-- Case 1. Substituting the intermediate level in display 10.4
gives the two energy bounds of display 11.6. -/
theorem typeII_case_one_conditions {N M D₁ D₂ θ ε : ℝ} (hN : 0 < N)
    (hθ : θ ≤ 1 / 80 - ε)
    (hD₁lo : N ^ ((1 : ℝ) / 10) ≤ D₁)
    (hD₁ : D₁ ≤ N ^ (1 - 2 * θ - ε ^ 2) / M)
    (hD₁D₂ : D₁ * D₂ ^ 2 ≤ N ^ (1 - 4 * θ - 2 * ε ^ 2) /
      (N ^ (1 - 2 * θ - ε ^ 2) / M)) :
    TypeIIConditions N M D₁ D₂ θ ε := by
  refine ⟨hD₁, hD₁D₂.trans_eq ?_, hD₁lo, hθ⟩
  rw [div_div_eq_mul_div, mul_comm _ M, mul_div_assoc, ← Real.rpow_sub hN]
  congr 2
  ring

/-- Case 3. Taking the short factor to be one and the other factor to be
the full sieve level satisfies display 11.6. -/
theorem typeII_case_three_conditions {N M ρ θ ε : ℝ} (hN : 1 ≤ N)
    (hθ : θ ≤ 1 / 80 - ε) (hρlo : 1 / 10 ≤ ρ) (hρhi : ρ ≤ 1 / 2 - 2 * θ - ε ^ 2)
    (hMlo : N ^ ((1 : ℝ) / 2) ≤ M) (hMhi : M ≤ N ^ (1 - ρ - 2 * θ - ε ^ 2)) :
    TypeIIConditions N M (N ^ ρ) 1 θ ε := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hM : 0 < M := (Real.rpow_pos_of_pos hN₀ _).trans_le hMlo
  refine ⟨(le_div_iff₀ hM).mpr ?_, ?_, Real.rpow_le_rpow_of_exponent_le hN hρlo, hθ⟩
  · calc
      _ ≤ N ^ ρ * N ^ (1 - ρ - 2 * θ - ε ^ 2) :=
        mul_le_mul_of_nonneg_left hMhi (Real.rpow_nonneg hN₀.le _)
      _ = _ := by rw [← Real.rpow_add hN₀]; congr 1; ring
  · rw [one_pow, mul_one]
    calc
      _ ≤ N ^ (1 / 2 - 2 * θ - ε ^ 2) := Real.rpow_le_rpow_of_exponent_le hN hρhi
      _ = N ^ ((1 : ℝ) / 2) * N ^ (-2 * θ - ε ^ 2) := by
        rw [← Real.rpow_add hN₀]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMlo (Real.rpow_nonneg hN₀.le _)


/-- Case 2. At v and the second modulus factor both one, each term
inside the second Type II kernel is at most the inverse fourth root of N. -/
theorem typeII_case_two_kernel_bound {N R M D₁ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hMlo : N ^ ((1 : ℝ) / 2) ≤ M) (hMhi : M ≤ N ^ ((3 : ℝ) / 4))
    (hD₁ : 0 ≤ D₁) :
    R * N * D₁ *
      (1 / N ^ ((1 : ℝ) / 4) + 1 / M ^ ((1 : ℝ) / 2) + M / N +
        N ^ ((1 : ℝ) / 4) / (R * N) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) ≤
      R * N * D₁ * (2 * N ^ (-(1 : ℝ) / 8)) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hM₀ : 0 < M := (Real.rpow_pos_of_pos hN₀ _).trans_le hMlo
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hquarter : 0 < N ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hN₀ _
  have hre : 1 / N ^ ((1 : ℝ) / 4) = N ^ (-(1 : ℝ) / 4) := by
    rw [show -(1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_neg hN₀.le, one_div]
  have hMh : N ^ ((1 : ℝ) / 4) ≤ M ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul hN₀.le]
    exact Real.rpow_le_rpow (by positivity) hMlo (by norm_num)
  have ha := (one_div_le_one_div_of_le hquarter hMh).trans_eq hre
  have hb : M / N ≤ N ^ (-(1 : ℝ) / 4) := by
    apply (div_le_iff₀ hN₀).mpr
    rw [← Real.rpow_add_one hN₀.ne', show -(1 : ℝ) / 4 + 1 = 3 / 4 by norm_num]
    exact hMhi
  have hRN : N ≤ R * N := by nlinarith only [mul_le_mul_of_nonneg_right hR hN₀.le]
  have hRNh : N ^ ((1 : ℝ) / 2) ≤ (R * N) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow hN₀.le hRN (by norm_num)
  have hc : N ^ ((1 : ℝ) / 4) / (R * N) ^ ((1 : ℝ) / 2) ≤ N ^ (-(1 : ℝ) / 4) := by
    have h := div_le_div_of_nonneg_left hquarter.le (Real.rpow_pos_of_pos hN₀ _) hRNh
    rw [← Real.rpow_sub hN₀, show (1 : ℝ) / 4 - 1 / 2 = -1 / 4 by norm_num] at h
    exact h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (2 : ℝ) * N ^ (-(1 : ℝ) / 8) =
      (4 * N ^ (-(1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN₀.le,
      show (-(1 : ℝ) / 4) * (1 / 2) = -1 / 8 by norm_num, ← Real.sqrt_eq_rpow]
    norm_num]
  exact Real.rpow_le_rpow (by positivity) (by linarith only [hre, ha, hb, hc]) (by norm_num)

open Filter in
/-- Case 2 retains a power saving after including the natural logarithmic
powers from the kernel and frequency range. -/
theorem typeII_case_two_log_range_saving (C : ℕ) :
    ∃ N₀ : ℝ, ∀ N R M D₁ : ℝ, N₀ ≤ N → 1 ≤ R →
      R ≤ N ^ ((1 : ℝ) / 50) * Real.log N ^ C →
      N ^ ((1 : ℝ) / 2) ≤ M → M ≤ N ^ ((3 : ℝ) / 4) →
      0 ≤ D₁ → D₁ ≤ N ^ ((1 : ℝ) / 10) →
      (Real.log N) ^ 1000 * (R * N * D₁ *
        (1 / N ^ ((1 : ℝ) / 4) + 1 / M ^ ((1 : ℝ) / 2) + M / N +
          N ^ ((1 : ℝ) / 4) / (R * N) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ≤
        2 * N ^ ((999 : ℝ) / 1000) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_log_pow_le_rpow (1000 + C) (show (0 : ℝ) < 1 / 250 by norm_num))
  refine ⟨max 2 N₁, fun N R M D₁ hN hR hRcap hMlo hMhi hD₁ hD₁cap => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN₀ : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hG := typeII_case_two_kernel_bound (show 1 ≤ N by linarith) hR hMlo hMhi hD₁
  refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans ?_
  calc
    _ ≤ Real.log N ^ 1000 * ((N ^ ((1 : ℝ) / 50) * Real.log N ^ C) * N *
        N ^ ((1 : ℝ) / 10) * (2 * N ^ (-(1 : ℝ) / 8))) := by gcongr
    _ = 2 * Real.log N ^ (1000 + C) * N ^ ((199 : ℝ) / 200) := by
      have he : N ^ ((1 : ℝ) / 50) * N * N ^ ((1 : ℝ) / 10) * N ^ (-(1 : ℝ) / 8) =
          N ^ ((199 : ℝ) / 200) := by
        calc
          _ = N ^ ((1 : ℝ) / 50) * N ^ (1 : ℝ) * N ^ ((1 : ℝ) / 10) *
              N ^ (-(1 : ℝ) / 8) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
            norm_num
      rw [pow_add, ← he]
      ring
    _ ≤ 2 * N ^ ((1 : ℝ) / 250) * N ^ ((199 : ℝ) / 200) := by
      gcongr
      exact hN₁ N ((le_max_right _ _).trans hN)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hN₀]
      norm_num


/-- The sifting parameter in Case 1 has reciprocal below the exponent
used to choose the semilinear intermediate cutoff. -/
theorem typeII_case_one_sifting_exponent {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hθε : θ + ε ≤ 1 / 80) :
    1 / (1 / (1 / 3 - 2 * θ) + ε) ≤ 1 / 3 - 2 * θ - 2 * ε ^ 2 := by
  let a : ℝ := 1 / 3 - 2 * θ
  have haLo : (3 : ℝ) / 10 ≤ a := by dsimp [a]; linarith
  have haHi : a ≤ 1 / 3 := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hden : 0 < 1 + a * ε := by positivity
  change 1 / (1 / a + ε) ≤ a - 2 * ε ^ 2
  rw [show 1 / (1 / a + ε) = a / (1 + a * ε) by field_simp]
  apply (div_le_iff₀ hden).mpr
  have ha2 : (9 : ℝ) / 100 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haLo) ha.le]
  have hdenHi : 1 + a * ε ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right haHi hε]
  have hsmall : 2 * ε * (1 + a * ε) ≤ 1 / 20 := by
    calc
      _ ≤ 2 * ε * 2 := mul_le_mul_of_nonneg_left hdenHi (by positivity)
      _ ≤ _ := by linarith
  nlinarith only [mul_nonneg hε (sub_nonneg.mpr (hsmall.trans (by linarith : (1 : ℝ) / 20 ≤ a ^ 2)))]


/-- Both Section 11 sieve levels lie in the admissible exponent range
for Case 3. -/
theorem typeII_case_three_sieve_levels {θ ε : ℝ} (hθ : 0 ≤ θ)
    (hε : 0 ≤ ε) (hθε : θ + ε ≤ 1 / 80) :
    let ρ₁ := (1 / 2 : ℝ) * (1 - 4 * θ) - ε
    let ρ₂ := (3 / 7 : ℝ) * (1 - 4 * θ) - ε
    (1 / 10 ≤ ρ₁ ∧ ρ₁ ≤ 1 / 2 - 2 * θ - ε ^ 2) ∧
      (1 / 10 ≤ ρ₂ ∧ ρ₂ ≤ 1 / 2 - 2 * θ - ε ^ 2) := by
  dsimp only
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε (show 0 ≤ 1 - ε by linarith)]
  constructor
  · exact ⟨by linarith, by linarith only [hεsq]⟩
  · exact ⟨by linarith, by linarith only [hθ, hε, hθε, hεsq]⟩


open MeasureTheory intervalIntegral Filter in
/-- The Section 11 numerical inequality holds with the paper's parameter
curves for exponents arbitrarily close to one over eighty from below. -/
theorem sieveH_section11_parameters {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 80) :
    ∃ θ ε : ℝ, 0 < θ ∧ τ < θ ∧ 0 < ε ∧ θ ≤ 1 / 80 - ε ∧
      let ρ₁ := (1 / 2 : ℝ) * (1 - 4 * θ) - ε
      let ρ₂ := (3 / 7 : ℝ) * (1 - 4 * θ) - ε
      let σ := 1 / (1 / 3 - 2 * θ) + ε
      1 / 3 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < 1 / 2 ∧ 3 < σ ∧ σ < 4 ∧ SieveH ρ₁ ρ₂ σ := by
  let u (v : ℝ) := sieveClip 0 (1 / 1000) v
  let r₁ (v : ℝ) := 19 / 40 + 3 * u v
  let r₂ (v : ℝ) := 57 / 140 + 17 / 7 * u v
  let d (v : ℝ) := 37 / 120 + 4 * u v
  let s (v : ℝ) := 1 / d v + u v
  let gap (v : ℝ) := sieveLeftClosed (r₂ v) (s v) -
    (r₁ v)⁻¹ * stableSieveRightIntegral (s v) - 1 / (10 : ℝ) ^ 10
  have hu : Continuous u := by dsimp [u, sieveClip]; fun_prop
  have huB (v : ℝ) : 0 ≤ u v ∧ u v ≤ 1 / 1000 :=
    sieveClip_bounds (by norm_num : (0 : ℝ) ≤ 1 / 1000) _
  have h₁ : Continuous r₁ := continuous_const.add (continuous_const.mul hu)
  have h₂ : Continuous r₂ := continuous_const.add (continuous_const.mul hu)
  have hd : Continuous d := continuous_const.add (continuous_const.mul hu)
  have hd0 (v : ℝ) : 0 < d v := by dsimp [d]; linarith [(huB v).1]
  have hs : Continuous s := (continuous_const.div hd (fun v => (hd0 v).ne')).add hu
  have hslo (v : ℝ) : 3 < s v := by
    have h := (lt_div_iff₀ (hd0 v)).mpr
      (show 3 * d v < 1 by dsimp [d]; linarith [(huB v).2])
    dsimp only [s]
    linarith [(huB v).1]
  have hshi (v : ℝ) : s v < 7 / 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 37 / 120)
      (show (37 : ℝ) / 120 ≤ d v by dsimp [d]; linarith [(huB v).1])
    dsimp only [s]
    linarith [(huB v).2]
  have hr₁ (v : ℝ) : 0 < r₁ v := by dsimp [r₁]; linarith [(huB v).1]
  have hr₂ (v : ℝ) : 0 < r₂ v := by dsimp [r₂]; linarith [(huB v).1]
  have hprod (v : ℝ) : 1 < r₂ v * s v := by
    have h := mul_le_mul (show (57 : ℝ) / 140 ≤ r₂ v by dsimp [r₂]; linarith [(huB v).1])
      (hslo v).le (by norm_num) (hr₂ v).le
    linarith
  have hprodC : Continuous (fun v => r₂ v * s v) := h₂.mul hs
  have hsum : Continuous (fun v => Real.sqrt (r₂ v * s v) +
      Real.sqrt (r₂ v * s v - 1)) :=
    (Real.continuous_sqrt.comp hprodC).add (Real.continuous_sqrt.comp (hprodC.sub continuous_const))
  have hleft : Continuous (fun v => sieveLeftClosed (r₂ v) (s v)) := by
    unfold sieveLeftClosed
    refine (hsum.log (fun v => ?_)).div (Real.continuous_sqrt.comp h₂)
      (fun v => (Real.sqrt_pos.mpr (hr₂ v)).ne')
    exact (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith [hprod v]))
      (Real.sqrt_nonneg _)).ne'
  have hright : Continuous (fun v => (r₁ v)⁻¹ * stableSieveRightIntegral (s v)) :=
    (h₁.inv₀ (fun v => (hr₁ v).ne')).mul (continuous_stableSieveRightIntegral.comp hs)
  have hgapC : Continuous gap := (hleft.sub hright).sub continuous_const
  have hgap₀ : 0 < gap 0 := by
    have h₁₀ : r₁ 0 = 19 / 40 := by norm_num [r₁, u, sieveClip]
    have h₂₀ : r₂ 0 = 57 / 140 := by norm_num [r₂, u, sieveClip]
    have hs₀ : s 0 = 120 / 37 := by norm_num [s, d, u, sieveClip]
    dsimp only [gap]
    rw [h₁₀, h₂₀, hs₀, stableSieveRightIntegral_eq (by norm_num) (by norm_num)]
    have h := sieveH_theta_proved
    unfold SieveH at h
    rw [sieve_left_integral_eq (by norm_num) (by norm_num),
      general_sieve_right_substitution (by norm_num) (by norm_num)] at h
    norm_num at h ⊢
    linarith
  have hopen : IsOpen {v : ℝ | 0 < gap v} := isOpen_lt continuous_const hgapC
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hgap₀)
  let ε := min (δ / 2) (min (1 / 1000) ((1 / 80 - τ) / 4))
  let θ := 1 / 80 - 2 * ε
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεu : ε ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ (1 / 80 - τ) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hθτ : τ < θ := by dsimp [θ]; linarith
  have hue : u ε = ε := sieveClip_eq hε.le hεu
  have hr₁e : (1 / 2 : ℝ) * (1 - 4 * θ) - ε = r₁ ε := by
    dsimp only [θ, r₁]
    rw [hue]
    ring
  have hr₂e : (3 / 7 : ℝ) * (1 - 4 * θ) - ε = r₂ ε := by
    dsimp only [θ, r₂]
    rw [hue]
    ring
  have hse : 1 / (1 / 3 - 2 * θ) + ε = s ε := by
    dsimp only [θ, s, d]
    rw [hue, show (1 : ℝ) / 3 - 2 * (1 / 80 - 2 * ε) = 37 / 120 + 4 * ε by ring]
  refine ⟨θ, ε, hτ.trans hθτ, hθτ, hε, by dsimp [θ]; linarith, ?_⟩
  dsimp only
  rw [hr₁e, hr₂e, hse]
  refine ⟨by dsimp [r₂]; linarith [(huB ε).1],
    by dsimp [r₁, r₂]; linarith [(huB ε).1],
    by dsimp [r₁]; linarith [(huB ε).2],
    hslo ε, (hshi ε).trans (by norm_num), ?_⟩
  have hG : 0 < gap ε := hball (Metric.mem_ball.mpr (by
    simpa [Real.dist_eq, abs_of_pos hε] using hεδ))
  unfold gap at hG
  rw [stableSieveRightIntegral_eq (hslo ε).le (hshi ε).le] at hG
  unfold SieveH
  rw [sieve_left_integral_eq (hr₂ ε) (hprod ε),
    general_sieve_right_substitution (hslo ε).le (hshi ε).le]
  have he : (1 : ℝ) / (2 * r₁ ε) *
      (2 * ∫ u in (0 : ℝ)..generalSieveEndpoint (s ε), generalSieveRight (s ε) u) =
      (r₁ ε)⁻¹ * (∫ u in (0 : ℝ)..generalSieveEndpoint (s ε), generalSieveRight (s ε) u) := by
    field_simp
  rw [he]
  linarith

#print axioms typeII_case_one_cutoff_bounds
#print axioms typeII_case_one_conditions
#print axioms typeII_case_three_conditions
#print axioms typeII_case_two_kernel_bound
#print axioms typeII_case_two_log_range_saving
#print axioms typeII_case_one_sifting_exponent
#print axioms typeII_case_three_sieve_levels
#print axioms sieveH_section11_parameters

end LeanLab.Teravainen2016
