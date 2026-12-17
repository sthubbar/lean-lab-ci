import LeanLab.KumchevLiu2007.ThetaZeroDensity749

/-!
Zero density arithmetic for the square mean in P0088 page 5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Set

/-- Montgomery's two bounds and Huxley's central bound have a uniform
envelope with density exponent sixty-one twenty-fifths. The low part follows
from the total zero count. The estimates themselves are premises. -/
theorem square_zero_density_envelope {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D) (N : ℝ → ℝ)
    (hLow : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), N σ ≤ D * R)
    (hMontLow : ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4), N σ ≤ D * R ^ (3 * (1 - σ) / (2 - σ)))
    (hHuxley : ∀ σ ∈ Icc (3 / 4 : ℝ) (5 / 6),
      N σ ≤ D * R ^ (12 / 5 * (1 - σ) + 1 / 150))
    (hMontHigh : ∀ σ ∈ Icc (5 / 6 : ℝ) 1, N σ ≤ D * R ^ (2 * (1 - σ) / σ))
    (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    N σ ≤ D * R ^ (61 / 25 * (1 - σ)) := by
  obtain ⟨hσ₀, hσ₁⟩ := hσ
  have hMono {a b : ℝ} (hab : a ≤ b) : D * R ^ a ≤ D * R ^ b :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hab) hD
  by_cases hlo : σ ≤ 1 / 2
  · calc
      N σ ≤ D * R := hLow σ ⟨hσ₀, hlo⟩
      _ = D * R ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ _ := hMono (by linarith)
  have hlo' : 1 / 2 ≤ σ := le_of_not_ge hlo
  by_cases hm : σ ≤ 3 / 4
  · apply (hMontLow σ ⟨hlo', hm⟩).trans
    apply hMono
    have hratio : 3 / (2 - σ) ≤ (61 / 25 : ℝ) := by
      apply (div_le_iff₀ (by linarith : 0 < 2 - σ)).mpr
      linarith
    calc
      _ = (3 / (2 - σ)) * (1 - σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hσ₁)
  have hm' : 3 / 4 ≤ σ := le_of_not_ge hm
  by_cases hhi : σ ≤ 5 / 6
  · exact (hHuxley σ ⟨hm', hhi⟩).trans (hMono (by linarith))
  have hhi' : 5 / 6 ≤ σ := le_of_not_ge hhi
  apply (hMontHigh σ ⟨hhi', hσ₁⟩).trans
  apply hMono
  have hratio : 2 / σ ≤ (61 / 25 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < σ)).mpr
    linarith
  calc
    _ = (2 / σ) * (1 - σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hσ₁)

/-- At squared-variable height with exponent eighty-one two hundredths,
the common density envelope has a fixed positive power margin. -/
theorem square_zero_density_power_margin {R Y : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hHeight : R ≤ Y ^ (81 / 200 : ℝ)) :
    R ^ (61 / 25 : ℝ) ≤ Y ^ (4941 / 5000 : ℝ) := by
  calc
    _ ≤ (Y ^ (81 / 200 : ℝ)) ^ (61 / 25 : ℝ) :=
      Real.rpow_le_rpow hR hHeight (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hY]; norm_num

/-- Convert the finite density estimate and the gap in the real parts to
the weighted zero sum appropriate for squared-variable mean squares. -/
theorem square_zero_weighted_density_bound {ι : Type*} (Z : Finset ι) (β w : ι → ℝ)
    {R Y D δ η : ℝ} (hR : 0 ≤ R) (hY : 1 < Y) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hHeight : R ^ (61 / 25 : ℝ) ≤ Y ^ (1 - η))
    (hβ : ∀ i ∈ Z, 0 ≤ β i ∧ β i ≤ 1 - δ) (hw : ∀ i ∈ Z, 0 ≤ w i)
    (hCount : ∀ σ ∈ Icc (0 : ℝ) 1,
      (∑ i ∈ Z.filter (fun i => σ ≤ β i), w i) ≤ D * R ^ (61 / 25 * (1 - σ))) :
    (∑ i ∈ Z, w i * Y ^ (β i - 1)) ≤
      (Real.log Y + 1) * D * Real.exp (1 - η * (δ * Real.log Y)) := by
  classical
  let L := Real.log Y
  let x (i : ι) := (1 - β i) * L
  have hY₀ : 0 < Y := by linarith
  have hL : 0 < L := Real.log_pos hY
  have hx (i : ι) (hi : i ∈ Z) : δ * L ≤ x i ∧ x i ≤ L := by
    obtain ⟨hl, hr⟩ := hβ i hi
    dsimp [x]
    constructor <;> nlinarith
  have hd (t : ℝ) (ht : 0 ≤ t) :
      (∑ i ∈ Z.filter (fun i => x i ≤ t), w i) ≤ D * Real.exp ((1 - η) * t) := by
    let σ := max 0 (1 - t / L)
    have hσ : σ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg ht hL.le])⟩
    have hsub : Z.filter (fun i => x i ≤ t) ⊆ Z.filter (fun i => σ ≤ β i) := by
      intro i hi
      obtain ⟨hi, ht'⟩ := Finset.mem_filter.mp hi
      have h := (le_div_iff₀ hL).mpr ht'
      exact Finset.mem_filter.mpr ⟨hi, max_le (hβ i hi).1 (by linarith)⟩
    have hσt : (1 - σ) * L ≤ t := by
      apply (le_div_iff₀ hL).mp
      linarith [le_max_right (0 : ℝ) (1 - t / L)]
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)).trans
    apply (hCount σ hσ).trans
    apply mul_le_mul_of_nonneg_left _ hD
    calc
      _ = (R ^ (61 / 25 : ℝ)) ^ (1 - σ) := Real.rpow_mul hR _ _
      _ ≤ (Y ^ (1 - η)) ^ (1 - σ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hR _) hHeight (sub_nonneg.mpr hσ.2)
      _ = Real.exp ((1 - η) * ((1 - σ) * L)) := by
        rw [← Real.rpow_mul hY₀.le, Real.rpow_def_of_pos hY₀]
        dsimp [L]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσt (sub_nonneg.mpr hη₁))
  have hPow (i : ι) : Y ^ (β i - 1) = Real.exp (-x i) := by
    rw [Real.rpow_def_of_pos hY₀]
    dsimp [x, L]
    congr 1
    ring
  simp_rw [hPow]
  exact Split1122A12Corr.weighted_zero_density_sum Z x w (mul_nonneg hδ hL.le) hL.le hD hη hw hx hd

example {R : ℝ} (hR : 0 ≤ R) (hHeight : R ≤ (16 : ℝ) ^ (81 / 200 : ℝ)) :=
  square_zero_density_power_margin hR (by norm_num : 0 ≤ (16 : ℝ)) hHeight

/-- A fixed power of the logarithm fits into the difference between the
truncation exponent two fifths and the density height exponent. -/
theorem square_zero_conductor_height (B d : ℝ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ Q T : ℝ, 0 ≤ Q → 0 ≤ T →
      Q ≤ Real.log Y ^ B → T ≤ Y ^ (2 / 5 : ℝ) * Real.log Y ^ d →
      Q ^ 2 * T ≤ Y ^ (81 / 200 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B + d) (by norm_num : 0 < (1 / 200 : ℝ))).bound
    zero_lt_one
  filter_upwards [hsmall, Filter.eventually_gt_atTop (1 : ℝ)] with Y hsmall hY
  intro Q T hQ hT hQB hTd
  have hY₀ : 0 < Y := by linarith
  have hL := Real.log_pos hY
  have hlog : Real.log Y ^ (2 * B + d) ≤ Y ^ (1 / 200 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hY₀.le _), one_mul] using hsmall
  calc
    _ ≤ (Real.log Y ^ B) ^ 2 * (Y ^ (2 / 5 : ℝ) * Real.log Y ^ d) :=
      mul_le_mul (pow_le_pow_left₀ hQ hQB 2) hTd hT (by positivity)
    _ = Y ^ (2 / 5 : ℝ) * Real.log Y ^ (2 * B + d) := by
      rw [← Real.rpow_mul_natCast hL.le]
      push_cast
      rw [mul_left_comm, ← Real.rpow_add hL, mul_comm B (2 : ℝ)]
    _ ≤ Y ^ (2 / 5 : ℝ) * Y ^ (1 / 200 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [← Real.rpow_add hY₀]; norm_num

/-- The quantitative zero-free gap converts the finite density estimate
into every logarithmic saving in the weighted zero sum. -/
theorem square_zero_weighted_log_saving (A d η c : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (R : ℝ) (Z : Finset ℂ) (w : ℂ → ℝ),
      0 ≤ R → R ^ (61 / 25 : ℝ) ≤ Y ^ (1 - η) →
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log Y ^ (3 / 4 : ℝ)) →
      (∀ ρ ∈ Z, 0 ≤ w ρ) →
      (∀ σ ∈ Icc (0 : ℝ) 1, (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), w ρ) ≤
        Real.log Y ^ d * R ^ (61 / 25 * (1 - σ))) →
      (∑ ρ ∈ Z, w ρ * Y ^ (ρ.re - 1)) ≤ Real.log Y ^ (-A) := by
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hη hc) (-4 * (A + d + 1))).bound
    (show 0 < 1 / (2 * Real.exp 1) by positivity)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (1 : ℝ)] with Y hsmall hL₁ hY
  intro R Z w hR hHeight hβ hw hCount
  let L := Real.log Y
  let t := L ^ (1 / 4 : ℝ)
  have hL : 0 < L := Real.log_pos hY
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  change 1 ≤ L at hL₁
  change ‖Real.exp (-(η * c) * t)‖ ≤ 1 / (2 * Real.exp 1) * ‖t ^ (-4 * (A + d + 1))‖ at hsmall
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hsmall
  have hPower : t ^ (-4 * (A + d + 1)) = L ^ (-(A + d + 1)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [hPower] at hsmall
  have hprod : L ^ (3 / 4 : ℝ) * t = L := by
    dsimp only [t]
    rw [← Real.rpow_add hL, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hgap : 1 - η * ((c / L ^ (3 / 4 : ℝ)) * L) = 1 + (-(η * c) * t) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hL (3 / 4 : ℝ))]
    nlinarith only [congrArg (fun x : ℝ => η * c * x) hprod]
  refine (square_zero_weighted_density_bound Z Complex.re w hR hY (Real.rpow_nonneg hL.le d)
    (by positivity : 0 ≤ c / L ^ (3 / 4 : ℝ)) hη.le hη₁ hHeight hβ hw hCount).trans ?_
  change (L + 1) * L ^ d * Real.exp (1 - η * ((c / L ^ (3 / 4 : ℝ)) * L)) ≤ L ^ (-A)
  rw [hgap, Real.exp_add]
  calc
    _ ≤ (2 * L) * L ^ d * (Real.exp 1 * (1 / (2 * Real.exp 1) * L ^ (-(A + d + 1)))) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL.le _)
    _ = L * L ^ d * L ^ (-(A + d + 1)) := by field_simp
    _ = _ := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring

/-- The truncation height balances the square mean of the explicit-formula
error. The available width leaves room below the square root scale. -/
theorem square_zero_truncation_window (B : ℝ) (hB : 0 < B) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ u : ℝ, Y ^ (3 / 5 : ℝ) ≤ u →
      u ≤ 3 * Y / Real.log Y ^ (4 * B) →
      let L := Real.log Y
      let T := Y / u * L ^ (2 * B + 1)
      2 ≤ T ∧ T ≤ Real.sqrt Y / 2 ∧ u ≤ Y / 4 ∧
        T ≤ Y ^ (2 / 5 : ℝ) * L ^ (2 * B + 1) ∧
        T * u / Y = L ^ (2 * B + 1) ∧
        Y * (Real.sqrt Y * L ^ 2 / T) ^ 2 = u ^ 2 * L ^ (2 - 4 * B) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B + 1) (by norm_num : 0 < (1 / 10 : ℝ))).bound
    (show 0 < (1 / 2 : ℝ) by norm_num)
  have hLg := (tendsto_rpow_atTop (show 0 < 4 * B by positivity)).comp Real.tendsto_log_atTop
  filter_upwards [hsmall, hLg.eventually_ge_atTop 12, Real.tendsto_log_atTop.eventually_ge_atTop 6,
    Filter.eventually_gt_atTop (1 : ℝ)] with Y hsmall hlog₁ hlog₆ hY
  intro u hulo huhi
  let L := Real.log Y
  let T := Y / u * L ^ (2 * B + 1)
  have hY₀ : 0 < Y := by linarith
  have hu : 0 < u := (Real.rpow_pos_of_pos hY₀ _).trans_le hulo
  have hL := Real.log_pos hY
  have hL₁ : 1 ≤ L := by linarith
  have hP : 0 < L ^ (2 * B + 1) := Real.rpow_pos_of_pos hL _
  have hLog : L ^ (2 * B + 1) ≤ (1 / 2 : ℝ) * Y ^ (1 / 10 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hY₀.le _)] using hsmall
  have hQuarter : u ≤ Y / 4 := by
    apply huhi.trans
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    change 12 ≤ L ^ (4 * B) at hlog₁
    have := mul_le_mul_of_nonneg_left hlog₁ (show 0 ≤ Y / 4 by positivity)
    linarith
  have hHeight : T ≤ Y ^ (2 / 5 : ℝ) * L ^ (2 * B + 1) := by
    apply mul_le_mul_of_nonneg_right _ hP.le
    apply (div_le_iff₀ hu).mpr
    calc
      Y = Y ^ (2 / 5 : ℝ) * Y ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_add hY₀, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hulo (by positivity)
  have hT : 2 ≤ T := by
    have hRatio : 4 ≤ Y / u := (le_div_iff₀ hu).mpr (by linarith)
    have hPower : 1 ≤ L ^ (2 * B + 1) := Real.one_le_rpow hL₁ (by positivity)
    have h := mul_le_mul hRatio hPower (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ Y / u)
    change 2 ≤ Y / u * L ^ (2 * B + 1)
    linarith
  have hRoot : T ≤ Real.sqrt Y / 2 := by
    calc
      _ ≤ Y ^ (2 / 5 : ℝ) * L ^ (2 * B + 1) := hHeight
      _ ≤ Y ^ (2 / 5 : ℝ) * ((1 / 2 : ℝ) * Y ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by
        rw [← mul_left_comm, ← Real.rpow_add hY₀, Real.sqrt_eq_rpow]
        norm_num
        ring
  have hId : T * u / Y = L ^ (2 * B + 1) := by
    dsimp only [T]
    field_simp
  refine ⟨hT, hRoot, hQuarter, hHeight, hId, ?_⟩
  change Y * (Real.sqrt Y * L ^ 2 / T) ^ 2 = u ^ 2 * L ^ (2 - 4 * B)
  have hTsq : T ^ 2 = (Y / u) ^ 2 * L ^ (4 * B + 2) := by
    dsimp only [T]
    rw [mul_pow, ← Real.rpow_mul_natCast hL.le]
    congr 2
    push_cast
    ring
  rw [div_pow, mul_pow, Real.sq_sqrt hY₀.le, hTsq, div_pow]
  have hPowerEq : (L ^ (2 : ℕ)) ^ (2 : ℕ) = L ^ (2 - 4 * B) * L ^ (4 * B + 2) := by
    rw [← pow_mul, ← Real.rpow_add hL, show 2 - 4 * B + (4 * B + 2) = (4 : ℝ) by ring]
    exact (Real.rpow_natCast L 4).symm
  rw [hPowerEq]
  field_simp [hY₀.ne', hu.ne', ne_of_gt (Real.rpow_pos_of_pos hL (4 * B + 2))]

end LeanLab.KumchevLiu2007.BlockSplit628
