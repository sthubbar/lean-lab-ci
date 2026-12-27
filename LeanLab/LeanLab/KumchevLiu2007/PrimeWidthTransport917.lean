import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.Gallagher634

/-!
Width comparison for the fixed prime square windows of P0088 page 5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 5 hypothesis A2.2. The fixed-window energy grows by at most
the square of the number of equal subwindows. Apply the proved fixed-window
dilation to the finite prefix, which is constant past Y. -/
theorem additiveSquareEnergy_nat_mul_width_le {Y u : ℝ} (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (k : ℕ) (c : ℕ → ℂ) :
    additiveSquareEnergy Y ((k : ℝ) * u) c ≤ (k : ℝ) ^ 2 * additiveSquareEnergy Y u c := by
  let S := squareWindow Y
  let F (t : ℝ) : ℂ := ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t), c m
  have hF : Measurable F := by
    simp only [F, Finset.sum_filter]
    exact Finset.measurable_sum S (fun m _ => measurable_const.piecewise measurableSet_Ici measurable_const)
  have hFK (t : ℝ) : ‖F t‖ ≤ ∑ m ∈ S, ‖c m‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  have hSq (m : ℕ) (hm : m ∈ S) : (m : ℝ) ^ 2 ≤ Y := by
    have h := (Finset.mem_filter.mp hm).2.2.le
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (Real.sq_sqrt hY)
  have hEnd (t : ℝ) (ht : Y ≤ t) : F t = F Y := by
    dsimp [F]
    rw [Finset.filter_true_of_mem (fun m hm => (hSq m hm).trans ht), Finset.filter_true_of_mem hSq]
  have hPrefix (t u : ℝ) (hu : 0 ≤ u) :
      F (t + u) - F t = ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m := by
    simp only [F, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : (m : ℝ) ^ 2 ≤ t
    · simp [hm, hm.trans (le_add_of_nonneg_right hu), not_lt_of_ge hm]
    · simp [hm, lt_of_not_ge hm]
  have hEq (v : ℝ) (hv : 0 ≤ v) :
      (∫ t in Y / 4..Y, ‖F (t + v) - F t‖ ^ 2) = additiveSquareEnergy Y v c := by
    unfold additiveSquareEnergy
    apply intervalIntegral.integral_congr
    intro t _
    change ‖F (t + v) - F t‖ ^ 2 = _
    rw [hPrefix t v hv]
  have h := fixed_window_energy_multiple_le (a := Y / 4) (b := Y) (h := u)
    (by linarith) hu F hF hFK hEnd k
  rwa [hEq _ (by positivity), hEq _ hu] at h

/-- P0088 page 5 hypothesis A2.2. Pointwise counting suffices for additive
width at most a constant times Y to the three fifths. Keep the lower bound
on W at Y to the five eighths. -/
theorem additiveSquareEnergy_short_scale {Y P u W K : ℝ} (hY : 1 ≤ Y) (hP : 0 < P)
    (hu : 0 ≤ u) (hshort : u ≤ K * Y ^ (3 / 5 : ℝ))
    (hW : Y ^ (5 / 8 : ℝ) ≤ W) (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ))
    (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 2) :
    additiveSquareEnergy Y u c ≤ (2 * (4 * K + 1)) ^ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  let S := squareWindow Y
  let f (m : ℕ) := (m : ℝ) ^ 2
  let E (t : ℝ) := ‖∑ m ∈ S.filter (fun m => t < f m ∧ f m ≤ t + u), c m‖ ^ 2
  let δ := 4 * u / Y
  let A := Y ^ (1 / 10 : ℝ)
  let D := 2 * (4 * K + 1)
  have hY0 : 0 < Y := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδY : δ * Y = 4 * u := by dsimp [δ]; field_simp
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hE : Integrable E := by
    apply (LeanLab.BHP1997.Gallagher605.integrable_frequencyWindow_energy S c f u).congr
    filter_upwards [Task634.frequencyWindow_ae_strict S c f u] with t ht
    rw [ht]
  have hwidth : δ * Y / Real.sqrt Y ≤ 4 * K * A := calc
    _ = 4 * (u / Real.sqrt Y) := by rw [hδY]; ring
    _ ≤ 4 * (K * Y ^ (3 / 5 : ℝ) / Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hshort (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hY0]
      norm_num [A, mul_assoc]
  have hp (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) : E t ≤ (D * A) ^ 2 := by
    let U := S.filter (fun m => t < f m ∧ f m ≤ t + u)
    have huδ : u ≤ δ * t := calc
      _ = δ * (Y / 4) := by rw [← mul_div_assoc, hδY]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 hδ
    have hsub : U ⊆ S.filter (fun m => t < f m ∧ f m ≤ t + δ * t) := by
      intro m hm
      obtain ⟨hm, htlo, hthi⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hm, htlo, hthi.trans (show t + u ≤ t + δ * t by linarith only [huδ])⟩
    have hcard : (U.card : ℝ) ≤ 4 * K * A + 1 := calc
      _ ≤ ((S.filter (fun m => t < f m ∧ f m ≤ t + δ * t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ * Y / Real.sqrt Y + 1 := card_relativeSquares_le hY0 hδ ht.2
      _ ≤ _ := by linarith only [hwidth]
    change ‖∑ m ∈ U, c m‖ ^ 2 ≤ _
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hnorm : ‖∑ m ∈ U, c m‖ ≤ (U.card : ℝ) * 2 := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        norm_sum_le_of_le U (fun m hm => hc m (Finset.mem_filter.mp hm).1)
    exact hnorm.trans (by dsimp [D]; linarith only [hcard, hA])
  have hIntegral := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    hE.intervalIntegrable intervalIntegrable_const hp
  have hA2 : A ^ 2 = Y ^ (1 / 5 : ℝ) := by
    dsimp [A]
    rw [← Real.rpow_mul_natCast hY0.le]
    norm_num
  have hscale : Y ^ (6 / 5 : ℝ) ≤ W ^ 2 * P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
    have hw2 := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hW 2
    rw [← Real.rpow_mul_natCast hY0.le] at hw2
    norm_num at hw2
    calc
      _ ≤ Y ^ (6 / 5 : ℝ) * Y ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
      _ ≤ _ := hw2
  change (∫ t in Y / 4..Y, E t) ≤ _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  calc
    _ ≤ (Y - Y / 4) * (D * A) ^ 2 := hIntegral
    _ ≤ Y * (D * A) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = D ^ 2 * (Y * Y ^ (1 / 5 : ℝ)) := by rw [mul_pow, hA2]; ring
    _ = D ^ 2 * Y ^ (6 / 5 : ℝ) := by
      congr 1
      nth_rw 1 [← Real.rpow_one Y]
      rw [← Real.rpow_add hY0]
      norm_num
    _ ≤ D ^ 2 * (W ^ 2 * P ^ (-4 : ℤ)) := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
    _ = _ := by dsimp [D]; ring


/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL ON the
primitive prime fixed-window estimate at epsilon seven eighteenths.
A power change of the base preserves the square support. Integer dilation
and short-window counting then give the estimate at larger epsilon. -/
theorem prime_primitive_energy_of_reference_width (B ε : ℝ)
    (hB : 0 < B) (hε : 7 / 18 ≤ ε)
    (hRef : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X (7 / 18) ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X (7 / 18) * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X (7 / 18) ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X (7 / 18)) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B (7 / 18))
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, Xref, hC, hRef⟩ := hRef
  let r : ℝ := (7 / 12 + ε / 2) / (7 / 9)
  let R := r ^ B
  let k : ℕ := ⌈R ^ 4⌉₊
  let D : ℝ := 2 * (4 * (k : ℝ) + 1)
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hr hB.le
  have hk : R ^ 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ (k : ℝ) := (one_le_pow₀ hR).trans hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hθ : 0 < (7 / 12 + ε / 2 : ℝ) := by linarith
  have hXlim := tendsto_rpow_atTop hr0
  have hYlim : Tendsto (fun X => windowY X ε) atTop atTop := tendsto_rpow_atTop hθ
  have hPlim : Tendsto (fun X : ℝ => Real.log X ^ B) atTop atTop :=
    (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  have hlarge : ∀ᶠ X : ℝ in atTop,
      3 ≤ X ∧ 2 ≤ Real.log X ^ B ∧ (2 * Real.exp 1) ^ 2 ≤ windowY X ε ∧
      Xref ≤ X ^ r ∧ (Real.log (X ^ r) ^ B) ^ 4 ≤ windowY (X ^ r) (7 / 18) ^ (1 / 20 : ℝ) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ), hPlim.eventually_ge_atTop (2 : ℝ),
      hYlim.eventually_ge_atTop ((2 * Real.exp 1) ^ 2), hXlim.eventually_ge_atTop Xref,
      hXlim.eventually (blockSquareWidth_eventually B (7 / 18) hB (by norm_num))]
      with X hX hP hY hXref hWidth
    exact ⟨hX, hP, hY, hXref, hWidth.2.1⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hlarge
  refine ⟨(k : ℝ) ^ 2 * C + D ^ 2, X0, by positivity, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ u hu hUpper
  obtain ⟨hX3, hP2, hYlarge, hXref, hPRef4⟩ := hX0 X hX
  let Y := windowY X ε
  let Z := X ^ r
  let P := Real.log X ^ B
  let Q := Real.log Z ^ B
  let w := max (Y ^ (5 / 8 : ℝ)) (W / (k : ℝ))
  let M (m : ℕ) : ℂ := ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let c := squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε) M
  let c0 := squareCharacterCoefficient χ (blockSquarePrimeWeight Z B (7 / 18)) M
  change 2 ≤ P at hP2
  change (2 * Real.exp 1) ^ 2 ≤ Y at hYlarge
  change Xref ≤ Z at hXref
  change Y ^ (5 / 8 : ℝ) ≤ W at hWlo
  change W ≤ Y * P ^ (-4 : ℤ) at hWhi
  change (q : ℝ) ≤ P at hqP
  change Y ^ (3 / 5 : ℝ) ≤ u at hu
  change additiveSquareEnergy Y u c ≤ _ * W ^ 2 * P ^ (-4 : ℤ)
  have hXpos : 0 < X := by linarith
  have hYeq : windowY Z (7 / 18) = Y := by
    dsimp only [Y, Z, windowY]
    rw [← Real.rpow_mul hXpos.le]
    congr 1
    dsimp only [r]
    ring
  have hQeq : Q = R * P := by
    dsimp only [Q, R, Z, P]
    rw [Real.log_rpow hXpos, Real.mul_rpow hr0.le (Real.log_pos (by linarith : 1 < X)).le]
  have hP0 : 0 < P := by linarith
  have hPQ : P ≤ Q := by
    rw [hQeq]
    exact le_mul_of_one_le_left hP0.le hR
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hY1 : 1 ≤ Y := by
    have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hYlarge, he, sq_nonneg (Real.exp 1 - 1)]
  have hY0 : 0 < Y := by linarith
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hY0.le _).trans hWlo
  have hQ4 : Q ^ 4 ≤ Y ^ (1 / 20 : ℝ) := by simpa only [← hYeq] using hPRef4
  have hP4 : P ^ 4 ≤ Y ^ (1 / 20 : ℝ) :=
    (pow_le_pow_left₀ hP0.le hPQ 4).trans hQ4
  have hQk : Q ^ 4 ≤ (k : ℝ) * P ^ 4 := by
    rw [hQeq, mul_pow]
    exact mul_le_mul_of_nonneg_right hk (pow_nonneg hP0.le 4)
  have hWdiv : W ≤ Y / P ^ 4 := by
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hWhi
  have hwHi : w ≤ Y * Q ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hQ0 4)]
    dsimp only [w]
    rw [max_mul_of_nonneg _ _ (pow_nonneg hQ0.le 4)]
    refine max_le ?_ ?_
    · calc
        _ ≤ Y ^ (5 / 8 : ℝ) * Y ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ4 (Real.rpow_nonneg hY0.le _)
        _ = Y ^ (27 / 40 : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
        _ ≤ Y := by
          nth_rw 2 [← Real.rpow_one Y]
          exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    · calc
        _ ≤ (W / (k : ℝ)) * ((k : ℝ) * P ^ 4) :=
          mul_le_mul_of_nonneg_left hQk (div_nonneg hW0 hk0.le)
        _ = W * P ^ 4 := by field_simp
        _ ≤ Y := (le_div_iff₀ (pow_pos hP0 4)).mp hWdiv
  have hwW : w ≤ W := max_le hWlo (div_le_self hW0 hk1)
  have hw0 : 0 ≤ w := (Real.rpow_nonneg hY0.le _).trans (le_max_left _ _)
  have hcut (L : ℝ) (hL : 2 ≤ L) : Y ^ (1 / 4 : ℝ) * L ^ (-2 : ℤ) ≤ Real.sqrt Y / 2 := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    have hL0 : 0 < L := by linarith
    have hp : 2 ≤ L ^ 2 := (by norm_num : (2 : ℝ) ≤ 2 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hL 2)
    calc
      _ ≤ Y ^ (1 / 4 : ℝ) / 2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hY0.le _)
        (by norm_num) hp
      _ ≤ Real.sqrt Y / 2 := by
        rw [Real.sqrt_eq_rpow]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by norm_num)
  have heq (m : ℕ) (hm : m ∈ squareWindow Y) : c m = c0 m := by
    have hmlo : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
    have hz : Task506b.z0 X B ε ≤ (m : ℝ) := (hcut P hP2).trans hmlo
    have hz0 : Task506b.z0 Z B (7 / 18) ≤ (m : ℝ) := by
      unfold Task506b.z0
      change windowY Z (7 / 18) ^ (1 / 4 : ℝ) * Q ^ (-2 : ℤ) ≤ _
      rw [hYeq]
      exact (hcut Q (hP2.trans hPQ)).trans hmlo
    simp [c, c0, squareCharacterCoefficient, blockSquarePrimeWeight, hz, hz0]
  have hnorm (m : ℕ) (hm : m ∈ squareWindow Y) : ‖c m‖ ≤ 2 := by
    have hs := Real.sqrt_le_sqrt hYlarge
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp 1)] at hs
    have hmlo : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
    have hmExp : Real.exp 1 ≤ (m : ℝ) := by linarith
    have hLog : 1 ≤ Real.log (m : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hmExp
    have hM : ‖M m‖ ≤ 1 := by
      dsimp only [M]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).mpr hLog
    have hWeight : ‖blockSquarePrimeWeight X B ε m‖ ≤ 1 := by
      unfold blockSquarePrimeWeight
      split_ifs <;> simp
    have hχnorm : ‖χ m‖ ≤ 1 := χ.norm_le_one _
    have hCorrection : ‖(if χ = 1 then M m else 0 : ℂ)‖ ≤ 1 := by
      split_ifs
      · exact hM
      · simp
    calc
      ‖c m‖ ≤ ‖blockSquarePrimeWeight X B ε m * χ m‖ +
          ‖(if χ = 1 then M m else 0 : ℂ)‖ := norm_sub_le _ _
      _ = ‖blockSquarePrimeWeight X B ε m‖ * ‖χ m‖ +
          ‖(if χ = 1 then M m else 0 : ℂ)‖ := by rw [norm_mul]
      _ ≤ 1 * 1 + 1 := add_le_add
        (mul_le_mul hWeight hχnorm (norm_nonneg _) (by norm_num)) hCorrection
      _ = 2 := by norm_num
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu
  by_cases hsplit : u ≤ (k : ℝ) * Y ^ (3 / 5 : ℝ)
  · calc
      _ ≤ D ^ 2 * W ^ 2 * P ^ (-4 : ℤ) :=
        additiveSquareEnergy_short_scale hY1 hP0 hu0 hsplit hWlo hP4 c hnorm
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hC.le)
  · let v := u / (k : ℝ)
    have hv0 : 0 ≤ v := div_nonneg hu0 hk0.le
    have hvlo : Y ^ (3 / 5 : ℝ) ≤ v := (le_div_iff₀ hk0).mpr
      (by simpa only [mul_comm] using (le_of_lt (lt_of_not_ge hsplit)))
    have hvhi : v ≤ 3 * w := calc
      _ ≤ (3 * W) / (k : ℝ) := div_le_div_of_nonneg_right hUpper hk0.le
      _ = 3 * (W / (k : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have hkv : (k : ℝ) * v = u := by dsimp [v]; field_simp
    have hRefEnergy := hRef Z hXref w (by rw [hYeq]; exact le_max_left _ _)
      (by rw [hYeq]; exact hwHi) q hq (hqP.trans hPQ) χ hχ v (by rw [hYeq]; exact hvlo) hvhi
    change additiveSquareEnergy (windowY Z (7 / 18)) v c0 ≤ C * w ^ 2 * Q ^ (-4 : ℤ) at hRefEnergy
    rw [hYeq] at hRefEnergy
    have hCoeff : additiveSquareEnergy Y v c = additiveSquareEnergy Y v c0 := by
      unfold additiveSquareEnergy
      congr 1
      ext t
      rw [Finset.sum_congr rfl (fun m hm => heq m (Finset.mem_filter.mp hm).1)]
    have hInv : Q ^ (-4 : ℤ) ≤ P ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hP0 4) (pow_le_pow_left₀ hP0.le hPQ 4)
    calc
      _ ≤ (k : ℝ) ^ 2 * additiveSquareEnergy Y v c := by
        rw [← hkv]
        exact additiveSquareEnergy_nat_mul_width_le hY0.le hv0 k c
      _ ≤ (k : ℝ) ^ 2 * (C * w ^ 2 * Q ^ (-4 : ℤ)) := by
        rw [hCoeff]
        exact mul_le_mul_of_nonneg_left hRefEnergy (sq_nonneg _)
      _ ≤ (k : ℝ) ^ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) := by gcongr
      _ = ((k : ℝ) ^ 2 * C) * W ^ 2 * P ^ (-4 : ℤ) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (sq_nonneg _)

end LeanLab.KumchevLiu2007.BlockSplit628
