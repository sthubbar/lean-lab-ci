import LeanLab.KumchevLiu2007.BlockRoughEdge628
import LeanLab.KumchevLiu2007.SPLIT_weight_removal_log_freeze_parts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Fixed square window comparison for P0088 page 5 and Liu and Zhan Lemma 5.1.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Set Task556a Eq33RouteD
open scoped BigOperators

/-- Before the top endpoint, restricting the coefficients to the square window
does not change the short sum. The strict upper bound on t excludes a square at Y. -/
theorem squareWindow_filter_eq_full {Y t u : ℝ} (hY : 0 < Y)
    (ht : Y / 4 ≤ t) (htu : t + u < Y)
    (v : ℝ) (hv : Y ≤ v) :
    (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) =
      (Finset.range (⌊Real.sqrt v⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) := by
  classical
  ext m
  simp only [Finset.mem_filter]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hs : Real.sqrt (Y / 4) = Real.sqrt Y / 2 := by
    rw [Real.sqrt_div hY.le, show Real.sqrt (4 : ℝ) = 2 by norm_num]
  constructor
  · rintro ⟨hm, hmt, hmu⟩
    refine ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor ?_), hmt, hmu⟩
    exact Real.le_sqrt_of_sq_le (hmu.trans (htu.le.trans hv))
  · rintro ⟨_, hmt, hmu⟩
    have hmY : (m : ℝ) < Real.sqrt Y := by
      have := Real.sqrt_lt_sqrt (sq_nonneg (m : ℝ)) (hmu.trans_lt htu)
      rwa [Real.sqrt_sq hm0] at this
    have hlow : Real.sqrt Y / 2 ≤ (m : ℝ) := by
      rw [← hs]
      have := Real.sqrt_le_sqrt (ht.trans hmt.le)
      rwa [Real.sqrt_sq hm0] at this
    exact ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hmY.le), hlow, hmY⟩, hmt, hmu⟩

/-- The finite cutoff beyond the rightmost square can be raised. -/
theorem full_square_filter_eq {v w t u : ℝ} (hv : t + u ≤ v) (hw : t + u ≤ w) :
    (Finset.range (⌊Real.sqrt v⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) =
      (Finset.range (⌊Real.sqrt w⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) := by
  classical
  ext m
  simp only [Finset.mem_filter, Finset.mem_range_succ_iff]
  constructor
  · rintro ⟨_, ht, hu⟩
    exact ⟨Nat.le_floor (Real.le_sqrt_of_sq_le (hu.trans hw)), ht, hu⟩
  · rintro ⟨_, ht, hu⟩
    exact ⟨Nat.le_floor (Real.le_sqrt_of_sq_le (hu.trans hv)), ht, hu⟩

/-- Compare the capped energy with the full energy on two dyadic intervals.
At most an interval of length u at the upper endpoint needs a separate bound. -/
theorem additiveSquareEnergy_le_dyadic {Y u M K : ℝ} (hY : 0 < Y)
    (hroot : Real.sqrt Y ≤ u) (hu : u ≤ Y / 4) (hM : 1 ≤ M) (hsmall : u * M ≤ Y)
    (hK : 0 ≤ K) (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ K) :
    let full (t : ℝ) := ‖∑ m ∈ (Finset.range (⌊Real.sqrt (Y + u)⌋₊ + 1)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2
    additiveSquareEnergy Y u c ≤
      (∫ t in Y / 4..Y / 2, full t) + (∫ t in Y / 2..Y, full t) +
        4 * K ^ 2 * u ^ 2 / M := by
  classical
  dsimp only
  let S := Finset.range (⌊Real.sqrt (Y + u)⌋₊ + 1)
  let full (t : ℝ) := ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2
  let capped (t : ℝ) := ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg _).trans hroot
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable (squareWindow Y) c u (Y / 4) (Y - u))
    (short_sum_sq_intervalIntegrable (squareWindow Y) c u (Y - u) Y)
  change (∫ t in Y / 4..Y - u, capped t) + (∫ t in Y - u..Y, capped t) =
    ∫ t in Y / 4..Y, capped t at hsplit
  have hcore : (∫ t in Y / 4..Y - u, capped t) = ∫ t in Y / 4..Y - u, full t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le (show Y / 4 ≤ Y - u by linarith)] at ht
    dsimp only [capped, full, S]
    rw [squareWindow_filter_eq_full (t := t) (u := u) hY ht.1.le
      (by linarith [ht.2]) (Y + u) (le_add_of_nonneg_right hu0)]
  have hcore_le : (∫ t in Y / 4..Y - u, full t) ≤ ∫ t in Y / 4..Y, full t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (sub_le_self _ hu0)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (short_sum_sq_intervalIntegrable S c u (Y / 4) Y)
  have hM0 : 0 ≤ M := by linarith
  have hpower : (M ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]
    norm_num
  have hedge := square_upper_edge (squareWindow Y) c (L := M) (A := 1) (B := 1 / 4)
    hY hroot (by linarith) (by rwa [hpower]) hM (by norm_num) hK hc
  rw [Real.rpow_one] at hedge
  have hdyadic := intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable S c u (Y / 4) (Y / 2))
    (short_sum_sq_intervalIntegrable S c u (Y / 2) Y)
  change (∫ t in Y / 4..Y / 2, full t) + (∫ t in Y / 2..Y, full t) =
    ∫ t in Y / 4..Y, full t at hdyadic
  change (∫ t in Y / 4..Y, capped t) ≤
    (∫ t in Y / 4..Y / 2, full t) + (∫ t in Y / 2..Y, full t) + _
  rw [hdyadic, ← hsplit]
  exact add_le_add (hcore.trans_le hcore_le) hedge

/-- Liu and Zhan Lemma 5.1 for one primitive character supplies the capped
energy on P0088 pages 5 and 15. The premise is the specialization to a
one tenth exponent margin above one half in the variable s. In the printed
lemma take epsilon equal to one thirtieth. -/
theorem block_square_vonMangoldt_energy_of_dyadic
    (hDyadic : ∀ D A : ℝ, 0 < D → 0 < A →
      ∃ C s₀ : ℝ, 0 < C ∧ ∀ s : ℝ, s₀ ≤ s → ∀ u : ℝ, s ^ (3 / 5 : ℝ) < u → u ≤ s →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log s ^ D →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        (∫ t in s..(2 * s), ‖∑ m ∈ (Finset.range (⌊Real.sqrt (2 * s + u)⌋₊ + 1)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
          C * u ^ 2 / Real.log s ^ A) :
    type_of% @leaf_block_square_vonMangoldt_primitive_energy := by
  intro B ε hB hε hε'
  obtain ⟨C, s₀, hC, hDyadic⟩ := hDyadic (2 * B) (8 * B) (by positivity) (by positivity)
  let a : ℝ := 7 / 12 + ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hYlim : Filter.Tendsto (fun X : ℝ => X ^ a) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop ha
  have hPlim := (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  have hevent : ∀ᶠ X : ℝ in Filter.atTop,
      16 ≤ X ^ a ∧ 4 * s₀ ≤ X ^ a ∧ 2 ≤ Real.log X ^ B ∧ 24 ≤ Real.log X ∧ 2 ≤ X :=
    (hYlim.eventually_ge_atTop 16).and ((hYlim.eventually_ge_atTop (4 * s₀)).and
      ((hPlim.eventually_ge_atTop 2).and ((Real.tendsto_log_atTop.eventually_ge_atTop 24).and
        (Filter.eventually_ge_atTop 2))))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨2 * C + 48, X₀, by positivity, ?_⟩
  intro X hX W hW₁ hW₂ q hq hqP χ hχ u hu₁ hu₂
  obtain ⟨hY16, hs₀, hP2, hL24, hX2⟩ := hX₀ X hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  change 16 ≤ Y at hY16
  change 4 * s₀ ≤ Y at hs₀
  change 2 ≤ P at hP2
  change 24 ≤ L at hL24
  have hY : 0 < Y := by linarith
  have hXpos : 0 < X := by linarith
  have hL : 0 < L := by linarith
  have hP : 0 < P := by linarith
  have hP4 : 16 ≤ P ^ (4 : ℕ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 4
    norm_num at h
    exact h
  have hYlog : Real.log Y = a * L := Real.log_rpow hXpos _
  have hp4eq : P ^ (4 : ℕ) = L ^ (4 * B) := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]
    norm_num
  have hroot : Real.sqrt Y ≤ u := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hu₁
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg _).trans hroot
  have hW : W ≤ Y / P ^ (4 : ℕ) := by
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv, Y, P, L] using hW₂
  have humul : u * P ^ (4 : ℕ) ≤ 3 * Y := by
    have huW := mul_le_mul_of_nonneg_right hu₂ (pow_nonneg hP.le 4)
    have hWP := (le_div_iff₀ (pow_pos hP 4)).mp hW
    nlinarith only [huW, hWP]
  have hu : u ≤ Y / 4 := by
    have := mul_le_mul_of_nonneg_left hP4 hu0
    linarith
  let c := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 2 * L := by
    intro m hm
    obtain ⟨_, hm₁, hm₂⟩ := Finset.mem_filter.mp hm
    have hmpos : (0 : ℝ) < m := by linarith [Real.sqrt_pos.mpr hY]
    have hYX : Y ≤ X := by
      change X ^ a ≤ X
      calc
        X ^ a ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [a]; linarith)
        _ = X := Real.rpow_one X
    have hsY : Real.sqrt Y ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      calc
        Y ^ (1 / 2 : ℝ) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Y := Real.rpow_one Y
    have hlogm := Real.log_le_log hmpos (hm₂.le.trans (hsY.trans hYX))
    exact (S6LogFreeze.leaf_lf_coeff_bound χ m).trans (by change _ ≤ 2 * L; linarith)
  let full (t : ℝ) :=
    ‖∑ m ∈ (Finset.range (⌊Real.sqrt (Y + u)⌋₊ + 1)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2
  have hsBound (s : ℝ) (hs₁ : Y / 4 ≤ s) (hs₂ : s ≤ Y / 2) :
      (∫ t in s..(2 * s), full t) ≤ C * u ^ 2 / P ^ (4 : ℕ) := by
    have hs : 0 < s := by linarith
    have hlogs : L / 2 ≤ Real.log s := by
      have h := Real.log_le_log (by positivity : 0 < Y / 4) hs₁
      rw [Real.log_div hY.ne' (by norm_num), hYlog] at h
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      dsimp [a] at h
      nlinarith [mul_nonneg hε.le hL.le]
    have hlogs0 : 0 ≤ Real.log s := by linarith
    have hlogsSq : L ≤ Real.log s ^ (2 : ℕ) := by
      have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ L / 2) hlogs 2
      nlinarith [mul_nonneg hL.le (show 0 ≤ L - 4 by linarith)]
    have hq' : (q : ℝ) ≤ Real.log s ^ (2 * B) := by
      refine hqP.trans ?_
      change L ^ B ≤ _
      rw [Real.rpow_mul hlogs0, Real.rpow_two]
      exact Real.rpow_le_rpow hL.le hlogsSq hB.le
    have hsaving : P ^ (4 : ℕ) ≤ Real.log s ^ (8 * B) := by
      rw [hp4eq, show 8 * B = 2 * (4 * B) by ring, Real.rpow_mul hlogs0, Real.rpow_two]
      exact Real.rpow_le_rpow hL.le hlogsSq (by positivity)
    have hus : s ^ (3 / 5 : ℝ) < u :=
      (Real.rpow_lt_rpow hs.le (by linarith) (by norm_num)).trans_le hu₁
    have hDy := hDyadic s (by linarith) u hus (hu.trans hs₁) q hq hq' χ hχ
    calc
      (∫ t in s..(2 * s), full t) =
          ∫ t in s..(2 * s),
            ‖∑ m ∈ (Finset.range (⌊Real.sqrt (2 * s + u)⌋₊ + 1)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith : s ≤ 2 * s)] at ht
        dsimp only [full]
        rw [full_square_filter_eq (v := Y + u) (w := 2 * s + u) (t := t) (u := u)
          (by linarith [ht.2]) (by linarith [ht.2])]
      _ ≤ C * u ^ 2 / Real.log s ^ (8 * B) := hDy
      _ ≤ C * u ^ 2 / P ^ (4 : ℕ) := div_le_div_of_nonneg_left (by positivity) (pow_pos hP 4) hsaving
  have hed := additiveSquareEnergy_le_dyadic (M := P ^ (4 : ℕ) / 3)
    hY hroot hu (by linarith) (by nlinarith only [humul]) (by positivity : 0 ≤ 2 * L) c hc
  change additiveSquareEnergy Y u c ≤ (∫ t in Y / 4..Y / 2, full t) +
    (∫ t in Y / 2..Y, full t) + _ at hed
  have hlo := hsBound (Y / 4) le_rfl (by linarith)
  have hhi := hsBound (Y / 2) (by linarith) le_rfl
  rw [show 2 * (Y / 4) = Y / 2 by ring] at hlo
  rw [show 2 * (Y / 2) = Y by ring] at hhi
  change additiveSquareEnergy Y u c ≤ (2 * C + 48) * u ^ 2 * P ^ (-4 : ℤ) * L ^ 2
  rw [zpow_neg, zpow_ofNat]
  calc
    _ ≤ (C * u ^ 2 / P ^ (4 : ℕ) + C * u ^ 2 / P ^ (4 : ℕ)) +
        4 * (2 * L) ^ 2 * u ^ 2 / (P ^ (4 : ℕ) / 3) :=
      hed.trans (add_le_add (add_le_add hlo hhi) le_rfl)
    _ = (2 * C + 48 * L ^ 2) * u ^ 2 * (P ^ (4 : ℕ))⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ ≤ (2 * C + 48) * u ^ 2 * (P ^ (4 : ℕ))⁻¹ * L ^ 2 := by
      have hL2 : 1 ≤ L ^ (2 : ℕ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hL2 hC.le
      have hscaled := mul_le_mul_of_nonneg_right (show 2 * C + 48 * L ^ 2 ≤
        (2 * C + 48) * L ^ 2 by linarith) (show 0 ≤ u ^ 2 * (P ^ (4 : ℕ))⁻¹ by positivity)
      convert hscaled using 1 <;> ring

/-- At the shortest width the density scale is too large for a pointwise
estimate on square roots. Its exponent does fit the squared variable.
The height here omits the logarithmic multiplier. -/
theorem square_energy_density_height_order {Y : ℝ} (hY : 1 < Y) :
    Real.sqrt Y < (Y ^ (2 / 5 : ℝ)) ^ (12 / 5 : ℝ) ∧
      (Y ^ (2 / 5 : ℝ)) ^ (12 / 5 : ℝ) < Y := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
  · calc
      _ < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      _ = Y := Real.rpow_one Y

example := squareWindow_filter_eq_full (Y := 16) (t := 5) (u := 4)
  (by norm_num) (by norm_num) (by norm_num) 20 (by norm_num)

example := full_square_filter_eq (v := 16) (w := 20) (t := 5) (u := 4)
  (by norm_num) (by norm_num)

example := additiveSquareEnergy_le_dyadic (Y := 16) (u := 4) (M := 1) (K := 0)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (fun _ => 0) (by simp)

example := square_energy_density_height_order (Y := 16) (by norm_num)

/-- The zero term in the explicit formula after changing from roots to
squares. The integrand now runs over a fixed interval of shifts. -/
theorem square_zero_increment_integral {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    (((Real.sqrt (t + u) : ℝ) : ℂ) ^ ρ - ((Real.sqrt t : ℝ) : ℂ) ^ ρ) / ρ =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ (ρ / 2 - 1) := by
  have hPow (x : ℝ) (hx : 0 ≤ x) :
      ((Real.sqrt x : ℝ) : ℂ) ^ ρ = (x : ℂ) ^ (ρ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hx]
    push_cast
    congr 1
    ring
  have hInt : (∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ (ρ / 2 - 1)) =
      (((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / (ρ / 2) := by
    rw [intervalIntegral.integral_comp_add_left (f := fun x : ℝ => (x : ℂ) ^ (ρ / 2 - 1)),
      add_zero, integral_cpow, sub_add_cancel]
    right
    refine ⟨?_, ?_⟩
    · intro h
      apply hρ
      linear_combination 2 * h
    · rw [Set.uIcc_of_le (le_add_of_nonneg_right hu)]
      exact fun h => ht.not_ge h.1
  rw [hPow _ (by linarith), hPow _ ht.le, hInt]
  field_simp

example := square_zero_increment_integral (t := 4) (u := 1) (ρ := 1)
  (by norm_num) (by norm_num) (by norm_num)

example :
    let X := Real.exp 120
    let ε : ℝ := 1 / 6
    let B : ℝ := 1
    let Y := windowY X ε
    let W := Real.exp 50
    let u := Real.exp 48
    0 < ε ∧ ε ≤ 7 / 18 ∧ 0 < B ∧
      Y ^ (5 / 8 : ℝ) ≤ W ∧ W ≤ Y * (Real.log X ^ B) ^ (-4 : ℤ) ∧
      (1 : ℝ) ≤ Real.log X ^ B ∧
      (1 : DirichletCharacter ℂ 1).IsPrimitive ∧
      Y ^ (3 / 5 : ℝ) ≤ u ∧ u ≤ 3 * W := by
  dsimp only
  have hY : windowY (Real.exp 120) (1 / 6) = Real.exp 80 := by
    rw [windowY, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    norm_num
  have hYE (p : ℝ) : Real.exp 80 ^ p = Real.exp (80 * p) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hY, hYE, hYE, Real.log_exp, Real.rpow_one]
  have h30 : (120 : ℝ) ^ (4 : ℕ) ≤ Real.exp 30 := by
    rw [show (30 : ℝ) = (30 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (show (120 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (30 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 30)
  have hW : Real.exp 50 ≤ Real.exp 80 * (120 : ℝ) ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ Real.exp 50 * Real.exp 30 := mul_le_mul_of_nonneg_left h30 (by positivity)
      _ = Real.exp 80 := by rw [← Real.exp_add]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hW, by norm_num,
    DirichletCharacter.isPrimitive_one_level_one, by norm_num,
    (Real.exp_le_exp.mpr (by norm_num : (48 : ℝ) ≤ 50)).trans
      (by linarith [Real.exp_pos 50])⟩

/-- With the full square window, taking the square root gives a natural
interval with a strict lower endpoint and a closed upper endpoint. -/
theorem full_square_filter_eq_floors {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : t + u ≤ v) :
    (Finset.range (⌊Real.sqrt v⌋₊ + 1)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) =
    Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
  ext m
  have htu : 0 ≤ t + u := add_nonneg ht hu
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLo : t < (m : ℝ) ^ 2 ↔ Real.sqrt t < (m : ℝ) := by
    simpa only [Real.sq_sqrt ht] using sq_lt_sq₀ (Real.sqrt_nonneg t) hm
  have hHi : (m : ℝ) ^ 2 ≤ t + u ↔ (m : ℝ) ≤ Real.sqrt (t + u) := by
    simpa only [Real.sq_sqrt htu] using sq_le_sq₀ hm (Real.sqrt_nonneg (t + u))
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range_succ_iff,
    Nat.floor_lt (Real.sqrt_nonneg t), Nat.le_floor_iff (Real.sqrt_nonneg (t + u)),
    Nat.le_floor_iff (Real.sqrt_nonneg v), hLo, hHi]
  exact ⟨fun h => h.2, fun h => ⟨h.2.trans (Real.sqrt_le_sqrt hv), h⟩⟩

/-- Removing the principal term from the full sum incurs a counting error
strictly less than one after changing to the square-root variable. -/
theorem full_square_count_error_lt_one {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : t + u ≤ v) :
    |(((Finset.range (⌊Real.sqrt v⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) -
      (Real.sqrt (t + u) - Real.sqrt t)| < 1 := by
  rw [full_square_filter_eq_floors ht hu hv, Nat.card_Ioc]
  have hroot := Real.sqrt_le_sqrt (le_add_of_nonneg_right hu : t ≤ t + u)
  rw [Nat.cast_sub (Nat.floor_mono hroot), abs_lt]
  constructor <;>
    linarith [Nat.floor_le (Real.sqrt_nonneg t), Nat.floor_le (Real.sqrt_nonneg (t + u)),
      Nat.sub_one_lt_floor (Real.sqrt t), Nat.sub_one_lt_floor (Real.sqrt (t + u))]

example := full_square_count_error_lt_one (t := 4) (u := 5) (v := 16)
  (by norm_num) (by norm_num) (by norm_num)

end LeanLab.KumchevLiu2007.BlockSplit628
