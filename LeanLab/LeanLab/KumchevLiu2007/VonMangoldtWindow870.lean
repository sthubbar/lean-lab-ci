import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer
import LeanLab.KumchevLiu2007.SquareWindowBounds

/-!
The additive square window in Kumchev and Liu, page 5, hypothesis A2.2.
Liu and Zhan 1997, Lemma 5.1 on pages 388 and 389, uses two dyadic
intervals without the cutoff in the square window. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory
open Eq33RouteD (short_sum_sq_intervalIntegrable)
open Split1122KLLemma34M1 (card_short_squares_le window_filter_eq log_saving_conv)

/-- The integral in Liu and Zhan 1997, Lemma 5.1, with a general coefficient.
For a positive block start and a width at most that start, the finite sum
contains every square in the required interval. -/
noncomputable def dyadicSquareEnergy (y u : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in y..2 * y, ‖∑ m ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2

/-- Removing the portion near the upper cutoff leaves two uncapped dyadic
energies. On the remaining terminal interval, use the count of squares
and the uniform coefficient bound. -/
theorem additiveSquareEnergy_le_dyadic_add_tail {Y u M : ℝ} (hY : 0 < Y)
    (hu : 0 ≤ u) (huY : u ≤ Y / 4) (hM : 0 ≤ M) (c : ℕ → ℂ)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ M) :
    additiveSquareEnergy Y u c ≤ dyadicSquareEnergy (Y / 4) u c +
      dyadicSquareEnergy (Y / 2) u c + u * (M * (u / Real.sqrt Y + 1)) ^ 2 := by
  set a := Y / 4 with ha
  set b := Y / 2 with hb
  set d := Y - u with hd
  let f (S : Finset ℕ) (t : ℝ) :=
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2
  let cap := squareWindow Y
  let raw (y : ℝ) := Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)
  have integrable (S : Finset ℕ) (v w : ℝ) : IntervalIntegrable (f S) volume v w :=
    short_sum_sq_intervalIntegrable S c u v w
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbd : b ≤ d := by dsimp [b, d]; linarith
  have hdY : d ≤ Y := by dsimp [d]; linarith
  have left : (∫ t in a..b, f cap t) = dyadicSquareEnergy a u c := by
    have eq : 2 * a = b := by dsimp [a, b]; ring
    unfold dyadicSquareEnergy
    rw [eq]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    change f cap t = f (raw a) t
    have hfilter := window_filter_eq Y a t u (le_refl _) ht.1.le
      (eq.symm ▸ ht.2.le) huY (by dsimp [b] at ht; linarith [ht.2])
    dsimp [f, cap, raw]
    rw [hfilter]
  have right : (∫ t in b..d, f cap t) ≤ dyadicSquareEnergy b u c := by
    have eq : 2 * b = Y := by dsimp [b]; ring
    unfold dyadicSquareEnergy
    rw [eq]
    change (∫ t in b..d, f cap t) ≤ ∫ t in b..Y, f (raw b) t
    have interior : (∫ t in b..d, f cap t) = ∫ t in b..d, f (raw b) t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hbd
      intro t ht
      have hfilter := window_filter_eq Y b t u hab ht.1.le
        (eq.symm ▸ (ht.2.le.trans hdY)) (huY.trans hab)
        (by dsimp [d] at ht; linarith [ht.2])
      dsimp [f, cap, raw]
      rw [hfilter]
    rw [interior]
    exact intervalIntegral.integral_mono_interval le_rfl hbd hdY
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable _ _ _)
  have edge : (∫ t in d..Y, f cap t) ≤ u * (M * (u / Real.sqrt Y + 1)) ^ 2 := by
    have bound : ∀ t ∈ Set.Icc d Y, f cap t ≤ (M * (u / Real.sqrt Y + 1)) ^ 2 := by
      intro t ht
      let S := cap.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
      change ‖∑ m ∈ S, c m‖ ^ 2 ≤ _
      have count : (S.card : ℝ) ≤ u / Real.sqrt Y + 1 :=
        card_short_squares_le cap Y t u hY (hab.trans (hbd.trans ht.1)) hu
      have hnorm : ‖∑ m ∈ S, c m‖ ≤ M * (u / Real.sqrt Y + 1) := calc
        _ ≤ ∑ m ∈ S, ‖c m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S, M := Finset.sum_le_sum fun m hm => hc m (Finset.mem_filter.mp hm).1
        _ = M * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left count hM
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine (intervalIntegral.integral_mono_on hdY (integrable _ _ _)
      intervalIntegrable_const bound).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, show Y - d = u by dsimp [d]; ring]
  change (∫ t in a..Y, f cap t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable cap a b) (integrable cap b Y),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable cap b d) (integrable cap d Y),
    left]
  linarith

/-- Two prefix estimates at square roots bound the dyadic square energy.
The coefficient sequence can be centered before forming the prefixes. -/
theorem dyadicSquareEnergy_le_of_prefix {y u R : ℝ} (hy : 1 ≤ y) (hu : 0 ≤ u)
    (huy : u ≤ y) (c : ℕ → ℂ)
    (hprefix : ∀ x ∈ Set.Icc (Real.sqrt y) (Real.sqrt (3 * y)),
      ‖∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, c m‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 4 * y * R ^ 2 := by
  let S := Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)
  unfold dyadicSquareEnergy
  refine (intervalIntegral.integral_mono_on (by linarith)
    (short_sum_sq_intervalIntegrable S c u y (2 * y))
    (intervalIntegrable_const (c := (2 * R) ^ 2)) (fun t ht => ?_)).trans_eq ?_
  · have ht0 : 0 ≤ t := by linarith [ht.1]
    have htu0 : 0 ≤ t + u := by linarith
    have hroots : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
    have hlo : Real.sqrt y ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1
    have hhi : Real.sqrt (t + u) ≤ Real.sqrt (3 * y) :=
      Real.sqrt_le_sqrt (by linarith [ht.2])
    have hab := Nat.floor_le_floor hroots
    have hset : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) =
        Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
      ext m
      rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (Real.sqrt_nonneg _),
        Nat.le_floor_iff (Real.sqrt_nonneg _), Real.sqrt_lt ht0 (Nat.cast_nonneg _),
        Real.le_sqrt (Nat.cast_nonneg _) htu0]
      refine ⟨And.right, fun hm => ⟨?_, hm⟩⟩
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor
        ((Real.le_sqrt_of_sq_le hm.2).trans hhi)))
    have hsum : (∑ m ∈ Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊, c m) =
        (∑ m ∈ Finset.Ioc 0 ⌊Real.sqrt (t + u)⌋₊, c m) -
        (∑ m ∈ Finset.Ioc 0 ⌊Real.sqrt t⌋₊, c m) := by
      rw [← Finset.sum_Ioc_consecutive c (Nat.zero_le _) hab]
      abel
    change ‖∑ m ∈ S.filter _, c m‖ ^ 2 ≤ (2 * R) ^ 2
    rw [hset, hsum]
    have h1 := hprefix (Real.sqrt t) ⟨hlo, hroots.trans hhi⟩
    have h2 := hprefix (Real.sqrt (t + u)) ⟨hlo.trans hroots, hhi⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- The fixed window estimate is conditional on the primitive character
restriction of Liu and Zhan 1997, Lemma 5.1, pages 388 and 389. The exponent
71 / 120 uses their epsilon equal to 1 / 60 before passing from sqrt y to y. -/
theorem block_square_vonMangoldt_primitive_energy_of_liu_zhan
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hLZ : ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
            K * u ^ 2 / Real.log y ^ (4 * B)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  classical
  obtain ⟨K, y0, hK, hLZ⟩ := hLZ
  have log_large : ∀ᶠ X : ℝ in Filter.atTop,
      max (12 * Real.log 4) (2 ^ (B + 1)) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have modulus_large : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have scale_large : ∀ᶠ X : ℝ in Filter.atTop, 4 * max y0 2 ≤ windowY X ε :=
    (tendsto_rpow_atTop (by linarith : 0 < 7 / 12 + ε / 2)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (log_large.and (modulus_large.and (scale_large.and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))))
  refine ⟨2 * K * (2 : ℝ) ^ (4 * B) + 48, max X0 2, by positivity, ?_⟩
  intro X hX W _hWlo hW q hq hqP χ hχ u hul huu
  obtain ⟨hlog, hP2, hscale, hL1⟩ := hX0 X ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε
  set L := Real.log X
  set P := (L ^ B) ^ (-4 : ℤ)
  set c := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)
  have hY8 : 8 ≤ Y := by
    have h := mul_le_mul_of_nonneg_left (le_max_right y0 (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [h, hscale]
  have hY : 0 < Y := by linarith
  have hL : 0 < L := by linarith
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL _
  have hP0 : 0 < P := zpow_pos hLP _
  have hP16 : P ≤ 1 / 16 := by
    change (L ^ B) ^ (-4 : ℤ) ≤ _
    rw [zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (L ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
  have hP_inv : P = (L ^ (4 * B))⁻¹ := by
    change (L ^ B) ^ (-4 : ℤ) = _
    rw [zpow_neg, zpow_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num [mul_comm]
  have huP : u ≤ 3 * (Y * P) := le_trans huu (mul_le_mul_of_nonneg_left hW (by norm_num))
  have huY : u ≤ Y / 4 := by
    have h := mul_le_mul_of_nonneg_left hP16 hY.le
    linarith only [huP, h, hY]
  have hs : Real.sqrt Y ≤ u := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)).trans hul
  have hu : 0 ≤ u := (Real.sqrt_nonneg Y).trans hs
  have hlog_left : L ≤ 2 * Real.log (Y / 4) := by
    rw [Real.log_div hY.ne' (by norm_num), show Real.log Y = (7 / 12 + ε / 2) * L by
      exact Real.log_rpow (by linarith : 0 < X) _]
    have h := (le_max_left (12 * Real.log 4) (2 ^ (B + 1))).trans hlog
    nlinarith only [h, mul_nonneg hε.le hL.le]
  have hq_div : L ^ B ≤ (L / 2) ^ (B + 1) := by
    rw [Real.div_rpow hL.le (by norm_num), Real.rpow_add hL, Real.rpow_one,
      le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlog) hLP.le
  have dyadic_bound (y : ℝ) (hy1 : Y / 4 ≤ y) (hy2 : y ≤ Y) :
      dyadicSquareEnergy y u c ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P := by
    have hy : 0 < y := by linarith
    have hy0 : y0 ≤ y := by
      have h := mul_le_mul_of_nonneg_left (le_max_left y0 (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h, hscale, hy1]
    have hly : L ≤ 2 * Real.log y := by
      have h := Real.log_le_log (by positivity : 0 < Y / 4) hy1
      linarith
    have hly0 : 0 < Real.log y := by linarith
    have huy : y ^ (71 / 120 : ℝ) < u :=
      ((Real.rpow_le_rpow hy.le hy2 (by norm_num)).trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < Y)
          (by norm_num : (71 / 120 : ℝ) < 3 / 5))).trans_le hul
    have hqy : (q : ℝ) ≤ Real.log y ^ (B + 1) :=
      hqP.trans (hq_div.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)))
    calc
      _ ≤ K * u ^ 2 / Real.log y ^ (4 * B) :=
        hLZ y hy0 u huy (huY.trans hy1) q hq hqy χ hχ
      _ ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 / L ^ (4 * B) :=
        log_saving_conv K u y L (4 * B) hK.le (by positivity) hL hly0 hly
      _ = K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P := by rw [hP_inv, div_eq_mul_inv]
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 2 * L := by
    intro m hm
    have hmem := (Finset.mem_filter.mp hm).2
    have hm0 : 0 < (m : ℝ) := (by positivity : 0 < Real.sqrt Y / 2).trans_le hmem.1
    have hmX : (m : ℝ) ≤ X := by
      have hYX : Y ≤ X := by
        calc
          Y ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = X := Real.rpow_one X
      have hprod : 0 ≤ (X - 1) * X := mul_nonneg (by linarith) (by linarith)
      have hroot : Real.sqrt Y ≤ X :=
        (Real.sqrt_le_left (by linarith)).2 (hYX.trans (by nlinarith only [hprod]))
      exact hmem.2.le.trans hroot
    unfold c squareCharacterCoefficient
    have hweight : ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ L := calc
      _ ≤ ArithmeticFunction.vonMangoldt m * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log m := by simpa only [mul_one] using ArithmeticFunction.vonMangoldt_le_log
      _ ≤ L := Real.log_le_log hm0 hmX
    have hcenter : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have edge : u * (2 * L * (u / Real.sqrt Y + 1)) ^ 2 ≤ 48 * u ^ 2 * P * L ^ 2 := by
    have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hunit : 1 ≤ u / Real.sqrt Y := (le_div_iff₀ hroot).2 (by simpa using hs)
    have hsquare :
        (2 * L * (u / Real.sqrt Y + 1)) ^ 2 ≤ (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
    calc
      _ ≤ u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 := mul_le_mul_of_nonneg_left hsquare hu
      _ = 16 * u ^ 2 * L ^ 2 * (u / Y) := by
        rw [show u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 =
          16 * u * L ^ 2 * (u / Real.sqrt Y) ^ 2 by ring,
          div_pow, Real.sq_sqrt hY.le]
        ring
      _ ≤ 16 * u ^ 2 * L ^ 2 * (3 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hY]
        linarith only [huP]
      _ = _ := by ring
  have hl := dyadic_bound (Y / 4) le_rfl (by linarith)
  have hr := dyadic_bound (Y / 2) (by linarith) (by linarith)
  have hdyadic : K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P ≤
      K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 := by
    nth_rw 1 [← mul_one (K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  refine (additiveSquareEnergy_le_dyadic_add_tail hY hu huY (by positivity) c hc).trans ?_
  calc
    _ ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 +
        K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 +
        48 * u ^ 2 * P * L ^ 2 :=
      add_le_add (add_le_add (hl.trans hdyadic) (hr.trans hdyadic)) edge
    _ = _ := by ring

/-- At the shortest width used for the von Mangoldt square energy, the
long interval Siegel Walfisz error envelope exceeds the pointwise scale
that would suffice for the energy estimate. The square interval length
here is Y to the power three fifths. -/
theorem long_interval_error_gt_short_scale (B c : ℝ) :
    ∀ᶠ Y : ℝ in Filter.atTop,
      Y ^ (3 / 5 : ℝ) / Real.sqrt Y * Real.log Y ^ (1 - 2 * B) <
        Real.sqrt Y * Real.exp (-c * Real.sqrt (Real.log Y)) := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((5 * c) ^ 2),
    (isLittleO_log_rpow_rpow_atTop (1 - 2 * B) (by norm_num : 0 < (1 / 10 : ℝ))).bound
      one_pos] with Y hY hlarge hlog
  have hY1 : 1 < Y := by linarith
  have hYp : 0 < Y := by linarith
  have hL : 0 ≤ Real.log Y := Real.log_nonneg hY1.le
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hYp.le _)] at hlog
  have hroot : 5 * c ≤ Real.sqrt (Real.log Y) := Real.le_sqrt_of_sq_le hlarge
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (Real.log Y))
  have hexp : Y ^ (-(1 / 5) : ℝ) ≤ Real.exp (-c * Real.sqrt (Real.log Y)) := by
    rw [Real.rpow_def_of_pos hYp]
    apply Real.exp_le_exp.mpr
    rw [← sq, Real.sq_sqrt hL] at hmul
    linarith only [hmul]
  calc
    _ = Y ^ (1 / 10 : ℝ) * Real.log Y ^ (1 - 2 * B) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hYp]
      norm_num
    _ ≤ Y ^ (1 / 10 : ℝ) * Y ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hYp.le _)
    _ = Y ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
    _ < Y ^ (3 / 10 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num)
    _ = Real.sqrt Y * Y ^ (-(1 / 5) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYp]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)

end LeanLab.KumchevLiu2007.BlockSplit628
