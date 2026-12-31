import LeanLab.KumchevLiu2007.DecompF13516

/-!
SPLIT decomposition for `leaf_montgomery_vaughan_square_t13516` in
`KumchevLiu2007.DecompF13516.lean`.
Splits the Montgomery-Vaughan square moment bound into the band-to-interval
integral comparison, the general logarithmic polynomial mean-square estimate,
the character coefficient norm-sum bound, the support cardinality and support
range bounds, and the final elementary arithmetic domination estimate.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the Montgomery-Vaughan square estimate.
The frequency band is contained in the symmetric interval, so the square
moment integral over the band is at most the square moment integral over the
interval `Icc (-(2 * T)) (2 * T)` for any coefficient function. -/
theorem leaf_mv_band_subset_integral_t13516 (a T : ℝ) (hT : 0 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S c t‖ ^ 2) ≤
    (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) := by
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact setIntegral_mono_set hcont.integrableOn_Icc
    (Eventually.of_forall fun t => by positivity)
    (Eventually.of_forall fun t ht => abs_le.mp ht.2)

/-- LEAF. Step 2 of the Montgomery-Vaughan square estimate.
General mean-square bound for a logarithmic polynomial whose support lies in
`{1, ..., N}`: the integral over `Icc (-R) R` of the squared norm is at most
`2 * (R + N)` times the coefficient squared-norm sum. -/
theorem leaf_mv_mean_square_t13516 (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + (N : ℝ)) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  let A := ∑ n ∈ S, ‖c n‖ ^ 2
  let freq : ℕ → ℝ := fun n => 2 * Real.pi * Real.log n
  let d := 2 * Real.pi / (N : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) (hne : m ≠ n) :
      d ≤ |freq m - freq n| := by
    have hspacing := LeanLab.Linnik.HilbertCosecant.log_nat_spacing hN m
      (Finset.mem_Icc.mpr (hS m hm)) n (Finset.mem_Icc.mpr (hS n hn)) hne
    calc
      d = (2 * Real.pi) * (1 / (N : ℝ)) := by dsimp [d]; ring
      _ ≤ (2 * Real.pi) * |Real.log m - Real.log n| :=
        mul_le_mul_of_nonneg_left hspacing (by positivity)
      _ = |freq m - freq n| := by
        dsimp [freq]
        rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  have hphase (n : ℕ) (t : ℝ) :
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) = LeanLab.PNTPort.LargeSieve.e (Real.log n * t) := by
    simp only [freq, LeanLab.PNTPort.LargeSieve.e]
    congr 1
    push_cast
    ring
  have hcoef : 2 * Real.pi / d = (N : ℝ) := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]
  have hpos := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c R
  have hneg := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c (-R)
  simp_rw [hphase, hcoef] at hpos hneg
  change |(∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
    (N : ℝ) * A at hpos
  change |(∫ t in (0 : ℝ)..(-R), ‖logPolynomial S c t‖ ^ 2) - (-R) * A| ≤
    (N : ℝ) * A at hneg
  rw [intervalIntegral.integral_symm (a := -R) (b := (0 : ℝ))] at hneg
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R)]
  have h1 := (abs_le.mp hpos).2
  have h2 := (abs_le.mp hneg).1
  change _ ≤ 2 * (R + (N : ℝ)) * A
  linarith

/-- LEAF. Step 3 of the Montgomery-Vaughan square estimate.
The squared norms of a Dirichlet character summed over any finite set of
natural numbers are at most the cardinality of the set. -/
theorem leaf_mv_coeff_sum_le_card_t13516 (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    (∑ p ∈ S, ‖χ p‖ ^ 2) ≤ (S.card : ℝ) := by
  calc ∑ p ∈ S, ‖χ p‖ ^ 2 ≤ ∑ _p ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _hp
        exact pow_le_one₀ (norm_nonneg (χ p)) (χ.norm_le_one p)
    _ = (S.card : ℝ) := by simp

/-- Private helper: cardinality bound for the factor support set. -/
private theorem factorSupport_card_le_div_t13516_k7q2 (M z : ℝ)
    (hM : 0 ≤ M) (hz : 0 < z) :
    ((factorSupport M z).card : ℝ) ≤ M / z := by
  have hdiv : 0 ≤ M / z := div_nonneg hM hz.le
  have hsub : factorSupport M z ⊆ Finset.Icc 1 ⌊M / z⌋₊ := by
    intro p hp
    simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_hr, hpr, _hzle, hple⟩ := hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_le, (Nat.le_floor_iff hdiv).2 hple⟩
  calc ((factorSupport M z).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊M / z⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊M / z⌋₊ : ℝ) := by
        simp
    _ ≤ M / z := Nat.floor_le hdiv

/-- LEAF. Step 4 of the Montgomery-Vaughan square estimate.
Eventually the prime support `factorSupport (Real.sqrt Y) z0` has cardinality
at most `Y ^ (1 / 4) * P ^ 2`, where `P = Real.log X ^ B` and
`z0 = Task506b.z0 X B ε`. -/
theorem leaf_mv_support_card_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (S.card : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  dsimp only
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hLpos : 0 < Real.log X := Real.log_pos hX
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
  have hzpos : 0 < Task506b.z0 X B ε := by
    change 0 < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos (-2))
  have hcard := factorSupport_card_le_div_t13516_k7q2 (Real.sqrt (windowY X ε))
    (Task506b.z0 X B ε) (Real.sqrt_nonneg _) hzpos
  have hPneg : (Real.log X ^ B) ^ (-2 : ℤ) = ((Real.log X ^ B) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  have hYdiv : windowY X ε ^ (1 / 2 : ℝ) / windowY X ε ^ (1 / 4 : ℝ) =
      windowY X ε ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hYpos]; norm_num
  have heq : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
    change Real.sqrt (windowY X ε) /
        (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) = _
    rw [Real.sqrt_eq_rpow, hPneg]
    calc windowY X ε ^ (1 / 2 : ℝ) /
          (windowY X ε ^ (1 / 4 : ℝ) * ((Real.log X ^ B) ^ 2)⁻¹)
        = (windowY X ε ^ (1 / 2 : ℝ) / windowY X ε ^ (1 / 4 : ℝ)) *
            (Real.log X ^ B) ^ 2 := by
          field_simp [hPpos.ne', hYpos.ne']
      _ = windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by rw [hYdiv]
  exact hcard.trans_eq heq

/-- LEAF. Step 5 of the Montgomery-Vaughan square estimate.
Eventually the natural number `N = floor (Real.sqrt Y)` is positive. -/
theorem leaf_mv_support_N_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      0 < ⌊Real.sqrt Y⌋₊ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  dsimp only
  have hX0 : 0 < X := by linarith
  have hY1 : 1 < windowY X ε := by
    change 1 < X ^ (7 / 12 + ε / 2)
    exact Real.one_lt_rpow hX (by linarith)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (windowY X ε) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hY1.le
  exact Nat.floor_pos.mpr hsqrt

/-- LEAF. Step 6 of the Montgomery-Vaughan square estimate.
Eventually every prime in the support lies between `1` and
`N = floor (Real.sqrt Y)`. -/
theorem leaf_mv_support_subset_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Real.sqrt Y⌋₊
      ∀ p ∈ S, 1 ≤ p ∧ p ≤ N := by
  let θ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let a := θ / 4
  have ha : 0 < a := by dsimp [a]; linarith [hθ]
  have hlittle := isLittleO_rpow_exp_pos_mul_atTop (s := 2 * B) (b := a) ha
  have hLbound : ∀ᶠ L : ℝ in atTop, L ^ (2 * B) ≤ Real.exp (a * L) := by
    have h := hlittle.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    have hnormf : ‖L ^ (2 * B)‖ = L ^ (2 * B) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)]
    have hnormg : ‖Real.exp (a * L)‖ = Real.exp (a * L) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnormf, hnormg] at hL
    linarith
  have hBev : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * B) ≤ X ^ a := by
    filter_upwards [Real.tendsto_log_atTop.eventually hLbound,
      eventually_gt_atTop (0 : ℝ)] with X hX hXpos
    have hExp : Real.exp (a * Real.log X) = X ^ a := by
      rw [Real.rpow_def_of_pos hXpos a, mul_comm]
    simpa [hExp] using hX
  filter_upwards [hBev, eventually_gt_atTop (1 : ℝ)] with X hXa hX
  dsimp only
  have hX0 : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos hX
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hY14 : windowY X ε ^ (1 / 4 : ℝ) = X ^ a := by
    rw [windowY, ← Real.rpow_mul hX0.le]
    congr 1
    dsimp [a, θ]; ring
  have hL2B : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast (Real.log X ^ B) 2, ← Real.rpow_mul hLpos.le]
    congr 1; push_cast; ring
  have hP2z : (Real.log X ^ B) ^ (-2 : ℤ) = (Real.log X ^ (2 * B))⁻¹ := by
    rw [zpow_neg, zpow_ofNat, hL2B]
  have hz1 : 1 ≤ Task506b.z0 X B ε := by
    have hpos : 0 < Real.log X ^ (2 * B) := Real.rpow_pos_of_pos hLpos _
    have hone : 1 ≤ X ^ a / Real.log X ^ (2 * B) := (one_le_div hpos).2 hXa
    change 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
    rw [hY14, hP2z]
    rwa [div_eq_mul_inv] at hone
  intro p hp
  simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨_hr, hpr, _hzle, hple⟩ := hp
  refine ⟨hpr.one_le, ?_⟩
  have hsqrt0 : 0 ≤ Real.sqrt (windowY X ε) := Real.sqrt_nonneg _
  have hpres : (p : ℝ) ≤ Real.sqrt (windowY X ε) / Task506b.z0 X B ε := hple
  have hdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε ≤ Real.sqrt (windowY X ε) :=
    div_le_self hsqrt0 hz1
  exact (Nat.le_floor_iff hsqrt0).2 (hpres.trans hdiv)

/-- LEAF. Step 7 of the Montgomery-Vaughan square estimate.
The elementary eventual arithmetic domination: with `Y`, `P`, `T` and `N` as
in the statement, eventually
`2 * (2 * T + N) * (Y ^ (1 / 4) * P ^ 2) ≤ Y * P ^ (-6)`. -/
theorem leaf_mv_arithmetic_budget_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let N := ⌊Real.sqrt Y⌋₊
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤
        Y * P ^ (-6 : ℤ) := by
  let θ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let a := 3 * θ / 8
  have ha : 0 < a := by dsimp [a]; linarith [hθ]
  have hlittle := isLittleO_rpow_exp_pos_mul_atTop (s := 12 * B) (b := a / 2) (by linarith [ha, hθ])
  have hLbound : ∀ᶠ L : ℝ in atTop, 16 * L ^ (12 * B) ≤ Real.exp (a * L) := by
    have h := hlittle.bound (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    have hnormf : ‖L ^ (12 * B)‖ = L ^ (12 * B) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)]
    have hnormg : ‖Real.exp ((a / 2) * L)‖ = Real.exp ((a / 2) * L) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnormf, hnormg] at hL
    have h16 : 16 * L ^ (12 * B) ≤ Real.exp ((a / 2) * L) := by linarith
    refine h16.trans ?_
    rw [Real.exp_le_exp]
    nlinarith
  have hAev : ∀ᶠ X : ℝ in atTop, 16 * (Real.log X) ^ (12 * B) ≤ X ^ a := by
    filter_upwards [Real.tendsto_log_atTop.eventually hLbound,
      eventually_gt_atTop (0 : ℝ)] with X hX hXpos
    have hExp : Real.exp (a * Real.log X) = X ^ a := by
      rw [Real.rpow_def_of_pos hXpos a, mul_comm]
    simpa [hExp] using hX
  have hlittle2 := isLittleO_rpow_exp_pos_mul_atTop (s := 8 * B) (b := θ / 4) (by linarith [hθ])
  have hLbound2 : ∀ᶠ L : ℝ in atTop, 16 * L ^ (8 * B) ≤ Real.exp (θ / 4 * L) := by
    have h := hlittle2.bound (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    have hnormf : ‖L ^ (8 * B)‖ = L ^ (8 * B) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)]
    have hnormg : ‖Real.exp ((θ / 4) * L)‖ = Real.exp ((θ / 4) * L) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnormf, hnormg] at hL
    linarith
  have hBev : ∀ᶠ X : ℝ in atTop, 16 * (Real.log X) ^ (8 * B) ≤ X ^ (θ / 4) := by
    filter_upwards [Real.tendsto_log_atTop.eventually hLbound2,
      eventually_gt_atTop (0 : ℝ)] with X hX hXpos
    have hExp : Real.exp (θ / 4 * Real.log X) = X ^ (θ / 4) := by
      rw [Real.rpow_def_of_pos hXpos (θ / 4), mul_comm]
    simpa [hExp] using hX
  filter_upwards [hAev, hBev, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hXa hXb hX hL1
  dsimp only
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos hX
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL0 B
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  let E := windowY X ε ^ (1 / 8 : ℝ)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hYpos _
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hE1 : 1 ≤ E := by
    have hY1 : 1 ≤ windowY X ε := by
      change 1 ≤ X ^ (7 / 12 + ε / 2)
      exact Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) hθ.le
    exact Real.one_le_rpow hY1 (by norm_num)
  have hpow (k : ℕ) : windowY X ε ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY8 : windowY X ε = E ^ 8 := by rw [← hpow]; norm_num
  have hY14 : windowY X ε ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt (windowY X ε) = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  have hY18 : windowY X ε ^ (1 / 8 : ℝ) = E := rfl
  have hTeq : highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2 =
      E ^ 3 * (Real.log X ^ B) ^ 4 := by
    unfold highCutoff
    rw [hY2, hY18]
    field_simp [hE0.ne']
  have hN : (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ) ≤ E ^ 4 := by
    rw [← hY2]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hE3 : E ^ 3 = X ^ a := by
    rw [hE, ← Real.rpow_mul_natCast hX0.le]
    congr 1
    dsimp [a, θ]; ring
  have hE2 : E ^ 2 = X ^ (θ / 4) := by
    rw [hE, ← Real.rpow_mul_natCast hX0.le]
    congr 1
    dsimp [θ]; ring
  have hP12 : (Real.log X ^ B) ^ (12 : ℕ) = (Real.log X) ^ (12 * B) := by
    rw [← Real.rpow_natCast (Real.log X ^ B) 12, ← Real.rpow_mul hL0.le]
    congr 1; push_cast; ring
  have hP8 : (Real.log X ^ B) ^ (8 : ℕ) = (Real.log X) ^ (8 * B) := by
    rw [← Real.rpow_natCast (Real.log X ^ B) 8, ← Real.rpow_mul hL0.le]
    congr 1; push_cast; ring
  have hP2 : (Real.log X ^ B) ^ (2 : ℕ) = (Real.log X) ^ (2 * B) := by
    rw [← Real.rpow_natCast (Real.log X ^ B) 2, ← Real.rpow_mul hL0.le]
    congr 1; push_cast; ring
  have h11 : 4 * E ^ 5 * (Real.log X ^ B) ^ (12 : ℕ) ≤ (1 / 2 : ℝ) * E ^ 8 := by
    rw [hP12]
    have h := Real.rpow_nonneg hL0.le (12 * B)
    have hE5 : 0 ≤ E ^ 5 := by positivity
    calc 4 * E ^ 5 * (Real.log X) ^ (12 * B)
        = E ^ 5 * (4 * (Real.log X) ^ (12 * B)) := by ring
      _ ≤ E ^ 5 * (X ^ a / 4) := by
          apply mul_le_mul_of_nonneg_left _ hE5
          nlinarith [hXa]
      _ ≤ (1 / 2 : ℝ) * E ^ 8 := by
          rw [← hE3]; nlinarith [pow_nonneg hE0.le 8]
  have h22 : 2 * E ^ 6 * (Real.log X ^ B) ^ (8 : ℕ) ≤ (1 / 2 : ℝ) * E ^ 8 := by
    rw [hP8]
    have h := Real.rpow_nonneg hL0.le (8 * B)
    have hE6 : 0 ≤ E ^ 6 := by positivity
    calc 2 * E ^ 6 * (Real.log X) ^ (8 * B)
        = E ^ 6 * (2 * (Real.log X) ^ (8 * B)) := by ring
      _ ≤ E ^ 6 * (X ^ (θ / 4) / 8) := by
          apply mul_le_mul_of_nonneg_left _ hE6
          nlinarith [hXb]
      _ ≤ (1 / 2 : ℝ) * E ^ 8 := by
          rw [← hE2]; nlinarith [pow_nonneg hE0.le 8, Real.rpow_nonneg hX0.le (θ / 4)]
  have hmain : 2 * (2 * (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2)
      + (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ)) *
      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) ≤
      4 * E ^ 5 * (Real.log X ^ B) ^ 6 + 2 * E ^ 6 * (Real.log X ^ B) ^ 2 := by
    rw [hTeq, hY14]
    have hP6 : (Real.log X ^ B) ^ 6 = (Real.log X) ^ (6 * B) := by
      rw [← Real.rpow_natCast (Real.log X ^ B) 6, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    have hNnn : 0 ≤ (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ) := Nat.cast_nonneg _
    have hstep : 2 * (2 * (E ^ 3 * (Real.log X ^ B) ^ 4) + (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ))
        ≤ 2 * (2 * (E ^ 3 * (Real.log X ^ B) ^ 4) + E ^ 4) := by
      have := hN
      linarith
    calc 2 * (2 * (E ^ 3 * (Real.log X ^ B) ^ 4) + (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ)) *
          (E ^ 2 * (Real.log X ^ B) ^ 2)
        ≤ 2 * (2 * (E ^ 3 * (Real.log X ^ B) ^ 4) + E ^ 4) *
          (E ^ 2 * (Real.log X ^ B) ^ 2) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = 4 * E ^ 5 * (Real.log X ^ B) ^ 6 + 2 * E ^ 6 * (Real.log X ^ B) ^ 2 := by ring
  have hcomb : (4 * E ^ 5 * (Real.log X ^ B) ^ 6 + 2 * E ^ 6 * (Real.log X ^ B) ^ 2) *
        (Real.log X ^ B) ^ 6 ≤ E ^ 8 := by
    have e1 : 4 * E ^ 5 * (Real.log X ^ B) ^ 6 * (Real.log X ^ B) ^ 6 =
        4 * E ^ 5 * (Real.log X ^ B) ^ (12 : ℕ) := by ring
    have e2 : 2 * E ^ 6 * (Real.log X ^ B) ^ 2 * (Real.log X ^ B) ^ 6 =
        2 * E ^ 6 * (Real.log X ^ B) ^ (8 : ℕ) := by ring
    calc (4 * E ^ 5 * (Real.log X ^ B) ^ 6 + 2 * E ^ 6 * (Real.log X ^ B) ^ 2) *
          (Real.log X ^ B) ^ 6
        = 4 * E ^ 5 * (Real.log X ^ B) ^ (12 : ℕ) + 2 * E ^ 6 * (Real.log X ^ B) ^ (8 : ℕ) := by
          rw [add_mul, e1, e2]
      _ ≤ (1 / 2 : ℝ) * E ^ 8 + (1 / 2 : ℝ) * E ^ 8 := by linarith [h11, h22]
      _ ≤ E ^ 8 := by linarith [pow_nonneg hE0.le 8]
  have hP6nn : 0 ≤ (Real.log X ^ B) ^ 6 := by positivity
  have hPE : (0 : ℝ) < (Real.log X ^ B) ^ 6 := by positivity
  have hfin : windowY X ε * (Real.log X ^ B) ^ (-6 : ℤ) = E ^ 8 / (Real.log X ^ B) ^ 6 := by
    rw [hY8, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [hfin]
  rw [le_div_iff₀ hPE]
  calc 2 * (2 * (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2)
        + (⌊Real.sqrt (windowY X ε)⌋₊ : ℝ)) *
        (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) * (Real.log X ^ B) ^ 6
      ≤ (4 * E ^ 5 * (Real.log X ^ B) ^ 6 + 2 * E ^ 6 * (Real.log X ^ B) ^ 2) *
        (Real.log X ^ B) ^ 6 :=
        mul_le_mul_of_nonneg_right hmain hP6nn
    _ ≤ E ^ 8 := hcomb

/-- Assembly theorem: Montgomery-Vaughan square moment bound proved from the
seven LEAF lemmas above with no `sorry`. -/
theorem leaf_montgomery_vaughan_square_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  filter_upwards [leaf_mv_support_N_pos_t13516 B ε hB hB' hε,
    leaf_mv_support_subset_t13516 B ε hB hB' hε,
    leaf_mv_support_card_t13516 B ε hB hB' hε,
    leaf_mv_arithmetic_budget_t13516 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ)] with X hN hsub hcard hbudget hX
  dsimp only at hN hsub hcard hbudget ⊢
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let N := ⌊Real.sqrt Y⌋₊
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP0 : 0 ≤ P := Real.rpow_nonneg (Real.log_nonneg hX) B
  have hT0 : 0 ≤ T := by
    dsimp [T, highCutoff]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg Y) (sq_nonneg P))
        (Real.rpow_pos_of_pos hYpos _).le) (sq_nonneg P)
  have hband := leaf_mv_band_subset_integral_t13516 (P ^ (64 : ℕ) / 2) T hT0 S
    (fun p => χ p)
  have hmvt := leaf_mv_mean_square_t13516 S (fun p => χ p) N hN
    (fun p hp => hsub p hp) (2 * T) (by linarith)
  have hcoeff := leaf_mv_coeff_sum_le_card_t13516 q hq χ S
  have hfactor_nonneg : 0 ≤ 2 * (2 * T + (N : ℝ)) := by positivity
  have hsum_nonneg : 0 ≤ ∑ p ∈ S, ‖χ p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmvt2 :
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    calc
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
          ≤ 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2) := hmvt
      _ ≤ 2 * (2 * T + (N : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcoeff hfactor_nonneg
      _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
            mul_le_mul_of_nonneg_left hcard hfactor_nonneg
  calc
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
        ≤ (∫ t in Set.Icc (-(2 * T)) (2 * T),
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) := hband
    _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hmvt2
    _ ≤ Y * P ^ (-6 : ℤ) := hbudget

end

end LeanLab.KumchevLiu2007.BlockSplit628
