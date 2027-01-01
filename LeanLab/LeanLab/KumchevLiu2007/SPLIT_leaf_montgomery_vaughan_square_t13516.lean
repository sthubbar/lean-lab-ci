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
    (Eventually.of_forall fun t => sq_nonneg _)
    (Eventually.of_forall fun _ ht => abs_le.mp ht.2)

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
  calc
    _ ≤ ∑ _p ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun p _ => pow_le_one₀ (norm_nonneg (χ p)) (χ.norm_le_one p)
    _ = _ := by simp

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
  filter_upwards [leaf_factor_support_card_bound_t13516 B ε hB hε,
    leaf_factor_support_exponent_gap_t13516 B ε hB hB' hε] with X hcard hratio
  dsimp only at hcard hratio ⊢
  exact hcard.trans hratio

/-- LEAF. Step 5 of the Montgomery-Vaughan square estimate.
Eventually the natural number `N = floor (Real.sqrt Y)` is positive. -/
theorem leaf_mv_support_N_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      0 < ⌊Real.sqrt Y⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  intro Y
  have hY : 1 ≤ Y :=
    Real.one_le_rpow hX (show 0 ≤ 7 / 12 + ε / 2 by linarith)
  exact Nat.floor_pos.mpr (by simpa using Real.sqrt_le_sqrt hY)

/-- LEAF. Step 6 of the Montgomery-Vaughan square estimate.
Eventually every prime in the support lies between `1` and
`N = floor (Real.sqrt Y)`. -/
theorem leaf_mv_support_subset_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Real.sqrt Y⌋₊
      ∀ p ∈ S, 1 ≤ p ∧ p ≤ N := by
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := θ / 4) (2 * B) (by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with X hsmall hX hlog
  intro Y S N p hp
  let P := Real.log X ^ B
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hlog0 : 0 ≤ Real.log X := zero_le_one.trans hlog
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _
  have hY : 1 ≤ Y := Real.one_le_rpow hX hθ.le
  have hPsmall : P ^ 2 ≤ Y ^ (1 / 4 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _), one_mul] at hsmall
    change (Real.log X ^ B) ^ 2 ≤ (X ^ θ) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul_natCast hlog0, ← Real.rpow_mul hX0]
    simpa only [Nat.cast_ofNat, mul_comm B, div_eq_mul_inv, one_div, one_mul] using hsmall
  have hz : 1 ≤ Task506b.z0 X B ε := by
    change 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    exact (one_le_div (pow_pos hP _)).2 hPsmall
  simp only [S, factorSupport, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨_, hprime, _, hle⟩ := hp
  exact ⟨hprime.one_le, (Nat.le_floor_iff (Real.sqrt_nonneg Y)).2
    (hle.trans (div_le_self (Real.sqrt_nonneg Y) hz))⟩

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
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hexp : 0 < θ * (1 / 8 : ℝ) := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := θ * (1 / 8 : ℝ)) (B * 4) hexp).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hgap : ∀ᶠ X : ℝ in atTop, 2 * (Real.log X ^ B) ^ 4 ≤ (X ^ θ) ^ (1 / 8 : ℝ) := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with X hsmall hX
    have hX0 : 0 ≤ X := zero_le_one.trans hX
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _)] at hsmall
    rw [← Real.rpow_mul_natCast hL0, ← Real.rpow_mul hX0]
    norm_num at hsmall ⊢
    linarith only [hsmall]
  filter_upwards [hgap, eventually_gt_atTop (1 : ℝ)] with X hgap hX
  intro Y P T N
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos hX) _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : 0 < E := Real.rpow_pos_of_pos hY _
  have hpow (n : ℕ) : Y ^ ((1 / 8 : ℝ) * n) = E ^ n :=
    Real.rpow_mul_natCast hY.le _ _
  have hsqrt : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  have hquarter : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY8 : Y = E ^ 8 := by rw [← hpow]; norm_num
  have hT : T = E ^ 3 * P ^ 4 := by
    change Real.sqrt Y * P ^ 2 / E * P ^ 2 = _
    rw [hsqrt]
    field_simp
  have hT2 : 2 * T ≤ E ^ 4 := by
    rw [hT]
    calc
      _ = E ^ 3 * (2 * P ^ 4) := by ring
      _ ≤ E ^ 3 * E := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = _ := by ring
  have hN : (N : ℝ) ≤ E ^ 4 := hsqrt ▸ Nat.floor_le (Real.sqrt_nonneg Y)
  have hgap2 : 4 * P ^ 8 ≤ E ^ 2 := by
    calc
      4 * P ^ 8 = (2 * P ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (show 2 * P ^ 4 ≤ E from hgap) 2
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, hquarter, hY8]
  apply (le_div_iff₀ (pow_pos hP 6)).2
  calc
    _ ≤ 2 * (E ^ 4 + E ^ 4) * (E ^ 2 * P ^ 2) * P ^ 6 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hT2 hN) (by norm_num)) (by positivity))
        (by positivity)
    _ = E ^ 6 * (4 * P ^ 8) := by ring
    _ ≤ E ^ 6 * E ^ 2 := mul_le_mul_of_nonneg_left hgap2 (by positivity)
    _ = _ := by ring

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
