/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30Window988
import LeanLab.BHP1997.Lemma30Prefix988
import LeanLab.BHP1997.Lemma30FourthMoment988
import LeanLab.BHP1997.Lemma30Ranges988

namespace LeanLab.BHP1997.Lemma30

open Classical Complex MeanValue132 MeasureTheory Filter Set DecompC165b

/-- Page 45, display 5.6. The square root of the product of the two
logarithmic fourth-moment factors is bounded by a fixed constant times
the sum of their logarithmic exponents. -/
theorem lemma30_fourth_moment_log_product {x C C₉ B₉ : ℝ} (hlog : 1 ≤ Real.log x)
    (_hC : 0 ≤ C) (hC₉ : 0 ≤ C₉) (hB₉ : 0 ≤ B₉) (K : ℕ) :
    Real.sqrt ((2 * Real.pi ^ 3 * C ^ 4 * (3 * Real.log x) ^ K) *
      (C₉ * Real.log x ^ B₉)) ≤
      Real.sqrt (2 * Real.pi ^ 3 * C ^ 4 * 3 ^ K * C₉) * Real.log x ^ ((K : ℝ) + B₉) := by
  let L := Real.log x
  let A := 2 * Real.pi ^ 3 * C ^ 4 * 3 ^ K * C₉
  have hL : 0 < L := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 1 ≤ L ^ ((K : ℝ) + B₉) := Real.one_le_rpow hlog (by positivity)
  have hid : (2 * Real.pi ^ 3 * C ^ 4 * (3 * L) ^ K) * (C₉ * L ^ B₉) =
      A * L ^ ((K : ℝ) + B₉) := by
    rw [Real.rpow_add hL, Real.rpow_natCast, mul_pow]
    dsimp [A]
    ring
  change Real.sqrt ((2 * Real.pi ^ 3 * C ^ 4 * (3 * L) ^ K) *
      (C₉ * L ^ B₉)) ≤ A.sqrt * L ^ ((K : ℝ) + B₉)
  rw [hid, Real.sqrt_mul hA]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hZ)) (Real.sqrt_nonneg _)

/-- CONDITIONAL on Lemma 9. Pages 44 and 45, display 5.6. The uncut grouped
product obeys the translated weighted mean-square bound in the nonprincipal
range. The first fourth moment comes from the fixed-modulus hybrid bound. -/
theorem lemma30_prefix_product_window (h9 : MeanValue132.Lemma9) :
    ∃ B₉ C₉ : ℝ, 0 ≤ B₉ ∧ 0 < C₉ ∧
      ∀ (q M B : ℕ) [NeZero q] (a : ℕ → ℂ) {x Y U C H : ℝ},
        Real.exp 1 ≤ x → 1 ≤ Y → 2 ≤ U → U ≤ Y → 4 * Y + 1 ≤ x →
        (q : ℝ) ≤ U → Y ≤ U ^ 2 → (M : ℝ) ≤ x → 0 ≤ C → 0 ≤ H →
        (∀ n, ‖a n‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) →
        (∀ n, M < n → a n = 0) →
        (q : ℝ) * U * ((q : ℝ) * U + M ^ 2) ≤ H ^ 2 →
        ∀ v : ℝ, |v| ≤ U →
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ∫ t in (-Y)..Y,
              ‖(∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) /
                (n : ℂ) ^ Thm4.half (t + v)) * MeanValue132.partialSum (2 * Y) χ (t + v)‖ ^ 2 /
                  (U ^ 2 + t ^ 2)) ≤
            4 * Real.sqrt
              ((2 * Real.pi ^ 3 * C ^ 4 * (3 * Real.log x) ^ (2 ^ (2 * (2 * B + 1)) : ℕ)) *
                (C₉ * Real.log x ^ B₉)) * H / U ^ 2 := by
  classical
  obtain ⟨B₉, C₉, hB₉, hC₉, hR9⟩ := lemma9_window_fourth_moment h9
  refine ⟨B₉, C₉, hB₉, hC₉, ?_⟩
  intro q M B _ a x Y U C H hx hY hU hUY hYx hqU hYU hMx hC hH ha hcut hbase v hv
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let V (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  let R (χ : DirichletCharacter ℂ q) := MeanValue132.partialSum (2 * Y) χ
  let V₀ := 2 * Real.pi ^ 3 * C ^ 4 * (3 * Real.log x) ^ (2 ^ (2 * (2 * B + 1)) : ℕ)
  let R₀ := C₉ * Real.log x ^ B₉
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hV₀ : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hR (χ : DirichletCharacter ℂ q) : Continuous (R χ) := by
    change Continuous (fun t => ∑ n ∈ Finset.Icc 1 ⌊2 * Y⌋₊,
      χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t)
    simpa only [one_mul] using dirichlet_prefix_continuous χ (fun _ => 1) ⌊2 * Y⌋₊
  apply product_window_of_fourth_moments X hU0 (by linarith) (Nat.cast_nonneg q)
    hV₀ hR₀ hH (fun χ => dirichlet_prefix_continuous χ a M) hR _ _ hbase hv
  · intro r hUr _
    have hr : 1 ≤ r := by linarith
    have hM2 : (M : ℝ) ^ 2 ≤ (r / U) * (M : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hU0).mpr hUr)
    have hm :
        ((q : ℝ) * r + (M : ℝ) ^ 2) ≤ (r / U) * ((q : ℝ) * U + (M : ℝ) ^ 2) := by
      rw [mul_add, show r / U * ((q : ℝ) * U) = (q : ℝ) * r by field_simp]
      linarith
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in (-r)..r, ‖V χ t‖ ^ 4 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
        intro χ _ _
        exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
      _ ≤ V₀ * ((q : ℝ) * r + M ^ 2) :=
        dirichlet_prefix_fourth_moment_log q M B a hx hMx hr hC ha hcut
      _ ≤ _ := by
        rw [mul_assoc V₀]
        exact mul_le_mul_of_nonneg_left hm hV₀
  · intro r hUr hrY
    have hr : 2 ≤ r := hU.trans hUr
    have hrx : r + 1 ≤ x := by linarith
    have hqR := hqU.trans hUr
    have hYR : Y ≤ r ^ 2 := hYU.trans (pow_le_pow_left₀ hU0.le hUr 2)
    have h := hR9 x (2 * Y) r q hx (by linarith) (by linarith) hr hrx hq hqR
      (mul_le_mul_of_nonneg_left hYR (by norm_num))
    change (∑ χ ∈ X, ∫ t in (-r)..r, ‖MeanValue132.partialSum (2 * Y) χ t‖ ^ 4) ≤ _
    have h' : (∑ χ ∈ X, ∫ t in (-r)..r, ‖MeanValue132.partialSum (2 * Y) χ t‖ ^ 4) ≤
        C₉ * (q : ℝ) * r * Real.log x ^ B₉ := by
      convert h using 1
      apply Finset.sum_congr
      · ext χ; simp [X]
      · intro χ hχ; rfl
    refine h'.trans_eq ?_
    dsimp [R₀]
    field_simp [hU0.ne']

/-- CONDITIONAL on Lemma 9. Pages 44 and 45, displays 5.1 and 5.6.
The grouped product with the sharp window has a power-saving mean-square
bound from the two fourth moments and a small-power coefficient bound. -/
theorem lemma30_sharp_product_bound (h9 : MeanValue132.Lemma9) (B : ℕ)
    (C C₂ : ℝ) (hC : 0 ≤ C) (_hC₂ : 0 ≤ C₂) :
    ∃ D₁ D₂ b : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ b ∧
      ∀ (q M : ℕ) [NeZero q] (a : ℕ → ℂ) {x Y Q ε : ℝ},
        0 < ε → Real.exp 1 ≤ x → 16 ≤ Y → 4 * Y + 1 ≤ x →
        (q : ℝ) ≤ Q → Q ≤ Y ^ (1 / 16 : ℝ) →
        2 * Real.pi ≤ Y ^ (1 / 8 : ℝ) → Y ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 →
        (M : ℝ) ≤ Y ^ (3 / 4 : ℝ) →
        (∀ n, ‖a n‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) →
        (∀ n, M < n → a n = 0) →
        let U := Y / (q * Q)
        let L := ⌊2 * Y⌋₊
        let r (n : ℕ) := if n ≤ L then (1 : ℂ) else 0
        let d (m : ℕ) := ∑ n ∈ m.divisors, a n * r (m / n)
        (q : ℝ) * U * ((q : ℝ) * U + M ^ 2) ≤ (5 * Y ^ (1 - ε / 2)) ^ 2 →
        (∀ m ∈ Finset.Icc 1 (M * L), ‖d m‖ ≤ C₂ * Y ^ (1 / 32 : ℝ)) →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in (-Y)..Y,
            ‖∑ m ∈ (Finset.Icc 1 (M * L)).filter
                (fun m : ℕ => Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y),
              d m * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
                (U ^ 2 + t ^ 2)) ≤
          D₁ * (Y ^ (1 - ε / 2) * Real.log x ^ b) / U ^ 2 + D₂ * Y ^ (13 / 16 : ℝ) / U ^ 2 := by
  classical
  obtain ⟨B₉, C₉, hB₉, hC₉, hmean⟩ := lemma30_prefix_product_window h9
  let k : ℕ := 2 ^ (2 * (2 * B + 1))
  let P := Real.sqrt (2 * Real.pi ^ 3 * C ^ 4 * 3 ^ k * C₉)
  let F := (4 / Real.pi) * (Real.log (1 + 2 * Real.pi) + 1)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hF : 0 ≤ F := by
    dsimp [F]
    have h := Real.log_nonneg (show 1 ≤ 1 + 2 * Real.pi by linarith [Real.pi_pos])
    positivity
  refine ⟨40 * P * F ^ 2, 1280 * Real.pi ^ 3 * C₂ ^ 2, (k : ℝ) + B₉ + 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro q M _ a x Y Q ε hε hx hY hYx hqQ hQ hπ hδ hM ha hcut
  dsimp only
  let U : ℝ := Y / (q * Q)
  let L : ℕ := ⌊2 * Y⌋₊
  let r (n : ℕ) := if n ≤ L then (1 : ℂ) else 0
  let d (m : ℕ) := ∑ n ∈ m.divisors, a n * r (m / n)
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let K := Y ^ (3 / 4 : ℝ)
  let δ := Y ^ (-(1 / 4 : ℝ))
  let V := 5 * Y ^ (1 - ε / 2)
  let H := 4 * Real.sqrt
      ((2 * Real.pi ^ 3 * C ^ 4 * (3 * Real.log x) ^ k) * (C₉ * Real.log x ^ B₉)) * V / U ^ 2
  intro hbase hd
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hQ0 : 0 < Q := hq0.trans_le hqQ
  have hQ1 : 1 ≤ Q := hq1.trans hqQ
  have hU0 : 0 < U := div_pos hY0 (mul_pos hq0 hQ0)
  have hUle : U ≤ Y := div_le_self hY0.le (one_le_mul_of_one_le_of_one_le hq1 hQ1)
  have hQ4 : Q ≤ Y ^ (1 / 4 : ℝ) := hQ.trans
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  obtain ⟨hqU, hYU⟩ := case0_cutoff_time_lower hY1 hq0 hqQ hQ4
  have hU2 : 2 ≤ U := by nlinarith
  have hqUY : (q : ℝ) * U ≤ Y := by
    have hh : (q : ℝ) * U = Y / Q := by dsimp [U]; field_simp
    rw [hh]
    exact div_le_self hY0.le hQ1
  have hYle : Y ≤ x := by linarith
  have hKle : K ≤ Y := by
    have hh := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    simpa only [Real.rpow_one] using hh
  have hMx : (M : ℝ) ≤ x := hM.trans (hKle.trans hYle)
  have hN : ((M * L : ℕ) : ℝ) ≤ 2 * Y ^ (7 / 4 : ℝ) := by
    push_cast
    calc
      (M : ℝ) * (L : ℝ) ≤ K * (2 * Y) :=
        mul_le_mul hM (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
      _ = 2 * Y ^ (7 / 4 : ℝ) := by
        have hKY : K * Y = Y ^ (7 / 4 : ℝ) := calc
          K * Y = Y ^ (3 / 4 : ℝ) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hY0]; norm_num
        rw [← hKY]; ring
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < δ := by dsimp [δ]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hshift : 2 * Real.pi * K ≤ U := fejer_scale_within_window hY1 hq0 hqQ hQ hπ
  have hprod (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (∑ m ∈ Finset.Icc 1 (M * L), d m * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t) =
      (∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) *
        MeanValue132.partialSum (2 * Y) χ t := by
    have hr (n : ℕ) (hn : L < n) : r n = 0 := by simp [r, not_le.mpr hn]
    have hp := dirichlet_prefix_product χ t a r hcut hr
    have he : (∑ n ∈ Finset.Icc 1 L, r n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) =
        MeanValue132.partialSum (2 * Y) χ t := by
      unfold MeanValue132.partialSum
      apply Finset.sum_congr rfl
      intro n hn
      simp [r, (Finset.mem_Icc.mp hn).2]
    rw [he] at hp
    exact hp.symm
  have hwindow (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
      (∑ χ ∈ X, ∫ t in (-Y)..Y, ‖∑ m ∈ Finset.Icc 1 (M * L),
        d m * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half (t - (2 * Real.pi * K) * v)‖ ^ 2 /
          (U ^ 2 + t ^ 2)) ≤ H := by
    have hp : |-(2 * Real.pi * K) * v| ≤ U := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * K)]
      exact (mul_le_of_le_one_right (by positivity) (abs_le.mpr hv)).trans hshift
    have hh := hmean q M B a hx hY1 hU2 hUle hYx hqU hYU hMx hC hV ha hcut hbase
      (-(2 * Real.pi * K) * v) hp
    change (∑ χ ∈ X, ∫ t in (-Y)..Y, ‖∑ m ∈ Finset.Icc 1 (M * L),
      d m * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half (t - (2 * Real.pi * K) * v)‖ ^ 2 /
        (U ^ 2 + t ^ 2)) ≤ H
    refine le_trans (b := _) ?_ hh
    apply le_of_eq
    apply Finset.sum_congr
    · ext χ; simp [X]
    · intro χ _
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [hprod, neg_mul, sub_eq_add_neg]
  have hs := sharp_dirichlet_polynomial_window q (M * L) X d hY0 hK hD hδ hY0.le
    (by linarith : 1 ≤ U) hqUY hH hd hwindow
  refine hs.trans ?_
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)).mpr hx
  have hFL := fejer_frequency_norm_scale hx hY1 hYle
  have hFL0 : 0 ≤ (2 * max (Real.log (2 * Y) - Real.log Y) 2) / Real.pi *
      Real.log (1 + 2 * Real.pi * K) := by
    have hlogK : 0 ≤ Real.log (1 + 2 * Real.pi * K) :=
      Real.log_nonneg (by linarith [mul_pos (by positivity : 0 < 2 * Real.pi) hK])
    have hmax : 0 ≤ max (Real.log (2 * Y) - Real.log Y) 2 :=
      (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
    positivity
  have hPL := lemma30_fourth_moment_log_product hlogx hC hC₉.le hB₉ k
  have hE := fejer_error_power_saving hY1 (by positivity : 0 ≤ (q : ℝ) * U) hqUY
    (Nat.cast_nonneg (M * L)) hN
  have hH' : H ≤ 4 * (P * Real.log x ^ ((k : ℝ) + B₉)) * V / U ^ 2 := by
    dsimp [H, P]
    gcongr
  have hErrPow : (C₂ * Y ^ (1 / 32 : ℝ)) ^ 2 * (80 * Y ^ (3 / 4 : ℝ)) =
      80 * C₂ ^ 2 * Y ^ (13 / 16 : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hY0.le]
    have he : (1 / 32 : ℝ) * ↑(2 : ℕ) = 1 / 16 := by norm_num
    rw [he]
    calc
      _ = 80 * C₂ ^ 2 * (Y ^ (1 / 16 : ℝ) * Y ^ (3 / 4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hY0]; norm_num
  have hMainPow : (F * Real.log x) ^ 2 * (4 * (P * Real.log x ^ ((k : ℝ) + B₉)) * V / U ^ 2) =
      20 * P * F ^ 2 * (Y ^ (1 - ε / 2) * Real.log x ^ ((k : ℝ) + B₉ + 2)) / U ^ 2 := by
    have hl0 : 0 < Real.log x := by linarith
    have he : Real.log x ^ (2 : ℕ) * Real.log x ^ ((k : ℝ) + B₉) =
        Real.log x ^ ((k : ℝ) + B₉ + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl0]
      congr 1
      push_cast
      ring
    dsimp [V]
    rw [mul_pow]
    calc
      _ = (20 * P * F ^ 2 * (Y ^ (1 - ε / 2) *
        (Real.log x ^ (2 : ℕ) * Real.log x ^ ((k : ℝ) + B₉)))) / U ^ 2 := by ring
      _ = _ := by rw [he]
  calc
    _ ≤ 2 * ((F * Real.log x) ^ 2 *
        (4 * (P * Real.log x ^ ((k : ℝ) + B₉)) * V / U ^ 2) +
        (8 * Real.pi ^ 3 / U ^ 2) * ((C₂ * Y ^ (1 / 32 : ℝ)) ^ 2 *
          (80 * Y ^ (3 / 4 : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add
      · exact mul_le_mul (pow_le_pow_left₀ hFL0 hFL 2) hH' hH (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (sq_nonneg _)) (by positivity)
    _ = _ := by rw [hMainPow, hErrPow]; ring

/-- CONDITIONAL on the divisor-count power bound. Pages 12 and 45. A divisor-bound coefficient is bounded by a fixed
constant times Y to one thirty-second throughout the extended product
interval. -/
theorem lemma30_divisor_coefficient_small
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) {Y : ℝ}, 1 ≤ Y →
      (m : ℝ) ≤ 2 * Y ^ (7 / 4 : ℝ) →
      C * (m.divisors.card : ℝ) ^ B ≤ D * Y ^ (1 / 32 : ℝ) := by
  let p : ℝ := 1 / 64
  let η := p / B
  have hη : 0 < η := by dsimp [η, p]; positivity
  obtain ⟨L, hL, h⟩ := hgrowth η hη
  refine ⟨C * L ^ B * (2 : ℝ) ^ p, by positivity, fun m Y hY hm => ?_⟩
  have hY0 := zero_lt_one.trans_le hY
  have hηB : η * B = p := by dsimp [η]; field_simp
  calc
    _ ≤ C * (L * (m : ℝ) ^ η) ^ B :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (h m) hB.le) hC
    _ = C * L ^ B * (m : ℝ) ^ p := by
      rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg m), hηB]
      ring
    _ ≤ C * L ^ B * (2 * Y ^ (7 / 4 : ℝ)) ^ p := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by dsimp [p]; positivity))
        (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hY0.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by norm_num [p]))
        (by positivity)

/-- Page 44. On the short interval the support cutoff for the product
agrees with the paper's natural-number interval as soon as the grouped
prefix has positive length. -/
theorem rightInterval_eq_product_filter {ε x : ℝ} {M : ℕ}
    (hY : 0 ≤ x ^ (11 / 20 + ε)) (hM : 1 ≤ M) :
    let Y := x ^ (11 / 20 + ε)
    rightInterval ε x = (Finset.Icc 1 (M * ⌊2 * Y⌋₊)).filter
      (fun n : ℕ => Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) := by
  dsimp [rightInterval]
  ext n
  rw [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  have he₁ : ⌊x ^ (11 / 20 + ε)⌋₊ < n ↔ x ^ (11 / 20 + ε) < (n : ℝ) :=
    Nat.floor_lt hY
  have he₂ : n ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ ↔ (n : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.le_floor_iff (by positivity)
  rw [← he₁, ← he₂]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨⟨by omega, hu.trans (by simpa using Nat.mul_le_mul_right ⌊2 * x ^ (11 / 20 + ε)⌋₊ hM)⟩,
      hl, hu⟩
  · exact fun h => h.2



set_option maxHeartbeats 1100000 in
/-- CONDITIONAL on Lemma 9 and the divisor-count power bound.
Pages 44, 45 and 49. The truncated Möbius estimate is uniform in families
with fixed coefficient bound and support cutoff. -/
theorem lemma34_truncated_display51_cutoff
    (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {ε B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (C₀ : ℝ)
    (Dcut : ℝ → ℝ) (hDcut : ∀ᶠ x : ℝ in atTop, 1 ≤ Dcut x ∧ Dcut x ≤ x ^ (ε / 2)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ℝ → ℕ → ℝ),
        (∀ x n, |a x n| ≤ C₀ * ((n.divisors.card : ℕ) : ℝ) ^ B) →
        (∀ (x : ℝ) (n : ℕ), (x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) → a x n = 0) →
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, a x n *
                ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                  (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ Dcut x),
                  (ArithmeticFunction.moebius d : ℝ)) : ℝ) *
                χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  classical
  let C := max C₀ 1
  let B₁ := max B 0 + 1
  let B₂ : ℕ := ⌈B₁⌉₊
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hB : 0 < B₁ := by dsimp [B₁]; linarith [le_max_right B 0]
  obtain ⟨D, hD, hsmall⟩ := lemma30_divisor_coefficient_small hgrowth (show 0 < B₁ + 1 by linarith) hC
  obtain ⟨D₁, D₂, b, hD₁, hD₂, hb, hsharp⟩ := lemma30_sharp_product_bound h9 B₂ C D hC hD
  intro A hA
  have hα : 0 < 11 / 20 + ε := by linarith
  have hxevent := lemma34_eventual_window_ranges hε hε8
  have hlog1 := window_power_absorbs_logs hα (show 0 < ε / 2 by linarith) A b
  have hlog2 := window_power_absorbs_logs hα (by norm_num : (0 : ℝ) < 3 / 16) A 0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hxevent.and (hDcut.and (hlog1.and hlog2)))
  let T := max T₀ (D₁ + D₂)
  have hT : 0 ≤ T := (add_nonneg hD₁ hD₂).trans (le_max_right _ _)
  refine ⟨T, hT, fun a hC₀ hcut x hx q hq hqQ => ?_⟩
  have ha' (x : ℝ) (n : ℕ) : |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B :=
    (hC₀ x n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let Y := x ^ (11 / 20 + ε)
  let Q := (sieveQ ε x : ℝ)
  let U := Y / ((q : ℝ) * Q)
  let N := Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  let γ := Dcut x
  let M := ⌊N * γ⌋₊
  let L := ⌊2 * Y⌋₊
  let P := Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
  let r (n : ℕ) := if n ≤ L then (1 : ℝ) else 0
  let c (k : ℕ) := ∑ n ∈ k.divisors, a x n *
    (if (k / n) ∣ P ∧ ((k / n : ℕ) : ℝ) ≤ γ then
      (ArithmeticFunction.moebius (k / n) : ℝ) else 0)
  let d (m : ℕ) := ∑ n ∈ m.divisors, c n * r (m / n)
  obtain ⟨⟨hxe, hY, hYx, hπ, hδ, hQl, hQu⟩, hγ, hℓ1, hℓ2⟩ := hT₀ x ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hY0 : 0 < Y := by change 16 ≤ Y at hY; linarith
  have hY1 : 1 ≤ Y := by change 16 ≤ Y at hY; linarith
  have hQ0 : 0 < Q := by
    change 0 < (sieveQ ε x : ℝ)
    exact_mod_cast (show 0 < sieveQ ε x from hq.trans hqQ)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hU0 : 0 < U := div_pos hY0 (mul_pos hq0 hQ0)
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 (by norm_num at hε8 ⊢; linarith)
  have hγ1 : 1 ≤ γ := hγ.1
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using one_le_mul_of_one_le_of_one_le hN1 hγ1)
  have hM0 : (M : ℝ) ≤ N * γ := Nat.floor_le (by positivity)
  have hQlow : Y ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) / 4 ≤ Q := by
    convert hQl using 3 <;> norm_num [Y, Q]
  have hQhigh : Q ≤ Y ^ (1 / 16 : ℝ) := by
    refine hQu.trans (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
    norm_num
  obtain ⟨hM, hbase⟩ := lemma34_prefix_base_scale hε hε8 hx1 q M hq hqQ hQlow
    (hM0.trans (mul_le_mul_of_nonneg_left hγ.2 (by positivity : 0 ≤ N)))
  have hcoeff (n : ℕ) := truncated_grouped_coefficient (D := γ) (a x) hC (by positivity : 0 ≤ N)
    (ha' x) (hcut x) P n
  have hc (n : ℕ) : |c n| ≤ C * (n.divisors.card : ℝ) ^ B₁ := (hcoeff n).1
  have hcM (n : ℕ) (hn : M < n) : c n = 0 :=
    (hcoeff n).2 ((Nat.floor_lt (by positivity : 0 ≤ N * γ)).mp hn)
  have hcB (n : ℕ) : ‖(c n : ℂ)‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B₂ := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_natCast]
    by_cases hn : n = 0
    · subst n; simp [c]; positivity
    have hk : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    exact (hc n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil B₁)) hC)
  have hL : (L : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hML : ((M * L : ℕ) : ℝ) ≤ 2 * Y ^ (7 / 4 : ℝ) := by
    push_cast
    refine (mul_le_mul hM hL (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    have hmul : Y ^ (3 / 4 : ℝ) * Y = Y ^ (7 / 4 : ℝ) := calc
      _ = Y ^ (3 / 4 : ℝ) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hY0]; norm_num
    rw [← hmul]; ring
  have hd (m : ℕ) (hm : m ∈ Finset.Icc 1 (M * L)) : ‖(d m : ℂ)‖ ≤ D * Y ^ (1 / 32 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hr (n : ℕ) : |r n| ≤ 1 := by by_cases hn : n ≤ L <;> simp [r, hn]
    refine (bounded_cofactor_divisor_bound c r hC hB.le hc hr m).trans ?_
    exact hsmall m hY1 ((by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (M * L : ℕ)).trans hML)
  have hqQ' : (q : ℝ) ≤ Q := by
    change (q : ℝ) ≤ (sieveQ ε x : ℝ)
    exact_mod_cast hqQ
  have hh := hsharp q M (fun n => (c n : ℂ)) hε hxe hY hYx hqQ'
    hQhigh hπ hδ hM hcB (fun n hn => by simp [hcM n hn]) hbase
  have hcast (m : ℕ) :
      (∑ n ∈ m.divisors, (c n : ℂ) * (if m / n ≤ L then (1 : ℂ) else 0)) = (d m : ℂ) := by
    simp only [d, Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : m / n ≤ L <;> simp [r, hn]
  have hd' (m : ℕ) (hm : m ∈ Finset.Icc 1 (M * L)) :
      ‖∑ n ∈ m.divisors, (c n : ℂ) * (if m / n ≤ L then (1 : ℂ) else 0)‖ ≤ D * Y ^ (1 / 32 : ℝ) := by
    rw [hcast]
    exact hd m hm
  have hmain := hh hd'
  dsimp only at hmain
  have hP : P ≠ 0 := by
    unfold P Thm2.primorialBelow
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.1.ne_zero)
  have hId (m : ℕ) (hm : m ∈ rightInterval ε x) :
      (∑ n ∈ m.divisors, (c n : ℂ) * (if m / n ≤ L then (1 : ℂ) else 0)) =
      ((∑ n ∈ m.divisors, a x n *
        ∑ k ∈ P.divisors.filter (fun k : ℕ => k ∣ m / n ∧ (k : ℝ) ≤ γ),
          (ArithmeticFunction.moebius k : ℝ)) : ℝ) := by
    have hmL : m ≤ L := (Finset.mem_Ioc.mp hm).2
    rw [hcast]
    exact congrArg (fun u : ℝ => (u : ℂ)) (truncated_divisor_sum_prefix (a x) hmL hP γ).symm
  have hI := rightInterval_eq_product_filter (ε := ε) (x := x) hY0.le hM1
  have hpol (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (∑ m ∈ rightInterval ε x,
        ((∑ n ∈ m.divisors, a x n *
          ∑ k ∈ P.divisors.filter (fun k : ℕ => k ∣ m / n ∧ (k : ℝ) ≤ γ),
            (ArithmeticFunction.moebius k : ℝ)) : ℝ) * χ (m : ZMod q) /
              (m : ℂ) ^ Thm4.half t) =
      ∑ m ∈ (Finset.Icc 1 (M * L)).filter (fun m : ℕ => Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y),
        (∑ n ∈ m.divisors, (c n : ℂ) * (if m / n ≤ L then (1 : ℂ) else 0)) *
          χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t := by
    apply Finset.sum_congr hI
    intro m hm
    rw [hId m (by rw [hI]; exact hm)]
  have hmain' :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-Y)..Y, ‖∑ m ∈ rightInterval ε x,
          ((∑ n ∈ m.divisors, a x n *
            ∑ k ∈ P.divisors.filter (fun k : ℕ => k ∣ m / n ∧ (k : ℝ) ≤ γ),
              (ArithmeticFunction.moebius k : ℝ)) : ℝ) * χ (m : ZMod q) /
                (m : ℂ) ^ Thm4.half t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
        D₁ * (Y ^ (1 - ε / 2) * Real.log x ^ b) / U ^ 2 + D₂ * Y ^ (13 / 16 : ℝ) / U ^ 2 := by
    refine le_trans (b := _ ) ?_ hmain
    apply le_of_eq
    apply Finset.sum_congr
    · ext χ; simp
    · intro χ _
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2 / (U ^ 2 + t ^ 2)) (hpol χ t)
  have hℓ1' : Y ^ (1 - ε / 2) * Real.log x ^ b ≤ Y * Real.log x ^ (-A) := hℓ1
  have hℓ2' : Y ^ (13 / 16 : ℝ) ≤ Y * Real.log x ^ (-A) := by
    norm_num only [Real.rpow_zero, mul_one, show (1 : ℝ) - 3 / 16 = 13 / 16 by norm_num] at hℓ2
    exact hℓ2
  have hbound : D₁ * (Y ^ (1 - ε / 2) * Real.log x ^ b) / U ^ 2 +
      D₂ * Y ^ (13 / 16 : ℝ) / U ^ 2 ≤ T * (Y / U ^ 2) * Real.log x ^ (-A) := by
    calc
      _ ≤ D₁ * (Y * Real.log x ^ (-A)) / U ^ 2 + D₂ * (Y * Real.log x ^ (-A)) / U ^ 2 := by
        exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ1' hD₁) (sq_nonneg _))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ2' hD₂) (sq_nonneg _))
      _ = (D₁ + D₂) * (Y / U ^ 2) * Real.log x ^ (-A) := by ring
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc T]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (div_nonneg hY0.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _))
  simpa [Y, U, Q, P, γ] using hmain'.trans hbound

/-- CONDITIONAL on Lemma 9 and the divisor-count power bound.
Pages 44, 45 and 49. The truncated Möbius estimate is uniform in families
with fixed coefficient bound and support cutoff. -/
theorem lemma34_truncated_display51_uniform
    (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {ε B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (C₀ : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ℝ → ℕ → ℝ),
        (∀ x n, |a x n| ≤ C₀ * ((n.divisors.card : ℕ) : ℝ) ^ B) →
        (∀ (x : ℝ) (n : ℕ), (x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) → a x n = 0) →
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, a x n *
                ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                  (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                  (ArithmeticFunction.moebius d : ℝ)) : ℝ) *
                χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  apply lemma34_truncated_display51_cutoff h9 hgrowth (B := B) hε hε8 C₀ (fun x => x ^ (ε / 2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact ⟨Real.one_le_rpow hx (by linarith), le_rfl⟩

/-- CONDITIONAL on Lemma 9 and the divisor-count power bound. Pages 44,
45 and 49. The truncated Möbius part of the Lemma 34 coefficient
satisfies display 5.1 for the nonprincipal characters. -/
theorem lemma34_truncated_display51
    (h9 : MeanValue132.Lemma9)
    (hgrowth : ∀ η : ℝ, 0 < η →
      ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ L * (n : ℝ) ^ η)
    {ε B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ)
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcut : ∀ (x : ℝ) (n : ℕ), (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) → a x n = 0) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, a x n *
                ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                  (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                  (ArithmeticFunction.moebius d : ℝ)) : ℝ) *
                χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀⟩ := ha
  intro A hA
  obtain ⟨C, hC, h⟩ := lemma34_truncated_display51_uniform h9 hgrowth (B := B) hε hε8 C₀ A hA
  exact ⟨C, hC, h a hC₀ hcut⟩

end LeanLab.BHP1997.Lemma30
