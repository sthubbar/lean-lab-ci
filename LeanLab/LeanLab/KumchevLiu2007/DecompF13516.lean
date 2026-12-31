import LeanLab.KumchevLiu2007.P09NonprincipalFactorFourthLeaves_t372
import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
SPLIT decomposition for `leaf_P09_factor_fourth_small_B_t372` in
`P09NonprincipalFactorFourthLeaves_t372.lean`.
Decomposes the small-exponent fourth moment bound for `0 < B < 1 / 10`
using Chebyshev prime counts and the Montgomery-Vaughan mean value theorem.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section


private theorem factorSupport_card_le_div_q8m4 (M z : ℝ)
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

private theorem logPolynomial_mean_square_t13516_q8m4 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + N) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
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

/-- The fourth moment of a logarithmic polynomial over primes at most N with
coefficients of norm at most one is at most four times R plus N squared times
the square of the number of primes. This is the mean value theorem applied to
the square of the polynomial. -/
private theorem prime_fourth_moment_mean_value_t13516_q8m4 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hN : 0 < N) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 4) ≤
      4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  let Q : Finset (ℕ × ℕ) := S ×ˢ S
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let Mset : Finset ℕ := Q.image f
  let b : ℕ → ℂ := fun m => ∑ x ∈ Q.filter (fun x => f x = m), c x.1 * c x.2
  have hQ : ∀ x ∈ Q, x.1 ∈ S ∧ x.2 ∈ S := fun x hx => Finset.mem_product.mp hx
  have hmaps : ∀ x ∈ Q, f x ∈ Mset := fun x hx => Finset.mem_image_of_mem f hx
  have hpoly (t : ℝ) : logPolynomial S c t ^ 2 = logPolynomial Mset b t := by
    have h1 : logPolynomial S c t ^ 2 =
        ∑ x ∈ Q, c x.1 * c x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t) := by
      unfold logPolynomial
      rw [sq, Finset.sum_mul_sum]
      dsimp only [Q]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).1.ne_zero
      dsimp only [f]
      rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
      ring
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
    unfold logPolynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hfib (m : ℕ) : (Q.filter (fun x => f x = m)).card ≤ 2 := by
    rcases (Q.filter (fun x => f x = m)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have hsub : Q.filter (fun y => f y = m) ⊆ {x, x.swap} := by
        intro y hy
        obtain ⟨hxQ, hxm⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyQ, hym⟩ := Finset.mem_filter.mp hy
        have hxy : y.1 * y.2 = x.1 * x.2 := hym.trans hxm.symm
        rcases prime_mul_eq_prime_mul_x4f9 (hS _ (hQ y hyQ).1).1 (hS _ (hQ y hyQ).2).1
            (hS _ (hQ x hxQ).1).1 (hS _ (hQ x hxQ).2).1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hb (m : ℕ) : ‖b m‖ ^ 2 ≤ 2 * ((Q.filter (fun x => f x = m)).card : ℝ) := by
    set K := Q.filter (fun x => f x = m)
    have hK : (K.card : ℝ) ≤ 2 := by exact_mod_cast hfib m
    have hnorm : ‖b m‖ ≤ K.card := by
      calc ‖b m‖ ≤ ∑ x ∈ K, ‖c x.1 * c x.2‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨h1, h2⟩ := hQ x (Finset.mem_filter.mp hx).1
          rw [norm_mul]
          calc ‖c x.1‖ * ‖c x.2‖ ≤ 1 * 1 :=
                mul_le_mul (hc _ h1) (hc _ h2) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = K.card := by simp
    calc ‖b m‖ ^ 2 ≤ (K.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * K.card := by nlinarith [Nat.cast_nonneg (α := ℝ) K.card]
  have hsum : ∑ m ∈ Mset, ‖b m‖ ^ 2 ≤ 2 * (S.card : ℝ) ^ 2 := by
    calc ∑ m ∈ Mset, ‖b m‖ ^ 2
        ≤ ∑ m ∈ Mset, 2 * ((Q.filter (fun x => f x = m)).card : ℝ) :=
          Finset.sum_le_sum fun m _ => hb m
      _ = 2 * (Q.card : ℝ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
      _ = 2 * (S.card : ℝ) ^ 2 := by
          dsimp only [Q]
          rw [Finset.card_product]
          push_cast
          ring
  have hM : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ N * N := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2⟩ := hQ x hx
    exact ⟨Nat.mul_pos (hS _ h1).1.pos (hS _ h2).1.pos, Nat.mul_le_mul (hS _ h1).2 (hS _ h2).2⟩
  have hI : (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 4) =
      ∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← hpoly, norm_pow, ← pow_mul]
  rw [hI]
  calc _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * ∑ m ∈ Mset, ‖b m‖ ^ 2 :=
        logPolynomial_mean_square_t13516_q8m4 Mset b (N * N) (Nat.mul_pos hN hN) hM R hR
    _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * (2 * (S.card : ℝ) ^ 2) := by gcongr
    _ = 4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by push_cast; ring

/-- LEAF. Class EASY. Step 1 of the small-exponent fourth moment proof.
The factor support set `factorSupport (Real.sqrt Y) z0` contains at most
`Y ^ (1 / 4) * P ^ 2` primes, each between `z0` and `Real.sqrt Y / z0`.
This bound follows directly from the definition of `factorSupport` and
the choice `z0 = Y ^ (1 / 4) * P ^ (-2)`. -/
theorem leaf_factor_support_card_bound_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      let S := factorSupport (Real.sqrt Y) z0
      (S.card : ℝ) ≤ Real.sqrt Y / z0 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  dsimp only
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hLpos : 0 < Real.log X := Real.log_pos hX
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
  have hzpos : 0 < Task506b.z0 X B ε := by
    change 0 < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos (-2))
  exact factorSupport_card_le_div_q8m4 (Real.sqrt (windowY X ε))
    (Task506b.z0 X B ε) (Real.sqrt_nonneg _) hzpos

/-- LEAF. Class EASY. Step 2 of the small-exponent fourth moment proof.
For `0 < B < 1 / 10`, the upper bound `Real.sqrt Y / z0 = Y ^ (1 / 4) * P ^ 2`
is eventually smaller than `Y ^ (1 / 2 - δ)` for some `δ > 0`.
This ensures the primes in the factor support are in a range where
Chebyshev bounds are effective. -/
theorem leaf_factor_support_exponent_gap_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      Real.sqrt Y / z0 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  dsimp only
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hLpos : 0 < Real.log X := Real.log_pos hX
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
  have hz0 : Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := rfl
  rw [hz0]
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hYdiv : Y ^ (1 / 2 : ℝ) / Y ^ (1 / 4 : ℝ) = Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hYpos]
    norm_num
  have hPneg : (P ^ (-2 : ℤ)) = (P ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_num
  rw [Real.sqrt_eq_rpow, hPneg]
  exact le_of_eq (by
    calc Y ^ (1 / 2 : ℝ) / (Y ^ (1 / 4 : ℝ) * (P ^ 2)⁻¹)
        = (Y ^ (1 / 2 : ℝ) / Y ^ (1 / 4 : ℝ)) * P ^ 2 := by
          field_simp [hPpos.ne', hYpos.ne']
      _ = Y ^ (1 / 4 : ℝ) * P ^ 2 := by rw [hYdiv])

/-- LEAF. Class MEDIUM. Step 3 of the small-exponent fourth moment proof.
Montgomery-Vaughan mean value theorem for the square of the prime factor
polynomial: for any primitive Dirichlet character `χ` modulo `q ≤ P`,
the integral of `‖logPolynomial S (χ ∘ coeff) t‖ ^ 2` over `P ^ 64 / 2 ≤ |t| ≤ 2 * T`
is bounded by `C * Y * P ^ (-6)` for some constant `C`, where
`S = factorSupport (Real.sqrt Y) z0` and `T = highCutoff Y P * P ^ 2`. -/
theorem leaf_montgomery_vaughan_square_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  let θ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let a := 3 * θ / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have hlittle := isLittleO_rpow_exp_pos_mul_atTop (s := 12 * B) (b := a / 2) (by positivity)
  have hLbound : ∀ᶠ L : ℝ in atTop, 8 * L ^ (12 * B) ≤ Real.exp (a * L) := by
    have h := hlittle.bound (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    have hnormf : ‖L ^ (12 * B)‖ = L ^ (12 * B) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)]
    have hnormg : ‖Real.exp ((a / 2) * L)‖ = Real.exp ((a / 2) * L) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnormf, hnormg] at hL
    have h8 : 8 * L ^ (12 * B) ≤ Real.exp ((a / 2) * L) := by linarith
    refine h8.trans ?_
    rw [Real.exp_le_exp]
    nlinarith
  have hAev : ∀ᶠ X : ℝ in atTop, 8 * (Real.log X) ^ (12 * B) ≤ X ^ a := by
    filter_upwards [Real.tendsto_log_atTop.eventually hLbound,
      eventually_gt_atTop (0 : ℝ)] with X hX hXpos
    have hExp : Real.exp (a * Real.log X) = X ^ a := by
      rw [Real.rpow_def_of_pos hXpos a, mul_comm]
    simpa [hExp] using hX
  filter_upwards [hAev, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hXa hX1 hL1
  intro Y P T S q _hq _hqP χ _hχ
  let L := Real.log X
  have hLpos : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hPpos : 0 < P := by
    change 0 < L ^ B
    exact Real.rpow_pos_of_pos hLpos B
  have hP1 : 1 ≤ P := by
    change 1 ≤ L ^ B
    exact Real.one_le_rpow hL1 hB.le
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) :=
    (Real.rpow_mul hX0.le _ _).symm
  have hE0 : 0 < E := Real.rpow_pos_of_pos hYpos _
  have hYgt1 : 1 < Y := by
    change 1 < X ^ (7 / 12 + ε / 2)
    exact Real.one_lt_rpow hX1 hθ
  have hEgt1 : 1 < E := by
    dsimp only [E]
    exact Real.one_lt_rpow hYgt1 (by norm_num)
  have hE1 : 1 ≤ E := hEgt1.le
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY8 : Y = E ^ 8 := by rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  let M := E ^ 2 * P ^ 2
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = M
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    dsimp only [M]
    field_simp
  have hTeq : T = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  have hT0 : 0 ≤ T := by rw [hTeq]; positivity
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hE2ge : 1 ≤ E ^ 2 := by
    simpa using one_le_pow₀ hE1 (n := 2)
  have hP2ge : 1 ≤ P ^ 2 := by
    simpa using one_le_pow₀ hP1 (n := 2)
  have hMge1 : 1 ≤ M := by
    dsimp only [M]
    exact one_le_mul_of_one_le_of_one_le hE2ge hP2ge
  let N := ⌊M⌋₊
  have hNpos : 0 < N := Nat.floor_pos.mpr hMge1
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hMpos.le
  have hz0pos : 0 < Task506b.z0 X B ε := by
    change 0 < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos (-2))
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ N := by
    intro p hp
    simp only [S, factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_hr, hpr, _hz, hpM⟩ := hp
    refine ⟨hpr, ?_⟩
    rw [hMeq] at hpM
    exact (Nat.le_floor_iff hMpos.le).2 hpM
  have hS' : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := fun p hp => ⟨(hS p hp).1.one_le, (hS p hp).2⟩
  have hsum : (∑ p ∈ S, ‖χ p‖ ^ 2) ≤ (S.card : ℝ) := by
    calc ∑ p ∈ S, ‖χ p‖ ^ 2 ≤ ∑ _p ∈ S, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _hp
          exact pow_le_one₀ (norm_nonneg (χ p)) (χ.norm_le_one p)
      _ = (S.card : ℝ) := by simp
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 2) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hband : (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤
      ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S (fun p => χ p) t‖ ^ 2 :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => abs_le.mp ht.2)
  have hmv := logPolynomial_mean_square_t13516_q8m4 S (fun p => χ p) N hNpos hS' (2 * T) (by linarith [hT0])
  have hcardM : (S.card : ℝ) ≤ M := by
    have hc := factorSupport_card_le_div_q8m4 (Real.sqrt Y)
      (Task506b.z0 X B ε) (Real.sqrt_nonneg _) hz0pos
    rwa [hMeq] at hc
  have h1 : 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2)
      ≤ 2 * (2 * T + M) * M := by
    have h2T_N_nn : 0 ≤ 2 * (2 * T + (N : ℝ)) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hstep1 : 2 * (2 * T + (N : ℝ)) ≤ 2 * (2 * T + M) := by linarith
    calc 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2)
        ≤ 2 * (2 * T + (N : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum h2T_N_nn
      _ ≤ 2 * (2 * T + M) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hstep1 (Nat.cast_nonneg S.card)
      _ ≤ 2 * (2 * T + M) * M :=
          mul_le_mul_of_nonneg_left hcardM (mul_nonneg (by norm_num) (by linarith))
  have hMleT : M ≤ T := by
    rw [hTeq]
    dsimp only [M]
    have hEP : 1 ≤ E * P ^ 2 :=
      one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ hP1)
    calc E ^ 2 * P ^ 2 = 1 * (E ^ 2 * P ^ 2) := by ring
      _ ≤ (E * P ^ 2) * (E ^ 2 * P ^ 2) :=
          mul_le_mul_of_nonneg_right hEP (by positivity)
      _ = E ^ 3 * P ^ 4 := by ring
  have hstep2 : 2 * (2 * T + M) * M ≤ 6 * E ^ 5 * P ^ 6 := by
    have h2 : 2 * T + M ≤ 3 * T := by linarith
    calc 2 * (2 * T + M) * M ≤ 2 * (3 * T) * M := by
          have := mul_le_mul_of_nonneg_right (show 2 * (2 * T + M) ≤ 2 * (3 * T) by linarith) hMpos.le
          simpa [mul_assoc] using this
      _ = 6 * T * M := by ring
      _ = 6 * E ^ 5 * P ^ 6 := by rw [hTeq]; dsimp only [M]; ring
  have hP12 : P ^ 12 = (Real.log X) ^ (12 * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hLpos.le]
    congr 1
    push_cast
    ring
  have hE3 : E ^ 3 = X ^ a := by
    rw [hE, ← Real.rpow_mul_natCast hX0.le]
    congr 1
    dsimp only [a, θ]
    ring
  have hbudget : 6 * P ^ 12 ≤ E ^ 3 := by
    rw [hP12, hE3]
    have hnonneg : 0 ≤ (Real.log X) ^ (12 * B) := Real.rpow_nonneg hLpos.le _
    have h6 : 6 * (Real.log X) ^ (12 * B) ≤ 8 * (Real.log X) ^ (12 * B) := by linarith
    exact h6.trans hXa
  calc (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
      ≤ ∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S (fun p => χ p) t‖ ^ 2 := hband
    _ ≤ 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2) := hmv
    _ ≤ 2 * (2 * T + M) * M := h1
    _ ≤ 6 * E ^ 5 * P ^ 6 := hstep2
    _ ≤ E ^ 8 * P ^ (-6 : ℤ) := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
        rw [le_div_iff₀ (by positivity : 0 < P ^ 6)]
        have heq : 6 * E ^ 5 * P ^ 6 * P ^ 6 = E ^ 5 * (6 * P ^ 12) := by ring
        rw [heq]
        calc E ^ 5 * (6 * P ^ 12) ≤ E ^ 5 * E ^ 3 :=
              mul_le_mul_of_nonneg_left hbudget (by positivity)
          _ = E ^ 8 := by ring
    _ = Y * P ^ (-6 : ℤ) := by rw [hY8]

/-- LEAF. Class MEDIUM. Step 4 of the small-exponent fourth moment proof.
L² to L⁴ bound for Dirichlet polynomials on short intervals:
if the L² norm of a Dirichlet polynomial is bounded by `M` on an interval `I`,
then its L⁴ norm is bounded by `M * (max frequency) ^ (1/2)` times the length of `I`.
Applied to the square of the prime factor polynomial with frequency bound `T`. -/
theorem leaf_L2_to_L4_short_interval_t13516 (T M : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M) (I : Set ℝ)
    (hI : I ⊆ {t : ℝ | -T ≤ t ∧ t ≤ T})
    (f : ℝ → ℂ)
    (hf : ∀ t ∈ I, ‖f t‖ ^ 2 ≤ M) :
    (∫ t in I, ‖f t‖ ^ 4) ≤ 2 * T * M ^ 2 := by
  have hvol_le : volume I ≤ ENNReal.ofReal (2 * T) := by
    have hsub : I ⊆ Set.Icc (-T) T := hI
    calc volume I ≤ volume (Set.Icc (-T) T) := measure_mono hsub
      _ = ENNReal.ofReal (2 * T) := by
        rw [Real.volume_Icc]
        congr 1
        ring
  have hvol : (volume I).toReal ≤ 2 * T := by
    have hb_ne : ENNReal.ofReal (2 * T) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hb_ne hvol_le
    have h2T : 0 ≤ 2 * T := by linarith
    rwa [ENNReal.toReal_ofReal h2T] at h
  have hC : ∀ t ∈ I, ‖(fun t : ℝ => ‖f t‖ ^ 4) t‖ ≤ M ^ 2 := by
    intro t ht
    have h1 : ‖f t‖ ^ 2 ≤ M := hf t ht
    have h0 : 0 ≤ ‖f t‖ ^ 2 := sq_nonneg _
    have hsq : (‖f t‖ ^ 2) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖f t‖ ^ 4 = (‖f t‖ ^ 2) ^ 2 := by ring
      _ ≤ M ^ 2 := hsq
  have hIlt : volume I < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
  have hint_norm := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := I) (f := fun t : ℝ => ‖f t‖ ^ 4) (C := M ^ 2)
    hIlt hC
  have hint_le : (∫ t in I, ‖f t‖ ^ 4) ≤ M ^ 2 * (volume I).toReal := by
    calc (∫ t in I, ‖f t‖ ^ 4) ≤ |∫ t in I, ‖f t‖ ^ 4| := le_abs_self _
      _ = ‖∫ t in I, ‖f t‖ ^ 4‖ := (Real.norm_eq_abs _).symm
      _ ≤ M ^ 2 * (volume I).toReal := hint_norm
  calc (∫ t in I, ‖f t‖ ^ 4) ≤ M ^ 2 * (volume I).toReal := hint_le
    _ ≤ M ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hvol (sq_nonneg M)
    _ = 2 * T * M ^ 2 := by ring

/-- LEAF. Class EASY. Step 5 of the small-exponent fourth moment proof.
Combining the L² bound with the L²→L⁴ estimate: for `0 < B < 1 / 10`,
the L⁴ norm of the prime factor polynomial over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
is bounded by `Y * P ^ (-12)` using the L² bound of `Y * P ^ (-6)` and
the frequency scale `T' = highCutoff Y P * P ^ 2`. -/
theorem leaf_combine_L4_bound_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by


  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  have hgap : 0 < 2 - 20 * B := by linarith
  have hlarge : ∀ᶠ L : ℝ in atTop, (8 * 40 ^ 2 : ℝ) ≤ L ^ (2 - 20 * B) :=
    (tendsto_rpow_atTop hgap).eventually (eventually_ge_atTop _)
  filter_upwards [Real.tendsto_log_atTop.eventually hlarge,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
      (eventually_ge_atTop (max 2 M0)),
    eventually_gt_atTop (0 : ℝ)] with X hL hL1 hX8 hX0
  intro Y P T' S q _hq _hqP χ _hχ
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hE2 : 2 ≤ E := by rw [hE]; exact (le_max_left _ _).trans hX8
  have hEM0 : M0 ≤ E := by rw [hE]; exact (le_max_right _ _).trans hX8
  have hE0 : 0 < E := by linarith
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k := Real.rpow_mul_natCast hY.le _ _
  have hY8 : Y = E ^ 8 := by
    rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by
    rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  let M := E ^ 2 * P ^ 2
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = M
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    dsimp only [M]
    field_simp
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hME : E ≤ M := by
    dsimp only [M]
    nlinarith
  have hM0' : 0 < M := by linarith
  let N := ⌊M⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0'.le
  have hSsub : S ⊆ Nat.primesLE N := by
    intro p hp
    dsimp only [S, factorSupport] at hp
    rw [hMeq] at hp
    obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), hpr⟩
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ N := fun p hp => (Nat.mem_primesLE.mp (hSsub hp)).symm
  have hlogM : L / 8 ≤ Real.log M := by
    have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := Real.log_rpow hX0 _
    have hlogE : Real.log E = 1 / 8 * Real.log Y := Real.log_rpow hY _
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
    dsimp only [M]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlogE, hlogY]
    push_cast
    nlinarith
  have hcard : (S.card : ℝ) ≤ 40 * M / L := by
    have h1 : (S.card : ℝ) ≤ Nat.primeCounting N := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hSsub
    have h2 := hM0 M (hEM0.trans hME)
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hlogMpos : 0 < Real.log M := by linarith
    calc (S.card : ℝ) ≤ (Real.log 4 + 1) * M / Real.log M := h1.trans h2
      _ ≤ 4 * M / Real.log M := by gcongr; linarith
      _ ≤ 4 * M / (L / 8) := by gcongr
      _ ≤ 40 * M / L := by
        rw [div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hL0.le
        linarith
  have hT0 : 0 ≤ T' := by rw [hTeq]; positivity
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hband : (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
      ∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S (fun p => χ p) t‖ ^ 4 :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => abs_le.mp ht.2)
  have hmv := prime_fourth_moment_mean_value_t13516_q8m4 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T') (by positivity)
  have hM2 : M ^ 2 = E ^ 4 * P ^ 4 := by dsimp only [M]; ring
  have hlen : 2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
    have hN2 : (N : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM 2
    have hT2 : 2 * T' ≤ M ^ 2 := by
      rw [hTeq, hM2]
      calc 2 * (E ^ 3 * P ^ 4) = (2 * E ^ 3) * P ^ 4 := by ring
        _ ≤ E ^ 4 * P ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc 2 * E ^ 3 ≤ E * E ^ 3 := mul_le_mul_of_nonneg_right hE2 (by positivity)
            _ = E ^ 4 := by ring
    linarith
  have hP20 : P ^ 20 = L ^ (20 * B) := by
    change (L ^ B) ^ 20 = _
    rw [← Real.rpow_mul_natCast hL0.le]
    congr 1
    push_cast
    ring
  have hbudget : 8 * 40 ^ 2 * P ^ 20 ≤ L ^ 2 := by
    calc 8 * 40 ^ 2 * P ^ 20 ≤ L ^ (2 - 20 * B) * P ^ 20 := by gcongr
      _ = L ^ 2 := by
        rw [hP20, ← Real.rpow_add hL0, sub_add_cancel, Real.rpow_two]
  refine hband.trans (hmv.trans ?_)
  calc 4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2
      ≤ 4 * (2 * M ^ 2) * (40 * M / L) ^ 2 := by gcongr
    _ = 8 * 40 ^ 2 * P ^ 8 * Y / L ^ 2 := by
      rw [hY8]; dsimp only [M]; ring
    _ ≤ Y * P ^ (-12 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv Y, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 8 * 40 ^ 2 * P ^ 8 * Y * P ^ 12 = (8 * 40 ^ 2 * P ^ 20) * Y := by ring
      rw [this, mul_comm Y]
      gcongr

/-- Assembly theorem: small-exponent fourth moment bound for `0 < B < 1 / 10`.
This is the exact statement of `leaf_P09_factor_fourth_small_B_t372` proved
from the LEAF lemmas above with no `sorry`. -/
theorem leaf_P09_factor_fourth_small_B_t372_F13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  have h₁ : ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
    filter_upwards [leaf_combine_L4_bound_t13516 B ε hB hB' hε] with X hX
    exact hX
  -- Convert the statement with S to the target statement without S
  filter_upwards [h₁] with X hX
  simpa using hX

end

end LeanLab.KumchevLiu2007.BlockSplit628