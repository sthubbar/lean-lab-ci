import LeanLab.KumchevLiu2007.DecompF13516

/-!
SPLIT decomposition for `leaf_combine_L4_bound_t13516` in
`KumchevLiu2007.DecompF13516.lean`.
The fourth moment integral over the frequency band is compared with the
integral over the symmetric interval, bounded by the mean value estimate for
the square of the prime factor polynomial, then by the prime support count
and the elementary length comparison, and finally by the arithmetic budget
when `0 < B < 1 / 10`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

private theorem factorSupport_card_le_div_z9w4 (M z : ℝ)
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
    _ = (⌊M / z⌋₊ : ℝ) := by simp
    _ ≤ M / z := Nat.floor_le hdiv

private theorem logPolynomial_mean_square_z9w4 (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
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
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) =
        LeanLab.PNTPort.LargeSieve.e (Real.log n * t) := by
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

private theorem prime_fourth_moment_mean_value_z9w4 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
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
    exact ⟨Nat.mul_pos (hS _ h1).1.pos (hS _ h2).1.pos,
      Nat.mul_le_mul (hS _ h1).2 (hS _ h2).2⟩
  have hI : (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 4) =
      ∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← hpoly, norm_pow, ← pow_mul]
  rw [hI]
  calc _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * ∑ m ∈ Mset, ‖b m‖ ^ 2 :=
        logPolynomial_mean_square_z9w4 Mset b (N * N) (Nat.mul_pos hN hN) hM R hR
    _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * (2 * (S.card : ℝ) ^ 2) := by gcongr
    _ = 4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by push_cast; ring

/-- LEAF. Step 1 of the small-exponent fourth moment combine step.
The frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` is contained in the symmetric
interval `Icc (-(2 * T')) (2 * T')`, so the fourth moment integral over the
band is at most the integral over the symmetric interval for the prime
factor support and any coefficient function. -/
theorem leaf_combine_band_subset_integral_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (c : ℕ → ℂ),
        (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
          ‖logPolynomial S c t‖ ^ 4) ≤
        (∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S c t‖ ^ 4) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  dsimp only
  intro c
  have hcont : Continuous (fun t : ℝ =>
      ‖logPolynomial (factorSupport (Real.sqrt (windowY X ε))
        (Task506b.z0 X B ε)) c t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact setIntegral_mono_set hcont.integrableOn_Icc
    (Eventually.of_forall fun t => by positivity)
    (Eventually.of_forall fun t ht => abs_le.mp ht.2)

/-- LEAF. Step 2 of the small-exponent fourth moment combine step.
The mean value bound for the square of the prime factor polynomial on the
symmetric interval `Icc (-(2 * T')) (2 * T')`: for any coefficient function
`c` bounded in norm by one on the support `S`, the fourth moment integral is
at most `4 * (2 * T' + N ^ 2) * S.card ^ 2`, where `N = floor M` and
`M = Y ^ (1 / 4) * P ^ 2`. -/
theorem leaf_combine_mvt_fourth_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Y ^ (1 / 4 : ℝ) * P ^ 2⌋₊
      ∀ (c : ℕ → ℂ), (∀ p ∈ S, ‖c p‖ ≤ 1) →
        (∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S c t‖ ^ 4) ≤
          4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX1 hL1
  dsimp only
  intro c hc
  let L := Real.log X
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  let P := L ^ B
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 B
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let Y := windowY X ε
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX0 _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hYgt1 : 1 < Y := Real.one_lt_rpow hX1 hθ
  have hEgt1 : 1 < E := by
    dsimp only [E]
    exact Real.one_lt_rpow hYgt1 (by norm_num)
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY8 : Y = E ^ 8 := by rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = E ^ 2 * P ^ 2 := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = E ^ 2 * P ^ 2
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    field_simp
  have hTeq : highCutoff Y P * P ^ 2 = E ^ 3 * P ^ 4 := by
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hEgt1.ne']
  have hE1 : 1 ≤ E := hEgt1.le
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hMge1 : 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    rw [hY4]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hP2
  have hMpos : 0 < Y ^ (1 / 4 : ℝ) * P ^ 2 := lt_of_lt_of_le zero_lt_one hMge1
  let N := ⌊Y ^ (1 / 4 : ℝ) * P ^ 2⌋₊
  have hNpos : 0 < N := Nat.floor_pos.mpr hMge1
  have hS : ∀ p ∈ factorSupport (Real.sqrt Y) (Task506b.z0 X B ε), p.Prime ∧ p ≤ N := by
    intro p hp
    simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_hr, hpr, _hz, hpM⟩ := hp
    refine ⟨hpr, ?_⟩
    rw [hMeq] at hpM
    exact (Nat.le_floor_iff hMpos.le).2 (by rw [hY4]; exact hpM)
  have hT0 : 0 ≤ 2 * (highCutoff Y P * P ^ 2) := by
    rw [hTeq]
    positivity
  exact prime_fourth_moment_mean_value_z9w4
    (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)) c N hNpos hS hc
    (2 * (highCutoff Y P * P ^ 2)) hT0

/-- LEAF. Step 3 of the small-exponent fourth moment combine step.
The prime counting bound for the prime factor support when `0 < B < 1 / 10`:
eventually the number of primes in `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)`
is at most `40 * M / Real.log X`, where `M = Y ^ (1 / 4) * P ^ 2`. -/
theorem leaf_combine_chebyshev_count_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ) ≤
        40 * M / Real.log X := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  have hlarge := (tendsto_rpow_atTop
      (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
    (eventually_ge_atTop (max 2 M0))
  filter_upwards [hlarge, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with X hX8 hL1 hX0
  dsimp only
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  let P := L ^ B
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 B
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let Y := windowY X ε
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX0 _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hE2 : 2 ≤ E := by rw [hE]; exact (le_max_left _ _).trans hX8
  have hEM0 : M0 ≤ E := by rw [hE]; exact (le_max_right _ _).trans hX8
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) =
      Y ^ (1 / 4 : ℝ) * P ^ 2
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    field_simp
  have hE1 : 1 ≤ E := by linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hMge1 : 1 ≤ M := by
    dsimp only [M]
    rw [hY4]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hP2
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  have hME : E ≤ M := by
    have hEP : 1 ≤ E * P ^ 2 := one_le_mul_of_one_le_of_one_le hE1 hP2
    calc E = E * 1 := (mul_one E).symm
      _ ≤ E * (E * P ^ 2) := mul_le_mul_of_nonneg_left hEP (by linarith)
      _ = M := by
          dsimp only [M]; rw [hY4]; ring
  let N := ⌊M⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr hMge1
  have hSsub : factorSupport (Real.sqrt Y) (Task506b.z0 X B ε) ⊆ Nat.primesLE N := by
    intro p hp
    dsimp only [factorSupport] at hp
    rw [hMeq] at hp
    obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), hpr⟩
  have hlogM : L / 8 ≤ Real.log M := by
    have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := by
      dsimp only [Y, windowY, L]
      rw [Real.log_rpow hX0]
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hA : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have hB2 : 0 < P ^ 2 := by positivity
    dsimp only [M]
    rw [Real.log_mul hA.ne' hB2.ne', Real.log_rpow hYpos, Real.log_pow, hlogY]
    push_cast
    nlinarith [hlogP]
  have hcard : ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ) ≤ 40 * M / L := by
    have h1 : ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ) ≤
        Nat.primeCounting N := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hSsub
    have h2 := hM0 M (hEM0.trans hME)
    have hlogMpos : 0 < Real.log M := by linarith
    calc ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ)
        ≤ (Real.log 4 + 1) * M / Real.log M := h1.trans h2
      _ ≤ 4 * M / Real.log M := by
          gcongr
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
          linarith
      _ ≤ 4 * M / (L / 8) := by gcongr
      _ ≤ 40 * M / L := by
          rw [div_div_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hL0.le
          nlinarith [hMpos.le]
  simpa [Y, M, P, L] using hcard

/-- LEAF. Step 4 of the small-exponent fourth moment combine step.
The elementary length comparison: eventually `2 * T' + N ^ 2 ≤ 2 * M ^ 2`,
where `M = Y ^ (1 / 4) * P ^ 2`, `N = floor M` and
`T' = highCutoff Y P * P ^ 2`. Uses only `N ≤ M` and the comparison between
the cutoff and `M ^ 2`. -/
theorem leaf_combine_length_comparison_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊M⌋₊
      2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  have hlarge := (tendsto_rpow_atTop
      (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlarge, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with X hX8 hL1 hX0
  dsimp only
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  let P := L ^ B
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 B
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let Y := windowY X ε
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX0 _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hE2 : 2 ≤ E := by rw [hE]; exact hX8
  have hE0 : 0 < E := by linarith
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  have hTeq : highCutoff Y P * P ^ 2 = E ^ 3 * P ^ 4 := by
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  have hM2 : M ^ 2 = E ^ 4 * P ^ 4 := by
    dsimp only [M]; rw [hY4]; ring
  have hMpos : 0 < M := by
    dsimp only [M]; positivity
  let N := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hMpos.le
  have hN2 : (N : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM 2
  have hT2 : 2 * (highCutoff Y P * P ^ 2) ≤ M ^ 2 := by
    rw [hTeq, hM2]
    have h2E : 2 * E ^ 3 ≤ E ^ 4 := by
      calc 2 * E ^ 3 ≤ E * E ^ 3 := mul_le_mul_of_nonneg_right hE2 (by positivity)
        _ = E ^ 4 := by ring
    calc 2 * (E ^ 3 * P ^ 4) = (2 * E ^ 3) * P ^ 4 := by ring
      _ ≤ E ^ 4 * P ^ 4 := mul_le_mul_of_nonneg_right h2E (by positivity)
  linarith

/-- LEAF. Step 5 of the small-exponent fourth moment combine step.
The final arithmetic budget when `0 < B < 1 / 10`: eventually
`4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ)`,
which reduces to `12800 * P ^ 20 ≤ (Real.log X) ^ 2`. -/
theorem leaf_combine_arithmetic_budget_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ) := by
  have hgap : 0 < 2 - 20 * B := by linarith
  have hlarge : ∀ᶠ L : ℝ in atTop, (8 * 40 ^ 2 : ℝ) ≤ L ^ (2 - 20 * B) :=
    (tendsto_rpow_atTop hgap).eventually (eventually_ge_atTop _)
  filter_upwards [Real.tendsto_log_atTop.eventually hlarge,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with X hL hL1 hX0
  dsimp only
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  let P := L ^ B
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 B
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let Y := windowY X ε
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX0 _
  let E := Y ^ (1 / 8 : ℝ)
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hYpos.le _ _
  have hY8 : Y = E ^ 8 := by rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hMgoal : Y ^ (1 / 4 : ℝ) * P ^ 2 = E ^ 2 * P ^ 2 := by rw [hY4]
  rw [hMgoal]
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
  calc 4 * (2 * (E ^ 2 * P ^ 2) ^ 2) * (40 * (E ^ 2 * P ^ 2) / L) ^ 2
      = 8 * 40 ^ 2 * P ^ 8 * Y / L ^ 2 := by
        rw [hY8]; ring
    _ ≤ Y * P ^ (-12 : ℤ) := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv Y,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 8 * 40 ^ 2 * P ^ 8 * Y * P ^ 12 = (8 * 40 ^ 2 * P ^ 20) * Y := by ring
        rw [this, mul_comm Y]
        gcongr

/-- Assembly theorem: the small-exponent fourth moment combine step proved from
the five LEAF lemmas above with no `sorry`. -/
theorem leaf_combine_L4_bound_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [leaf_combine_band_subset_integral_t13516 B ε hB hB' hε,
    leaf_combine_mvt_fourth_t13516 B ε hB hB' hε,
    leaf_combine_chebyshev_count_t13516 B ε hB hB' hε,
    leaf_combine_length_comparison_t13516 B ε hB hB' hε,
    leaf_combine_arithmetic_budget_t13516 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hband hmv hcard hlen hbudget hX1 hlog1
  dsimp only at hband hmv hcard hlen hbudget
  intro Y P T' S q hq hqP χ hχ
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  let N := ⌊M⌋₊
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hT'nn : 0 ≤ T' := by
    show 0 ≤ highCutoff Y P * P ^ 2
    unfold highCutoff
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hPpos.le 2))
        (Real.rpow_pos_of_pos hYpos _).le)
      (pow_nonneg hPpos.le 2)
  have hfac : 0 ≤ 4 * (2 * T' + (N : ℝ) ^ 2) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith [hT'nn]
  have hcard' : (S.card : ℝ) ≤ 40 * M / Real.log X := hcard
  have hlen' : 2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := hlen
  have hbudget' : 4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤
      Y * P ^ (-12 : ℤ) := hbudget
  have hbandχ := hband (fun p => χ p)
  have hmvχ := hmv (fun p => χ p) (fun p _ => χ.norm_le_one _)
  have hSq : (S.card : ℝ) ^ 2 ≤ (40 * M / Real.log X) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 2
  have h40 : 0 ≤ (40 * M / Real.log X) ^ 2 := sq_nonneg _
  calc (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 4)
      ≤ (∫ t in Set.Icc (-(2 * T')) (2 * T'),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 4) := hbandχ
    _ ≤ 4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := hmvχ
    _ ≤ 4 * (2 * T' + (N : ℝ) ^ 2) * (40 * M / Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_left hSq hfac
    _ ≤ 4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlen' (by norm_num)) h40
    _ ≤ Y * P ^ (-12 : ℤ) := hbudget'

end

end LeanLab.KumchevLiu2007.BlockSplit628
