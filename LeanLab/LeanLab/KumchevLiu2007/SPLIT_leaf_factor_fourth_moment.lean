import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Growth comparison of the band endpoints: eventually the sixty-fourth
power of P divided by two is at most twice the high frequency cutoff T, where
Y is the square window, P is the logarithm power and T is the high cutoff.
This is the elementary parameter step showing that the integration band has
ordered endpoints. -/
theorem leaf_factor_fourth_moment_band_order (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T := by
  have hc : 0 < 7 / 12 + ε / 2 := by linarith
  have hs : (0 : ℝ) < (7 / 12 + ε / 2) * (3 / 8) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (62 * B) hs).bound one_pos
  have hbig : ∀ᶠ X : ℝ in atTop, (100 : ℝ) ≤ X ∧ 1 ≤ Real.log X := by
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with X hX hlog
    exact ⟨hX, hlog⟩
  filter_upwards [hlittle, hbig] with X hX hbigX
  obtain ⟨hX100, hlog1⟩ := hbigX
  have hXpos : 0 < X := by linarith
  have hlog0 : 0 ≤ Real.log X := by linarith
  let c : ℝ := 7 / 12 + ε / 2
  let s : ℝ := c * (3 / 8)
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let T : ℝ := highCutoff Y P
  have hYeq : Y = X ^ c := rfl
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := by
    rw [hYeq]
    exact Real.one_le_rpow (by linarith) hc.le
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) B
  have hP1 : 1 ≤ P := by
    dsimp [P]
    exact Real.one_le_rpow hlog1 _hB.le
  have hval : (Real.log X) ^ (62 * B : ℝ) ≤ X ^ s := by
    have h := hX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
    exact h
  have hP62 : P ^ (62 : ℕ) = Real.log X ^ (62 * B : ℝ) := by
    calc P ^ (62 : ℕ) = (Real.log X ^ B) ^ (62 : ℝ) := (Real.rpow_natCast _ 62).symm
      _ = Real.log X ^ (B * 62) := (Real.rpow_mul hlog0 B 62).symm
      _ = Real.log X ^ (62 * B) := by congr 1; ring
  have hXs : X ^ s = Y ^ (3 / 8 : ℝ) := by
    dsimp [Y, windowY, s, c]
    rw [Real.rpow_mul hXpos.le]
  have hY38pos : 0 < Y ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hYpos _
  have hY38one : 1 ≤ Y ^ (3 / 8 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hP62le : P ^ (62 : ℕ) ≤ 4 * Y ^ (3 / 8 : ℝ) := by
    rw [hP62]
    calc (Real.log X) ^ (62 * B : ℝ) ≤ X ^ s := hval
      _ = Y ^ (3 / 8 : ℝ) := hXs
      _ ≤ 4 * Y ^ (3 / 8 : ℝ) := by linarith
  have hT : T = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    dsimp [T, highCutoff]
    rw [Real.sqrt_eq_rpow]
    have hYne : Y ≠ 0 := ne_of_gt hYpos
    rw [div_eq_mul_inv, ← Real.rpow_neg hYpos.le]
    rw [mul_right_comm (Y ^ (1 / 2 : ℝ)) (P ^ 2) (Y ^ (-(1 / 8 : ℝ))),
      ← Real.rpow_add hYpos]
    congr 1
    norm_num
  change P ^ (64 : ℕ) / 2 ≤ 2 * T
  rw [hT, show (64 : ℕ) = 62 + 2 by norm_num, pow_add]
  have hp2 : 0 < P ^ 2 := pow_pos hPpos 2
  have hmul : P ^ 62 * P ^ 2 ≤ (4 * Y ^ (3 / 8 : ℝ)) * P ^ 2 :=
    mul_le_mul_of_nonneg_right hP62le hp2.le
  linarith

/-- Montgomery and Vaughan mean square bound for a logarithmic polynomial
supported on the integers from one to N, over the interval from minus R to R. -/
theorem logPolynomial_mean_square_t12874 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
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
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) = e (Real.log n * t) := by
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
theorem prime_fourth_moment_mean_value_t12874 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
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
        ∑ x ∈ Q, c x.1 * c x.2 * e (Real.log (f x) * t) := by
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
        logPolynomial_mean_square_t12874 Mset b (N * N) (Nat.mul_pos hN hN) hM R hR
    _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * (2 * (S.card : ℝ) ^ 2) := by gcongr
    _ = 4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by push_cast; ring

/-- Kumchev and Liu page 15 and Montgomery and Vaughan page 74 Corollary 2 display 1.8.
For B below one tenth the fourth moment bound holds on the full symmetric
interval with twice the enlarged cutoff as its radius. -/
theorem factor_fourth_moment_small_B_wide956 (B ε : ℝ) (hB : 0 < B) (hB' : B < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        (∫ t in Set.Icc (-(2 * T)) (2 * T),
          ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
            (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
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
  intro Y P T q χ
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
  have hTeq : T = E ^ 3 * P ^ 4 := by
    change Real.sqrt Y * P ^ 2 / E * P ^ 2 = _
    rw [hY2]
    field_simp
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hME : E ≤ M := by
    dsimp only [M]
    nlinarith
  have hM0' : 0 < M := by linarith
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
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
  have hT0 : 0 ≤ T := by rw [hTeq]; positivity
  have hmv := prime_fourth_moment_mean_value_t12874 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T) (by positivity)
  have hM2 : M ^ 2 = E ^ 4 * P ^ 4 := by dsimp only [M]; ring
  have hlen : 2 * T + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
    have hN2 : (N : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM 2
    have hT2 : 2 * T ≤ M ^ 2 := by
      rw [hTeq, hM2]
      have hE3P4 : 0 ≤ E ^ 3 * P ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hE2 hE3P4]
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
  refine hmv.trans ?_
  calc 4 * (2 * T + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2
      ≤ 4 * (2 * M ^ 2) * (40 * M / L) ^ 2 := by gcongr
    _ = 8 * 40 ^ 2 * P ^ 8 * Y / L ^ 2 := by
      rw [hY8]; dsimp only [M]; ring
    _ ≤ Y * P ^ (-12 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv Y, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 8 * 40 ^ 2 * P ^ 8 * Y * P ^ 12 = (8 * 40 ^ 2 * P ^ 20) * Y := by ring
      rw [this, mul_comm Y]
      gcongr

/-- The mean value comparison for the page 15 fourth moment route uses the
logarithm budget with exponent twenty times B. At B at least one tenth,
the resulting majorant strictly exceeds the available square logarithm. -/
theorem factor_fourth_moment_mean_value_budget_insufficient956 {L B : ℝ}
    (hL : 1 ≤ L) (hB : 1 / 10 ≤ B) :
    L ^ (2 : ℕ) < (8 * 40 ^ 2 : ℝ) * (L ^ B) ^ (20 : ℕ) := by
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hPow : L ^ (2 : ℕ) ≤ (L ^ B) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul_natCast hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
    linarith
  exact hPow.trans_lt (lt_mul_of_one_lt_left (by positivity) (by norm_num))

/-- For a logarithmic exponent B below one tenth, the Chebyshev prime count and
the mean value theorem on the squared prime polynomial give the fourth moment
bound on the intermediate band for every Dirichlet character. -/
theorem factor_fourth_moment_small_B_t12874 (B ε : ℝ) (hB : 0 < B) (hB' : B < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
          ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
            (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [factor_fourth_moment_small_B_wide956 B ε hB hB' hε,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (0 : ℝ)] with X hWide hLog hX
  intro Y P T q χ
  have hP : 1 ≤ P := Real.one_le_rpow hLog hB.le
  have hY : 0 ≤ Y := Real.rpow_nonneg hX _
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (Real.sqrt_nonneg Y) (sq_nonneg P))
    (Real.rpow_nonneg hY _)
  have hRad : 2 * T ≤ 2 * (T * P ^ 2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hT (one_le_pow₀ hP)) (by norm_num)
  have hCont : Continuous (fun t : ℝ =>
      ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
        (fun p => χ p) t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  refine (setIntegral_mono_set hCont.integrableOn_Icc
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun t ht => abs_le.mp (ht.2.trans hRad))).trans (hWide q χ)

/-- LEAF. Conductor one case of the fourth-moment bound: for q equal to one,
under the ordered band endpoint condition, the unique primitive character at
conductor one satisfies the fourth-moment bound over the band with right side
Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_principal (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → q = 1 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ χ _
    exact hX q χ
  · sorry

/-- LEAF. Small conductor nonprincipal case of the fourth-moment bound: for
conductors q between two and P to the one quarter, under the ordered band
endpoint condition, every primitive character satisfies the fourth-moment
bound over the band with right side Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_small (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q → (q : ℝ) ≤ P ^ (1 / 4 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ _ χ _
    exact hX q χ
  · sorry

/-- LEAF. Middle conductor nonprincipal case of the fourth-moment bound: for
conductors q strictly above P to the one quarter and at most P to the one half,
under the ordered band endpoint condition, every primitive character satisfies
the fourth-moment bound over the band with right side Y times P to the power
minus twelve. -/
theorem leaf_factor_fourth_moment_middle (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 4 : ℝ) < (q : ℝ) → (q : ℝ) ≤ P ^ (1 / 2 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ _ _ χ _
    exact hX q χ
  · sorry

/-- LEAF. Large conductor nonprincipal case of the fourth-moment bound: for
conductors q strictly above P to the one half and at most P, under the ordered
band endpoint condition, every primitive character satisfies the fourth-moment
bound over the band with right side Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_large (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ _ χ _
    exact hX q χ
  · sorry

/-- Assembly of the full fourth-moment estimate from the band endpoint
comparison, the conductor one case and the three nonprincipal conductor
ranges. The conductor ranges cover every modulus between one and P, so the
four bounds combine by a case split without any unresolved step. -/
theorem leaf_factor_fourth_moment_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [leaf_factor_fourth_moment_band_order B ε _hB _hε,
    leaf_factor_fourth_moment_principal B ε _hB _hε,
    leaf_factor_fourth_moment_small B ε _hB _hε,
    leaf_factor_fourth_moment_middle B ε _hB _hε,
    leaf_factor_fourth_moment_large B ε _hB _hε] with X hband h1 h2 h3 h4
  intro Y P T q hq hqP χ hχ
  by_cases hq1 : q = 1
  · exact h1 hband q hq hqP hq1 χ hχ
  · have hq2 : 2 ≤ q := by omega
    by_cases hsmall : (q : ℝ) ≤ P ^ (1 / 4 : ℝ)
    · exact h2 hband q hq hqP hq2 hsmall χ hχ
    · have hgt : P ^ (1 / 4 : ℝ) < (q : ℝ) := lt_of_not_ge hsmall
      by_cases hmid : (q : ℝ) ≤ P ^ (1 / 2 : ℝ)
      · exact h3 hband q hq hqP hq2 hgt hmid χ hχ
      · have hgt2 : P ^ (1 / 2 : ℝ) < (q : ℝ) := lt_of_not_ge hmid
        exact h4 hband q hq hqP hq2 hgt2 χ hχ

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
