import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.SemiprimeDistinctSieve_t12180
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_distinct_semiprime_primitive_energy_ge_three_quarters_t12180
import LeanLab.PNTSieve.BrunTitchmarsh

/-!
Kumchev and Liu 2007, P0088. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Set Task556a Filter Real
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 15, the semiprime term of the model f2.
A product of two primes is a square exactly when its factors agree. -/
theorem semiprime_isSquare_iff {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    IsSquare (p * r) ↔ p = r := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_sq
    have hpd : p ∣ n ^ 2 := hn ▸ dvd_mul_right p r
    obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hpd
    have hpr : r = p * k ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * r = n ^ 2 := hn
        _ = p * (p * k ^ 2) := by rw [hk]; ring
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp ⟨k ^ 2, hpr⟩
  · rintro rfl
    exact ⟨p, rfl⟩

/-- LEAF. Class EASY. P0088 page 15, the semiprime part of f2.
The nonsquare semiprime coefficients are supported exactly on products
of the two allowed primes in strictly increasing order. -/
theorem distinct_semiprime_weight_eq (X B ε : ℝ) (m : ℕ) :
    (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) =
      if m ∈ squareWindow (windowY X ε) ∧
        ∃ p ∈ Task506b.primeWindow X B ε, ∃ r : ℕ, r.Prime ∧ p < r ∧ m = p * r
      then 1 else 0 := by
  have hsupport : (m ∈ Task506b.semiprimes X B ε ∧ ¬IsSquare m) ↔
      m ∈ squareWindow (windowY X ε) ∧
        ∃ p ∈ Task506b.primeWindow X B ε, ∃ r : ℕ, r.Prime ∧ p < r ∧ m = p * r := by
    constructor
    · rintro ⟨hm, hsq⟩
      obtain ⟨hmrange, hmlo, hmhi, p, hp, r, hr, hpr, hprod⟩ :=
        Finset.mem_filter.mp hm
      have hprime := (Finset.mem_filter.mp hp).2.1
      have hne : p ≠ r := by
        intro h
        apply hsq
        rw [hprod]
        exact (semiprime_isSquare_iff hprime hr).mpr h
      exact ⟨Finset.mem_filter.mpr ⟨hmrange, hmlo, hmhi⟩,
        p, hp, r, hr, lt_of_le_of_ne hpr hne, hprod⟩
    · rintro ⟨hm, p, hp, r, hr, hpr, hprod⟩
      obtain ⟨hmrange, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
      have hprime := (Finset.mem_filter.mp hp).2.1
      refine ⟨Finset.mem_filter.mpr ⟨hmrange, hmlo, hmhi,
        p, hp, r, hr, hpr.le, hprod⟩, ?_⟩
      rw [hprod, semiprime_isSquare_iff hprime hr]
      exact hpr.ne
  simp only [← hsupport]
  by_cases h : IsSquare m <;> simp [h, blockSquareSemiprimeWeight]

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
The relative-window contribution of square inputs with coefficients of norm
at most one has energy at most four times W times the square root of Y.
The square inputs include the equal-factor terms of the semiprime weight. -/
theorem relativeSquareEnergy_square_inputs_le {Y δ W : ℝ} {c : ℕ → ℂ}
    (hY : 1 ≤ Y) (hδ : 0 ≤ δ) (hwidth : δ * Y ≤ W)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 1) :
    relativeSquareEnergy Y δ (fun m => if IsSquare m then c m else 0) ≤
      4 * Real.sqrt Y * W := by
  let S := (squareWindow Y).filter IsSquare
  let R := Y ^ (1 / 4 : ℝ)
  have hY0 : 0 ≤ Y := by linarith
  have hW : 0 ≤ W := (mul_nonneg hδ hY0).trans hwidth
  have hR : 1 ≤ R := Real.one_le_rpow hY (by norm_num)
  have hRsq : R ^ 2 = Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0]
    norm_num [R]
  have hroot (m : ℕ) (hm : m ∈ S) : m.sqrt ^ 2 = m := by
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hm).2.exists_sq
    rw [Nat.sqrt_eq']
  have hS : (S.card : ℝ) ≤ 2 * R := by
    have hinj : Set.InjOn Nat.sqrt (↑S : Set ℕ) := by
      intro m hm n hn heq
      calc
        m = m.sqrt ^ 2 := (hroot m hm).symm
        _ = n.sqrt ^ 2 := congrArg (fun k : ℕ => k ^ 2) heq
        _ = n := hroot n hn
    have hsub : S.image Nat.sqrt ⊆ Finset.range (⌊R⌋₊ + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hmY := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
      have hsq : (m.sqrt : ℝ) ^ 2 < R ^ 2 := by rw [hRsq, ← Nat.cast_pow, hroot m hm]; exact hmY
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (le_of_lt (lt_of_not_ge fun hge =>
          hsq.not_ge (pow_le_pow_left₀ (by positivity) hge 2)))))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hcast : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith [Nat.floor_le (show 0 ≤ R by linarith)]
  let I (m : ℕ) : Set ℝ := Ico ((m : ℝ) ^ 2 - W) ((m : ℝ) ^ 2)
  let f (m : ℕ) (t : ℝ) : ℝ := (I m).indicator (fun _ => 1) t
  have hf (m : ℕ) : Integrable (f m) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (C := (1 : ℝ)) (by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top)
  have hf0 (m : ℕ) (t : ℝ) : 0 ≤ f m t := by
    simp only [f, Set.indicator]
    split_ifs <;> norm_num
  have hf_le (m : ℕ) : (∫ t in Y / 4..Y, f m t) ≤ W := by
    rw [intervalIntegral.integral_of_le (by linarith : Y / 4 ≤ Y)]
    calc
      _ ≤ ∫ t : ℝ, f m t := setIntegral_le_integral (hf m)
        (Filter.Eventually.of_forall (hf0 m))
      _ = _ := by
        dsimp [f, I]
        rw [integral_indicator_const _ measurableSet_Ico,
          Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, mul_one]
        ring
  have hpoint (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
        (if IsSquare m then c m else 0)‖ ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, f m t := by
    let T := S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
    have hsum :
        (∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
          (if IsSquare m then c m else 0)) = ∑ m ∈ T, c m := by
      rw [← Finset.sum_filter]
      simp only [T, S, Finset.filter_filter, and_comm]
    have hsub : T ⊆ S := Finset.filter_subset _ _
    have hnorm : ‖∑ m ∈ T, c m‖ ≤ (T.card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        norm_sum_le_of_le T (fun m hm => hc m (Finset.mem_filter.mp (hsub hm)).1)
    have hle : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hsum_le : (T.card : ℝ) ≤ ∑ m ∈ S, f m t := by
      calc
        _ = ∑ m ∈ T, f m t := by
          have hone (m : ℕ) (hm : m ∈ T) : f m t = 1 := by
            have hm' := (Finset.mem_filter.mp hm).2
            have hdt := mul_le_mul_of_nonneg_left ht.2 hδ
            apply Set.indicator_of_mem
            exact ⟨by linarith [hm'.2], hm'.1⟩
          rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hf0 m t)
    rw [hsum, pow_two]
    exact mul_le_mul (hnorm.trans hle) (hnorm.trans hsum_le) (norm_nonneg _) (by positivity)
  have hInt : IntervalIntegrable (fun t => ∑ m ∈ S, f m t) volume (Y / 4) Y :=
    (integrable_finsetSum S (fun m _ => hf m)).intervalIntegrable
  have hbound := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (relativeSquareEnergy_integrable Y δ (fun m => if IsSquare m then c m else 0))
    (hInt.const_mul (S.card : ℝ)) hpoint
  change relativeSquareEnergy Y δ _ ≤ _ at hbound
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ => (hf m).intervalIntegrable)] at hbound
  calc
    _ ≤ (S.card : ℝ) * ∑ m ∈ S, ∫ t in Y / 4..Y, f m t := hbound
    _ ≤ (S.card : ℝ) * ∑ m ∈ S, W := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hf_le m)) (by positivity)
    _ = (S.card : ℝ) ^ 2 * W := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * R) ^ 2 * W := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hS 2) hW
    _ = _ := by rw [mul_pow, hRsq]; norm_num

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
At the smallest admitted relative length the larger prime factor lies in
an interval shorter than one for each fixed smaller factor above the cutoff. -/
theorem semiprime_shortest_cofactor_window_lt_one {Y P p t : ℝ}
    (hY : 1 < Y) (hP : 1 ≤ P) (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ))
    (hp : Y ^ (1 / 4 : ℝ) / P ^ 2 ≤ p) (ht : t ∈ Icc (Y / 4) Y) :
    (Real.sqrt (t + (Y ^ (3 / 5 : ℝ) / Y) * t) - Real.sqrt t) / p < 1 := by
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hp0 : 0 < p := (div_pos (Real.rpow_pos_of_pos hYpos _) (sq_pos_of_pos hPpos)).trans_le hp
  let δ := Y ^ (3 / 5 : ℝ) / Y
  let v := t + δ * t
  have hδ : 0 ≤ δ := by positivity
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ Y / 4).trans ht.1
  have htv : t ≤ v := le_add_of_nonneg_right (mul_nonneg hδ ht0)
  have hv0 : 0 ≤ v := ht0.trans htv
  have hgap : 0 ≤ Real.sqrt v - Real.sqrt t := sub_nonneg.mpr (Real.sqrt_le_sqrt htv)
  have hroots : Real.sqrt Y ≤ Real.sqrt v + Real.sqrt t := by
    have htroot := Real.sqrt_le_sqrt ht.1
    have hsqrt4 : Real.sqrt 4 = 2 := by norm_num
    rw [Real.sqrt_div hYpos.le, hsqrt4] at htroot
    linarith
  have hwidth : (Real.sqrt v - Real.sqrt t) * Real.sqrt Y ≤ Y ^ (3 / 5 : ℝ) := calc
    _ ≤ (Real.sqrt v - Real.sqrt t) * (Real.sqrt v + Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hroots hgap
    _ = v - t := by nlinarith only [Real.sq_sqrt ht0, Real.sq_sqrt hv0]
    _ = δ * t := by unfold v; ring
    _ ≤ δ * Y := mul_le_mul_of_nonneg_left ht.2 hδ
    _ = _ := div_mul_cancel₀ _ hYpos.ne'
  have hP2 : P ^ 2 ≤ P ^ 4 := by
    calc
      _ = P ^ 2 * 1 := by ring
      _ ≤ P ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hP) (sq_nonneg _)
      _ = _ := by ring
  have hpow : Y ^ (3 / 5 : ℝ) * P ^ 2 < Real.sqrt Y * Y ^ (1 / 4 : ℝ) := calc
    _ ≤ Y ^ (3 / 5 : ℝ) * Y ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left (hP2.trans hlog) (Real.rpow_nonneg hYpos.le _)
    _ = Y ^ (13 / 20 : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
    _ < Y ^ (3 / 4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
  have hprod : Y ^ (3 / 5 : ℝ) < p * Real.sqrt Y := by
    have hp' := (div_le_iff₀ (sq_pos_of_pos hPpos)).mp hp
    apply lt_of_mul_lt_mul_right _ (sq_nonneg P)
    calc
      _ < Real.sqrt Y * Y ^ (1 / 4 : ℝ) := hpow
      _ ≤ Real.sqrt Y * (p * P ^ 2) := mul_le_mul_of_nonneg_left hp' (Real.sqrt_nonneg _)
      _ = _ := by ring
  apply (div_lt_one hp0).mpr
  exact lt_of_mul_lt_mul_right (hwidth.trans_lt hprod) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1400000 in
/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
An upper sieve for the rough support and the elementary bound for the
semiprime integral give the block estimate for B at most one half. -/
theorem block_square_semiprime_energy_small_log_power (B ε : ℝ)
    (hB : 0 < B) (hBsmall : B ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let θ : ℝ := 7 / 12 + ε / 2
  let η : ℝ := 7 / 15
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hη : 0 < η := by norm_num [η]
  -- The interval specialization follows EndpointThreshold768.uniform_sifted_interval.
  -- Use its underlying sieve here to keep the major arc model downstream.
  have hsieveUniform : ∀ᶠ Z : ℝ in atTop, ∀ a U : ℝ, 0 < a → Z ^ (1 / 8 : ℝ) ≤ U →
      (((Finset.Icc ⌈a⌉₊ ⌊a + U⌋₊).filter fun k =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z ^ (1 / 128 : ℝ) → ¬p ∣ k).card : ℝ) ≤
        257 * U / Real.log Z := by
    have hlog := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 16)).bound
      (by norm_num : (0 : ℝ) < 1 / 48)
    filter_upwards [hlog, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (1 : ℝ)] with Z hlog hL hZ
    let L := Real.log Z
    let z := Z ^ (1 / 128 : ℝ)
    have hZ0 : 0 < Z := zero_lt_one.trans hZ
    have hL0 : 0 < L := Real.log_pos hZ
    have hz : 1 < z := Real.one_lt_rpow hZ (by norm_num)
    have hzl : Real.log z = L / 128 := by dsimp [z, L]; rw [Real.log_rpow hZ0]; ring
    have hlog' : L ^ (4 : ℕ) ≤ (1 / 48 : ℝ) * Z ^ (1 / 16 : ℝ) := by
      change ‖L ^ (4 : ℝ)‖ ≤ _ at hlog
      simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le 4),
        abs_of_nonneg (Real.rpow_nonneg hZ0.le _)] using hlog
    have herror : 6 * z * (1 + Real.log z) ^ 3 * L ≤ Z ^ (1 / 8 : ℝ) := by
      have hsum : 1 + Real.log z ≤ 2 * L := by
        rw [hzl]
        change 1 ≤ L at hL
        linarith
      calc
        _ ≤ 6 * z * (2 * L) ^ 3 * L := by
          gcongr <;> positivity [Real.log_pos hz]
        _ = z * (48 * L ^ (4 : ℕ)) := by ring
        _ ≤ z * Z ^ (1 / 16 : ℝ) := by gcongr; linarith
        _ = Z ^ (1 / 128 + 1 / 16 : ℝ) := (Real.rpow_add hZ0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num)
    intro a U ha hU
    have hU0 : 0 < U := (Real.rpow_pos_of_pos hZ0 _).trans_le hU
    have htail : 6 * z * (1 + Real.log z) ^ 3 ≤ U / L :=
      (le_div_iff₀ hL0).mpr (herror.trans hU)
    have htail' : 5 * z * (1 + Real.log z) ^ 3 ≤ U / L := by
      nlinarith only [htail, show 0 ≤ z * (1 + Real.log z) ^ 3 by
        positivity [Real.log_pos hz]]
    have hs := PNTSieve.BrunTitchmarsh.siftedSum_le a U z ha hU0 hz
    have hmain : 2 * U / Real.log z = 256 * U / L := by rw [hzl]; ring
    rw [PNTSieve.BrunTitchmarsh.siftedSum_eq_card, hmain] at hs
    exact hs.trans ((add_le_add_right htail' _).trans_eq (by ring))
  have hZevent := (tendsto_rpow_atTop hη).eventually hsieveUniform
  have hPevent := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (Filter.eventually_ge_atTop (2 : ℝ))
  have hLevent := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    ((blockSquareWidth_eventually B ε hB hε).and (hZevent.and (hPevent.and hLevent)))
  refine ⟨360000, X0, by norm_num, ?_⟩
  intro X hX W q χ δ hδ hδlo hδhi
  obtain ⟨⟨hX3, hP4, _⟩, hsieve, hP2, hL1⟩ := hX0 X hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let Z := X ^ η
  let z := Task506b.z0 X B ε
  let U := δ * Real.sqrt Y
  let w := blockSquareSemiprimeWeight X B ε
  let f : ℕ → ℂ := fun m => ((f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans hX1
  change 1 ≤ L at hL1
  have hL : 0 < L := by linarith
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL _
  change 2 ≤ P at hP2
  have hPone : 1 ≤ P := by linarith
  have hP4' : P ^ 4 ≤ L ^ 2 := by
    change (L ^ B) ^ (4 : ℕ) ≤ _
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hY : 1 < Y := Real.one_lt_rpow hX1 hθ
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hS : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
  have hW : 0 < W := (mul_pos hδ hYpos).trans_le ((le_div_iff₀ hYpos).mp hδhi)
  have hlogY : Real.log Y = θ * L := Real.log_rpow hXpos _
  have hlogZ : Real.log Z = η * L := Real.log_rpow hXpos _
  have hzdef : z = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    change Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = _
    simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    calc
      _ = P ^ 2 * 1 := by ring
      _ ≤ P ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hPone) (sq_nonneg _)
      _ = _ := by ring
  have hzLower : Y ^ (1 / 5 : ℝ) ≤ z := by
    rw [hzdef, le_div_iff₀ (sq_pos_of_pos hPpos)]
    calc
      _ ≤ Y ^ (1 / 5 : ℝ) * Y ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left (hP24.trans hP4) (Real.rpow_nonneg hYpos.le _)
      _ = _ := by rw [← Real.rpow_add hYpos]; norm_num
  have hz1 : 1 < z := (Real.one_lt_rpow hY (by norm_num : (0 : ℝ) < 1 / 5)).trans_le hzLower
  have hzlog : L / 10 ≤ Real.log z := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hzLower
    rw [Real.log_rpow hYpos, hlogY] at h
    have hθ' : 1 / 2 ≤ θ := by dsimp [θ]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hθ' hL.le]
  have hzMax (m : ℕ) (hm : m ∈ squareWindow Y) : z ≤ Real.sqrt (m : ℝ) := by
    have hml := (Finset.mem_filter.mp hm).2.1
    rw [Real.le_sqrt (by positivity [hz1]) (Nat.cast_nonneg m), hzdef, div_pow,
      div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos hPpos))]
    have hroot : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
      rw [← Real.rpow_mul_natCast hYpos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hroot]
    have hP4big : 2 ≤ (P ^ 2) ^ (2 : ℕ) := by nlinarith [sq_nonneg (P ^ 2 - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hP4big ((show (0 : ℝ) ≤ m from Nat.cast_nonneg m))]
  have hzSieve : Z ^ (1 / 128 : ℝ) < z := by
    apply lt_of_lt_of_le _ hzLower
    change (X ^ η) ^ (1 / 128 : ℝ) < (X ^ θ) ^ (1 / 5 : ℝ)
    rw [← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by dsimp [η, θ]; linarith)
  have hdiv : δ * Y / Real.sqrt Y = U := by
    apply (div_eq_iff hS.ne').mpr
    dsimp [U]
    rw [mul_assoc, Real.mul_self_sqrt hYpos.le]
  have hU : Y ^ (1 / 10 : ℝ) ≤ U := calc
    _ = Y ^ (3 / 5 : ℝ) / Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hYpos]
      norm_num
    _ ≤ δ * Y / Real.sqrt Y := div_le_div_of_nonneg_right hδlo hS.le
    _ = U := hdiv
  have hU1 : 1 ≤ U := (Real.one_le_rpow hY.le (by norm_num)).trans hU
  have hZle : Z ^ (1 / 8 : ℝ) ≤ U := calc
    _ ≤ Y ^ (1 / 10 : ℝ) := by
      change (X ^ η) ^ (1 / 8 : ℝ) ≤ (X ^ θ) ^ (1 / 10 : ℝ)
      rw [← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by dsimp [η, θ]; linarith)
    _ ≤ _ := hU
  have hf (m : ℕ) (hm : m ∈ squareWindow Y) : ‖f m‖ ≤ 10 / L := by
    have hzm := hzMax m hm
    have hm1 : 1 < Real.sqrt (m : ℝ) := hz1.trans_le hzm
    have hlogm : 0 < Real.log (Real.sqrt (m : ℝ)) := Real.log_pos hm1
    have hlogz : 0 < Real.log z := Real.log_pos hz1
    let kernel (a : ℝ) := 1 / (a * Real.log a * Real.log ((m : ℝ) / a))
    have hpoint (a : ℝ) (ha : a ∈ Icc z (Real.sqrt (m : ℝ))) :
        0 ≤ kernel a ∧
        kernel a ≤ (1 / (Real.log z * Real.log (Real.sqrt (m : ℝ)))) * (1 / a) := by
      have ha1 : 1 < a := hz1.trans_le ha.1
      have ha0 : 0 < a := zero_lt_one.trans ha1
      have hdiv : Real.sqrt (m : ℝ) ≤ (m : ℝ) / a := by
        rw [le_div_iff₀ ha0]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ m from Nat.cast_nonneg m), ha.2]
      have hma : 1 < (m : ℝ) / a := hm1.trans_le hdiv
      have hbound : a * (Real.log z * Real.log (Real.sqrt (m : ℝ))) ≤
          a * (Real.log a * Real.log ((m : ℝ) / a)) := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        exact mul_le_mul (Real.log_le_log (zero_lt_one.trans hz1) ha.1)
          (Real.log_le_log (zero_lt_one.trans hm1) hdiv) hlogm.le (Real.log_pos ha1).le
      refine ⟨one_div_nonneg.mpr (by positivity [Real.log_pos ha1, Real.log_pos hma]), ?_⟩
      calc
        _ ≤ 1 / (a * (Real.log z * Real.log (Real.sqrt (m : ℝ)))) := by
          change 1 / (a * Real.log a * Real.log ((m : ℝ) / a)) ≤ _
          rw [mul_assoc]
          exact one_div_le_one_div_of_le (by positivity) hbound
        _ = _ := by ring
    have h0 : 0 ≤ ∫ a in z..Real.sqrt (m : ℝ), kernel a :=
      intervalIntegral.integral_nonneg hzm (fun a ha => (hpoint a ha).1)
    have hmodel : (∫ a in z..Real.sqrt (m : ℝ), kernel a) ≤ 1 / Real.log z := by
      have hK : IntervalIntegrable
          (fun a : ℝ => (1 / (Real.log z * Real.log (Real.sqrt (m : ℝ)))) * (1 / a))
          volume z (Real.sqrt (m : ℝ)) := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.mul
        apply continuousOn_const.div continuousOn_id
        intro a ha
        rw [uIcc_of_le hzm] at ha
        exact (zero_lt_one.trans (hz1.trans_le ha.1)).ne'
      by_cases hint : IntervalIntegrable kernel volume z (Real.sqrt (m : ℝ))
      · have hmono := intervalIntegral.integral_mono_on hzm hint hK (fun a ha => (hpoint a ha).2)
        rw [intervalIntegral.integral_const_mul,
          integral_one_div_of_pos (zero_lt_one.trans hz1) (zero_lt_one.trans hm1)] at hmono
        refine hmono.trans ?_
        rw [Real.log_div (zero_lt_one.trans hm1).ne' (zero_lt_one.trans hz1).ne',
          div_mul_eq_mul_div, one_mul,
          div_le_div_iff₀ (mul_pos hlogz hlogm) hlogz]
        nlinarith [sq_nonneg (Real.log z)]
      · rw [intervalIntegral.integral_undef hint]
        positivity
    change ‖((f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ _
    rw [f2Weight, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc
      _ ≤ 1 / Real.log z := hmodel
      _ ≤ 1 / (L / 10) := one_div_le_one_div_of_le (by positivity) hzlog
      _ = _ := by ring
  have hpoint (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
        squareCharacterCoefficient χ w f m‖ ^ 2 ≤ (600 * U / L) ^ 2 := by
    let T := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
    let A := T.filter (fun m => m ∈ Task506b.semiprimes X B ε)
    have hpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have hhalf : Real.sqrt Y / 2 ≤ Real.sqrt t := by
      have hle := Real.sqrt_le_sqrt ht.1
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rwa [Real.sqrt_div hYpos.le, h4] at hle
    have hcard : (A.card : ℝ) ≤ 580 * U / L := by
      have hsub : A ⊆ (Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt t + U⌋₊).filter
          (fun m => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z ^ (1 / 128 : ℝ) → ¬p ∣ m) := by
        intro m hm
        obtain ⟨hmT, hmSemi⟩ := Finset.mem_filter.mp hm
        have hmSq := (Finset.mem_filter.mp hmT).2
        have hmLeft : Real.sqrt t ≤ (m : ℝ) := by
          exact (Real.sqrt_le_left (Nat.cast_nonneg m)).mpr hmSq.1.le
        have hmRight : (m : ℝ) ≤ Real.sqrt t + U := by
          have hprod : ((m : ℝ) - Real.sqrt t) * Real.sqrt Y ≤ δ * Y := calc
            _ ≤ ((m : ℝ) - Real.sqrt t) * ((m : ℝ) + Real.sqrt t) :=
              mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmLeft)
            _ = (m : ℝ) ^ 2 - t := by nlinarith only [Real.sq_sqrt hpos.le]
            _ ≤ δ * Y := by linarith [hmSq.2, mul_le_mul_of_nonneg_left ht.2 hδ.le]
          have h := (le_div_iff₀ hS).mpr hprod
          change _ ≤ _ + δ * Real.sqrt Y
          rw [hdiv] at h
          change _ ≤ δ * Real.sqrt Y at h
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.ceil_le.mpr hmLeft, Nat.le_floor hmRight⟩, ?_⟩
        intro p hp hpz hd
        obtain ⟨_, _, _, a, ha, b, hb, hab, hprod⟩ := Finset.mem_filter.mp hmSemi
        have ha' := (Finset.mem_filter.mp ha).2
        rw [hprod] at hd
        have hzle : z ≤ (p : ℝ) := by
          rcases hp.dvd_mul.mp hd with hpa | hpb
          · rw [(Nat.prime_dvd_prime_iff_eq hp ha'.1).mp hpa]
            exact ha'.2.1
          · rw [(Nat.prime_dvd_prime_iff_eq hp hb).mp hpb]
            exact ha'.2.1.trans (by exact_mod_cast hab)
        exact (hzSieve.trans_le hzle).not_ge hpz
      have hs := hsieve (Real.sqrt t) U hrt hZle
      refine (show (A.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans (hs.trans ?_)
      rw [hlogZ, div_le_iff₀ (mul_pos hη hL)]
      calc
        _ ≤ (580 * η) * U := mul_le_mul_of_nonneg_right (by norm_num [η]) (by linarith)
        _ = _ := by field_simp
    have hweight : ‖∑ m ∈ T, w m * χ m‖ ≤ 580 * U / L := by
      have heq : (∑ m ∈ T, w m * χ m) = ∑ m ∈ A, χ m := by
        conv_rhs => rw [show A = T.filter (fun m => m ∈ Task506b.semiprimes X B ε) from rfl,
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m ∈ Task506b.semiprimes X B ε <;> simp [hm, w, blockSquareSemiprimeWeight]
      rw [heq]
      exact (by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
          norm_sum_le_of_le A (fun m _ => DirichletCharacter.norm_le_one χ m) :
          ‖∑ m ∈ A, χ m‖ ≤ (A.card : ℝ)).trans hcard
    have hmodel : ‖∑ m ∈ T, if χ = 1 then f m else 0‖ ≤ 20 * U / L := by
      have hcardT := card_relativeSquares_le hYpos hδ.le ht.2
      rw [hdiv] at hcardT
      calc
        _ ≤ ∑ _m ∈ T, 10 / L := norm_sum_le_of_le T fun m hm => by
          split_ifs
          · exact hf m (Finset.mem_filter.mp hm).1
          · rw [norm_zero]; positivity
        _ = (T.card : ℝ) * (10 / L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * U) * (10 / L) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖∑ m ∈ T, squareCharacterCoefficient χ w f m‖ ≤ _
    unfold squareCharacterCoefficient
    rw [Finset.sum_sub_distrib]
    exact (norm_sub_le _ _).trans ((add_le_add hweight hmodel).trans_eq (by ring))
  have hInt := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (relativeSquareEnergy_integrable Y δ (squareCharacterCoefficient χ w f))
    intervalIntegrable_const hpoint
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ w f) ≤ _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  calc
    _ ≤ (Y - Y / 4) * (600 * U / L) ^ 2 := hInt
    _ ≤ Y * (600 * U / L) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 360000 * (δ * Y) ^ 2 / L ^ 2 := by
      rw [div_pow]; dsimp [U]; ring_nf
      rw [Real.sq_sqrt hYpos.le]
      ring
    _ ≤ 360000 * W ^ 2 / L ^ 2 := by
      gcongr
      exact (le_div_iff₀ hYpos).mp hδhi
    _ ≤ 360000 * W ^ 2 / P ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hPpos 4) hP4'
    _ = 360000 * W ^ 2 * P ^ (-4 : ℤ) := by rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2.
For B above one half, the scale W squared divided by the square of log X
exceeds any fixed constant times the requested bound as X tends to infinity. -/
theorem semiprime_upper_sieve_scale_too_weak (B C : ℝ) (hB : 1 / 2 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ W : ℝ, 0 < W →
      C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) < W ^ 2 / (Real.log X) ^ 2 := by
  have hpow := ((tendsto_rpow_atTop (by linarith : 0 < B * 4 - 2)).comp
    Real.tendsto_log_atTop).eventually (eventually_gt_atTop C)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hpow, hlog] with X hC hL
  change C < Real.log X ^ (B * 4 - 2) at hC
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have hratio : C * (Real.log X) ^ 2 < (Real.log X ^ B) ^ 4 := calc
    _ < Real.log X ^ (B * 4 - 2) * (Real.log X) ^ 2 :=
      mul_lt_mul_of_pos_right hC (sq_pos_of_pos hL)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast, ← Real.rpow_add hL]
      congr 1
      push_cast
      ring
  intro W hW
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    div_lt_div_iff₀ (pow_pos hP 4) (sq_pos_of_pos hL)]
  calc
    _ = W ^ 2 * (C * (Real.log X) ^ 2) := by ring
    _ < W ^ 2 * (Real.log X ^ B) ^ 4 := mul_lt_mul_of_pos_left hratio (sq_pos_of_pos hW)

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2.
For a primitive character of positive level, putting the character on the
principal correction gives the same coefficient. The primitive principal
case has level one, where the character is one at every integer. -/
theorem squareCharacterCoefficient_eq_paper_of_isPrimitive {q : ℕ}
    (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (weight model : ℕ → ℂ) (m : ℕ) :
    squareCharacterCoefficient χ weight model m =
      (weight m - if χ = 1 then model m else 0) * χ m := by
  by_cases h : χ = 1
  · have : NeZero q := ⟨hq.ne'⟩
    have hq1 : q = 1 := hχ.symm.trans ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp h)
    subst q
    have hm : χ m = 1 := by
      rw [h]
      exact MulChar.one_apply (isUnit_of_subsingleton (m : ZMod 1))
    simp only [squareCharacterCoefficient, ite_eq_left h, hm, mul_one]
  · simp [squareCharacterCoefficient, h]

/-- LEAF. Class MEDIUM. P0088 page 5 hypothesis A2.2 and page 15.
CITED. For B above one half and products of two distinct primes, the relative-window
primitive character energy has the required logarithmic saving. Keep the full semiprime integral
as the principal model. The removed squares contribute a separate error. -/
theorem leaf_block_square_distinct_semiprime_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases lt_or_ge B (3 / 4) with hBlt | hBge
  · obtain ⟨C, X0, hC, hEnergy⟩ :=
      distinct_semiprime_energy_log_power_lt_three_quarters_t12180 B ε hB hBlt hε hε'
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
    refine le_of_eq_of_le (relativeSquareEnergy_congr ?_) <|
      hEnergy X hX W χ δ hδ hδlo hδhi
    intro m _
    exact (squareCharacterCoefficient_eq_paper_of_isPrimitive hq χ hχ
      (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
      (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) m).symm
  · exact leaf_block_square_distinct_semiprime_primitive_energy_ge_three_quarters_t12180
      B ε hB hBig hBge hε hε'

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
Use the upper sieve for B at most one half. For larger B add the equal-factor
bound to the distinct prime energy. CONDITIONAL ON the distinct prime estimate. -/
theorem block_square_semiprime_primitive_energy_of_distinct (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hDistinct : ∀ hBig : 1 / 2 < B,
      type_of% (leaf_block_square_distinct_semiprime_primitive_energy B ε hB hBig hε hε')) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt B (1 / 2) with hSmall | hBig
  · obtain ⟨C, X0, hC, hEnergy⟩ := block_square_semiprime_energy_small_log_power B ε hB hSmall hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _ _ q _ _ χ _ δ hδ hlo hhi
    exact hEnergy X hX W q χ δ hδ hlo hhi
  obtain ⟨C, X₁, hC, henergy⟩ := hDistinct hBig
  obtain ⟨X₂, hparams⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  refine ⟨2 * C + 8, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  obtain ⟨hX₁, hX₂⟩ := max_le_iff.mp hX
  obtain ⟨hX3, hlog, _⟩ := hparams X hX₂
  let Y := windowY X ε
  let P := Real.log X ^ B
  let w := blockSquareSemiprimeWeight X B ε
  let model : ℕ → ℂ := fun m =>
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let distinct := squareCharacterCoefficient χ (fun m => if IsSquare m then 0 else w m) model
  let repeated : ℕ → ℂ := fun m => if IsSquare m then w m * χ m else 0
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYpos : 0 < Y := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  have hW : 0 ≤ W := (Real.rpow_nonneg hYpos.le _).trans hWlo
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) =
      relativeSquareEnergy Y δ (fun m => distinct m + repeated m) := by
    apply relativeSquareEnergy_congr
    intro m _
    unfold distinct repeated squareCharacterCoefficient
    by_cases hm : IsSquare m
    · simp [hm, sub_eq_add_neg, add_comm]
    · simp [hm]
  have hcoeff (m : ℕ) (_ : m ∈ squareWindow Y) : ‖w m * χ m‖ ≤ 1 := by
    have hw : ‖w m‖ ≤ 1 := by
      unfold w blockSquareSemiprimeWeight
      split_ifs <;> simp
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hscale : Real.sqrt Y * P ^ 4 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = Y ^ (11 / 20 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
    _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ ≤ _ := hWlo
  have hrep : relativeSquareEnergy Y δ repeated ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := by
    calc
      _ ≤ 4 * Real.sqrt Y * W := relativeSquareEnergy_square_inputs_le hY hδ.le
        ((le_div_iff₀ hYpos).mp hδhi) hcoeff
      _ ≤ _ := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
        calc
          _ = (4 * W) * (Real.sqrt Y * P ^ 4) := by ring
          _ ≤ (4 * W) * W := mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring
  have hdist : relativeSquareEnergy Y δ distinct ≤ C * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ = relativeSquareEnergy Y δ (fun m =>
        ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) :=
      relativeSquareEnergy_congr fun m _ =>
        squareCharacterCoefficient_eq_paper_of_isPrimitive (by omega) χ hχ _ _ m
    _ ≤ _ := henergy X hX₁ W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) ≤ _
  rw [hsplit]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ distinct + 2 * relativeSquareEnergy Y δ repeated :=
      relativeSquareEnergy_add_le hYpos.le distinct repeated
    _ ≤ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) + 2 * (4 * W ^ 2 * P ^ (-4 : ℤ)) := by
      gcongr
    _ = _ := by ring

example : IsSquare (3 * 3 : ℕ) ∧ ¬IsSquare (3 * 5 : ℕ) := by
  constructor
  · exact (semiprime_isSquare_iff (by decide) (by decide)).mpr rfl
  · exact fun h => (by decide : (3 : ℕ) ≠ 5)
      ((semiprime_isSquare_iff (by decide) (by decide)).mp h)

example : (9 : ℕ) ∈ squareWindow 256 ∧ IsSquare (9 : ℕ) ∧
    (80 : ℝ) < (9 : ℝ) ^ 2 ∧ (9 : ℝ) ^ 2 ≤ 80 + (1 / 4 : ℝ) * 80 ∧
    relativeSquareEnergy 256 (1 / 4) (fun m => if IsSquare m then (1 : ℂ) else 0) ≤
      4 * Real.sqrt 256 * 64 := by
  have hsqrt : Real.sqrt 256 = 16 := by norm_num
  refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ⟨3, by decide⟩, by norm_num, by norm_num, ?_⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by rw [hsqrt]; norm_num)))
  · norm_num [hsqrt]
  · norm_num [hsqrt]
  · exact relativeSquareEnergy_square_inputs_le (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => by norm_num)

example : (Real.sqrt (4 + ((16 : ℝ) ^ (3 / 5 : ℝ) / 16) * 4) - Real.sqrt 4) / 2 < 1 := by
  apply semiprime_shortest_cofactor_window_lt_one (P := 1)
    (by norm_num) (by norm_num) ?_ ?_ (by constructor <;> norm_num)
  · simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 16)
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
  · have h : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    norm_num [h]

example :
    let X : ℝ := 4096
    let B := Real.log (5 / 4) / Real.log (Real.log X)
    let ε : ℝ := 1 / 6
    let Y := windowY X ε
    let P := Real.log X ^ B
    let χ : DirichletCharacter ℂ 1 := 1
    0 < B ∧ B ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ 7 / 18 ∧ Y ^ (5 / 8 : ℝ) ≤ 64 ∧
      64 ≤ Y * P ^ (-4 : ℤ) ∧ (1 : ℝ) ≤ P ∧ χ.IsPrimitive ∧
      (0 : ℝ) < 1 / 4 ∧ Y ^ (3 / 5 : ℝ) ≤ (1 / 4 : ℝ) * Y ∧
      (1 / 4 : ℝ) ≤ 64 / Y ∧ blockSquareSemiprimeWeight X B ε 15 = 1 := by
  dsimp
  have hLg : 1 < Real.log (4096 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hden : 0 < Real.log (Real.log (4096 : ℝ)) := Real.log_pos hLg
  have hY : windowY 4096 (1 / 6) = 256 := by
    unfold windowY
    rw [show (7 / 12 + 1 / 6 / 2 : ℝ) = 2 / 3 by norm_num,
      show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hP : Real.log (4096 : ℝ) ^
      (Real.log (5 / 4) / Real.log (Real.log (4096 : ℝ))) = 5 / 4 := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (4096 : ℝ)), mul_comm,
      div_mul_cancel₀ _ hden.ne', Real.exp_log (by norm_num)]
  have h5 : (256 : ℝ) ^ (5 / 8 : ℝ) = 32 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have h3 : (256 : ℝ) ^ (3 / 5 : ℝ) ≤ 32 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (3 / 5 : ℝ) ≤ 5 / 8 by norm_num)).trans_eq h5
  have hL2 : 2 ≤ Real.log (4096 : ℝ) := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hBsmall : Real.log (5 / 4) / Real.log (Real.log (4096 : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    have hh : Real.log ((5 / 4 : ℝ) ^ (2 : ℕ)) ≤ Real.log (Real.log (4096 : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hY' : Task506b.Y 4096 (1 / 6) = 256 := hY
  have hYq : Task506b.Y 4096 (1 / 6) ^ (1 / 4 : ℝ) = 4 := by
    rw [hY', show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hz : Task506b.z0 4096 (Real.log (5 / 4) / Real.log (Real.log 4096)) (1 / 6) = 64 / 25 := by
    unfold Task506b.z0
    rw [hYq, hP]
    norm_num
  have hsem : 15 ∈ Task506b.semiprimes 4096 (Real.log (5 / 4) / Real.log (Real.log 4096)) (1 / 6) := by
    have hs : Real.sqrt (Task506b.Y 4096 (1 / 6)) = 16 := by rw [hY']; norm_num
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by rw [hs]; norm_num))),
      by norm_num [hs], by norm_num [hs], 3, ?_, 5, by decide, by decide, by decide⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by rw [hYq]; norm_num))),
      by decide, by norm_num [hz], by norm_num [hYq]⟩
  rw [hY, hP, h5]
  refine ⟨div_pos (Real.log_pos (by norm_num)) hden, hBsmall, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, DirichletCharacter.isPrimitive_one_level_one,
    by norm_num, h3.trans (by norm_num), by norm_num, ?_⟩
  exact ite_eq_left hsem

example : (Real.log (Real.exp 2) ^ (1 : ℝ)) ^ (-4 : ℤ) <
    (1 : ℝ) / (Real.log (Real.exp 2)) ^ 2 := by
  rw [Real.log_exp, Real.rpow_one]
  norm_num

example :
    let X := (2 : ℝ) ^ (240 : ℕ)
    let Y := windowY X (1 / 6)
    let P := Real.log X
    let W := (2 : ℝ) ^ (120 : ℕ)
    let δ := (1 : ℝ) / 2 ^ (40 : ℕ)
    (1 / 2 : ℝ) < 1 ∧ Y ^ (5 / 8 : ℝ) ≤ W ∧ W ≤ Y * P ^ (-4 : ℤ) ∧
      1 ≤ P ∧ (1 : DirichletCharacter ℂ 1).IsPrimitive ∧
      0 < δ ∧ Y ^ (3 / 5 : ℝ) ≤ δ * Y ∧ δ ≤ W / Y := by
  let X := (2 : ℝ) ^ (240 : ℕ)
  let P := Real.log X
  have hY : windowY X (1 / 6) = (2 : ℝ) ^ (160 : ℕ) := by
    unfold windowY X
    rw [show (7 / 12 + 1 / 6 / 2 : ℝ) = 2 / 3 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hP : P = 240 * Real.log 2 := by unfold P X; rw [Real.log_pow]; norm_num
  have hP1 : 1 ≤ P := by
    rw [hP]
    linarith [Real.log_two_gt_d9]
  have hPle : P ≤ 256 := by
    rw [hP]
    linarith [Real.log_two_lt_d9]
  change _ ∧ windowY X (1 / 6) ^ (5 / 8 : ℝ) ≤ _ ∧ _ ≤ windowY X (1 / 6) * P ^ (-4 : ℤ) ∧
    1 ≤ P ∧ _ ∧ _ ∧ windowY X (1 / 6) ^ (3 / 5 : ℝ) ≤ _ * windowY X (1 / 6) ∧
    _ ≤ _ / windowY X (1 / 6)
  rw [hY]
  refine ⟨by norm_num, ?_, ?_, hP1, DirichletCharacter.isPrimitive_one_level_one,
    by norm_num, ?_, by norm_num⟩
  · rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) 4)]
    have hb := pow_le_pow_left₀ (show 0 ≤ P by linarith) hPle 4
    nlinarith
  · rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num

end LeanLab.KumchevLiu2007.BlockSplit628
