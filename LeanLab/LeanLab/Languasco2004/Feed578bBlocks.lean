/-
Jia 1996 page 260 Lemma 19, as used in page 283 display 59 and page 284 display 63.
Source https://doi.org/10.4064/aa-77-3-207-287.
The dyadic block union of Lemma 19 shared by the two removed layer transfers. It remains OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp565d

namespace LeanLab.Languasco2004.Feed578bBlocks
open Finset Real Decomp279a Decomp316a Source565 Decomp565d
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Displays 59 and 63 support: a pointwise reduction with slack 0.00000004 times the scale
leaves only the block error above 0.00000001 times the scale on the exceptional set. -/
theorem count_transfer (s : Finset ℕ) (E sc G : ℕ → ℝ)
    (h : ∀ n ∈ s, E n ≤ 0.00000004 * sc n + G n) :
    ((s.filter (fun n => 0.00000005 * sc n < E n)).card : ℝ) ≤
      ((s.filter (fun n => 0.00000001 * sc n < G n)).card : ℝ) := by
  exact_mod_cast card_le_card (by
    intro n hn
    obtain ⟨hn, hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn, ?_⟩
    have := h n hn
    linarith)

/-- The prime-loss square series over primes is summable. -/
private lemma summable_prime_loss_v4m9x :
    Summable (fun p : Nat.Primes => 1 / ((p : ℝ) - 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
    (show Function.Injective (fun p : Nat.Primes => (p : ℕ)) from Subtype.val_injective)
  have h4 := h.mul_left 4
  apply h4.of_nonneg_of_le (fun p => by positivity)
  intro p
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  change 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 * (1 / (p : ℝ) ^ 2)
  rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)]
  nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- Every factor of the universal tail product is positive. -/
private lemma tail_factor_pos_v4m9x (p : Nat.Primes) :
    0 < 1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2) := by
  split_ifs with hp
  · norm_num
  · have hp3 : (3 : ℝ) ≤ p := by
      have h := p.property.two_le
      have : 3 ≤ (p : ℕ) := by omega
      exact_mod_cast this
    have hs : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs
    exact sub_pos.mpr hdiv

/-- The universal tail product over the primes is positive. -/
private lemma tail_lower_pos_v4m9x :
    0 < ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2)) := by
  let primeLoss : Nat.Primes → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2
  let tailLoss : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 0 else primeLoss p
  have hp0 : ∀ p, 0 ≤ primeLoss p := fun p => by dsimp [primeLoss]; positivity
  have ht0 : ∀ p, 0 ≤ tailLoss p := fun p => by
    dsimp [tailLoss]
    split_ifs
    · exact le_rfl
    · exact hp0 p
  have ht : Summable tailLoss := (summable_prime_loss_v4m9x).of_nonneg_of_le
    ht0 (fun p => by dsimp [tailLoss]; split_ifs <;> [exact hp0 p; exact le_rfl])
  have hn : Summable (fun p => ‖-tailLoss p‖) := by
    have heq : (fun p => ‖-tailLoss p‖) = tailLoss := by
      funext p
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (ht0 p)]
    rwa [heq]
  have hne := tprod_one_add_ne_zero_of_summable
    (fun p => (show 1 + -tailLoss p ≠ 0 from ne_of_gt (by
      simpa only [tailLoss, primeLoss, sub_eq_add_neg] using tail_factor_pos_v4m9x p)))
    hn
  have hnonneg : 0 ≤ ∏' p : Nat.Primes, (1 - tailLoss p) :=
    tprod_nonneg (fun p => by simpa only [tailLoss, primeLoss] using (tail_factor_pos_v4m9x p).le)
  have heqprod :
      (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2)))
        = ∏' p : Nat.Primes, (1 - tailLoss p) := by
    apply tprod_congr
    intro p
    dsimp [tailLoss, primeLoss]
  rw [heqprod]
  exact lt_of_le_of_ne hnonneg (by simpa only [sub_eq_add_neg] using hne.symm)

/-- For even n, the singular series is at least the universal tail product. -/
private lemma tail_lower_le_singular_v4m9x (n : ℕ) (hn : Even n) :
    (∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))) ≤ singular n := by
  let primeLoss : Nat.Primes → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2
  let tailLoss : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 0 else primeLoss p
  let T : ℝ := ∏' p : Nat.Primes, (1 - tailLoss p)
  have hT_eq : T = (∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))) := by
    dsimp [T, tailLoss, primeLoss]
  have hp0 : ∀ p, 0 ≤ primeLoss p := fun p => by dsimp [primeLoss]; positivity
  have ht0 : ∀ p, 0 ≤ tailLoss p := fun p => by
    dsimp [tailLoss]
    split_ifs
    · exact le_rfl
    · exact hp0 p
  let loss : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ n then 0 else primeLoss p
  have htwo : 2 ∣ n := even_iff_two_dvd.mp hn
  have hle : ∀ p, loss p ≤ tailLoss p := by
    intro p
    by_cases hp : (p : ℕ) = 2
    · dsimp [loss, tailLoss]
      simp [hp, htwo]
    · dsimp [loss, tailLoss]
      simp only [hp, ite_false]
      split_ifs
      · exact hp0 p
      · exact le_rfl
  have hln : ∀ p, 0 ≤ loss p := by
    intro p
    dsimp [loss]
    split_ifs
    · exact le_rfl
    · exact hp0 p
  have hl : Summable loss := (summable_prime_loss_v4m9x).of_nonneg_of_le hln (fun p => by
    dsimp [loss]
    split_ifs
    · exact hp0 p
    · exact le_rfl)
  have ht : Summable tailLoss := (summable_prime_loss_v4m9x).of_nonneg_of_le
    ht0 (fun p => by dsimp [tailLoss]; split_ifs <;> [exact hp0 p; exact le_rfl])
  have hm : Multipliable (fun p => 1 - loss p) := by
    simpa only [loss, sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (by simpa only [loss] using hl.neg)
  have htm : Multipliable (fun p => 1 - tailLoss p) := by
    simpa only [tailLoss, sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (by simpa only [tailLoss] using ht.neg)
  have hc : T ≤ ∏' p, (1 - loss p) :=
    le_of_tendsto_of_tendsto' htm.hasProd hm.hasProd (fun s =>
      Finset.prod_le_prod₀ (fun p _ => by simpa only [tailLoss, primeLoss] using (tail_factor_pos_v4m9x p).le)
        (fun p _ => by linarith [hle p]))
  have heq : (∏' p : Nat.Primes, if (p : ℕ) ∣ n then 1 else
      1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏' p, (1 - loss p) := by
    apply tprod_congr
    intro p
    by_cases hp : (p : ℕ) ∣ n <;> simp [loss, primeLoss, hp]
  have hf : 1 ≤ ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    linarith
  rw [← hT_eq]
  unfold singular
  rw [heq]
  exact hc.trans (le_mul_of_one_le_right (tprod_nonneg (fun p =>
    le_trans (by simpa only [tailLoss, primeLoss] using (tail_factor_pos_v4m9x p).le) (by linarith [hle p]))) hf)

/-- For even n, the scale is at least the tail-product constant times Y over log N squared. -/
private lemma scale_ge_tail_v4m9x (N ε : ℝ) (n : ℕ) (hn : Even n)
    (hN : 1 < N) (hε0 : 0 < ε) (hε1 : ε ≤ 5 / 12) :
    (∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))) *
      localization N ε / (Real.log N) ^ 2 ≤ scale N (localization N ε) n := by
  set c : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))
  have hNpos : 0 < N := by linarith
  have hYpos : 0 < localization N ε := by
    unfold localization
    exact Real.rpow_pos_of_pos hNpos _
  have hYgt1 : 1 < localization N ε := by
    unfold localization
    exact Real.one_lt_rpow hN (by linarith)
  have hLpos : 0 < Real.log N := Real.log_pos hN
  have hlogYpos : 0 < Real.log (localization N ε) := Real.log_pos hYgt1
  have hlogY_le : Real.log (localization N ε) ≤ Real.log N := by
    unfold localization
    rw [Real.log_rpow hNpos]
    nlinarith
  have hc0 : 0 ≤ c := (tail_lower_pos_v4m9x).le
  have hc_le : c ≤ singular n := tail_lower_le_singular_v4m9x n hn
  have hnum : c * localization N ε ≤ singular n * localization N ε :=
    mul_le_mul_of_nonneg_right hc_le hYpos.le
  have hden_le : Real.log (localization N ε) * Real.log N ≤
      Real.log N * Real.log N :=
    mul_le_mul_of_nonneg_right hlogY_le hLpos.le
  have hden_pos : 0 < Real.log (localization N ε) * Real.log N :=
    mul_pos hlogYpos hLpos
  have hsqpos : 0 < Real.log N * Real.log N := mul_pos hLpos hLpos
  have hmain :
      c * localization N ε / (Real.log N) ^ 2 ≤
        (singular n * localization N ε) /
          (Real.log (localization N ε) * Real.log N) := by
    rw [pow_two, div_le_div_iff₀ hsqpos hden_pos]
    exact mul_le_mul hnum hden_le
      (mul_nonneg hlogYpos.le hLpos.le)
      (mul_nonneg (singular_nonneg n) hYpos.le)
  unfold scale
  exact hmain

/-- Elementary size threshold for the final constants. -/
private lemma threshold_le_v4m9x (A B R : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hR : 0 < R) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      1 ≤ Real.log N ∧ A ≤ Real.sqrt (Real.log N) ∧ R ≤ Real.log N ^ B := by
  set C : ℝ := max 1 (max (A ^ 2) (R ^ (1 / B)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCA : A ^ 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCR : R ^ (1 / B) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨max 2 (Real.exp C), le_max_left _ _, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := by linarith
  have hNexp : Real.exp C ≤ N := le_trans (le_max_right _ _) hN
  have hlogC : C ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos C) hNexp
    simpa [Real.log_exp] using this
  have hlog1 : 1 ≤ Real.log N := hC1.trans hlogC
  have hlog_nonneg : 0 ≤ Real.log N := le_trans zero_le_one hlog1
  refine ⟨hlog1, ?_, ?_⟩
  · have hA2le : A ^ 2 ≤ Real.log N := hCA.trans hlogC
    have := Real.sqrt_le_sqrt hA2le
    rwa [Real.sqrt_sq hA] at this
  · have hR1le : R ^ (1 / B) ≤ Real.log N := hCR.trans hlogC
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hR _).le hR1le hB.le
    have heq : (R ^ (1 / B)) ^ B = R := by
      rw [← Real.rpow_mul hR.le]
      have hmul : (1 / B) * B = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rwa [heq] at hpow


/-- The block count is at most (|K|+1) times log N once log N is at least one. -/
private lemma ceil_mul_le_v4m9x (K N : ℝ) (hL : 1 ≤ Real.log N) :
    ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) ≤ (|K| + 1) * Real.log N := by
  set L := Real.log N
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have habs : K ≤ |K| := le_abs_self K
  have hKL : K * L ≤ |K| * L := mul_le_mul_of_nonneg_right habs hL0
  by_cases hx : 0 ≤ K * L
  · have hceil := Nat.ceil_lt_add_one hx
    have hL1 : 1 ≤ L := hL
    have hmain : K * L + 1 ≤ (|K| + 1) * L := by
      nlinarith [hKL, hL1, abs_nonneg K]
    linarith
  · have hxnonpos : K * L ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hceil0 : ⌈K * L⌉₊ = 0 := Nat.ceil_eq_zero.mpr hxnonpos
    rw [hceil0]
    simp only [Nat.cast_zero]
    exact mul_nonneg (by linarith [abs_nonneg K]) hL0

/-- Arithmetic assembly for the pointwise bound off the bad blocks. -/
private lemma pointwise_arith_v4m9x
    (B K K₂ L Y logY sing c s_mod e_sum jcount : ℝ)
    (hL : 1 ≤ L) (hY : 0 < Y) (hlogY : 0 < logY) (hlogYle : logY ≤ L)
    (hcpos : 0 < c) (hc_le : c ≤ sing) (hsing_nonneg : 0 ≤ sing)
    (hjc : 0 ≤ jcount) (hB : 0 < B)
    (hmodel : s_mod ≤ K₂ * Y / logY)
    (hJ : jcount ≤ (|K| + 1) * L)
    (hsqrt : 200000000 * max K₂ 0 ≤ Real.sqrt L)
    (hlogB : 200000000 * (|K| + 1) / c ≤ L ^ B)
    (herr : e_sum ≤ Real.sqrt L *
      (sing / L ^ (2 : ℕ) * s_mod + jcount * (Y / L ^ (B + 4)))) :
    e_sum ≤ 0.00000001 * (sing * Y / (logY * L)) := by
  have hLpos : 0 < L := by linarith
  have hsqrtpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hscale_nonneg : 0 ≤ sing * Y / (logY * L) :=
    div_nonneg (mul_nonneg hsing_nonneg hY.le) (mul_pos hlogY hLpos).le
  set scale0 : ℝ := sing * Y / (logY * L)
  have hscale0_nonneg : 0 ≤ scale0 := hscale_nonneg
  set s1 : ℝ := Real.sqrt L * (sing / L ^ (2 : ℕ) * s_mod)
  set s2 : ℝ := Real.sqrt L * (jcount * (Y / L ^ (B + 4)))
  have hsum_eq : Real.sqrt L *
      (sing / L ^ (2 : ℕ) * s_mod + jcount * (Y / L ^ (B + 4))) = s1 + s2 := by
    dsimp [s1, s2]
    ring
  have hesum : e_sum ≤ s1 + s2 := by
    rw [hsum_eq] at herr
    exact herr
  have hs1 : s1 ≤ 0.000000005 * scale0 := by
    have h1 : s1 ≤ Real.sqrt L * (sing / L ^ (2 : ℕ) * (K₂ * Y / logY)) := by
      dsimp [s1]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg L)
      apply mul_le_mul_of_nonneg_left hmodel
      exact div_nonneg hsing_nonneg (sq_nonneg L)
    have h2 : Real.sqrt L * (sing / L ^ (2 : ℕ) * (K₂ * Y / logY)) =
        K₂ * scale0 / Real.sqrt L := by
      dsimp [scale0]
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
      have hsqrtne : Real.sqrt L ≠ 0 := hsqrtpos.ne'
      have hlogne : logY ≠ 0 := hlogY.ne'
      have hLne : L ≠ 0 := hLpos.ne'
      rw [show L ^ (2 : ℕ) = L * L by ring]
      field_simp [hsqrtne, hlogne, hLne]
      rw [hsq]
      ring
    have h3 : K₂ * scale0 / Real.sqrt L ≤ max K₂ 0 * scale0 / Real.sqrt L := by
      have hk : K₂ * scale0 ≤ max K₂ 0 * scale0 :=
        mul_le_mul_of_nonneg_right (le_max_left K₂ 0) hscale0_nonneg
      exact div_le_div_of_nonneg_right hk hsqrtpos.le
    have hquot : max K₂ 0 / Real.sqrt L ≤ 0.000000005 := by
      rw [div_le_iff₀ hsqrtpos]
      nlinarith [hsqrt]
    have h4 : max K₂ 0 * scale0 / Real.sqrt L ≤ 0.000000005 * scale0 := by
      have hEq : max K₂ 0 * scale0 / Real.sqrt L =
          (max K₂ 0 / Real.sqrt L) * scale0 := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hquot hscale0_nonneg
    calc
      s1 ≤ Real.sqrt L * (sing / L ^ (2 : ℕ) * (K₂ * Y / logY)) := h1
      _ = K₂ * scale0 / Real.sqrt L := h2
      _ ≤ max K₂ 0 * scale0 / Real.sqrt L := h3
      _ ≤ 0.000000005 * scale0 := h4
  have hs2 : s2 ≤ 0.000000005 * scale0 := by
    have hsqrt_le_L : Real.sqrt L ≤ L := by
      have hLe : L ≤ L ^ 2 := by nlinarith [sq_nonneg L]
      have h := Real.sqrt_le_sqrt hLe
      rwa [Real.sqrt_sq hLpos.le] at h
    have hLpow4_eq : L ^ (B + 4) = L ^ B * L ^ 4 := by
      have := Real.rpow_add hLpos B (4 : ℝ)
      simpa [Real.rpow_natCast] using this
    have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
    have hLpow4pos : 0 < L ^ 4 := pow_pos hLpos 4
    have hYterm_nonneg : 0 ≤ Y / L ^ (B + 4) :=
      div_nonneg hY.le (Real.rpow_pos_of_pos hLpos _).le
    have hA_nonneg : 0 ≤ jcount * (Y / L ^ (B + 4)) :=
      mul_nonneg hjc hYterm_nonneg
    have step1 : s2 ≤ L * (jcount * (Y / L ^ (B + 4))) := by
      dsimp [s2]
      exact mul_le_mul_of_nonneg_right hsqrt_le_L hA_nonneg
    have step2 : L * (jcount * (Y / L ^ (B + 4))) ≤
        L * (((|K| + 1) * L) * (Y / L ^ (B + 4))) := by
      apply mul_le_mul_of_nonneg_left _ hLpos.le
      exact mul_le_mul_of_nonneg_right hJ hYterm_nonneg
    have hscale_lower : c * Y / L ^ (2 : ℕ) ≤ scale0 := by
      dsimp [scale0]
      have hLsqpos : 0 < L * L := mul_pos hLpos hLpos
      have hden_pos : 0 < logY * L := mul_pos hlogY hLpos
      have hden_le : logY * L ≤ L * L := mul_le_mul_of_nonneg_right hlogYle hLpos.le
      rw [show L ^ (2 : ℕ) = L * L by ring]
      rw [div_le_div_iff₀ hLsqpos hden_pos]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hc_le hY.le)
        hden_le
        (mul_nonneg hlogY.le hLpos.le)
        (mul_nonneg hsing_nonneg hY.le)
    have hKc : 200000000 * (|K| + 1) ≤ c * L ^ B := by
      have := (div_le_iff₀ hcpos).mp hlogB
      nlinarith [this]
    have hKdiv : (|K| + 1) / L ^ B ≤ c / 200000000 := by
      rw [div_le_div_iff₀ hLBpos (by norm_num : (0 : ℝ) < 200000000)]
      nlinarith [hKc]
    have hRHS_eq : L * (((|K| + 1) * L) * (Y / L ^ (B + 4))) =
        ((|K| + 1) / L ^ B) * (Y / L ^ (2 : ℕ)) := by
      rw [hLpow4_eq]
      have hLne : L ≠ 0 := hLpos.ne'
      have hLBne : L ^ B ≠ 0 := hLBpos.ne'
      have hL4ne : L ^ 4 ≠ 0 := pow_ne_zero 4 hLne
      field_simp [hLne, hLBne, hL4ne]
    have hRHS_le : L * (((|K| + 1) * L) * (Y / L ^ (B + 4))) ≤
        0.000000005 * (c * Y / L ^ (2 : ℕ)) := by
      rw [hRHS_eq]
      have hYdiv_nonneg : 0 ≤ Y / L ^ (2 : ℕ) := div_nonneg hY.le (sq_nonneg L)
      have hmul := mul_le_mul_of_nonneg_right hKdiv hYdiv_nonneg
      have hcoe : c / 200000000 * (Y / L ^ (2 : ℕ)) =
          0.000000005 * (c * Y / L ^ (2 : ℕ)) := by ring
      rwa [hcoe] at hmul
    calc
      s2 ≤ L * (((|K| + 1) * L) * (Y / L ^ (B + 4))) := step1.trans step2
      _ ≤ 0.000000005 * (c * Y / L ^ (2 : ℕ)) := hRHS_le
      _ ≤ 0.000000005 * scale0 :=
        mul_le_mul_of_nonneg_left hscale_lower (by norm_num)
  have hs12 : s1 + s2 ≤ 0.00000001 * scale0 := by
    have hsum := add_le_add hs1 hs2
    have hconst : (0.000000005 : ℝ) + 0.000000005 = 0.00000001 := by norm_num
    calc
      s1 + s2 ≤ 0.000000005 * scale0 + 0.000000005 * scale0 := hsum
      _ = (0.000000005 + 0.000000005) * scale0 := by ring
      _ = 0.00000001 * scale0 := by rw [hconst]
  exact hesum.trans hs12


/-- Sum off the bad blocks is below the target tolerance. -/
private lemma sum_error_of_not_bad_v4m9x
    (ε B K K₂ : ℝ) (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ → ℕ → ℝ)
    (N : ℝ) (n : ℕ)
    (hN1 : 1 < N) (hε : 0 < ε) (hεle : ε ≤ 5 / 12) (hB : 0 < B)
    (hlog1 : 1 ≤ Real.log N)
    (hsqrtA1 : 200000000 * max K₂ 0 ≤ Real.sqrt (Real.log N))
    (hlogBR : 200000000 * (|K| + 1) /
      (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2)))
      ≤ Real.log N ^ B)
    (hnwin : n ∈ window N ε)
    (hmodel : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
      weightedCofactors true N (localization N ε) (M j N) n (w j N) ≤
      K₂ * localization N ε / Real.log (localization N ε))
    (hpoint : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊,
      |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
        singular n / Real.log N *
          weightedCofactors true N (localization N ε) (M j N) n (w j N)| ≤
      Real.sqrt (Real.log N) *
        (singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
            (Real.log N) ^ (2 : ℕ) +
          localization N ε / (Real.log N) ^ (B + 4))) :
    ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
      |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
        singular n / Real.log N *
          weightedCofactors true N (localization N ε) (M j N) n (w j N)| ≤
      0.00000001 * scale N (localization N ε) n := by
  have hNpos : 0 < N := by linarith
  have hLpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  have hYpos : 0 < localization N ε := by
    unfold localization
    exact Real.rpow_pos_of_pos hNpos _
  have hYgt1 : 1 < localization N ε := by
    unfold localization
    exact Real.one_lt_rpow hN1 (by linarith)
  have hlogYpos : 0 < Real.log (localization N ε) := Real.log_pos hYgt1
  have hlogY_le : Real.log (localization N ε) ≤ Real.log N := by
    unfold localization
    rw [Real.log_rpow hNpos]
    have hExp : 7 / 12 + ε ≤ 1 := by linarith
    nlinarith [hLpos, hExp]
  set c : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))
  have hcpos : 0 < c := by simpa [c] using tail_lower_pos_v4m9x
  have hsum_err : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
        |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
          singular n / Real.log N *
            weightedCofactors true N (localization N ε) (M j N) n (w j N)| ≤
      Real.sqrt (Real.log N) *
        (singular n / (Real.log N) ^ (2 : ℕ) *
          (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            weightedCofactors true N (localization N ε) (M j N) n (w j N)) +
          ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
            (localization N ε / (Real.log N) ^ (B + 4))) := by
    have hstep := Finset.sum_le_sum hpoint
    have hsumtol : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
        (singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
            (Real.log N) ^ (2 : ℕ) +
          localization N ε / (Real.log N) ^ (B + 4)) =
        singular n / (Real.log N) ^ (2 : ℕ) *
          (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            weightedCofactors true N (localization N ε) (M j N) n (w j N)) +
          ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
            (localization N ε / (Real.log N) ^ (B + 4)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have hterm : ∀ j : ℕ,
            singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
                (Real.log N) ^ (2 : ℕ) =
              singular n / (Real.log N) ^ (2 : ℕ) *
                weightedCofactors true N (localization N ε) (M j N) n (w j N) := by
          intro j
          ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]
      · simp [Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
          |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
            singular n / Real.log N *
              weightedCofactors true N (localization N ε) (M j N) n (w j N)| ≤
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            Real.sqrt (Real.log N) *
              (singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
                  (Real.log N) ^ (2 : ℕ) +
                localization N ε / (Real.log N) ^ (B + 4)) := hstep
      _ = Real.sqrt (Real.log N) * ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            (singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
                (Real.log N) ^ (2 : ℕ) +
              localization N ε / (Real.log N) ^ (B + 4)) := by
          rw [Finset.mul_sum]
      _ = Real.sqrt (Real.log N) *
            (singular n / (Real.log N) ^ (2 : ℕ) *
              (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
                weightedCofactors true N (localization N ε) (M j N) n (w j N)) +
              ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
                (localization N ε / (Real.log N) ^ (B + 4))) := by
          rw [hsumtol]
  have hpt := pointwise_arith_v4m9x B K K₂ (Real.log N) (localization N ε)
    (Real.log (localization N ε)) (singular n) c
    (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
      weightedCofactors true N (localization N ε) (M j N) n (w j N))
    (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
      |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
        singular n / Real.log N *
          weightedCofactors true N (localization N ε) (M j N) n (w j N)|)
    ((⌈K * Real.log N⌉₊ : ℕ) : ℝ)
    hlog1 hYpos hlogYpos hlogY_le hcpos
    (tail_lower_le_singular_v4m9x n (Finset.mem_filter.mp hnwin).2)
    (singular_nonneg n) (Nat.cast_nonneg _) hB
    hmodel
    (ceil_mul_le_v4m9x K N hlog1)
    hsqrtA1 hlogBR hsum_err
  simpa [scale] using hpt

/-- LEAF: Jia page 260 Lemma 19 summed over at most K log N dyadic blocks with constants uniform in the block data, HARD.
Lemma 19 holds with implicit constants depending only on epsilon and B. A union over
K log N blocks at a larger exponent bounds the summed absolute errors by D times C of n
times the summed model counts over log N squared plus a negligible term. When the summed
model counts are at most K₂ Y over log Y, this is below 0.00000001 times the scale for large N,
since C of n is bounded below on even n. The sealed Decomp565d.lemma19_rough_input lets its
constants depend on M and the weights, so it does not yield this union directly. -/
theorem lemma19_blocks_uniform :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ (K K₂ : ℝ) (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M j N ∧
          M j N ≤ (localization N ε) ^ (1 - delta ε)) →
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, 0 ≤ w j N m ∧ w j N m ≤ 1) →
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → w j N m = 0) →
      (∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        ∑ j ∈ range ⌈K * log N⌉₊,
          weightedCofactors true N (localization N ε) (M j N) n (w j N) ≤
        K₂ * localization N ε / log (localization N ε)) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ range ⌈K * log N⌉₊,
            |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
              singular n / log N *
                weightedCofactors true N (localization N ε) (M j N) n (w j N)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e0, he0, hR⟩ := Decomp565d.lemma19_rough_input
  refine ⟨min e0 (5 / 12), lt_min he0 (by norm_num), ?_⟩
  intro ε B hε hεe hB K K₂ M w hM hw hrough hbound
  have hεle : ε ≤ 5 / 12 := (le_of_lt hεe).trans (min_le_right e0 (5 / 12))
  have hεlt : ε < e0 := lt_of_lt_of_le hεe (min_le_left e0 (5 / 12))
  obtain ⟨T, hT⟩ := hbound
  let tol : ℕ → ℝ → ℕ → ℝ := fun j N n =>
    singular n * weightedCofactors true N (localization N ε) (M j N) n (w j N) /
        (Real.log N) ^ (2 : ℕ) +
      localization N ε / (Real.log N) ^ (B + 4)
  let err : ℕ → ℝ → ℕ → ℝ := fun j N n =>
    weightedCofactors false N (localization N ε) (M j N) n (w j N) -
      singular n / Real.log N *
        weightedCofactors true N (localization N ε) (M j N) n (w j N)
  let bad : ℕ → ℝ → Finset ℕ := fun j N =>
    (window N ε).filter (fun n => Real.sqrt (Real.log N) * tol j N n < |err j N n|)
  let jstar : ℝ → ℕ := fun N =>
    if h : (Finset.range ⌈K * Real.log N⌉₊).Nonempty then
      Classical.choose (Finset.exists_max_image (Finset.range ⌈K * Real.log N⌉₊)
        (fun j => (bad j N).card) h)
    else 0
  let Mstar : ℝ → ℝ := fun N => M (jstar N) N
  let astar : ℝ → ℕ → ℝ := fun N m => w (jstar N) N m
  have hMstar : ∀ N : ℝ, 2 ≤ N →
      (localization N ε) ^ (119 / 135 : ℝ) ≤ Mstar N ∧
        Mstar N ≤ (localization N ε) ^ (1 - delta ε) := by
    intro N hN
    dsimp [Mstar]
    exact hM (jstar N) N hN
  have hastar : ∀ N : ℝ, ∀ m : ℕ, 0 ≤ astar N m ∧ astar N m ≤ 1 := by
    intro N m
    dsimp [astar]
    exact hw (jstar N) N m
  have hroughstar : ∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
      (p : ℝ) < (localization N ε) ^ delta ε → astar N m = 0 := by
    intro N hN m p hp hpm hpY
    dsimp [astar]
    exact hrough (jstar N) N hN m p hp hpm hpY
  obtain ⟨C', D, N', hDpos, hrough_bound⟩ :=
    hR ε (B + 4) hε hεlt (by linarith) Mstar astar hMstar hastar hroughstar
  have hrough_bound' : ∀ N : ℝ, N' ≤ N →
      (((window N ε).filter (fun n =>
        D * tol (jstar N) N n < |err (jstar N) N n|)).card : ℝ) ≤
      C' * windowLength N ε / Real.log N ^ (B + 4) := by
    intro N hN
    have := hrough_bound N hN
    simpa [tol, err, Mstar, astar] using this
  set c : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))
  have hcpos : 0 < c := by simpa [c] using tail_lower_pos_v4m9x
  let A1 : ℝ := 200000000 * max K₂ 0
  have hA1_nonneg : 0 ≤ A1 := by
    dsimp [A1]
    exact mul_nonneg (by norm_num) (le_max_right K₂ 0)
  let Ath : ℝ := max D A1
  have hAth_nonneg : 0 ≤ Ath := hA1_nonneg.trans (le_max_right D A1)
  let Rth : ℝ := 200000000 * (|K| + 1) / c
  have hRth_pos : 0 < Rth := by
    dsimp [Rth]
    apply div_pos
    · apply mul_pos (by norm_num)
      linarith [abs_nonneg K]
    · exact hcpos
  obtain ⟨Nth, hNth2, hNth⟩ :=
    threshold_le_v4m9x Ath B Rth hAth_nonneg hB hRth_pos
  refine ⟨(|K| + 1) * max C' 0, max N' (max T Nth), ?_⟩
  intro N hN
  have hN' : N' ≤ N := (le_max_left _ _).trans hN
  have hNT : max T Nth ≤ N := (le_max_right _ _).trans hN
  have hTN : T ≤ N := (le_max_left T Nth).trans hNT
  have hNthN : Nth ≤ N := (le_max_right T Nth).trans hNT
  have hN2 : 2 ≤ N := hNth2.trans hNthN
  have hN1 : 1 < N := by linarith
  have hNpos : 0 < N := by linarith
  obtain ⟨hlog1, hsqrtAth, hlogB⟩ := hNth N hNthN
  have hLpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  have hDle_sqrt : D ≤ Real.sqrt (Real.log N) := (le_max_left D A1).trans hsqrtAth
  have hA1le_sqrt : A1 ≤ Real.sqrt (Real.log N) := (le_max_right D A1).trans hsqrtAth
  have hYpos : 0 < localization N ε := by
    unfold localization
    exact Real.rpow_pos_of_pos hNpos _
  have hYgt1 : 1 < localization N ε := by
    unfold localization
    exact Real.one_lt_rpow hN1 (by linarith)
  have hY1 : 1 ≤ localization N ε := le_of_lt hYgt1
  have hlogYpos : 0 < Real.log (localization N ε) := Real.log_pos hYgt1
  have hlogY_le : Real.log (localization N ε) ≤ Real.log N := by
    unfold localization
    rw [Real.log_rpow hNpos]
    have hExp : 7 / 12 + ε ≤ 1 := by linarith
    nlinarith [hLpos, hExp]
  change (((window N ε).filter (fun n =>
      0.00000001 * scale N (localization N ε) n <
        ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|)).card : ℝ) ≤
    ((|K| + 1) * max C' 0) * windowLength N ε / Real.log N ^ B
  by_cases hJne : (Finset.range ⌈K * Real.log N⌉₊).Nonempty
  · have hJstar_max : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊,
        ((bad j N).card : ℝ) ≤ ((bad (jstar N) N).card : ℝ) := by
      intro j hj
      have hspec := Classical.choose_spec (Finset.exists_max_image
        (Finset.range ⌈K * Real.log N⌉₊) (fun j => (bad j N).card) hJne)
      dsimp [jstar]
      rw [dif_pos hJne]
      exact_mod_cast hspec.2 j hj
    have hbad_bound : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊,
        ((bad j N).card : ℝ) ≤ C' * windowLength N ε / Real.log N ^ (B + 4) := by
      intro j hj
      refine (hJstar_max j hj).trans ?_
      have hsubset : bad (jstar N) N ⊆
          (window N ε).filter (fun n =>
            D * tol (jstar N) N n < |err (jstar N) N n|) := by
        intro n hn
        dsimp [bad] at hn
        rw [Finset.mem_filter] at hn
        obtain ⟨hnwin, hlt⟩ := hn
        have htol_pos : 0 < tol (jstar N) N n := by
          dsimp [tol]
          exact rough_tolerance_pos N (localization N ε) (M (jstar N) N) (B + 4) n
            (w (jstar N) N) hN1 hYpos (fun m => (hw (jstar N) N m).1)
        have hle : D * tol (jstar N) N n ≤
            Real.sqrt (Real.log N) * tol (jstar N) N n :=
          mul_le_mul_of_nonneg_right hDle_sqrt htol_pos.le
        exact Finset.mem_filter.mpr ⟨hnwin, lt_of_le_of_lt hle hlt⟩
      have hcard_le_rough : ((bad (jstar N) N).card : ℝ) ≤
          (((window N ε).filter (fun n =>
            D * tol (jstar N) N n < |err (jstar N) N n|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      exact hcard_le_rough.trans (hrough_bound' N hN')
    have hC'nonneg : 0 ≤ C' := by
      obtain ⟨j0, hj0⟩ := hJne
      have hQpos : 0 < windowLength N ε / Real.log N ^ (B + 4) := by
        apply div_pos
        · unfold windowLength
          exact Real.rpow_pos_of_pos hNpos _
        · exact Real.rpow_pos_of_pos hLpos _
      have hcard0 := hbad_bound j0 hj0
      have hrhs_eq : C' * windowLength N ε / Real.log N ^ (B + 4) =
          C' * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      rw [hrhs_eq] at hcard0
      have hnonneg_prod : 0 ≤ C' * (windowLength N ε / Real.log N ^ (B + 4)) :=
        (Nat.cast_nonneg _).trans hcard0
      by_contra hneg
      have hCneg : C' < 0 := lt_of_not_ge hneg
      have hprodneg : C' * (windowLength N ε / Real.log N ^ (B + 4)) < 0 :=
        mul_neg_of_neg_of_pos hCneg hQpos
      linarith
    have hSsub : (window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|) ⊆
        (Finset.range ⌈K * Real.log N⌉₊).biUnion (fun j => bad j N) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnwin, hbadcond⟩ := hn
      by_contra hnot
      have hmem : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊, n ∉ bad j N := by
        intro j hj hnj
        exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, hnj⟩)
      have hpoint : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊,
          |err j N n| ≤ Real.sqrt (Real.log N) * tol j N n := by
        intro j hj
        have hnotbad := hmem j hj
        have hnotineq : ¬ (Real.sqrt (Real.log N) * tol j N n < |err j N n|) := by
          intro hlt
          apply hnotbad
          exact Finset.mem_filter.mpr ⟨hnwin, hlt⟩
        exact le_of_not_gt hnotineq
      have hpt_scale : (∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|) ≤
          0.00000001 * scale N (localization N ε) n := by
        have hma := hT N hTN n hnwin
        exact sum_error_of_not_bad_v4m9x ε B K K₂ M w N n hN1 hε hεle hB hlog1
          (by simpa [A1] using hA1le_sqrt)
          (by simpa [Rth, c] using hlogB)
          hnwin hma (by simpa [err] using hpoint)
      linarith
    have hSunion_card : (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|)).card : ℝ) ≤
        ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ) := by
      have hcard_nat : ((window N ε).filter (fun n =>
          0.00000001 * scale N (localization N ε) n <
            ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|)).card ≤
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, (bad j N).card :=
        (Finset.card_le_card hSsub).trans Finset.card_biUnion_le
      exact_mod_cast hcard_nat
    have hsum_bad : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ) ≤
        ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
          (C' * windowLength N ε / Real.log N ^ (B + 4)) := by
      calc
        ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ) ≤
            ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
              C' * windowLength N ε / Real.log N ^ (B + 4) :=
          Finset.sum_le_sum hbad_bound
        _ = ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
              (C' * windowLength N ε / Real.log N ^ (B + 4)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hwindow_pos : 0 < windowLength N ε := by
      unfold windowLength
      exact Real.rpow_pos_of_pos hNpos _
    have hLpow_pos : 0 < Real.log N ^ (B + 4) := Real.rpow_pos_of_pos hLpos _
    have hQpos : 0 < windowLength N ε / Real.log N ^ (B + 4) :=
      div_pos hwindow_pos hLpow_pos
    have hJle : ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) ≤ (|K| + 1) * Real.log N :=
      ceil_mul_le_v4m9x K N hlog1
    have hCterm : C' * windowLength N ε / Real.log N ^ (B + 4) ≤
        max C' 0 * windowLength N ε / Real.log N ^ (B + 4) := by
      have hQeq : C' * windowLength N ε / Real.log N ^ (B + 4) =
          C' * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      have hQeq2 : max C' 0 * windowLength N ε / Real.log N ^ (B + 4) =
          max C' 0 * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      rw [hQeq, hQeq2]
      exact mul_le_mul_of_nonneg_right (le_max_left C' 0) hQpos.le
    have hCterm_nonneg : 0 ≤ C' * windowLength N ε / Real.log N ^ (B + 4) := by
      have hQeq : C' * windowLength N ε / Real.log N ^ (B + 4) =
          C' * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      rw [hQeq]
      exact mul_nonneg hC'nonneg hQpos.le
    have hb_nonneg : 0 ≤ (|K| + 1) * Real.log N :=
      mul_nonneg (by linarith [abs_nonneg K]) hLpos.le
    have hprod_le : ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
        (C' * windowLength N ε / Real.log N ^ (B + 4)) ≤
        ((|K| + 1) * Real.log N) *
          (max C' 0 * windowLength N ε / Real.log N ^ (B + 4)) :=
      mul_le_mul hJle hCterm hCterm_nonneg hb_nonneg
    have hratio : Real.log N / Real.log N ^ (B + 4) ≤ 1 / Real.log N ^ B := by
      have hpow_add : Real.log N ^ (B + 4) =
          Real.log N ^ B * Real.log N ^ 4 := by
        have := Real.rpow_add hLpos B (4 : ℝ)
        simpa [Real.rpow_natCast] using this
      have hLBpos : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hLpos B
      have hL4pos : 0 < Real.log N ^ 4 := pow_pos hLpos 4
      rw [hpow_add]
      rw [div_le_div_iff₀ (mul_pos hLBpos hL4pos) hLBpos]
      have hL2ge : Real.log N ≤ Real.log N ^ 2 := by
        nlinarith [sq_nonneg (Real.log N)]
      have hL4ge : Real.log N ≤ Real.log N ^ 4 := by
        have h2 : Real.log N ^ 2 ≤ Real.log N ^ 4 := by
          have hL2ge1 : 1 ≤ Real.log N ^ 2 := by nlinarith [hL2ge, hlog1]
          nlinarith [sq_nonneg (Real.log N ^ 2)]
        exact hL2ge.trans h2
      rw [mul_comm (Real.log N) (Real.log N ^ B), one_mul]
      exact mul_le_mul_of_nonneg_left hL4ge hLBpos.le
    have hprod_final : ((|K| + 1) * Real.log N) *
          (max C' 0 * windowLength N ε / Real.log N ^ (B + 4)) ≤
        ((|K| + 1) * max C' 0) * windowLength N ε / Real.log N ^ B := by
      have hEqL : ((|K| + 1) * Real.log N) *
            (max C' 0 * windowLength N ε / Real.log N ^ (B + 4)) =
          ((|K| + 1) * max C' 0 * windowLength N ε) *
            (Real.log N / Real.log N ^ (B + 4)) := by ring
      have hEqR : ((|K| + 1) * max C' 0) * windowLength N ε / Real.log N ^ B =
          ((|K| + 1) * max C' 0 * windowLength N ε) * (1 / Real.log N ^ B) := by ring
      rw [hEqL, hEqR]
      apply mul_le_mul_of_nonneg_left hratio
      exact mul_nonneg (mul_nonneg (by linarith [abs_nonneg K])
        (le_max_right C' 0)) hwindow_pos.le
    exact hSunion_card.trans (hsum_bad.trans (hprod_le.trans hprod_final))
  · have hJ0 : ⌈K * Real.log N⌉₊ = 0 := by
      by_contra hne
      apply hJne
      exact ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hne)⟩
    have hfilter_empty : (window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, |err j N n|) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn
      simp only [hJ0, Finset.range_zero, Finset.sum_empty, not_lt]
      exact mul_nonneg (by norm_num) (scale_nonneg n (by linarith) hY1)
    rw [hfilter_empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    apply div_nonneg
    · exact mul_nonneg
        (mul_nonneg (by linarith [abs_nonneg K]) (le_max_right C' 0))
        (Real.rpow_nonneg hNpos.le _)
    · exact (Real.rpow_pos_of_pos hLpos B).le

#print axioms count_transfer
#print axioms lemma19_blocks_uniform
end
end LeanLab.Languasco2004.Feed578bBlocks
