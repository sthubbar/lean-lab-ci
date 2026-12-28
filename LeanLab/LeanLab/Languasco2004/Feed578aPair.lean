/-
Jia 1996 page 283 display 58, with the page 278 linear sieve comparison and page 253 Lemma 17.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp578a.pair_sieve_transfer into a sieve reduction LEAF and a
dyadic block union LEAF for Lemma 17. Both remain OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp565c

namespace LeanLab.Languasco2004.Feed578aPair
open Finset Real Decomp279a Decomp316a Source565 Decomp565c
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Display 58 support: a pointwise reduction with slack 0.00000004 times the scale leaves
only the block error above 0.00000001 times the scale on the exceptional set. -/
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

/-- LEAF: Jia page 283 display 58 with the page 278 linear sieve comparison, the reduction of the pair transfer to Lemma 17 remainders, HARD.
For small epsilon, the fundamental lemma sieve weights of level Y to 19/36 divided by pq at
the cutoff Y to delta, combined with the pairs of pairDomain true, give bounded weights on
moduli m equal to p q d coprime to n. The local factor comparison of the A and B main terms
produces C of n over log N. Pointwise for every n of the basic interval, the pair transfer
error is at most 0.00000004 times the scale plus the sum of the absolute Lemma 17 remainders
over at most K log N dyadic blocks of moduli between 1 and Y to 19/36. -/
theorem pair_sieve_reduction :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (K : ℝ) (M : ℕ → ℝ → ℝ) (a : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → 1 ≤ M j N ∧ M j N ≤ (localization N ε) ^ (19 / 36 : ℝ)) ∧
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, |a j N m| ≤ 1) ∧
      ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        |pairMass false true N (localization N ε) n ((localization N ε) ^ delta ε) -
            singular n / log N * pairMass true true N (localization N ε) n ((localization N ε) ^ delta ε)| ≤
          0.00000004 * scale N (localization N ε) n +
          ∑ j ∈ range ⌈K * log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)| := by
  refine ⟨(16 / 135 : ℝ) ^ 3, by norm_num, ?_⟩
  intro ε hε hsmall
  have hcutoff : delta ε ≤ 16 / 135 := delta_cutoff ε hε hsmall.le
  have hlevel : ∀ N : ℝ, 2 ≤ N →
      1 ≤ (localization N ε) ^ (19 / 36 : ℝ) := by
    intro N hN
    exact Real.one_le_rpow
      (Real.one_le_rpow (by linarith) (by linarith)) (by norm_num)
  sorry

/-- The prime-loss square series over primes is summable. -/
private lemma summable_prime_loss_x9m4 :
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
private lemma tail_factor_pos_x9m4 (p : Nat.Primes) :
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
private lemma tail_lower_pos_x9m4 :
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
  have ht : Summable tailLoss := (summable_prime_loss_x9m4).of_nonneg_of_le
    ht0 (fun p => by dsimp [tailLoss]; split_ifs <;> [exact hp0 p; exact le_rfl])
  have hn : Summable (fun p => ‖-tailLoss p‖) := by
    have heq : (fun p => ‖-tailLoss p‖) = tailLoss := by
      funext p
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (ht0 p)]
    rwa [heq]
  have hne := tprod_one_add_ne_zero_of_summable
    (fun p => (show 1 + -tailLoss p ≠ 0 from ne_of_gt (by
      simpa only [tailLoss, primeLoss, sub_eq_add_neg] using tail_factor_pos_x9m4 p)))
    hn
  have hnonneg : 0 ≤ ∏' p : Nat.Primes, (1 - tailLoss p) :=
    tprod_nonneg (fun p => by simpa only [tailLoss, primeLoss] using (tail_factor_pos_x9m4 p).le)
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
private lemma tail_lower_le_singular_x9m4 (n : ℕ) (hn : Even n) :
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
  have hl : Summable loss := (summable_prime_loss_x9m4).of_nonneg_of_le hln (fun p => by
    dsimp [loss]
    split_ifs
    · exact hp0 p
    · exact le_rfl)
  have ht : Summable tailLoss := (summable_prime_loss_x9m4).of_nonneg_of_le
    ht0 (fun p => by dsimp [tailLoss]; split_ifs <;> [exact hp0 p; exact le_rfl])
  have hm : Multipliable (fun p => 1 - loss p) := by
    simpa only [loss, sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (by simpa only [loss] using hl.neg)
  have htm : Multipliable (fun p => 1 - tailLoss p) := by
    simpa only [tailLoss, sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (by simpa only [tailLoss] using ht.neg)
  have hc : T ≤ ∏' p, (1 - loss p) :=
    le_of_tendsto_of_tendsto' htm.hasProd hm.hasProd (fun s =>
      Finset.prod_le_prod₀ (fun p _ => by simpa only [tailLoss, primeLoss] using (tail_factor_pos_x9m4 p).le)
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
    le_trans (by simpa only [tailLoss, primeLoss] using (tail_factor_pos_x9m4 p).le) (by linarith [hle p]))) hf)

/-- For even n, the scale is at least the tail-product constant times Y over log N squared. -/
private lemma scale_ge_tail_x9m4 (N ε : ℝ) (n : ℕ) (hn : Even n)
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
  have hc0 : 0 ≤ c := (tail_lower_pos_x9m4).le
  have hc_le : c ≤ singular n := tail_lower_le_singular_x9m4 n hn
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
private lemma threshold_le_x9m4 (A B R : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hR : 0 < R) :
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
private lemma ceil_mul_le_x9m4 (K N : ℝ) (hL : 1 ≤ Real.log N) :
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

/-- Arithmetic bound for the sum of block remainders off the bad blocks. -/
private lemma outside_bad_sum_x9m4
    (B K c L Y J : ℝ) (hL : 1 ≤ L) (hY : 0 ≤ Y) (hc : 0 < c)
    (hJ : 0 ≤ J) (hJle : J ≤ (|K| + 1) * L)
    (hR : 100000000 * (|K| + 1) / c ≤ L ^ B) :
    J * (Real.sqrt L * (Y / L ^ (B + 4))) ≤ 0.00000001 * (c * Y / L ^ 2) := by
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hsqrt_le : Real.sqrt L ≤ L := by
    have hLe : L ≤ L ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hLe
    rwa [Real.sqrt_sq hL0] at h
  have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hpowpos : 0 < L ^ (B + 4) := Real.rpow_pos_of_pos hLpos _
  have hYdiv_nonneg : 0 ≤ Y / L ^ (B + 4) := div_nonneg hY hpowpos.le
  have hq_nonneg : 0 ≤ Real.sqrt L * (Y / L ^ (B + 4)) :=
    mul_nonneg hsqrt_nonneg hYdiv_nonneg
  have hA_nonneg : 0 ≤ |K| + 1 := by linarith [abs_nonneg K]
  have hstep1 : J * (Real.sqrt L * (Y / L ^ (B + 4))) ≤
      ((|K| + 1) * L) * (Real.sqrt L * (Y / L ^ (B + 4))) :=
    mul_le_mul_of_nonneg_right hJle hq_nonneg
  have hLsqrt_le : L * Real.sqrt L ≤ L ^ 2 := by
    calc L * Real.sqrt L ≤ L * L := mul_le_mul_of_nonneg_left hsqrt_le hL0
      _ = L ^ 2 := by ring
  have hstep2 : ((|K| + 1) * L) * (Real.sqrt L * (Y / L ^ (B + 4))) ≤
      (|K| + 1) * L ^ 2 * (Y / L ^ (B + 4)) := by
    have hprod : L * Real.sqrt L ≤ L ^ 2 := hLsqrt_le
    have h1 : (|K| + 1) * (L * Real.sqrt L) ≤ (|K| + 1) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hprod hA_nonneg
    have h2 : (|K| + 1) * (L * Real.sqrt L) * (Y / L ^ (B + 4)) ≤
        (|K| + 1) * L ^ 2 * (Y / L ^ (B + 4)) :=
      mul_le_mul_of_nonneg_right h1 hYdiv_nonneg
    calc ((|K| + 1) * L) * (Real.sqrt L * (Y / L ^ (B + 4)))
        = (|K| + 1) * (L * Real.sqrt L) * (Y / L ^ (B + 4)) := by ring
      _ ≤ (|K| + 1) * L ^ 2 * (Y / L ^ (B + 4)) := h2
  have hLpow : L ^ (B + 4) = L ^ B * L ^ 4 := by
    have := Real.rpow_add hLpos B (4 : ℝ)
    simpa [Real.rpow_natCast] using this
  have hL4 : L ^ (4 : ℕ) = L ^ 2 * L ^ 2 := by ring
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
  have hL2pos : 0 < L ^ 2 := pow_pos hLpos 2
  have hdiv : (|K| + 1) / L ^ B ≤ 0.00000001 * c := by
    have hmul := (div_le_iff₀ hc).mp hR
    have hmul2 : 0.00000001 * (100000000 * (|K| + 1)) ≤
        0.00000001 * (L ^ B * c) :=
      mul_le_mul_of_nonneg_left hmul (by norm_num)
    have heq : 0.00000001 * (100000000 * (|K| + 1)) = |K| + 1 := by ring
    have heq2 : 0.00000001 * (L ^ B * c) = 0.00000001 * c * L ^ B := by ring
    have hlin : |K| + 1 ≤ 0.00000001 * c * L ^ B := by
      rw [heq, heq2] at hmul2
      exact hmul2
    rw [div_le_iff₀ hLBpos]
    exact hlin
  have hstep3 : (|K| + 1) * L ^ 2 * (Y / L ^ (B + 4)) =
      ((|K| + 1) / L ^ B) * (Y / L ^ 2) := by
    rw [hLpow, hL4]
    have hLBne : L ^ B ≠ 0 := hLBpos.ne'
    have hL2ne : L ^ 2 ≠ 0 := hL2pos.ne'
    field_simp [hLBne, hL2ne]
  have hYdiv2 : 0 ≤ Y / L ^ 2 := div_nonneg hY (sq_nonneg L)
  have hstep4 : ((|K| + 1) / L ^ B) * (Y / L ^ 2) ≤
      (0.00000001 * c) * (Y / L ^ 2) :=
    mul_le_mul_of_nonneg_right hdiv hYdiv2
  have hstep5 : (0.00000001 * c) * (Y / L ^ 2) = 0.00000001 * (c * Y / L ^ 2) := by ring
  calc J * (Real.sqrt L * (Y / L ^ (B + 4)))
      ≤ (|K| + 1) * L ^ 2 * (Y / L ^ (B + 4)) := hstep1.trans hstep2
    _ = ((|K| + 1) / L ^ B) * (Y / L ^ 2) := hstep3
    _ ≤ (0.00000001 * c) * (Y / L ^ 2) := hstep4
    _ = 0.00000001 * (c * Y / L ^ 2) := hstep5

/-- Assembly of the block union from the sealed single-block Lemma 17 input. -/
private lemma lemma17_blocks_uniform_aux_x9m4
    (h17 : type_of% Decomp565c.lemma17_progression_input) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ (K : ℝ) (M : ℕ → ℝ → ℝ) (a : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → 1 ≤ M j N ∧ M j N ≤ (localization N ε) ^ (19 / 36 : ℝ)) →
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, |a j N m| ≤ 1) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ range ⌈K * log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e0, he0, hR⟩ := h17
  refine ⟨min e0 (5 / 12), lt_min he0 (by norm_num), ?_⟩
  intro ε B hε hεe hB K M a hM ha
  have hεle : ε ≤ 5 / 12 := (le_of_lt hεe).trans (min_le_right e0 (5 / 12))
  have hεlt : ε < e0 := lt_of_lt_of_le hεe (min_le_left e0 (5 / 12))
  let bad : ℕ → ℝ → Finset ℕ := fun j N =>
    (window N ε).filter (fun n => Real.sqrt (Real.log N) *
        (localization N ε / Real.log N ^ (B + 4)) <
      |progressionRemainder N (localization N ε) (M j N) n (a j N)|)
  let jstar : ℝ → ℕ := fun N =>
    if h : (Finset.range ⌈K * Real.log N⌉₊).Nonempty then
      Classical.choose (Finset.exists_max_image (Finset.range ⌈K * Real.log N⌉₊)
        (fun j => (bad j N).card) h)
    else 0
  let Mstar : ℝ → ℝ := fun N => M (jstar N) N
  let astar : ℝ → ℕ → ℝ := fun N m => a (jstar N) N m
  have hMstar : ∀ N : ℝ, 2 ≤ N →
      1 ≤ Mstar N ∧ Mstar N ≤ (localization N ε) ^ (19 / 36 : ℝ) := by
    intro N hN
    dsimp [Mstar]
    exact hM (jstar N) N hN
  have hastar : ∀ N : ℝ, ∀ m : ℕ, |astar N m| ≤ 1 := by
    intro N m
    dsimp [astar]
    exact ha (jstar N) N m
  obtain ⟨C', D, N', hDpos, hbound⟩ :=
    hR ε (B + 4) hε hεlt (by linarith) Mstar astar hMstar hastar
  set c : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (0 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2))
  have hcpos : 0 < c := tail_lower_pos_x9m4
  let Rth : ℝ := 100000000 * (|K| + 1) / c
  have hRth_pos : 0 < Rth := by
    dsimp [Rth]
    apply div_pos
    · apply mul_pos (by norm_num)
      linarith [abs_nonneg K]
    · exact hcpos
  obtain ⟨Nth, hNth2, hNth⟩ := threshold_le_x9m4 D B Rth hDpos.le hB hRth_pos
  refine ⟨(|K| + 1) * max C' 0, max N' Nth, ?_⟩
  intro N hN
  have hN' : N' ≤ N := (le_max_left _ _).trans hN
  have hNthN : Nth ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hNth2.trans hNthN
  have hN1 : 1 < N := by linarith
  have hNpos : 0 < N := by linarith
  obtain ⟨hlog1, hsqrtD, hlogR⟩ := hNth N hNthN
  have hLpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  have hYpos : 0 < localization N ε := by
    unfold localization
    exact Real.rpow_pos_of_pos hNpos _
  have hYgt1 : 1 < localization N ε := by
    unfold localization
    exact Real.one_lt_rpow hN1 (by linarith)
  have hY1 : 1 ≤ localization N ε := hYgt1.le
  have hlogYpos : 0 < Real.log (localization N ε) := Real.log_pos hYgt1
  have hlogY_le : Real.log (localization N ε) ≤ Real.log N := by
    unfold localization
    rw [Real.log_rpow hNpos]
    have hExp : 7 / 12 + ε ≤ 1 := by linarith
    nlinarith
  have hbound' : ∀ N : ℝ, N' ≤ N →
      (((window N ε).filter (fun n =>
        D * localization N ε / Real.log N ^ (B + 4) <
          |progressionRemainder N (localization N ε) (Mstar N) n (astar N)|)).card : ℝ) ≤
      C' * windowLength N ε / Real.log N ^ (B + 4) := by
    intro N hN
    exact hbound N hN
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
            D * localization N ε / Real.log N ^ (B + 4) <
              |progressionRemainder N (localization N ε) (Mstar N) n (astar N)|) := by
        intro n hn
        dsimp [bad] at hn
        rw [Finset.mem_filter] at hn
        obtain ⟨hnwin, hlt⟩ := hn
        have htolpos : 0 < localization N ε / Real.log N ^ (B + 4) :=
          div_pos hYpos (Real.rpow_pos_of_pos hLpos _)
        have hle : D * (localization N ε / Real.log N ^ (B + 4)) ≤
            Real.sqrt (Real.log N) * (localization N ε / Real.log N ^ (B + 4)) :=
          mul_le_mul_of_nonneg_right hsqrtD htolpos.le
        have hltD : D * (localization N ε / Real.log N ^ (B + 4)) <
            |progressionRemainder N (localization N ε) (M (jstar N) N) n (a (jstar N) N)| :=
          lt_of_le_of_lt hle hlt
        exact Finset.mem_filter.mpr ⟨hnwin, by
          simpa only [Mstar, astar, mul_div_assoc] using hltD⟩
      have hcard_le : ((bad (jstar N) N).card : ℝ) ≤
          (((window N ε).filter (fun n =>
            D * localization N ε / Real.log N ^ (B + 4) <
              |progressionRemainder N (localization N ε) (Mstar N) n (astar N)|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      exact hcard_le.trans (hbound' N hN')
    have hSsub : (window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|) ⊆
        (Finset.range ⌈K * Real.log N⌉₊).biUnion (fun j => bad j N) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnwin, hbadcond⟩ := hn
      by_contra hnot
      have hmem : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊, n ∉ bad j N := by
        intro j hj hnj
        exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, hnj⟩)
      have hpoint : ∀ j ∈ Finset.range ⌈K * Real.log N⌉₊,
          |progressionRemainder N (localization N ε) (M j N) n (a j N)| ≤
            Real.sqrt (Real.log N) * (localization N ε / Real.log N ^ (B + 4)) := by
        intro j hj
        have hnotbad := hmem j hj
        have hnotineq : ¬ (Real.sqrt (Real.log N) *
            (localization N ε / Real.log N ^ (B + 4)) <
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|) := by
          intro hlt
          exact hnotbad (Finset.mem_filter.mpr ⟨hnwin, hlt⟩)
        exact le_of_not_gt hnotineq
      have hsum_le : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)| ≤
          ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
            (Real.sqrt (Real.log N) * (localization N ε / Real.log N ^ (B + 4))) := by
        calc ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
              |progressionRemainder N (localization N ε) (M j N) n (a j N)|
            ≤ ∑ _j ∈ Finset.range ⌈K * Real.log N⌉₊,
                (Real.sqrt (Real.log N) * (localization N ε / Real.log N ^ (B + 4))) :=
              Finset.sum_le_sum hpoint
          _ = ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
                (Real.sqrt (Real.log N) * (localization N ε / Real.log N ^ (B + 4))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hJle := ceil_mul_le_x9m4 K N hlog1
      have hsum_small := outside_bad_sum_x9m4 B K c (Real.log N) (localization N ε)
        ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) hlog1 hYpos.le hcpos (Nat.cast_nonneg _) hJle hlogR
      have hsum_le_small : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)| ≤
          0.00000001 * (c * localization N ε / (Real.log N) ^ 2) := hsum_le.trans hsum_small
      have hscale_lb : c * localization N ε / (Real.log N) ^ 2 ≤
          scale N (localization N ε) n := by
        have hnEven : Even n := (Finset.mem_filter.mp hnwin).2
        simpa [c] using scale_ge_tail_x9m4 N ε n hnEven hN1 hε hεle
      have hscale_small : 0.00000001 * (c * localization N ε / (Real.log N) ^ 2) ≤
          0.00000001 * scale N (localization N ε) n :=
        mul_le_mul_of_nonneg_left hscale_lb (by norm_num)
      have hsum_final : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)| ≤
          0.00000001 * scale N (localization N ε) n :=
        hsum_le_small.trans hscale_small
      linarith
    have hSunion_card : (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card : ℝ) ≤
        ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ) := by
      have hcard_nat : ((window N ε).filter (fun n =>
          0.00000001 * scale N (localization N ε) n <
            ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
              |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card ≤
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, (bad j N).card :=
        (Finset.card_le_card hSsub).trans Finset.card_biUnion_le
      exact_mod_cast hcard_nat
    have hsum_bad : ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ) ≤
        ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
          (C' * windowLength N ε / Real.log N ^ (B + 4)) := by
      calc ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊, ((bad j N).card : ℝ)
          ≤ ∑ _j ∈ Finset.range ⌈K * Real.log N⌉₊,
              (C' * windowLength N ε / Real.log N ^ (B + 4)) :=
            Finset.sum_le_sum hbad_bound
        _ = ((⌈K * Real.log N⌉₊ : ℕ) : ℝ) *
              (C' * windowLength N ε / Real.log N ^ (B + 4)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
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
    have hwindow_pos : 0 < windowLength N ε := by
      unfold windowLength
      exact Real.rpow_pos_of_pos hNpos _
    have hLpow_pos : 0 < Real.log N ^ (B + 4) := Real.rpow_pos_of_pos hLpos _
    have hJle := ceil_mul_le_x9m4 K N hlog1
    have hCterm : C' * windowLength N ε / Real.log N ^ (B + 4) ≤
        max C' 0 * windowLength N ε / Real.log N ^ (B + 4) := by
      have hQeq : C' * windowLength N ε / Real.log N ^ (B + 4) =
          C' * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      have hQeq2 : max C' 0 * windowLength N ε / Real.log N ^ (B + 4) =
          max C' 0 * (windowLength N ε / Real.log N ^ (B + 4)) := by ring
      have hQpos : 0 < windowLength N ε / Real.log N ^ (B + 4) :=
        div_pos hwindow_pos hLpow_pos
      rw [hQeq, hQeq2]
      exact mul_le_mul_of_nonneg_right (le_max_left C' 0) hQpos.le
    have hCterm_nonneg : 0 ≤ C' * windowLength N ε / Real.log N ^ (B + 4) := by
      have hQpos : 0 < windowLength N ε / Real.log N ^ (B + 4) :=
        div_pos hwindow_pos hLpow_pos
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
      have hL2ge : Real.log N ≤ Real.log N ^ 2 := by nlinarith [sq_nonneg (Real.log N)]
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
          ∑ j ∈ Finset.range ⌈K * Real.log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn
      simp only [hJ0, Finset.range_zero, Finset.sum_empty, not_lt]
      exact mul_nonneg (by norm_num) (scale_nonneg n (by linarith) hY1)
    rw [hfilter_empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by linarith [abs_nonneg K]) (le_max_right C' 0))
        (Real.rpow_nonneg hNpos.le _)
    · exact (Real.rpow_pos_of_pos hLpos B).le

/-- LEAF: Jia page 253 Lemma 17 summed over at most K log N dyadic blocks with constants uniform in the block data, HARD.
Lemma 17 holds with implicit constants depending only on epsilon and B, so a union over
K log N blocks at exponent B plus one, together with C of n at least one for even n and
log Y at most log N, gives this exceptional estimate at threshold 0.00000001 times the scale.
The sealed Decomp565c.lemma17_progression_input lets its constants depend on M and the
weights, so it does not yield this union directly. -/
theorem lemma17_blocks_uniform :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ (K : ℝ) (M : ℕ → ℝ → ℝ) (a : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → 1 ≤ M j N ∧ M j N ≤ (localization N ε) ^ (19 / 36 : ℝ)) →
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, |a j N m| ≤ 1) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000001 * scale N (localization N ε) n <
          ∑ j ∈ range ⌈K * log N⌉₊,
            |progressionRemainder N (localization N ε) (M j N) n (a j N)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  exact lemma17_blocks_uniform_aux_x9m4 Decomp565c.lemma17_progression_input

/-- Jia page 283 display 58: exact type of Decomp578a.pair_sieve_transfer.
CONDITIONAL ON the two LEAFs pair_sieve_reduction and lemma17_blocks_uniform.
The supplied Lemma 17 hypothesis is carried but not used, see lemma17_blocks_uniform. -/
theorem pair_sieve_transfer_from_leaves (h17 : type_of% Decomp565c.lemma17_progression_input) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |pairMass false true N (localization N ε) n ((localization N ε) ^ delta ε) -
            singular n / log N * pairMass true true N (localization N ε) n ((localization N ε) ^ delta ε)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e₁, he₁, hred⟩ := pair_sieve_reduction
  obtain ⟨e₂, he₂, hblk⟩ := lemma17_blocks_uniform
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro ε B hε hεe hB
  obtain ⟨K, M, a, hM, ha, T, hT⟩ := hred ε hε (hεe.trans_le (min_le_left _ _))
  obtain ⟨C, N₀, hC⟩ := hblk ε B hε (hεe.trans_le (min_le_right _ _)) hB K M a hM ha
  refine ⟨C, max N₀ T, ?_⟩
  intro N hN
  refine (count_transfer _ _ _ _ (hT N ((le_max_right _ _).trans hN))).trans ?_
  exact hC N ((le_max_left _ _).trans hN)

#print axioms count_transfer
#print axioms pair_sieve_reduction
#print axioms lemma17_blocks_uniform
#print axioms pair_sieve_transfer_from_leaves
end
end LeanLab.Languasco2004.Feed578aPair
