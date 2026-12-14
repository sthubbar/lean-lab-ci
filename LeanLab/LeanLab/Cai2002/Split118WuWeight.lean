/-
Third level split of the two MEDIUM LEAFs of `Split118WuPartial.lean`, the log weight kernel and the integral kernel,
for the partial summation of J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, page 111, passage from display 1.5
to display 1.7. ROUTE BURST burst-20261210, session S2, target Cai2002, branch claude/Cai2002-S2-b1210, built on
claude/Cai2002-S4-01-p5.

This file closes the LOG WEIGHT kernel: `wuSumBound_logweight_of_triv` proves `leaf_split118_wu_theta_log_weight` from
`WuSumBound wuThetaH` and the trivial bound `wu_theta_trivial_sum`, and the trivial bound is proved from the classical estimate
`wu_sum_inv_totient` (the sum of 1 / phi(q) over q at most Q is O(log Q)), also proved here, so no LEAF is left.
Also here, PROVED and reused by the integral kernel file: the squared weight expansion lemmas and the choice lemma
`wu_sum_integral_le_of_choice` that replaces a supremum over t by an admissible choice of h at each q.

* PROVED `wu_geom_sq_trunc`, `wu_geom_sq_tail_le`, `wu_weight_expand_abs`, `wu_weight_expand_sq_abs`: the exact
  truncated expansions of 1 / (L + c) and 1 / (L + c)^2 in powers of c / L, as absolute value bounds on weighted sums.
* PROVED `wu_sum_integral_le_of_choice`: the sum over q of the t integrals is at most M R when every choice t_q in
  [0, H q] makes the sum of the integrands at most R.
* PROVED `wu_theta_trivial_sum`: the sum over q and l of |theta H| is at most K x^theta log^3 x, by counting the pairs
  (l, p) with l p in the window in a residue class mod q, each integer having at most log R / log 2 prime factors.
* PROVED `wu_sum_inv_totient`: the classical sum of 1 / phi(q) over q at most Q, via q / phi(q) = sum of mu(d)^2 / phi(d).
* PROVED `wuSumBound_logweight_of_triv` and `wu_log_weight_of_split`, the exact statement of
  `leaf_split118_wu_theta_log_weight`, with no LEAF left.

Definitions added, for the reviewer: `wuTotG`, `wuTotH` (arithmetic functions of the proof of the 1 / phi(q) sum), `wuB`, `lwGk`. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPartial

open Filter Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

/-- Truncated geometric expansion of `1 / (L + c)^2` with explicit remainder. -/
theorem wu_geom_sq_trunc (L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) (m : ℕ) :
    1 / (L + c) ^ 2 = (∑ k ∈ range m, ((k : ℝ) + 1) * (-c) ^ k / L ^ (k + 2)) +
      (-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2) := by
  induction m with
  | zero =>
    simp
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have key : (-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2) =
        ((m : ℝ) + 1) * (-c) ^ m / L ^ (m + 2) +
        (-c) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) + 1) * L + ((m + 1 : ℕ) : ℝ) * c) /
          (L ^ (m + 1 + 1) * (L + c) ^ 2) := by
      push_cast
      field_simp
      ring
    linarith

/-- Bound on the remainder of the truncated expansion of `1 / (L + c)^2`. -/
theorem wu_geom_sq_tail_le (L c : ℝ) (hL : 0 < L) (hc : |c| < L) (m : ℕ) :
    |(-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2)| ≤
      2 * ((m : ℝ) + 1) * (|c| / L) ^ m / (L - |c|) ^ 2 := by
  have hpos : 0 < L - |c| := by linarith
  have hLc : 0 < L + c := by have := neg_abs_le c; linarith
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN : |((m : ℝ) + 1) * L + m * c| ≤ 2 * ((m : ℝ) + 1) * L := by
    rw [abs_le]
    have h2 := neg_abs_le c
    have h3 := le_abs_self c
    constructor <;> nlinarith [mul_nonneg hm hc0, mul_nonneg hm hL.le]
  have hsq : (L - |c|) ^ 2 ≤ (L + c) ^ 2 := by
    have := neg_abs_le c
    nlinarith
  have hden : 0 < L ^ (m + 1) * (L + c) ^ 2 := by positivity
  have hden2 : 0 < L ^ (m + 1) * (L - |c|) ^ 2 := by positivity
  calc |(-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2)|
      = |c| ^ m * |((m : ℝ) + 1) * L + m * c| / (L ^ (m + 1) * (L + c) ^ 2) := by
        rw [abs_div, abs_of_pos hden, abs_mul, abs_pow, abs_neg]
    _ ≤ |c| ^ m * (2 * ((m : ℝ) + 1) * L) / (L ^ (m + 1) * (L - |c|) ^ 2) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN (by positivity)) hden2
          (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = 2 * ((m : ℝ) + 1) * (|c| / L) ^ m / (L - |c|) ^ 2 := by
        rw [div_pow]
        field_simp
        ring

/-- Expansion of a weighted sum with kernel `1 / (L l + c)` into `m` main terms plus a tail. -/
theorem wu_weight_expand_abs (S : Finset ℕ) (g F L : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (hL : ∀ l ∈ S, 0 < L l) (hc : ∀ l ∈ S, |c| < L l) :
    |∑ l ∈ S, g l * (F l / (L l + c))| ≤
      ∑ k ∈ range m, |c| ^ k * |∑ l ∈ S, (g l / L l ^ (k + 1)) * F l| +
        ∑ l ∈ S, |g l| * |F l| * ((|c| / L l) ^ m / (L l - |c|)) := by
  have hterm : ∀ l ∈ S, g l * (F l / (L l + c)) =
      (∑ k ∈ range m, (-c) ^ k * ((g l / L l ^ (k + 1)) * F l)) +
        g l * F l * ((-c) ^ m / (L l ^ m * (L l + c))) := by
    intro l hl
    have h0 : L l ≠ 0 := (hL l hl).ne'
    have h1 : L l + c ≠ 0 := by
      have := neg_abs_le c
      have := hc l hl
      have := hL l hl
      linarith
    have := wu_geom_inv_trunc (L l) c h0 h1 m
    calc g l * (F l / (L l + c)) = g l * F l * (1 / (L l + c)) := by ring
      _ = _ := by
        rw [this, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [← Finset.mul_sum, abs_mul, abs_pow, abs_neg]
  · refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (wu_geom_tail_le (L l) c (hL l hl) (hc l hl) m)
      (by positivity)

/-- Expansion of a weighted sum with kernel `1 / (L l + c)^2` into `m` main terms plus a tail. -/
theorem wu_weight_expand_sq_abs (S : Finset ℕ) (g F L : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (hL : ∀ l ∈ S, 0 < L l) (hc : ∀ l ∈ S, |c| < L l) :
    |∑ l ∈ S, g l * (F l / (L l + c) ^ 2)| ≤
      ∑ k ∈ range m, ((k : ℝ) + 1) * |c| ^ k * |∑ l ∈ S, (g l / L l ^ (k + 2)) * F l| +
        ∑ l ∈ S, |g l| * |F l| * (2 * ((m : ℝ) + 1) * (|c| / L l) ^ m / (L l - |c|) ^ 2) := by
  have hterm : ∀ l ∈ S, g l * (F l / (L l + c) ^ 2) =
      (∑ k ∈ range m, ((k : ℝ) + 1) * (-c) ^ k * ((g l / L l ^ (k + 2)) * F l)) +
        g l * F l * ((-c) ^ m * (((m : ℝ) + 1) * L l + m * c) /
          (L l ^ (m + 1) * (L l + c) ^ 2)) := by
    intro l hl
    have h0 : L l ≠ 0 := (hL l hl).ne'
    have h1 : L l + c ≠ 0 := by
      have := neg_abs_le c
      have := hc l hl
      have := hL l hl
      linarith
    have := wu_geom_sq_trunc (L l) c h0 h1 m
    calc g l * (F l / (L l + c) ^ 2) = g l * F l * (1 / (L l + c) ^ 2) := by ring
      _ = _ := by
        rw [this, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [← Finset.mul_sum, abs_mul, abs_mul, abs_pow, abs_neg]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  · refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (wu_geom_sq_tail_le (L l) c (hL l hl) (hc l hl) m)
      (by positivity)

theorem wu_sum_integral_le_of_choice (Q : Finset ℕ) (f : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (R M : ℝ)
    (hM : 0 ≤ M) (hH : ∀ q ∈ Q, 0 ≤ H q ∧ H q ≤ M)
    (hf0 : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) (H q), 0 ≤ f q t)
    (hint : ∀ q ∈ Q, IntervalIntegrable (f q) volume 0 (H q))
    (hR : ∀ t : ℕ → ℝ, (∀ q ∈ Q, t q ∈ Set.Icc (0 : ℝ) (H q)) → ∑ q ∈ Q, f q (t q) ≤ R) :
    ∑ q ∈ Q, ∫ s in (0 : ℝ)..H q, f q s ≤ M * R := by
  classical
  have h0mem : ∀ q ∈ Q, (0:ℝ) ∈ Set.Icc (0:ℝ) (H q) := fun q hq => ⟨le_rfl, (hH q hq).1⟩
  have hbdd1 : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0:ℝ) (H q), f q t ≤ R := by
    intro q hq t ht
    have hmem : ∀ q' ∈ Q, Function.update (fun _ => (0:ℝ)) q t q' ∈ Set.Icc (0:ℝ) (H q') := by
      intro q' hq'
      by_cases h : q' = q
      · subst h; simpa using ht
      · rw [Function.update_of_ne h]; exact h0mem q' hq'
    have h1 := hR _ hmem
    have h2 : f q (Function.update (fun _ => (0:ℝ)) q t q) ≤
        ∑ q' ∈ Q, f q' (Function.update (fun _ => (0:ℝ)) q t q') :=
      Finset.single_le_sum (f := fun q' => f q' (Function.update (fun _ => (0:ℝ)) q t q'))
        (fun q' hq' => hf0 q' hq' _ (hmem q' hq')) hq
    simpa using h2.trans h1
  set s : ℕ → ℝ := fun q => sSup (f q '' Set.Icc (0:ℝ) (H q)) with hs
  have hbdd : ∀ q ∈ Q, BddAbove (f q '' Set.Icc (0:ℝ) (H q)) := by
    intro q hq
    refine ⟨R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hbdd1 q hq t ht
  have hle_s : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0:ℝ) (H q), f q t ≤ s q := by
    intro q hq t ht
    exact le_csSup (hbdd q hq) ⟨t, ht, rfl⟩
  have hs0 : ∀ q ∈ Q, 0 ≤ s q := by
    intro q hq
    exact (hf0 q hq 0 (h0mem q hq)).trans (hle_s q hq 0 (h0mem q hq))
  have hsumS : ∑ q ∈ Q, s q ≤ R := by
    refine le_of_forall_pos_le_add ?_
    intro η hη
    have hc : (0:ℝ) < (Q.card : ℝ) + 1 := by positivity
    have hδ : 0 < η / ((Q.card : ℝ) + 1) := div_pos hη hc
    have hex : ∀ q, ∃ t : ℝ, q ∈ Q → t ∈ Set.Icc (0:ℝ) (H q) ∧
        s q - η / ((Q.card : ℝ) + 1) < f q t := by
      intro q
      by_cases hq : q ∈ Q
      · have hne : (f q '' Set.Icc (0:ℝ) (H q)).Nonempty := ⟨f q 0, 0, h0mem q hq, rfl⟩
        obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
          (show s q - η / ((Q.card : ℝ) + 1) < sSup (f q '' Set.Icc (0:ℝ) (H q)) by
            have : s q = sSup (f q '' Set.Icc (0:ℝ) (H q)) := rfl
            linarith)
        exact ⟨t, fun _ => ⟨ht, hlt⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose t ht using hex
    have h1 := hR t (fun q hq => (ht q hq).1)
    have h2 : ∑ q ∈ Q, (s q - η / ((Q.card : ℝ) + 1)) ≤ ∑ q ∈ Q, f q (t q) :=
      Finset.sum_le_sum (fun q hq => ((ht q hq).2).le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (Q.card : ℝ) * (η / ((Q.card : ℝ) + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ hc]
      nlinarith
    linarith
  calc ∑ q ∈ Q, ∫ s in (0 : ℝ)..H q, f q s
      ≤ ∑ q ∈ Q, M * s q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hHq := hH q hq
        have hI : ∫ x in (0 : ℝ)..H q, f q x ≤ ∫ x in (0 : ℝ)..H q, s q :=
          intervalIntegral.integral_mono_on hHq.1 (hint q hq) intervalIntegrable_const
            (fun x hx => hle_s q hq x hx)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
        exact hI.trans (mul_le_mul_of_nonneg_right hHq.2 (hs0 q hq))
    _ = M * ∑ q ∈ Q, s q := by rw [Finset.mul_sum]
    _ ≤ M * R := mul_le_mul_of_nonneg_left hsumS hM

section WuTotient

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The weight `μ(n)^2 / φ(n)` as an arithmetic function. -/
def wuTotG : ArithmeticFunction ℝ :=
  ⟨fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ), by simp⟩

theorem wuTotG_apply (n : ℕ) : wuTotG n = ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := rfl

theorem wuTotG_mult : wuTotG.IsMultiplicative := by
  refine ⟨by simp [wuTotG_apply], ?_⟩
  intro m n h
  rw [wuTotG_apply, wuTotG_apply, wuTotG_apply, isMultiplicative_moebius.map_mul_of_coprime h,
    Nat.totient_mul h]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

/-- The arithmetic function `n / φ(n)`. -/
def wuTotH : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩

theorem wuTotH_apply (n : ℕ) : wuTotH n = (n : ℝ) / (n.totient : ℝ) := rfl

theorem wuTotH_mult : wuTotH.IsMultiplicative := by
  refine ⟨by simp [wuTotH_apply], ?_⟩
  intro m n h
  rw [wuTotH_apply, wuTotH_apply, wuTotH_apply, Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]

theorem wuTotG_prime_pow (p k : ℕ) (hp : p.Prime) :
    ∑ x ∈ range (k + 2), wuTotG (p ^ x) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
  induction k with
  | zero =>
    simp only [zero_add, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]
    rw [wuTotG_apply, wuTotG_apply, Nat.totient_prime hp, moebius_apply_prime hp]
    simp only [moebius_apply_one, Nat.totient_one]
    push_cast [Nat.cast_sub hp.one_le]
    field_simp
    ring
  | succ k ih =>
    rw [sum_range_succ, ih, wuTotG_apply, moebius_apply_prime_pow hp (by omega)]
    simp

/-- The identity `n / φ(n) = ∑_{d ∣ n} μ(d)^2 / φ(d)`. -/
theorem wu_totient_ratio (n : ℕ) :
    (n : ℝ) / (n.totient : ℝ) = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (d.totient : ℝ) := by
  have key : wuTotH = (ζ : ArithmeticFunction ℝ) * wuTotG := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ wuTotH_mult _
      (isMultiplicative_zeta.natCast.mul wuTotG_mult)]
    intro p i hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    rcases i with _ | k
    · simp [wuTotG_mult.map_one, wuTotH_mult.map_one]
    · rw [wuTotG_prime_pow p k hp, wuTotH_apply, Nat.totient_prime_pow_succ hp]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      push_cast [Nat.cast_sub hp.one_le]
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
  have := congrArg (fun f => f n) key
  simp only [coe_zeta_mul_apply, wuTotH_apply, wuTotG_apply] at this
  exact this

/-- Swapping a divisor sum: a weighted sum over `q ≤ Q` of `q⁻ᵏ ∑_{e ∣ q} g e` is at most the
product of the two one-variable sums. -/
theorem wu_swap (k : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ k) * ∑ e ∈ q.divisors, g e ≤
      (∑ e ∈ Icc 1 Q, g e / (e : ℝ) ^ k) * ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ k := by
  calc ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ k) * ∑ e ∈ q.divisors, g e
      = ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors, g e / (q : ℝ) ^ k := by
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        ring
    _ = ∑ x ∈ (Icc 1 Q).sigma (fun q => q.divisors), g x.2 / (x.1 : ℝ) ^ k :=
        (sum_sigma' (Icc 1 Q) (fun q => q.divisors) (fun q e => g e / (q : ℝ) ^ k))
    _ ≤ ∑ x ∈ (Icc 1 Q ×ˢ Icc 1 Q).image
          (fun y : ℕ × ℕ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ)), g x.2 / (x.1 : ℝ) ^ k := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => ?_)
        · rintro ⟨q, e⟩ hx
          rw [mem_sigma, mem_Icc, Nat.mem_divisors] at hx
          dsimp only at hx
          obtain ⟨⟨hq1, hqQ⟩, hd, hq0⟩ := hx
          have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd (by omega)
          have heq : e ≤ q := Nat.le_of_dvd (by omega) hd
          have hr0 : 0 < q / e := Nat.div_pos heq he0
          have hrq : q / e ≤ q := Nat.div_le_self q e
          rw [mem_image]
          refine ⟨(e, q / e), ?_, ?_⟩
          · rw [mem_product, mem_Icc, mem_Icc]
            refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          · simp [Nat.mul_div_cancel' hd]
        · exact div_nonneg (hg _) (by positivity)
    _ = ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y.1 / ((y.1 : ℝ) * y.2) ^ k := by
        rw [sum_image]
        · refine sum_congr rfl fun y _ => ?_
          push_cast
          rfl
        · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
          simp only [mem_coe, mem_product, mem_Icc] at ha hc
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          obtain ⟨h1, h2⟩ := h
          subst h2
          have : b = d := Nat.eq_of_mul_eq_mul_left (by omega) h1
          subst this
          rfl
    _ = (∑ e ∈ Icc 1 Q, g e / (e : ℝ) ^ k) * ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ k := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun e _ => sum_congr rfl fun r _ => ?_
        rw [mul_pow]
        field_simp

/-- The weight function `μ(n)^2 / φ(n)` is nonnegative. -/
theorem wu_g_nonneg (n : ℕ) : 0 ≤ ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := by positivity

/-- The weight function `μ(n)^2 / φ(n)` is at most `1`. -/
theorem wu_g_le_one (n : ℕ) : ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    have h2 : ((μ n : ℤ) : ℝ) ^ 2 ≤ 1 := by
      have := abs_moebius_le_one (n := n)
      have h3 : |((μ n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg ((μ n : ℤ) : ℝ), sq_abs ((μ n : ℤ) : ℝ)]
    rw [div_le_one (by linarith)]
    linarith

/-- The harmonic sum is at most `1 + log Q`. -/
theorem wu_harmonic_le (Q : ℕ) : ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 1 ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  simpa using h

/-- The sum of inverse squares is at most `2`. -/
theorem wu_sq_le (Q : ℕ) : ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := Q) one_ne_zero hQ
    have hs : Icc 1 Q = insert 1 (Ioc 1 Q) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hs, sum_insert (by simp)]
    have : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := by positivity
    simp only [one_div] at h ⊢
    norm_num at h ⊢
    linarith

/-- The sum of `μ(e)^2 / (e φ(e))` over `e ≤ Q` is at most `4`. -/
theorem wu_inv_sum_bound (Q : ℕ) :
    ∑ e ∈ Icc 1 Q, ((μ e : ℤ) : ℝ) ^ 2 / (e.totient : ℝ) / (e : ℝ) ^ 1 ≤ 4 := by
  set gg : ℕ → ℝ := fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) with hgg
  have hg0 : ∀ n, 0 ≤ gg n := wu_g_nonneg
  have hg1 : ∀ n, gg n ≤ 1 := wu_g_le_one
  have step1 : ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 1 ≤
      ∑ e ∈ Icc 1 Q, (1 / (e : ℝ) ^ 2) * ∑ d ∈ e.divisors, gg d := by
    refine sum_le_sum fun e he => ?_
    rw [mem_Icc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he.1
    have ht : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he.1
    have hr := wu_totient_ratio e
    have : ∑ d ∈ e.divisors, gg d = (e : ℝ) / e.totient := hr.symm
    rw [this]
    have hge : gg e ≤ 1 / (e.totient : ℝ) := by
      rw [hgg]
      simp only
      rw [div_le_div_iff_of_pos_right ht]
      have := wu_g_le_one e
      have h3 : ((μ e : ℤ) : ℝ) ^ 2 ≤ 1 := by
        rcases Nat.eq_zero_or_pos e with h | h
        · omega
        · have := abs_moebius_le_one (n := e)
          have h3 : |((μ e : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
          nlinarith [abs_nonneg ((μ e : ℤ) : ℝ), sq_abs ((μ e : ℤ) : ℝ)]
      exact h3
    calc gg e / (e : ℝ) ^ 1 ≤ (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1 := by gcongr
      _ = (1 / (e : ℝ) ^ 2) * ((e : ℝ) / e.totient) := by
        field_simp
  have step2 := wu_swap 2 gg hg0 Q
  have step3 : ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 ≤ 2 := by
    calc ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 ≤ ∑ e ∈ Icc 1 Q, 1 / (e : ℝ) ^ 2 := by
          refine sum_le_sum fun e _ => ?_
          gcongr
          exact hg1 e
      _ ≤ 2 := wu_sq_le Q
  have step4 := wu_sq_le Q
  have hS0 : 0 ≤ ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 := sum_nonneg fun e _ => by
    have := hg0 e; positivity
  calc ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 1 ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ 2 * 2 := mul_le_mul step3 step4 (sum_nonneg fun r _ => by positivity) (by norm_num)
    _ = 4 := by norm_num

theorem wu_sum_inv_totient :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, ∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ) ≤ C * (1 + Real.log Q) := by
  refine ⟨4, by norm_num, fun Q => ?_⟩
  set gg : ℕ → ℝ := fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) with hgg
  have hg0 : ∀ n, 0 ≤ gg n := wu_g_nonneg
  have h1 : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) =
      ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 1) * ∑ e ∈ q.divisors, gg e := by
    refine sum_congr rfl fun q hq => ?_
    rw [mem_Icc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
    have : ∑ d ∈ q.divisors, gg d = (q : ℝ) / q.totient := (wu_totient_ratio q).symm
    rw [this]
    field_simp
  rw [h1]
  have h2 := wu_swap 1 gg hg0 Q
  have h3 := wu_inv_sum_bound Q
  have h4 := wu_harmonic_le Q
  have h5 : 0 ≤ ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 1 := sum_nonneg fun r _ => by positivity
  refine h2.trans ?_
  exact mul_le_mul h3 h4 h5 (by norm_num)

end WuTotient

/-- Harmonic sum over `Icc 1 N`. -/
theorem wu_harm_Icc (N : ℕ) : ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [← e]; exact h

/-- `log x ≥ 1` for `x ≥ 3`. -/
theorem wu_one_le_log (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `1 + log N ≤ 2 log x` when `N ≤ x`, `x ≥ 3`. -/
theorem wu_one_add_log_le (x : ℝ) (hx : 3 ≤ x) (N : ℕ) (hN : (N : ℝ) ≤ x) :
    1 + Real.log N ≤ 2 * Real.log x := by
  have h1 := wu_one_le_log x hx
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp; linarith
  · have : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast hpos) hN
    linarith

/-- The set of primes `n` with `z < l n ≤ z + h` and `l n ≡ a [MOD q]`. -/
def wuB (z h : ℝ) (q a l : ℕ) : Finset ℕ :=
  (range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧
    ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q])

/-- The window difference of the weighted sum is nonnegative and bounded by `log R` times the
number of primes in `wuB`. -/
theorem wu_diff_le (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a l : ℕ) (hl : 1 ≤ l) :
    0 ≤ wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l ∧
    wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l ≤
    Real.log R * ((wuB z h q a l).card : ℝ) := by
  unfold wuWSum
  set w : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0 with hw
  set A' := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hA'
  set A := (range (⌊z⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) with hA
  have hsub : A ⊆ A' := by
    intro n hn
    rw [hA, Finset.mem_filter, Finset.mem_range] at hn
    rw [hA', Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
    have := Nat.floor_le_floor (show z ≤ z + h by linarith)
    omega
  have hs := Finset.sum_sdiff hsub (f := w)
  have hwnn : ∀ n, 0 ≤ w n := by
    intro n; simp only [hw]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_refl _
  have hD : ∑ n ∈ A', w n - ∑ n ∈ A, w n = ∑ n ∈ A' \ A, w n := by linarith
  rw [hD]
  refine ⟨Finset.sum_nonneg (fun n _ => hwnn n), ?_⟩
  have hBsub : (A' \ A).filter Nat.Prime ⊆ wuB z h q a l := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_sdiff] at hn
    obtain ⟨⟨hn1, hn2⟩, hp⟩ := hn
    rw [hA', Finset.mem_filter] at hn1
    unfold wuB
    rw [Finset.mem_filter]
    refine ⟨hn1.1, hp, ?_, hn1.2.1, hn1.2.2⟩
    by_contra hcon
    push_neg at hcon
    apply hn2
    rw [hA, Finset.mem_filter, Finset.mem_range]
    have hnl : n ≤ l * n := Nat.le_mul_of_pos_left n hl
    have hnz : (n : ℝ) ≤ z := le_trans (by exact_mod_cast hnl) hcon
    refine ⟨?_, hcon, hn1.2.2⟩
    have := Nat.le_floor hnz
    omega
  calc ∑ n ∈ A' \ A, w n = ∑ n ∈ (A' \ A).filter Nat.Prime, w n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hp : n.Prime
        · simp [hp, hw]
        · simp [hp, hw]
    _ ≤ ∑ n ∈ (A' \ A).filter Nat.Prime, Real.log R := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_filter, Finset.mem_sdiff] at hn
        obtain ⟨⟨hn1, _⟩, hp⟩ := hn
        rw [hA', Finset.mem_filter, Finset.mem_range] at hn1
        have h1 : n ≤ ⌊z + h⌋₊ := by omega
        have h2 : (n : ℝ) ≤ z + h := le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
        simp only [hw, if_pos hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by linarith)
    _ = Real.log R * (((A' \ A).filter Nat.Prime).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Real.log R * ((wuB z h q a l).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hR1)
        exact_mod_cast Finset.card_le_card hBsub

/-- Number of integers in `(u, v]` in a residue class mod `q`. -/
theorem wu_card_mod (q a : ℕ) (hq : 0 < q) (u v : ℕ) (huv : u ≤ v) :
    (((Ioc u v).filter (fun m => m ≡ a [MOD q])).card : ℝ) ≤ ((v : ℝ) - u) / q + 2 := by
  have hcard : ((Ioc u v).filter (fun m => m ≡ a [MOD q])).card ≤ (Icc (u / q) (v / q)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / q)
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hm
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hm.1.1.le, Nat.div_le_div_right hm.1.2⟩
    · intro m hm m' hm' hmm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hm hm'
      have h1 : m % q = a % q := hm.2
      have h2 : m' % q = a % q := hm'.2
      have e1 := Nat.div_add_mod m q
      have e2 := Nat.div_add_mod m' q
      simp only at hmm
      rw [hmm] at e1
      omega
  rw [Nat.card_Icc] at hcard
  have hle : u / q ≤ v / q := Nat.div_le_div_right huv
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((v / q : ℕ) : ℝ) ≤ (v : ℝ) / q := Nat.cast_div_le
  have h2 : (u : ℝ) < q * (((u / q : ℕ) : ℝ) + 1) := by
    have := Nat.lt_mul_div_succ u hq
    exact_mod_cast this
  have h3 : (u : ℝ) / q < ((u / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq']; linarith
  have hc : (((Ioc u v).filter (fun m => m ≡ a [MOD q])).card : ℝ) ≤
      ((v / q + 1 - u / q : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub (by omega)] at hc
  push_cast at hc
  have : ((v : ℝ) - u) / q = (v : ℝ) / q - (u : ℝ) / q := by ring
  linarith

/-- A positive integer `m ≤ R` has at most `log R / log 2` distinct prime factors. -/
theorem wu_omega_le (m : ℕ) (R : ℝ) (hm : 0 < m) (hmR : (m : ℝ) ≤ R) :
    (m.primeFactors.card : ℝ) ≤ Real.log R / Real.log 2 := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h3 : (2 : ℝ) ^ m.primeFactors.card ≤ R :=
    le_trans (by exact_mod_cast le_trans h1 h2) hmR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at this
  linarith

/-- Counting pairs `(l, n)` with `l n` in a short window and fixed residue class. -/
theorem wu_B_count (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    ((∑ l ∈ S, (wuB z h q a l).card : ℕ) : ℝ) ≤ (Real.log R / Real.log 2) * (h / q + 3) := by
  set T := S.sigma (fun l => wuB z h q a l) with hT
  have hTcard : T.card = ∑ l ∈ S, (wuB z h q a l).card := Finset.card_sigma _ _
  rw [← hTcard]
  set M := (Ioc ⌊z⌋₊ ⌊z + h⌋₊).filter (fun m => m ≡ a [MOD q]) with hM
  set f : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 * p.2 with hf
  have hmem : ∀ p ∈ T, p.2.Prime ∧ z < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ z + h ∧
      p.1 * p.2 ≡ a [MOD q] := by
    intro p hp
    rw [hT, Finset.mem_sigma] at hp
    have := hp.2
    unfold wuB at this
    rw [Finset.mem_filter] at this
    exact this.2
  have himg : T.image f ⊆ M := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    obtain ⟨_, h1, h2, h3⟩ := hmem p hp
    rw [hM, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor h2⟩, h3⟩
    exact (Nat.floor_lt hz).2 h1
  have hfib : ∀ m ∈ T.image f, (T.filter (fun p => f p = m)).card ≤
      ⌊Real.log R / Real.log 2⌋₊ := by
    intro m hm
    have hmM := himg hm
    rw [hM, Finset.mem_filter, Finset.mem_Ioc] at hmM
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmM.1.1
    have hmR : (m : ℝ) ≤ R := by
      rw [Finset.mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      obtain ⟨_, _, h2, _⟩ := hmem p hp
      exact le_trans h2 hR
    apply Nat.le_floor
    refine le_trans ?_ (wu_omega_le m R hm0 hmR)
    have : (T.filter (fun p => f p = m)).card ≤ m.primeFactors.card := by
      apply Finset.card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
        obtain ⟨hpT, hpm⟩ := hp
        have hp2 := (hmem p hpT).1
        simp only [Finset.mem_coe]
        rw [Nat.mem_primeFactors]
        refine ⟨hp2, ?_, hm0.ne'⟩
        rw [← hpm]
        exact Dvd.intro_left _ rfl
      · intro p hp p' hp' hpp
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hp'
        have hp2 := (hmem p hp.1).1
        have e : p.1 * p.2 = p'.1 * p'.2 := hp.2.trans hp'.2.symm
        simp only at hpp
        rw [hpp] at e
        have : p.1 = p'.1 := Nat.eq_of_mul_eq_mul_right (hmem p' hp'.1).1.pos e
        rcases p with ⟨l, n⟩; rcases p' with ⟨l', n'⟩
        simp only at this hpp
        subst this; subst hpp; rfl
    exact_mod_cast this
  have h1 := Finset.card_le_mul_card_image T ⌊Real.log R / Real.log 2⌋₊ hfib
  have h2 : (T.image f).card ≤ M.card := Finset.card_le_card himg
  have h3 := wu_card_mod q a hq ⌊z⌋₊ ⌊z + h⌋₊ (Nat.floor_le_floor (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl : (⌊Real.log R / Real.log 2⌋₊ : ℝ) ≤ Real.log R / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hR1) hlog2.le)
  have h4 : ((⌊z + h⌋₊ : ℕ) : ℝ) - ⌊z⌋₊ ≤ h + 1 := by
    have := Nat.floor_le (show 0 ≤ z + h by linarith)
    have := Nat.lt_floor_add_one z
    linarith
  have h5 : (((⌊z + h⌋₊ : ℕ) : ℝ) - ⌊z⌋₊) / q ≤ (h + 1) / q :=
    div_le_div_of_nonneg_right h4 hq'.le
  have h6 : (h + 1) / q ≤ h / q + 1 := by
    rw [add_div]; have : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hq']; exact_mod_cast hq
    linarith
  have hMnn : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
  have hMle : (M.card : ℝ) ≤ h / q + 3 := by linarith
  have h7 : (T.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) * (T.image f).card := by exact_mod_cast h1
  calc (T.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) * (T.image f).card := h7
    _ ≤ (Real.log R / Real.log 2) * (h / q + 3) := by
      apply mul_le_mul hfl
      · exact le_trans (by exact_mod_cast h2) hMle
      · positivity
      · exact div_nonneg (Real.log_nonneg hR1) hlog2.le

/-- Per-modulus bound: the sum over `l` of `|θH|` is controlled by the window count plus the
main term. -/
theorem wu_theta_q_sum (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a : ℕ) (hq : 0 < q) (S : Finset ℕ) (hS : ∀ l ∈ S, 1 ≤ l) :
    ∑ l ∈ S, |wuThetaH z h q a l| ≤
      Real.log R * ((Real.log R / Real.log 2) * (h / q + 3)) +
        ∑ l ∈ S, (h / l) / (q.totient : ℝ) := by
  have hB := wu_B_count z h R hz hh hR hR1 q a hq S
  calc ∑ l ∈ S, |wuThetaH z h q a l|
      ≤ ∑ l ∈ S, (Real.log R * ((wuB z h q a l).card : ℝ) + (h / l) / (q.totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨h0, h1⟩ := wu_diff_le z h R hz hh hR hR1 q a l (hS l hl)
        have hm : 0 ≤ (h / l) / (q.totient : ℝ) := by positivity
        unfold wuThetaH
        rw [abs_le]; constructor <;> linarith
    _ = Real.log R * ((∑ l ∈ S, (wuB z h q a l).card : ℕ) : ℝ) +
          ∑ l ∈ S, (h / l) / (q.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hB (Real.log_nonneg hR1)
        linarith

theorem wu_theta_trivial_sum :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 →
      ∃ K x0 : ℝ, 0 < K ∧ ∀ x : ℝ, x0 ≤ x → ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ),
        (∀ q, (a q).Coprime q) → (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2)⌋₊,
          ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            |wuThetaH (z q) (h q) q (a q) l| ≤ K * x ^ θ * Real.log x ^ 3 := by
  intro θ ε hε hθ1 hθ2
  obtain ⟨C, hC, hCb⟩ := wu_sum_inv_totient
  refine ⟨40 + 4 * C, 3, by positivity, ?_⟩
  intro x hx a h z ha hh hz
  have hx0 : 0 < x := by linarith
  have hL1 := wu_one_le_log x hx
  set L := Real.log x with hL
  set Q := ⌊x ^ (θ - 1 / 2)⌋₊ with hQ
  set N := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hN
  have hθ0 : 0 < θ := by linarith
  have hxθ : 0 < x ^ θ := by positivity
  have hxθx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
      _ = x := Real.rpow_one x
  have hQθ : (Q : ℝ) ≤ x ^ θ :=
    le_trans (Nat.floor_le (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQx : (Q : ℝ) ≤ x := le_trans hQθ hxθx
  have hNx : (N : ℝ) ≤ x := by
    refine le_trans (Nat.floor_le (by positivity)) ?_
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hlogR : Real.log (2 * x) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogR0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hratio : Real.log (2 * x) / Real.log 2 ≤ 4 * L := by
    rw [div_le_iff₀ hlog2]; nlinarith
  have hH : ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) ≤ 2 * L :=
    le_trans (wu_harm_Icc N) (wu_one_add_log_le x hx N hNx)
  have hS1 : ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 2 * L :=
    le_trans (wu_harm_Icc Q) (wu_one_add_log_le x hx Q hQx)
  have hS2 : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ C * (2 * L) :=
    le_trans (hCb Q) (mul_le_mul_of_nonneg_left (wu_one_add_log_le x hx Q hQx) hC.le)
  have hHnn : 0 ≤ ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) := Finset.sum_nonneg (fun l _ => by positivity)
  have hper : ∀ q ∈ Icc 1 Q,
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (h q) q (a q) l| ≤
        8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq0 : 0 < q := hq.1
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hphi : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
    have hzq := hz q
    have hhq := hh q
    have hR : z q + h q ≤ 2 * x := by linarith [hzq.2, hhq.2]
    have key := wu_theta_q_sum (z q) (h q) (2 * x) (by linarith [hzq.1]) hhq.1 hR (by linarith) q
      (a q) hq0 ((Icc 1 N).filter (fun l => l.Coprime q))
      (fun l hl => (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1)
    have hhq' : h q / q ≤ x ^ θ * (1 / (q : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hhq.2 hqr.le
    have hA : Real.log (2 * x) * (Real.log (2 * x) / Real.log 2 * (h q / q + 3)) ≤
        8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) := by
      have h1 : Real.log (2 * x) * (Real.log (2 * x) / Real.log 2) ≤ 2 * L * (4 * L) :=
        mul_le_mul hlogR hratio (div_nonneg hlogR0 hlog2.le) (by linarith)
      have h2 : h q / q + 3 ≤ x ^ θ * (1 / (q : ℝ)) + 3 := by linarith
      have h3 : 0 ≤ h q / q + 3 := by have := hhq.1; positivity
      calc Real.log (2 * x) * (Real.log (2 * x) / Real.log 2 * (h q / q + 3))
          = (Real.log (2 * x) * (Real.log (2 * x) / Real.log 2)) * (h q / q + 3) := by ring
        _ ≤ (2 * L * (4 * L)) * (x ^ θ * (1 / (q : ℝ)) + 3) :=
          mul_le_mul h1 h2 h3 (by positivity)
        _ = 8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) := by ring
    have hB : ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), (h q / l) / (q.totient : ℝ) ≤
        x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
      calc ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), (h q / l) / (q.totient : ℝ)
          ≤ ∑ l ∈ Icc 1 N, (h q / l) / (q.totient : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro l _ _
            have := (hh q).1
            positivity
        _ ≤ ∑ l ∈ Icc 1 N, x ^ θ * ((1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
            apply Finset.sum_le_sum
            intro l hl
            have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 hl).1
            have hlr : (0 : ℝ) < l := by linarith
            have : h q / l ≤ x ^ θ * (1 / (l : ℝ)) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right (hh q).2 hlr.le
            rw [← div_eq_mul_one_div]
            exact div_le_div_of_nonneg_right this hphi.le
        _ = x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  calc ∑ q ∈ Icc 1 Q, ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Icc 1 Q, (8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ))) :=
        Finset.sum_le_sum hper
    _ = 8 * L ^ 2 * (x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) + 3 * Q) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        simp [mul_comm]
    _ ≤ (40 + 4 * C) * x ^ θ * L ^ 3 := by
        have e1 : x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ x ^ θ * (2 * L) :=
          mul_le_mul_of_nonneg_left hS1 hxθ.le
        have e2 : 8 * L ^ 2 * (x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) + 3 * Q) ≤
            8 * L ^ 2 * (x ^ θ * (2 * L) + 3 * x ^ θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        have e3 : x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) *
            ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ x ^ θ * (2 * L) * (C * (2 * L)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hH hxθ.le
          · exact hS2
          · exact Finset.sum_nonneg (fun q _ => by positivity)
          · positivity
        have hL2 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
        have e4 : 8 * L ^ 2 * (x ^ θ * (2 * L) + 3 * x ^ θ) ≤ 40 * x ^ θ * L ^ 3 := by
          have : 3 * x ^ θ ≤ 3 * x ^ θ * L := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg L) hxθ.le]
        have e5 : x ^ θ * (2 * L) * (C * (2 * L)) ≤ 4 * C * x ^ θ * L ^ 3 := by
          have : 0 ≤ C * x ^ θ * L ^ 2 := by positivity
          nlinarith
        nlinarith

/-- Lower bound for the weight log (x / l) on the range l ≤ x ^ ((5θ-3)/2 - ε). -/
theorem lw_log_lower (x θ ε : ℝ) (hx : 1 ≤ x) (hθ : θ ≤ 1) (l : ℕ) (hl1 : 1 ≤ l)
    (hl : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε)) : ε * Real.log x ≤ Real.log (x / l) := by
  have hx0 : 0 < x := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have h1 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ ε * x ^ (1 - ε) = x := by
    rw [← Real.rpow_add hx0]; simp
  have h3 : x ^ ε ≤ x / l := by
    rw [le_div_iff₀ hl0]
    calc x ^ ε * l ≤ x ^ ε * x ^ (1 - ε) :=
          mul_le_mul_of_nonneg_left (hl.trans h1) (by positivity)
      _ = x := h2
  calc ε * Real.log x = Real.log (x ^ ε) := by rw [Real.log_rpow hx0]
    _ ≤ Real.log (x / l) := Real.log_le_log (by positivity) h3

/-- The shift c = log ((z + h) / x) is at most log 2 in absolute value. -/
theorem lw_c_bound (x θ z h : ℝ) (hx : 1 ≤ x) (hθ : θ ≤ 1)
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x ^ θ) :
    |Real.log ((z + h) / x)| ≤ Real.log 2 := by
  have hx0 : 0 < x := by linarith
  have hxθ : x ^ θ ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx hθ
    simpa using this
  have hzh : 0 < z + h := by linarith [hz.1, hh.1]
  rw [abs_le]
  constructor
  · have : Real.log (1 / 2) ≤ Real.log ((z + h) / x) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hx0]; linarith [hz.1]
    have h2 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  · apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hx0]; linarith [hz.2, hh.2]

/-- Per-q bound: expansion of the weight and trivial bound of the tail. -/
theorem lw_perq (x θ ε : ℝ) (m : ℕ) (hx : 1 ≤ x) (hθ : θ ≤ 1) (hε : 0 < ε)
    (hM : 2 * Real.log 2 ≤ ε * Real.log x) (S : Finset ℕ)
    (hS : ∀ l ∈ S, 1 ≤ l ∧ (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε)) (z h : ℝ)
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x ^ θ) (g F : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    |∑ l ∈ S, g l * (F l / Real.log ((z + h) / l))| ≤
      ∑ k ∈ range m, Real.log 2 ^ k * |∑ l ∈ S, (g l / Real.log (x / l) ^ (k + 1)) * F l| +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) * ∑ l ∈ S, |F l| := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : 0 < ε * Real.log x := by linarith
  have hc := lw_c_bound x θ z h hx hθ hz hh
  have hLl : ∀ l ∈ S, ε * Real.log x ≤ Real.log (x / l) :=
    fun l hl => lw_log_lower x θ ε hx hθ l (hS l hl).1 (hS l hl).2
  have heq : ∀ l ∈ S, Real.log ((z + h) / l) = Real.log (x / l) + Real.log ((z + h) / x) := by
    intro l hl
    have hl0 : (0 : ℝ) < l := by
      have := (hS l hl).1
      exact_mod_cast this
    have hzh : 0 < z + h := by linarith [hz.1, hh.1]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hsum : ∑ l ∈ S, g l * (F l / Real.log ((z + h) / l)) =
      ∑ l ∈ S, g l * (F l / (Real.log (x / l) + Real.log ((z + h) / x))) :=
    Finset.sum_congr rfl (fun l hl => by rw [heq l hl])
  rw [hsum]
  have key := wu_weight_expand_abs S g F (fun l => Real.log (x / l)) (Real.log ((z + h) / x)) m
    (fun l hl => by have := hLl l hl; linarith)
    (fun l hl => by have := hLl l hl; linarith)
  refine key.trans (add_le_add ?_ ?_)
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc k) (abs_nonneg _)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hL := hLl l hl
    have hLpos : 0 < Real.log (x / l) := by linarith
    have hX1 : |Real.log ((z + h) / x)| / Real.log (x / l) ≤ Real.log 2 / (ε * Real.log x) := by
      apply div_le_div₀ hlog2.le hc hMpos hL
    have hX2 : (|Real.log ((z + h) / x)| / Real.log (x / l)) ^ m ≤
        (Real.log 2 / (ε * Real.log x)) ^ m :=
      pow_le_pow_left₀ (by positivity) hX1 m
    have hX3 : 1 / (Real.log (x / l) - |Real.log ((z + h) / x)|) ≤ 2 / (ε * Real.log x) := by
      have hpos : 0 < Real.log (x / l) - |Real.log ((z + h) / x)| := by linarith
      rw [div_le_div_iff₀ hpos hMpos]
      linarith
    have hXnn : 0 ≤ (|Real.log ((z + h) / x)| / Real.log (x / l)) ^ m := by positivity
    have hX4 : (|Real.log ((z + h) / x)| / Real.log (x / l)) ^ m /
          (Real.log (x / l) - |Real.log ((z + h) / x)|) ≤
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hX2 hX3 (by
        have : 0 < Real.log (x / l) - |Real.log ((z + h) / x)| := by linarith
        positivity) (by positivity)
    have hXn : 0 ≤ (|Real.log ((z + h) / x)| / Real.log (x / l)) ^ m /
          (Real.log (x / l) - |Real.log ((z + h) / x)|) := by
      have : 0 < Real.log (x / l) - |Real.log ((z + h) / x)| := by linarith
      positivity
    calc |g l| * |F l| * ((|Real.log ((z + h) / x)| / Real.log (x / l)) ^ m /
          (Real.log (x / l) - |Real.log ((z + h) / x)|))
        ≤ 1 * |F l| * ((Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (hg l) (abs_nonneg _)) hX4 hXn
          positivity
      _ = (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) * |F l| := by ring

/-- Clamped rescaled coefficient: g l * (ε log x / log (x / l)) ^ (k + 1) on the range, 0 outside. -/
def lwGk (x θ ε : ℝ) (g : ℕ → ℝ) (k : ℕ) (l : ℕ) : ℝ :=
  if l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then
    g l * (ε * Real.log x / Real.log (x / l)) ^ (k + 1) else 0

/-- The clamped coefficients are bounded by one. -/
theorem lwGk_abs_le (x θ ε : ℝ) (hx : 1 ≤ x) (hθ : θ ≤ 1) (hε : 0 < ε)
    (hM : 0 < ε * Real.log x) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (k l : ℕ) :
    |lwGk x θ ε g k l| ≤ 1 := by
  unfold lwGk
  split_ifs with hl
  · have hx0 : 0 < x := by linarith
    rw [Finset.mem_Icc] at hl
    have hlr : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      (Nat.floor_le (by positivity) |> fun h => (Nat.cast_le.mpr hl.2).trans h)
    have hL := lw_log_lower x θ ε hx hθ l hl.1 hlr
    have hLpos : 0 < Real.log (x / l) := by linarith
    have hr : ε * Real.log x / Real.log (x / l) ≤ 1 := by
      rw [div_le_one hLpos]; exact hL
    have hr0 : 0 ≤ ε * Real.log x / Real.log (x / l) := by positivity
    rw [abs_mul, abs_pow, abs_of_nonneg hr0]
    calc |g l| * (ε * Real.log x / Real.log (x / l)) ^ (k + 1) ≤ 1 * 1 :=
          mul_le_mul (hg l) (pow_le_one₀ hr0 hr) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · simp

/-- Per-q bound with rescaled coefficients. -/
theorem lw_perq2 (x θ ε : ℝ) (m : ℕ) (hx : 1 ≤ x) (hθ : θ ≤ 1) (hε : 0 < ε)
    (hM : 2 * Real.log 2 ≤ ε * Real.log x) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊) (z h : ℝ)
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x ^ θ) (g F : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    |∑ l ∈ S, g l * (F l / Real.log ((z + h) / l))| ≤
      ∑ k ∈ range m, (Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          |∑ l ∈ S, lwGk x θ ε g k l * F l| +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) * ∑ l ∈ S, |F l| := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : 0 < ε * Real.log x := by linarith
  have hS' : ∀ l ∈ S, 1 ≤ l ∧ (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
    intro l hl
    have := Finset.mem_Icc.mp (hS hl)
    exact ⟨this.1, (Nat.cast_le.mpr this.2).trans (Nat.floor_le (by positivity))⟩
  have base := lw_perq x θ ε m hx hθ hε hM S hS' z h hz hh g F hg
  refine base.trans (add_le_add ?_ le_rfl)
  apply Finset.sum_le_sum
  intro k _
  have hrescale : ∑ l ∈ S, (g l / Real.log (x / l) ^ (k + 1)) * F l =
      (1 / (ε * Real.log x) ^ (k + 1)) * ∑ l ∈ S, lwGk x θ ε g k l * F l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := hS hl
    have hlr := hS' l hl
    have hL := lw_log_lower x θ ε hx hθ l hlr.1 hlr.2
    have hLpos : 0 < Real.log (x / l) := by linarith
    unfold lwGk
    rw [if_pos hl', div_pow]
    field_simp
  rw [hrescale, abs_mul, abs_of_pos (by positivity : 0 < 1 / (ε * Real.log x) ^ (k + 1))]
  apply le_of_eq
  field_simp

/-- Final arithmetic: constants and the power of log x. -/
theorem lw_arith (Lg X K K1 ε A : ℝ) (m : ℕ) (hLg : 1 ≤ Lg) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hK1 : 0 ≤ K1) (hε : 0 < ε) (hm : A + 3 ≤ m) (hA : 0 < A) :
    (∑ k ∈ range m, Real.log 2 ^ k / (ε * Lg) ^ (k + 1)) * (K * X / Lg ^ A) +
      (Real.log 2 / (ε * Lg)) ^ m * (2 / (ε * Lg)) * (K1 * X * Lg ^ 3) ≤
    ((∑ k ∈ range m, Real.log 2 ^ k / ε ^ (k + 1)) * K +
        Real.log 2 ^ m * 2 / ε ^ (m + 1) * K1) * X / Lg ^ A := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLg0 : 0 < Lg := by linarith
  have hLgA : 0 < Lg ^ A := Real.rpow_pos_of_pos hLg0 A
  have h1 : (∑ k ∈ range m, Real.log 2 ^ k / (ε * Lg) ^ (k + 1)) ≤
      ∑ k ∈ range m, Real.log 2 ^ k / ε ^ (k + 1) := by
    apply Finset.sum_le_sum
    intro k _
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ hε.le
    nlinarith
  have h2 : Lg ^ 3 / Lg ^ (m + 1) ≤ 1 / Lg ^ A := by
    rw [div_le_div_iff₀ (by positivity) hLgA]
    have : Lg ^ 3 * Lg ^ A ≤ Lg ^ (m + 1) := by
      have e1 : Lg ^ (3 : ℝ) = Lg ^ 3 := by norm_cast
      have e2 : Lg ^ ((m + 1 : ℕ) : ℝ) = Lg ^ (m + 1) := by rw [Real.rpow_natCast]
      rw [← e1, ← Real.rpow_add hLg0, ← e2]
      apply Real.rpow_le_rpow_of_exponent_le hLg
      push_cast
      linarith
    linarith
  have e3 : (Real.log 2 / (ε * Lg)) ^ m * (2 / (ε * Lg)) * (K1 * X * Lg ^ 3) =
      (Real.log 2 ^ m * 2 / ε ^ (m + 1) * K1) * X * (Lg ^ 3 / Lg ^ (m + 1)) := by
    rw [div_pow, mul_pow]
    field_simp
    ring
  have hKX : 0 ≤ K * X / Lg ^ A := by positivity
  calc (∑ k ∈ range m, Real.log 2 ^ k / (ε * Lg) ^ (k + 1)) * (K * X / Lg ^ A) +
        (Real.log 2 / (ε * Lg)) ^ m * (2 / (ε * Lg)) * (K1 * X * Lg ^ 3)
      ≤ (∑ k ∈ range m, Real.log 2 ^ k / ε ^ (k + 1)) * (K * X / Lg ^ A) +
        (Real.log 2 ^ m * 2 / ε ^ (m + 1) * K1) * X * (1 / Lg ^ A) := by
        rw [e3]
        apply add_le_add (mul_le_mul_of_nonneg_right h1 hKX)
        apply mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Wu 1993 page 111, passage from display 1.5 for theta to the first term of the partial summation: the weight 1 / log ((z + h) / l) = 1 / (log (x / l) + c) is expanded in powers of c = log ((z + h) / x), the coefficients g(l) / log (x / l)^(k + 1) are rescaled by (epsilon log x)^(k + 1) to stay bounded by one, and the tail is bounded with the trivial bound. -/
theorem wuSumBound_logweight_of_triv :
    WuSumBound wuThetaH → type_of% wu_theta_trivial_sum →
      WuSumBound (fun z h q a l => wuThetaH z h q a l / Real.log ((z + h) / l)) := by
  intro hW hT θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, K, hK, x0, hx0⟩ := hW θ ε A hε hθ1 hθ2 hA
  obtain ⟨K1, x1, hK1, hx1⟩ := hT θ ε hε hθ1 hθ2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℕ := ⌈A⌉₊ + 3 with hm
  have hmA : A + 3 ≤ (m : ℝ) := by
    have := Nat.le_ceil A
    rw [hm]; push_cast; linarith
  set C1 : ℝ := ∑ k ∈ range m, Real.log 2 ^ k / ε ^ (k + 1) with hC1
  set C2 : ℝ := Real.log 2 ^ m * 2 / ε ^ (m + 1) with hC2
  have hC1n : 0 ≤ C1 := Finset.sum_nonneg (fun k _ => by positivity)
  have hC2n : 0 ≤ C2 := by positivity
  refine ⟨B, hB, C1 * K + C2 * |K1| + 1, by positivity,
    max (max x0 x1) (Real.exp (max 1 (2 * Real.log 2 / ε))), ?_⟩
  intro x hx g hg a h z hcop hh hz
  have hxe : Real.exp (max 1 (2 * Real.log 2 / ε)) ≤ x :=
    (le_max_right _ _).trans hx
  have hx0' : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : max 1 (2 * Real.log 2 / ε) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0').mpr hxe
  have hlx1 : 1 ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hx1' : 1 ≤ x := by
    by_contra hlt
    push_neg at hlt
    have := Real.log_neg hx0' hlt
    linarith
  have hM : 2 * Real.log 2 ≤ ε * Real.log x := by
    have h2 : 2 * Real.log 2 / ε ≤ Real.log x := (le_max_right _ _).trans hlogx
    rw [div_le_iff₀ hε] at h2
    linarith
  have hxx0 : x0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxx1 : x1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hMpos : 0 < ε * Real.log x := by linarith
  beta_reduce
  set N := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hN
  set Q' := ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ with hQ'
  -- main-term bound for each k
  have hmain : ∀ k : ℕ, ∑ q ∈ Icc 1 Q',
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        lwGk x θ ε g k l * wuThetaH (z q) (h q) q (a q) l| ≤ K * x ^ θ / Real.log x ^ A :=
    fun k => hx0 x hxx0 (lwGk x θ ε g k) (lwGk_abs_le x θ ε hx1' hθ2 hε hMpos g hg k)
      a h z hcop hh hz
  -- trivial bound
  have htriv := hx1 x hxx1 a h z hcop hh hz
  have hsub : ∑ q ∈ Icc 1 Q', ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (h q) q (a q) l| ≤
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2)⌋₊, ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (h q) q (a q) l| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.Icc_subset_Icc le_rfl
      apply Nat.floor_le_floor
      have hlB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hlx1 hB.le
      exact div_le_self (by positivity) hlB
    · intro q _ _
      exact Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hperq : ∀ q ∈ Icc 1 Q',
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
          g l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| ≤
        ∑ k ∈ range m, (Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
              lwGk x θ ε g k l * wuThetaH (z q) (h q) q (a q) l| +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) *
          ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (h q) q (a q) l| := by
    intro q _
    exact lw_perq2 x θ ε m hx1' hθ2 hε hM _ (Finset.filter_subset _ _) (z q) (h q) (hz q) (hh q)
      g _ hg
  calc ∑ q ∈ Icc 1 Q', |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
          g l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|
      ≤ ∑ q ∈ Icc 1 Q', (∑ k ∈ range m, (Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
              lwGk x θ ε g k l * wuThetaH (z q) (h q) q (a q) l| +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) *
          ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (h q) q (a q) l|) :=
        Finset.sum_le_sum hperq
    _ = ∑ k ∈ range m, (Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          ∑ q ∈ Icc 1 Q', |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
              lwGk x θ ε g k l * wuThetaH (z q) (h q) q (a q) l| +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) *
          ∑ q ∈ Icc 1 Q', ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
            |wuThetaH (z q) (h q) q (a q) l| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ range m, (Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          (K * x ^ θ / Real.log x ^ A) +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) *
          (|K1| * x ^ θ * Real.log x ^ 3) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_left (hmain k) (by positivity)
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc _ ≤ _ := hsub
            _ ≤ K1 * x ^ θ * Real.log x ^ 3 := htriv
            _ ≤ |K1| * x ^ θ * Real.log x ^ 3 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (∑ k ∈ range m, Real.log 2 ^ k / (ε * Real.log x) ^ (k + 1)) *
          (K * x ^ θ / Real.log x ^ A) +
        (Real.log 2 / (ε * Real.log x)) ^ m * (2 / (ε * Real.log x)) *
          (|K1| * x ^ θ * Real.log x ^ 3) := by rw [Finset.sum_mul]
    _ ≤ (C1 * K + C2 * |K1|) * x ^ θ / Real.log x ^ A :=
        lw_arith (Real.log x) (x ^ θ) K |K1| ε A m hlx1 (by positivity) hK.le (abs_nonneg _) hε
          hmA hA
    _ ≤ (C1 * K + C2 * |K1| + 1) * x ^ θ / Real.log x ^ A := by
        have : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
        apply div_le_div_of_nonneg_right _ this.le
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The exact statement of `leaf_split118_wu_theta_log_weight`, with no LEAF left. -/
theorem wu_log_weight_of_split : type_of% leaf_split118_wu_theta_log_weight :=
  fun hθ => wuSumBound_logweight_of_triv hθ wu_theta_trivial_sum

#print axioms wu_geom_sq_trunc
#print axioms wu_geom_sq_tail_le
#print axioms wu_weight_expand_abs
#print axioms wu_weight_expand_sq_abs
#print axioms wu_sum_integral_le_of_choice
#print axioms wu_theta_trivial_sum
#print axioms wuSumBound_logweight_of_triv
#print axioms wu_log_weight_of_split

end LeanLab.Cai2002
