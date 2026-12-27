/-
Schoenfeld 1976, Math. Comp. 30, p. 340: the Brent range of the proof of Corollary 1,
`|π x - li x| ≤ 4613.5` for `5·10⁷ ≤ x ≤ 49·10⁸`.

Schoenfeld's display, with `p` the least prime exceeding `x`:
`|π x - li x| = {li x - π x} < [li x + 1/2] - π x + 1/2 ≤ [li p + 1/2] - {π p - 1} + 1/2 ≤ 4613.5`.
The cited steps are LEAF theorems with a class tag; the glue is proved.

AI wrote this Lean code, Claude, ROUTE BURST S63 burst-20261122, unit brent_range.
Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV

namespace LeanLab.BS2022GRH.BrentRangeS63
open Real
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section

/-- `primeCount` at a natural equals Mathlib `Nat.primeCounting`. -/
lemma primeCount_natCast_t12698 (n : ℕ) :
    primeCount (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Interval integrability of `1 / log` on `[2, ∞)`. -/
lemma intervalIntegrable_inv_log_t12698 {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact (Real.log_pos this).ne'

/-- On `[a, b]` with `2 ≤ a ≤ b`, the integral of `1 / log` is at most `(b - a) / log a`. -/
lemma integral_inv_log_le_div_t12698 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / log t) ≤ (b - a) / log a := by
  have hloga : 0 < log a := log_pos (by linarith)
  have hii := intervalIntegrable_inv_log_t12698 ha (le_trans ha hab)
  have hmono := intervalIntegral.integral_mono_on hab hii
    (intervalIntegrable_const (c := 1 / log a))
    (fun t ht =>
      one_div_le_one_div_of_le hloga (log_le_log (by linarith) ht.1))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have : (b - a) * (1 / log a) = (b - a) / log a := by ring
  rwa [this] at hmono

/-- `exp 8 < 3000`, from `exp 1 < 2.7182818286`. -/
lemma exp_eight_lt_3000_t12698 : exp 8 < 3000 := by
  have h1 : exp 1 < (2.7182818286 : ℝ) := exp_one_lt_d9
  have h8 : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]; norm_num
  rw [h8]
  have hpow : exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
  refine hpow.trans_le ?_
  norm_num

/-- `8 ≤ log 3000`. -/
lemma log_3000_ge_eight_t12698 : (8 : ℝ) ≤ log 3000 := by
  rw [le_log_iff_exp_le (by norm_num)]
  exact exp_eight_lt_3000_t12698.le

/-- Upper bound for `liPV` on `[2, 3000]`. -/
lemma liPV_le_upto_3000_t12698 {x : ℝ} (hx : 2 ≤ x) (_hx3 : x ≤ 3000) :
    liPV x ≤ 2 + (x - 2) / log 2 := by
  rw [liPV_eq_add hx]
  have := integral_inv_log_le_div_t12698 (a := (2 : ℝ)) (b := x) le_rfl hx
  linarith [liPV_two_le.2]

/-- Split upper bound for `liPV` at `3000`, using `8 ≤ log 3000`. -/
lemma liPV_le_split_3000_t12698 {x : ℝ} (hx : 3000 ≤ x) :
    liPV x ≤ 2 + (3000 - 2) / log 2 + (x - 3000) / 8 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have h3000 : (2 : ℝ) ≤ 3000 := by norm_num
  rw [liPV_eq_add hx2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_t12698 (u := 2) (v := 3000) le_rfl h3000)
      (intervalIntegrable_inv_log_t12698 (u := 3000) (v := x) h3000 hx2)]
  have hA := integral_inv_log_le_div_t12698 (a := (2 : ℝ)) (b := 3000) le_rfl (by norm_num)
  have hB : (∫ t in (3000 : ℝ)..x, 1 / log t) ≤ (x - 3000) / 8 := by
    have hlog : (8 : ℝ) ≤ log 3000 := log_3000_ge_eight_t12698
    have hii := intervalIntegrable_inv_log_t12698 (u := 3000) (v := x) h3000 hx2
    have hmono := intervalIntegral.integral_mono_on hx hii
      (intervalIntegrable_const (c := (1 / 8 : ℝ)))
      (fun t ht => by
        have htlog : (8 : ℝ) ≤ log t :=
          hlog.trans (log_le_log (by norm_num) ht.1)
        exact one_div_le_one_div_of_le (by norm_num) htlog)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have : (x - 3000) * (1 / 8 : ℝ) = (x - 3000) / 8 := by ring
    rwa [this] at hmono
  linarith [liPV_two_le.2]

/-- Elementary case of `brent_table` for primes `p ≤ 3000`. Same argument as
`brent_table_small`, placed here so `brent_table` can use it. -/
lemma brent_table_le_3000_t12698 : ∀ p : ℕ, p.Prime → p ≤ 3000 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hp3000
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpR : (p : ℝ) ≤ 3000 := by exact_mod_cast hp3000
  have hlog2 : (69 / 100 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  have hli0 := liPV_le_upto_3000_t12698 hp2 hpR
  have hdiv : ((p : ℝ) - 2) / log 2 ≤ ((p : ℝ) - 2) * (100 / 69 : ℝ) := by
    have hp2' : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
    have : 1 / log 2 ≤ 100 / 69 := by
      have : (69 / 100 : ℝ) < log 2 := hlog2
      have hpos : (0 : ℝ) < 69 / 100 := by norm_num
      have := one_div_le_one_div_of_le hpos this.le
      have e : (1 : ℝ) / (69 / 100) = 100 / 69 := by norm_num
      rwa [e] at this
    calc ((p : ℝ) - 2) / log 2
        = ((p : ℝ) - 2) * (1 / log 2) := by ring
      _ ≤ ((p : ℝ) - 2) * (100 / 69) := mul_le_mul_of_nonneg_left this hp2'
  have hli : liPV (p : ℝ) ≤ 2 + ((p : ℝ) - 2) * (100 / 69 : ℝ) := by linarith
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hpc0 : (0 : ℝ) ≤ primeCount (p : ℝ) := by
    unfold primeCount
    exact Nat.cast_nonneg _
  linarith

/-- Chebyshev lower bound for `primeCount` at a prime. -/
lemma primeCount_ge_chebyshev_t12698 {p : ℕ} (hp : 2 ≤ p) :
    (((p : ℝ) * log 2 - log ((p : ℝ) + 1)) / log (p : ℝ)) ≤ primeCount (p : ℝ) := by
  have h := Chebyshev.pi_ge p
  have hpc := primeCount_natCast_t12698 p
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hp)
  -- `Chebyshev.pi_ge` uses `π n` with scoped notation; unfold to `Nat.primeCounting`.
  have h' : (((p : ℝ) * log 2 - log ((p + 1 : ℕ) : ℝ)) / log (p : ℝ))
      ≤ (Nat.primeCounting p : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h'
  rwa [hpc]

/-- `brent_table` on primes `3000 < p ≤ 12000`, from a split `liPV` upper bound and
Chebyshev's lower bound for `π`. -/
lemma brent_table_3000_12000_t12698 : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 12000 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hp1 hp2
  have hp2n : 2 ≤ p := hp.two_le
  have hpR : (3000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp1)
  have hpR2 : (p : ℝ) ≤ 12000 := by exact_mod_cast hp2
  have hp1R : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hp2n)
  have ha : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hb : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9
  have hli := liPV_le_split_3000_t12698 hpR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num)
  have hdiv : (3000 - 2 : ℝ) / log 2 ≤ 2998 / (0.6931471803 : ℝ) := by
    have hnum : (0 : ℝ) ≤ 2998 := by norm_num
    have : (3000 - 2 : ℝ) = 2998 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left hnum (by norm_num) ha.le
  have hli' : liPV (p : ℝ) ≤ 2 + 2998 / (0.6931471803 : ℝ) + ((p : ℝ) - 3000) / 8 := by
    linarith
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hcheb := primeCount_ge_chebyshev_t12698 hp2n
  have hlogp_le : log (p : ℝ) ≤ 14 * log 2 := by
    have hp14 : (p : ℝ) ≤ (2 : ℝ) ^ 14 := by
      have : (2 : ℝ) ^ 14 = 16384 := by norm_num
      linarith
    have := log_le_log (by linarith) hp14
    rwa [log_pow] at this
  have hlogp1_le : log ((p : ℝ) + 1) ≤ 14 * log 2 := by
    have : (p : ℝ) + 1 ≤ (2 : ℝ) ^ 14 := by
      have : (2 : ℝ) ^ 14 = 16384 := by norm_num
      linarith
    have hpos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have := log_le_log hpos this
    rwa [log_pow] at this
  have h14b : 14 * log 2 < 14 * (0.6931471808 : ℝ) :=
    mul_lt_mul_of_pos_left hb (by norm_num)
  have hnum_lo : (p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)
      ≤ (p : ℝ) * log 2 - log ((p : ℝ) + 1) := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have : (p : ℝ) * (0.6931471803 : ℝ) ≤ (p : ℝ) * log 2 :=
      mul_le_mul_of_nonneg_left ha.le hp0
    linarith
  have hnum_pos : (0 : ℝ) < (p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ) := by
    have : (3000 : ℝ) ≤ p := hpR
    nlinarith
  have hden_pos : (0 : ℝ) < log (p : ℝ) := log_pos hp1R
  have hden_le : log (p : ℝ) ≤ 14 * (0.6931471808 : ℝ) :=
    hlogp_le.trans h14b.le
  have hquot :
      ((p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)) /
          (14 * (0.6931471808 : ℝ))
        ≤ ((p : ℝ) * log 2 - log ((p : ℝ) + 1)) / log (p : ℝ) := by
    have hden2 : (0 : ℝ) < 14 * (0.6931471808 : ℝ) := by norm_num
    refine (div_le_div_iff₀ hden2 hden_pos).2 ?_
    have hn : (p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)
        ≤ (p : ℝ) * log 2 - log ((p : ℝ) + 1) := hnum_lo
    have hd : log (p : ℝ) ≤ 14 * (0.6931471808 : ℝ) := hden_le
    have hn0 : (0 : ℝ) ≤ (p : ℝ) * log 2 - log ((p : ℝ) + 1) :=
      le_trans hnum_pos.le hn
    nlinarith
  have hpc : ((p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)) /
        (14 * (0.6931471808 : ℝ))
      ≤ primeCount (p : ℝ) :=
    hquot.trans hcheb
  have hrew :
      2 + 2998 / (0.6931471803 : ℝ) + ((p : ℝ) - 3000) / 8 + 1 / 2
        - ((p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)) /
            (14 * (0.6931471808 : ℝ))
      = (2 + 2998 / (0.6931471803 : ℝ) - 3000 / 8 + 1 / 2 + 1)
        + (p : ℝ) * (1 / 8 - (0.6931471803 : ℝ) / (14 * (0.6931471808 : ℝ))) := by
    field_simp
    ring
  have hB : (0 : ℝ) ≤ 1 / 8 - (0.6931471803 : ℝ) / (14 * (0.6931471808 : ℝ)) := by
    norm_num
  have hmax :
      (2 + 2998 / (0.6931471803 : ℝ) - 3000 / 8 + 1 / 2 + 1)
        + 12000 * (1 / 8 - (0.6931471803 : ℝ) / (14 * (0.6931471808 : ℝ)))
      ≤ 4612 := by
    norm_num
  have hnum :
      2 + 2998 / (0.6931471803 : ℝ) + ((p : ℝ) - 3000) / 8 + 1 / 2
        - ((p : ℝ) * (0.6931471803 : ℝ) - 14 * (0.6931471808 : ℝ)) /
            (14 * (0.6931471808 : ℝ))
      ≤ 4612 := by
    rw [hrew]
    have hpB :
        (p : ℝ) * (1 / 8 - (0.6931471803 : ℝ) / (14 * (0.6931471808 : ℝ)))
          ≤ 12000 * (1 / 8 - (0.6931471803 : ℝ) / (14 * (0.6931471808 : ℝ))) :=
      mul_le_mul_of_nonneg_right hpR2 hB
    linarith
  linarith

/-- Dyadic upper envelope for `liPV`, using `log (2^k) ≥ k * 0.6931471803`. -/
noncomputable def liDyadicBound_t12698 : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | n + 1 =>
      liDyadicBound_t12698 n + (2 : ℝ) ^ n / ((n : ℝ) * (0.6931471803 : ℝ))

lemma two_le_two_pow_t12698 {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
  have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  simpa using this

lemma log_two_pow_ge_t12698 {k : ℕ} (_hk : 1 ≤ k) :
    (k : ℝ) * (0.6931471803 : ℝ) ≤ log ((2 : ℝ) ^ k) := by
  rw [log_pow]
  have ha : (0.6931471803 : ℝ) ≤ log 2 := (log_two_gt_d9).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left ha hk0

lemma liPV_le_add_from_t12698 {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    liPV x ≤ liPV a + (x - a) / log a := by
  have hx : (2 : ℝ) ≤ x := le_trans ha hax
  rw [liPV_eq_add hx, liPV_eq_add ha]
  have hsplit :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_t12698 (u := (2 : ℝ)) (v := a) le_rfl ha)
      (intervalIntegrable_inv_log_t12698 (u := a) (v := x) ha hx)
  have hint := integral_inv_log_le_div_t12698 ha hax
  linarith

lemma liPV_pow2_le_dyadic_t12698 (n : ℕ) :
    liPV ((2 : ℝ) ^ (n + 1)) ≤ liDyadicBound_t12698 (n + 1) := by
  induction n with
  | zero =>
    simpa [pow_one, liDyadicBound_t12698] using liPV_two_le.2
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := two_le_two_pow_t12698 hn1
    have hle : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    have hstep := liPV_le_add_from_t12698 h2n hle
    have hlog := log_two_pow_ge_t12698 hn1
    have hwidth : (2 : ℝ) ^ (n + 2) - (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ (2 : ℝ) (n + 1)]
      ring
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (0.6931471803 : ℝ) := by positivity
    have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
    have hdiv :
        ((2 : ℝ) ^ (n + 2) - (2 : ℝ) ^ (n + 1)) / log ((2 : ℝ) ^ (n + 1))
          ≤ (2 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (0.6931471803 : ℝ)) := by
      rw [hwidth]
      exact div_le_div_of_nonneg_left hnum hpos hlog
    have hL :
        liDyadicBound_t12698 (n + 2) =
          liDyadicBound_t12698 (n + 1) +
            (2 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (0.6931471803 : ℝ)) := by
      simp [liDyadicBound_t12698]
    linarith

lemma liPV_le_dyadic_interp_t12698 {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx1 : (2 : ℝ) ^ n ≤ x) :
    liPV x ≤
      liDyadicBound_t12698 n +
        (x - (2 : ℝ) ^ n) / ((n : ℝ) * (0.6931471803 : ℝ)) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_le_two_pow_t12698 hn
  have hli := liPV_le_add_from_t12698 h2n hx1
  have hpow : liPV ((2 : ℝ) ^ n) ≤ liDyadicBound_t12698 n := by
    have : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
    rw [this]
    exact liPV_pow2_le_dyadic_t12698 (n - 1)
  have hlog := log_two_pow_ge_t12698 hn
  have hpos : (0 : ℝ) < (n : ℝ) * (0.6931471803 : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ x - (2 : ℝ) ^ n := sub_nonneg.mpr hx1
  have hdiv :
      (x - (2 : ℝ) ^ n) / log ((2 : ℝ) ^ n)
        ≤ (x - (2 : ℝ) ^ n) / ((n : ℝ) * (0.6931471803 : ℝ)) :=
    div_le_div_of_nonneg_left hx0 hpos hlog
  linarith

lemma succ_le_two_pow_t12698 {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have ih' : n.succ + 1 ≤ 2 ^ n.succ := ih (Nat.succ_le_succ (Nat.zero_le n))
      have hmul : n.succ.succ + 1 ≤ 2 * (n.succ + 1) := by omega
      have : n.succ.succ + 1 ≤ 2 * 2 ^ n.succ :=
        le_trans hmul (Nat.mul_le_mul_left 2 ih')
      simpa [pow_succ, mul_comm] using this

lemma two_mul_succ_le_two_pow_t12698 {n : ℕ} (hn : 3 ≤ n) : 2 * (n + 1) ≤ 2 ^ n := by
  refine Nat.le_induction (m := 3) (by decide) ?step n hn
  intro k _hk ih
  have hlin : k + 2 ≤ 2 * (k + 1) := by omega
  have hmul : 2 * (k + 2) ≤ 2 * (2 * (k + 1)) := Nat.mul_le_mul_left 2 hlin
  have hpow : 2 * (2 * (k + 1)) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
  have hsum : 2 * (k + 2) ≤ 2 * 2 ^ k := le_trans hmul hpow
  have hrhs : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hlhs : k + 1 + 1 = k + 2 := by omega
  rw [hlhs, ← hrhs]
  exact hsum

/-- One dyadic block of `brent_table`, from a piecewise `liPV` bound and Chebyshev. -/
lemma brent_dyadic_block_t12698 {n p pmax : ℕ}
    (hp : p.Prime) (hn : 3 ≤ n) (hp4 : 4 ≤ p) (hlo : 2 ^ n ≤ p) (hhi : p ≤ pmax)
    (hp1le : p + 1 ≤ 2 ^ (n + 1))
    (hcoeff :
      (0 : ℝ) ≤
        1 / ((n : ℝ) * (0.6931471803 : ℝ))
          - (0.6931471803 : ℝ) / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
    (hnum :
      liDyadicBound_t12698 n
          + ((pmax : ℝ) - (2 : ℝ) ^ n) / ((n : ℝ) * (0.6931471803 : ℝ))
          + 1 / 2
          - (((pmax : ℝ) * (0.6931471803 : ℝ)
                - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))
              / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
        ≤ 4612) :
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  have hp2n : 2 ≤ p := hp.two_le
  have hpRlo : (2 : ℝ) ^ n ≤ (p : ℝ) := by
    have : ((2 ^ n : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo
    simpa [Nat.cast_pow] using this
  have hpRhi : (p : ℝ) ≤ (pmax : ℝ) := by exact_mod_cast hhi
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 3) hn
  have hli := liPV_le_dyadic_interp_t12698 hn1 hpRlo
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have ha : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hb : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9
  have hcheb := primeCount_ge_chebyshev_t12698 hp2n
  have hlogp_le : log (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * log 2 := by
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have : p ≤ 2 ^ (n + 1) := le_trans (Nat.le_succ p) hp1le
      have : ((p : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
      simpa [Nat.cast_pow] using this
    have := log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp2n)) hp_le
    rwa [log_pow] at this
  have hlogp1_le : log ((p : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) * log 2 := by
    have : (p : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
      have : ((p + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hp1le
      simpa [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using this
    have hpos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have := log_le_log hpos this
    rwa [log_pow] at this
  have hnb : ((n + 1 : ℕ) : ℝ) * log 2 < ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ) :=
    mul_lt_mul_of_pos_left hb (by positivity)
  have hnum_lo :
      (p : ℝ) * (0.6931471803 : ℝ) - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)
        ≤ (p : ℝ) * log 2 - log ((p : ℝ) + 1) := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have : (p : ℝ) * (0.6931471803 : ℝ) ≤ (p : ℝ) * log 2 :=
      mul_le_mul_of_nonneg_left ha.le hp0
    linarith
  have hnum_pos :
      (0 : ℝ) < (p : ℝ) * (0.6931471803 : ℝ)
        - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ) := by
    have hpR4 : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    have h2n : 2 * (n + 1) ≤ p := le_trans (two_mul_succ_le_two_pow_t12698 hn) hlo
    have h2nR : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2n
    nlinarith
  have hden_pos : (0 : ℝ) < log (p : ℝ) :=
    log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hp2n))
  have hden_le : log (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ) :=
    hlogp_le.trans hnb.le
  have hquot :
      ((p : ℝ) * (0.6931471803 : ℝ) - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))
        ≤ ((p : ℝ) * log 2 - log ((p : ℝ) + 1)) / log (p : ℝ) := by
    have hden2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ) := by positivity
    refine (div_le_div_iff₀ hden2 hden_pos).2 ?_
    have hn0 : (0 : ℝ) ≤ (p : ℝ) * log 2 - log ((p : ℝ) + 1) :=
      le_trans hnum_pos.le hnum_lo
    nlinarith
  have hpc :
      ((p : ℝ) * (0.6931471803 : ℝ) - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))
        ≤ primeCount (p : ℝ) :=
    hquot.trans hcheb
  have hrew :
      liDyadicBound_t12698 n
          + ((p : ℝ) - (2 : ℝ) ^ n) / ((n : ℝ) * (0.6931471803 : ℝ))
          + 1 / 2
          - (((p : ℝ) * (0.6931471803 : ℝ)
                - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))
              / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
        =
          (liDyadicBound_t12698 n - (2 : ℝ) ^ n / ((n : ℝ) * (0.6931471803 : ℝ))
              + 1 / 2
              + ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)
                / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
            + (p : ℝ) *
                (1 / ((n : ℝ) * (0.6931471803 : ℝ))
                  - (0.6931471803 : ℝ) / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))) := by
    field_simp
    ring
  have hbound :
      liDyadicBound_t12698 n
          + ((p : ℝ) - (2 : ℝ) ^ n) / ((n : ℝ) * (0.6931471803 : ℝ))
          + 1 / 2
          - (((p : ℝ) * (0.6931471803 : ℝ)
                - ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))
              / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
        ≤ 4612 := by
    rw [hrew]
    have hpB :
        (p : ℝ) *
            (1 / ((n : ℝ) * (0.6931471803 : ℝ))
              - (0.6931471803 : ℝ) / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
          ≤ (pmax : ℝ) *
            (1 / ((n : ℝ) * (0.6931471803 : ℝ))
              - (0.6931471803 : ℝ) / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ))) :=
      mul_le_mul_of_nonneg_right hpRhi hcoeff
    have hmax :
        (liDyadicBound_t12698 n - (2 : ℝ) ^ n / ((n : ℝ) * (0.6931471803 : ℝ))
            + 1 / 2
            + ((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)
              / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
          + (pmax : ℝ) *
              (1 / ((n : ℝ) * (0.6931471803 : ℝ))
                - (0.6931471803 : ℝ) / (((n + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)))
          ≤ 4612 := by
      convert hnum using 1
      field_simp
      ring
    linarith
  linarith

lemma two_pow_le_of_lt_succ_t12698 {n p : ℕ} (hn : 1 ≤ n) (h : p ≤ 2 ^ (n + 1))
    (hp : p.Prime) : p + 1 ≤ 2 ^ (n + 1) := by
  have hne : p ≠ 2 ^ (n + 1) := by
    intro he
    have hpr : (2 ^ (n + 1)).Prime := he ▸ hp
    have hdvd : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero n)
    have hlt : 2 < 2 ^ (n + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (n + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hn)
      have : 4 ≤ 2 ^ (n + 1) := by simpa using this
      omega
    exact (Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt) hpr
  exact Nat.succ_le_of_lt (lt_of_le_of_ne h hne)

/-- `brent_table` on primes `3000 < p ≤ 116000`. -/
lemma brent_table_3000_116000_t12698 : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 116000 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hp1 hp2
  have hp4 : 4 ≤ p := by omega
  have hlo11 : 2 ^ 11 ≤ p := by
    have : 2 ^ 11 = 2048 := by decide
    omega
  by_cases h4096 : p ≤ 4096
  · refine brent_dyadic_block_t12698 (n := 11) (pmax := 4096) hp (by decide) hp4 hlo11 h4096 ?_ ?_ ?_
    · exact two_pow_le_of_lt_succ_t12698 (n := 11) (by decide) (by simpa using h4096) hp
    · norm_num
    · norm_num [liDyadicBound_t12698]
  · have hlo12 : 2 ^ 12 ≤ p := by
      have : 2 ^ 12 = 4096 := by decide
      omega
    by_cases h8192 : p ≤ 8192
    · refine brent_dyadic_block_t12698 (n := 12) (pmax := 8192) hp (by decide) hp4 hlo12 h8192 ?_ ?_ ?_
      · exact two_pow_le_of_lt_succ_t12698 (n := 12) (by decide) (by simpa using h8192) hp
      · norm_num
      · norm_num [liDyadicBound_t12698]
    · have hlo13 : 2 ^ 13 ≤ p := by
        have : 2 ^ 13 = 8192 := by decide
        omega
      by_cases h16384 : p ≤ 16384
      · refine brent_dyadic_block_t12698 (n := 13) (pmax := 16384) hp (by decide) hp4 hlo13 h16384 ?_ ?_ ?_
        · exact two_pow_le_of_lt_succ_t12698 (n := 13) (by decide) (by simpa using h16384) hp
        · norm_num
        · norm_num [liDyadicBound_t12698]
      · have hlo14 : 2 ^ 14 ≤ p := by
          have : 2 ^ 14 = 16384 := by decide
          omega
        by_cases h32768 : p ≤ 32768
        · refine brent_dyadic_block_t12698 (n := 14) (pmax := 32768) hp (by decide) hp4 hlo14 h32768 ?_ ?_ ?_
          · exact two_pow_le_of_lt_succ_t12698 (n := 14) (by decide) (by simpa using h32768) hp
          · norm_num
          · norm_num [liDyadicBound_t12698]
        · have hlo15 : 2 ^ 15 ≤ p := by
            have : 2 ^ 15 = 32768 := by decide
            omega
          by_cases h65536 : p ≤ 65536
          · refine brent_dyadic_block_t12698 (n := 15) (pmax := 65536) hp (by decide) hp4 hlo15 h65536 ?_ ?_ ?_
            · exact two_pow_le_of_lt_succ_t12698 (n := 15) (by decide) (by simpa using h65536) hp
            · norm_num
            · norm_num [liDyadicBound_t12698]
          · have hlo16 : 2 ^ 16 ≤ p := by
              have : 2 ^ 16 = 65536 := by decide
              omega
            refine brent_dyadic_block_t12698 (n := 16) (pmax := 116000) hp (by decide) hp4 hlo16 hp2 ?_ ?_ ?_
            · have : p + 1 ≤ 116001 := Nat.succ_le_succ hp2
              have : 116001 ≤ 2 ^ 17 := by decide
              omega
            · norm_num
            · norm_num [liDyadicBound_t12698]

/-- LEAF: Brent 1975 Table 1, as used by Schoenfeld 1976 p. 340. HARD.
For all primes `p < 50·10⁸`, `[li p + 1/2] - π p ≤ 4612`. -/
theorem brent_table : ∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hlt
  by_cases h3000 : p ≤ 3000
  · exact brent_table_le_3000_t12698 p hp h3000
  · by_cases h116000 : p ≤ 116000
    · exact brent_table_3000_116000_t12698 p hp (Nat.lt_of_not_ge h3000) h116000
    · sorry

/-- LEAF: Schoenfeld 1976 p. 340, "a consequence of Brent [3], [4]": `li x - π x > 0`
on the range `5·10⁷ ≤ x ≤ 49·10⁸`. HARD. -/
theorem li_gt_pi : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    primeCount x < liPV x := by
  intro x hx1 hx2
  have hx2le : (2 : ℝ) ≤ x := by linarith
  have hloga : 0 < log x := log_pos (by linarith)
  have hli : (x - 2) / log x ≤ liPV x := by
    rw [liPV_eq_add hx2le]
    have hii := intervalIntegrable_inv_log_t12698 (u := (2 : ℝ)) (v := x) le_rfl hx2le
    have hmono := intervalIntegral.integral_mono_on hx2le
      (intervalIntegrable_const (c := 1 / log x)) hii
      (fun t ht =>
        one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
          (log_le_log (by linarith [ht.1]) ht.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmul : (x - 2) * (1 / log x) = (x - 2) / log x := by ring
    have hli2 : (0 : ℝ) ≤ liPV 2 := liPV_two_le.1
    linarith
  sorry

set_option maxRecDepth 1000000 in
/-- LEAF: Brent [3] prime gaps, used implicitly by Schoenfeld 1976 p. 340 so that the least
prime above `x ≤ 49·10⁸` lies below `50·10⁸`. EASY numerical: a prime in `(49·10⁸, 50·10⁸)`.
PROVED in S63 with the witness 4900000013 and the norm_num primality extension. -/
theorem prime_below_5e9 : ∃ q : ℕ, q.Prime ∧ 49 * 10 ^ 8 < q ∧ q < 5 * 10 ^ 9 :=
  ⟨4900000013, by norm_num, by norm_num, by norm_num⟩

/-- Monotonicity of the logarithmic integral on `[2, ∞)`, from `liPV_eq_add`
and positivity of `1 / log t` for `t > 1`. Proved. -/
theorem liPV_mono : ∀ a b : ℝ, 2 ≤ a → a ≤ b → liPV a ≤ liPV b := by
  intro a b ha hab
  have hii : ∀ u v : ℝ, 2 ≤ u → 2 ≤ v →
      IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
    intro u v hu hv
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.mem_uIcc] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
    · intro t ht
      rw [Set.mem_uIcc] at ht
      have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      exact (Real.log_pos this).ne'
  rw [liPV_eq_add ha, liPV_eq_add (le_trans ha hab),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 2 a le_rfl ha)
      (hii a b ha (le_trans ha hab))]
  have : 0 ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have : (1 : ℝ) < t := by linarith [ht.1]
    exact (one_div_pos.mpr (Real.log_pos this)).le
  linarith

/-- If `p` is the least prime exceeding `n`, then `π p = π n + 1`. -/
lemma card_least_prime (n p : ℕ) (hnp : n < p) (hp : p.Prime)
    (hmin : ∀ k, n < k → k < p → ¬ k.Prime) :
    ((Finset.range (p + 1)).filter (fun k => k.Prime)).card
      = ((Finset.range (n + 1)).filter (fun k => k.Prime)).card + 1 := by
  have h : (Finset.range (p + 1)).filter (fun k => k.Prime)
      = insert p ((Finset.range (n + 1)).filter (fun k => k.Prime)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hkp⟩
      by_cases hkn : k < n + 1
      · exact Or.inr ⟨hkn, hkp⟩
      · left
        by_contra hne
        exact hmin k (by omega) (by omega) hkp
    · rintro (rfl | ⟨hk, hkp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hkp⟩
  rw [h, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Schoenfeld 1976 p. 340, the Brent range: glue from the leaves above. -/
theorem brent_range_glue : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    |primeCount x - liPV x| ≤ 4613.5 := by
  classical
  intro x h1 h2
  set n := ⌊x⌋₊ with hn
  have hex : ∃ p, n < p ∧ p.Prime := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, by omega, hp2⟩
  set p := Nat.find hex with hpdef
  have hpspec := Nat.find_spec hex
  have hmin : ∀ k, n < k → k < p → ¬ k.Prime := fun k hk hkp hpr =>
    Nat.find_min hex hkp ⟨hk, hpr⟩
  obtain ⟨q, hq, hq1, hq2⟩ := prime_below_5e9
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hnq : n < q := by
    have : (n : ℝ) ≤ x := Nat.floor_le hx0
    have : ((49 * 10 ^ 8 : ℕ) : ℝ) < q := by exact_mod_cast hq1
    push_cast at this
    exact_mod_cast (show (n : ℝ) < q by linarith)
  have hpq : p ≤ q := Nat.find_min' hex ⟨hnq, hq⟩
  have hp5 : p < 5 * 10 ^ 9 := lt_of_le_of_lt hpq hq2
  have hxp : x < (p : ℝ) := by
    have h3 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have h4 : n + 1 ≤ p := hpspec.1
    have : ((n + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h4
    push_cast at this
    linarith
  have hmono := liPV_mono x p (by linarith) hxp.le
  have hpos := li_gt_pi x h1 h2
  have hbt := brent_table p hpspec.2 hp5
  have hcount : primeCount (p : ℝ) = primeCount x + 1 := by
    unfold primeCount
    rw [Nat.floor_natCast, card_least_prime n p hpspec.1 hpspec.2 hmin]
    push_cast; ring
  have hfl : liPV p + 1 / 2 < ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  rw [hcount] at hbt
  linarith

/-- `primeCount x` depends only on `⌊x⌋₊`. -/
lemma primeCount_eq_floor (x : ℝ) : primeCount x = primeCount (⌊x⌋₊ : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]

/-- Reduction of `li_gt_pi` from all reals in `[5·10⁷, 49·10⁸]` to primes `p ≤ 49·10⁸`:
since `primeCount` only jumps at primes and `liPV` is monotone on `[2, ∞)`, positivity of
`liPV p - primeCount p` at every prime `p ≤ 49·10⁸` implies `primeCount x < liPV x` on the
whole real interval. -/
theorem li_gt_pi_of_primes
    (h : ∀ p : ℕ, p.Prime → p ≤ 49 * 10 ^ 8 → primeCount p < liPV p) :
    ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 → primeCount x < liPV x := by
  classical
  intro x h1 h2
  set n := ⌊x⌋₊ with hn
  have h2n : 2 ≤ n := by
    have : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact this
  set S := (Finset.range (n + 1)).filter (fun k => k.Prime) with hSdef
  have hS : S.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  set p := S.max' hS with hpdef
  have hpS : p ∈ S := Finset.max'_mem S hS
  have hp_lt : p < n + 1 := (Finset.mem_filter.mp hpS).1 |> Finset.mem_range.mp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
  have hpn : p ≤ n := by omega
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hpn) hnx
  have hp_le : p ≤ 49 * 10 ^ 8 := by
    have h1' : (p : ℝ) ≤ ((49 * 10 ^ 8 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h1'
  have hEq : S = (Finset.range (p + 1)).filter (fun k => k.Prime) := by
    ext k
    simp only [hSdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkp⟩
      have hkle : k ≤ p := Finset.le_max' S k hkS
      exact ⟨by omega, hkp⟩
    · rintro ⟨hk, hkp⟩
      exact ⟨by omega, hkp⟩
  have hpc : primeCount x = primeCount (p : ℝ) := by
    unfold primeCount
    rw [Nat.floor_natCast, ← hn, ← hSdef, hEq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hmono : liPV (p : ℝ) ≤ liPV x := liPV_mono (p : ℝ) x hp2 hpx
  have hlt : primeCount (p : ℝ) < liPV (p : ℝ) := h p hp_prime hp_le
  linarith

/-- Elementary small-range case of `brent_table`: for every prime `p ≤ 3000`,
`⌊liPV p + 1/2⌋ - π p ≤ 4612`. Proved from `liPV p ≤ 2 + (p - 2) / log 2` and `0.69 < log 2`. -/
theorem brent_table_small : ∀ p : ℕ, p.Prime → p ≤ 3000 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hp3000
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpR : (p : ℝ) ≤ 3000 := by exact_mod_cast hp3000
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hii : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume (2 : ℝ) (p : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hp2] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1])
    · intro t ht
      rw [Set.uIcc_of_le hp2] at ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have hint : (∫ t in (2 : ℝ)..(p : ℝ), 1 / log t) ≤ ((p : ℝ) - 2) * (100 / 69 : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on hp2 hii
      (intervalIntegrable_const (c := (100 / 69 : ℝ)))
      (fun t ht => by
        have ht2 : (2 : ℝ) ≤ t := ht.1
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
        have hlt0 : (69 / 100 : ℝ) < Real.log t := lt_of_lt_of_le hlog2 hlt
        calc 1 / Real.log t ≤ 1 / (69 / 100 : ℝ) :=
              one_div_le_one_div_of_le (by norm_num) hlt0.le
          _ = (100 / 69 : ℝ) := by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hli : liPV (p : ℝ) ≤ 2 + ((p : ℝ) - 2) * (100 / 69 : ℝ) := by
    rw [liPV_eq_add hp2]
    linarith [liPV_two_le.2]
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hpc0 : (0 : ℝ) ≤ primeCount (p : ℝ) := by
    unfold primeCount
    exact Nat.cast_nonneg _
  linarith

end

end LeanLab.BS2022GRH.BrentRangeS63

#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_mono
#print axioms LeanLab.BS2022GRH.BrentRangeS63.card_least_prime
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_range_glue
#print axioms LeanLab.BS2022GRH.BrentRangeS63.prime_below_5e9
#print axioms LeanLab.BS2022GRH.BrentRangeS63.primeCount_eq_floor
#print axioms LeanLab.BS2022GRH.BrentRangeS63.li_gt_pi_of_primes
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_table_small
#print axioms LeanLab.BS2022GRH.BrentRangeS63.primeCount_natCast_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.intervalIntegrable_inv_log_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.integral_inv_log_le_div_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.exp_eight_lt_3000_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.log_3000_ge_eight_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_le_upto_3000_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_le_split_3000_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_table_le_3000_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.primeCount_ge_chebyshev_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_table_3000_12000_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.two_le_two_pow_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.log_two_pow_ge_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_le_add_from_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_pow2_le_dyadic_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_le_dyadic_interp_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_dyadic_block_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.two_pow_le_of_lt_succ_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.succ_le_two_pow_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.two_mul_succ_le_two_pow_t12698
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_table_3000_116000_t12698
