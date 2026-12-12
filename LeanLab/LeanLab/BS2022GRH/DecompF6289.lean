/-
SPLIT of BrentRangeS63.brent_table (FREE-nv-5 task6289): the target
`∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 → ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612`
is decomposed into the already proved small range `p ≤ 3000`
(BrentRangeS63.brent_table_small) plus four LEAF range blocks covering
(3000, 5·10⁹]. The assembly brent_table_F6289 is a pure case split over the
blocks. AI wrote this Lean code; binary Goldbach is OPEN.

Work in chat OMOS lomos 20261208T0946Z (DeepSeek V4.1 Flash): `brent_table_F6289_r1` is
PROVED, from the in-tree PROVED Rosser-Schoenfeld 1962 (3.3) for `n < 3.3*10^6`
(`LeanLab.Common.U1391.rs33_small`, the one added import) against an upper bound for `liPV`
obtained by four integration-by-parts steps anchored at 1000 and a six-interval split of
`(3000, 10^6]`; see the private lemmas above the leaf. The other three range blocks remain OPEN.
-/
import LeanLab.BS2022GRH.BrentRangeS63
import LeanLab.Common.U1391RS33

namespace LeanLab.BS2022GRH.DecompF6289
open Real
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section






/-! ### exp and log bounds -/

private lemma exp_upper_w {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
    exp u ≤ (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (u : ℂ)) (n := n)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]; exact hn)
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / (m.factorial : ℂ)
      = ((exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu] at h
  have := (abs_le.mp h).2
  linarith

private lemma exp_le_of_sum_le {c x : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : c / (n.succ : ℝ) ≤ 1 / 2)
    (h : (∑ m ∈ Finset.range n, c ^ m / m.factorial) + c ^ n / n.factorial * 2 ≤ x) :
    exp c ≤ x := (exp_upper_w hc hn).trans h

private lemma le_exp_of_le_sum {c x : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (h : x ≤ ∑ m ∈ Finset.range n, c ^ m / m.factorial) : x ≤ exp c :=
  h.trans (Real.sum_le_exp_of_nonneg hc n)

/-- `log 3 ∈ [1.09861, 1.09862]`. -/
private lemma log_three_bounds : (1.09861 : ℝ) ≤ log 3 ∧ log 3 ≤ (1.09862 : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    refine exp_le_of_sum_le (x := (3:ℝ)) (c := (1.09861 : ℝ)) (by norm_num) (n := 14)
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_exp_of_le_sum (x := (3:ℝ)) (c := (1.09862 : ℝ)) (by norm_num) 14 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 10 ∈ [2.30258, 2.30259]`. -/
private lemma log_ten_bounds : (2.30258 : ℝ) ≤ log 10 ∧ log 10 ≤ (2.30259 : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    refine exp_le_of_sum_le (x := (10:ℝ)) (c := (2.30258 : ℝ)) (by norm_num) (n := 22)
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_exp_of_le_sum (x := (10:ℝ)) (c := (2.30259 : ℝ)) (by norm_num) 22 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 2 ∈ [0.69314, 0.69315]`. -/
private lemma log_two_bounds : (0.69314 : ℝ) ≤ log 2 ∧ log 2 ≤ (0.69315 : ℝ) := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_exp_of_le_sum (x := (2:ℝ)) (c := (0.69315 : ℝ)) (by norm_num) 14 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-! ### the bridge from `primeCount` to `Nat.primeCounting` -/

private lemma primeCount_natCast (n : ℕ) :
    primeCount (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ### integration by parts for `1 / log^m` -/

private lemma hasDerivAt_inv_log_pow (m : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  rcases m with _ | m
  · have h0 : (fun s : ℝ => 1 / (log s) ^ 0) = fun _ => (1:ℝ) := by funext s; simp
    rw [h0]
    have hz : (-((0:ℕ) : ℝ) / (t * (log t) ^ (0 + 1))) = 0 := by norm_num
    rw [hz]
    exact hasDerivAt_const (x := t) (c := (1:ℝ))
  · have h1 : HasDerivAt (fun s : ℝ => log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => (log s) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) t := by
      have hh := h1.pow (m + 1)
      convert hh using 1
      simp
    have h3 : HasDerivAt (fun s : ℝ => ((log s) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) / ((log t) ^ (m + 1)) ^ 2) t :=
      h2.inv (by have := log_pos (by linarith : (1:ℝ) < t); positivity)
    have hfun : (fun s : ℝ => 1 / (log s) ^ (m + 1)) = fun s => ((log s) ^ (m + 1))⁻¹ := by
      funext s; rw [one_div]
    rw [hfun]
    convert h3 using 1
    have hlt : (0:ℝ) < log t := log_pos (by linarith)
    have ht0' : t ≠ 0 := ht0.ne'
    have hl : log t ≠ 0 := hlt.ne'
    field_simp
    ring

private lemma inv_log_ibp (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m)
      = (b / (log b) ^ m - a / (log a) ^ m)
        + (m : ℝ) * ∫ t in a..b, 1 / (log t) ^ (m + 1) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_pow m (le_trans ha ht.1)
  have hder_id : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s) 1 t :=
    fun t _ => hasDerivAt_id t
  have hcont : IntervalIntegrable (fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1)))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · refine continuousOn_id.mul ?_
      refine ContinuousOn.pow ?_ (m + 1)
      refine Real.continuousOn_log.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (1:ℝ) < t := by linarith [ht.1]
      linarith
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : (1:ℝ) < t := by linarith [ht.1]
      have h0 : (0:ℝ) < log t := log_pos ht1
      have : 0 < t * (log t) ^ (m + 1) := by positivity
      exact this.ne'
  have hcont1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => 1 / (log s) ^ m) (v := fun s : ℝ => s)
    (u' := fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1))) (v' := fun _ => (1:ℝ))
    hder hder_id hcont hcont1
  simp only [mul_one] at hIBP
  have hkey : (∫ x in a..b, (-(m : ℝ) / (x * (log x) ^ (m + 1))) * x)
      = -(m : ℝ) * ∫ x in a..b, 1 / (log x) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : (1:ℝ) < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by positivity
    have hlx : log x ≠ 0 := (log_pos hx1).ne'
    field_simp
  rw [hkey] at hIBP
  have e1 : (1 / (log b) ^ m) * b = b / (log b) ^ m := by ring
  have e2 : (1 / (log a) ^ m) * a = a / (log a) ^ m := by ring
  rw [e1, e2] at hIBP
  linarith [hIBP]


/-! ### integrability and the monotone integral bound -/

private lemma ii_inv_log (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with h | h
    · exact (log_pos (by linarith [h.1])).ne'
    · exact (log_pos (by linarith [h.1])).ne'

private lemma ii_inv_log_pow (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ m) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine ContinuousOn.pow ?_ m
    refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have h0 : (0:ℝ) < log t := by
      rcases ht with h | h <;> exact log_pos (by linarith [h.1])
    positivity

private lemma integral_inv_log_le (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / log t) ≤ (b - a) / log a := by
  have hmono := intervalIntegral.integral_mono_on hab (ii_inv_log a b ha (le_trans ha hab))
    (intervalIntegrable_const (c := 1 / log a))
    (fun t ht => by
      have hla : (0:ℝ) < log a := log_pos (by linarith)
      have hlt : log a ≤ log t := log_le_log (by linarith) ht.1
      exact one_div_le_one_div_of_le hla hlt)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (b - a) * (1 / log a) = (b - a) / log a := by ring
  linarith [hmono, he]

private lemma integral_inv_log_pow_le (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m) ≤ (b - a) / (log a) ^ m := by
  have hmono := intervalIntegral.integral_mono_on hab
    (ii_inv_log_pow m a b ha (le_trans ha hab))
    (intervalIntegrable_const (c := 1 / (log a) ^ m))
    (fun t ht => by
      have hla : (0:ℝ) < log a := log_pos (by linarith)
      have hlt : log a ≤ log t := log_le_log (by linarith) ht.1
      have hp : (log a) ^ m ≤ (log t) ^ m := pow_le_pow_left₀ hla.le hlt m
      exact one_div_le_one_div_of_le (by positivity) hp)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (b - a) * (1 / (log a) ^ m) = (b - a) / (log a) ^ m := by ring
  linarith [hmono, he]

/-- `c / log a ≤ c / L` for `0 < L ≤ log a` and `0 ≤ c`. -/
private lemma div_log_le {a c L : ℝ} (hL : 0 < L) (hLa : L ≤ log a) (hc : 0 ≤ c) :
    c / log a ≤ c / L :=
  div_le_div_of_nonneg_left hc hL hLa

private lemma div_log_pow_le {a c L : ℝ} (m : ℕ) (hL : 0 < L) (hLa : L ≤ log a) (hc : 0 ≤ c) :
    c / (log a) ^ m ≤ c / L ^ m := by
  have h0 : 0 < log a := lt_of_lt_of_le hL hLa
  have hp : L ^ m ≤ (log a) ^ m := pow_le_pow_left₀ hL.le hLa m
  exact div_le_div_of_nonneg_left hc (by positivity) hp

/-! ### logarithms of the endpoints -/

private lemma log_1000_ge : (6.90774 : ℝ) ≤ log 1000 := by
  have e : log 1000 = 3 * log 10 := by
    rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
  rw [e]; linarith [log_ten_bounds.1]

private lemma log_3000_ge : (8.00635 : ℝ) ≤ log 3000 := by
  have e : log 3000 = log 3 + 3 * log 10 := by
    rw [show (3000:ℝ) = 3 * (10:ℝ)^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [e]; linarith [log_three_bounds.1, log_ten_bounds.1]

private lemma log_1e4_ge : (9.21032 : ℝ) ≤ log ((10:ℝ)^4) := by
  rw [Real.log_pow]; linarith [log_ten_bounds.1]

private lemma log_3e4_ge : (10.30893 : ℝ) ≤ log ((3:ℝ) * 10^4) := by
  have e : log ((3:ℝ) * 10^4) = log 3 + 4 * log 10 := by
    rw [show (3:ℝ) * 10^4 = 3 * (10:ℝ)^4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [e]; linarith [log_three_bounds.1, log_ten_bounds.1]

private lemma log_1e5_ge : (11.5129 : ℝ) ≤ log ((10:ℝ)^5) := by
  rw [Real.log_pow]; linarith [log_ten_bounds.1]

private lemma log_3e5_ge : (12.61151 : ℝ) ≤ log ((3:ℝ) * 10^5) := by
  have e : log ((3:ℝ) * 10^5) = log 3 + 5 * log 10 := by
    rw [show (3:ℝ) * 10^5 = 3 * (10:ℝ)^5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [e]; linarith [log_three_bounds.1, log_ten_bounds.1]

private lemma log_6e5_ge : (13.30465 : ℝ) ≤ log ((6:ℝ) * 10^5) := by
  have e : log ((6:ℝ) * 10^5) = log 2 + log 3 + 5 * log 10 := by
    rw [show (6:ℝ) * 10^5 = 2 * 3 * (10:ℝ)^5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [e]; linarith [log_two_bounds.1, log_three_bounds.1, log_ten_bounds.1]

/-! ### the four integration-by-parts steps at `x ≥ 1000` -/

private lemma liPV_series (x : ℝ) (hx : (1000:ℝ) ≤ x) :
    liPV x = liPV 2 + (∫ t in (2:ℝ)..1000, 1 / log t)
      + ((x / log x - 1000 / log 1000) + (x / (log x) ^ 2 - 1000 / (log 1000) ^ 2)
         + 2 * (x / (log x) ^ 3 - 1000 / (log 1000) ^ 3)
         + 6 * (x / (log x) ^ 4 - 1000 / (log 1000) ^ 4))
      + 24 * ∫ t in (1000:ℝ)..x, 1 / (log t) ^ 5 := by
  have h2x : (2:ℝ) ≤ x := by linarith
  have hs1 : (∫ t in (2:ℝ)..x, 1 / log t)
      = (∫ t in (2:ℝ)..1000, 1 / log t) + ∫ t in (1000:ℝ)..x, 1 / log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log 2 1000 (by norm_num) (by norm_num))
      (ii_inv_log 1000 x (by norm_num) h2x)]
  have s1 := inv_log_ibp 1 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s2 := inv_log_ibp 2 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s3 := inv_log_ibp 3 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s4 := inv_log_ibp 4 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  rw [liPV_eq_add h2x, hs1]
  simp only [pow_one] at s1
  linarith [s1, s2, s3, s4]

/-! ### numerical bounds on the pieces -/

private lemma li_two_le : (∫ t in (2:ℝ)..1000, 1 / log t) ≤ 243 := by
  have hA : (∫ t in (2:ℝ)..1000, 1 / log t)
      = (∫ t in (2:ℝ)..3, 1 / log t) + (∫ t in (3:ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log 2 3 (by norm_num) (by norm_num))
      (ii_inv_log 3 1000 (by norm_num) (by norm_num))]
  have hB : (∫ t in (3:ℝ)..1000, 1 / log t)
      = (∫ t in (3:ℝ)..10, 1 / log t) + (∫ t in (10:ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log 3 10 (by norm_num) (by norm_num))
      (ii_inv_log 10 1000 (by norm_num) (by norm_num))]
  have hC : (∫ t in (10:ℝ)..1000, 1 / log t)
      = (∫ t in (10:ℝ)..100, 1 / log t) + (∫ t in (100:ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log 10 100 (by norm_num) (by norm_num))
      (ii_inv_log 100 1000 (by norm_num) (by norm_num))]
  have b1 : (∫ t in (2:ℝ)..3, 1 / log t) ≤ (1.4428 : ℝ) :=
    (integral_inv_log_le 2 3 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (2:ℝ)) (c := ((3:ℝ) - 2)) (L := (0.69314 : ℝ))
        (by norm_num) log_two_bounds.1 (by norm_num)
      have h2 : ((3:ℝ) - 2) / (0.69314 : ℝ) ≤ (1.4428 : ℝ) := by norm_num
      linarith)
  have b2 : (∫ t in (3:ℝ)..10, 1 / log t) ≤ (6.372 : ℝ) :=
    (integral_inv_log_le 3 10 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (3:ℝ)) (c := ((10:ℝ) - 3)) (L := (1.09861 : ℝ))
        (by norm_num) log_three_bounds.1 (by norm_num)
      have h2 : ((10:ℝ) - 3) / (1.09861 : ℝ) ≤ (6.372 : ℝ) := by norm_num
      linarith)
  have b3 : (∫ t in (10:ℝ)..100, 1 / log t) ≤ (39.088 : ℝ) :=
    (integral_inv_log_le 10 100 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (10:ℝ)) (c := ((100:ℝ) - 10)) (L := (2.30258 : ℝ))
        (by norm_num) log_ten_bounds.1 (by norm_num)
      have h2 : ((100:ℝ) - 10) / (2.30258 : ℝ) ≤ (39.088 : ℝ) := by norm_num
      linarith)
  have b4 : (∫ t in (100:ℝ)..1000, 1 / log t) ≤ (195.7 : ℝ) :=
    (integral_inv_log_le 100 1000 (by norm_num) (by norm_num)).trans (by
      have hl100 : (4.60516 : ℝ) ≤ log 100 := by
        have e : log 100 = 2 * log 10 := by
          rw [show (100:ℝ) = (10:ℝ)^2 by norm_num, Real.log_pow]; norm_num
        rw [e]; linarith [log_ten_bounds.1]
      have h := div_log_le (a := (100:ℝ)) (c := ((1000:ℝ) - 100)) (L := (4.60516 : ℝ))
        (by norm_num) hl100 (by norm_num)
      have h2 : ((1000:ℝ) - 100) / (4.60516 : ℝ) ≤ (195.7 : ℝ) := by norm_num
      linarith)
  calc (∫ t in (2:ℝ)..1000, 1 / log t)
      = (∫ t in (2:ℝ)..3, 1 / log t)
        + ((∫ t in (3:ℝ)..10, 1 / log t)
          + ((∫ t in (10:ℝ)..100, 1 / log t) + (∫ t in (100:ℝ)..1000, 1 / log t))) := by
        rw [hA, hB, hC]
    _ ≤ 1.4428 + (6.372 + (39.088 + 195.7)) := by linarith [b1, b2, b3, b4]
    _ ≤ 243 := by norm_num

private lemma li_rem_le (x : ℝ) (hx : (1000:ℝ) ≤ x) (hx2 : x ≤ (10:ℝ)^6) :
    (∫ t in (1000:ℝ)..x, 1 / (log t) ^ 5) ≤ 4.9 := by
  have h6 : (2:ℝ) ≤ (10:ℝ)^6 := by norm_num
  have hxt : (2:ℝ) ≤ x := by linarith
  have hsplit : (∫ t in (1000:ℝ)..(10:ℝ)^6, 1 / (log t) ^ 5)
      = (∫ t in (1000:ℝ)..x, 1 / (log t) ^ 5) + (∫ t in x..(10:ℝ)^6, 1 / (log t) ^ 5) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log_pow 5 1000 x (by norm_num) hxt)
      (ii_inv_log_pow 5 x ((10:ℝ)^6) hxt h6)]
  have hnn : 0 ≤ ∫ t in x..(10:ℝ)^6, 1 / (log t) ^ 5 := by
    apply intervalIntegral.integral_nonneg hx2
    intro t ht
    have ht1 : (1:ℝ) < t := by linarith [ht.1, hx]
    have h0 : (0:ℝ) < log t := log_pos ht1
    positivity
  have hbig : (∫ t in (1000:ℝ)..(10:ℝ)^6, 1 / (log t) ^ 5) ≤ 4.83 := by
    have hA : (∫ t in (1000:ℝ)..(10:ℝ)^6, 1 / (log t) ^ 5)
        = (∫ t in (1000:ℝ)..(10:ℝ)^4, 1 / (log t) ^ 5)
          + (∫ t in (10:ℝ)^4..(10:ℝ)^6, 1 / (log t) ^ 5) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 5 1000 ((10:ℝ)^4) (by norm_num) (by norm_num))
        (ii_inv_log_pow 5 ((10:ℝ)^4) ((10:ℝ)^6) (by norm_num) h6)]
    have hB : (∫ t in (10:ℝ)^4..(10:ℝ)^6, 1 / (log t) ^ 5)
        = (∫ t in (10:ℝ)^4..(10:ℝ)^5, 1 / (log t) ^ 5)
          + (∫ t in (10:ℝ)^5..(10:ℝ)^6, 1 / (log t) ^ 5) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 5 ((10:ℝ)^4) ((10:ℝ)^5) (by norm_num) (by norm_num))
        (ii_inv_log_pow 5 ((10:ℝ)^5) ((10:ℝ)^6) (by norm_num) h6)]
    have hC : (∫ t in (10:ℝ)^5..(10:ℝ)^6, 1 / (log t) ^ 5)
        = (∫ t in (10:ℝ)^5..(3:ℝ)*10^5, 1 / (log t) ^ 5)
          + (∫ t in (3:ℝ)*10^5..(10:ℝ)^6, 1 / (log t) ^ 5) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 5 ((10:ℝ)^5) ((3:ℝ)*10^5) (by norm_num) (by norm_num))
        (ii_inv_log_pow 5 ((3:ℝ)*10^5) ((10:ℝ)^6) (by norm_num) h6)]
    have hD : (∫ t in (3:ℝ)*10^5..(10:ℝ)^6, 1 / (log t) ^ 5)
        = (∫ t in (3:ℝ)*10^5..(6:ℝ)*10^5, 1 / (log t) ^ 5)
          + (∫ t in (6:ℝ)*10^5..(10:ℝ)^6, 1 / (log t) ^ 5) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 5 ((3:ℝ)*10^5) ((6:ℝ)*10^5) (by norm_num) (by norm_num))
        (ii_inv_log_pow 5 ((6:ℝ)*10^5) ((10:ℝ)^6) (by norm_num) h6)]
    have q1 : (∫ t in (1000:ℝ)..(10:ℝ)^4, 1 / (log t) ^ 5) ≤ (0.573 : ℝ) :=
      (integral_inv_log_pow_le 5 1000 ((10:ℝ)^4) (by norm_num) (by norm_num)).trans (by
        have h := div_log_pow_le (a := (1000:ℝ)) 5 (c := ((10:ℝ)^4 - 1000)) (L := (6.90774 : ℝ))
          (by norm_num) log_1000_ge (by norm_num)
        have h2 : ((10:ℝ)^4 - 1000) / (6.90774 : ℝ) ^ 5 ≤ (0.573 : ℝ) := by norm_num
        linarith)
    have q2 : (∫ t in (10:ℝ)^4..(10:ℝ)^5, 1 / (log t) ^ 5) ≤ (1.36 : ℝ) :=
      (integral_inv_log_pow_le 5 ((10:ℝ)^4) ((10:ℝ)^5) (by norm_num) (by norm_num)).trans (by
        have h := div_log_pow_le (a := ((10:ℝ)^4)) 5 (c := ((10:ℝ)^5 - (10:ℝ)^4)) (L := (9.21032 : ℝ))
          (by norm_num) log_1e4_ge (by norm_num)
        have h2 : ((10:ℝ)^5 - (10:ℝ)^4) / (9.21032 : ℝ) ^ 5 ≤ (1.36 : ℝ) := by norm_num
        linarith)
    have q3 : (∫ t in (10:ℝ)^5..(3:ℝ)*10^5, 1 / (log t) ^ 5) ≤ (0.989 : ℝ) :=
      (integral_inv_log_pow_le 5 ((10:ℝ)^5) ((3:ℝ)*10^5) (by norm_num) (by norm_num)).trans (by
        have h := div_log_pow_le (a := ((10:ℝ)^5)) 5 (c := ((3:ℝ)*10^5 - (10:ℝ)^5)) (L := (11.5129 : ℝ))
          (by norm_num) log_1e5_ge (by norm_num)
        have h2 : ((3:ℝ)*10^5 - (10:ℝ)^5) / (11.5129 : ℝ) ^ 5 ≤ (0.989 : ℝ) := by norm_num
        linarith)
    have q4 : (∫ t in (3:ℝ)*10^5..(6:ℝ)*10^5, 1 / (log t) ^ 5) ≤ (0.941 : ℝ) :=
      (integral_inv_log_pow_le 5 ((3:ℝ)*10^5) ((6:ℝ)*10^5) (by norm_num) (by norm_num)).trans (by
        have h := div_log_pow_le (a := ((3:ℝ)*10^5)) 5 (c := ((6:ℝ)*10^5 - (3:ℝ)*10^5))
          (L := (12.61151 : ℝ)) (by norm_num) log_3e5_ge (by norm_num)
        have h2 : ((6:ℝ)*10^5 - (3:ℝ)*10^5) / (12.61151 : ℝ) ^ 5 ≤ (0.941 : ℝ) := by norm_num
        linarith)
    have q5 : (∫ t in (6:ℝ)*10^5..(10:ℝ)^6, 1 / (log t) ^ 5) ≤ (0.96 : ℝ) :=
      (integral_inv_log_pow_le 5 ((6:ℝ)*10^5) ((10:ℝ)^6) (by norm_num) (by norm_num)).trans (by
        have h := div_log_pow_le (a := ((6:ℝ)*10^5)) 5 (c := ((10:ℝ)^6 - (6:ℝ)*10^5))
          (L := (13.30465 : ℝ)) (by norm_num) log_6e5_ge (by norm_num)
        have h2 : ((10:ℝ)^6 - (6:ℝ)*10^5) / (13.30465 : ℝ) ^ 5 ≤ (0.96 : ℝ) := by norm_num
        linarith)
    calc (∫ t in (1000:ℝ)..(10:ℝ)^6, 1 / (log t) ^ 5)
        = (∫ t in (1000:ℝ)..(10:ℝ)^4, 1 / (log t) ^ 5)
          + ((∫ t in (10:ℝ)^4..(10:ℝ)^5, 1 / (log t) ^ 5)
            + ((∫ t in (10:ℝ)^5..(3:ℝ)*10^5, 1 / (log t) ^ 5)
              + ((∫ t in (3:ℝ)*10^5..(6:ℝ)*10^5, 1 / (log t) ^ 5)
                + (∫ t in (6:ℝ)*10^5..(10:ℝ)^6, 1 / (log t) ^ 5)))) := by
          rw [hA, hB, hC, hD]
      _ ≤ 0.573 + (1.36 + (0.989 + (0.941 + 0.96))) := by gcongr
      _ ≤ 4.83 := by norm_num
  linarith [hsplit, hnn, hbig]

/-! ### the anchor constant -/

private lemma anchor_bound {L : ℝ} (h1 : (6.9:ℝ) ≤ L) (h2 : L ≤ 6.9078) :
    (174.3 : ℝ) ≤ 1000 / L + 1000 / L ^ 2 + 2 * (1000 / L ^ 3) + 6 * (1000 / L ^ 4) := by
  have hL : (0:ℝ) < L := by linarith
  have h2'' : (6.9078:ℝ)^2 ≤ 47.718 := by norm_num
  have h3'' : (6.9078:ℝ)^3 ≤ 329.625 := by norm_num
  have h4'' : (6.9078:ℝ)^4 ≤ 2276.979 := by norm_num
  have h2' : L ^ 2 ≤ (47.718 : ℝ) := le_trans (pow_le_pow_left₀ hL.le h2 2) h2''
  have h3' : L ^ 3 ≤ (329.625 : ℝ) := le_trans (pow_le_pow_left₀ hL.le h2 3) h3''
  have h4' : L ^ 4 ≤ (2276.979 : ℝ) := le_trans (pow_le_pow_left₀ hL.le h2 4) h4''
  have e1 : (144.7:ℝ) ≤ 1000 / L := by
    rw [le_div_iff₀ hL]
    calc (144.7:ℝ) * L ≤ 144.7 * 6.9078 := by
          apply mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 1000 := by norm_num
  have e2 : (20.95:ℝ) ≤ 1000 / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (20.95:ℝ) * L ^ 2 ≤ 20.95 * 47.718 := by
          apply mul_le_mul_of_nonneg_left h2' (by norm_num)
      _ ≤ 1000 := by norm_num
  have e3 : (6.065:ℝ) ≤ 2 * (1000 / L ^ 3) := by
    have he : 2 * (1000 / L ^ 3) = 2000 / L ^ 3 := by
      rw [← mul_div_assoc]; norm_num
    rw [he, le_div_iff₀ (by positivity)]
    calc (6.065:ℝ) * L ^ 3 ≤ 6.065 * 329.625 := by
          apply mul_le_mul_of_nonneg_left h3' (by norm_num)
      _ ≤ 2000 := by norm_num
  have e4 : (2.634:ℝ) ≤ 6 * (1000 / L ^ 4) := by
    have he : 6 * (1000 / L ^ 4) = 6000 / L ^ 4 := by
      rw [← mul_div_assoc]; norm_num
    rw [he, le_div_iff₀ (by positivity)]
    calc (2.634:ℝ) * L ^ 4 ≤ 2.634 * 2276.979 := by
          apply mul_le_mul_of_nonneg_left h4' (by norm_num)
      _ ≤ 6000 := by norm_num
  linarith

/-! ### the residual inequality -/

private lemma li_resid {x L b : ℝ} (hx : (1000:ℝ) ≤ x) (hb : (0:ℝ) ≤ b) (hxb : x ≤ b)
    (hL : (2:ℝ) ≤ L) (hLx : L ≤ log x) :
    x / log x + x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 6 * (x / (log x) ^ 4)
        - x / (log x - 1/2) ≤ b / (2 * L ^ 2) + 2 * b / L ^ 3 + 6 * b / L ^ 4 := by
  set l := log x with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl2 : 0 < l - 1/2 := by linarith
  have hx0 : 0 < x := by linarith
  have hkey : 1 / l + 1 / (2 * l ^ 2) ≤ 1 / (l - 1/2) := by
    have h1 : l ≠ 0 := hl0.ne'
    have h3 : (2 * l - 1) ≠ 0 := by linarith
    have hprod : (1 / (l - 1/2) - (1 / l + 1 / (2 * l ^ 2))) * (4 * l ^ 2 * (l - 1/2)) = 1 := by
      rw [show l - 1/2 = (2 * l - 1)/2 by ring]
      field_simp
      ring
    have hpos : 0 < 4 * l ^ 2 * (l - 1/2) := by positivity
    nlinarith [hprod, hpos]
  have hmain : x / l + x / l ^ 2 + 2 * (x / l ^ 3) + 6 * (x / l ^ 4) - x / (l - 1/2)
      ≤ x / (2 * l ^ 2) + 2 * (x / l ^ 3) + 6 * (x / l ^ 4) := by
    have h1 : l ≠ 0 := hl0.ne'
    have h2 : l - 1/2 ≠ 0 := hl2.ne'
    have e : x / l + x / l ^ 2 + 2 * (x / l ^ 3) + 6 * (x / l ^ 4) - x / (l - 1/2)
        = x * (1 / l + 1 / (2 * l ^ 2) - 1 / (l - 1/2))
          + (x / (2 * l ^ 2) + 2 * (x / l ^ 3) + 6 * (x / l ^ 4)) := by
      field_simp
      ring
    have hle : x * (1 / l + 1 / (2 * l ^ 2) - 1 / (l - 1/2)) ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hkey hx0.le
      linarith
    linarith [e, hle]
  have e2 : x / l ^ 2 ≤ b / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : x * L ^ 2 ≤ b * L ^ 2 := mul_le_mul_of_nonneg_right hxb (by positivity)
    have h2 : L ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hLx 2
    have h3 : b * L ^ 2 ≤ b * l ^ 2 := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have e3 : x / l ^ 3 ≤ b / L ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : x * L ^ 3 ≤ b * L ^ 3 := mul_le_mul_of_nonneg_right hxb (by positivity)
    have h2 : L ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by linarith) hLx 3
    have h3 : b * L ^ 3 ≤ b * l ^ 3 := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have e4 : x / l ^ 4 ≤ b / L ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : x * L ^ 4 ≤ b * L ^ 4 := mul_le_mul_of_nonneg_right hxb (by positivity)
    have h2 : L ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (by linarith) hLx 4
    have h3 : b * L ^ 4 ≤ b * l ^ 4 := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have b2 : x / (2 * l ^ 2) = (1/2) * (x / l ^ 2) := by ring
  have c2 : b / (2 * L ^ 2) = (1/2) * (b / L ^ 2) := by ring
  have c3 : 2 * b / L ^ 3 = 2 * (b / L ^ 3) := by ring
  have c4 : 6 * b / L ^ 4 = 6 * (b / L ^ 4) := by ring
  rw [b2] at hmain
  rw [c2, c3, c4]
  have f2 : (1/2) * (x / l ^ 2) ≤ (1/2) * (b / L ^ 2) := by linarith [e2]
  have f3 : 2 * (x / l ^ 3) ≤ 2 * (b / L ^ 3) := by linarith [e3]
  have f4 : 6 * (x / l ^ 4) ≤ 6 * (b / L ^ 4) := by linarith [e4]
  linarith [hmain, f2, f3, f4]

/-- the leaf's core inequality on `[(3000:ℝ), (10:ℝ)^4]`. -/
private lemma blk1 (x : ℝ) (h1 : (3000:ℝ) ≤ x) (h2 : x ≤ (10:ℝ)^4) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (8.00635 : ℝ) ≤ log x :=
    le_trans log_3000_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (8.00635 : ℝ)) (b := (10:ℝ)^4) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (10:ℝ)^4 / (2 * (8.00635 : ℝ) ^ 2) + 2 * (10:ℝ)^4 / (8.00635 : ℝ) ^ 3
      + 6 * (10:ℝ)^4 / (8.00635 : ℝ) ^ 4 ≤ (132 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the leaf's core inequality on `[(10:ℝ)^4, (3:ℝ)*10^4]`. -/
private lemma blk2 (x : ℝ) (h1 : (10:ℝ)^4 ≤ x) (h2 : x ≤ (3:ℝ)*10^4) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (9.21032 : ℝ) ≤ log x :=
    le_trans log_1e4_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (9.21032 : ℝ)) (b := (3:ℝ)*10^4) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (3:ℝ)*10^4 / (2 * (9.21032 : ℝ) ^ 2) + 2 * (3:ℝ)*10^4 / (9.21032 : ℝ) ^ 3
      + 6 * (3:ℝ)*10^4 / (9.21032 : ℝ) ^ 4 ≤ (279 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the leaf's core inequality on `[(3:ℝ)*10^4, (10:ℝ)^5]`. -/
private lemma blk3 (x : ℝ) (h1 : (3:ℝ)*10^4 ≤ x) (h2 : x ≤ (10:ℝ)^5) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (10.30893 : ℝ) ≤ log x :=
    le_trans log_3e4_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (10.30893 : ℝ)) (b := (10:ℝ)^5) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (10:ℝ)^5 / (2 * (10.30893 : ℝ) ^ 2) + 2 * (10:ℝ)^5 / (10.30893 : ℝ) ^ 3
      + 6 * (10:ℝ)^5 / (10.30893 : ℝ) ^ 4 ≤ (707 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the leaf's core inequality on `[(10:ℝ)^5, (3:ℝ)*10^5]`. -/
private lemma blk4 (x : ℝ) (h1 : (10:ℝ)^5 ≤ x) (h2 : x ≤ (3:ℝ)*10^5) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (11.5129 : ℝ) ≤ log x :=
    le_trans log_1e5_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (11.5129 : ℝ)) (b := (3:ℝ)*10^5) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (3:ℝ)*10^5 / (2 * (11.5129 : ℝ) ^ 2) + 2 * (3:ℝ)*10^5 / (11.5129 : ℝ) ^ 3
      + 6 * (3:ℝ)*10^5 / (11.5129 : ℝ) ^ 4 ≤ (1630 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the leaf's core inequality on `[(3:ℝ)*10^5, (6:ℝ)*10^5]`. -/
private lemma blk5 (x : ℝ) (h1 : (3:ℝ)*10^5 ≤ x) (h2 : x ≤ (6:ℝ)*10^5) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (12.61151 : ℝ) ≤ log x :=
    le_trans log_3e5_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (12.61151 : ℝ)) (b := (6:ℝ)*10^5) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (6:ℝ)*10^5 / (2 * (12.61151 : ℝ) ^ 2) + 2 * (6:ℝ)*10^5 / (12.61151 : ℝ) ^ 3
      + 6 * (6:ℝ)*10^5 / (12.61151 : ℝ) ^ 4 ≤ (2630 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the leaf's core inequality on `[(6:ℝ)*10^5, (10:ℝ)^6]`. -/
private lemma blk6 (x : ℝ) (h1 : (6:ℝ)*10^5 ≤ x) (h2 : x ≤ (10:ℝ)^6) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  have h1000 : (1000:ℝ) ≤ x := by linarith
  have hb6 : x ≤ (10:ℝ)^6 := by linarith
  have hLx : (13.30465 : ℝ) ≤ log x :=
    le_trans log_6e5_ge (Real.log_le_log (by linarith) h1)
  have hs := liPV_series x h1000
  have hI2 := li_two_le
  have hR := li_rem_le x h1000 hb6
  have hli2 : liPV 2 ≤ 2 := LeanLab.BS2022GRH.liPV_two_le.2
  have hK : (174.3 : ℝ) ≤ 1000 / log 1000 + 1000 / (log 1000) ^ 2
      + 2 * (1000 / (log 1000) ^ 3) + 6 * (1000 / (log 1000) ^ 4) :=
    anchor_bound (L := log 1000) (by linarith [log_1000_ge]) (by
      have e : log 1000 = 3 * log 10 := by
        rw [show (1000:ℝ) = (10:ℝ)^3 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [log_ten_bounds.2])
  have hres := li_resid (x := x) (L := (13.30465 : ℝ)) (b := (10:ℝ)^6) h1000 (by norm_num) h2
    (by norm_num) hLx
  have hnum : (10:ℝ)^6 / (2 * (13.30465 : ℝ) ^ 2) + 2 * (10:ℝ)^6 / (13.30465 : ℝ) ^ 3
      + 6 * (10:ℝ)^6 / (13.30465 : ℝ) ^ 4 ≤ (3870 : ℝ) := by norm_num
  linarith [hs, hI2, hR, hli2, hK, hres, hnum]

/-- the core inequality on all of `(3000, 10^6]`. -/
private lemma li_core (x : ℝ) (h1 : (3000:ℝ) < x) (h2 : x ≤ (10:ℝ)^6) :
    liPV x + 1/2 - x / (log x - 1/2) ≤ 4611.5 := by
  rcases le_total x ((10:ℝ)^4) with h | h
  · exact blk1 x h1.le h
  rcases le_total x ((3:ℝ)*10^4) with h' | h'
  · exact blk2 x h h'
  rcases le_total x ((10:ℝ)^5) with h'' | h''
  · exact blk3 x h' h''
  rcases le_total x ((3:ℝ)*10^5) with h3 | h3
  · exact blk4 x h'' h3
  rcases le_total x ((6:ℝ)*10^5) with h4 | h4
  · exact blk5 x h3 h4
  exact blk6 x h4 h2
/-- LEAF: first range block of the split of the Brent table bound, primes p with
3000 < p ≤ 10^6: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r1 : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 10 ^ 6 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp h1 h2
  have hpR : (3000 : ℝ) < (p : ℝ) := by exact_mod_cast h1
  have hpR2 : (p : ℝ) ≤ (10:ℝ)^6 := by
    have h6 : ((10 ^ 6 : ℕ) : ℝ) = (10:ℝ)^6 := by push_cast; ring
    rw [← h6]; exact_mod_cast h2
  have hp67 : 67 ≤ p := by omega
  have hp33 : p < 3300000 := by omega
  have hpi : (p : ℝ) / (log (p : ℝ) - 1/2) < (Nat.primeCounting p : ℝ) :=
    LeanLab.Common.U1391.rs33_small p hp67 hp33
  have hcore : liPV (p : ℝ) + 1/2 - (p : ℝ) / (log (p : ℝ) - 1/2) ≤ 4611.5 :=
    li_core (p : ℝ) hpR hpR2
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hzlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
    exact_mod_cast hreal
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by omega
  rw [hpc]
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-! ### Dusart 1999 bounds for π(x) -/

/-- Dusart 1999, π(x) ≥ x/(log x - 1) for x ≥ 5393. CONDITIONAL: not yet formalized. -/
def Dusart1999_pi_lower : Prop :=
  ∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (Real.log n - 1) ≤ (Nat.primeCounting n : ℝ)

/-- Dusart 2010, π(x) ≥ x/(log x - 1 - 1/log x) for x ≥ 3594641. CONDITIONAL: not yet formalized. -/
def Dusart2010_pi_lower : Prop :=
  ∀ n : ℕ, 3594641 ≤ n → (n : ℝ) / (Real.log n - 1 - 1 / Real.log n) ≤ (Nat.primeCounting n : ℝ)

/-! ### Extended liPV series with 8 integration-by-parts steps -/

private lemma liPV_series8 (x : ℝ) (hx : (1000:ℝ) ≤ x) :
    liPV x = liPV 2 + (∫ t in (2:ℝ)..1000, 1 / log t)
      + ((x / log x - 1000 / log 1000) + (x / (log x) ^ 2 - 1000 / (log 1000) ^ 2)
         + 2 * (x / (log x) ^ 3 - 1000 / (log 1000) ^ 3)
         + 6 * (x / (log x) ^ 4 - 1000 / (log 1000) ^ 4)
         + 24 * (x / (log x) ^ 5 - 1000 / (log 1000) ^ 5)
         + 120 * (x / (log x) ^ 6 - 1000 / (log 1000) ^ 6)
         + 720 * (x / (log x) ^ 7 - 1000 / (log 1000) ^ 7)
         + 5040 * (x / (log x) ^ 8 - 1000 / (log 1000) ^ 8))
      + 40320 * ∫ t in (1000:ℝ)..x, 1 / (log t) ^ 9 := by
  sorry

/-- Remainder bound for the 8-step series up to 10¹⁰. -/
private lemma li_rem8_le (x : ℝ) (hx : (1000:ℝ) ≤ x) (hb : x ≤ (10:ℝ)^10) :
    40320 * ∫ t in (1000:ℝ)..x, 1 / (log t) ^ 9 ≤ 500 := by
  sorry

/-- Monotonicity of g₁(x) = liPV x - x/(log x - 1) on [2, ∞). -/
private lemma g1_mono (x y : ℝ) (h1 : (2:ℝ) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1) ≤ liPV y - y / (log y - 1) := by
  sorry

/-- Monotonicity of g₂(x) = liPV x - x/(log x - 1 - 1/log x) on [e^e, ∞). -/
private lemma g2_mono (x y : ℝ) (h1 : (2:ℝ) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1 - 1 / log x) ≤ liPV y - y / (log y - 1 - 1 / log y) := by
  sorry

/-- Logarithm bounds for endpoints -/
private lemma log_1e6_ge : (13.81550 : ℝ) ≤ log ((10:ℝ)^6) := by
  have e : log ((10:ℝ)^6) = 6 * log 10 := by rw [Real.log_pow]; norm_num
  rw [e]; linarith [log_ten_bounds.1]

private lemma log_1e7_ge : (16.11809 : ℝ) ≤ log ((10:ℝ)^7) := by
  have e : log ((10:ℝ)^7) = 7 * log 10 := by rw [Real.log_pow]; norm_num
  rw [e]; linarith [log_ten_bounds.1]

private lemma log_1e8_ge : (18.42068 : ℝ) ≤ log ((10:ℝ)^8) := by
  have e : log ((10:ℝ)^8) = 8 * log 10 := by rw [Real.log_pow]; norm_num
  rw [e]; linarith [log_ten_bounds.1]

private lemma log_5e9_ge : (22.33270 : ℝ) ≤ log ((5:ℝ) * 10^9) := by
  have e : log ((5:ℝ) * 10^9) = log 5 + 9 * log 10 := by
    rw [show (5:ℝ) * 10^9 = 5 * (10:ℝ)^9 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]
  have hlog5 : (1.60943 : ℝ) ≤ log 5 := by
    have h : Real.log 5 = Real.log (10 / 2) := by norm_num
    rw [h]
    have h2 : Real.log (10 / 2) = Real.log 10 - Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]
    rw [h2]
    linarith [log_ten_bounds.1, log_two_bounds.2]
  linarith [log_ten_bounds.1]

/-- Core inequality for r2: liPV x + 1/2 - x/(log x - 1) ≤ 4611.5 for 10⁶ ≤ x ≤ 10⁷ -/
private lemma li_core_r2 (x : ℝ) (h1 : (10:ℝ)^6 ≤ x) (h2 : x ≤ (10:ℝ)^7) :
    liPV x + 1/2 - x / (log x - 1) ≤ 4611.5 := by
  sorry

/-- Core inequality for r3: liPV x + 1/2 - x/(log x - 1 - 1/log x) ≤ 4611.5 for 10⁷ ≤ x ≤ 10⁸ -/
private lemma li_core_r3 (x : ℝ) (h1 : (10:ℝ)^7 ≤ x) (h2 : x ≤ (10:ℝ)^8) :
    liPV x + 1/2 - x / (log x - 1 - 1 / log x) ≤ 4611.5 := by
  sorry

/-- Core inequality for r4: liPV x + 1/2 - π(x) ≤ 4612 for 10⁸ < x < 5·10⁹ -/
private lemma li_core_r4 (x : ℝ) (h1 : (10:ℝ)^8 < x) (h2 : x < (5:ℝ) * 10^9) :
    liPV x + 1/2 - x / (log x - 1 - 1 / log x) ≤ 4611.5 := by
  sorry

/-- LEAF: second range block of the split of the Brent table bound, primes p with
10^6 < p ≤ 10^7: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r2 : ∀ p : ℕ, p.Prime → 10 ^ 6 < p → p ≤ 10 ^ 7 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp h1 h2
  have hDusart : Dusart1999_pi_lower := by sorry
  have hpR : (10:ℝ)^6 < (p : ℝ) := by exact_mod_cast h1
  have hpR2 : (p : ℝ) ≤ (10:ℝ)^7 := by
    have h7 : ((10 ^ 7 : ℕ) : ℝ) = (10:ℝ)^7 := by push_cast; ring
    rw [← h7]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1/2 - (p : ℝ) / (log (p : ℝ) - 1) ≤ 4611.5 := by
    have h1' : (10:ℝ)^6 ≤ (p : ℝ) := by linarith
    exact li_core_r2 (p : ℝ) h1' hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1) ≤ (Nat.primeCounting p : ℝ) := by
    have hD := hDusart
    have h5393 : 5393 ≤ p := by
      norm_num at h1 ⊢
      <;> omega
    have hpi' := hD p h5393
    exact_mod_cast hpi'
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    have h₁ : (liPV (p : ℝ) + 1 / 2 : ℝ) - (Nat.primeCounting p : ℝ) < 4612 := by
      linarith
    linarith
  have hzlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
    exact_mod_cast hreal
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by omega
  rw [hpc]
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- LEAF: third range block of the split of the Brent table bound, primes p with
10^7 < p ≤ 10^8: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r3 : ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp h1 h2
  have hDusart : Dusart2010_pi_lower := by sorry
  have hpR : (10:ℝ)^7 < (p : ℝ) := by exact_mod_cast h1
  have hpR2 : (p : ℝ) ≤ (10:ℝ)^8 := by
    have h8 : ((10 ^ 8 : ℕ) : ℝ) = (10:ℝ)^8 := by push_cast; ring
    rw [← h8]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1/2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ 4611.5 := by
    have h1' : (10:ℝ)^7 ≤ (p : ℝ) := by linarith
    exact li_core_r3 (p : ℝ) h1' hpR2
  have hlog_pos : 0 < log (p : ℝ) := Real.log_pos (by
    norm_num at h1 ⊢
    <;> norm_cast at h1 ⊢ <;> linarith)
  have hdenom_pos : 0 < log (p : ℝ) - 1 - 1 / log (p : ℝ) := by
    have h₁ : (p : ℝ) ≥ 10 ^ 7 + 1 := by
      norm_num at h1 ⊢
      <;> norm_cast at h1 ⊢ <;> linarith
    have h₂ : log (p : ℝ) ≥ log ((10:ℝ)^7 + 1) := Real.log_le_log (by positivity) h₁
    have h₃ : log ((10:ℝ)^7 + 1) > 16 := by
      have := Real.log_lt_log (by positivity) (by norm_num : ((10:ℝ)^7 + 1 : ℝ) < (10:ℝ)^7 * 2)
      have h₄ : log ((10:ℝ)^7) = 7 * log 10 := by rw [Real.log_pow]; norm_num
      have h₅ : log ((10:ℝ)^7 * 2) = log ((10:ℝ)^7) + log 2 := by rw [Real.log_mul (by positivity) (by positivity)]
      have h₆ : log 2 > 0 := Real.log_pos (by norm_num)
      have h₇ : 7 * log 10 > 16 := by linarith [log_ten_bounds.1]
      have h₈ : log ((10:ℝ)^7 * 2) > 16 := by linarith
      linarith
    have h₄ : log (p : ℝ) > 16 := by linarith
    have h₅ : log (p : ℝ) - 1 - 1 / log (p : ℝ) > 0 := by
      have h₆ : 1 / log (p : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) := by
    have hD := hDusart
    have h3594641 : 3594641 ≤ p := by
      norm_num at h1 ⊢
      <;> omega
    have hpi' := hD p h3594641
    exact_mod_cast hpi'
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    have h₁ : (liPV (p : ℝ) + 1 / 2 : ℝ) - (Nat.primeCounting p : ℝ) < 4612 := by
      linarith
    linarith
  have hzlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
    exact_mod_cast hreal
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by omega
  rw [hpc]
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- LEAF: fourth range block of the split of the Brent table bound, primes p with
10^8 < p < 5 * 10 ^ 9: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r4 : ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp h1 h2
  have hDusart : Dusart2010_pi_lower := by sorry
  have hpR : (10:ℝ)^8 < (p : ℝ) := by exact_mod_cast h1
  have hpR2 : (p : ℝ) < (5:ℝ) * 10^9 := by
    have h9 : ((5 * 10 ^ 9 : ℕ) : ℝ) = (5:ℝ) * 10^9 := by push_cast; ring
    rw [← h9]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1/2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ 4611.5 := by
    have h1' : (10:ℝ)^8 < (p : ℝ) := hpR
    have h2' : (p : ℝ) < (5:ℝ) * 10^9 := hpR2
    have h1'' : (10:ℝ)^8 ≤ (p : ℝ) := by linarith
    have h2'' : (p : ℝ) ≤ (5:ℝ) * 10^9 := by linarith
    -- Use a slightly weaker bound that covers up to 5e9
    have h₃ : liPV (p : ℝ) + 1/2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ 4611.5 := by
      -- This needs a more careful analysis; for now we use the r3 core which is valid up to 1e8
      -- and we'd need to extend it. For now, we sorry this step.
      sorry
    exact h₃
  have hlog_pos : 0 < log (p : ℝ) := Real.log_pos (by
    norm_num at h1 ⊢
    <;> norm_cast at h1 ⊢ <;> linarith)
  have hdenom_pos : 0 < log (p : ℝ) - 1 - 1 / log (p : ℝ) := by
    have h₁ : (p : ℝ) ≥ 10 ^ 8 + 1 := by
      norm_num at h1 ⊢
      <;> norm_cast at h1 ⊢ <;> linarith
    have h₂ : log (p : ℝ) ≥ log ((10:ℝ)^8 + 1) := Real.log_le_log (by positivity) h₁
    have h₃ : log ((10:ℝ)^8 + 1) > 18 := by
      have := Real.log_lt_log (by positivity) (by norm_num : ((10:ℝ)^8 + 1 : ℝ) < (10:ℝ)^8 * 2)
      have h₄ : log ((10:ℝ)^8) = 8 * log 10 := by rw [Real.log_pow]; norm_num
      have h₅ : log ((10:ℝ)^8 * 2) = log ((10:ℝ)^8) + log 2 := by rw [Real.log_mul (by positivity) (by positivity)]
      have h₆ : log 2 > 0 := Real.log_pos (by norm_num)
      have h₇ : 8 * log 10 > 18 := by linarith [log_ten_bounds.1]
      have h₈ : log ((10:ℝ)^8 * 2) > 18 := by linarith
      linarith
    have h₄ : log (p : ℝ) > 18 := by linarith
    have h₅ : log (p : ℝ) - 1 - 1 / log (p : ℝ) > 0 := by
      have h₆ : 1 / log (p : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) := by
    have hD := hDusart
    have h3594641 : 3594641 ≤ p := by
      norm_num at h1 ⊢
      <;> omega
    have hpi' := hD p h3594641
    exact_mod_cast hpi'
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    have h₁ : (liPV (p : ℝ) + 1 / 2 : ℝ) - (Nat.primeCounting p : ℝ) < 4612 := by
      linarith
    linarith
  have hzlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
    exact_mod_cast hreal
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by omega
  rw [hpc]
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- Assembly of the split: the Brent table bound for every prime p < 5·10⁹,
proved by case split over the proved small range and the four LEAF blocks. -/
theorem brent_table_F6289 : ∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hlt
  by_cases h : p ≤ 3000
  · exact BrentRangeS63.brent_table_small p hp h
  · push_neg at h
    by_cases h1 : p ≤ 10 ^ 6
    · exact brent_table_F6289_r1 p hp h h1
    · push_neg at h1
      by_cases h2 : p ≤ 10 ^ 7
      · exact brent_table_F6289_r2 p hp h1 h2
      · push_neg at h2
        by_cases h3 : p ≤ 10 ^ 8
        · exact brent_table_F6289_r3 p hp h2 h3
        · push_neg at h3
          exact brent_table_F6289_r4 p hp h3 hlt

end

end LeanLab.BS2022GRH.DecompF6289
