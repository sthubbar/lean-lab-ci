/-
task8572: displacement of the FREE task8572 work out of BS2022GRH/DecompF6289.lean.

The rejected branch free-or-1/task8572 added, inside the existing file
LeanLab/LeanLab/BS2022GRH/DecompF6289.lean, two `def ... : Prop` markers, seven private
lemmas with open bodies, four closed endpoint log lemmas, and new proof bodies for the three
open LEAF blocks `brent_table_F6289_r2`, `brent_table_F6289_r3` and `brent_table_F6289_r4`.
That file sits on main with three sorries, and the branch would have carried it to eleven,
which the lab gate reports as an existing file gaining a sorry. This repair keeps main's
version of that file whole, so no existing statement moves and no existing file gains a
sorry, and the branch's new material lands here instead.

The decomposition is kept as it was cut, with three corrections, all of them leaves the
branch cut false. Two LEAF theorems carry the branch's open bodies: the two Dusart explicit
bounds for `pi`. Both elastic comparisons, the eight step series, its remainder bound and
the two core inequalities r2 and r3 are PROVED below, and the second and third range blocks
are restated as `*_of_leaves` and PROVED from the leaves, so that leaf set is shown to be
sufficient for the step it was cut for.

The two Dusart leaves are WALLED: no in-tree statement has their strength. The in-tree
explicit lower bound is Rosser-Schoenfeld 1962 (3.3), `pi n > n / (log n - 1 / 2)`
(`LeanLab.Common.U1391.RS33Body`), which is WEAKER than either Dusart bound: since
`log n - 1 < log n - 1 / 2`, `n / (log n - 1 / 2) < n / (log n - 1)`, so (3.3) does not
imply `dusart1999_pi_lower` (an attempt to reduce it through `rs33_of_rs1975` was made and
reverted for exactly this direction error). The in-tree Riesel-Vaughan Lemma 6 (i),
`lemma6i_of_rs_dusart`, gives `pi x > x/log x + 0.9911 x/log^2 x` for `log x >= 17`, whose
`1/log^2` coefficient 0.9911 is below the 1 of `x / (log x - 1)`; the theta bound
`RS1975Cor2Thm7` gives coefficient at most 1 - 1/40 = 0.975; and `DusartThm52k2`, the
two-sided `|theta t - t| <= 0.01 t / log^2 t` for `t >= 7.7 * 10^9`, is an error term of
order `t/log^2 t` whose partial summation cannot give `x/(log x - 1)` on
`[3594641, 7.7 * 10^9)`. Both leaves therefore stay cited from the papers.

The three refutations. `li_core_r4` is false (below); and both elastic comparisons
`g1_mono` and `g2_mono` were cut with the hypothesis `2 <= x`, which is false, because the
comparison term has a pole inside `[2, inf)`. `liPV` is finite there, so the difference goes
off to `-inf` just past the pole while it is finite just before it. At the poles themselves,
`exp 1` for the first and `exp phi` for the second, `phi` the golden ratio, the left side
passes through `+7.4 * 10^6` and back. `g1_mono` is proved here on `[3, inf)` from the
in-tree `liPV_hasDeriv`, and `g2_mono` is proved here on `[exp (exp 1), inf)`, which is what
the branch's own doc comments said before the statements dropped it.

The fourth core inequality is NOT carried, because it is false as the branch cut it.
`li_core_r4` claimed `liPV x + 1/2 - x / (log x - 1 - 1 / log x) <= 4611.5` on
`(10^8, 5*10^9)`, but the inequality holds only up to `x = 10^8` itself, where the left side
is 3962.06; at `x = 10^9` it is 23342.4 and at `x = 5*10^9` it is 83861.5. Those are 30 digit
mpmath values, cross-checked against the known `li(10^8) - pi(10^8) = 754.37545` and
`li(10^9) - pi(10^9) = 1700.957`. The fourth range block therefore cannot be reached from the
Dusart 2010 lower bound at all, not merely with more work, and its proof body is carried here
only as `brent_table_F6289_r4_of_core`, conditional on the core inequality it would need.
The range block itself, `brent_table_F6289_r4` on main, stays open.

Two of the branch's additions are not carried. The `def Dusart1999_pi_lower : Prop` and
`def Dusart2010_pi_lower : Prop` markers, which no statement used and which the lab rules do
not allow a new module to add, are replaced by the two LEAF theorems with the same
statements. The four endpoint log lemmas (`log_1e6_ge`, `log_1e7_ge`, `log_1e8_ge`,
`log_5e9_ge`) are dropped: their only in-tree support, `log_ten_bounds` and the exp series
toolkit that proves it, is private inside DecompF6289 and cannot be named from a new module,
and Mathlib 4.35 has no bound on log 10. They are four lines each to redo next to a proof
that wants them.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV

namespace LeanLab.BS2022GRH

namespace DecompF6289Task8572

open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Filter Topology

noncomputable section

/-! ### The bridge from `primeCount` to `Nat.primeCounting` -/

/-- `primeCount` at a natural number is `Nat.primeCounting` there. The same bridge,
`primeCount_natCast`, is private inside `LeanLab.BS2022GRH.DecompF6289`, so it is restated
here rather than imported. -/
private lemma primeCount_natCast (n : ℕ) :
    primeCount (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ### Dusart explicit lower bounds for `pi` -/

/-- LEAF: Dusart 1999, `pi x >= x / (log x - 1)` for `x >= 5393` at integers. This is the
lower bound the second range block of the Brent table split needs, and it is cited from the
paper, not in the tree. -/
theorem dusart1999_pi_lower :
    ∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: Dusart 2010, `pi x >= x / (log x - 1 - 1 / log x)` for `x >= 3594641` at
integers, the sharper lower bound the third and fourth range blocks need. Cited from the
paper, not in the tree. -/
theorem dusart2010_pi_lower :
    ∀ n : ℕ, 3594641 ≤ n →
      (n : ℝ) / (log (n : ℝ) - 1 - 1 / log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-! ### The eight step `liPV` series -/

/-! #### integration by parts helpers (copied from DecompF6289, which keeps them private) -/

private lemma hasDerivAt_inv_log_pow' (m : ℕ) {t : ℝ} (ht : 2 ≤ t) :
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

private lemma inv_log_ibp' (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m)
      = (b / (log b) ^ m - a / (log a) ^ m)
        + (m : ℝ) * ∫ t in a..b, 1 / (log t) ^ (m + 1) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_pow' m (le_trans ha ht.1)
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

private lemma ii_inv_log' (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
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

private lemma ii_inv_log_pow' (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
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
    exact pow_ne_zero m h0.ne'

/-- LEAF: the eight step integration by parts expansion of `liPV` anchored at 1000, the
in-tree `liPV_series` carried four steps further, with the `8!` remainder. -/
theorem liPV_series8 (x : ℝ) (hx : (1000 : ℝ) ≤ x) :
    liPV x = liPV 2 + (∫ t in (2 : ℝ)..1000, 1 / log t)
      + ((x / log x - 1000 / log 1000) + (x / (log x) ^ 2 - 1000 / (log 1000) ^ 2)
         + 2 * (x / (log x) ^ 3 - 1000 / (log 1000) ^ 3)
         + 6 * (x / (log x) ^ 4 - 1000 / (log 1000) ^ 4)
         + 24 * (x / (log x) ^ 5 - 1000 / (log 1000) ^ 5)
         + 120 * (x / (log x) ^ 6 - 1000 / (log 1000) ^ 6)
         + 720 * (x / (log x) ^ 7 - 1000 / (log 1000) ^ 7)
         + 5040 * (x / (log x) ^ 8 - 1000 / (log 1000) ^ 8))
      + 40320 * ∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9 := by
  have h2x : (2:ℝ) ≤ x := by linarith
  have hs1 : (∫ t in (2:ℝ)..x, 1 / log t)
      = (∫ t in (2:ℝ)..1000, 1 / log t) + ∫ t in (1000:ℝ)..x, 1 / log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log' 2 1000 (by norm_num) (by norm_num))
      (ii_inv_log' 1000 x (by norm_num) h2x)]
  have s1 := inv_log_ibp' 1 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s2 := inv_log_ibp' 2 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s3 := inv_log_ibp' 3 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s4 := inv_log_ibp' 4 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s5 := inv_log_ibp' 5 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s6 := inv_log_ibp' 6 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s7 := inv_log_ibp' 7 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s8 := inv_log_ibp' 8 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  rw [liPV_eq_add h2x, hs1]
  simp only [pow_one] at s1
  linarith [s1, s2, s3, s4, s5, s6, s7, s8]

/-- `exp u` is at most its Taylor polynomial of degree `n - 1` plus twice the next term,
when `u / (n + 1) ≤ 1/2` (Mathlib `Complex.exp_bound'`). -/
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

/-- `log 10 ≥ 2.30258`, from the exp Taylor bound at `n = 22`. -/
private lemma log_ten_lower : (2.30258 : ℝ) ≤ log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  refine exp_le_of_sum_le (x := (10 : ℝ)) (c := (2.30258 : ℝ)) (by norm_num) (n := 22)
    (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 10 ≤ 2.30259`, from the exp Taylor series lower bound at `n = 22`. -/
private lemma log_ten_upper : log 10 ≤ (2.30259 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_exp_of_le_sum (x := (10 : ℝ)) (c := (2.30259 : ℝ)) (by norm_num) 22 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 3 ≥ 1.09861`, from the exp Taylor bound at `n = 14`. -/
private lemma log_three_lower : (1.09861 : ℝ) ≤ log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  refine exp_le_of_sum_le (x := (3 : ℝ)) (c := (1.09861 : ℝ)) (by norm_num) (n := 14)
    (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `∫ 1/log^m` is interval integrable above two. -/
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
    have h0 : (0 : ℝ) < log t := by
      rcases ht with h | h <;> exact log_pos (by linarith [h.1])
    positivity

/-- On `[a, b]` with `2 ≤ a ≤ b`, `∫ 1/log^m` is at most `(b - a) / log^m a`, by monotonicity. -/
private lemma integral_inv_log_pow_le (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m) ≤ (b - a) / (log a) ^ m := by
  have hmono := intervalIntegral.integral_mono_on hab
    (ii_inv_log_pow m a b ha (le_trans ha hab))
    (intervalIntegrable_const (c := 1 / (log a) ^ m))
    (fun t ht => by
      have hla : (0 : ℝ) < log a := log_pos (by linarith)
      have hlt : log a ≤ log t := log_le_log (by linarith) ht.1
      have hp : (log a) ^ m ≤ (log t) ^ m := pow_le_pow_left₀ hla.le hlt m
      exact one_div_le_one_div_of_le (by positivity) hp)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (b - a) * (1 / (log a) ^ m) = (b - a) / (log a) ^ m := by ring
  linarith [hmono, he]

/-- `c / log^m a ≤ c / L^m` for `0 < L ≤ log a` and `0 ≤ c`. -/
private lemma div_log_pow_le {a c L : ℝ} (m : ℕ) (hL : 0 < L) (hLa : L ≤ log a) (hc : 0 ≤ c) :
    c / (log a) ^ m ≤ c / L ^ m := by
  have h0 : 0 < log a := lt_of_lt_of_le hL hLa
  have hp : L ^ m ≤ (log a) ^ m := pow_le_pow_left₀ hL.le hLa m
  exact div_le_div_of_nonneg_left hc (by positivity) hp

/-- On `[a, b]` with `2 ≤ a ≤ b`, `∫ 1/log` is at most `(b - a) / log a`. -/
private lemma integral_inv_log_le (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / log t) ≤ (b - a) / log a := by
  have hmono := intervalIntegral.integral_mono_on hab (ii_inv_log' a b ha (le_trans ha hab))
    (intervalIntegrable_const (c := 1 / log a))
    (fun t ht => by
      have hla : (0 : ℝ) < log a := log_pos (by linarith)
      have hlt : log a ≤ log t := log_le_log (by linarith) ht.1
      exact one_div_le_one_div_of_le hla hlt)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have he : (b - a) * (1 / log a) = (b - a) / log a := by ring
  linarith [hmono, he]

/-- `c / log a ≤ c / L` for `0 < L ≤ log a` and `0 ≤ c`. -/
private lemma div_log_le {a c L : ℝ} (hL : 0 < L) (hLa : L ≤ log a) (hc : 0 ≤ c) :
    c / log a ≤ c / L :=
  div_le_div_of_nonneg_left hc hL hLa

/-- `∫_2^1000 dt / log t ≤ 243`, splitting at 3, 10 and 100. The in-tree `DecompF6289.li_two_le`
is private there, so it is restated here with the same numbers. -/
private lemma li_two_le : (∫ t in (2 : ℝ)..1000, 1 / log t) ≤ 243 := by
  have hA : (∫ t in (2 : ℝ)..1000, 1 / log t)
      = (∫ t in (2 : ℝ)..3, 1 / log t) + (∫ t in (3 : ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log' 2 3 (by norm_num) (by norm_num))
      (ii_inv_log' 3 1000 (by norm_num) (by norm_num))]
  have hB : (∫ t in (3 : ℝ)..1000, 1 / log t)
      = (∫ t in (3 : ℝ)..10, 1 / log t) + (∫ t in (10 : ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log' 3 10 (by norm_num) (by norm_num))
      (ii_inv_log' 10 1000 (by norm_num) (by norm_num))]
  have hC : (∫ t in (10 : ℝ)..1000, 1 / log t)
      = (∫ t in (10 : ℝ)..100, 1 / log t) + (∫ t in (100 : ℝ)..1000, 1 / log t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log' 10 100 (by norm_num) (by norm_num))
      (ii_inv_log' 100 1000 (by norm_num) (by norm_num))]
  have b1 : (∫ t in (2 : ℝ)..3, 1 / log t) ≤ (1.4428 : ℝ) :=
    (integral_inv_log_le 2 3 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (2 : ℝ)) (c := ((3 : ℝ) - 2)) (L := (0.69314 : ℝ))
        (by norm_num) (by linarith [Real.log_two_gt_d9]) (by norm_num)
      have h2 : ((3 : ℝ) - 2) / (0.69314 : ℝ) ≤ (1.4428 : ℝ) := by norm_num
      linarith)
  have b2 : (∫ t in (3 : ℝ)..10, 1 / log t) ≤ (6.372 : ℝ) :=
    (integral_inv_log_le 3 10 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (3 : ℝ)) (c := ((10 : ℝ) - 3)) (L := (1.09861 : ℝ))
        (by norm_num) log_three_lower (by norm_num)
      have h2 : ((10 : ℝ) - 3) / (1.09861 : ℝ) ≤ (6.372 : ℝ) := by norm_num
      linarith)
  have b3 : (∫ t in (10 : ℝ)..100, 1 / log t) ≤ (39.088 : ℝ) :=
    (integral_inv_log_le 10 100 (by norm_num) (by norm_num)).trans (by
      have h := div_log_le (a := (10 : ℝ)) (c := ((100 : ℝ) - 10)) (L := (2.30258 : ℝ))
        (by norm_num) log_ten_lower (by norm_num)
      have h2 : ((100 : ℝ) - 10) / (2.30258 : ℝ) ≤ (39.088 : ℝ) := by norm_num
      linarith)
  have b4 : (∫ t in (100 : ℝ)..1000, 1 / log t) ≤ (195.7 : ℝ) :=
    (integral_inv_log_le 100 1000 (by norm_num) (by norm_num)).trans (by
      have hl100 : (4.60516 : ℝ) ≤ log 100 := by
        have e : log 100 = 2 * log 10 := by
          rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [e]; linarith [log_ten_lower]
      have h := div_log_le (a := (100 : ℝ)) (c := ((1000 : ℝ) - 100)) (L := (4.60516 : ℝ))
        (by norm_num) hl100 (by norm_num)
      have h2 : ((1000 : ℝ) - 100) / (4.60516 : ℝ) ≤ (195.7 : ℝ) := by norm_num
      linarith)
  calc (∫ t in (2 : ℝ)..1000, 1 / log t)
      = (∫ t in (2 : ℝ)..3, 1 / log t)
        + ((∫ t in (3 : ℝ)..10, 1 / log t)
          + ((∫ t in (10 : ℝ)..100, 1 / log t) + (∫ t in (100 : ℝ)..1000, 1 / log t))) := by
        rw [hA, hB, hC]
    _ ≤ 1.4428 + (6.372 + (39.088 + 195.7)) := by linarith [b1, b2, b3, b4]
    _ ≤ 243 := by norm_num

/-- The eight step remainder is at most 500 up to `10^10`. PROVED: the integral is at most
0.0124 on the whole range by splitting `[1000, 10^10]` into 19 intervals whose left
endpoints are `10^k` and `m * 10^k` (`m` in `{2, 4, 5, 8}`) for `k` in `{7, 8, 9}`, bounding
each by `(b - a) / log^9 a` and using the explicit log lower bounds from `log_ten_lower`
and `Real.log_two_gt_d9`. Then `40320 * 0.0124 = 499.968 ≤ 500`. -/
theorem li_rem8_le (x : ℝ) (hx : (1000 : ℝ) ≤ x) (hb : x ≤ (10 : ℝ) ^ 10) :
    40320 * ∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9 ≤ 500 := by
  have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
  have hxt : (2 : ℝ) ≤ x := by linarith
  have hsplit : (∫ t in (1000 : ℝ)..(10 : ℝ) ^ 10, 1 / (log t) ^ 9)
      = (∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9)
        + (∫ t in x..(10 : ℝ) ^ 10, 1 / (log t) ^ 9) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log_pow 9 (1000 : ℝ) x (by norm_num) hxt)
      (ii_inv_log_pow 9 x ((10 : ℝ) ^ 10) hxt h2)]
  have hnn : 0 ≤ ∫ t in x..(10 : ℝ) ^ 10, 1 / (log t) ^ 9 := by
    apply intervalIntegral.integral_nonneg hb
    intro t ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1, hx]
    have h0 : (0 : ℝ) < log t := log_pos ht1
    positivity
  have hbig : (∫ t in (1000 : ℝ)..(10 : ℝ) ^ 10, 1 / (log t) ^ 9) ≤ 0.0124 := by
    -- log lower bounds and per-interval bounds
    have hL0 : (6.90774 : ℝ) ≤ log (1000 : ℝ) := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q0 : (∫ t in (1000 : ℝ)..(10000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000251316 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (1000 : ℝ) (10000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (1000 : ℝ)) 9 (c := (10000 : ℝ) - (1000 : ℝ)) (L := (6.90774 : ℝ))
        (by norm_num) hL0 (by norm_num)).trans ?_
      norm_num
    have hL1 : (9.21032 : ℝ) ≤ log (10000 : ℝ) := by
      rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q1 : (∫ t in (10000 : ℝ)..(100000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000188700 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (10000 : ℝ) (100000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (10000 : ℝ)) 9 (c := (100000 : ℝ) - (10000 : ℝ)) (L := (9.21032 : ℝ))
        (by norm_num) hL1 (by norm_num)).trans ?_
      norm_num
    have hL2 : (11.5129 : ℝ) ≤ log (100000 : ℝ) := by
      rw [show (100000 : ℝ) = (10 : ℝ) ^ 5 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q2 : (∫ t in (100000 : ℝ)..(1000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000253268 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (100000 : ℝ) (1000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (100000 : ℝ)) 9 (c := (1000000 : ℝ) - (100000 : ℝ)) (L := (11.5129 : ℝ))
        (by norm_num) hL2 (by norm_num)).trans ?_
      norm_num
    have hL3 : (13.81548 : ℝ) ≤ log (1000000 : ℝ) := by
      rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q3 : (∫ t in (1000000 : ℝ)..(10000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000490850 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (1000000 : ℝ) (10000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (1000000 : ℝ)) 9 (c := (10000000 : ℝ) - (1000000 : ℝ)) (L := (13.81548 : ℝ))
        (by norm_num) hL3 (by norm_num)).trans ?_
      norm_num
    have hL4 : (16.11806 : ℝ) ≤ log (10000000 : ℝ) := by
      rw [show (10000000 : ℝ) = (10 : ℝ) ^ 7 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q4 : (∫ t in (10000000 : ℝ)..(20000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000136203 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (10000000 : ℝ) (20000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (10000000 : ℝ)) 9 (c := (20000000 : ℝ) - (10000000 : ℝ)) (L := (16.11806 : ℝ))
        (by norm_num) hL4 (by norm_num)).trans ?_
      norm_num
    have hL5 : (16.811207 : ℝ) ≤ log (20000000 : ℝ) := by
      rw [show (20000000 : ℝ) = 2 * (10 : ℝ) ^ 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q5 : (∫ t in (20000000 : ℝ)..(40000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000186484 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (20000000 : ℝ) (40000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (20000000 : ℝ)) 9 (c := (40000000 : ℝ) - (20000000 : ℝ)) (L := (16.811207 : ℝ))
        (by norm_num) hL5 (by norm_num)).trans ?_
      norm_num
    have hL6 : (17.504354 : ℝ) ≤ log (40000000 : ℝ) := by
      rw [show (40000000 : ℝ) = 2 ^ (2 : ℕ) * (10 : ℝ) ^ 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q6 : (∫ t in (40000000 : ℝ)..(50000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000064817 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (40000000 : ℝ) (50000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (40000000 : ℝ)) 9 (c := (50000000 : ℝ) - (40000000 : ℝ)) (L := (17.504354 : ℝ))
        (by norm_num) hL6 (by norm_num)).trans ?_
      norm_num
    have hL7 : (17.7274928 : ℝ) ≤ log (50000000 : ℝ) := by
      rw [show (50000000 : ℝ) = (10 / 2) * (10 : ℝ) ^ 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      have h2u : log 2 ≤ (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
      push_cast
      linarith [log_ten_lower]
    have q7 : (∫ t in (50000000 : ℝ)..(80000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000173499 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (50000000 : ℝ) (80000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (50000000 : ℝ)) 9 (c := (80000000 : ℝ) - (50000000 : ℝ)) (L := (17.7274928 : ℝ))
        (by norm_num) hL7 (by norm_num)).trans ?_
      norm_num
    have hL8 : (18.197501 : ℝ) ≤ log (80000000 : ℝ) := by
      rw [show (80000000 : ℝ) = 2 ^ (3 : ℕ) * (10 : ℝ) ^ 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q8 : (∫ t in (80000000 : ℝ)..(100000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000091396 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (80000000 : ℝ) (100000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (80000000 : ℝ)) 9 (c := (100000000 : ℝ) - (80000000 : ℝ)) (L := (18.197501 : ℝ))
        (by norm_num) hL8 (by norm_num)).trans ?_
      norm_num
    have hL9 : (18.42064 : ℝ) ≤ log (100000000 : ℝ) := by
      rw [show (100000000 : ℝ) = (10 : ℝ) ^ 8 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q9 : (∫ t in (100000000 : ℝ)..(200000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000409504 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (100000000 : ℝ) (200000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (100000000 : ℝ)) 9 (c := (200000000 : ℝ) - (100000000 : ℝ)) (L := (18.42064 : ℝ))
        (by norm_num) hL9 (by norm_num)).trans ?_
      norm_num
    have hL10 : (19.113787 : ℝ) ≤ log (200000000 : ℝ) := by
      rw [show (200000000 : ℝ) = 2 * (10 : ℝ) ^ 8 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q10 : (∫ t in (200000000 : ℝ)..(400000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000587367 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (200000000 : ℝ) (400000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (200000000 : ℝ)) 9 (c := (400000000 : ℝ) - (200000000 : ℝ)) (L := (19.113787 : ℝ))
        (by norm_num) hL10 (by norm_num)).trans ?_
      norm_num
    have hL11 : (19.806934 : ℝ) ≤ log (400000000 : ℝ) := by
      rw [show (400000000 : ℝ) = 2 ^ (2 : ℕ) * (10 : ℝ) ^ 8 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q11 : (∫ t in (400000000 : ℝ)..(500000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000213131 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (400000000 : ℝ) (500000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (400000000 : ℝ)) 9 (c := (500000000 : ℝ) - (400000000 : ℝ)) (L := (19.806934 : ℝ))
        (by norm_num) hL11 (by norm_num)).trans ?_
      norm_num
    have hL12 : (20.0300728 : ℝ) ≤ log (500000000 : ℝ) := by
      rw [show (500000000 : ℝ) = (10 / 2) * (10 : ℝ) ^ 8 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      have h2u : log 2 ≤ (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
      push_cast
      linarith [log_ten_lower]
    have q12 : (∫ t in (500000000 : ℝ)..(800000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000578068 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (500000000 : ℝ) (800000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (500000000 : ℝ)) 9 (c := (800000000 : ℝ) - (500000000 : ℝ)) (L := (20.0300728 : ℝ))
        (by norm_num) hL12 (by norm_num)).trans ?_
      norm_num
    have hL13 : (20.500081 : ℝ) ≤ log (800000000 : ℝ) := by
      rw [show (800000000 : ℝ) = 2 ^ (3 : ℕ) * (10 : ℝ) ^ 8 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q13 : (∫ t in (800000000 : ℝ)..(1000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000312774 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (800000000 : ℝ) (1000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (800000000 : ℝ)) 9 (c := (1000000000 : ℝ) - (800000000 : ℝ)) (L := (20.500081 : ℝ))
        (by norm_num) hL13 (by norm_num)).trans ?_
      norm_num
    have hL14 : (20.72322 : ℝ) ≤ log (1000000000 : ℝ) := by
      rw [show (1000000000 : ℝ) = (10 : ℝ) ^ 9 by norm_num, Real.log_pow]
      push_cast
      linarith [log_ten_lower]
    have q14 : (∫ t in (1000000000 : ℝ)..(2000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.001418682 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (1000000000 : ℝ) (2000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (1000000000 : ℝ)) 9 (c := (2000000000 : ℝ) - (1000000000 : ℝ)) (L := (20.72322 : ℝ))
        (by norm_num) hL14 (by norm_num)).trans ?_
      norm_num
    have hL15 : (21.416367 : ℝ) ≤ log (2000000000 : ℝ) := by
      rw [show (2000000000 : ℝ) = 2 * (10 : ℝ) ^ 9 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q15 : (∫ t in (2000000000 : ℝ)..(4000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.002110172 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (2000000000 : ℝ) (4000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (2000000000 : ℝ)) 9 (c := (4000000000 : ℝ) - (2000000000 : ℝ)) (L := (21.416367 : ℝ))
        (by norm_num) hL15 (by norm_num)).trans ?_
      norm_num
    have hL16 : (22.109514 : ℝ) ≤ log (4000000000 : ℝ) := by
      rw [show (4000000000 : ℝ) = 2 ^ (2 : ℕ) * (10 : ℝ) ^ 9 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q16 : (∫ t in (4000000000 : ℝ)..(5000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.000792114 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (4000000000 : ℝ) (5000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (4000000000 : ℝ)) 9 (c := (5000000000 : ℝ) - (4000000000 : ℝ)) (L := (22.109514 : ℝ))
        (by norm_num) hL16 (by norm_num)).trans ?_
      norm_num
    have hL17 : (22.3326528 : ℝ) ≤ log (5000000000 : ℝ) := by
      rw [show (5000000000 : ℝ) = (10 / 2) * (10 : ℝ) ^ 9 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      have h2u : log 2 ≤ (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
      push_cast
      linarith [log_ten_lower]
    have q17 : (∫ t in (5000000000 : ℝ)..(8000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.002170994 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (5000000000 : ℝ) (8000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (5000000000 : ℝ)) 9 (c := (8000000000 : ℝ) - (5000000000 : ℝ)) (L := (22.3326528 : ℝ))
        (by norm_num) hL17 (by norm_num)).trans ?_
      norm_num
    have hL18 : (22.802661 : ℝ) ≤ log (8000000000 : ℝ) := by
      rw [show (8000000000 : ℝ) = 2 ^ (3 : ℕ) * (10 : ℝ) ^ 9 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      have h2 : (0.693147 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      linarith [log_ten_lower]
    have q18 : (∫ t in (8000000000 : ℝ)..(10000000000 : ℝ), 1 / (log t) ^ 9) ≤ (0.001199942 : ℝ) := by
      refine (integral_inv_log_pow_le 9 (8000000000 : ℝ) (10000000000 : ℝ) (by norm_num) (by norm_num)).trans ?_
      refine (div_log_pow_le (a := (8000000000 : ℝ)) 9 (c := (10000000000 : ℝ) - (8000000000 : ℝ)) (L := (22.802661 : ℝ))
        (by norm_num) hL18 (by norm_num)).trans ?_
      norm_num
    -- telescoping
    have s1 : (∫ t in (1000 : ℝ)..(100000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(10000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (10000 : ℝ)..(100000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (10000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (10000 : ℝ) (100000 : ℝ) (by norm_num) (by norm_num))]
    have s2 : (∫ t in (1000 : ℝ)..(1000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(100000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (100000 : ℝ)..(1000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (100000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (100000 : ℝ) (1000000 : ℝ) (by norm_num) (by norm_num))]
    have s3 : (∫ t in (1000 : ℝ)..(10000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(1000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (1000000 : ℝ)..(10000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (1000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (1000000 : ℝ) (10000000 : ℝ) (by norm_num) (by norm_num))]
    have s4 : (∫ t in (1000 : ℝ)..(20000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(10000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (10000000 : ℝ)..(20000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (10000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (10000000 : ℝ) (20000000 : ℝ) (by norm_num) (by norm_num))]
    have s5 : (∫ t in (1000 : ℝ)..(40000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(20000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (20000000 : ℝ)..(40000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (20000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (20000000 : ℝ) (40000000 : ℝ) (by norm_num) (by norm_num))]
    have s6 : (∫ t in (1000 : ℝ)..(50000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(40000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (40000000 : ℝ)..(50000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (40000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (40000000 : ℝ) (50000000 : ℝ) (by norm_num) (by norm_num))]
    have s7 : (∫ t in (1000 : ℝ)..(80000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(50000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (50000000 : ℝ)..(80000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (50000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (50000000 : ℝ) (80000000 : ℝ) (by norm_num) (by norm_num))]
    have s8 : (∫ t in (1000 : ℝ)..(100000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(80000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (80000000 : ℝ)..(100000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (80000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (80000000 : ℝ) (100000000 : ℝ) (by norm_num) (by norm_num))]
    have s9 : (∫ t in (1000 : ℝ)..(200000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(100000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (100000000 : ℝ)..(200000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (100000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (100000000 : ℝ) (200000000 : ℝ) (by norm_num) (by norm_num))]
    have s10 : (∫ t in (1000 : ℝ)..(400000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(200000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (200000000 : ℝ)..(400000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (200000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (200000000 : ℝ) (400000000 : ℝ) (by norm_num) (by norm_num))]
    have s11 : (∫ t in (1000 : ℝ)..(500000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(400000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (400000000 : ℝ)..(500000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (400000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (400000000 : ℝ) (500000000 : ℝ) (by norm_num) (by norm_num))]
    have s12 : (∫ t in (1000 : ℝ)..(800000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(500000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (500000000 : ℝ)..(800000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (500000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (500000000 : ℝ) (800000000 : ℝ) (by norm_num) (by norm_num))]
    have s13 : (∫ t in (1000 : ℝ)..(1000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(800000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (800000000 : ℝ)..(1000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (800000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (800000000 : ℝ) (1000000000 : ℝ) (by norm_num) (by norm_num))]
    have s14 : (∫ t in (1000 : ℝ)..(2000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(1000000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (1000000000 : ℝ)..(2000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (1000000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (1000000000 : ℝ) (2000000000 : ℝ) (by norm_num) (by norm_num))]
    have s15 : (∫ t in (1000 : ℝ)..(4000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(2000000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (2000000000 : ℝ)..(4000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (2000000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (2000000000 : ℝ) (4000000000 : ℝ) (by norm_num) (by norm_num))]
    have s16 : (∫ t in (1000 : ℝ)..(5000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(4000000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (4000000000 : ℝ)..(5000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (4000000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (4000000000 : ℝ) (5000000000 : ℝ) (by norm_num) (by norm_num))]
    have s17 : (∫ t in (1000 : ℝ)..(8000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(5000000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (5000000000 : ℝ)..(8000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (5000000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (5000000000 : ℝ) (8000000000 : ℝ) (by norm_num) (by norm_num))]
    have s18 : (∫ t in (1000 : ℝ)..(10000000000 : ℝ), 1 / (log t) ^ 9)
        = (∫ t in (1000 : ℝ)..(8000000000 : ℝ), 1 / (log t) ^ 9)
          + (∫ t in (8000000000 : ℝ)..(10000000000 : ℝ), 1 / (log t) ^ 9) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_inv_log_pow 9 (1000 : ℝ) (8000000000 : ℝ) (by norm_num) (by norm_num))
        (ii_inv_log_pow 9 (8000000000 : ℝ) (10000000000 : ℝ) (by norm_num) (by norm_num))]
    have hsum : (0.000251316 : ℝ) + (0.000188700 : ℝ) + (0.000253268 : ℝ) + (0.000490850 : ℝ) + (0.000136203 : ℝ) + (0.000186484 : ℝ) + (0.000064817 : ℝ) + (0.000173499 : ℝ) + (0.000091396 : ℝ) + (0.000409504 : ℝ) + (0.000587367 : ℝ) + (0.000213131 : ℝ) + (0.000578068 : ℝ) + (0.000312774 : ℝ) + (0.001418682 : ℝ) + (0.002110172 : ℝ) + (0.000792114 : ℝ) + (0.002170994 : ℝ) + (0.001199942 : ℝ) ≤ (0.0124 : ℝ) := by norm_num
    linarith [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, hsum]
  have hle : (∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9) ≤ 0.0124 := by linarith
  calc 40320 * ∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9
      ≤ 40320 * (0.0124 : ℝ) := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ ≤ 500 := by norm_num

/-! ### Monotonicity of the two elastic comparisons

The branch cut both of these with the hypothesis `2 ≤ x`. Both are false as cut, because the
comparison term has a pole inside `[2, ∞)`: `x / (log x - 1)` at `x = exp 1`, where the left
side of `g1` jumps from `+7.4 * 10^6` to `-7.4 * 10^6`, and `x / (log x - 1 - 1 / log x)` at
`x = exp phi`, where `phi` is the golden ratio. Measured with mpmath at 30 digits:
`g1 2.7 = 401.98` but `g1 2.75 = -235.12`, and `g2 5 = 423.91` but `g2 5.05 = -2695.28`.
The cuts below start above both poles, which is what the branch's own doc comments said
(`[e, ∞)` for the first and `[e^e, ∞)` for the second) before the statements dropped it.
-/

/-- The principal value `li` has derivative `1 / log x` above two. This is the in-tree
`LeanLab.BS2022GRH.SliceMass236.liPV_hasDeriv` with its proof copied here, so that this module
does not pull that module's import closure: `LiPV` alone already gives `liPV_eq_add`. -/
private theorem liPV_hasDeriv_local (x : ℝ) (hx : 2 < x) : HasDerivAt liPV (1 / log x) x := by
  have hcont (t : ℝ) (ht : 1 < t) : ContinuousAt (fun s : ℝ => 1 / log s) t := by
    exact continuousAt_const.div (continuousAt_log (by linarith : t ≠ 0)) (log_pos ht).ne'
  have hcc : ContinuousOn (fun t : ℝ => 1 / log t) (Set.uIcc 2 x) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    rw [Set.uIcc_of_le hx.le] at ht
    exact hcont t (by linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := hcc.intervalIntegrable
  have hsm : StronglyMeasurableAtFilter (fun t : ℝ => 1 / log t) (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter (s := Set.Ioi (1 : ℝ)) isOpen_Ioi hcont x
      (show 1 < x by linarith)
  have hd := (integral_hasDerivAt_right hint hsm (hcont x (by linarith))).const_add (liPV 2)
  have heq : liPV =ᶠ[𝓝 x] (fun t => liPV 2 + ∫ s in (2 : ℝ)..t, 1 / log s) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact liPV_eq_add ht.le
  exact hd.congr_of_eventuallyEq heq

/-- `1 < log t` for `t ≥ 3`, so the two comparison denominators below are nonzero. -/
private lemma one_lt_log_of_three_le {t : ℝ} (ht : (3 : ℝ) ≤ t) : 1 < log t := by
  have h3 : (1 : ℝ) < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) ht)

/-- `liPV t - t / (log t - 1)` is differentiable at every `t ≥ 3`. -/
private lemma differentiableAt_g1 (t : ℝ) (ht : (3 : ℝ) ≤ t) :
    DifferentiableAt ℝ (fun s : ℝ => liPV s - s / (log s - 1)) t := by
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hL1 : 0 < log t - 1 := by linarith [one_lt_log_of_three_le ht]
  exact ((liPV_hasDeriv_local t ht2).sub
    ((hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').sub_const 1)
      hL1.ne')).differentiableAt

/-- The derivative of `liPV t - t / (log t - 1)` is `1 / (log t * (log t - 1) ^ 2)`, which is
positive: `1 / L - (L - 2) / (L - 1) ^ 2 = 1 / (L * (L - 1) ^ 2)` identically in `L`. -/
private lemma deriv_g1 (t : ℝ) (ht : (3 : ℝ) < t) :
    deriv (fun s : ℝ => liPV s - s / (log s - 1)) t
      = 1 / (log t * (log t - 1) ^ 2) := by
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hL : 0 < log t := Real.log_pos (by linarith : (1 : ℝ) < t)
  have hL1 : 0 < log t - 1 := by linarith [one_lt_log_of_three_le ht.le]
  have hdiv : HasDerivAt (fun s : ℝ => s / (log s - 1))
      ((log t - 2) / (log t - 1) ^ 2) t := by
    have h := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').sub_const 1) hL1.ne'
    convert h using 1
    · ext s
      simp [Pi.div_apply]
    · simp only [id_eq]
      field_simp
      ring
  have hg : HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1))
      (1 / log t - (log t - 2) / (log t - 1) ^ 2) t :=
    (liPV_hasDeriv_local t ht2).sub hdiv
  rw [hg.deriv]
  field_simp
  ring

/-- Monotonicity of `liPV x - x / (log x - 1)` on `[3, ∞)`. This is the branch's `g1_mono`
with its false hypothesis `2 ≤ x` replaced by `3 ≤ x`; see the section comment. PROVED from
the in-tree `liPV_hasDeriv`, not a leaf. -/
theorem g1_mono_of_three_le (x y : ℝ) (h1 : (3 : ℝ) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1) ≤ liPV y - y / (log y - 1) := by
  have hmono : MonotoneOn (fun t : ℝ => liPV t - t / (log t - 1)) (Set.Ici (3 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 3) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (differentiableAt_g1 t ht).differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (differentiableAt_g1 t ht.le).differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [deriv_g1 t ht]
      have hL : 0 < log t := Real.log_pos (by linarith : (1 : ℝ) < t)
      have hsq : 0 < (log t - 1) ^ 2 := by
        have : (0 : ℝ) < log t - 1 := by linarith [one_lt_log_of_three_le ht.le]
        positivity
      exact le_of_lt (one_div_pos.mpr (mul_pos hL hsq))
  exact hmono h1 (le_trans h1 hxy) hxy

/-- `2 < exp (exp 1)`, so every point of the second range is above two. -/
private lemma two_lt_expe : (2 : ℝ) < Real.exp (Real.exp 1) := by
  have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- `log t ≥ exp 1` for `t ≥ exp (exp 1)`, so the second denominator is past its pole. -/
private lemma exp_one_le_log_of_expe_le {t : ℝ} (ht : Real.exp (Real.exp 1) ≤ t) :
    Real.exp 1 ≤ log t := by
  have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) ht
  rwa [Real.log_exp] at h

/-- `0 < log t - 1 - 1 / log t` for `t ≥ exp (exp 1)`. The quadratic `L - 1 - 1 / L` has its
positive root at the golden ratio `phi`, and `exp 1 > phi`; the range here starts at
`log (exp (exp 1)) = exp 1`, which is past it. -/
private lemma denom_pos_of_expe_le {t : ℝ} (ht : Real.exp (Real.exp 1) ≤ t) :
    0 < log t - 1 - 1 / log t := by
  have he : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hkey : (0 : ℝ) < Real.exp 1 - 1 - 1 / Real.exp 1 := by
    have hsq : (0 : ℝ) < Real.exp 1 * Real.exp 1 - Real.exp 1 - 1 := by
      nlinarith [Real.exp_one_gt_d9]
    rw [show Real.exp 1 - 1 - 1 / Real.exp 1
        = (Real.exp 1 * Real.exp 1 - Real.exp 1 - 1) / Real.exp 1 by field_simp]
    exact div_pos hsq hepos
  have hinv : 1 / log t ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le hepos he
  linarith

/-- The algebra of the derivative identity: with `D = L - 1 - 1 / L`, which makes
`L * D = L ^ 2 - L - 1`, the derivative of `liPV t - t / D` is `(3 L + 1) / (L ^ 3 D ^ 2)`. -/
private lemma g2_algebra (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (hDL : L * D = L ^ 2 - L - 1) :
    1 / L - (D - 1 - 1 / L ^ 2) / D ^ 2 = (3 * L + 1) / (L ^ 3 * D ^ 2) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hDne : D ≠ 0 := ne_of_gt hD
  field_simp
  have h2 : L ^ 2 * D ^ 2 = (L ^ 2 - L - 1) ^ 2 := by
    have h := congrArg (fun x => x ^ 2) hDL
    ring_nf at h ⊢
    exact h
  have h3 : L ^ 3 * D = L ^ 2 * (L ^ 2 - L - 1) := by
    calc L ^ 3 * D = L ^ 2 * (L * D) := by ring
      _ = L ^ 2 * (L ^ 2 - L - 1) := by rw [hDL]
  nlinarith [hDL, h2, h3]

/-- The derivative of `liPV t - t / (log t - 1 - 1 / log t)` on `t ≥ exp (exp 1)` is
`(3 log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2)`. -/
private lemma hasDerivAt_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s))
      ((3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2)) t := by
  have ht2 : (2 : ℝ) < t := lt_of_lt_of_le two_lt_expe ht
  have ht0 : 0 < t := by linarith
  have hL : 0 < log t := by
    have h1' : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht
    linarith [Real.exp_one_gt_d9]
  have hD : 0 < log t - 1 - 1 / log t := denom_pos_of_expe_le ht
  have hinv_deriv : HasDerivAt (fun s : ℝ => (1 : ℝ) / log s) (-(1 / t) / (log t) ^ 2) t := by
    have h := (Real.hasDerivAt_log ht0.ne').inv hL.ne'
    convert h using 1 <;> first | (ext s; simp [one_div, Pi.inv_apply]) | (simp [one_div])
  have hden : HasDerivAt (fun s : ℝ => log s - 1 - 1 / log s)
      (1 / t - (-(1 / t) / (log t) ^ 2)) t := by
    have h := ((Real.hasDerivAt_log ht0.ne').sub_const 1).sub hinv_deriv
    convert h using 1 <;> simp [one_div]
  have hdiv : HasDerivAt (fun s : ℝ => s / (log s - 1 - 1 / log s))
      ((1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
        / (log t - 1 - 1 / log t) ^ 2) t := by
    have h := (hasDerivAt_id t).div hden (ne_of_gt hD)
    convert h using 1
    · ext s; simp [Pi.div_apply]
    · simp only [id_eq]
  have hval : (1 / log t
        - (1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
          / (log t - 1 - 1 / log t) ^ 2)
      = (3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2) := by
    have hstep : t * (1 / t - (-(1 / t) / (log t) ^ 2)) = 1 + 1 / (log t) ^ 2 := by
      field_simp
      ring
    have hDL : log t * (log t - 1 - 1 / log t) = log t ^ 2 - log t - 1 := by
      field_simp
    rw [hstep]
    have hmain := g2_algebra (log t) (log t - 1 - 1 / log t) hL hD hDL
    convert hmain using 1
    ring
  have hg : HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s))
      (1 / log t
        - (1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
          / (log t - 1 - 1 / log t) ^ 2) t :=
    (liPV_hasDeriv_local t ht2).sub hdiv
  exact hg.congr_deriv hval

/-- The derivative of `liPV t - t / (log t - 1 - 1 / log t)` on `t ≥ exp (exp 1)`, in `deriv`
form. -/
private lemma deriv_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    deriv (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s)) t
      = (3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2) :=
  (hasDerivAt_g2 t ht).deriv

/-- `liPV t - t / (log t - 1 - 1 / log t)` is differentiable at every `t ≥ exp (exp 1)`. -/
private lemma differentiableAt_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    DifferentiableAt ℝ (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s)) t :=
  (hasDerivAt_g2 t ht).differentiableAt

/-- Monotonicity of `liPV x - x / (log x - 1 - 1 / log x)` on `[exp (exp 1), infinity)`. The
branch cut this with `2 ≤ x`, which is false: the comparison term has a pole at `exp phi`,
`phi` the golden ratio, where the left side runs to `-infinity`. This is the second elastic
comparison on the range where it holds, as the branch's doc comment said, PROVED from
`liPV_hasDeriv` and the derivative identity above. -/
theorem g2_mono_of_expe_le (x y : ℝ) (h1 : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1 - 1 / log x) ≤
      liPV y - y / (log y - 1 - 1 / log y) := by
  have hmono : MonotoneOn (fun t : ℝ => liPV t - t / (log t - 1 - 1 / log t))
      (Set.Ici (Real.exp (Real.exp 1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (differentiableAt_g2 t ht).differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (differentiableAt_g2 t ht.le).differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [deriv_g2 t ht.le]
      have hL : 0 < log t := by
        have h1' : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht.le
        linarith [Real.exp_one_gt_d9]
      have hD : 0 < log t - 1 - 1 / log t := denom_pos_of_expe_le ht.le
      have hnum : (0 : ℝ) < 3 * log t + 1 := by linarith
      have hden : (0 : ℝ) < log t ^ 3 * (log t - 1 - 1 / log t) ^ 2 :=
        mul_pos (pow_pos hL 3) (pow_pos hD 2)
      exact le_of_lt (div_pos hnum hden)
  exact hmono h1 (le_trans h1 hxy) hxy

/-! ### The three core inequalities, one per range block -/

/-- The core inequality of the second range block, `liPV x + 1/2 - x / (log x - 1)` at
most 4611.5 on `[10^6, 10^7]`. PROVED: `g1_mono_of_three_le` reduces it to `x = 10^7`, and
`liPV_series8` at `10^7` with `liPV 2 ≤ 2`, `li_two_le ≤ 243`, the eight log terms bounded with
`log 10^7 ≥ 16.11806`, and `li_rem8_le ≤ 500` gives `liPV 10^7 ≤ 665650.36`, while
`10^7 / (log 10^7 - 1) ≥ 661457.4` from `log 10^7 ≤ 16.11813`. -/
theorem li_core_r2 (x : ℝ) (h1 : (10 : ℝ) ^ 6 ≤ x) (h2 : x ≤ (10 : ℝ) ^ 7) :
    liPV x + 1 / 2 - x / (log x - 1) ≤ 4611.5 := by
  have hx3 : (3 : ℝ) ≤ x := by
    have h0 : (3 : ℝ) ≤ (10 : ℝ) ^ 6 := by norm_num
    linarith
  have h2num : x ≤ (10000000 : ℝ) := by
    have he : ((10 : ℝ) ^ 7) = (10000000 : ℝ) := by norm_num
    rw [← he]; exact h2
  have hg := g1_mono_of_three_le x (10000000 : ℝ) hx3 h2num
  have hloglo : (16.11806 : ℝ) ≤ log (10000000 : ℝ) := by
    have he : (10000000 : ℝ) = (10 : ℝ) ^ 7 := by norm_num
    rw [he, Real.log_pow]; push_cast; linarith [log_ten_lower]
  have hloghi : log (10000000 : ℝ) ≤ 16.11813 := by
    have he : (10000000 : ℝ) = (10 : ℝ) ^ 7 := by norm_num
    rw [he, Real.log_pow]; push_cast; linarith [log_ten_upper]
  have h1000pos : (0 : ℝ) < log 1000 := Real.log_pos (by norm_num)
  have hD1 : (10000000 : ℝ) / log (10000000 : ℝ) - 1000 / log 1000 ≤ (620422.0608 : ℝ) := by
    have hu : (10000000 : ℝ) / log (10000000 : ℝ) ≤ (10000000 : ℝ) / (16.11806 : ℝ) := by
      simpa using div_log_pow_le (a := (10000000 : ℝ)) (c := (10000000 : ℝ)) 1
        (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / log 1000 := div_nonneg (by norm_num) h1000pos.le
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ≤ (620422.0608 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD2 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 2 - 1000 / (log 1000) ^ 2 ≤ (38492.3534 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 2 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 2 :=
      div_log_pow_le (a := (10000000 : ℝ)) 2 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 2 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 2)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 2 ≤ (38492.3534 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD3 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 3 - 1000 / (log 1000) ^ 3 ≤ (2388.1506 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 3 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 3 :=
      div_log_pow_le (a := (10000000 : ℝ)) 3 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 3 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 3)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 3 ≤ (2388.1506 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD4 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 4 - 1000 / (log 1000) ^ 4 ≤ (148.1662 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 4 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 4 :=
      div_log_pow_le (a := (10000000 : ℝ)) 4 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 4 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 4)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 4 ≤ (148.1662 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD5 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 5 - 1000 / (log 1000) ^ 5 ≤ (9.1926 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 5 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 5 :=
      div_log_pow_le (a := (10000000 : ℝ)) 5 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 5 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 5)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 5 ≤ (9.1926 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD6 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 6 - 1000 / (log 1000) ^ 6 ≤ (0.5704 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 6 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 6 :=
      div_log_pow_le (a := (10000000 : ℝ)) 6 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 6 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 6)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 6 ≤ (0.5704 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD7 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 7 - 1000 / (log 1000) ^ 7 ≤ (0.0354 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 7 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 7 :=
      div_log_pow_le (a := (10000000 : ℝ)) 7 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 7 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 7)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 7 ≤ (0.0354 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD8 : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 8 - 1000 / (log 1000) ^ 8 ≤ (0.0022 : ℝ) := by
    have hu : (10000000 : ℝ) / (log (10000000 : ℝ)) ^ 8 ≤ (10000000 : ℝ) / (16.11806 : ℝ) ^ 8 :=
      div_log_pow_le (a := (10000000 : ℝ)) 8 (L := (16.11806 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (0 : ℝ) ≤ 1000 / (log 1000) ^ 8 :=
      div_nonneg (by norm_num) (pow_nonneg h1000pos.le 8)
    have hnum : (10000000 : ℝ) / (16.11806 : ℝ) ^ 8 ≤ (0.0022 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hs := liPV_series8 (10000000 : ℝ) (by norm_num)
  have hrem := li_rem8_le (10000000 : ℝ) (by norm_num) (by norm_num)
  have hI2 := li_two_le
  have hli2 : liPV 2 ≤ (2 : ℝ) := liPV_two_le.2
  have hli7 : liPV (10000000 : ℝ) ≤ (665650.36 : ℝ) := by
    linarith [hs, hrem, hI2, hli2, hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8]
  have hdenpos : (0 : ℝ) < log (10000000 : ℝ) - 1 := by linarith
  have hfrac : (661457.4 : ℝ) ≤ (10000000 : ℝ) / (log (10000000 : ℝ) - 1) := by
    have hk : (10000000 : ℝ) / ((16.11813 : ℝ) - 1) ≤
        (10000000 : ℝ) / (log (10000000 : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hdenpos (by linarith)
    have hnum : (661457.4 : ℝ) ≤ (10000000 : ℝ) / ((16.11813 : ℝ) - 1) := by norm_num
    linarith
  linarith [hg, hli7, hfrac]

/-- The core inequality of the third range block, `liPV x + 1/2 - x / (log x - 1 -
1 / log x)` at most 4611.5 on `[10^7, 10^8]`. PROVED: `g2_mono_of_expe_le` reduces it to
`x = 10^8` (`e^e < 27 ≤ 10^7`), and `liPV_series8` at `10^8` with the `-1000/log^k 1000`
terms kept (`log 1000 ≤ 6.90777`), `log 10^8 ≥ 18.42064`, `liPV 2 ≤ 2`, `li_two_le ≤ 243`
and `li_rem8_le ≤ 500` gives `liPV 10^8 ≤ 5762751.9`, while
`10^8 / (log 10^8 - 1 - 1/log 10^8) ≥ 5758232.5` from `log 10^8 ≤ 18.42072`. -/
theorem li_core_r3 (x : ℝ) (h1 : (10 : ℝ) ^ 7 ≤ x) (h2 : x ≤ (10 : ℝ) ^ 8) :
    liPV x + 1 / 2 - x / (log x - 1 - 1 / log x) ≤ 4611.5 := by
  have hexp : Real.exp (Real.exp 1) ≤ x := by
    have h1' : Real.exp 1 ≤ (3 : ℝ) := le_of_lt Real.exp_one_lt_three
    have h2' : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr h1'
    have h3' : Real.exp 3 ≤ (27 : ℝ) := by
      have he : Real.exp 3 = (Real.exp 1) ^ 3 := by
        simpa using Real.exp_nat_mul (1 : ℝ) 3
      rw [he]
      calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1' 3
        _ = 27 := by norm_num
    have h27 : (27 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
    exact le_trans (le_trans h2' (le_trans h3' h27)) h1
  have h2num : x ≤ (100000000 : ℝ) := by
    have he : ((10 : ℝ) ^ 8) = (100000000 : ℝ) := by norm_num
    rw [← he]; exact h2
  have hg := g2_mono_of_expe_le x (100000000 : ℝ) hexp h2num
  have hloglo : (18.42064 : ℝ) ≤ log (100000000 : ℝ) := by
    have he : (100000000 : ℝ) = (10 : ℝ) ^ 8 := by norm_num
    rw [he, Real.log_pow]; push_cast; linarith [log_ten_lower]
  have hloghi : log (100000000 : ℝ) ≤ 18.42072 := by
    have he : (100000000 : ℝ) = (10 : ℝ) ^ 8 := by norm_num
    rw [he, Real.log_pow]; push_cast; linarith [log_ten_upper]
  have hlog1000hi : log 1000 ≤ (6.90777 : ℝ) := by
    have e : log 1000 = 3 * log 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [e]; linarith [log_ten_upper]
  have h1000pos : (0 : ℝ) < log 1000 := Real.log_pos (by norm_num)
  have hD1 : (100000000 : ℝ) / log (100000000 : ℝ) - 1000 / log 1000 ≤ (5428548.2668 : ℝ) := by
    have hu : (100000000 : ℝ) / log (100000000 : ℝ) ≤ (100000000 : ℝ) / (18.42064 : ℝ) := by
      simpa using div_log_pow_le (a := (100000000 : ℝ)) (c := (100000000 : ℝ)) 1
        (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ≤ 1000 / log 1000 :=
      div_le_div_of_nonneg_left (by norm_num) h1000pos hlog1000hi
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) - 1000 / (6.90777 : ℝ) ≤ (5428548.2668 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD2 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 2 - 1000 / (log 1000) ^ 2 ≤ (294686.1236 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 2 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 2 :=
      div_log_pow_le (a := (100000000 : ℝ)) 2 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 2 ≤ 1000 / (log 1000) ^ 2 := by
      have hp : (0 : ℝ) < (log 1000) ^ 2 := pow_pos h1000pos 2
      have hle : (log 1000) ^ 2 ≤ (6.90777 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 2
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 2 - 1000 / (6.90777 : ℝ) ^ 2 ≤ (294686.1236 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD3 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 3 - 1000 / (log 1000) ^ 3 ≤ (15995.709 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 3 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 3 :=
      div_log_pow_le (a := (100000000 : ℝ)) 3 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 3 ≤ 1000 / (log 1000) ^ 3 := by
      have hp : (0 : ℝ) < (log 1000) ^ 3 := pow_pos h1000pos 3
      have hle : (log 1000) ^ 3 ≤ (6.90777 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 3
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 3 - 1000 / (6.90777 : ℝ) ^ 3 ≤ (15995.709 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD4 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 4 - 1000 / (log 1000) ^ 4 ≤ (868.0835 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 4 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 4 :=
      div_log_pow_le (a := (100000000 : ℝ)) 4 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 4 ≤ 1000 / (log 1000) ^ 4 := by
      have hp : (0 : ℝ) < (log 1000) ^ 4 := pow_pos h1000pos 4
      have hle : (log 1000) ^ 4 ≤ (6.90777 : ℝ) ^ 4 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 4
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 4 - 1000 / (6.90777 : ℝ) ^ 4 ≤ (868.0835 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD5 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 5 - 1000 / (log 1000) ^ 5 ≤ (47.0859 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 5 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 5 :=
      div_log_pow_le (a := (100000000 : ℝ)) 5 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 5 ≤ 1000 / (log 1000) ^ 5 := by
      have hp : (0 : ℝ) < (log 1000) ^ 5 := pow_pos h1000pos 5
      have hle : (log 1000) ^ 5 ≤ (6.90777 : ℝ) ^ 5 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 5
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 5 - 1000 / (6.90777 : ℝ) ^ 5 ≤ (47.0859 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD6 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 6 - 1000 / (log 1000) ^ 6 ≤ (2.5504 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 6 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 6 :=
      div_log_pow_le (a := (100000000 : ℝ)) 6 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 6 ≤ 1000 / (log 1000) ^ 6 := by
      have hp : (0 : ℝ) < (log 1000) ^ 6 := pow_pos h1000pos 6
      have hle : (log 1000) ^ 6 ≤ (6.90777 : ℝ) ^ 6 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 6
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 6 - 1000 / (6.90777 : ℝ) ^ 6 ≤ (2.5504 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD7 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 7 - 1000 / (log 1000) ^ 7 ≤ (0.1377 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 7 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 7 :=
      div_log_pow_le (a := (100000000 : ℝ)) 7 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 7 ≤ 1000 / (log 1000) ^ 7 := by
      have hp : (0 : ℝ) < (log 1000) ^ 7 := pow_pos h1000pos 7
      have hle : (log 1000) ^ 7 ≤ (6.90777 : ℝ) ^ 7 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 7
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 7 - 1000 / (6.90777 : ℝ) ^ 7 ≤ (0.1377 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hD8 : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 8 - 1000 / (log 1000) ^ 8 ≤ (0.0074 : ℝ) := by
    have hu : (100000000 : ℝ) / (log (100000000 : ℝ)) ^ 8 ≤ (100000000 : ℝ) / (18.42064 : ℝ) ^ 8 :=
      div_log_pow_le (a := (100000000 : ℝ)) 8 (L := (18.42064 : ℝ)) (by norm_num) hloglo (by norm_num)
    have hv : (1000 : ℝ) / (6.90777 : ℝ) ^ 8 ≤ 1000 / (log 1000) ^ 8 := by
      have hp : (0 : ℝ) < (log 1000) ^ 8 := pow_pos h1000pos 8
      have hle : (log 1000) ^ 8 ≤ (6.90777 : ℝ) ^ 8 :=
        pow_le_pow_left₀ h1000pos.le hlog1000hi 8
      exact div_le_div_of_nonneg_left (by norm_num) hp hle
    have hnum : (100000000 : ℝ) / (18.42064 : ℝ) ^ 8 - 1000 / (6.90777 : ℝ) ^ 8 ≤ (0.0074 : ℝ) := by norm_num
    linarith [hu, hv, hnum]
  have hs := liPV_series8 (100000000 : ℝ) (by norm_num)
  have hrem := li_rem8_le (100000000 : ℝ) (by norm_num) (by norm_num)
  have hI2 := li_two_le
  have hli2 : liPV 2 ≤ (2 : ℝ) := liPV_two_le.2
  have hli8 : liPV (100000000 : ℝ) ≤ (5762751.9 : ℝ) := by
    linarith [hs, hrem, hI2, hli2, hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8]
  have hDpos : (0 : ℝ) < log (100000000 : ℝ) - 1 - 1 / log (100000000 : ℝ) := by
    have hp : (0 : ℝ) < log (100000000 : ℝ) := by linarith
    have hinv : 1 / log (100000000 : ℝ) < 1 := by
      rw [div_lt_one hp]; linarith
    linarith
  have hDle : log (100000000 : ℝ) - 1 - 1 / log (100000000 : ℝ) ≤ 17.36644 := by
    have hp : (0 : ℝ) < log (100000000 : ℝ) := by linarith
    have hm : (1 : ℝ) / 18.42072 ≤ 1 / log (100000000 : ℝ) :=
      one_div_le_one_div_of_le hp hloghi
    have hnum : (18.42072 : ℝ) - 1 - 1 / 18.42072 ≤ 17.36644 := by norm_num
    linarith
  have hfrac : (5758232.5 : ℝ) ≤
      (100000000 : ℝ) / (log (100000000 : ℝ) - 1 - 1 / log (100000000 : ℝ)) := by
    have hk : (100000000 : ℝ) / 17.36644 ≤
        (100000000 : ℝ) / (log (100000000 : ℝ) - 1 - 1 / log (100000000 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) hDpos hDle
    have hnum : (5758232.5 : ℝ) ≤ (100000000 : ℝ) / 17.36644 := by norm_num
    linarith
  linarith [hg, hli8, hfrac]

/-! ### The three range blocks, from the leaves -/

/-- The second range block of the split of the Brent table bound, proved from the leaves in
this file. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r2`, which stays open on main. -/
theorem brent_table_F6289_r2_of_leaves :
    ∀ p : ℕ, p.Prime → 10 ^ 6 < p → p ≤ 10 ^ 7 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 6 ≤ (p : ℝ) := by
    have h6 : ((10 ^ 6 : ℕ) : ℝ) = (10 : ℝ) ^ 6 := by push_cast; ring
    rw [← h6]; exact_mod_cast h1.le
  have hpR2 : (p : ℝ) ≤ (10 : ℝ) ^ 7 := by
    have h7 : ((10 ^ 7 : ℕ) : ℝ) = (10 : ℝ) ^ 7 := by push_cast; ring
    rw [← h7]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1) ≤ 4611.5 :=
    li_core_r2 (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1) ≤ (Nat.primeCounting p : ℝ) :=
    dusart1999_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- The third range block of the split of the Brent table bound, proved from the leaves in
this file. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r3`, which stays open on main. -/
theorem brent_table_F6289_r3_of_leaves :
    ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 7 ≤ (p : ℝ) := by
    have h7 : ((10 ^ 7 : ℕ) : ℝ) = (10 : ℝ) ^ 7 := by push_cast; ring
    rw [← h7]; exact_mod_cast h1.le
  have hpR2 : (p : ℝ) ≤ (10 : ℝ) ^ 8 := by
    have h8 : ((10 ^ 8 : ℕ) : ℝ) = (10 : ℝ) ^ 8 := by push_cast; ring
    rw [← h8]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ))
      ≤ 4611.5 :=
    li_core_r3 (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) :=
    dusart2010_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- The fourth range block of the split of the Brent table bound, CONDITIONAL on the core
inequality it would need on `(10^8, 5*10^9)`. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r4`, which stays open on main, with the
branch's false leaf `li_core_r4` replaced by a hypothesis. That hypothesis is refuted on the
range, see the header, so this is a reduction and not progress on the block. -/
theorem brent_table_F6289_r4_of_core
    (hcore : ∀ x : ℝ, (10 : ℝ) ^ 8 < x → x < (5 : ℝ) * 10 ^ 9 →
      liPV x + 1 / 2 - x / (log x - 1 - 1 / log x) ≤ 4611.5) :
    ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p < 5 * 10 ^ 9 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 8 < (p : ℝ) := by
    have h8 : ((10 ^ 8 : ℕ) : ℝ) = (10 : ℝ) ^ 8 := by push_cast; ring
    rw [← h8]; exact_mod_cast h1
  have hpR2 : (p : ℝ) < (5 : ℝ) * 10 ^ 9 := by
    have h9 : ((5 * 10 ^ 9 : ℕ) : ℝ) = (5 : ℝ) * 10 ^ 9 := by push_cast; ring
    rw [← h9]; exact_mod_cast h2
  have hcore' : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ))
      ≤ 4611.5 :=
    hcore (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) :=
    dusart2010_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

end

end DecompF6289Task8572

end LeanLab.BS2022GRH
