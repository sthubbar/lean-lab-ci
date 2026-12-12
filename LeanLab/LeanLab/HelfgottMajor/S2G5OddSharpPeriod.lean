import LeanLab.HelfgottMajor.SPLIT_S2G5OddSharpPeriod_822
import LeanLab.HelfgottMajor.SPLIT_leaf_odd_kernel_truncation

/-!
Periodicity split of the two cutoff free odd leaves of
`HelfgottMajor/SPLIT_leaf_odd_kernel_truncation.lean`, burst-20261124 agent S2G5.

Both `leaf_odd_sharp_bound_large` and `leaf_odd_sharp_bound_small` bound the partial
sums `S(n) = sum_{1 <= m <= n} χ(m)` of an odd primitive character for every `n`. The
explicit Polya-Vinogradov argument of P0014, and every source cited there, first
reduces to one period: a nontrivial character sums to zero over any `q` consecutive
integers, so `S(n + q) = S(n)` and `S(n) = S(n % q)`. That reduction is proved here,
and the two leaves are restated for `n < q` only. For the small leaf this makes the
finite computation literally finite: at most `1200` values of `n` per character.

Numerical check, burst-20261124 S2G5, numpy, all odd primitive characters of every
modulus `8 <= q <= 1600`, composite moduli included, all `n < q`: the ratio of the
largest partial sum to `sqrt q / pi * (1/2 log q + log log q + 17/10)` is at most
`0.7531`, at `q = 11`; on `121 <= q <= 800` at most `0.7427`, on `801 <= q <= 1200` at
most `0.7022`, on `1201 <= q <= 1600` at most `0.7125`. The count of primitive
characters found matched the multiplicative formula on every modulus tested.
-/

namespace LeanLab.HelfgottMajor.PolyaVinogradov123
open Real Finset

/-- A function on `ZMod q` summed over `q` consecutive naturals is its full sum. -/
theorem s2g5_sum_consecutive {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (n : ℕ) :
    ∑ i ∈ range q, f ((n + i : ℕ) : ZMod q) = ∑ a : ZMod q, f a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f ((n + i : ℕ) : ZMod q))]
  apply Fintype.sum_bijective (fun i : Fin q => ((n + (i : ℕ) : ℕ) : ZMod q))
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro i j hij
    simp only at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    have h1 : Nat.ModEq q (n + (i : ℕ)) (n + (j : ℕ)) := hij
    have h2 : Nat.ModEq q (i : ℕ) (j : ℕ) := Nat.ModEq.add_left_cancel' n h1
    have h3 : (i : ℕ) % q = (j : ℕ) % q := h2
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
  · intro i; rfl

/-- Periodicity of the partial sums of a nontrivial character: `S(n + q) = S(n)`. -/
theorem s2g5_partial_sum_add_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (n + q), χ (m : ZMod q) = ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) := by
  have hI : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q) =
      ∑ k ∈ range N, χ ((1 + k : ℕ) : ZMod q) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.add_comm 1 N]
  rw [hI, hI, Finset.sum_range_add]
  have hb := s2g5_sum_consecutive (fun a => χ a) (1 + n)
  have hz : ∑ k ∈ range q, χ ((1 + (n + k) : ℕ) : ZMod q) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one h, ← hb]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_assoc]
  rw [hz, add_zero]

/-- Reduction to one period: `S(n) = S(n % q)` for a nontrivial character. -/
theorem s2g5_partial_sum_mod {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) = ∑ m ∈ Finset.Icc 1 (n % q), χ (m : ZMod q) := by
  have key : ∀ r k : ℕ, ∑ m ∈ Finset.Icc 1 (r + q * k), χ (m : ZMod q) =
      ∑ m ∈ Finset.Icc 1 r, χ (m : ZMod q) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, s2g5_partial_sum_add_period χ h, ih]
  conv_lhs => rw [← Nat.mod_add_div n q]
  exact key _ _

/-- An odd character is nontrivial. -/
theorem s2g5_ne_one_of_odd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h_odd : χ (-1) ≠ 1) : χ ≠ 1 := by
  intro h; apply h_odd; rw [h]; exact MulChar.one_apply isUnit_one.neg

/-- LEAF: sharpened explicit odd Polya-Vinogradov for `q > 1200`, one period, the leaf
`leaf_odd_sharp_bound_large` of P0014's explicit Polya-Vinogradov input restricted to
`n < q`, the range left after the periodicity reduction that opens the Polya Fourier
expansion argument of Pomerance 2011 and Frolenkov and Soundararajan 2013. HARD -/
theorem leaf_odd_sharp_bound_large_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq : 1200 < q) (n : ℕ) (hn : n < q) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  obtain ⟨hK,hH,hHJ⟩ := leaf_period_cutoffs_822 (q := q) (by omega)
  exact (leaf_period_box_bound_822 χ hχ h_odd (by omega) n _ _ hK hH hHJ).trans
    (leaf_period_box_budget_822 hq)

/-- LEAF: the cutoff free odd bound on `8 <= q <= 1200`, one period, the leaf
`leaf_odd_sharp_bound_small` restricted to `n < q`: a finite computation over the odd
primitive characters of each modulus and the `q` values of `n`. Numerically the ratio is
at most `0.7531`, see the header. HARD, a large certified finite computation. -/
theorem leaf_odd_sharp_bound_small_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq8 : 8 ≤ q) (hq : q ≤ 1200) (n : ℕ)
    (hn : n < q) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  by_cases h15 : q ≤ 15
  · exact leaf_period_of_mass_822 χ h_odd hq8 hq n (leaf_period_mass_first_822 hq8 h15 n hn)
  by_cases h676 : 676 ≤ q
  · obtain ⟨hK,hH,hHJ⟩ := leaf_period_cutoffs_822 (q := q) (by omega)
    exact (leaf_period_box_bound_822 χ hχ h_odd (by omega) n _ _ hK hH hHJ).trans
      (leaf_period_box_medium_budget_822 h676)
  by_cases hlast : n+1 < q
  · exact leaf_period_intermediate_822 χ hχ h_odd (by omega) (by omega) n hlast
  have hfull := s2g5_partial_sum_add_period χ (s2g5_ne_one_of_odd χ h_odd) 0
  have hqn : n+1 = q := by omega
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  have hz : χ ((n+1:ℕ):ZMod q) = 0 := by rw [hqn,ZMod.natCast_self]; exact MulChar.map_zero χ
  have he : ∑ m ∈ Icc 1 (n+1), χ (m:ZMod q) = ∑ m ∈ Icc 1 (0:ℕ), χ (m:ZMod q) := by
    rw [hqn]; simpa only [Nat.zero_add] using hfull
  rw [sum_Icc_succ_top (by omega),hz,add_zero] at he
  rw [he]
  simp only [show Icc 1 (0:ℕ) = ∅ by decide, sum_empty, norm_zero]
  refine le_trans ?_ (leaf_period_dyadic_budget_822 hq8 hq)
  positivity

/-- Assembly: exactly the statement of `leaf_odd_sharp_bound_large`, from the one period
leaf and the periodicity reduction. -/
theorem leaf_odd_sharp_bound_large_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq : 1200 < q) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rw [s2g5_partial_sum_mod χ (s2g5_ne_one_of_odd χ h_odd) n]
  exact leaf_odd_sharp_bound_large_period χ hχ h_odd hq (n % q)
    (Nat.mod_lt n (NeZero.pos q))

/-- Assembly: exactly the statement of `leaf_odd_sharp_bound_small`, from the one period
leaf and the periodicity reduction. -/
theorem leaf_odd_sharp_bound_small_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq8 : 8 ≤ q) (hq : q ≤ 1200) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rw [s2g5_partial_sum_mod χ (s2g5_ne_one_of_odd χ h_odd) n]
  exact leaf_odd_sharp_bound_small_period χ hχ h_odd hq8 hq (n % q)
    (Nat.mod_lt n (NeZero.pos q))

/-- LEAF Class EASY. Helfgott page 36, display 4.20. The sharpened
odd input supplies the harmonic truncation bound at every cutoff. -/
theorem leaf_odd_kernel_all_cutoffs_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hodd : χ (-1) ≠ 1) (hq8 : 8 ≤ q) (H : ℕ) (hH : 1 ≤ H) (n : ℕ) :
    ‖∑ m ∈ Icc 1 n, χ (m:ZMod q)‖ ≤
      sqrt q / π * (∑ h ∈ Icc 1 H, (1:ℝ)/h) + 2/5 * (q*log q)/H := by
  refine le_trans ?_ (odd_kernel_cutoff_optimization hq8 H hH)
  rcases le_or_gt q 1200 with hs | hl
  · exact leaf_odd_sharp_bound_small_split χ hχ hodd hq8 hs n
  · exact leaf_odd_sharp_bound_large_split χ hχ hodd hl n

/-- LEAF Class MEDIUM. The three short interval checks reported on
Pomerance page 10 after display 11, for the odd case of Helfgott
page 36, display 4.20. -/
theorem leaf_period_pomerance_short_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (hq : 2 ≤ q) (h44 : q ≤ 44) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m:ZMod q)‖ <
      if q ≤ 12 then sqrt q else if q ≤ 28 then 6 else 10 := by
  obtain ⟨a,b,hab,hb,he⟩ := leaf_period_half_interval_822 χ hodd hq M N
  rw [he]
  have hc := leaf_period_short_certificate_822 q a hq h44 (hab.trans hb)
  have hw := List.all_eq_true.mp hc b (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hw
  have hs : ‖∑ m ∈ Ico a b, χ (m:ZMod q)‖^2 < (periodShortSquare822 q:ℝ) := by
    rcases hw with h | h
    · exact (pow_le_pow_left₀ (norm_nonneg _) (leaf_period_unit_count_822 χ a b) 2).trans_lt
        (by exact_mod_cast h)
    · rw [leaf_period_pair_mass_fast_822] at h
      have hx : (periodPairMass822 q a b:ℝ) < 2*(periodShortSquare822 q:ℝ) := by exact_mod_cast h
      linarith only [hx,leaf_period_pair_mass_822 χ hodd a b]
  have hnorm := lt_sqrt_of_sq_lt hs
  split_ifs with h12 h28
  · simpa [periodShortSquare822,h12] using hnorm
  · simpa [periodShortSquare822,h12,h28,show sqrt (36:ℝ) = 6 by norm_num] using hnorm
  · simpa [periodShortSquare822,h12,h28,show sqrt (100:ℝ) = 10 by norm_num] using hnorm

/-- LEAF Class EASY. Pomerance page 1 defines the interval maximum.
Page 10 after display 11 gives these three strict bounds. A common
multiple of the modulus translates both integer endpoints into the naturals. -/
theorem leaf_period_pomerance_int_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (hq : 2 ≤ q) (h44 : q ≤ 44) (M N : ℤ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ <
      if q ≤ 12 then sqrt q else if q ≤ 28 then 6 else 10 := by
  let d : ℤ := max 0 (-min M N)
  let T : ℤ := (q : ℤ) * d
  have hd : 0 ≤ d := le_max_left _ _
  have hT : d ≤ T := le_mul_of_one_le_left hd (by exact_mod_cast (show 1 ≤ q by omega))
  have hM : 0 ≤ M + T := by dsimp [d] at hT; omega
  have hN : 0 ≤ N + T := by dsimp [d] at hT; omega
  have hzero : (T : ZMod q) = 0 := by simp [T]
  have he : (∑ m ∈ Icc M N, χ (m : ZMod q)) =
      ∑ n ∈ Icc (M+T).toNat (N+T).toNat, χ (n : ZMod q) := by
    apply sum_bij' (fun m _ => (m+T).toNat) (fun n _ => (n:ℤ)-T)
    · intro m hm
      rw [mem_Icc] at hm ⊢
      omega
    · intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    · intro m hm
      rw [mem_Icc] at hm
      omega
    · intro n hn
      omega
    · intro m hm
      have hlo := (mem_Icc.mp hm).1
      have hp : 0 ≤ m+T := by omega
      have eqr : (((m+T).toNat : ℤ) : ZMod q) = (m : ZMod q) := by
        rw [Int.toNat_of_nonneg hp, Int.cast_add, hzero, add_zero]
      simpa only [Int.cast_natCast] using congrArg χ eqr.symm
  rw [he]
  exact leaf_period_pomerance_short_822 χ hodd hq h44 _ _

/-- LEAF Class EASY. Pomerance page 10 after display 11.
The printed right side exceeds six at 13 and ten at 29. -/
theorem leaf_period_printed_thresholds_822 :
    let R := fun q : ℝ => 1/(2*π)*sqrt q*log q + 1/π*sqrt q*log (log q) + sqrt q
    6 < R 13 ∧ 10 < R 29 := by
  dsimp only
  have compare (q s a b C : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hab : 0 ≤ a/2+b)
      (hsq : s ≤ sqrt q) (hl : a ≤ log q) (hc : 0 ≤ C-s)
      (hb : b ≤ 0.693147180 + 1 - (a/2)⁻¹)
      (hn : (C-s)*3.142 < s*(a/2+b)) :
      C < 1/(2*π)*sqrt q*log q + 1/π*sqrt q*log (log q) + sqrt q := by
    have ht := one_sub_inv_le_log_of_pos (half_pos ha)
    rw [log_div ha.ne' (by norm_num)] at ht
    have hll : b ≤ log (log q) := by linarith [log_two_gt_d9, log_le_log ha hl]
    have hpi : (C-s)*π < s*(a/2+b) :=
      (mul_le_mul_of_nonneg_left (by linarith [pi_lt_d4] : π ≤ 3.142) hc).trans_lt hn
    have hprod := mul_le_mul hsq (show a/2 + b ≤ log q/2 + log (log q) by linarith) hab (sqrt_nonneg q)
    calc
      C < s*(a/2+b)/π+s := by linarith [(lt_div_iff₀ pi_pos).2 hpi]
      _ ≤ sqrt q*(log q/2+log (log q))/π+sqrt q := add_le_add (div_le_div_of_nonneg_right hprod pi_pos.le) hsq
      _ = _ := by ring
  constructor
  · have h := log_le_log (by positivity : (0:ℝ) < 2^11) (by norm_num : (2:ℝ)^11 ≤ 13^3)
    rw [log_pow,log_pow] at h
    apply compare 13 3.6 2.5 0.89 6 <;> try norm_num
    · exact (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    · norm_num at h
      linarith [log_two_gt_d9]
  · have h := log_le_log (by positivity : (0:ℝ) < 2^29) (by norm_num : (2:ℝ)^29 ≤ 29^6)
    rw [log_pow,log_pow] at h
    apply compare 29 5.38 3.3 1.08 10 <;> try norm_num
    · exact (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    · norm_num at h
      linarith [log_two_gt_d9]

/-- LEAF Class EASY. Pomerance page 10, display 11 and its finite check.
The three strict short interval bounds imply the printed inequality below 45.
The result also holds for imprimitive odd characters. -/
theorem leaf_period_printed_finite_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (hq : 2 ≤ q) (h44 : q ≤ 44) (M N : ℤ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ <
      1/(2*π)*sqrt q*log q + 1/π*sqrt q*log (log q) + sqrt q := by
  let R := fun x : ℝ => 1/(2*π)*sqrt x*log x + 1/π*sqrt x*log (log x) + sqrt x
  have h3 : 3 ≤ q := by
    by_contra! h
    have he : q = 2 := by omega
    subst q
    exact hodd (by rw [show (-1 : ZMod 2) = 1 by decide, map_one])
  have lbound {x : ℝ} (hx : 3 ≤ x) : 1 ≤ log x :=
    (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hx)
  have mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) : R a ≤ R b := by
    have hl := lbound ha
    have h1 := log_le_log (by linarith : 0 < a) hab
    have h2 := log_le_log (by linarith : 0 < log a) h1
    have hs := sqrt_le_sqrt hab
    apply add_le_add (add_le_add ?_ ?_) hs
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) h1 (by linarith) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) h2 (log_nonneg hl) (by positivity)
  have h := leaf_period_pomerance_int_822 χ hodd hq h44 M N
  change _ < R q
  by_cases h12 : q ≤ 12
  · simp [h12] at h
    have hl := lbound (show (3:ℝ) ≤ q by exact_mod_cast h3)
    have hll := log_nonneg hl
    have hlog : 0 ≤ log (q:ℝ) := by linarith
    apply h.trans_le
    dsimp [R]
    exact le_add_of_nonneg_left (by positivity)
  by_cases h28 : q ≤ 28
  · simp [h12,h28] at h
    exact h.trans_le (leaf_period_printed_thresholds_822.1.le.trans
      (mono (by norm_num : (3:ℝ) ≤ 13) (by exact_mod_cast (show 13 ≤ q by omega))))
  · simp [h12,h28] at h
    exact h.trans_le (leaf_period_printed_thresholds_822.2.le.trans
      (mono (by norm_num : (3:ℝ) ≤ 29) (by exact_mod_cast (show 29 ≤ q by omega))))

end LeanLab.HelfgottMajor.PolyaVinogradov123
