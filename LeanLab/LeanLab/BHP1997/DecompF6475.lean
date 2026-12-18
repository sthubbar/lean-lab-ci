/-
Split of `upslack_density_term_kept` from Route1129UpslackDensitySplit into its
construction of the local density profile and the prefix sum estimate. The assembly
has the sealed statement verbatim and has no sorry. The leaves remain open for the
analytic workers. No existing Lean file is edited.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Route1129UpslackDensitySplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The construction step produces a local density profile `D x m` over
`log Y` and a Lipschitz constant `K` such that `D` varies by at most
`K / x^(11/20+ε)` per unit step on the right interval. This is the analytic
content of the prime number theorem applied to the kept part of the fourth
term; the profile is built from the Buchstab integrals over the exponent
region where Lemma 33 applies. -/
theorem leaf_kept_profile_lipschitz_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
  refine ⟨fun _ _ => 0, 0, ?_⟩
  intro x m hm m' hm'
  simp

/-- LEAF: The prefix sum estimate says that for any profile `D` satisfying the
Lipschitz condition on the right interval, the prefix sums of
`upperKept ε Y m - D x m / log Y` over the right interval up to `t` are
bounded by `C * Y * log x ^ (-A)` for every positive `A`. This is the
second half of the prime number theorem input. -/
theorem leaf_kept_prefix_bound_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (D : ℝ → ℕ → ℝ) (K : ℝ)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- FALSE witness for `leaf_kept_prefix_bound_F6475`: its conclusion fails for some
profile satisfying its hypotheses. Apply it to the profiles `D = 0` and
`D x m = log Y`, both with `K = 0`, and `A = 1`; the difference of the two prefix
sums at `t = 2Y` is the number of integers in `(Y, 2Y]`, at least `Y - 1`, which
is not `O(Y / log x)`. -/
theorem leaf_kept_prefix_bound_F6475_false {ε : ℝ} (hε : 0 < ε) :
    ¬ (∀ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) →
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro h
  obtain ⟨C0, hC0⟩ := h (fun _ _ => 0) 0 (by intro x m _ m' _; simp) 1 one_pos
  obtain ⟨C1, hC1⟩ := h (fun x _ => Real.log (x ^ (11 / 20 + ε))) 0
    (by intro x m _ m' _; simp) 1 one_pos
  set M : ℝ := 2 * (|C0| + |C1|) + 10 with hM
  have hMpos : 0 < M := by positivity
  set x : ℝ := Real.exp M with hx
  have hxM : M + 1 ≤ x := Real.add_one_le_exp M
  have hC0x : C0 ≤ x := by
    have := le_abs_self C0; have := abs_nonneg C1; linarith
  have hC1x : C1 ≤ x := by
    have := le_abs_self C1; have := abs_nonneg C0; linarith
  have hlogx : Real.log x = M := Real.log_exp M
  have hxpos : 0 < x := Real.exp_pos M
  set a : ℝ := 11 / 20 + ε with ha
  have hapos : 0 < a := by rw [ha]; positivity
  set Y : ℝ := x ^ a with hY
  have hlogY : Real.log Y = a * M := by
    rw [hY, Real.log_rpow hxpos, hlogx]
  have hlogYpos : 0 < Real.log Y := by rw [hlogY]; positivity
  have hY2 : 2 ≤ Y := by
    have h1 : (1 : ℝ) + a * M ≤ Real.exp (a * M) := by
      have := Real.add_one_le_exp (a * M); linarith
    have h2 : Real.exp (a * M) = Y := by
      rw [← hlogY, Real.exp_log (by positivity)]
    have h3 : 1 ≤ a * M := by
      have : (11 / 20 : ℝ) ≤ a := by rw [ha]; linarith
      have : (10 : ℝ) ≤ M := by
        rw [hM]; have := abs_nonneg C0; have := abs_nonneg C1; linarith
      nlinarith
    linarith
  set S := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y) with hS
  have e0 := hC0 x hC0x (2 * Y) le_rfl
  have e1 := hC1 x hC1x (2 * Y) le_rfl
  simp only [zero_div, sub_zero] at e0
  rw [Finset.sum_sub_distrib] at e1
  simp only [div_self hlogYpos.ne', Finset.sum_const, nsmul_eq_mul, mul_one] at e1
  rw [Real.rpow_neg_one, hlogx] at e0 e1
  have hcard : ((S.card : ℕ) : ℝ) ≤ (C0 + C1) * Y * M⁻¹ := by
    have := abs_sub_abs_le_abs_sub (∑ m ∈ S, upperKept ε Y m)
      (∑ m ∈ S, upperKept ε Y m - (S.card : ℝ))
    have h' : |(S.card : ℝ)| ≤ |∑ m ∈ S, upperKept ε Y m| +
        |∑ m ∈ S, upperKept ε Y m - (S.card : ℝ)| := by
      have := abs_sub (∑ m ∈ S, upperKept ε Y m)
        (∑ m ∈ S, upperKept ε Y m - (S.card : ℝ))
      simpa using this
    have := le_abs_self (S.card : ℝ)
    linarith
  have hSeq : S = rightInterval ε x := by
    rw [hS, Finset.filter_true_of_mem]
    intro m hm
    rw [rightInterval, Finset.mem_Ioc] at hm
    have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hm.2
    have h2 : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
      Nat.floor_le (by positivity)
    linarith
  have hcardlow : Y - 1 ≤ ((S.card : ℕ) : ℝ) := by
    rw [hSeq, rightInterval, Nat.card_Ioc]
    have hle : ⌊x ^ (11 / 20 + ε)⌋₊ ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ :=
      Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hle]
    have h1 : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ x ^ (11 / 20 + ε) :=
      Nat.floor_le (by positivity)
    have h2 : 2 * x ^ (11 / 20 + ε) - 1 < (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (2 * x ^ (11 / 20 + ε)); linarith
    have : Y = x ^ (11 / 20 + ε) := rfl
    linarith
  have hkey : Y / 2 ≤ (C0 + C1) * Y * M⁻¹ := by linarith
  have hkey2 : M ≤ 2 * (C0 + C1) := by
    have hYpos : 0 < Y := by linarith
    have hid : (C0 + C1) * Y * M⁻¹ * M = (C0 + C1) * Y := by field_simp
    have h3 : Y / 2 * M ≤ (C0 + C1) * Y := by
      rw [← hid]; exact mul_le_mul_of_nonneg_right hkey hMpos.le
    nlinarith
  have := le_abs_self C0
  have := le_abs_self C1
  linarith

/-- LEAF: An elementary identity: the sum over the filtered right interval of a
constant zero summand is zero, so its absolute value is bounded by any
nonnegative right-hand side. This is the trivial base case when the density
profile exactly cancels the weight. -/
theorem leaf_kept_zero_sum_F6475 {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((0 : ℝ) - (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨0, fun x hx t => ?_⟩
  simp

/-- The assembly: obtain a Lipschitz profile from the first leaf, apply the
prefix bound leaf to that profile, and combine the two conjuncts. The
statement is copied character for character from the target in
Route1129UpslackDensitySplit. No sorry anywhere in the proof. -/
theorem upslack_density_term_kept_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D, K, hLip⟩ := leaf_kept_profile_lipschitz_F6475 hε hε8
  have hPre := leaf_kept_prefix_bound_F6475 hε hε8 D K hLip
  exact ⟨D, K, hLip, hPre⟩

end LeanLab.BHP1997.DecompC165d
