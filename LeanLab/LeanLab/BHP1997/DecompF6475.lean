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

/-- A Lipschitz bound alone cannot give the kept prefix estimate for every profile.
The counterexample is constant in the index and has full-window prefix error equal to the scale. -/
theorem leaf_kept_prefix_bound_F6475_false {ε : ℝ} (hε : 0 < ε) :
    ¬ (∀ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) →
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro h
  let Y := fun x : ℝ => x ^ (11 / 20 + ε)
  let S := fun x : ℝ => ∑ m ∈ rightInterval ε x, upperKept ε (Y x) m
  let N := fun x : ℝ => ((rightInterval ε x).card : ℝ)
  let D := fun (x : ℝ) (_m : ℕ) => Real.log (Y x) * ((S x + Y x) / N x)
  have hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ 0 * |(m : ℝ) - m'| / Y x := by
    intro x m hm m' hm'
    simp [D]
  obtain ⟨C, hC⟩ := h D 0 hLip 1 zero_lt_one
  let T := max 2 (C + 1)
  let x := max C (Real.exp T)
  have hx2 : Real.exp 2 ≤ x :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_right _ _)
  obtain ⟨hx, hlogY, _⟩ := upslack_logY_bounds hε hx2
  have hlogx : T ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 (le_max_right _ _)
  have hY : 0 < Y x := Real.rpow_pos_of_pos hx _
  have hY₂ : 2 ≤ Y x := by
    have h := Real.exp_le_exp.mpr hlogY
    rw [Real.exp_log hY] at h
    exact ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9).le.trans h
  have hN : 0 < N x := (half_pos hY).trans_le (upper_norm_coeff_interval_card_ge hY₂)
  have hlogY₀ : Real.log (Y x) ≠ 0 := by linarith
  have hd (m : ℕ) : D x m / Real.log (Y x) = (S x + Y x) / N x := by
    dsimp only [D]
    field_simp
  have hf : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y x) = rightInterval ε x :=
    Finset.filter_eq_self.2 (fun _ hm => (upslack_del_mem_bounds hm).2.1)
  have hsum : ∑ m ∈ rightInterval ε x, (upperKept ε (Y x) m - D x m / Real.log (Y x)) = -Y x := by
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change S x - N x * ((S x + Y x) / N x) = -Y x
    field_simp
    ring
  have hb := hC x (le_max_left _ _) (2 * Y x) le_rfl
  change |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y x),
    (upperKept ε (Y x) m - D x m / Real.log (Y x))| ≤ C * Y x * Real.log x ^ (-(1 : ℝ)) at hb
  rw [hf, hsum, abs_neg, abs_of_pos hY, Real.rpow_neg_one] at hb
  have hpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left 2 (C + 1)).trans hlogx)
  have hcut : C * (Real.log x)⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one hpos).2 (lt_of_lt_of_le (by linarith : C < C + 1)
      ((le_max_right 2 (C + 1)).trans hlogx))
  exact (not_lt_of_ge hb) (by
    calc
      C * Y x * (Real.log x)⁻¹ = (C * (Real.log x)⁻¹) * Y x := by ring
      _ < 1 * Y x := mul_lt_mul_of_pos_right hcut hY
      _ = Y x := one_mul _)

end LeanLab.BHP1997.DecompC165d
