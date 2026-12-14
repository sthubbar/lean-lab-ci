/-
P0069 Baker Harman Pintz 1997, Section 5, pages 43 to 53. A split of the OPEN leaf
`upslack_nonprincipal_prefix` of Prep1121UpslackRoute that follows the paper's route
for the non-principal character estimate: partial summation against the slowly varying
factor `v / D` reduces to the twisted prefix sums of the raw weight b1, which are
`O(Y L^{-A})` by the Siegel-Walfisz theorem applied to g, h, j and the kept part of k.
The paper leaves this implicit in "from the prime number theorem". HARD.
New file, no new definition, the sealed statement is untouched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- If `rightInterval ε x` is nonempty then `x ^ (11 / 20 + ε) > 0`. -/
private lemma rpow_pos_of_mem_rightInterval {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x) :
    0 < x ^ (11 / 20 + ε) := by
  by_contra h
  push_neg at h
  have h2 : ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have h1 := (Finset.mem_Ioc.mp hm).1
  have h3 : m ≤ 0 := by rw [← h2]; exact (Finset.mem_Ioc.mp hm).2
  have h4 : 1 ≤ m := by omega
  omega

/-- Reciprocal Lipschitz bound: the factor `v / D x ·` has bounded variation on
`rightInterval ε x`, with constant `|v| * max K 0 / c ^ 2`. -/
private lemma invD_lip {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ K' : ℝ, ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(v : ℝ) / D x m - (v : ℝ) / D x m'| ≤ K' * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
  refine ⟨|v| * max K 0 / c ^ 2, ?_⟩
  intro x m hm m' hm'
  have hX : 0 < x ^ (11 / 20 + ε) := rpow_pos_of_mem_rightInterval hm
  have hDm : 0 < D x m := lt_of_lt_of_le hc (hDc x m)
  have hDm' : 0 < D x m' := lt_of_lt_of_le hc (hDc x m')
  have hden : c ^ 2 ≤ D x m * D x m' := by nlinarith [hDc x m, hDc x m', hc, hDm, hDm']
  have hnum : |D x m - D x m'| ≤ max K 0 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
    have h1 := hDLip x m hm m' hm'
    have h2 : K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)
        ≤ max K 0 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
      gcongr
      exact le_max_left K 0
    linarith
  have hkey : (v : ℝ) / D x m - (v : ℝ) / D x m'
      = v * (D x m' - D x m) / (D x m * D x m') := by
    field_simp
  rw [hkey, abs_div, abs_mul, abs_of_pos (mul_pos hDm hDm'), abs_sub_comm (D x m') (D x m)]
  have step1 : |v| * |D x m - D x m'| / (D x m * D x m') ≤ |v| * |D x m - D x m'| / c ^ 2 := by
    gcongr
  have step2 : |v| * |D x m - D x m'| / c ^ 2 ≤
      |v| * (max K 0 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) / c ^ 2 := by
    gcongr
  have heq : |v| * (max K 0 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) / c ^ 2 =
      |v| * max K 0 / c ^ 2 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
    field_simp
  calc |v| * |D x m - D x m'| / (D x m * D x m')
      ≤ |v| * |D x m - D x m'| / c ^ 2 := step1
    _ ≤ |v| * (max K 0 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) / c ^ 2 := step2
    _ = |v| * max K 0 / c ^ 2 * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := heq

/-- The Abel range `Icc (⌊Y⌋+1) ⌊2Y⌋` is the paper's interval `rightInterval ε x`. -/
private lemma Icc_floor_eq_rightInterval {ε x : ℝ} :
    Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊ = rightInterval ε x := by
  rw [rightInterval]
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Inside the Abel range, filtering by `min t n` agrees with filtering the shorter range by `t`. -/
private lemma filter_min_eq {ε x t : ℝ} {n : ℕ}
    (hn : n ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊) :
    (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ min t (n : ℝ))
      = (Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) n).filter (fun m : ℕ => (m : ℝ) ≤ t) := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  ext m
  simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, by exact_mod_cast le_trans h3 (min_le_right t (n : ℝ))⟩,
      le_trans h3 (min_le_left t (n : ℝ))⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, le_trans h2 hn2⟩, le_min h3 (by exact_mod_cast h2)⟩

/-- LEAF: The reciprocal factor `v / D x m` has bounded variation on the interval
`rightInterval ε x` because `D x m` is bounded below by `c > 0` and has Lipschitz
variation at most `K * |m - m'| / x^(11/20 + ε)`. The variation of `v / D` is at most
`|v| * K / c^2 * |m - m'| / x^(11/20 + ε)`. This is a simple calculus estimate. -/
theorem LEAF_invDLip
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ K' : ℝ, ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(v : ℝ) / D x m - (v : ℝ) / D x m'| ≤ K' * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) :=
  invD_lip v hc hDc hDLip

/-- LEAF: The character sum of the raw weight b1 against a non-principal character
χ modulo q (with q ≤ log^A x) over the interval `rightInterval ε x` filtered by `m ≤ t`
is bounded by `C * x^(11/20 + ε) * log x^(-A)` for any A > 0. This is the Siegel-Walfisz
estimate for the products of primes in g, h, j and the kept part of k, as stated on
page 53 "from the prime number theorem". -/
theorem LEAF_rawCharSumBound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, _hC, hC⟩ := upper_raw_nonprincipal_prefix hε hε8 A hA
  exact ⟨C, hC⟩

/-! ### Abel summation helpers, used by `LEAF_partialSumTransfer` -/

/-- Discrete summation by parts (Abel), complex coefficients against a real factor:
`∑_{a ≤ n ≤ b} f n h n = (∑_{a ≤ m ≤ b} f m) h b + ∑_{a ≤ n < b} (∑_{a ≤ m ≤ n} f m) (h n - h (n+1))`. -/
private lemma sum_by_parts_C (f : ℕ → ℂ) (h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, f n * (h n : ℂ) =
      (∑ m ∈ Finset.Icc a b, f m) * (h b : ℂ) +
        ∑ n ∈ Finset.Ico a b,
          (∑ m ∈ Finset.Icc a n, f m) * ((h n - h (n + 1) : ℝ) : ℂ) := by
  induction' b, hab using Nat.le_induction with k hk ih
  · rw [Finset.Icc_self, Finset.Ico_self, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_empty, add_zero]
  · have h1 : a ≤ k + 1 := le_trans hk (Nat.le_succ k)
    have hL : ∑ n ∈ Finset.Icc a (k + 1), f n * (h n : ℂ) =
        ∑ n ∈ Finset.Icc a k, f n * (h n : ℂ) + f (k + 1) * (h (k + 1) : ℂ) :=
      Finset.sum_Icc_succ_top h1 (fun n => f n * (h n : ℂ))
    have hS : ∑ m ∈ Finset.Icc a (k + 1), f m =
        ∑ m ∈ Finset.Icc a k, f m + f (k + 1) :=
      Finset.sum_Icc_succ_top h1 f
    have hI : ∑ n ∈ Finset.Ico a (k + 1),
          (∑ m ∈ Finset.Icc a n, f m) * ((h n - h (n + 1) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ico a k,
            (∑ m ∈ Finset.Icc a n, f m) * ((h n - h (n + 1) : ℝ) : ℂ) +
          (∑ m ∈ Finset.Icc a k, f m) * ((h k - h (k + 1) : ℝ) : ℂ) :=
      Finset.sum_Ico_succ_top hk (fun n => (∑ m ∈ Finset.Icc a n, f m) * ((h n - h (n + 1) : ℝ) : ℂ))
    rw [hL, ih, hS, hI]
    push_cast
    ring

/-- Norm bound from the Abel identity: if every partial sum of `f` over `Icc lo ·` is bounded by
`B` and `B ≥ 0`, then `‖∑ f n g n‖ ≤ B * (|g hi| + ∑_{n<hi} |g n - g (n+1)|)`. -/
private lemma abel_norm_bound (f : ℕ → ℂ) (g : ℕ → ℝ) {lo hi : ℕ} (hlo : lo ≤ hi)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ n ∈ Finset.Icc lo hi, ‖∑ m ∈ Finset.Icc lo n, f m‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc lo hi, f n * (g n : ℂ)‖ ≤
      B * (|g hi| + ∑ n ∈ Finset.Ico lo hi, |g n - g (n + 1)|) := by
  rw [sum_by_parts_C f g hlo]
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖(∑ m ∈ Finset.Icc lo hi, f m) * (g hi : ℂ)‖ ≤ B * |g hi| := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (hB hi (by rw [Finset.mem_Icc]; exact ⟨hlo, le_rfl⟩)) (abs_nonneg _)
  have h2 : ‖∑ n ∈ Finset.Ico lo hi,
        (∑ m ∈ Finset.Icc lo n, f m) * ((g n - g (n + 1) : ℝ) : ℂ)‖
      ≤ B * ∑ n ∈ Finset.Ico lo hi, |g n - g (n + 1)| := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (hB n (Finset.Ico_subset_Icc_self hn)) (abs_nonneg _)
  calc ‖(∑ m ∈ Finset.Icc lo hi, f m) * (g hi : ℂ)‖ +
        ‖∑ n ∈ Finset.Ico lo hi,
          (∑ m ∈ Finset.Icc lo n, f m) * ((g n - g (n + 1) : ℝ) : ℂ)‖
      ≤ B * |g hi| + B * ∑ n ∈ Finset.Ico lo hi, |g n - g (n + 1)| := add_le_add h1 h2
    _ = B * (|g hi| + ∑ n ∈ Finset.Ico lo hi, |g n - g (n + 1)|) := by ring

/-- LEAF: Partial summation transfers the raw character sum bound to the normalized
coefficient `v / D x m`. If the raw weight b1 has character sum bounded by
`C * Y * log x^(-A)` and the factor `v / D` has variation bounded by
`K' * |m - m'| / Y`, then the sum with factor `v / D` is bounded by
`C' * Y * log x^(-A)` with `C'` depending on `C`, `K'`, and `|v|/c`. -/
theorem LEAF_partialSumTransfer
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    → (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  rintro ⟨C₀, hC₀⟩
  obtain ⟨K', hK'⟩ := invD_lip (ε := ε) v hc hDc hDLip
  let C' : ℝ := max (max C₀ 0) (max (max C₀ 0 * (|v| / c + max K' 0)) 4)
  have hC'def : C' = max (max C₀ 0) (max (max C₀ 0 * (|v| / c + max K' 0)) 4) := rfl
  have hC't : max (max C₀ 0 * (|v| / c + max K' 0)) 4 ≤ C' := by
    rw [hC'def]; exact le_max_right _ _
  have hC'b : max C₀ 0 ≤ C' := by rw [hC'def]; exact le_max_left _ _
  have hC'4 : (4 : ℝ) ≤ C' := le_trans (le_max_right _ _) hC't
  have hC'k : max C₀ 0 * (|v| / c + max K' 0) ≤ C' := le_trans (le_max_left _ _) hC't
  refine ⟨C', ?_⟩
  intro x hx q hq hqA χ hχ t ht
  have hx4 : (4 : ℝ) ≤ x := le_trans hC'4 hx
  have hxC₀ : C₀ ≤ x := le_trans (le_trans (le_max_left C₀ 0) hC'b) hx
  have hC₀0 : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  have hK'0 : (0 : ℝ) ≤ max K' 0 := le_max_right _ _
  have hp_pos : (0 : ℝ) < 11 / 20 + ε := by linarith
  have hp_ge : (1 / 2 : ℝ) ≤ 11 / 20 + ε := by linarith
  have hY2 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
    have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_ge
    have h2 : (4 : ℝ) ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow (by norm_num) hx4 (le_of_lt hp_pos)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hlogA : (0 : ℝ) < Real.log x ^ (-A) := Real.rpow_pos_of_pos hlogx _
  have hlo_hi : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := by
    have ha := Nat.lt_floor_add_one (2 * x ^ (11 / 20 + ε))
    have hb := Nat.floor_le (le_of_lt hY0)
    have h1 : ((⌊x ^ (11 / 20 + ε)⌋₊ + 1 : ℕ) : ℝ) < (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1.le
  have hmain : ‖∑ m ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        (if (m : ℝ) ≤ t then (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) else 0) *
          ((v / D x m : ℝ) : ℂ)‖
      = ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)) *
            ((v / D x m : ℝ) : ℂ)‖ := by
    congr 1
    rw [Icc_floor_eq_rightInterval, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m hm
    by_cases h : (m : ℝ) ≤ t <;> simp [h]
  have hB0 : (0 : ℝ) ≤ max C₀ 0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have h := mul_nonneg (mul_nonneg hC₀0 (le_of_lt hY0)) (le_of_lt hlogA)
    linarith
  have hB : ∀ n ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      ‖∑ m ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) n,
          (if (m : ℝ) ≤ t then (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)
            else 0)‖
        ≤ max C₀ 0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro n hn
    have h1 : ∑ m ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) n,
          (if (m : ℝ) ≤ t then (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)
            else 0)
        = ∑ m ∈ (Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) n).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) := by
      rw [Finset.sum_filter]
    rw [h1, ← filter_min_eq hn]
    have hraw := hC₀ x hxC₀ q hq hqA χ hχ (min t (n : ℝ)) (le_trans (min_le_left _ _) ht)
    refine le_trans hraw ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (le_of_lt hY0)) (le_of_lt hlogA)
  have habel := abel_norm_bound
    (fun m => if (m : ℝ) ≤ t then (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)
      else 0)
    (fun m : ℕ => v / D x m) hlo_hi hB0 hB
  have hfac : |v / D x ⌊2 * x ^ (11 / 20 + ε)⌋₊| +
        ∑ n ∈ Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
          |v / D x n - v / D x (n + 1)|
      ≤ |v| / c + max K' 0 := by
    have h1 : |v / D x ⌊2 * x ^ (11 / 20 + ε)⌋₊| ≤ |v| / c := by
      have hD : (0 : ℝ) < D x ⌊2 * x ^ (11 / 20 + ε)⌋₊ := lt_of_lt_of_le hc (hDc x _)
      rw [abs_div, abs_of_pos hD]
      exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hDc x _)
    have h2 : ∑ n ∈ Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
          |v / D x n - v / D x (n + 1)| ≤ max K' 0 := by
      have hstep : ∀ n ∈ Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
          |v / D x n - v / D x (n + 1)| ≤ max K' 0 / x ^ (11 / 20 + ε) := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
        have hnR : n ∈ rightInterval ε x := by
          rw [← Icc_floor_eq_rightInterval]
          exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩
        have hnR' : n + 1 ∈ rightInterval ε x := by
          rw [← Icc_floor_eq_rightInterval]
          exact Finset.mem_Icc.mpr ⟨by omega, hn2⟩
        have hk := hK' x n hnR (n + 1) hnR'
        have habs : |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by
          have hcast : (n : ℝ) - ((n + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
          rw [hcast]
          norm_num
        rw [habs, mul_one] at hk
        refine le_trans hk ?_
        gcongr
        exact le_max_left K' 0
      refine le_trans (Finset.sum_le_sum hstep) ?_
      have hcardIco : (Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊).card
          = ⌊2 * x ^ (11 / 20 + ε)⌋₊ - (⌊x ^ (11 / 20 + ε)⌋₊ + 1) := by simp
      have hcard : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ - (⌊x ^ (11 / 20 + ε)⌋₊ + 1) : ℕ) : ℝ)
          ≤ x ^ (11 / 20 + ε) := by
        rw [Nat.cast_sub hlo_hi]
        push_cast
        have h1 : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
          Nat.floor_le (by linarith)
        have h2 : x ^ (11 / 20 + ε) < (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith
      calc ∑ n ∈ Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
              (max K' 0 / x ^ (11 / 20 + ε))
          = ((Finset.Ico (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊).card : ℝ) *
              (max K' 0 / x ^ (11 / 20 + ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((⌊2 * x ^ (11 / 20 + ε)⌋₊ - (⌊x ^ (11 / 20 + ε)⌋₊ + 1) : ℕ) : ℝ) *
              (max K' 0 / x ^ (11 / 20 + ε)) := by rw [hcardIco]
        _ ≤ x ^ (11 / 20 + ε) * (max K' 0 / x ^ (11 / 20 + ε)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hK'0 (le_of_lt hY0))
        _ = max K' 0 := by
            rw [mul_comm]
            exact div_mul_cancel₀ _ (ne_of_gt hY0)
    linarith
  have key : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)‖
      = ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)) *
            ((v / D x m : ℝ) : ℂ)‖ := by
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m hm
    obtain ⟨hmR, hmt⟩ := Finset.mem_filter.mp hm
    simp only [upperNormCoeff,
      if_pos (show 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x from ⟨hY2, hmR⟩)]
    push_cast
    ring
  rw [key]
  calc ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)) *
            ((v / D x m : ℝ) : ℂ)‖
      = ‖∑ m ∈ Finset.Icc (⌊x ^ (11 / 20 + ε)⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊,
          (if (m : ℝ) ≤ t then (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)
            else 0) * ((v / D x m : ℝ) : ℂ)‖ := by rw [hmain]
    _ ≤ max C₀ 0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) * (|v| / c + max K' 0) :=
        le_trans habel (mul_le_mul_of_nonneg_left hfac hB0)
    _ ≤ C' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        have h2 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
          mul_nonneg (le_of_lt hY0) (le_of_lt hlogA)
        calc max C₀ 0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) * (|v| / c + max K' 0)
            = (max C₀ 0 * (|v| / c + max K' 0)) *
                (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
          _ ≤ C' * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
              mul_le_mul_of_nonneg_right hC'k h2
          _ = C' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

/-- Assembly: The non-principal prefix estimate for the normalized coefficient
`v / D x m`. This is the exact statement of `upslack_nonprincipal_prefix` from
Prep1121UpslackRoute, proved from the three leaves above with no sorry. -/
theorem upslack_nonprincipal_prefix_F8478
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have h₁ : ∃ K' : ℝ, ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(v : ℝ) / D x m - (v : ℝ) / D x m'| ≤ K' * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
    apply LEAF_invDLip hε hε8 v hc hDc hDLip
  have h₂ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply LEAF_rawCharSumBound hε hε8 hA
  have h₃ : (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ( (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) )‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    → (∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    apply LEAF_partialSumTransfer hε hε8 v hc hDc hDLip hA
  have h₄ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    exact h₃ h₂
  exact h₄

end LeanLab.BHP1997.DecompC165d