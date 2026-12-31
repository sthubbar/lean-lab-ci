/-
Split of the LEAF `leaf_split118_wu_large`: the larger-q half of the outer sum is
divided into two consecutive quarter ranges of the floor cutoff, and the two range
estimates are summed using the index-set partition identity.  Each leaf is one range
inequality or one finite index identity, strictly easier than the full larger-q
statement; the assembly keeps the exact statement of the target.

* LEAF `leaf_split118_wu_large_low`: the indices strictly above half of the floor
  cutoff and at most three quarters of it.
* LEAF `leaf_split118_wu_large_high`: the indices strictly above three quarters of
  the floor cutoff and at most the floor cutoff.
* LEAF `leaf_split118_wu_large_partition`: the larger-q half is the disjoint union
  of those two index sets.
* `leaf_split118_wu_large_split`: the exact statement of the target assembled from
  the three LEAFs.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.SPLIT_leaf_split118_wu_theorem2_bdd

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- For `x ≥ e`, `log x ≥ 1`. -/
theorem split118_wu_large_one_le_log {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ log x := by
  have hpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hx

/-- For `x ≥ e`, the right side `x ^ θ / log x ^ A` of the mean value bound is positive. -/
theorem split118_wu_large_rhs_pos (θ A : ℝ) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    0 < 1 * x ^ θ / log x ^ A := by
  have hpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 0 < log x := lt_of_lt_of_le one_pos (split118_wu_large_one_le_log hx)
  rw [one_mul]
  exact div_pos (Real.rpow_pos_of_pos hpos θ) (Real.rpow_pos_of_pos hlog A)

/-- The inner Wu sum with coefficients bounded by one is at most the sum of the
absolute kernels. Used on both quarter ranges of the larger-q half. -/
theorem split118_wu_large_inner_abs_le_t13573 (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (z h : ℝ) (q a : ℕ) (S : Finset ℕ) :
    |∑ l ∈ S, g l * wuH1 z h q a l| ≤ ∑ l ∈ S, |wuH1 z h q a l| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg l)

/-- Restricting a nonnegative outer sum from the full cutoff interval to a
quarter range can only decrease the sum. -/
theorem split118_wu_large_sum_subset_t13573 {S T : Finset ℕ} (hST : S ⊆ T)
    (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    ∑ q ∈ S, F q ≤ ∑ q ∈ T, F q :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => hF _

/-- At most `(M - m) / q + 1` integers of `(m, M]` lie in one residue class. -/
theorem card_Ioc_modEq_le_t13573 (m M q r : ℕ) (hq : 0 < q) (hmM : m ≤ M) :
    (((Ioc m M).filter (fun n => n % q = r % q)).card : ℝ) ≤ ((M : ℝ) - m) / q + 1 := by
  set c := m + 1
  have hinj : Set.InjOn (fun n => (n - c) / q)
      (((Ioc m M).filter (fun n => n % q = r % q) : Finset ℕ) : Set ℕ) := by
    intro n1 h1 n2 h2 he
    simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at h1 h2
    have hmod : (n1 - c) % q = (n2 - c) % q := by
      have : n1 - c + c ≡ n2 - c + c [MOD q] := by
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
        exact h1.2.trans h2.2.symm
      exact Nat.ModEq.add_right_cancel' c this
    have e1 := Nat.div_add_mod (n1 - c) q
    have e2 := Nat.div_add_mod (n2 - c) q
    rw [he, hmod] at e1
    omega
  have hmaps : ∀ n ∈ (Ioc m M).filter (fun n => n % q = r % q),
      (n - c) / q ∈ range ((M - c) / q + 1) := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    rw [mem_range]
    have : (n - c) / q ≤ (M - c) / q := Nat.div_le_div_right (by omega)
    omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hcard
  have h1 : (((M - c) / q : ℕ) : ℝ) ≤ ((M - c : ℕ) : ℝ) / q := Nat.cast_div_le
  have h2 : ((M - c : ℕ) : ℝ) ≤ (M : ℝ) - m := by
    rcases Nat.lt_or_ge M c with h | h
    · rw [Nat.sub_eq_zero_of_le h.le]
      have : (m : ℝ) ≤ M := by exact_mod_cast hmM
      simp; linarith
    · rw [Nat.cast_sub h]; simp [c]; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc (((Ioc m M).filter (fun n => n % q = r % q)).card : ℝ)
      ≤ (((M - c) / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (((M - c) / q : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ ((M : ℝ) - m) / q + 1 := by
        have : ((M - c : ℕ) : ℝ) / q ≤ ((M : ℝ) - m) / q :=
          div_le_div_of_nonneg_right h2 hq'.le
        linarith

/-- LEAF: the lower-quarter part of the larger-q half, namely the indices q strictly
above half of the floor cutoff and at most three quarters of it, satisfies the mean
value inequality with a constant K and a starting point x0, for the fixed logarithmic
exponent B = A + 10. -/
theorem leaf_split118_wu_large_low (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q ∧
              q ≤ 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hlog : 1 ≤ log x := split118_wu_large_one_le_log hx
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := split118_wu_large_rhs_pos θ A hx
  -- Route 1: replace the inner signed sum by the sum of |wuH1|. The resulting
  -- double sum of absolute kernels is the triangle bound, which loses the
  -- cancellation Wu 1993 Theoreme 2 uses.
  have htri :
      ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
          (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q ∧
            q ≤ 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4),
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuH1 (z q) (h q) q (a q) l| ≤
      ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
          (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q ∧
            q ≤ 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4),
        ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          |wuH1 (z q) (h q) q (a q) l| := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact split118_wu_large_inner_abs_le_t13573 g hg (z q) (h q) q (a q) _
  -- Remaining core after the triangle reduction: a mean value bound for the
  -- absolute kernels on Q/2 < q ≤ 3Q/4. Wu 1993 Theoreme 2 display 1.7.
  sorry

/-- LEAF: the upper-quarter part of the larger-q half, namely the indices q strictly
above three quarters of the floor cutoff and at most the floor cutoff, satisfies the
mean value inequality with a constant K and a starting point x0, for the fixed
logarithmic exponent B = A + 10. -/
theorem leaf_split118_wu_large_high (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4 < q ∧
              q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hlog : 1 ≤ log x := split118_wu_large_one_le_log hx
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := split118_wu_large_rhs_pos θ A hx
  -- Route 1: triangle inequality on the inner sum, same as the lower quarter.
  have htri :
      ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
          (fun q => 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4 < q ∧
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊),
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuH1 (z q) (h q) q (a q) l| ≤
      ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
          (fun q => 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4 < q ∧
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊),
        ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          |wuH1 (z q) (h q) q (a q) l| := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact split118_wu_large_inner_abs_le_t13573 g hg (z q) (h q) q (a q) _
  -- Remaining core after the triangle reduction: a mean value bound for the
  -- absolute kernels on 3Q/4 < q ≤ Q. Wu 1993 Theoreme 2 display 1.7.
  sorry

/-- LEAF: the larger-q half index set above Q / 2 is the disjoint union of the two
subranges strictly above Q / 2 and at most 3 Q / 4, and strictly above 3 Q / 4 and
at most Q. -/
theorem leaf_split118_wu_large_partition (Q : ℕ) :
    ((Icc 1 Q).filter (fun q => Q / 2 < q) =
        (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4) ∪
          (Icc 1 Q).filter (fun q => 3 * Q / 4 < q ∧ q ≤ Q)) ∧
      Disjoint ((Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4))
        ((Icc 1 Q).filter (fun q => 3 * Q / 4 < q ∧ q ≤ Q)) := by
  have hmid : Q / 2 ≤ 3 * Q / 4 := by omega
  constructor
  · ext q
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hq, hgt⟩
      by_cases hle : q ≤ 3 * Q / 4
      · exact Or.inl ⟨hq, hgt, hle⟩
      · exact Or.inr ⟨hq, lt_of_not_ge hle, hq.2⟩
    · rintro (⟨hq, hgt, _⟩ | ⟨hq, hgt, _⟩)
      · exact ⟨hq, hgt⟩
      · exact ⟨hq, lt_of_le_of_lt hmid hgt⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_filter] at hq1 hq2
    omega

/-- Assembly of the larger-q half bound from the two complementary subrange leaves and
the index-set partition identity. -/
theorem leaf_split118_wu_large_split (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  obtain ⟨K1, hK1, x1, h1⟩ := leaf_split118_wu_large_low θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, h2⟩ := leaf_split118_wu_large_high θ ε A hε hθ1 hθ2 hA
  refine ⟨K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans hx
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans hx
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q)
  let S1 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => 3 * Q / 4 < q ∧ q ≤ Q)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  obtain ⟨hpart, hdisj⟩ := leaf_split118_wu_large_partition Q
  have hpart' : S = S1 ∪ S2 := by
    simpa only [S, S1, S2] using hpart
  have hdisj' : Disjoint S1 S2 := by
    simpa only [S1, S2] using hdisj
  have hsum : (∑ q ∈ S, F q) = (∑ q ∈ S1, F q) + (∑ q ∈ S2, F q) := by
    rw [hpart', Finset.sum_union hdisj']
  have hb1 : (∑ q ∈ S1, F q) ≤ K1 * x ^ θ / log x ^ A := by
    simpa only [S1, F, Q] using h1 x hx1 g hg a h z ha hh hz
  have hb2 : (∑ q ∈ S2, F q) ≤ K2 * x ^ θ / log x ^ A := by
    simpa only [S2, F, Q] using h2 x hx2 g hg a h z ha hh hz
  change (∑ q ∈ S, F q) ≤ (K1 + K2) * x ^ θ / log x ^ A
  rw [hsum]
  calc
    (∑ q ∈ S1, F q) + (∑ q ∈ S2, F q)
        ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add hb1 hb2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring


end LeanLab.Cai2002
