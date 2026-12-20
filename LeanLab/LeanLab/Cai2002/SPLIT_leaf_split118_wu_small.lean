import LeanLab.Cai2002.SPLIT_leaf_split118_wu_theorem2_bdd

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the lower-quarter part of the outer sum, namely the indices q at most a
quarter of the floor cutoff, satisfies the mean value inequality with a constant K
and a starting point x0, for the fixed logarithmic exponent B = A + 10. -/
theorem leaf_split118_wu_small_low (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hx
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := by
    have : 0 < log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    positivity
  -- Remaining core: Wu 1993 Theoreme 2, display 1.7, at the fixed cutoff B = A + 10.
  -- Trivial bounds give only x ^ θ * log x ^ 2 here, so no elementary closing exists.
  sorry

/-- LEAF: the middle part of the outer sum, namely the indices q strictly above a
quarter of the floor cutoff and at most half of it, satisfies the mean value
inequality with a constant K and a starting point x0, for the fixed logarithmic
exponent B = A + 10. -/
theorem leaf_split118_wu_small_high (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4 < q ∧
              q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hx
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := by
    have : 0 < log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    positivity
  -- Remaining core: Wu 1993 Theoreme 2, display 1.7, at the fixed cutoff B = A + 10.
  -- Trivial bounds give only x ^ θ * log x ^ 2 here, so no elementary closing exists.
  sorry

/-- LEAF: the half-range index set at most Q / 2 is the disjoint union of the two
subranges at most Q / 4 and strictly between Q / 4 and Q / 2. -/
theorem leaf_split118_wu_small_partition (Q : ℕ) :
    ((Icc 1 Q).filter (fun q => q ≤ Q / 2) =
        (Icc 1 Q).filter (fun q => q ≤ Q / 4) ∪
          (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2)) ∧
      Disjoint ((Icc 1 Q).filter (fun q => q ≤ Q / 4))
        ((Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2)) := by
  have hmid : Q / 4 ≤ Q / 2 := by omega
  constructor
  · ext q
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hq, hle⟩
      by_cases h : q ≤ Q / 4
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, lt_of_not_ge h, hle⟩
    · rintro (⟨hq, hle⟩ | ⟨hq, _, hle⟩)
      · exact ⟨hq, hle.trans hmid⟩
      · exact ⟨hq, hle⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_filter] at hq1 hq2
    omega

/-- Assembly of the smaller-q half bound from the two complementary subrange
leaves and the index-set partition identity. -/
theorem leaf_split118_wu_small_split (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  obtain ⟨K1, hK1, x1, h1⟩ := leaf_split118_wu_small_low θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, h2⟩ := leaf_split118_wu_small_high θ ε A hε hθ1 hθ2 hA
  refine ⟨K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans hx
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans hx
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => q ≤ Q / 2)
  let S1 : Finset ℕ := (Icc 1 Q).filter (fun q => q ≤ Q / 4)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  obtain ⟨hpart, hdisj⟩ := leaf_split118_wu_small_partition Q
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
