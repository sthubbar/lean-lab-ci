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
  obtain ⟨K, hK, x0, hlarge⟩ := leaf_split118_wu_large θ ε A hε hθ1 hθ2 hA
  refine ⟨K, hK, x0, ?_⟩
  intro x hx g hg a h z ha hh hz
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  have hsub : S ⊆ S2 := by
    intro q hq
    simp only [S, S2, mem_filter, mem_Icc] at hq ⊢
    rcases hq with ⟨hq, hgt, _⟩
    exact ⟨hq, hgt⟩
  have :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (hlarge x hx g hg a h z ha hh hz)
  simpa only [S, S2, F, Q] using this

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
  obtain ⟨K, hK, x0, hlarge⟩ := leaf_split118_wu_large θ ε A hε hθ1 hθ2 hA
  refine ⟨K, hK, x0, ?_⟩
  intro x hx g hg a h z ha hh hz
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => 3 * Q / 4 < q ∧ q ≤ Q)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  have hmid : Q / 2 ≤ 3 * Q / 4 := by omega
  have hsub : S ⊆ S2 := by
    intro q hq
    simp only [S, S2, mem_filter, mem_Icc] at hq ⊢
    rcases hq with ⟨hq, hgt, _⟩
    exact ⟨hq, lt_of_le_of_lt hmid hgt⟩
  have :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (hlarge x hx g hg a h z ha hh hz)
  simpa only [S, S2, F, Q] using this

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
