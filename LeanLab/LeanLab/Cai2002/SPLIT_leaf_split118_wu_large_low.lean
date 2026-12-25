/-
Split of the lower-quarter larger-q estimate into two consecutive subranges.  The
assembly uses the disjoint finite-sum decomposition and adds the two constants.
-/
import LeanLab.Cai2002.SPLIT_leaf_split118_wu_large

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- The first subrange lies inside the lower-quarter index set. -/
theorem split118_wu_large_low_left_subset (Q : ℕ) :
    (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8) ⊆
      (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4) := by
  intro q hq
  simp only [mem_filter, mem_Icc] at hq ⊢
  omega

/-- The second subrange lies inside the lower-quarter index set. -/
theorem split118_wu_large_low_right_subset (Q : ℕ) :
    (Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4) ⊆
      (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4) := by
  intro q hq
  simp only [mem_filter, mem_Icc] at hq ⊢
  omega

/-- A bound for a nonnegative sum over a finite set bounds the sum over any subset. -/
theorem split118_wu_large_low_sum_mono {S T : Finset ℕ} (hST : S ⊆ T) (F : ℕ → ℝ)
    (hF : ∀ q, 0 ≤ F q) {M : ℝ} (hT : ∑ q ∈ T, F q ≤ M) : ∑ q ∈ S, F q ≤ M :=
  (Finset.sum_le_sum_of_subset_of_nonneg hST (fun q _ _ => hF q)).trans hT

/-- LEAF: the first subrange estimate, for q strictly above half of the floor cutoff
and at most five eighths of it. -/
theorem leaf_split118_wu_large_low_left (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q ∧
              q ≤ 5 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- LEAF: the second subrange estimate, for q strictly above five eighths of the
floor cutoff and at most three quarters of it. -/
theorem leaf_split118_wu_large_low_right (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => 5 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8 < q ∧
              q ≤ 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  obtain ⟨K, hK, x0, hx0⟩ :=
    leaf_split118_wu_large_low θ ε A hε hθ1 hθ2 hA
  refine ⟨K, hK, x0, ?_⟩
  intro x hx g hg a h z ha hh hz
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ :=
    (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4)
  let T : Finset ℕ :=
    (Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  have hsub : T ⊆ S := by
    simpa only [S, T] using split118_wu_large_low_right_subset Q
  have hbound : ∑ q ∈ S, F q ≤ K * x ^ θ / log x ^ A := by
    simpa only [S, F, Q] using hx0 x hx g hg a h z ha hh hz
  exact split118_wu_large_low_sum_mono hsub F (fun q => abs_nonneg _) hbound

/-- LEAF: the lower-quarter index set is the disjoint union of its parts below and
above five eighths of the floor cutoff. -/
theorem leaf_split118_wu_large_low_partition (Q : ℕ) :
    ((Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4) =
        (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8) ∪
          (Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)) ∧
      Disjoint ((Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8))
        ((Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)) := by
  have hmid : 5 * Q / 8 ≤ 3 * Q / 4 := by omega
  constructor
  · ext q
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hq, hgt, hle⟩
      by_cases hle' : q ≤ 5 * Q / 8
      · exact Or.inl ⟨hq, hgt, hle'⟩
      · exact Or.inr ⟨hq, lt_of_not_ge hle', hle⟩
    · rintro (⟨hq, hgt, hle⟩ | ⟨hq, hgt, hle⟩)
      · exact ⟨hq, hgt, hle.trans hmid⟩
      · exact ⟨hq, (by omega : Q / 2 < q), hle⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_filter] at hq1 hq2
    omega

/-- Assembly of the lower-quarter estimate from its two subranges. -/
theorem leaf_split118_wu_large_low_split (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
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
  obtain ⟨K1, hK1, x1, h1⟩ := leaf_split118_wu_large_low_left θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, h2⟩ := leaf_split118_wu_large_low_right θ ε A hε hθ1 hθ2 hA
  refine ⟨K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans hx
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans hx
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4)
  let S1 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  obtain ⟨hpart, hdisj⟩ := leaf_split118_wu_large_low_partition Q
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
