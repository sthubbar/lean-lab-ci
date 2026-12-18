/-
Split of the lower-quarter larger-q estimate into two consecutive subranges.  The
assembly uses the disjoint finite-sum decomposition and adds the two constants.
-/
import LeanLab.Cai2002.SPLIT_leaf_split118_wu_large

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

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
  sorry

/-- LEAF: the lower-quarter index set is the disjoint union of its parts below and
above five eighths of the floor cutoff. -/
theorem leaf_split118_wu_large_low_partition (Q : ℕ) :
    ((Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 3 * Q / 4) =
        (Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8) ∪
          (Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)) ∧
      Disjoint ((Icc 1 Q).filter (fun q => Q / 2 < q ∧ q ≤ 5 * Q / 8))
        ((Icc 1 Q).filter (fun q => 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4)) := by
  constructor
  · -- Set equality by extensionality on the index q : ℕ
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · -- Forward: Q / 2 < q ∧ q ≤ 3 * Q / 4 splits at 5 * Q / 8
      intro h
      rcases h with ⟨h₁, h₂, h₃, h₄⟩
      by_cases h₅ : q ≤ 5 * Q / 8
      · -- q ≤ 5 * Q / 8: lies in the left part
        exact Or.inl (⟨⟨h₁, h₂⟩, ⟨h₃, h₅⟩⟩)
      · -- q > 5 * Q / 8: lies in the right part
        have h₅' : 5 * Q / 8 < q := by omega
        exact Or.inr (⟨⟨h₁, h₂⟩, ⟨h₅', h₄⟩⟩)
    · -- Backward: each part implies Q / 2 < q ∧ q ≤ 3 * Q / 4
      intro h
      rcases h with ⟨⟨h₁, h₂⟩, (Or.inl h | Or.inr h)⟩
      · -- Left part: Q / 2 < q ∧ q ≤ 5 * Q / 8, so q ≤ 3 * Q / 4
        rcases h with ⟨h₃, h₄⟩
        have h₅ : q ≤ 3 * Q / 4 := by omega
        exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₅⟩⟩
      · -- Right part: 5 * Q / 8 < q ∧ q ≤ 3 * Q / 4, so Q / 2 < q
        rcases h with ⟨h₃, h₄⟩
        have h₅ : Q / 2 < q := by omega
        exact ⟨⟨h₁, h₂⟩, ⟨h₅, h₄⟩⟩
  · -- Disjointness: no q satisfies both q ≤ 5 * Q / 8 and 5 * Q / 8 < q
    rw [Finset.disjoint_left]
    intro q h₁ h₂
    rcases Finset.mem_filter.mp h₁ with ⟨_, ⟨h₁₁, h₁₂⟩⟩
    rcases Finset.mem_filter.mp h₂ with ⟨_, ⟨h₂₁, h₂₂⟩⟩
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
