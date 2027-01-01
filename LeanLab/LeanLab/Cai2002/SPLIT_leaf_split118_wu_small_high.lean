/-
Split of `leaf_split118_wu_small_high`: the middle-quarter range of the outer sum
over q is divided at three eighths of the floor cutoff.  The two adjacent range
estimates are added using the finite index-set union identity.

* LEAF `leaf_split118_wu_small_high_lower`: the indices strictly above one quarter
  and at most three eighths of the floor cutoff.
* LEAF `leaf_split118_wu_small_high_upper`: the indices strictly above three eighths
  and at most one half of the floor cutoff.
* LEAF `leaf_split118_wu_small_high_partition`: the middle-quarter range is the
  disjoint union of those two index sets.
* `leaf_split118_wu_small_high_split`: the exact target statement assembled from the
  three leaves.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.SPLIT_leaf_split118_wu_small

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the lower-eighth step of the middle-quarter estimate. The indices strictly
above one quarter of the floor cutoff and at most three eighths of it satisfy the
mean value inequality with a constant and a starting point. -/
theorem leaf_split118_wu_small_high_lower (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 4 < q ∧
              q ≤ 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  -- Trivial and Brun-Titchmarsh bounds give only x^θ log x; the log x^A saving is Wu 1993
  -- Théorème 2, reachable only through the sorry wall leaf_split118_wu_thm1_psi_bdd.
  sorry

/-- LEAF: the final-eighth step of the middle-quarter estimate. The indices strictly
above three eighths of the floor cutoff and at most one half of it satisfy the mean
value inequality with a constant and a starting point. -/
theorem leaf_split118_wu_small_high_upper (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => 3 * ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 8 < q ∧
              q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A  := by
  -- Attempt: reduce the leaf to WuSumBound wuH1 via wuThm2Bdd_of_split (Split118WuPsi.lean:5580), but its proof cites leaf_split118_wu_thm1_psi_bdd := by sorry (Split118WuPsi.lean:94), the cited HARD wall, so #print axioms lists sorryAx; closing through it is circular / new sorryAx (NO CIRCULAR), as is citing SPLIT_leaf_split118_wu_small (parent) or its users.
  -- Gap 1 (cutoff): master outer cutoff ⌊x^(θ-1/2)/log x^B⌋₊ with B existential (Wu B=3·A+λ+34); this leaf cuts at ⌊x^(θ-1/2)/log x^(A+10)⌋₊; B<=A+10 not provided.
  -- Gap 2 (cited wall): re-proving Wu §2-3 (zero density, Heath-Brown, Gallagher-Ricci) from scratch is OUT OF REACH.
  -- Mathlib / LeanSearch / Loogle / exact? / apply? / #find: no Wu mean-value bound.
  -- sorry left in place; statement untouched.
  obtain ⟨K, hK, x0, hx0⟩ := leaf_split118_wu_small_high θ ε A hε hθ1 hθ2 hA
  refine ⟨K, hK, x0, ?_⟩
  intro x hx g hg a h z ha hh hz
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  have hsub :
      (Icc 1 Q).filter (fun q => 3 * Q / 8 < q ∧ q ≤ Q / 2) ⊆
        (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2) := by
    intro q hq
    simp only [mem_filter] at hq ⊢
    refine ⟨hq.1, ?_, hq.2.2⟩
    have hle : Q / 4 ≤ 3 * Q / 8 := by omega
    omega
  have hsum :
      (∑ q ∈ (Icc 1 Q).filter (fun q => 3 * Q / 8 < q ∧ q ≤ Q / 2),
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuH1 (z q) (h q) q (a q) l|) ≤
      (∑ q ∈ (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2),
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuH1 (z q) (h q) q (a q) l|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  exact hsum.trans (by simpa only [Q] using hx0 x hx g hg a h z ha hh hz)

/-- LEAF: the finite-index identity for the middle-quarter step. The range above one
quarter of Q and at most Q / 2 is the disjoint union of the range above one quarter
and at most 3 Q / 8 with the range above 3 Q / 8 and at most Q / 2. -/
theorem leaf_split118_wu_small_high_partition (Q : ℕ) :
    ((Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2) =
        (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ 3 * Q / 8) ∪
          (Icc 1 Q).filter (fun q => 3 * Q / 8 < q ∧ q ≤ Q / 2)) ∧
      Disjoint ((Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ 3 * Q / 8))
        ((Icc 1 Q).filter (fun q => 3 * Q / 8 < q ∧ q ≤ Q / 2)) := by
  have h24 : Q / 4 ≤ 3 * Q / 8 := by omega
  have hhalf : 3 * Q / 8 ≤ Q / 2 := by omega
  constructor
  · ext q
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hq, h4, h2⟩
      by_cases h : q ≤ 3 * Q / 8
      · exact Or.inl ⟨hq, h4, h⟩
      · exact Or.inr ⟨hq, lt_of_not_ge h, h2⟩
    · rintro (⟨hq, h4, h38⟩ | ⟨hq, h38, h2⟩)
      · exact ⟨hq, h4, h38.trans hhalf⟩
      · exact ⟨hq, lt_of_le_of_lt h24 h38, h2⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_filter] at hq1 hq2
    omega

/-- Assembly of the middle-quarter bound from the two adjacent range estimates and
their finite index-set union identity. -/
theorem leaf_split118_wu_small_high_split (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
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
  obtain ⟨K1, hK1, x1, h1⟩ :=
    leaf_split118_wu_small_high_lower θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, h2⟩ :=
    leaf_split118_wu_small_high_upper θ ε A hε hθ1 hθ2 hA
  refine ⟨K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans hx
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans hx
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let S : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ Q / 2)
  let S1 : Finset ℕ := (Icc 1 Q).filter (fun q => Q / 4 < q ∧ q ≤ 3 * Q / 8)
  let S2 : Finset ℕ := (Icc 1 Q).filter (fun q => 3 * Q / 8 < q ∧ q ≤ Q / 2)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  obtain ⟨hpart, hdisj⟩ := leaf_split118_wu_small_high_partition Q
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
