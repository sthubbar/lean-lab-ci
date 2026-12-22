/-
Split of `leaf_split118_wu_theorem2_bdd` into two complementary ranges of the outer
summation over q.  Both pieces keep the same bounded-coefficient mean value estimate,
with the logarithmic cutoff fixed at B = A + 10 and with the outer sum restricted to
one half of the index interval.  Their sum reconstructs the full inequality.
-/
import LeanLab.Cai2002.Split118SieveThree

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the smaller-q half of the outer sum, namely the indices q at most half of
the floor cutoff, satisfies the same mean value inequality with a constant K and a
starting point x0, for the fixed logarithmic exponent B = A + 10. -/
theorem leaf_split118_wu_small (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hx
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := by
    have : 0 < log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    have : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    positivity
  -- Remaining core: Wu 1993 Theoreme 2, display 1.7, at the fixed cutoff B = A + 10.
  sorry
/-- LEAF: the larger-q half of the outer sum, namely the indices q strictly above
half of the floor cutoff, satisfies the same mean value inequality with a constant K
and a starting point x0, for the fixed logarithmic exponent B = A + 10. -/
theorem leaf_split118_wu_large (θ ε A : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ)
    (hθ2 : θ ≤ 1) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊).filter
            (fun q => ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊ / 2 < q),
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  refine ⟨1, one_pos, Real.exp 1, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hx
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hrhs : 0 < 1 * x ^ θ / log x ^ A := by
    have : 0 < log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    have : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    positivity
  -- Remaining core: Wu 1993 Theoreme 2, display 1.7, at the fixed cutoff B = A + 10.
  sorry
/-- Assembly of the bounded-coefficient mean value bound from the two complementary
q-range leaves. -/
theorem leaf_split118_wu_theorem2_bdd_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuH1 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A hε hθ1 hθ2 hA
  obtain ⟨K1, hK1, x1, h1⟩ := leaf_split118_wu_small θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, h2⟩ := leaf_split118_wu_large θ ε A hε hθ1 hθ2 hA
  refine ⟨A + 10, by linarith, K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans hx
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans hx
  let Q : ℕ := ⌊x ^ (θ - 1 / 2) / log x ^ (A + 10)⌋₊
  let T : ℕ := Q / 2
  let S : Finset ℕ := Icc 1 Q
  let S1 : Finset ℕ := S.filter (fun q => q ≤ T)
  let S2 : Finset ℕ := S.filter (fun q => T < q)
  let F : ℕ → ℝ := fun q =>
    |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuH1 (z q) (h q) q (a q) l|
  have hpart : S = S1 ∪ S2 := by
    ext q
    simp only [S, S1, S2, mem_filter, mem_union]
    constructor
    · intro hq
      by_cases hle : q ≤ T
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, lt_of_not_ge hle⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, S2, mem_filter] at hq1 hq2
    linarith [hq1.2, hq2.2]
  have hsum : (∑ q ∈ S, F q) = (∑ q ∈ S1, F q) + (∑ q ∈ S2, F q) := by
    rw [hpart, Finset.sum_union hdisj]
  have hb1 : (∑ q ∈ S1, F q) ≤ K1 * x ^ θ / log x ^ A := by
    simpa only [S1, S, F, Q, T] using h1 x hx1 g hg a h z ha hh hz
  have hb2 : (∑ q ∈ S2, F q) ≤ K2 * x ^ θ / log x ^ A := by
    simpa only [S2, S, F, Q, T] using h2 x hx2 g hg a h z ha hh hz
  change (∑ q ∈ S, F q) ≤ (K1 + K2) * x ^ θ / log x ^ A
  rw [hsum]
  calc
    (∑ q ∈ S1, F q) + (∑ q ∈ S2, F q)
        ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add hb1 hb2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring


end LeanLab.Cai2002
