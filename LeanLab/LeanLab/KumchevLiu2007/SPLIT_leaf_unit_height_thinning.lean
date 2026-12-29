import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_high_density

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF. Unit-window mass bound: for every real height center and every
primitive character, the total zero multiplicity in a height window of width
one around the center is at most an absolute constant multiple of the
logarithm of q times T plus two. This is the local counting input to the
conflict estimate. -/
theorem leaf_thinning_unit_window_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ τ : ℝ,
          (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), (mult χ ρ : ℝ)) ≤
            K * Real.log ((q : ℝ) * (T + 2)) := by
  exact leaf_P10_unit_height_count

/-- LEAF. Three-window conflict estimate: if every height window of width one
around any center carries total weight at most A, then at each point the
weight in its open unit height neighbourhood is at most three times A. This
is the local clustering step that turns the window bound into a conflict
bound. -/
theorem leaf_thinning_conflict_cover (S : Finset ℂ) (weight : ℂ → ℝ) (A : ℝ)
    (hweight : ∀ ρ ∈ S, 0 ≤ weight ρ)
    (hlocal : ∀ τ : ℝ,
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), weight ρ) ≤ A) :
    ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), weight j) ≤ 3 * A := by
  sorry

/-- LEAF. Logarithm growth comparison: for q at least one and T at least two,
inflating the height T to T plus two at most doubles the logarithm of q times
the height. This converts the local window logarithm into the target
logarithm. -/
theorem leaf_thinning_log_growth {q T : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T) :
    Real.log (q * (T + 2)) ≤ 2 * Real.log (q * T) := by
  sorry

/-- LEAF. Weighted separated selection: a finite weighted set of complex
numbers whose open unit neighbourhood mass is at most B and whose weights are
at least one admits a subset with pairwise unit-separated imaginary parts
whose weight carries at least one over B of the total weight. This is the
greedy thinning estimate. -/
theorem leaf_thinning_separated_selection (S : Finset ℂ) (weight : ℂ → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (hweight : ∀ ρ ∈ S, 0 ≤ weight ρ)
    (hone : ∀ ρ ∈ S, 1 ≤ weight ρ)
    (hlocal : ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), weight j) ≤ B) :
    ∃ R : Finset ℂ, R ⊆ S ∧
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
      (∑ ρ ∈ S, weight ρ) ≤ B * (∑ ρ ∈ R, weight ρ) := by
  sorry

/-- LEAF. Zero multiplicity lower bound: a zero of the L-function of a
primitive character away from the point one has analytic multiplicity at
least one. This supplies the unit weight lower bound used by the selection
step. -/
theorem leaf_thinning_zero_multiplicity_positive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : ρ ≠ 1)
    (hzero : χ.LFunction ρ = 0) :
    (1 : ℝ) ≤ (mult χ ρ : ℝ) := by
  sorry

/-- Assembly of the thinning step from the five leaf estimates. -/
theorem leaf_unit_height_thinning_split
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 → ∃ R : Finset ℂ, R ⊆ Z ∧ (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧ (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤ C * Real.log ((q : ℝ) * T) * (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
  obtain ⟨K, hK, hcount⟩ := leaf_thinning_unit_window_bound
  refine ⟨6 * K, mul_nonneg (by norm_num) hK, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  classical
  let S := Z.filter (fun ρ => σ ≤ ρ.re)
  let B := 6 * K * Real.log ((q : ℝ) * T)
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : 2 ≤ (q : ℝ) * T := by
    calc
      (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (q : ℝ) * T := mul_le_mul hq hT (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log ((q : ℝ) * T) := Real.log_pos (by linarith)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hSZ : S ⊆ Z := by
    dsimp [S]
    exact Finset.filter_subset _ _
  have hlocal (τ : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), (mult χ ρ : ℝ)) ≤
        K * Real.log ((q : ℝ) * (T + 2)) := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (hcount q χ hχ T hT Z hZ τ)
    · intro ρ hρ
      have hρS := Finset.mem_filter.mp hρ
      have hρZ := Finset.mem_filter.mp hρS.1
      exact Finset.mem_filter.mpr ⟨hρZ.1, hρS.2⟩
    · intro ρ hρ _
      exact Nat.cast_nonneg _
  have hconflict (i : ℂ) (hi : i ∈ S) :
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), (mult χ j : ℝ)) ≤
        3 * (K * Real.log ((q : ℝ) * (T + 2))) := by
    exact leaf_thinning_conflict_cover S (fun ρ => (mult χ ρ : ℝ))
      (K * Real.log ((q : ℝ) * (T + 2))) (fun ρ _ => Nat.cast_nonneg _) hlocal i hi
  have hlocalB (i : ℂ) (hi : i ∈ S) :
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), (mult χ j : ℝ)) ≤ B := by
    refine (hconflict i hi).trans ?_
    have hlog := leaf_thinning_log_growth hq hT
    have hmul := mul_le_mul_of_nonneg_left hlog hK
    calc
      3 * (K * Real.log ((q : ℝ) * (T + 2))) ≤
          3 * (K * (2 * Real.log ((q : ℝ) * T))) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = B := by
        dsimp [B]
        ring
  have hone (ρ : ℂ) (hρ : ρ ∈ S) : (1 : ℝ) ≤ (mult χ ρ : ℝ) := by
    have hρS : ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re) := by simpa [S] using hρ
    have hρZ : ρ ∈ Z := (Finset.mem_filter.mp hρS).1
    have hz := (hZ ρ).1 hρZ
    refine leaf_thinning_zero_multiplicity_positive χ ?_ hz.1
    intro hρ1
    have hre := hz.2.2.1
    rw [hρ1] at hre
    norm_num at hre
  obtain ⟨R, hRS, hRsep, hsum⟩ :=
    leaf_thinning_separated_selection S (fun ρ => (mult χ ρ : ℝ))
      B hB (fun ρ _ => Nat.cast_nonneg _) hone hlocalB
  refine ⟨R, hRS.trans hSZ, hRsep, ?_⟩
  have hRfilter : R.filter (fun ρ => σ ≤ ρ.re) = R := by
    ext ρ
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).1
    · intro hρR
      have hρS : ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re) := by
        have h := hRS hρR
        simpa [S] using h
      exact Finset.mem_filter.mpr ⟨hρR, (Finset.mem_filter.mp hρS).2⟩
  change (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤
    6 * K * Real.log ((q : ℝ) * T) *
      (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
  rw [hRfilter]
  simpa only [B] using hsum

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
