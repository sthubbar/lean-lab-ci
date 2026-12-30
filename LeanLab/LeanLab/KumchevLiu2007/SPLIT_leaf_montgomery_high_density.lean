import LeanLab.KumchevLiu2007.P10Density916
import LeanLab.KumchevLiu2007.SPLIT_leaf_separated_high_density

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

private lemma thinning_sum_union_le_z4m9q (a b : Finset ℂ) (w : ℂ → ℝ)
    (hw : ∀ x ∈ a ∪ b, 0 ≤ w x) :
    (∑ x ∈ a ∪ b, w x) ≤ (∑ x ∈ a, w x) + (∑ x ∈ b, w x) := by
  classical
  have hEq : a ∪ b = a ∪ (b \ a) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint a (b \ a) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact (Finset.mem_sdiff.mp hxb).2 hxa
  calc
    (∑ x ∈ a ∪ b, w x) = ∑ x ∈ a ∪ (b \ a), w x := by rw [hEq]
    _ = (∑ x ∈ a, w x) + ∑ x ∈ b \ a, w x := Finset.sum_union hdisj
    _ ≤ (∑ x ∈ a, w x) + ∑ x ∈ b, w x := by
      apply add_le_add (le_refl (∑ x ∈ a, w x))
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      intro x hxb _
      exact hw x (Finset.mem_union.mpr (Or.inr hxb))

private lemma thinning_conflict_cover_z4m9q (S : Finset ℂ) (w : ℂ → ℝ) (A : ℝ)
    (hw : ∀ ρ ∈ S, 0 ≤ w ρ)
    (hlocal : ∀ τ : ℝ,
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), w ρ) ≤ A) :
    ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j) ≤ 3 * A := by
  classical
  intro i hi
  let F := S.filter (fun j : ℂ => |i.im - j.im| < 1)
  let F1 := S.filter (fun j : ℂ => |j.im - (i.im - 1 / 2)| ≤ (1 / 2 : ℝ))
  let F2 := S.filter (fun j : ℂ => |j.im - i.im| ≤ (1 / 2 : ℝ))
  let F3 := S.filter (fun j : ℂ => |j.im - (i.im + 1 / 2)| ≤ (1 / 2 : ℝ))
  have hsub : F ⊆ F1 ∪ F2 ∪ F3 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjS, hjlt⟩ := hj
    have hlt := abs_lt.mp hjlt
    have hlow : i.im - 1 < j.im := by linarith
    have hhigh : j.im < i.im + 1 := by linarith
    by_cases hle : j.im ≤ i.im
    · by_cases h2 : i.im - j.im ≤ (1 / 2 : ℝ)
      · have hF2 : j ∈ F2 := by
          refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
          rw [abs_le]
          constructor <;> linarith
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inr hF2)))
      · have hF1 : j ∈ F1 := by
          refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
          rw [abs_le]
          constructor <;> linarith
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inl hF1)))
    · have hgt : i.im < j.im := lt_of_not_ge hle
      by_cases h2 : j.im - i.im ≤ (1 / 2 : ℝ)
      · have hF2 : j ∈ F2 := by
          refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
          rw [abs_le]
          constructor <;> linarith
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inr hF2)))
      · have hF3 : j ∈ F3 := by
          refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
          rw [abs_le]
          constructor <;> linarith
        exact Finset.mem_union.mpr (Or.inr hF3)
  have hnonnegU : ∀ x ∈ F1 ∪ F2 ∪ F3, 0 ≤ w x := by
    intro x hx
    have hxS : x ∈ S := by
      simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter] at hx
      tauto
    exact hw x hxS
  have h1 : (∑ j ∈ F1, w j) ≤ A := hlocal (i.im - 1 / 2)
  have h2 : (∑ j ∈ F2, w j) ≤ A := hlocal i.im
  have h3 : (∑ j ∈ F3, w j) ≤ A := hlocal (i.im + 1 / 2)
  calc
    (∑ j ∈ F, w j) ≤ ∑ j ∈ F1 ∪ F2 ∪ F3, w j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hx _
      exact hnonnegU x hx
    _ ≤ ((∑ j ∈ F1, w j) + (∑ j ∈ F2, w j)) + ∑ j ∈ F3, w j := by
      have h12 : (∑ j ∈ F1 ∪ F2, w j) ≤ (∑ j ∈ F1, w j) + (∑ j ∈ F2, w j) :=
        thinning_sum_union_le_z4m9q F1 F2 w
          (fun x hx => hnonnegU x (Finset.mem_union.mpr (Or.inl hx)))
      have h3' : (∑ j ∈ F1 ∪ F2 ∪ F3, w j) ≤
          (∑ j ∈ F1 ∪ F2, w j) + (∑ j ∈ F3, w j) :=
        thinning_sum_union_le_z4m9q (F1 ∪ F2) F3 w
          (fun x hx => hnonnegU x hx)
      exact h3'.trans (add_le_add h12 (le_refl (∑ j ∈ F3, w j)))
    _ ≤ (A + A) + A := by
      exact add_le_add (add_le_add h1 h2) h3
    _ = 3 * A := by ring

private lemma thinning_log_growth_z4m9q {q T : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T) :
    Real.log (q * (T + 2)) ≤ 2 * Real.log (q * T) := by
  have hqpos : 0 < q := by linarith
  have hTpos : 0 < T := by linarith
  have hpos1 : 0 < q * (T + 2) := by positivity
  have hle : q * (T + 2) ≤ (q * T) ^ 2 := by
    have hT2 : T + 2 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
    have hqle : q ≤ q ^ 2 := by nlinarith [hq]
    calc
      q * (T + 2) ≤ q * T ^ 2 := by
        exact mul_le_mul_of_nonneg_left hT2 hqpos.le
      _ ≤ q ^ 2 * T ^ 2 := by
        exact mul_le_mul_of_nonneg_right hqle (sq_nonneg T)
      _ = (q * T) ^ 2 := by ring
  have hlog := Real.log_le_log hpos1 hle
  have hsq : Real.log ((q * T) ^ 2) = 2 * Real.log (q * T) := by
    rw [Real.log_pow]
    norm_num
  rw [hsq] at hlog
  exact hlog

private lemma thinning_maximal_separated_z4m9q (S : Finset ℂ) :
    ∃ R : Finset ℂ, R ⊆ S ∧
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
      (∀ j ∈ S, ∃ r ∈ R, |r.im - j.im| < 1) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · refine ⟨∅, ?_, ?_, ?_⟩ <;> simp
  · intro a T ha ih
    obtain ⟨R, hRT, hRsep, hRcov⟩ := ih
    by_cases hconf : ∃ r ∈ R, |r.im - a.im| < 1
    · obtain ⟨r, hrR, hr⟩ := hconf
      refine ⟨R, ?_, hRsep, ?_⟩
      · intro x hx
        exact Finset.mem_insert.mpr (Or.inr (hRT hx))
      · intro j hj
        rcases Finset.mem_insert.mp hj with hj_eq | hjT
        · rw [hj_eq]
          exact ⟨r, hrR, hr⟩
        · exact hRcov j hjT
    · push Not at hconf
      refine ⟨insert a R, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hx_eq | hxR
        · rw [hx_eq]
          exact Finset.mem_insert_self a T
        · exact Finset.mem_insert.mpr (Or.inr (hRT hxR))
      · intro z hz w hw hzw
        rcases Finset.mem_insert.mp hz with hz_eq | hzR
        · rcases Finset.mem_insert.mp hw with hw_eq | hwR
          · exact absurd (hz_eq.trans hw_eq.symm) hzw
          · rw [hz_eq]
            have hle : (1 : ℝ) ≤ |w.im - a.im| := hconf w hwR
            simpa [abs_sub_comm] using hle
        · rcases Finset.mem_insert.mp hw with hw_eq | hwR
          · rw [hw_eq]
            exact hconf z hzR
          · exact hRsep z hzR w hwR hzw
      · intro j hj
        rcases Finset.mem_insert.mp hj with hj_eq | hjT
        · rw [hj_eq]
          exact ⟨a, Finset.mem_insert_self a R, by simp⟩
        · obtain ⟨r, hrR, hr⟩ := hRcov j hjT
          exact ⟨r, Finset.mem_insert.mpr (Or.inr hrR), hr⟩

private lemma thinning_sum_biUnion_le_z4m9q (R S : Finset ℂ) (w : ℂ → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ j ∈ R.biUnion (fun r => S.filter (fun j => |r.im - j.im| < 1)), w j) ≤
      ∑ r ∈ R, ∑ j ∈ S.filter (fun j => |r.im - j.im| < 1), w j := by
  classical
  refine Finset.induction_on R ?_ ?_
  · simp
  · intro a T ha ih
    have hsub : S.filter (fun j : ℂ => |a.im - j.im| < 1) ⊆ S :=
      Finset.filter_subset _ _
    have hsubU : T.biUnion (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)) ⊆ S := by
      intro x hx
      obtain ⟨r, hrT, hxr⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxr).1
    have hnonneg : ∀ x ∈ S.filter (fun j : ℂ => |a.im - j.im| < 1) ∪
        T.biUnion (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)), 0 ≤ w x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxfa | hxU
      · exact hw x (hsub hxfa)
      · exact hw x (hsubU hxU)
    calc
      (∑ j ∈ (insert a T).biUnion
          (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)), w j)
          = ∑ j ∈ S.filter (fun j : ℂ => |a.im - j.im| < 1) ∪
              T.biUnion (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)), w j := by
            rw [Finset.biUnion_insert]
      _ ≤ (∑ j ∈ S.filter (fun j : ℂ => |a.im - j.im| < 1), w j) +
            ∑ j ∈ T.biUnion
              (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)), w j := by
            apply thinning_sum_union_le_z4m9q
            intro x hx
            exact hnonneg x hx
      _ ≤ (∑ j ∈ S.filter (fun j : ℂ => |a.im - j.im| < 1), w j) +
            ∑ r ∈ T, ∑ j ∈ S.filter (fun j : ℂ => |r.im - j.im| < 1), w j := by
            exact add_le_add (le_refl _) ih
      _ = ∑ r ∈ insert a T,
            ∑ j ∈ S.filter (fun j : ℂ => |r.im - j.im| < 1), w j := by
            rw [Finset.sum_insert ha]

private lemma thinning_separated_selection_z4m9q (S : Finset ℂ) (w : ℂ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ ρ ∈ S, 0 ≤ w ρ) (hone : ∀ ρ ∈ S, 1 ≤ w ρ)
    (hlocal : ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j) ≤ B) :
    ∃ R : Finset ℂ, R ⊆ S ∧
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
      (∑ ρ ∈ S, w ρ) ≤ B * (∑ ρ ∈ R, w ρ) := by
  classical
  obtain ⟨R, hRS, hRsep, hRcov⟩ := thinning_maximal_separated_z4m9q S
  refine ⟨R, hRS, hRsep, ?_⟩
  have hcover : S ⊆ R.biUnion
      (fun r => S.filter (fun j => |r.im - j.im| < 1)) := by
    intro j hj
    obtain ⟨r, hrR, hr⟩ := hRcov j hj
    exact Finset.mem_biUnion.mpr ⟨r, hrR, Finset.mem_filter.mpr ⟨hj, hr⟩⟩
  have hUsub : R.biUnion (fun r => S.filter (fun j : ℂ => |r.im - j.im| < 1)) ⊆ S := by
    intro x hx
    obtain ⟨r, hrR, hxr⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxr).1
  have hsumS : (∑ ρ ∈ S, w ρ) ≤
      ∑ r ∈ R, ∑ j ∈ S.filter (fun j => |r.im - j.im| < 1), w j := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover ?_).trans ?_
    · intro x hxU _
      exact hw x (hUsub hxU)
    · exact thinning_sum_biUnion_le_z4m9q R S w hw
  have hlocalSum : (∑ r ∈ R,
      ∑ j ∈ S.filter (fun j => |r.im - j.im| < 1), w j) ≤ (R.card : ℝ) * B := by
    calc
      (∑ r ∈ R, ∑ j ∈ S.filter (fun j => |r.im - j.im| < 1), w j)
          ≤ ∑ r ∈ R, B := by
            apply Finset.sum_le_sum
            intro r hrR
            exact hlocal r (hRS hrR)
      _ = (R.card : ℝ) * B := by
            simp [Finset.sum_const, mul_comm]
  have hcardle : (R.card : ℝ) ≤ ∑ r ∈ R, w r := by
    calc
      (R.card : ℝ) = ∑ r ∈ R, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ R, w r := by
            apply Finset.sum_le_sum
            intro r hrR
            exact hone r (hRS hrR)
  have hfinal : (R.card : ℝ) * B ≤ B * (∑ r ∈ R, w r) := by
    have := mul_le_mul_of_nonneg_right hcardle hB
    calc
      (R.card : ℝ) * B ≤ (∑ r ∈ R, w r) * B := this
      _ = B * (∑ r ∈ R, w r) := by ring
  exact hsumS.trans (hlocalSum.trans hfinal)

/-- LEAF. Separated high-density zero count: for a primitive character, a
finite set of zeros whose distinct ordinates are at least one apart obeys the
high real-part density bound with logarithm power thirteen. This is the
counting step after thinning the zero set to separated ordinates.
CONDITIONAL on the positive-ordinate lower and upper separated counts. -/
theorem leaf_separated_high_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  exact leaf_separated_high_density_split

/-- LEAF. Unit-height thinning step: from any finite zero set one selects a
subset of zeros with pairwise separated ordinates, preserving the high
real-part multiplicity sum up to one logarithmic factor. This is the thinning
step that loses a single logarithm before the separated count is applied. -/
theorem leaf_unit_height_thinning :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          ∃ R : Finset ℂ, R ⊆ Z ∧
            (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
            (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
              C * Real.log ((q : ℝ) * T) *
                (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
  classical
  obtain ⟨K0, hK0, hcount⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.P10.leaf_P10_unit_height_count
  refine ⟨6 * K0, mul_nonneg (by norm_num) hK0, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  let A := Z.filter (fun ρ : ℂ => σ ≤ ρ.re)
  let w : ℂ → ℝ := fun ρ => (mult χ ρ : ℝ)
  let S := A.filter (fun ρ : ℂ => 1 ≤ w ρ)
  have hS_A : S ⊆ A := Finset.filter_subset _ _
  have hS_Z : S ⊆ Z := hS_A.trans (Finset.filter_subset _ _)
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : 2 ≤ (q : ℝ) * T := by
    calc
      (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (q : ℝ) * T := mul_le_mul hq hT (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by linarith)
  have hlocalS (τ : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), w ρ) ≤
        K0 * Real.log ((q : ℝ) * (T + 2)) := by
    calc
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), w ρ)
          ≤ ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ (1 / 2 : ℝ)), w ρ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro ρ hρ
              rw [Finset.mem_filter] at hρ
              exact Finset.mem_filter.mpr ⟨hS_Z hρ.1, hρ.2⟩
            · intro ρ hρ _
              exact Nat.cast_nonneg _
      _ ≤ K0 * Real.log ((q : ℝ) * (T + 2)) := by
            simpa [w] using hcount q χ hχ T hT Z hZ τ
  have hconf (i : ℂ) (hi : i ∈ S) :
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j) ≤
        3 * (K0 * Real.log ((q : ℝ) * (T + 2))) :=
    thinning_conflict_cover_z4m9q S w (K0 * Real.log ((q : ℝ) * (T + 2)))
      (fun _ _ => Nat.cast_nonneg _) hlocalS i hi
  let B := 6 * K0 * Real.log ((q : ℝ) * T)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) hK0) hlog0
  have hlocalB (i : ℂ) (hi : i ∈ S) :
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j) ≤ B := by
    have hlog := thinning_log_growth_z4m9q hq hT
    have hmul := mul_le_mul_of_nonneg_left hlog hK0
    have h3 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3)
    calc
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j)
          ≤ 3 * (K0 * Real.log ((q : ℝ) * (T + 2))) := hconf i hi
      _ ≤ 3 * (K0 * (2 * Real.log ((q : ℝ) * T))) := h3
      _ = B := by dsimp [B]; ring
  obtain ⟨R, hRS, hRsep, hsum⟩ :=
    thinning_separated_selection_z4m9q S w B hB
      (fun _ _ => Nat.cast_nonneg _)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) hlocalB
  refine ⟨R, hRS.trans hS_Z, hRsep, ?_⟩
  have hRfilter : R.filter (fun ρ : ℂ => σ ≤ ρ.re) = R := by
    ext ρ
    constructor
    · intro hρ
      exact (Finset.mem_filter.mp hρ).1
    · intro hρR
      have hρS := hRS hρR
      have hρA := hS_A hρS
      exact Finset.mem_filter.mpr ⟨hρR, (Finset.mem_filter.mp hρA).2⟩
  have hsum_eq : (∑ ρ ∈ A, w ρ) = ∑ ρ ∈ S, w ρ := by
    have hp : ∀ ρ ∈ A, w ρ ≠ 0 → (1 : ℝ) ≤ w ρ := by
      intro ρ hρ hne
      have hnn : 0 ≤ w ρ := Nat.cast_nonneg _
      have hpos : (0 : ℝ) < w ρ := lt_of_le_of_ne hnn (Ne.symm hne)
      have h0' : (0 : ℝ) < (mult χ ρ : ℝ) := by simpa [w] using hpos
      have hnat : 0 < mult χ ρ := by exact_mod_cast h0'
      have hnat1 : 1 ≤ mult χ ρ := by omega
      simpa [w] using (show (1 : ℝ) ≤ (mult χ ρ : ℝ) by exact_mod_cast hnat1)
    have h := Finset.sum_filter_of_ne (s := A) (f := w)
      (p := fun ρ : ℂ => 1 ≤ w ρ) hp
    simpa [S] using h.symm
  calc
    (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
        = ∑ ρ ∈ A, w ρ := by simp [A, w]
    _ = ∑ ρ ∈ S, w ρ := hsum_eq
    _ ≤ B * ∑ ρ ∈ R, w ρ := hsum
    _ = (6 * K0) * Real.log ((q : ℝ) * T) *
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
        rw [hRfilter]

/-- Assembly of the high-density zero count from the thinning step and the
separated count. -/
theorem leaf_montgomery_high_density_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (14 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  obtain ⟨C₁, hC₁, hsep⟩ := leaf_separated_high_density
  obtain ⟨C₂, hC₂, hthin⟩ := leaf_unit_height_thinning
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : 2 ≤ (q : ℝ) * T := by
    calc
      (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (q : ℝ) * T := mul_le_mul hq hT (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log ((q : ℝ) * T) := Real.log_pos (by linarith)
  obtain ⟨R, hRsub, hRsep, hZbound⟩ := hthin q χ hχ T hT Z hZ σ hσ
  have hRzero : ∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    exact (hZ ρ).1 (hRsub hρ)
  have hRbound := hsep q χ hχ T hT R hRzero hRsep σ hσ
  refine hZbound.trans ?_
  have hlog14 : Real.log ((q : ℝ) * T) *
      Real.log ((q : ℝ) * T) ^ (13 : ℝ) =
      Real.log ((q : ℝ) * T) ^ (14 : ℝ) := by
    calc
      Real.log ((q : ℝ) * T) * Real.log ((q : ℝ) * T) ^ (13 : ℝ)
          = Real.log ((q : ℝ) * T) ^ (1 : ℝ) *
              Real.log ((q : ℝ) * T) ^ (13 : ℝ) := by
            rw [Real.rpow_one]
      _ = Real.log ((q : ℝ) * T) ^ ((1 : ℝ) + 13) := by
            rw [Real.rpow_add hlogpos]
      _ = Real.log ((q : ℝ) * T) ^ (14 : ℝ) := by norm_num
  calc
    C₂ * Real.log ((q : ℝ) * T) *
        (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
      ≤ C₂ * Real.log ((q : ℝ) * T) *
          (C₁ * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
            ((q : ℝ) * T) ^ (2 * (1 - σ) / σ))) := by
        exact mul_le_mul_of_nonneg_left hRbound (mul_nonneg hC₂ hlogpos.le)
    _ = (C₂ * C₁) * (Real.log ((q : ℝ) * T) ^ (14 : ℝ) *
          ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
        rw [← hlog14]
        ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
