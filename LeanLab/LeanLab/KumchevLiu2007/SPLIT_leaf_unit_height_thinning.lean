import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_high_density

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

private lemma thinning_sum_union_le_h4w7z (a b : Finset ℂ) (w : ℂ → ℝ)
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

private lemma thinning_conflict_cover_h4w7z (S : Finset ℂ) (w : ℂ → ℝ) (A : ℝ)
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
        thinning_sum_union_le_h4w7z F1 F2 w
          (fun x hx => hnonnegU x (Finset.mem_union.mpr (Or.inl hx)))
      have h3' : (∑ j ∈ F1 ∪ F2 ∪ F3, w j) ≤
          (∑ j ∈ F1 ∪ F2, w j) + (∑ j ∈ F3, w j) :=
        thinning_sum_union_le_h4w7z (F1 ∪ F2) F3 w
          (fun x hx => hnonnegU x hx)
      exact h3'.trans (add_le_add h12 (le_refl (∑ j ∈ F3, w j)))
    _ ≤ (A + A) + A := by
      exact add_le_add (add_le_add h1 h2) h3
    _ = 3 * A := by ring

private lemma thinning_log_growth_h4w7z {q T : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T) :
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

private lemma thinning_maximal_separated_h4w7z (S : Finset ℂ) :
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

private lemma thinning_sum_biUnion_le_h4w7z (R S : Finset ℂ) (w : ℂ → ℝ)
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
            apply thinning_sum_union_le_h4w7z
            intro x hx
            exact hnonneg x hx
      _ ≤ (∑ j ∈ S.filter (fun j : ℂ => |a.im - j.im| < 1), w j) +
            ∑ r ∈ T, ∑ j ∈ S.filter (fun j : ℂ => |r.im - j.im| < 1), w j := by
            exact add_le_add (le_refl _) ih
      _ = ∑ r ∈ insert a T,
            ∑ j ∈ S.filter (fun j : ℂ => |r.im - j.im| < 1), w j := by
            rw [Finset.sum_insert ha]

private lemma thinning_separated_selection_h4w7z (S : Finset ℂ) (w : ℂ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ ρ ∈ S, 0 ≤ w ρ) (hone : ∀ ρ ∈ S, 1 ≤ w ρ)
    (hlocal : ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => |i.im - j.im| < 1), w j) ≤ B) :
    ∃ R : Finset ℂ, R ⊆ S ∧
      (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
      (∑ ρ ∈ S, w ρ) ≤ B * (∑ ρ ∈ R, w ρ) := by
  classical
  obtain ⟨R, hRS, hRsep, hRcov⟩ := thinning_maximal_separated_h4w7z S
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
    · exact thinning_sum_biUnion_le_h4w7z R S w hw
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

private lemma analyticOrderAt_LFunction_ne_top_h4w7z {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ≠ 1) :
    analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
  have hdiff : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hz' : z ≠ 1 := by simpa using hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz')).differentiableWithinAt
  have hU : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
    hdiff.analyticOnNhd isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hρmem : ρ ∈ ({1}ᶜ : Set ℂ) := by simpa using hρ
  have h2ord : analyticOrderAt χ.LFunction (2 : ℂ) ≠ ⊤ := by
    have h2ne : χ.LFunction 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inr (by norm_num : (2 : ℂ) ≠ 1)) (by norm_num)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr h2ne)]
    simp
  exact hU.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hρmem h2ord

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
  exact thinning_conflict_cover_h4w7z S weight A hweight hlocal

/-- LEAF. Logarithm growth comparison: for q at least one and T at least two,
inflating the height T to T plus two at most doubles the logarithm of q times
the height. This converts the local window logarithm into the target
logarithm. -/
theorem leaf_thinning_log_growth {q T : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T) :
    Real.log (q * (T + 2)) ≤ 2 * Real.log (q * T) := by
  exact thinning_log_growth_h4w7z hq hT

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
  exact thinning_separated_selection_h4w7z S weight B hB hweight hone hlocal

/-- LEAF. Zero multiplicity lower bound: a zero of the L-function of a
primitive character away from the point one has analytic multiplicity at
least one. This supplies the unit weight lower bound used by the selection
step. -/
theorem leaf_thinning_zero_multiplicity_positive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : ρ ≠ 1)
    (hzero : χ.LFunction ρ = 0) :
    (1 : ℝ) ≤ (mult χ ρ : ℝ) := by
  have hdiff : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hz' : z ≠ 1 := by simpa using hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz')).differentiableWithinAt
  have hρmem : ρ ∈ ({1}ᶜ : Set ℂ) := by simpa using hρ
  have hA : AnalyticAt ℂ χ.LFunction ρ :=
    hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hρmem)
  have htop : analyticOrderAt χ.LFunction ρ ≠ ⊤ :=
    analyticOrderAt_LFunction_ne_top_h4w7z χ ρ hρ
  have hnz : analyticOrderAt χ.LFunction ρ ≠ 0 :=
    hA.analyticOrderAt_ne_zero.mpr hzero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  have hn0 : n ≠ 0 := by
    intro h0
    apply hnz
    rw [← hn, h0]
    rfl
  have hnat : 1 ≤ analyticOrderNatAt χ.LFunction ρ := by
    unfold analyticOrderNatAt
    rw [← hn]
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
  simpa [mult] using
    (show (1 : ℝ) ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) by exact_mod_cast hnat)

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
