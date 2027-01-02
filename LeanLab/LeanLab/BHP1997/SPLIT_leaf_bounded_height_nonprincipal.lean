/-
Split of the nonprincipal-character branch of the bounded-height count
`leaf_bounded_height_nonprincipal` into smaller leaves. The assembly
`leaf_bounded_height_nonprincipal_split` has the same statement as the target
and is derived from the leaves with no sorry. The branch splits into a
low-amplitude part, closed here from the quadratic large values inequality,
and a high-amplitude part, left as a leaf.
-/
import LeanLab.BHP1997.SPLIT_leaf_bounded_height_count

namespace LeanLab.BHP1997.UnitWindow918

open Classical Complex Finset
open scoped ComplexConjugate

/-- LEAF. The off-diagonal smooth phase bound for nonprincipal characters.
One absolute constant bounds the completed nonprincipal character sum of the
trapezoid-weighted logarithmic phase, uniformly in unit frequency and in the
length scale at least two. This is the off-diagonal half of the quadratic
large values inequality on a height interval of length less than one. -/
theorem leaf_nonprincipal_smooth_offdiag {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) {F : ℝ}, 2 ≤ F →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, |u| ≤ 1 →
        ‖∑' n : ℤ,
          (let m := (1 : ℤ) * n
           ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2))
             ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
               Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)) *
          χ (n : ZMod q)‖ ≤ M * Real.sqrt (q : ℝ) := by
  sorry

/-- LEAF. The high-amplitude case of the bounded-height nonprincipal count.
When the squared threshold is below twice the energy times the square root of
the modulus times the off-diagonal constant, the conductor term dominates and
the large values estimate is the conductor-term branch at bounded height. -/
theorem leaf_nonprincipal_high_amplitude {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M : ℝ), 1 ≤ M →
      ∀ (B : ℝ) (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q))
        (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, p.2 ≠ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        V ^ 2 < 2 * M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ) →
        (S.card : ℝ) ≤ C₀ * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  sorry

/-- LEAF. Per-character bounded-height packing. The heights of the samples
attached to one fixed character are one-separated and lie in the interval
from minus one to one, so at most three samples share that character. This
feeds the conductor-term branch of the large values estimate. -/
theorem leaf_nonprincipal_per_character_packing {q : ℕ}
    (S : Finset (ℝ × DirichletCharacter ℂ q)) (χ : DirichletCharacter ℂ q)
    (hs : Thm4.WellSpaced S) (hh : ∀ p ∈ S, |p.1| ≤ 1) :
    ((S.filter fun p => p.2 = χ).card : ℝ) ≤ 3 := by
  classical
  let T : Finset (ℝ × DirichletCharacter ℂ q) := S.filter fun p => p.2 = χ
  let T1 : Finset (ℝ × DirichletCharacter ℂ q) := T.filter fun p => p.1 ≤ -(1 : ℝ) / 3
  let T2 : Finset (ℝ × DirichletCharacter ℂ q) :=
    T.filter fun p => -(1 : ℝ) / 3 < p.1 ∧ p.1 ≤ (1 : ℝ) / 3
  let T3 : Finset (ℝ × DirichletCharacter ℂ q) := T.filter fun p => (1 : ℝ) / 3 < p.1
  have hsingle : ∀ U : Finset (ℝ × DirichletCharacter ℂ q), U ⊆ T →
      (∀ p ∈ U, ∀ r ∈ U, |p.1 - r.1| < 1) → U.card ≤ 1 := by
    intro U hUT hdiam
    apply Finset.card_le_one.mpr
    intro p hp r hr
    by_contra hne
    have hpT : p ∈ T := hUT hp
    have hrT : r ∈ T := hUT hr
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hrS : r ∈ S := (Finset.mem_filter.mp hrT).1
    have hχp : p.2 = χ := (Finset.mem_filter.mp hpT).2
    have hχr : r.2 = χ := (Finset.mem_filter.mp hrT).2
    have hge : 1 ≤ |p.1 - r.1| := hs p hpS r hrS hne (by rw [hχp, hχr])
    exact (not_lt_of_ge hge) (hdiam p hp r hr)
  have hT1 : T1.card ≤ 1 := by
    apply hsingle T1 (Finset.filter_subset _ _)
    intro p hp r hr
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hrT : r ∈ T := (Finset.mem_filter.mp hr).1
    have hp1 : p.1 ≤ -(1 : ℝ) / 3 := (Finset.mem_filter.mp hp).2
    have hr1 : r.1 ≤ -(1 : ℝ) / 3 := (Finset.mem_filter.mp hr).2
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hrS : r ∈ S := (Finset.mem_filter.mp hrT).1
    have hp0 : -(1 : ℝ) ≤ p.1 := (abs_le.mp (hh p hpS)).1
    have hr0 : -(1 : ℝ) ≤ r.1 := (abs_le.mp (hh r hrS)).1
    rw [abs_lt]
    constructor <;> linarith
  have hT2 : T2.card ≤ 1 := by
    apply hsingle T2 (Finset.filter_subset _ _)
    intro p hp r hr
    have hp2 := (Finset.mem_filter.mp hp).2
    have hr2 := (Finset.mem_filter.mp hr).2
    rw [abs_lt]
    constructor <;> linarith [hp2.1, hp2.2, hr2.1, hr2.2]
  have hT3 : T3.card ≤ 1 := by
    apply hsingle T3 (Finset.filter_subset _ _)
    intro p hp r hr
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hrT : r ∈ T := (Finset.mem_filter.mp hr).1
    have hp3 : (1 : ℝ) / 3 < p.1 := (Finset.mem_filter.mp hp).2
    have hr3 : (1 : ℝ) / 3 < r.1 := (Finset.mem_filter.mp hr).2
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hrS : r ∈ S := (Finset.mem_filter.mp hrT).1
    have hp0 : p.1 ≤ 1 := (abs_le.mp (hh p hpS)).2
    have hr0 : r.1 ≤ 1 := (abs_le.mp (hh r hrS)).2
    rw [abs_lt]
    constructor <;> linarith
  have hcover : T ⊆ T1 ∪ T2 ∪ T3 := by
    intro p hp
    by_cases h1 : p.1 ≤ -(1 : ℝ) / 3
    · rw [Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : p.1 ≤ (1 : ℝ) / 3
      · rw [Finset.mem_union, Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, ⟨lt_of_not_ge h1, h2⟩⟩))
      · rw [Finset.mem_union, Finset.mem_union]
        exact Or.inr (Finset.mem_filter.mpr ⟨hp, lt_of_not_ge h2⟩)
  have hcard : T.card ≤ T1.card + T2.card + T3.card := by
    calc T.card ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_le_card hcover
      _ ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
      _ ≤ T1.card + T2.card + T3.card := by
        have h := Finset.card_union_le T1 T2
        omega
  have hcardR : (T.card : ℝ) ≤ 3 := by
    have hnat : T.card ≤ 3 := by omega
    exact_mod_cast hnat
  simpa [T] using hcardR

/-- Assembly of the nonprincipal-character branch from its leaves. The set is
divided into three height pieces of diameter less than one; on each piece the
quadratic large values inequality and the threshold absorption close the
low-amplitude case, and the high-amplitude leaf closes the remaining case. -/
theorem leaf_bounded_height_nonprincipal_split : ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧ ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ), Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ 1) → (∀ p ∈ S, p.2 ≠ 1) → (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) → (S.card : ℝ) ≤ C * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 + MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 hc1 hc2
  have hc2pos : 0 < c2 := hc1.trans hc2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2sq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2
  obtain ⟨M1, hM1pos, hoffbound⟩ := leaf_nonprincipal_smooth_offdiag hc1 hc2
  obtain ⟨C0, hC0pos, hhigh⟩ := leaf_nonprincipal_high_amplitude hc1 hc2
  let M : ℝ := M1 + (2 * c2 + 1)
  have hMpos : 0 < M := by show 0 < M1 + (2 * c2 + 1); positivity
  have hMge1 : 1 ≤ M := by show 1 ≤ M1 + (2 * c2 + 1); nlinarith [hM1pos, hc2pos]
  have hM1M : M1 ≤ M := by show M1 ≤ M1 + (2 * c2 + 1); linarith [hc2pos]
  have hCL : 0 < 2 * M / (Real.log 2) ^ 2 := div_pos (mul_pos (by norm_num) hMpos) hlog2sq
  let K : ℝ := max (2 * M / (Real.log 2) ^ 2) C0
  have hKpos : 0 < K := lt_of_lt_of_le hCL (le_max_left _ _)
  refine ⟨3 * K, mul_pos (by norm_num) hKpos, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs hh hnp hlarge
  have hF0 : 0 < F := by linarith
  have hE : 0 ≤ MeanSquareC165.energy a c1 c2 F :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hA0 : 0 ≤ MeanSquareC165.energy a c1 c2 F * F / V ^ 2 :=
    div_nonneg (mul_nonneg hE hF0.le) (sq_nonneg V)
  have hW0 : 0 ≤ MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hE 3) hF0.le) (Nat.cast_nonneg q))
      (pow_nonneg hV.le 6)
  have hAZ : 0 ≤ MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
      MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6 := add_nonneg hA0 hW0
  have hL : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have hL2 : (Real.log 2) ^ 2 ≤ Real.log x ^ 2 := by
    have hx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    exact pow_le_pow_left₀ hlog2.le hx2 2
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let : NeZero q := ⟨by omega⟩
  let T1 : Finset (ℝ × DirichletCharacter ℂ q) := S.filter (fun p => p.1 ≤ -(1 : ℝ) / 3)
  let T2 : Finset (ℝ × DirichletCharacter ℂ q) :=
    S.filter (fun p => -(1 : ℝ) / 3 < p.1 ∧ p.1 ≤ (1 : ℝ) / 3)
  let T3 : Finset (ℝ × DirichletCharacter ℂ q) := S.filter (fun p => (1 : ℝ) / 3 < p.1)
  have hsub1 : T1 ⊆ S := Finset.filter_subset _ _
  have hsub2 : T2 ⊆ S := Finset.filter_subset _ _
  have hsub3 : T3 ⊆ S := Finset.filter_subset _ _
  have key : ∀ T : Finset (ℝ × DirichletCharacter ℂ q),
      T ⊆ S → (∀ p ∈ T, ∀ r ∈ T, |p.1 - r.1| < 1) →
      (T.card : ℝ) ≤ K * Real.log x ^ 2 *
        (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
    intro T hTsub hTdiam
    have hTws : Thm4.WellSpaced T :=
      fun p hp r hr hne he => hs p (hTsub hp) r (hTsub hr) hne he
    have hTh : ∀ p ∈ T, |p.1| ≤ 1 := fun p hp => hh p (hTsub hp)
    have hTnp : ∀ p ∈ T, p.2 ≠ 1 := fun p hp => hnp p (hTsub hp)
    have hTlarge : ∀ p ∈ T, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ :=
      fun p hp => hlarge p (hTsub hp)
    by_cases hlow : 2 * M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ) ≤ V ^ 2
    · obtain ⟨hfinite, hmajor, hmass⟩ := leaf_window_weight hc1 hc2 hF
      have hmassM : (2 * c2 + 1) ≤ M := by
        show 2 * c2 + 1 ≤ M1 + (2 * c2 + 1); linarith [hM1pos]
      have hmass' : (∑' n : ℤ, max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2)))) ≤ M * F :=
        hmass.trans (mul_le_mul_of_nonneg_right hmassM hF0.le)
      have hoff : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, |u| ≤ 1 →
          ‖∑' n : ℤ,
            (let m := (1 : ℤ) * n
             ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2))
               ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
                 Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)) *
            χ (n : ZMod q)‖ ≤ M * Real.sqrt (q : ℝ) := by
        intro χ hχ u hu
        exact (hoffbound q hF χ hχ u hu).trans
          (mul_le_mul_of_nonneg_right hM1M (Real.sqrt_nonneg _))
      have hgram := leaf_window_gram T a hc1 hc2 hF hV hTws hTlarge hTdiam hfinite hmajor
        hmass' hoff
      have hsmall : MeanSquareC165.energy a c1 c2 F * (M * Real.sqrt (q : ℝ)) ≤ V ^ 2 / 2 := by
        have e1 : MeanSquareC165.energy a c1 c2 F * (M * Real.sqrt (q : ℝ)) =
            (2 * M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ)) / 2 := by ring
        rw [e1]
        linarith [hlow]
      have hcount := Decomp492b.count_le_of_quadratic_bound (Nat.cast_nonneg T.card) hV
        (mul_nonneg hE (mul_nonneg hMpos.le hF0.le)) hgram hsmall
      rw [show (2 * MeanSquareC165.energy a c1 c2 F * (M * F)) / V ^ 2 =
            (2 * M) * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2) from by
            field_simp [hV.ne']] at hcount
      have h2Mle : 2 * M ≤ K * Real.log x ^ 2 := by
        have h1 : 2 * M = (2 * M / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
          rw [div_mul_cancel₀ (2 * M) hlog2sq.ne']
        calc 2 * M = (2 * M / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := h1
          _ ≤ (2 * M / (Real.log 2) ^ 2) * Real.log x ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (div_nonneg (mul_nonneg (by norm_num) hMpos.le) hlog2sq.le)
          _ ≤ K * Real.log x ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hL
      calc (T.card : ℝ) ≤ (2 * M) * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2) := hcount
        _ ≤ K * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2) :=
          mul_le_mul_of_nonneg_right h2Mle hA0
        _ ≤ K * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
              MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW0) (mul_nonneg hKpos.le hL)
    · have hneg : V ^ 2 < 2 * M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ) :=
        lt_of_not_ge hlow
      have hhighT := hhigh M hMge1 B x F V q T a ha hx hF hFx hq hqx hV hTws hTh hTnp
        hTlarge hneg
      have hC0leK : C0 ≤ K := le_max_right _ _
      calc (T.card : ℝ) ≤ C0 * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := hhighT
        _ ≤ K * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0leK hL) hW0
        _ ≤ K * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
              MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA0) (mul_nonneg hKpos.le hL)
  have hT1diam : ∀ p ∈ T1, ∀ r ∈ T1, |p.1 - r.1| < 1 := by
    intro p hp r hr
    have hpS := hsub1 hp
    have hp1le : p.1 ≤ -(1 : ℝ) / 3 := (Finset.mem_filter.mp hp).2
    have hr1hi : r.1 ≤ -(1 : ℝ) / 3 := (Finset.mem_filter.mp hr).2
    have hp1lo : -(1 : ℝ) ≤ p.1 := by have h := abs_le.mp (hh p hpS); linarith [h.1]
    have hr1lo : -(1 : ℝ) ≤ r.1 := by
      have h := abs_le.mp (hh r (hsub1 hr)); linarith [h.1]
    rw [abs_lt]
    constructor <;> linarith
  have hT2diam : ∀ p ∈ T2, ∀ r ∈ T2, |p.1 - r.1| < 1 := by
    intro p hp r hr
    have hp2 := (Finset.mem_filter.mp hp).2
    have hr2 := (Finset.mem_filter.mp hr).2
    rw [abs_lt]
    constructor <;> linarith
  have hT3diam : ∀ p ∈ T3, ∀ r ∈ T3, |p.1 - r.1| < 1 := by
    intro p hp r hr
    have hp3 := (Finset.mem_filter.mp hp).2
    have hrS := hsub3 hr
    have hr3 := (Finset.mem_filter.mp hr).2
    have hp1hi : p.1 ≤ 1 := by have h := abs_le.mp (hh p (hsub3 hp)); linarith [h.2]
    have hr1hi : r.1 ≤ 1 := by have h := abs_le.mp (hh r hrS); linarith [h.2]
    rw [abs_lt]
    constructor <;> linarith
  have hb1 : (T1.card : ℝ) ≤ K * Real.log x ^ 2 *
      (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
        MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
    key T1 hsub1 hT1diam
  have hb2 : (T2.card : ℝ) ≤ K * Real.log x ^ 2 *
      (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
        MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
    key T2 hsub2 hT2diam
  have hb3 : (T3.card : ℝ) ≤ K * Real.log x ^ 2 *
      (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
        MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
    key T3 hsub3 hT3diam
  have hcover : S ⊆ T1 ∪ T2 ∪ T3 := by
    intro p hp
    by_cases h1 : p.1 ≤ -(1 : ℝ) / 3
    · rw [Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : p.1 ≤ (1 : ℝ) / 3
      · rw [Finset.mem_union, Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, ⟨by linarith, h2⟩⟩))
      · rw [Finset.mem_union, Finset.mem_union]
        exact Or.inr (Finset.mem_filter.mpr ⟨hp, by linarith⟩)
  have hcardle : S.card ≤ T1.card + T2.card + T3.card := by
    calc S.card ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_le_card hcover
      _ ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
      _ ≤ T1.card + T2.card + T3.card := by
        have h := Finset.card_union_le T1 T2
        omega
  have hcardleR : (S.card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) + (T3.card : ℝ) := by
    exact_mod_cast hcardle
  calc (S.card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) + (T3.card : ℝ) := hcardleR
    _ ≤ K * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) +
        K * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) +
        K * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
      add_le_add (add_le_add hb1 hb2) hb3
    _ = 3 * K * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by ring

end LeanLab.BHP1997.UnitWindow918
