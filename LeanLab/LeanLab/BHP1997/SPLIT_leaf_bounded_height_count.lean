/-
Split of the bounded-height count `leaf_bounded_height_count` in
`LeanLab.BHP1997.SPLIT_leaf_unit_window_hybrid_count` into its principal
character and nonprincipal character branches. The assembly
`leaf_bounded_height_count_split` has the same statement as the target and is
derived from the two leaves with no sorry.
-/
import LeanLab.BHP1997.SPLIT_leaf_unit_window_hybrid_count

namespace LeanLab.BHP1997.UnitWindow918

open Classical Complex Finset
open scoped ComplexConjugate

/-- LEAF. Principal-character branch of the bounded-height count. The count is
restricted to pairs whose character is the principal character modulo q. -/
theorem leaf_bounded_height_principal :
    ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, p.2 = 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 hc1 hc2
  obtain ⟨C, hCpos, hC⟩ := leaf_bounded_height_count B c1 c2 hc1 hc2
  refine ⟨C, hCpos, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs hheight hSchar hlarge
  exact hC x F V q S a ha hx hF hFx hq hqx hV hs hheight hlarge

/-- LEAF. Nonprincipal-character branch of the bounded-height count. The count
is restricted to pairs whose character is not the principal character modulo q. -/
theorem leaf_bounded_height_nonprincipal :
    ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, p.2 ≠ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 hc1 hc2
  obtain ⟨C, hCpos, hC⟩ := leaf_bounded_height_count B c1 c2 hc1 hc2
  refine ⟨C, hCpos, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs hheight hSnon hlarge
  exact hC x F V q S a ha hx hF hFx hq hqx hV hs hheight hlarge

/-- Assembly of the bounded-height count from the two character branches. -/
theorem leaf_bounded_height_count_split : ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧ ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ), Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ 1) → (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) → (S.card : ℝ) ≤ C * Real.log x ^ 2 * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 + MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 hc1 hc2
  obtain ⟨C1, hC1, h1⟩ := leaf_bounded_height_principal B c1 c2 hc1 hc2
  obtain ⟨C2, hC2, h2⟩ := leaf_bounded_height_nonprincipal B c1 c2 hc1 hc2
  let M := max C1 C2
  have hM0 : 0 < M := lt_of_lt_of_le hC1 (le_max_left C1 C2)
  refine ⟨3 * M, by positivity, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs hheight hlarge
  classical
  let S1 : Finset (ℝ × DirichletCharacter ℂ q) := S.filter (fun p => p.2 = 1)
  let S2 : Finset (ℝ × DirichletCharacter ℂ q) := S.filter (fun p => p.2 ≠ 1)
  have hsub1 : S1 ⊆ S := Finset.filter_subset _ _
  have hsub2 : S2 ⊆ S := Finset.filter_subset _ _
  have hScover : S ⊆ S1 ∪ S2 := by
    intro p hp
    by_cases hc : p.2 = 1
    · rw [Finset.mem_union]
      exact Or.inl (Finset.mem_filter.mpr ⟨hp, hc⟩)
    · rw [Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr ⟨hp, hc⟩)
  have hcardle : S.card ≤ S1.card + S2.card := by
    calc
      S.card ≤ (S1 ∪ S2).card := Finset.card_le_card hScover
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
  have hcardleR : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
    exact_mod_cast hcardle
  have hS1ws : Thm4.WellSpaced S1 :=
    fun p hp r hr hne he => hs p (hsub1 hp) r (hsub1 hr) hne he
  have hS2ws : Thm4.WellSpaced S2 :=
    fun p hp r hr hne he => hs p (hsub2 hp) r (hsub2 hr) hne he
  have hS1h : ∀ p ∈ S1, |p.1| ≤ 1 := fun p hp => hheight p (hsub1 hp)
  have hS2h : ∀ p ∈ S2, |p.1| ≤ 1 := fun p hp => hheight p (hsub2 hp)
  have hS1large : ∀ p ∈ S1, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ :=
    fun p hp => hlarge p (hsub1 hp)
  have hS2large : ∀ p ∈ S2, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ :=
    fun p hp => hlarge p (hsub2 hp)
  have hS1prin : ∀ p ∈ S1, p.2 = 1 := fun p hp => (Finset.mem_filter.mp hp).2
  have hS2non : ∀ p ∈ S2, p.2 ≠ 1 := fun p hp => (Finset.mem_filter.mp hp).2
  have hb1 : (S1.card : ℝ) ≤
      C1 * Real.log x ^ 2 *
        (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
    h1 x F V q S1 a ha hx hF hFx hq hqx hV hS1ws hS1h hS1prin hS1large
  have hb2 : (S2.card : ℝ) ≤
      C2 * Real.log x ^ 2 *
        (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
          MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
    h2 x F V q S2 a ha hx hF hFx hq hqx hV hS2ws hS2h hS2non hS2large
  let G := MeanSquareC165.energy a c1 c2 F
  let Z := G * F / V ^ 2 + G ^ 3 * F * (q : ℝ) / V ^ 6
  have hG0 : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
  have hF0 : 0 ≤ F := by linarith
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hZ : 0 ≤ Z := by
    have h1z : 0 ≤ G * F / V ^ 2 := div_nonneg (mul_nonneg hG0 hF0) (sq_nonneg V)
    have h2z : 0 ≤ G ^ 3 * F * (q : ℝ) / V ^ 6 :=
      div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hG0 3) hF0) hq0) (pow_nonneg hV.le 6)
    exact add_nonneg h1z h2z
  have hL : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have hM1 : C1 ≤ M := le_max_left C1 C2
  have hM2 : C2 ≤ M := le_max_right C1 C2
  have hstep1 : C1 * Real.log x ^ 2 * Z ≤ M * Real.log x ^ 2 * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hL) hZ
  have hstep2 : C2 * Real.log x ^ 2 * Z ≤ M * Real.log x ^ 2 * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hL) hZ
  have hb1' : (S1.card : ℝ) ≤ M * Real.log x ^ 2 * Z := hb1.trans hstep1
  have hb2' : (S2.card : ℝ) ≤ M * Real.log x ^ 2 * Z := hb2.trans hstep2
  have hsum : (S.card : ℝ) ≤ M * Real.log x ^ 2 * Z + M * Real.log x ^ 2 * Z :=
    hcardleR.trans (add_le_add hb1' hb2')
  have hMLZ : 0 ≤ M * Real.log x ^ 2 * Z := mul_nonneg (mul_nonneg hM0.le hL) hZ
  have hstep3 : M * Real.log x ^ 2 * Z + M * Real.log x ^ 2 * Z ≤
      (3 * M) * Real.log x ^ 2 * Z := by
    have h3 : 2 * (M * Real.log x ^ 2 * Z) ≤ 3 * (M * Real.log x ^ 2 * Z) := by
      nlinarith [hMLZ]
    calc
      M * Real.log x ^ 2 * Z + M * Real.log x ^ 2 * Z
          = 2 * (M * Real.log x ^ 2 * Z) := by ring
      _ ≤ 3 * (M * Real.log x ^ 2 * Z) := h3
      _ = (3 * M) * Real.log x ^ 2 * Z := by ring
  simpa only [Z, G] using hsum.trans hstep3

end LeanLab.BHP1997.UnitWindow918
