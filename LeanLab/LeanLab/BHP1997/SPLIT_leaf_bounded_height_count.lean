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

/-- Pointwise Cauchy-Schwarz bound for the Dirichlet polynomial from its energy. -/
private theorem dirPoly_sq_le_energy_bh9c4 (a : ℕ → ℂ) {c1 c2 F : ℝ}
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hF : 1 ≤ F) :
    ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2 ≤
      (c2 + 1) * F * MeanSquareC165.energy a c1 c2 F := by
  let N := ⌊c2 * F⌋₊
  let U := (Finset.range (N + 1)).filter (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let b (n : ℕ) := a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  let G := MeanSquareC165.energy a c1 c2 F
  have hGt : 0 ≤ G :=
    Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hsingle (n : ℕ) (hn : n ∈ U) : ‖b n‖ ^ 2 ≤ ‖a n‖ ^ 2 / (n : ℝ) := by
    have hnp : 0 < (n : ℝ) := (mul_pos hc1 hF0).trans (Finset.mem_filter.mp hn).2.1
    change ‖a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 2 ≤ _
    rw [← Decomp513a.critical_line_term n hnp (a n) (χ n) t, norm_mul, norm_mul,
      Complex.norm_exp]
    have he : (-((Real.log n * t : ℝ) : ℂ) * I).re = 0 := by
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        neg_zero, zero_mul, sub_zero]
    rw [he, Real.exp_zero, mul_one]
    have h : ‖a n / (n : ℂ) ^ (1 / 2 : ℂ)‖ * ‖χ (n : ZMod q)‖ ≤
        ‖a n / (n : ℂ) ^ (1 / 2 : ℂ)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2).trans_eq
      (Decomp513a.critical_line_coefficient_norm_sq n hnp (a n))
  have hCard : (U.card : ℝ) ≤ (c2 + 1) * F := by
    have hcard : U.card ≤ N + 1 := by
      simpa only [Finset.card_range] using
        Finset.card_le_card (Finset.filter_subset _ (Finset.range (N + 1)))
    have hN : (N : ℝ) ≤ c2 * F := Nat.floor_le (by positivity)
    have hcard' : (U.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  change ‖∑ n ∈ U, b n‖ ^ 2 ≤ (c2 + 1) * F * G
  calc
    _ ≤ (∑ n ∈ U, ‖b n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (U.card : ℝ) * ∑ n ∈ U, ‖b n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (c2 + 1) * F * G := mul_le_mul hCard (Finset.sum_le_sum hsingle)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- At bounded height all samples of one character number at most three. -/
private theorem principal_card_le_three_bh9c4 {q : ℕ}
    (S : Finset (ℝ × DirichletCharacter ℂ q))
    (hs : Thm4.WellSpaced S) (hh : ∀ p ∈ S, |p.1| ≤ 1)
    (hχ : ∀ p ∈ S, p.2 = 1) : (S.card : ℝ) ≤ 3 := by
  have hlocal : ∀ u : ℝ,
      ((S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1).card : ℝ) ≤ 1 := by
    intro u
    have hcard : (S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp r hr
      by_contra hne
      obtain ⟨hpS, hpI⟩ := Finset.mem_filter.mp hp
      obtain ⟨hrS, hrI⟩ := Finset.mem_filter.mp hr
      have hgap : |p.1 - r.1| < 1 :=
        abs_lt.mpr ⟨by linarith [hpI.1, hrI.2], by linarith [hpI.2, hrI.1]⟩
      have hge := hs p hpS r hrS hne (by rw [hχ p hpS, hχ r hrS])
      linarith
    exact_mod_cast hcard
  have h := Decomp492b.card_le_of_local_intervals S Prod.fst
    (T := 1) (H := 1) (A := 1) (by norm_num) one_pos (by norm_num) hh hlocal
  norm_num at h
  exact_mod_cast h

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
  have hc2pos : 0 < c2 := hc1.trans hc2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2sq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2
  let C : ℝ := 3 * (c2 + 1) / (Real.log 2) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs hh hprin hlarge
  let E := MeanSquareC165.energy a c1 c2 F
  let A := E * F / V ^ 2
  let D := E ^ 3 * F * (q : ℝ) / V ^ 6
  have hF0 : 0 < F := by linarith
  have hE : 0 ≤ E :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hL0 : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  change (S.card : ℝ) ≤ C * (Real.log x) ^ 2 * (A + D)
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hpt := (pow_le_pow_left₀ hV.le (hlarge p hp) 2).trans
      (dirPoly_sq_le_energy_bh9c4 a p.2 p.1 hc1 hc2pos (by linarith : (1 : ℝ) ≤ F))
    have h1 : 1 ≤ (c2 + 1) * A := by
      rw [show (c2 + 1) * A = ((c2 + 1) * F * E) / V ^ 2 by
        dsimp only [A]; field_simp [hV.ne']]
      exact (le_div_iff₀ (sq_pos_of_pos hV)).mpr (by simpa only [one_mul] using hpt)
    have hcard := principal_card_le_three_bh9c4 S hs hh hprin
    have hL2 : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
      have hx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      exact pow_le_pow_left₀ hlog2.le hx2 2
    have hratio : 1 ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div hlog2sq).mpr hL2
    have hCL : 3 * (c2 + 1) ≤ C * (Real.log x) ^ 2 := by
      calc
        3 * (c2 + 1) = (3 * (c2 + 1)) * 1 := by ring
        _ ≤ (3 * (c2 + 1)) * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = C * (Real.log x) ^ 2 := by dsimp only [C]; ring
    have h3 : (3 : ℝ) ≤ 3 * ((c2 + 1) * A) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
      simpa using this
    calc
      (S.card : ℝ) ≤ 3 := hcard
      _ ≤ 3 * ((c2 + 1) * A) := h3
      _ = 3 * (c2 + 1) * A := by ring
      _ ≤ C * (Real.log x) ^ 2 * A := mul_le_mul_of_nonneg_right hCL hA0
      _ ≤ C * (Real.log x) ^ 2 * (A + D) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD0)
          (mul_nonneg hC.le hL0)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hC.le hL0) (add_nonneg hA0 hD0)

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
  sorry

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
