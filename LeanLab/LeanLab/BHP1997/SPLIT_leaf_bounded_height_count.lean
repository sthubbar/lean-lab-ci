/-
P0069 pages 11 and 12, Lemma 1 display 3.4 at bounded height. AGY task367.
Splits `UnitWindow918.leaf_bounded_height_count` into four self-contained leaves:
1. Bounded-height hybrid mean square (handles q ≤ F and low thresholds V^4 ≤ G^2 F (log x)^2).
2. Bounded-height Halasz bound above the conductor threshold V^2 ≥ M G √q.
3. Bounded-height cubic-moment bound for large conductors q ≥ F^(9/4).
4. Residual intermediate regime F < q < F^(9/4) with G^2 F (log x)^2 < V^4 < M^2 G^2 q.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.MeanSquareC165

namespace LeanLab.BHP1997.BoundedHeightCount367

open Classical Complex Finset

/-- LEAF. MEDIUM. P0069 page 11 Lemma 1 display 3.3 at bounded height.
Hybrid mean square for a well-spaced set of character-height pairs with |t| ≤ 1,
retaining both the conductor scale q and the polynomial length F. -/
theorem leaf_bounded_height_mean_square_t367 :
    ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        2 ≤ F → 1 ≤ q → Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ 1) →
        (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
          C * ((q : ℝ) + F) * MeanSquareC165.energy a c1 c2 F := by
  sorry

/-- LEAF. MEDIUM. P0069 page 12, Halasz inequality with smooth character completion
at bounded height. Above the conductor threshold V^2 ≥ M * G * √q, the off-diagonal
Gram contribution is absorbed and the count is at most C * G * F / V^2. -/
theorem leaf_bounded_height_halasz_threshold_t367 :
    ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ (F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        2 ≤ F → 1 ≤ q → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ) ≤ V ^ 2 →
        (S.card : ℝ) ≤ C * (MeanSquareC165.energy a c1 c2 F * F / V ^ 2) := by
  sorry

/-- LEAF. MEDIUM. P0069 pages 11 and 12, display 3.4 at bounded height via the cubic
moment. When q ≥ F^(9/4), applying the hybrid mean square to the cube of the Dirichlet
polynomial yields the cubic large-values term without a logarithmic factor. -/
theorem leaf_bounded_height_cube_range_t367 :
    ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        2 ≤ F → 1 ≤ q → 0 < V → F ^ (9 / 4 : ℝ) ≤ (q : ℝ) →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (S.card : ℝ) ≤ C * (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  sorry

/-- LEAF. MEDIUM. P0069 pages 11 and 12, Lemma 1 display 3.4 at bounded height in the
intermediate conductor-amplitude regime F < q < F^(9/4) and G^2 * F * (log x)^2 < V^4 < M^2 * G^2 * q.
This isolates the Huxley large-values core below the Halasz threshold and above the
mean-square threshold. -/
theorem leaf_bounded_height_intermediate_range_t367 :
    ∀ B c1 c2 M : ℝ, 0 < c1 → c1 < c2 → 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        F < (q : ℝ) → (q : ℝ) < F ^ (9 / 4 : ℝ) →
        MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 2 < M * MeanSquareC165.energy a c1 c2 F * Real.sqrt (q : ℝ) →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  sorry

/-- CONDITIONAL on leaf_bounded_height_mean_square_t367,
leaf_bounded_height_halasz_threshold_t367, leaf_bounded_height_cube_range_t367,
and leaf_bounded_height_intermediate_range_t367.
Assembles the bounded-height form of BHP 1997 Lemma 1 display 3.4 from the four leaves. -/
theorem leaf_bounded_height_count_split_t367 :
    ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 hc1 hc2
  obtain ⟨C1, hC1, hms⟩ := leaf_bounded_height_mean_square_t367 c1 c2 hc1 hc2
  obtain ⟨M, C2, hM, hC2, hhal⟩ := leaf_bounded_height_halasz_threshold_t367 c1 c2 hc1 hc2
  obtain ⟨C3, hC3, hcube⟩ := leaf_bounded_height_cube_range_t367 c1 c2 hc1 hc2
  obtain ⟨C4, hC4, hmid⟩ := leaf_bounded_height_intermediate_range_t367 B c1 c2 M hc1 hc2 hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := (Real.log 2)⁻¹ ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := (2 * C1 + C2 + C3) * K + C1 + C4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x F V q S a ha hx hF hFx hq hqx hV hs ht hv
  let G : ℝ := MeanSquareC165.energy a c1 c2 F
  let L : ℝ := Real.log x
  let A : ℝ := G * F / V ^ 2
  let W : ℝ := G ^ 3 * F * (q : ℝ) / V ^ 6
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hF0 : 0 < F := by linarith
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
  have hKL : 1 ≤ K * L ^ 2 := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * L := by
      rw [inv_mul_eq_div, one_le_div hlog2]
      exact hL
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
    simpa [K, mul_pow] using hsq
  change (S.card : ℝ) ≤ C * L ^ 2 * (A + W)
  by_cases h1 : (q : ℝ) ≤ F ∨ V ^ 4 ≤ G ^ 2 * F * L ^ 2
  · have hsquare := hms F q S a hF hq hs ht
    have hcard := MeanSquareC165.cardinal_of_square_sum S
      (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV hv hsquare
    have hsplit : C1 * ((q : ℝ) + F) * G / V ^ 2 = C1 * A + C1 * (G * (q : ℝ) / V ^ 2) := by
      dsimp [A]; ring
    rw [hsplit] at hcard
    rcases h1 with hqF | hlow
    · have hqle : G * (q : ℝ) / V ^ 2 ≤ A := by
        dsimp [A]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqF hG) (sq_nonneg V)
      have hcard' : (S.card : ℝ) ≤ (2 * C1) * A := by linarith
      have h1' : (2 * C1) * A ≤ (2 * C1) * (K * L ^ 2) * A := by
        have := mul_le_mul_of_nonneg_left hKL (show 0 ≤ 2 * C1 by positivity)
        have := mul_le_mul_of_nonneg_right this hA
        linarith
      calc
        (S.card : ℝ) ≤ (2 * C1 * K) * L ^ 2 * A := by linarith
        _ ≤ C * L ^ 2 * A := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hA
          dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
        _ ≤ C * L ^ 2 * (A + W) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW) (by positivity)
    · have hqle : G * (q : ℝ) / V ^ 2 ≤ L ^ 2 * W := by
        dsimp [W]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (pow_pos hV 6)).2
        calc
          G * (q : ℝ) / V ^ 2 * V ^ 6 = G * (q : ℝ) * V ^ 4 := by field_simp [hV.ne']
          _ ≤ G * (q : ℝ) * (G ^ 2 * F * L ^ 2) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
          _ = L ^ 2 * (G ^ 3 * F * (q : ℝ)) := by ring
      have hA1 : C1 * A ≤ (C1 * K) * L ^ 2 * A := by
        have := mul_le_mul_of_nonneg_left hKL hC1.le
        have := mul_le_mul_of_nonneg_right this hA
        linarith
      calc
        (S.card : ℝ) ≤ C1 * A + C1 * (L ^ 2 * W) :=
          hcard.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqle hC1.le))
        _ ≤ (C1 * K) * L ^ 2 * A + C1 * L ^ 2 * W := by linarith
        _ ≤ C * L ^ 2 * A + C * L ^ 2 * W := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hA
            dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
          · apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hW
            dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
        _ = C * L ^ 2 * (A + W) := by ring
  · push_neg at h1
    rcases h1 with ⟨hqF, hlow⟩
    by_cases h2 : M * G * Real.sqrt (q : ℝ) ≤ V ^ 2
    · have hcard := hhal F V q S a hF hq hV hs ht hv h2
      have hA2 : C2 * A ≤ (C2 * K) * L ^ 2 * A := by
        have := mul_le_mul_of_nonneg_left hKL hC2.le
        have := mul_le_mul_of_nonneg_right this hA
        linarith
      calc
        (S.card : ℝ) ≤ (C2 * K) * L ^ 2 * A := hcard.trans hA2
        _ ≤ C * L ^ 2 * A := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hA
          dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
        _ ≤ C * L ^ 2 * (A + W) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW) (by positivity)
    · push_neg at h2
      by_cases h3 : F ^ (9 / 4 : ℝ) ≤ (q : ℝ)
      · have hcard := hcube F V q S a hF hq hV h3 hs ht hv
        have hW3 : C3 * W ≤ (C3 * K) * L ^ 2 * W := by
          have := mul_le_mul_of_nonneg_left hKL hC3.le
          have := mul_le_mul_of_nonneg_right this hW
          linarith
        calc
          (S.card : ℝ) ≤ (C3 * K) * L ^ 2 * W := hcard.trans hW3
          _ ≤ C * L ^ 2 * W := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hW
            dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
          _ ≤ C * L ^ 2 * (A + W) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)
      · push_neg at h3
        have hcard := hmid x F V q S a ha hx hF hFx hq hqx hV hs ht hv hqF h3 hlow h2
        calc
          (S.card : ℝ) ≤ C4 * L ^ 2 * W := hcard
          _ ≤ C * L ^ 2 * W := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hW
            dsimp [C]; nlinarith [hK, hC1, hC2, hC3, hC4]
          _ ≤ C * L ^ 2 * (A + W) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)

end LeanLab.BHP1997.BoundedHeightCount367
