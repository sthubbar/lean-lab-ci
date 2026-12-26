/-
Job P21v2, piece 3 of 5. A split of
`SplitDecomp513a829.leaf_hybrid_short_scale_core` into small named leaves.
P0069 Baker Harman Pintz 1997, page 11 display 3.4 and page 12, the residual
estimate below the minimum length in the Huxley subdivision.
The split follows the page 12 route: one unit height window is counted by the
mean square, then the unit subdivision of Huxley page 166 display 2.9 carries the
count to the full height range.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_Decomp513a_829

namespace LeanLab.FX.P21.HybridShortScaleCore

open Classical Complex
open LeanLab.BHP1997 LeanLab.BHP1997.SplitDecomp513a829
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ### Elementary leaves -/

/-- LEAF: elementary, the Huxley page 166 display 2.9 subdivision with unit length.
If every half open unit window of heights holds at most `M` points, and every point has
height at most `T`, then the whole set holds at most `(2 * T + 1) * M` points. -/
theorem leaf_card_le_of_unit_windows {ι : Type*} (S : Finset ι) (t : ι → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (ht : ∀ r ∈ S, |t r| ≤ T)
    (hlocal : ∀ u : ℝ, ((S.filter (fun r => u ≤ t r ∧ t r < u + 1)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ (2 * T + 1) * M := by
  classical
  -- cover by windows u_k = -T + k, k = 0..n where n = ⌊2T⌋
  set n := ⌊2 * T⌋₊ with hn
  have hcover : S ⊆ (Finset.range (n + 1)).biUnion
      (fun k : ℕ => S.filter (fun r => (-T + k) ≤ t r ∧ t r < (-T + k) + 1)) := by
    intro r hr
    have h1 := abs_le.mp (ht r hr)
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨⌊t r + T⌋₊, ?_, hr, ?_, ?_⟩
    · have : ⌊t r + T⌋₊ ≤ ⌊2 * T⌋₊ := Nat.floor_le_floor (by linarith)
      omega
    · have := Nat.floor_le (show 0 ≤ t r + T by linarith)
      linarith
    · have := Nat.lt_floor_add_one (t r + T)
      linarith
  have hcard : S.card ≤ ∑ k ∈ Finset.range (n + 1),
      (S.filter (fun r => (-T + k) ≤ t r ∧ t r < (-T + k) + 1)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h3 : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (n + 1),
      ((S.filter (fun r => (-T + k) ≤ t r ∧ t r < (-T + k) + 1)).card : ℝ) := by
    exact_mod_cast hcard
  have h4 : ∑ k ∈ Finset.range (n + 1),
      ((S.filter (fun r => (-T + k) ≤ t r ∧ t r < (-T + k) + 1)).card : ℝ) ≤ ((n : ℝ) + 1) * M := by
    calc _ ≤ ∑ _k ∈ Finset.range (n + 1), M := Finset.sum_le_sum (fun k _ => hlocal _)
      _ = ((n : ℝ) + 1) * M := by simp
  have h5 : (n : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  calc (S.card : ℝ) ≤ ((n : ℝ) + 1) * M := h3.trans h4
    _ ≤ (2 * T + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hM

/-- LEAF: elementary. The coefficient energy of page 11 display 3.3 is a sum of
nonnegative terms. -/
theorem leaf_energy_nonneg (a : ℕ → ℂ) (c1 c2 F : ℝ) :
    0 ≤ MeanSquareC165.energy a c1 c2 F := by
  unfold MeanSquareC165.energy
  exact Finset.sum_nonneg (fun n _ => by positivity)

/-- LEAF: elementary. The large values envelope of display 3.4 is nonnegative in the
range of the lemma. -/
theorem leaf_envelope_nonneg (a : ℕ → ℂ) (c1 c2 F T V x : ℝ) (q : ℕ)
    (hx : 2 ≤ x) (hF : 2 ≤ F) (hT : 2 < T) (hq : 1 ≤ q) (hV : 0 < V) :
    0 ≤ Real.log x ^ 2 *
      (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
        MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  have hG := leaf_energy_nonneg a c1 c2 F
  have hF0 : 0 < F := by linarith
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlog : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have h1 : 0 ≤ MeanSquareC165.energy a c1 c2 F * F / V ^ 2 := by positivity
  have h2 : 0 ≤ MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6 := by positivity
  exact mul_nonneg hlog (add_nonneg h1 h2)

/-- LEAF: elementary. Multiplying a quotient by a positive height returns the
numerator. -/
theorem leaf_cancel_height (Kk T : ℝ) (hT : 0 < T) : T * (Kk / T) = Kk := by
  field_simp

/-! ### The analytic leaf -/

/-- LEAF: analytic core, one unit height window instead of the whole range.
P0069 page 11 display 3.4 and page 12. In the residual range of the Huxley
subdivision, where the polynomial length is below the modulus, the modulus height
product lies between `F log x ^ 2` and `F ^ (9 / 4)`, and the threshold lies between the
two energy barriers, the well spaced points in a single half open unit window of heights
number at most the display 3.4 envelope divided by the height. The division by the height
is what lets the unit subdivision of `leaf_card_le_of_unit_windows` keep the same
envelope. The centered square mean gives the first envelope term and the cubic moment
the second. -/
theorem leaf_unit_window_card_bound :
    ∀ Bb c1 c2 Kk : ℝ, 0 < c1 → c1 < c2 → 0 < Kk → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a Bb →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * Kk ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * Kk ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        ∀ u : ℝ, ((S.filter (fun p => u ≤ p.1 ∧ p.1 < u + 1)).card : ℝ) ≤
          C * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
              MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) / T := by
  sorry

/-! ### Assembly, no sorry of its own -/

/-- The parent step `SplitDecomp513a829.leaf_hybrid_short_scale_core`, assembled from
the leaves above.
CONDITIONAL on the open leaves above. -/
theorem leaf_hybrid_short_scale_core :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * K ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  intro B c1 c2 K hc1 hc2 hK
  obtain ⟨C0, hC0, hwin⟩ := leaf_unit_window_card_bound B c1 c2 K hc1 hc2 hK
  refine ⟨3 * C0, by linarith, ?_⟩
  intro x F T V q S a ha hx hF hFx hT hTx hq hqx hV hws hheight hvals hclose
    hFq hqT hqT4 hlow hhigh
  set G := MeanSquareC165.energy a c1 c2 F with hG
  set W := Real.log x ^ 2 * (G * F / V ^ 2 + G ^ 3 * F * (q : ℝ) * T / V ^ 6) with hW
  have hT0 : (0 : ℝ) < T := by linarith
  have hWnn : 0 ≤ W := by
    rw [hW, hG]
    exact leaf_envelope_nonneg a c1 c2 F T V x q hx hF hT hq hV
  have hMnn : 0 ≤ C0 * W / T := by positivity
  have hlocal : ∀ u : ℝ, ((S.filter (fun p => u ≤ p.1 ∧ p.1 < u + 1)).card : ℝ) ≤
      C0 * W / T := by
    intro u
    have := hwin x F T V q S a ha hx hF hFx hT hTx hq hqx hV hws hheight hvals hclose
      hFq hqT hqT4 hlow hhigh u
    calc ((S.filter (fun p => u ≤ p.1 ∧ p.1 < u + 1)).card : ℝ)
        ≤ C0 * Real.log x ^ 2 * (G * F / V ^ 2 + G ^ 3 * F * (q : ℝ) * T / V ^ 6) / T :=
          this
      _ = C0 * W / T := by rw [hW]; ring
  have hcount := leaf_card_le_of_unit_windows S Prod.fst hT0.le hMnn hheight hlocal
  have hstep : (2 * T + 1) * (C0 * W / T) ≤ (3 * T) * (C0 * W / T) :=
    mul_le_mul_of_nonneg_right (by linarith) hMnn
  have hcancel : (3 * T) * (C0 * W / T) = 3 * (C0 * W) := by
    have := leaf_cancel_height (C0 * W) T hT0
    calc (3 * T) * (C0 * W / T) = 3 * (T * (C0 * W / T)) := by ring
      _ = 3 * (C0 * W) := by rw [this]
  have hfinal : (S.card : ℝ) ≤ 3 * (C0 * W) := by
    calc (S.card : ℝ) ≤ (2 * T + 1) * (C0 * W / T) := hcount
      _ ≤ (3 * T) * (C0 * W / T) := hstep
      _ = 3 * (C0 * W) := hcancel
  calc (S.card : ℝ) ≤ 3 * (C0 * W) := hfinal
    _ = 3 * C0 * Real.log x ^ 2 * (G * F / V ^ 2 + G ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
        rw [hW]; ring

/-- Statement check. The assembled theorem has exactly the statement of the parent
step, so it can replace it. -/
example : type_of% LeanLab.BHP1997.SplitDecomp513a829.leaf_hybrid_short_scale_core :=
  @leaf_hybrid_short_scale_core

end LeanLab.FX.P21.HybridShortScaleCore
