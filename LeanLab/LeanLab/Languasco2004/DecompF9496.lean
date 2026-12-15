/-
Split of the dyadic character reduction in Decomp489f.
Perelli and Pintz 1993, page 48, display 24.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
The interior uses relative windows and a logarithmic dyadic cover.
The clipped endpoint strip is estimated separately.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp489f
import LeanLab.Halupczok2012.MinorWindows804

namespace LeanLab.Languasco2004.Decomp489f
open Finset Real MeasureTheory Decomp279b Decomp489a
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. Before the endpoint strip, the clipped fixed window equals the
untruncated finite interval sum. This is only finite endpoint bookkeeping. -/
theorem short_eq_untruncated_F9496 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y x h : ℝ) (hx : 0 ≤ x) (hxY : x + h ≤ Y) :
    shortCharacterSum χ Y x h = untruncatedShortSum χ x h := by
  sorry

/-- LEAF. On one dyadic block, averaging relative windows controls the
fixed window of half length. The enlarged block has the same uniform bound V. -/
theorem relative_block_F9496 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y h M V : ℝ} (hh : 0 < h) (hM : 100 * h ≤ M) (hMY : M < Y) (hV : 0 ≤ V)
    (hbound : ∀ θ : ℝ, h / (20 * M) ≤ θ → θ < 20 * h / M →
      (∫ x in Set.Icc M (3 * M), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2) ≤ V) :
    (∫ x in Set.Icc M (2 * M), ‖untruncatedShortSum χ x (h / 2)‖ ^ 2) ≤
      96 * V := by
  sorry

/-- LEAF. The initial dyadic block and the remaining cover lose only a
logarithmic factor. This estimate concerns the untruncated fixed window. -/
theorem dyadic_interior_F9496 (N Y Q : ℝ) (hN : Real.exp 1 ≤ N) (hYN : Y ≤ N)
    (hQ : 1 ≤ Q) (q : ℕ) (hq : 1 ≤ q) (hqQ : 100 * (q : ℝ) * Q ≤ Y)
    (χ : DirichletCharacter ℂ q) (V : ℝ) (hV : 0 ≤ V)
    (hbound : ∀ M θ : ℝ, 100 * (q : ℝ) * Q ≤ M → M < Y →
      (q : ℝ) * Q / (20 * M) ≤ θ → θ < 20 * (q : ℝ) * Q / M →
      (∫ x in Set.Icc M (3 * M), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2) ≤ V) :
    (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
      ‖untruncatedShortSum χ x ((q : ℝ) * Q / 2)‖ ^ 2) ≤
        (192 / Real.log 2) * Real.log N * V := by
  sorry

/-- LEAF. On the last half window, the trivial coefficient bound gives a
cubic length times a squared logarithm. Away from that strip the two sums agree. -/
theorem edge_comparison_F9496 (N Y Q : ℝ) (hN : Real.exp 1 ≤ N) (hYN : Y ≤ N)
    (hQ : 1 ≤ Q) (q : ℕ) (hq : 1 ≤ q) (hqQ : 100 * (q : ℝ) * Q ≤ Y)
    (χ : DirichletCharacter ℂ q) :
    (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
      ‖shortCharacterSum χ Y x ((q : ℝ) * Q / 2)‖ ^ 2) ≤
    (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
      ‖untruncatedShortSum χ x ((q : ℝ) * Q / 2)‖ ^ 2) +
        2 * ((q : ℝ) * Q) ^ 3 * Real.log N ^ (2 : ℕ) := by
  sorry

/-- The assembly combines the dyadic interior estimate with the endpoint strip. -/
theorem dyadic_input_F9496 : DyadicCharacterReduction := by
  unfold DyadicCharacterReduction
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨192 / Real.log 2 + 2, by positivity, ?_⟩
  intro N Y Q hN hYN hQ q hq hqQ χ V hV hbound
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : 0 < (q : ℝ) * Q := mul_pos (by linarith) (by linarith)
  have hlogN : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by positivity)).mpr hN
  have hmain := dyadic_interior_F9496 N Y Q hN hYN hQ q hq hqQ χ V hV hbound
  have hedge := edge_comparison_F9496 N Y Q hN hYN hQ q hq hqQ χ
  have hfac : 0 ≤ 1 / ((q : ℝ) * Q) ^ 2 := by positivity
  have hmain' := mul_le_mul_of_nonneg_left hmain hfac
  have hC : 192 / Real.log 2 ≤ 192 / Real.log 2 + 2 := by linarith
  have htwoC : 2 ≤ 192 / Real.log 2 + 2 := by positivity
  calc
    _ ≤ (1 / ((q : ℝ) * Q) ^ 2) *
        ((∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
          ‖untruncatedShortSum χ x ((q : ℝ) * Q / 2)‖ ^ 2) +
          2 * ((q : ℝ) * Q) ^ 3 * Real.log N ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hedge hfac
    _ = (1 / ((q : ℝ) * Q) ^ 2) *
        (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
          ‖untruncatedShortSum χ x ((q : ℝ) * Q / 2)‖ ^ 2) +
          2 * ((q : ℝ) * Q) * Real.log N ^ (2 : ℕ) := by
      field_simp [hh.ne']
      ring
    _ ≤ (1 / ((q : ℝ) * Q) ^ 2) * ((192 / Real.log 2) * Real.log N * V) +
          2 * ((q : ℝ) * Q) * Real.log N ^ (2 : ℕ) := add_le_add hmain' le_rfl
    _ = (192 / Real.log 2) * (Real.log N / ((q : ℝ) * Q) ^ 2 * V) +
          2 * (((q : ℝ) * Q) * Real.log N ^ (2 : ℕ)) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right hC (by positivity))
      (mul_le_mul_of_nonneg_right htwoC (by positivity))

#print axioms short_eq_untruncated_F9496
#print axioms relative_block_F9496
#print axioms dyadic_interior_F9496
#print axioms edge_comparison_F9496
#print axioms dyadic_input_F9496

end
end LeanLab.Languasco2004.Decomp489f
