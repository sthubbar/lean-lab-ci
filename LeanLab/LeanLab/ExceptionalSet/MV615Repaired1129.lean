import LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

/-!
# P0015 displays (6.13) and (6.14): the repaired form of `mv_615_absorbed`, PROVED

Burst fable-20261129, Claude cloud session S8, branch claude/ExceptionalSet-audit1129_mv.
Statement audit of the Montgomery and Vaughan route below Lemma 2 and Lemma 3 of P0082,
Brudern and Perelli 1998. AI wrote the Lean code. Binary Goldbach is OPEN.

The audit found that the leaf `Lemma3MV617Integral.mv_615_absorbed` is not a display of P0015 or
of P0082: its right side has no term `X^{1+δ} P⁻¹`, which is the bound that P0015 page 363 prints
for both (6.13) and (6.14). That leaf stays a QUESTION; it is neither proved nor refuted here.

This file states and proves the faithful version: the same left side, bounded by
`C X^{1+θ/6} / X^θ`, which is MV's `X^{1+δ} P⁻¹` with `P = X^θ` and `δ = θ/6`. No exceptional
character and no zero hypothesis is needed, as in print. It is the sum of the two proved lab
theorems `Lemma2MVSplit.mv_truncation_613` and `Lemma2MVSplit.mv_tail_614`.

No sorry, no new definition.
-/

namespace LeanLab.ExceptionalSet.MV615Repaired1129

open Real Finset
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (mainWeight mv_truncation_613 mv_tail_614)

/-- P0015 page 363, displays (6.13) and (6.14) together, in the shape of the left side of
`Lemma3MV617Integral.mv_615_absorbed`:
`Q Σ_{q≤P} μ(q)² φ(q)⁻² |c_q(n)| q + n Σ_{q>P} μ(q)² φ(q)⁻² |c_q(n)| ≪ X^{1+δ} P⁻¹`
with `Q = X/P`, `P = X^θ`, `δ = θ/6`, for `1 ≤ n ≤ X` and `P ≥ P₀(θ)`. PROVED from
`mv_truncation_613` and `mv_tail_614`. This is the REPAIRED-FAITHFUL replacement of the
DOUBTFUL leaf `mv_615_absorbed`: same left side, the printed right side. -/
theorem mv_615_repaired : ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        (X / X ^ θ) * ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, ‖mainWeight q n‖ * q +
            (n : ℝ) * ∑' q : ℕ, (if X ^ θ < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
          C * (X ^ (1 + θ / 6) / X ^ θ) := by
  obtain ⟨C3, hC3, h3⟩ := mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := mv_tail_614
  refine ⟨C3 + C4, by positivity, fun θ hθ hθ1 => ?_⟩
  obtain ⟨X3, hX3⟩ := h3 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X4, hX4⟩ := h4 (θ / 6) (by positivity) (by linarith)
  have h6θ : 6 * (θ / 6) = θ := by ring
  simp only [h6θ] at hX3 hX4
  refine ⟨(max (max X3 X4) 1) ^ θ, fun X hX hPX n hn hnX => ?_⟩
  have hm0 : (0 : ℝ) ≤ max (max X3 X4) 1 := le_trans zero_le_one (le_max_right _ _)
  have hmX : max (max X3 X4) 1 ≤ X := (Real.rpow_le_rpow_iff hm0 hX.le hθ).mp hPX
  have hX3' : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmX
  have hX4' : X4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmX
  have ha := hX3 X hX3' n hn hnX
  have hb := hX4 X hX4' n hn hnX
  calc _ ≤ C3 * (X ^ (1 + θ / 6) / X ^ θ) + C4 * (X ^ (1 + θ / 6) / X ^ θ) := add_le_add ha hb
    _ = _ := by ring

/-- The same bound with the printed quantifier order of `mv_615_absorbed` and with its three
right side terms kept as an arbitrary nonnegative quantity `E`: whatever the exceptional error
envelope is, adding the printed `C X^{1+θ/6} / X^θ` to it makes the absorption step true. P0015
display (6.1̃7) page 365 has exactly this extra term, `O(X^{1+δ} P⁻¹ (n, r̃))`. PROVED. -/
theorem mv_615_repaired_add : ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → ∀ E : ℝ, 0 ≤ E →
        (X / X ^ θ) * ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, ‖mainWeight q n‖ * q +
            (n : ℝ) * ∑' q : ℕ, (if X ^ θ < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
          E + C * (X ^ (1 + θ / 6) / X ^ θ) := by
  obtain ⟨C, hC, h⟩ := mv_615_repaired
  refine ⟨C, hC, fun θ hθ hθ1 => ?_⟩
  obtain ⟨P₀, hP⟩ := h θ hθ hθ1
  exact ⟨P₀, fun X hX hPX n hn hnX E hE => by linarith [hP X hX hPX n hn hnX]⟩

end LeanLab.ExceptionalSet.MV615Repaired1129

#print axioms LeanLab.ExceptionalSet.MV615Repaired1129.mv_615_repaired
#print axioms LeanLab.ExceptionalSet.MV615Repaired1129.mv_615_repaired_add
