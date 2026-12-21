import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace LeanLab.Cai2002

lemma ricci_tail_j2_piece_high_upper_cut_iff
    (θ ε x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    (x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
      x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
      x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)) ↔
      x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) := by
  constructor
  · exact fun h => h.2.1
  · intro h
    exact ⟨lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) h, h,
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) h⟩

lemma ricci_tail_j2_piece_high_upper_l_bound
    (θ ε x Z H : ℝ) (l n : ℕ) (hx : 1 ≤ x) (hθ : θ ≤ 1)
    (hZ : Z ≤ x) (hH : H ≤ x ^ θ) (hl : 1 ≤ l)
    (hprod : ((l * n : ℕ) : ℝ) ≤ Z + H)
    (hn : x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ)) :
    (l : ℝ) < 2 * x / x ^ ((5 - 5 * θ) / 2 + 3 * ε) := by
  have hlpos : (0 : ℝ) < l :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hl)
  have hH' : H ≤ x := by
    exact hH.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx hθ)
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).2
  calc
    (l : ℝ) * x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (l : ℝ) * n :=
      mul_lt_mul_of_pos_left hn hlpos
    _ = ((l * n : ℕ) : ℝ) := (Nat.cast_mul l n).symm
    _ ≤ Z + H := hprod
    _ ≤ 2 * x := by linarith

#print axioms ricci_tail_j2_piece_high_upper_cut_iff
#print axioms ricci_tail_j2_piece_high_upper_l_bound

end LeanLab.Cai2002
