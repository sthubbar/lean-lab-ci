/-
P0069 page 43 display 5.1. Share continuity of the weighted integrand with the dyadic bounds.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Thm4Statement

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The integrand of 5.1 is continuous in t, for any real coefficients on J and `k > 0`. PROVED. -/
theorem l34s_cont (ε x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {k : ℝ}
    (hk : 0 < k) :
    Continuous (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  refine Continuous.div ?_ ((continuous_const.pow 2).add (continuous_id.pow 2))
    (fun t => (add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)).ne')
  refine (Continuous.norm ?_).pow 2
  refine continuous_finsetSum _ (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by
    have h := (Finset.mem_Ioc.mp hm).1
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast this.ne'
  refine continuous_const.div ?_ (fun t h => hm0 ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  exact Continuous.const_cpow
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hm0)

end LeanLab.BHP1997.DecompC165d
