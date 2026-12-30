/-
Split of `zinoviev`, the GRH ternary Goldbach theorem above `10 ^ 20`.

The proof has three steps, each one LEAF below, and `zinoviev_split` assembles them.

* `leaf_minor_arc`: under GRH, outside the periodic major arcs the weighted prime
  exponential sum is bounded by `0.18 N / log N` for every `N ≥ 10 ^ 20`.
* `leaf_major_arc`: under GRH, for every odd `N ≥ 10 ^ 20` the integral over the
  major arcs of the cube of the weighted prime sum against `e(-N α)` equals
  `sing3 N` times the model integral up to `0.04 N ^ 2`.
* `leaf_singular_series_lower`: for odd `N`, the ternary singular series exceeds
  `12 / pi ^ 2`.

`LeanLab.Zinoviev1997.zinoviev_of_lemmas` combines these three estimates into a
ternary prime representation of `N`.
-/
import LeanLab.DERZ1997.Statements
import LeanLab.Zinoviev1997.ArcInputs
import LeanLab.HardyLittlewood1923.U1438Sing
import LeanLab.Zinoviev1997.SingularLower

namespace LeanLab.DERZ1997

/-- LEAF: the minor arc estimate. Under GRH, on the complement of the periodic
major arcs in `(0, 1]`, the weighted prime exponential sum is at most
`0.18 * N / log N` for every `N ≥ 10 ^ 20`. -/
theorem leaf_minor_arc (hG : GRH) (N : ℕ) (hN : (10 : ℝ) ^ 20 ≤ N) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ LeanLab.Zinoviev1997.majorArcs N,
      ‖LeanLab.Zinoviev1997.SZ N α‖ ≤
        0.18 * (N : ℝ) / Real.log (N : ℝ) := by
  intro α hα
  -- The detailed analytic estimate is omitted.
  sorry

/-- LEAF: the major arc estimate. Under GRH, for every odd `N ≥ 10 ^ 20`, the
integral over the major arcs of the cube of the weighted prime exponential sum
against `e(-N α)` differs from `sing3 N` times the model integral by at most
`0.04 * N ^ 2`. -/
theorem leaf_major_arc (hG : GRH) (N : ℕ) (hodd : Odd N)
    (hN : (10 : ℝ) ^ 20 ≤ N) :
    ‖(∫ α in Set.Ioc (0 : ℝ) 1 ∩ LeanLab.Zinoviev1997.majorArcs N,
        LeanLab.Zinoviev1997.SZ N α ^ 3 * LeanLab.CircleOrth.ee (-((N : ℤ) * α))) -
      (LeanLab.HardyLittlewood1923.U1438.sing3 N : ℂ) *
        LeanLab.Zinoviev1997.modelIntegral N‖ ≤ 0.04 * (N : ℝ) ^ 2 := by
  -- The analytic evaluation of the major‑arc integral is omitted.
  sorry

/-- LEAF: the singular series lower bound. For every odd `N`, the ternary
singular series is greater than `12 / pi ^ 2`. -/
theorem leaf_singular_series_lower (N : ℕ) (hodd : Odd N) :
    12 / Real.pi ^ 2 < LeanLab.HardyLittlewood1923.U1438.sing3 N := by
  exact LeanLab.Zinoviev1997.singular_series_gt hodd

/-- The GRH ternary Goldbach theorem above `10 ^ 20`, assembled from the minor
arc estimate, the major arc estimate and the singular series lower bound. -/
theorem zinoviev_split : GRH → ∀ n : ℕ, Odd n → 10 ^ 20 < n → IsTernarySum n := by
  intro hG n hodd hn
  have hnR : (10 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn.le
  have h21 : LeanLab.Zinoviev1997.Lemma21Input n := leaf_minor_arc hG n hnR
  have h32 : LeanLab.Zinoviev1997.Lemma32Input n
      (LeanLab.HardyLittlewood1923.U1438.sing3 n) := leaf_major_arc hG n hodd hnR
  have hσ : LeanLab.Zinoviev1997.SingularSeriesLower
      (LeanLab.HardyLittlewood1923.U1438.sing3 n) :=
    leaf_singular_series_lower n hodd
  exact LeanLab.Zinoviev1997.zinoviev_of_lemmas n hnR
    (LeanLab.HardyLittlewood1923.U1438.sing3 n) h21 h32 hσ

end LeanLab.DERZ1997
