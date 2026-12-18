/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130. SPLIT of
`F2085.rough_a23_hyp_F2085`, DecompF2085.lean, ROUTE BURST S98 burst-20261122.

The target is hypothesis A2.3 of page 7 for the rough weight at the cutoff
z0 = Y^(1/4) P^(-2), P = (log X)^B, in the range Y^(2/3 + eta) at most H at most
Y over (log X)^A, with Y = windowY X eps. The proof of page 15 after display 52
is followed, with the intermediate cutoff z1 = Y^(1/6 + eta/2) chosen from eta,
so that z1 Y^(1/2) = Y^(2/3 + eta/2) is below H by the power Y^(eta/2), which is
the room Lemma 3.4 of page 11 needs for its factor L^(-2B).

* `leaf_first_sum_F2085`, Lemma 3.4 with x = Y, y = H, (m, k) = (1, m) and a
  sieve cutoff z at most z1. LEAF, HARD.
* `leaf_second_sum_F2085`, Lemma 3.4 with x = Y, y = H, (m, k) = (p, m / p),
  z = z1, summed over the primes p from z1 to z0. LEAF, HARD.
* `display52_identity_eta`, the Buchstab identity of display 52 with the cutoff
  z1 = Y^(1/6 + kappa/2) for any kappa at least 0. Proved, from
  `Eq33RouteD.buchstab_core`.
* `logPower_le_H_F2085`, Q = H / P is at least one in this range. Proved.
* Dirichlet's result `Eq33RouteD.minor_arc_dirichlet` and the difference
  bound `Eq33RouteD.short_sum_sub_mean_square_le` are reused.

The assembly `rough_a23_hyp_F2085_split` has no sorry of its own.
Because H is at most Y here, the QUESTION of Eq33RouteD about H above Y does
not arise in these two leaves.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.DecompF2085
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52, the Buchstab identity on the window I2, with the
intermediate cutoff z1 = Y^(1/6 + kappa/2) for any kappa at least 0. Same proof
as `Eq33RouteD.display52_identity`, which is the case kappa = eps. -/
theorem display52_identity_eta (B ε κ : ℝ) (hB : 0 < B) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      windowY X ε ^ (1 / 6 + κ / 2) ≤
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
      ∀ m ∈ squareWindow (windowY X ε),
        roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m =
          roughWeight (windowY X ε ^ (1 / 6 + κ / 2)) m -
            ∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + κ / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m),
              roughWeight (windowY X ε ^ (1 / 6 + κ / 2)) (m / p) := by
  refine ⟨max 2 (Real.exp (2 ^ (1 / B))), le_max_left _ _, ?_⟩
  intro X hX hz m hm
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp (2 ^ (1 / B)) ≤ X := (le_max_right _ _).trans hX
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hY0 : 0 < windowY X ε := by linarith
  have hlog : (2 : ℝ) ^ (1 / B) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hXe
  have hP : 2 ≤ Real.log X ^ B := by
    have h := Real.rpow_le_rpow (by positivity) hlog hB.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hB.ne', Real.rpow_one] at h
  have hmw := (Finset.mem_filter.mp hm).2
  have hsq0 : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY0
  apply Eq33RouteD.buchstab_core _ _ m (Real.rpow_nonneg hY0.le _) hz
  · have hpow : (windowY X ε ^ (1 / 6 + κ / 2)) ^ 3 =
        windowY X ε ^ ((1 / 6 + κ / 2) * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    have hs : Real.sqrt (windowY X ε) ≤ windowY X ε ^ ((1 / 6 + κ / 2) * 3) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    linarith [hmw.2]
  · have h4 : 4 ≤ (Real.log X ^ B) ^ 2 := by nlinarith
    have hw : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 / 4 := by
      rw [zpow_neg, zpow_ofNat, one_div]
      exact inv_anti₀ (by norm_num) h4
    have hw0 : 0 < (Real.log X ^ B) ^ (-2 : ℤ) := zpow_pos (by linarith) _
    have hYq : (windowY X ε ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (windowY X ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rw [mul_pow, hYq]
    have hw2 : ((Real.log X ^ B) ^ (-2 : ℤ)) ^ 2 ≤ 1 / 2 := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hw2 hsq0.le
    linarith [hmw.1]
  · have hpos : (0 : ℝ) < m := lt_of_lt_of_le (half_pos hsq0) hmw.1
    exact_mod_cast hpos

/-- P0088 page 4 display 14 in the range of hypothesis A2.3: Q = H P^(-1) is at
least one, since Y^(2/3 + eta) is at least X^(7/18 + eps/3). -/
theorem logPower_le_H_F2085 (B ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → windowY X ε ^ (2 / 3 + η) ≤ H →
      Real.log X ^ B ≤ H := by
  obtain ⟨X0, hX0, k⟩ := Eq33RouteD.logPower_le_H B (ε / 3) (by positivity)
  refine ⟨X0, hX0, fun X H hX hH => k X H hX ?_⟩
  have hX1 : 1 ≤ X := by linarith
  refine le_trans ?_ hH
  unfold windowY
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)

end LeanLab.KumchevLiu2007.F2085
