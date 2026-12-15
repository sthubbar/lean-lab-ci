/-
Davenport second edition pages 115 to 118, chapter 19.
Pintz 2018 pages 14 and 23, displays 4.16 and 8.6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.PrimeWindow839
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LeanLab.LPZ2007

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- Subtracting explicit formulas at two endpoints cancels
all low reciprocal corrections. The prime window then has a uniform
square-root-scale remainder for primitive nonprincipal characters.
Conditional on the full integer formula in Davenport chapter 19. -/
theorem eq25_nonprincipal_prime_explicit_window839
    (hDavenport : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖(∑ m ∈ range (n + 1), (Λ m : ℂ) * χ (m : ZMod q)) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (analyticOrderNatAt χ.LFunction ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * log ((q : ℝ) * n * T) ^ 2 + log q + log n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      4 ≤ X → q ≤ X → χ.IsPrimitive → χ ≠ 1 → ∀ (a b : ℕ),
      2 ≤ a → a ≤ b → b ≤ X → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ √(X : ℝ)) →
      ‖(∑ m ∈ Ioc a b, if m.Prime then (Λ m : ℂ) * χ (m : ZMod q) else 0) +
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < √(X : ℝ)),
          ((analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
        C * √(X : ℝ) * log X ^ 2 := by
  classical
  obtain ⟨D, hD, hDav⟩ := hDavenport
  refine ⟨26 * D + 4, by positivity, ?_⟩
  intro X q _ χ hX hq hprim hχ a b ha hab hb Z hZ
  let T := √(X : ℝ)
  let L := log (X : ℝ)
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hT : 2 ≤ T := by
    have h : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h]
    exact sqrt_le_sqrt hX4
  have hTpos : 0 < T := by linarith
  have hTX : T ≤ X := sqrt_le_self_iff.mpr (Or.inr hX1)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqX : (q : ℝ) ≤ X := by exact_mod_cast hq
  have hL : (1 / 2 : ℝ) ≤ L := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)
    change (1 / 2 : ℝ) ≤ log X
    linarith [log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hLsq : L ≤ T * L ^ 2 := by
    nlinarith only [mul_nonneg hL0 (show 0 ≤ 2 * L - 1 by linarith),
      mul_nonneg (show 0 ≤ T - 2 by linarith) (sq_nonneg L)]
  let f (m : ℕ) := (Λ m : ℂ) * χ (m : ZMod q)
  let U (n : ℕ) := ∑ m ∈ range (n + 1), f m
  let V (n : ℕ) := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
    (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ
  let W := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1), (analyticOrderNatAt χ.LFunction ρ : ℂ) / ρ
  have hpoint (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X) : ‖U n + V n - W‖ ≤ (13 * D) * T * L ^ 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
    have hterm : 1 ≤ (q : ℝ) * n * T := by
      calc
        1 ≤ (1 : ℝ) * 2 * 2 := by norm_num
        _ ≤ _ := by gcongr
    have hlog0 : 0 ≤ log ((q : ℝ) * n * T) := log_nonneg hterm
    have hlog3 : log ((q : ℝ) * n * T) ≤ 3 * L := by
      have hmul : (q : ℝ) * n * T ≤ (X : ℝ) ^ 3 := by
        rw [pow_succ, pow_two]
        gcongr
      have hh := log_le_log (by positivity : 0 < (q : ℝ) * n * T) hmul
      rw [log_pow] at hh
      simpa [L] using hh
    have hdiv : (n : ℝ) / T ≤ T := by
      rw [div_le_iff₀ hTpos, ← sq, sq_sqrt hX0.le]
      exact hnX'
    have hmain : (n : ℝ) / T * log ((q : ℝ) * n * T) ^ 2 ≤ 9 * T * L ^ 2 := by
      calc
        _ ≤ T * (3 * L) ^ 2 := mul_le_mul hdiv (pow_le_pow_left₀ hlog0 hlog3 2) (by positivity) hTpos.le
        _ = _ := by ring
    have hlogq := log_le_log (show (0 : ℝ) < q by positivity) hqX
    have hlogn := log_le_log (show (0 : ℝ) < n by positivity) hnX'
    have hrest : log (q : ℝ) + log (n : ℝ) ≤ 4 * T * L ^ 2 := by
      change log (q : ℝ) ≤ L at hlogq
      change log (n : ℝ) ≤ L at hlogn
      linarith only [hlogq, hlogn, hLsq, show 0 ≤ T * L ^ 2 by positivity]
    have hh := hDav q χ hprim hχ T hT Z hZ n hn
    change ‖U n + V n - W‖ ≤ _ at hh
    calc
      _ ≤ D * ((n : ℝ) / T * log ((q : ℝ) * n * T) ^ 2 + log q + log n) := hh
      _ ≤ D * (9 * T * L ^ 2 + 4 * T * L ^ 2) := by
        rw [add_assoc]
        exact mul_le_mul_of_nonneg_left (add_le_add hmain hrest) hD
      _ = _ := by ring
  have hzero : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
      (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) = V b - V a := by
    simp_rw [V, ← sum_sub_distrib, mul_sub, sub_div]
  have hsum : ∑ m ∈ Ioc a b, f m = (∑ m ∈ range (b + 1), f m) - ∑ m ∈ range (a + 1), f m := by
    rw [show Ioc a b = Ico (a + 1) (b + 1) by ext m; simp]
    exact sum_Ico_eq_sub f (Nat.succ_le_succ hab)
  have hsplit : (∑ m ∈ Ioc a b, f m) + (V b - V a) =
      (U b + V b - W) - (U a + V a - W) := by
    rw [hsum]
    dsimp [U]
    ring
  have hu : ‖(U b + V b - W) - (U a + V a - W)‖ ≤ (26 * D) * T * L ^ 2 := by
    exact (norm_sub_le _ _).trans ((add_le_add (hpoint b (ha.trans hab) hb)
      (hpoint a ha (hab.trans hb))).trans_eq (by ring))
  let prime := ∑ m ∈ Ioc a b, if m.Prime then f m else 0
  have hpw : ‖(∑ m ∈ Ioc a b, f m) - prime‖ ≤ 2 * T * L := by
    apply eq25_prime_power_window839 χ (by omega)
    intro m hm
    obtain ⟨hma, hmb⟩ := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨by omega, hmb.trans hb⟩
  change ‖prime + _‖ ≤ _
  rw [hzero, show prime + (V b - V a) =
    (∑ m ∈ Ioc a b, f m) + (V b - V a) - ((∑ m ∈ Ioc a b, f m) - prime) by ring, hsplit]
  calc
    _ ≤ (26 * D) * T * L ^ 2 + 2 * T * L :=
      (norm_sub_le _ _).trans (add_le_add hu hpw)
    _ ≤ _ := by
      change _ ≤ (26 * D + 4) * T * L ^ 2
      nlinarith only [mul_nonneg (show 0 ≤ 2 * L - 1 by linarith)
        (show 0 ≤ 2 * T * L by positivity)]

end LeanLab.LPZ2007
