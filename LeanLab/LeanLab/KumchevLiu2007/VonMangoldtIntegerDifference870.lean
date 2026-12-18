import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic

/-!
Davenport, Multiplicative Number Theory, chapter 19, pages 115 to 118.
Subtract the two half-weighted formulas and account for the endpoints.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset
open scoped Classical

/-- Use the half-weighted integer formula in
`PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled`. -/
theorem vonMangoldt_primitive_integer_difference
    (hHalf :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        ∀ n : ℕ, 2 ≤ n →
        ‖((∑ m ∈ Finset.range n,
            (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
            (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
          (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
          D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
            Real.log q + Real.log n)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ m n : ℕ, 2 ≤ m → m ≤ n →
        ‖(∑ k ∈ Ioc m n, (ArithmeticFunction.vonMangoldt k : ℂ) * χ k) +
          ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
            (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              ((n : ℂ) ^ ρ - (m : ℂ) ^ ρ) / ρ‖ ≤
          D * (((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n) +
            ((m : ℝ) / T * Real.log ((q : ℝ) * m * T) ^ 2 + Real.log q + Real.log m)) +
            (Real.log n + Real.log m) / 2 := by
  obtain ⟨D, hD, hF⟩ := hHalf
  refine ⟨D, hD, ?_⟩
  intro q _ χ hprim hχ T hT Z hZ m n hm hmn
  let a (k : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt k : ℂ) * χ k
  let P (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), a j
  let H (k : ℕ) : ℂ := (∑ j ∈ range k, a j) + (1 / 2 : ℂ) * a k
  let W (k : ℕ) : ℂ := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
    (analyticOrderNatAt χ.LFunction ρ : ℂ) * (k : ℂ) ^ ρ / ρ
  let B : ℂ := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
    (analyticOrderNatAt χ.LFunction ρ : ℂ) / ρ
  let E (k : ℕ) : ℝ :=
    (k : ℝ) / T * Real.log ((q : ℝ) * k * T) ^ 2 + Real.log q + Real.log k
  have hF' (k : ℕ) (hk : 2 ≤ k) : ‖H k + W k - B‖ ≤ D * E k := by
    simpa only [H, W, B, E, a, mul_assoc] using hF q χ hprim hχ T hT Z hZ k hk
  have ha (k : ℕ) : ‖a k‖ ≤ Real.log k := by
    unfold a
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans
      (by simpa only [mul_one] using (ArithmeticFunction.vonMangoldt_le_log (n := k)))
  have hp (k : ℕ) : P k = H k + (1 / 2 : ℂ) * a k := by
    simp only [P, H, sum_range_succ]
    ring
  have hpDiff : (∑ k ∈ Ioc m n, a k) = P n - P m := by
    have hI : Ioc m n = Ico (m + 1) (n + 1) := by
      ext k
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hI, sum_Ico_eq_sub a (by omega : m + 1 ≤ n + 1)]
  have hW : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
        (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((n : ℂ) ^ ρ - (m : ℂ) ^ ρ) / ρ) =
      W n - W m := by
    simp only [W, mul_sub, sub_div, sum_sub_distrib]
  change ‖(∑ k ∈ Ioc m n, a k) + _‖ ≤ D * (E n + E m) + _
  rw [hpDiff, hW, hp n, hp m]
  rw [show (H n + (1 / 2 : ℂ) * a n - (H m + (1 / 2 : ℂ) * a m)) + (W n - W m) =
    ((H n + W n - B) - (H m + W m - B)) + (1 / 2 : ℂ) * (a n - a m) by ring]
  have hhalf : ‖(1 / 2 : ℂ) * (a n - a m)‖ ≤ (Real.log n + Real.log m) / 2 := by
    calc
      _ = (1 / 2 : ℝ) * ‖a n - a m‖ := by rw [norm_mul, norm_div]; norm_num
      _ ≤ (1 / 2 : ℝ) * (Real.log n + Real.log m) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (ha n) (ha m))) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (‖H n + W n - B‖ + ‖H m + W m - B‖) + ‖(1 / 2 : ℂ) * (a n - a m)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ D * E n + D * E m + (Real.log n + Real.log m) / 2 :=
      add_le_add (add_le_add (hF' n (hm.trans hmn)) (hF' m hm)) hhalf
    _ = _ := by simp only [mul_add]

end LeanLab.KumchevLiu2007.BlockSplit628
