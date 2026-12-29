import LeanLab.LPZ2007.GrahamDiagonal942
import LeanLab.LPZ2007.GrahamFinite942

/-!
The coprime logarithmic diagonal in Graham's small-product formula.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped ArithmeticFunction.Moebius

/-- The logarithmic reciprocal Möbius sum over indices coprime to r.
This is the inner sum in Graham page 89 before display 17. -/
noncomputable def grahamCoprimeLogSum (r : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ (Ioc 0 ⌊z⌋₊).filter (·.Coprime r), (μ d : ℝ) / d * Real.log (z / d)

/-- The reciprocal sum over multiples of a positive common divisor
reduces to Graham's coprime reciprocal logarithmic sum at the scaled
cutoff. Graham page 89 before display 17. -/
theorem graham_log_multiples {r : ℕ} (hr : 0 < r) (z : ℝ) :
    (∑ d ∈ (Ioc 0 ⌊z⌋₊).filter (r ∣ ·), (μ d : ℝ) * Real.log (z / d) / d) =
      ((μ r : ℝ) / r) * grahamCoprimeLogSum r (z / r) := by
  classical
  rw [grahamCoprimeLogSum, Nat.floor_div_natCast, mul_sum, sum_filter (s := Ioc 0 (⌊z⌋₊ / r))]
  symm
  refine sum_bij (fun d _ ↦ r * d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd₀, hdz⟩ := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr hd₀,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hdz⟩,
      dvd_mul_right _ _⟩
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hr h
  · intro d hd
    obtain ⟨hdI, hdiv⟩ := mem_filter.mp hd
    obtain ⟨q, hq⟩ := hdiv
    have hq₀ := Nat.pos_of_mul_pos_left (hq ▸ (mem_Ioc.mp hdI).1)
    exact ⟨q, mem_Ioc.mpr ⟨hq₀, (Nat.le_div_iff_mul_le hr).mpr
      (by simpa [Nat.mul_comm, ← hq] using (mem_Ioc.mp hdI).2)⟩, hq.symm⟩
  · intro d _
    by_cases h : d.Coprime r
    · rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,
        Int.cast_mul, Nat.cast_mul, div_div]
      ring
    · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun hs ↦ h (Nat.coprime_of_squarefree_mul hs).symm), Int.cast_zero, zero_mul, zero_div]

/-- The least common multiple main term is exactly the totient-weighted
sum of the two coprime logarithmic Möbius sums. This is Graham page 89,
the last equality before display 17. -/
theorem graham_log_bilinear_coprime_diagonal (z₁ z₂ : ℝ) (h : z₁ ≤ z₂) :
    (∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
      ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) / (d.lcm e : ℝ)) =
      ∑ r ∈ (Ioc 0 ⌊z₁⌋₊).filter Squarefree, ((r.totient : ℝ) / (r : ℝ) ^ 2) *
        grahamCoprimeLogSum r (z₁ / r) * grahamCoprimeLogSum r (z₂ / r) := by
  classical
  rw [graham_bilinear_totient, min_eq_left (Nat.floor_mono h), sum_filter]
  apply sum_congr rfl
  intro r hr
  have hr₀ := (mem_Ioc.mp hr).1
  rw [graham_log_multiples hr₀, graham_log_multiples hr₀]
  by_cases hs : Squarefree r
  · rw [ite_eq_left hs]
    have hμ : (μ r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    calc
      _ = ((r.totient : ℝ) / (r : ℝ) ^ 2) * (μ r : ℝ) ^ 2 *
          grahamCoprimeLogSum r (z₁ / r) * grahamCoprimeLogSum r (z₂ / r) := by ring
      _ = _ := by rw [hμ, mul_one]
  · simp [hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

/-- CONDITIONAL on the uniform logarithmic diagonal error in Graham
page 89 display 17. The small-product correlation over integers from
two then has an error constant larger by two, using display 16. -/
theorem graham_small_product_from_coprime_diagonal (m : ℕ) {z₁ z₂ C : ℝ}
    (h₁ : 1 ≤ z₁) (h₁₂ : z₁ ≤ z₂) (hm : z₁ * z₂ ≤ (m : ℝ))
    (hdiag : |(∑ r ∈ (Ioc 0 ⌊z₁⌋₊).filter Squarefree, ((r.totient : ℝ) / (r : ℝ) ^ 2) *
        grahamCoprimeLogSum r (z₁ / r) * grahamCoprimeLogSum r (z₂ / r)) -
      Real.log z₁| ≤ C) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁),
        (μ d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂),
        (μ e : ℝ) * Real.log (z₂ / e))) - (m : ℝ) * Real.log z₁| ≤ (C + 2) * (m : ℝ) := by
  let G := ∑ n ∈ Icc 2 m,
    (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁), (μ d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂), (μ e : ℝ) * Real.log (z₂ / e))
  let S := ∑ r ∈ (Ioc 0 ⌊z₁⌋₊).filter Squarefree, ((r.totient : ℝ) / (r : ℝ) ^ 2) *
    grahamCoprimeLogSum r (z₁ / r) * grahamCoprimeLogSum r (z₂ / r)
  let T := ∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
    ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) * ((m : ℝ) / d.lcm e)
  have hT : T = (m : ℝ) * S := by
    dsimp only [T, S]
    rw [← graham_log_bilinear_coprime_diagonal z₁ z₂ h₁₂]
    simp_rw [mul_sum]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ by ring
  have hround := graham_small_product_rounding_from_two m h₁ (h₁.trans h₁₂) hm
  change |G - T| ≤ 2 * (m : ℝ) at hround
  rw [hT] at hround
  change |G - (m : ℝ) * Real.log z₁| ≤ _
  calc
    _ ≤ |G - (m : ℝ) * S| + |(m : ℝ) * S - (m : ℝ) * Real.log z₁| := abs_sub_le _ _ _
    _ ≤ 2 * (m : ℝ) + (m : ℝ) * C := by
      apply add_le_add hround
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg m)
    _ = _ := by ring

end LeanLab.LPZ2007.SplitDensity837
