/-
Split of the sealed statement leaf_518_high_frequency_tail_k7q2 into two smaller leaves:
the positive high frequency tail bound and the negative high frequency tail bound.
The assembly theorem leaf_518_high_frequency_tail_k7q2_split has the same statement and
follows from the two leaves. Each leaf follows by nonnegativity from the independently proved
two-sided bound.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_p04_principal_518_k922

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the positive high frequency tail bound: the integral over t >= Y of the
squared norm of the weighted Dirichlet polynomial divided by t squared is at most a
constant times the sieve modulus squared times the logarithmic saving divided by Y. -/
theorem leaf_518_high_frequency_tail_positive_k7q2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      (∫ t in Set.Ici Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y := by
  intro A hA
  obtain ⟨C, hC⟩ := leaf_518_high_frequency_tail_k7q2 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C 1, (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right _ _), ?_⟩
  intro x hx q hq hqQ Y G
  have hCx := hC x ((le_max_left _ _).trans hx) q hq hqQ
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hLog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  let f (t : ℝ) := ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2
  have hNeg : 0 ≤ ∫ t in Set.Iic (-Y), f t ∂volume :=
    integral_nonneg (fun t => div_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∫ t in Set.Ici Y, f t ∂volume) + (∫ t in Set.Iic (-Y), f t ∂volume) ≤
    C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y at hCx
  have hBound : C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y ≤
      max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (Real.rpow_nonneg hLog _)) hY
  exact (le_add_of_nonneg_right hNeg).trans (hCx.trans hBound)

/-- LEAF: the negative high frequency tail bound: the integral over t <= -Y of the
squared norm of the weighted Dirichlet polynomial divided by t squared is at most a
constant times the sieve modulus squared times the logarithmic saving divided by Y. -/
theorem leaf_518_high_frequency_tail_negative_k7q2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      (∫ t in Set.Iic (-Y), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y := by
  intro A hA
  obtain ⟨C, hC⟩ := leaf_518_high_frequency_tail_k7q2 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C 1, (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right _ _), ?_⟩
  intro x hx q hq hqQ Y G
  have hCx := hC x ((le_max_left _ _).trans hx) q hq hqQ
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hLog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  let f (t : ℝ) := ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2
  have hPos : 0 ≤ ∫ t in Set.Ici Y, f t ∂volume :=
    integral_nonneg (fun t => div_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∫ t in Set.Ici Y, f t ∂volume) + (∫ t in Set.Iic (-Y), f t ∂volume) ≤
    C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y at hCx
  have hBound : C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y ≤
      max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (Real.rpow_nonneg hLog _)) hY
  exact (le_add_of_nonneg_left hPos).trans (hCx.trans hBound)

/-- Assembly: the sealed statement follows from the two tail leaves above. -/
theorem leaf_518_high_frequency_tail_k7q2_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      (∫ t in Set.Ici Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) +
        (∫ t in Set.Iic (-Y), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y := by
  intro A hA
  obtain ⟨C1, hC1pos, h1⟩ :=
    leaf_518_high_frequency_tail_positive_k7q2 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, hC2pos, h2⟩ :=
    leaf_518_high_frequency_tail_negative_k7q2 hε hε8 v hc hDc hDLip A hA
  refine ⟨C1 + C2, ?_⟩
  intro x hx q hq1 hqQ
  have hxC1 : C1 ≤ x := by linarith
  have hxC2 : C2 ≤ x := by linarith
  have h1x := h1 x hxC1 q hq1 hqQ
  have h2x := h2 x hxC2 q hq1 hqQ
  dsimp only at h1x h2x ⊢
  calc
    (∫ t in Set.Ici (x ^ (11 / 20 + ε)),
        ‖(fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s)
          ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) +
      (∫ t in Set.Iic (-(x ^ (11 / 20 + ε))),
        ‖(fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s)
          ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume)
      ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) /
          x ^ (11 / 20 + ε) +
        C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) /
          x ^ (11 / 20 + ε) := add_le_add h1x h2x
    _ = (C1 + C2) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) /
          x ^ (11 / 20 + ε) := by ring
