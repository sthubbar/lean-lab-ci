/-
Split of the residual major arc asymptotic of Decomp570aLeavesMajor.
The proof separates the assembled major arc approximation to the explicit
local main sum, the evaluation of the local phase integral against the
finite singular coefficient sum, the middle singular series tail up to n,
and the outer singular series tail beyond n.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajor

open Finset Real MeasureTheory

namespace LeanLab.Hathi2021.Decomp570aLeavesMajor

open Decomp319a Decomp570a

/-- LEAF: Step one of the major arc evaluation, assembly of the local main
integrals over the distinct major arcs. For parameters C above one and a
positive tolerance eta, beyond some point the one dimensional major arc
integral differs by at most a quarter of the target tolerance from the finite
sum over reduced fractions with denominator at most the arc numerator bound
arcP n of the local phase integral, each local phase integral built from the
two explicit cutoff integrals for primes and prime squares and the residual
phase. -/
theorem majorIntegral_localMain_approx_m4z8 (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖majorIntegral n₁ n m -
          (∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              (residueSum q a 1 * residueSum q a 2 ^ 2 *
                  e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
                ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
                    (1 / ((q : ℝ) * arcQ n₁ n)),
                  (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
                    (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                        (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
                    e (-(β * (m : ℝ))))‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
  sorry

/-- LEAF: Step two of the major arc evaluation, evaluation of the local phase
integral. The symmetric local integral of the two explicit phase integrals
against the residual phase is the singular integral pi m over four up to a
summable error, so the finite local main sum lies within a quarter of the
target tolerance of pi m over four times the finite singular coefficient sum
up to the arc numerator bound arcP n. -/
theorem localMain_truncatedSeries_eval_m4z8 (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖(∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              (residueSum q a 1 * residueSum q a 2 ^ 2 *
                  e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
                ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
                    (1 / ((q : ℝ) * arcQ n₁ n)),
                  (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
                    (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                        (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
                    e (-(β * (m : ℝ)))) -
          ((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
                singularCoefficient m q).re : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  sorry

/-- LEAF: Step three of the major arc evaluation, the middle singular series
tail. The difference between the finite singular coefficient sum up to n and
the finite singular coefficient sum up to the arc numerator bound arcP n,
multiplied by pi m over four and viewed as a complex number, is at most a
quarter of the target tolerance. -/
theorem truncatedSeries_middle_tail_m4z8 (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
                singularCoefficient m q).re : ℝ) : ℂ) -
          ((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (n + 1),
                singularCoefficient m q).re : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  sorry

/-- LEAF: Step four of the major arc evaluation, the outer singular series
tail. The difference between the infinite singular series and the finite
singular coefficient sum up to n, multiplied by pi m over four and viewed as
a complex number, is at most a quarter of the target tolerance. -/
theorem truncatedSeries_outer_tail_m4z8 (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (n + 1),
                singularCoefficient m q).re : ℝ) : ℂ) -
          ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  sorry

/-- The residual major arc asymptotic assembled from the four leaves. -/
theorem majorIntegral_asymptotic_residual_split (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖majorIntegral n₁ n m - ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
          η * n / Real.log (Real.log n₁) := by
  obtain ⟨N₁, h₁⟩ := majorIntegral_localMain_approx_m4z8 C η hC hη
  obtain ⟨N₂, h₂⟩ := localMain_truncatedSeries_eval_m4z8 C η hC hη
  obtain ⟨N₃, h₃⟩ := truncatedSeries_middle_tail_m4z8 C η hC hη
  obtain ⟨N₄, h₄⟩ := truncatedSeries_outer_tail_m4z8 C η hC hη
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro n₁ n hN hle hratio m hlo hhi
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let L : ℂ :=
    ∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (residueSum q a 1 * residueSum q a 2 ^ 2 *
            e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
          ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
              (1 / ((q : ℝ) * arcQ n₁ n)),
            (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
              (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                  (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
              e (-(β * (m : ℝ)))
  let MQ : ℂ :=
    ((Real.pi / 4 * m *
        (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
          singularCoefficient m q).re : ℝ) : ℂ)
  let MN : ℂ :=
    ((Real.pi / 4 * m *
        (∑ q ∈ Finset.range (n + 1),
          singularCoefficient m q).re : ℝ) : ℂ)
  let MI : ℂ := ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)
  have e₁ : ‖majorIntegral n₁ n m - L‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [L] using h₁ n₁ n hN₁ hle hratio m hlo hhi
  have e₂ : ‖L - MQ‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [L, MQ] using h₂ n₁ n hN₂ hle hratio m hlo hhi
  have e₃ : ‖MQ - MN‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [MN, MQ] using h₃ n₁ n hN₃ hle hratio m hlo hhi
  have e₄ : ‖MN - MI‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [MN, MI] using h₄ n₁ n hN₄ hle hratio m hlo hhi
  have hsplit : majorIntegral n₁ n m - MI =
      (majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI) := by
    abel
  have ht : ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖ ≤
      ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
    calc ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖
        ≤ ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN)‖ + ‖MN - MI‖ :=
          norm_add_le _ _
      _ ≤ ‖(majorIntegral n₁ n m - L) + (L - MQ)‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
          gcongr
          exact norm_add_le _ _
  rw [← show MI = ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ) from rfl, hsplit]
  calc ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖
      ≤ ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := ht
    _ ≤ η / 4 * n / Real.log (Real.log n₁) + η / 4 * n / Real.log (Real.log n₁) +
          η / 4 * n / Real.log (Real.log n₁) + η / 4 * n / Real.log (Real.log n₁) := by
        linarith [e₁, e₂, e₃, e₄]
    _ = η * n / Real.log (Real.log n₁) := by ring

end LeanLab.Hathi2021.Decomp570aLeavesMajor
