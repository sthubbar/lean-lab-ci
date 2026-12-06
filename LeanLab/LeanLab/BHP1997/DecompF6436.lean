/-
Split of `leaf_far_mid` of Fable1129M1CutFar.lean, the middle shifts of the far piece of the
truncation under display 5.2 of P0069 page 43.

The multiplier `cutWeight (2Y) N m - cutWeight (T0/2) N m` is split as
`cutWeight (2Y) N m + (-(cutWeight (T0/2) N m))`, so the polynomial is a sum of two pieces and
the triangle inequality in the height costs a factor two on each piece. The two pieces are
bounded by the two LEAF estimates `leaf_far_mid_piece_main` and `leaf_far_mid_piece_zero`, and
`leaf_far_mid_triangle` is the triangle step. The assembly `leaf_far_mid_F6436` chains the
three, with the constant `2*K1 + 2*K2 + 2` and the exponent `k1 + k2`, and has no sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutFar

namespace LeanLab.BHP1997.Fable1129M1CutFar
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut Fable1129M1CutSteps
open scoped BigOperators
open MeasureTheory

/-- The two ranges `a  abs t  Y` of display 5.2 of P0069 page 43, file local notation, the
same as in Fable1129M1CutFar.lean. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

/-- LEAF: the main piece of the middle shifts of the far piece of the truncation under display
5.2 of P0069 page 43. Step of the argument: the piece of the polynomial with the multiplier
`cutWeight (2Y) (i+1/2) m`, one of the two pieces of the far multiplier. It is an estimate of
one Dirichlet polynomial over the two height ranges, strictly less than the target because it
carries only one of the two multiplier pieces. OPEN. -/
theorem leaf_far_mid_piece_main {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) +
          K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
            Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: the zero piece of the middle shifts of the far piece of the truncation under display
5.2 of P0069 page 43. Step of the argument: the piece of the polynomial with the multiplier
`cutWeight (T0/2) (i+1/2) m`, the other of the two pieces of the far multiplier. It is an
estimate of one Dirichlet polynomial over the two height ranges, strictly less than the target
because it carries only one of the two multiplier pieces. OPEN. -/
theorem leaf_far_mid_piece_zero {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2)
              ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) +
          K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
            Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: the triangle step of the middle shifts of the far piece of the truncation under
display 5.2 of P0069 page 43. Step of the argument: the far multiplier is the difference of
the two multiplier pieces, so at every height `|A - B|^2 <= 2|A|^2 + 2|B|^2` and the integral
over the two height ranges splits with the factor two on each piece. This is one inequality,
strictly less than the target, and it is pure algebra with no analytic input. OPEN. -/
theorem leaf_far_mid_triangle {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        2 * I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] +
        2 * I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2)
              ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] := by
  sorry

/-- The middle shifts of the far piece of the truncation under display 5.2 of P0069 page 43,
assembled from the two piece estimates and the triangle step. Same type as the parent LEAF
`leaf_far_mid`. No sorry, and the parent `leaf_far_mid` is not used. -/
theorem leaf_far_mid_F6436 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨K₁, k₁, hK₁, hk₁, hmain⟩ := leaf_far_mid_piece_main hε hε8
  obtain ⟨K₂, k₂, hK₂, hk₂, hzero⟩ := leaf_far_mid_piece_zero hε hε8
  refine ⟨2 * K₁ + 2 * K₂ + 2, k₁ + k₂, by positivity, by positivity, ?_⟩
  intro x hx q hq hqs c M hc i hi
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < x)]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) hx1
  have htri := leaf_far_mid_triangle hε hε8 x hx1 q hq hqs c M hc i hi
  have h1 := hmain x hx q hq hqs c M hc i hi
  have h2 := hzero x hx q hq hqs c M hc i hi
  have hT0Y := exp_cuberoot_le_Y hε (by linarith : Real.exp 8 ≤ x)
  have hlp : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have haY : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hT0Y
  have hF : (0 : ℝ) ≤ I52[rightInterval ε x,
      fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
      x ^ (11 / 20 + ε) / (q * sieveQ ε x),
      Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] :=
    add_nonneg
      (integral52_nonneg (rightInterval ε x)
        (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg haY))
      (integral52_nonneg (rightInterval ε x)
        (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) haY)
  have hMD : (0 : ℝ) ≤ M ^ 2 * (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by positivity
  have he : (0 : ℝ) ≤ Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hA1 : Real.log x ^ k₁ ≤ Real.log x ^ (k₁ + k₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hA2 : Real.log x ^ k₂ ≤ Real.log x ^ (k₁ + k₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hSA : (0 : ℝ) ≤ Real.sqrt (I52[rightInterval ε x,
      fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
      x ^ (11 / 20 + ε) / (q * sieveQ ε x),
      Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) := Real.sqrt_nonneg _
  have hA : (0 : ℝ) ≤ Real.log x ^ (k₁ + k₂) := Real.rpow_nonneg (by linarith) _
  have dA1 : (0 : ℝ) ≤ Real.log x ^ (k₁ + k₂) - Real.log x ^ k₁ := by linarith
  have dA2 : (0 : ℝ) ≤ Real.log x ^ (k₁ + k₂) - Real.log x ^ k₂ := by linarith
  have t1 : (0 : ℝ) ≤ 2 * K₁ * (Real.log x ^ (k₁ + k₂) - Real.log x ^ k₁) *
      I52[rightInterval ε x,
        fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
        x ^ (11 / 20 + ε) / (q * sieveQ ε x),
        Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] := by positivity
  have t2 : (0 : ℝ) ≤ 2 * K₂ * (Real.log x ^ (k₁ + k₂) - Real.log x ^ k₂) *
      I52[rightInterval ε x,
        fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
        x ^ (11 / 20 + ε) / (q * sieveQ ε x),
        Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] := by positivity
  have t3 : (0 : ℝ) ≤ 2 * Real.log x ^ (k₁ + k₂) *
      I52[rightInterval ε x,
        fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
        x ^ (11 / 20 + ε) / (q * sieveQ ε x),
        Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] := by positivity
  have t4 : (0 : ℝ) ≤ Real.sqrt (I52[rightInterval ε x,
      fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
      x ^ (11 / 20 + ε) / (q * sieveQ ε x),
      Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) *
      (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) :=
    mul_nonneg hSA hMD
  have t5 : (0 : ℝ) ≤ 2 * (M ^ 2 * (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
      Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by positivity
  calc I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)]
      ≤ 2 * I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] +
        2 * I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2)
              ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] := htri
    _ ≤ 2 * (K₁ * Real.log x ^ k₁ *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) +
          K₁ * (M ^ 2 * (x ^ (11 / 20 + ε) /
              (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
            Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ))) +
        2 * (K₂ * Real.log x ^ k₂ *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) +
          K₂ * (M ^ 2 * (x ^ (11 / 20 + ε) /
              (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
            Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ))) := by linarith
    _ ≤ (2 * K₁ + 2 * K₂ + 2) * Real.log x ^ (k₁ + k₂) *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) +
          Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)]) *
            (M ^ 2 * (x ^ (11 / 20 + ε) /
              (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) +
          (2 * K₁ + 2 * K₂ + 2) * (M ^ 2 * (x ^ (11 / 20 + ε) /
              (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
            Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by nlinarith

example : type_of% @leaf_far_mid_F6436 = type_of% @leaf_far_mid := rfl

end LeanLab.BHP1997.Fable1129M1CutFar