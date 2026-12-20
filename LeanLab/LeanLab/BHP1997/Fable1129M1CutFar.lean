/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-cutfar, stacked on Fable1129M1CutSteps.lean.

The next layer under the LEAF `Fable1129M1CutSteps.leaf_cut_main_far`, the far piece of the
lab truncation under display 5.2: the polynomial with the multiplier
`cutWeight (Y^3) N m - cutWeight (T0/2) N m`, shifts `T0/2 ≤ u ≤ Y^3` of the height. The
multiplier does not depend on the height, so the range of shifts splits at `u = 2Y` by pure
algebra:

* LEAF `leaf_far_mid`: shifts `T0/2 ≤ u ≤ 2Y`, where the shifted height can fall in all three
  zones, below `T0^(1/2)`, in the range of F, above Y.
* LEAF `leaf_far_top`: shifts `2Y ≤ u ≤ Y^3`, where for `|t| ≤ Y` every shifted height has
  modulus at least Y, so only the mean value theorem is needed.
* `leaf_cut_main_far_of_steps`: the assembly, same type as the parent LEAF, proved from the two.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutSteps
import LeanLab.BHP1997.Task792FarTop

namespace LeanLab.BHP1997.Fable1129M1CutFar
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut Fable1129M1CutSteps
open scoped BigOperators
open MeasureTheory

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43, file local notation, the
same as in Fable1129M1CutSteps.lean. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

/-- LEAF: the middle shifts of the far piece of the truncation under display 5.2 of P0069
page 43. Class MEDIUM. Shifts `T0/2 ≤ u ≤ 2Y` of the height, about `3 L` dyadic blocks with
Cauchy's inequality on each. Heights below `T0^(1/2)` are at distance at least `|t|/2` and
cost `M^2 D T0^(-1/2)`; heights in the range of F cost `L^2 (F + sqrt(F M^2 D))`; heights
between Y and 3Y cost `M^2 D L^2 T2/Y` by the mean value theorem of Montgomery Vaughan,
Multiplicative Number Theory I, Section 7.1 Corollary 3. -/
theorem leaf_far_mid {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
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
  sorry

/-- The top shifts of the far piece of the truncation under display 5.2 of P0069
page 43. Shifts `2Y ≤ u ≤ Y^3` of the height: for `|t| ≤ Y` the shifted height has
modulus at least Y, outside the range of F. On a dyadic block `u ~ V ≥ 2Y` Cauchy's inequality
and the mean value theorem of Montgomery Vaughan, Multiplicative Number Theory I, Section 7.1
Corollary 3 give `≪ M^2`, there are at most `3 L` blocks, and the weight has integral at most
`π/T2`, in all `M^2 D L^2 T2/Y`, below `M^2 D exp(-L^(1/3)/4)` since `T2/Y = 1/(qQ)` is a
negative power of x. -/
theorem leaf_far_top {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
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
  exact Task792FarTop.far_top hε hε8

/-- The far piece of the truncation under display 5.2 of P0069 page 43 from its middle and
top shifts. Same type as the parent LEAF `Fable1129M1CutSteps.leaf_cut_main_far`.
CONDITIONAL ON the two LEAFs `leaf_far_mid` and `leaf_far_top`. -/
theorem leaf_cut_main_far_of_steps {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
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
  obtain ⟨K1, k1, hK1, hk1, hmid⟩ := leaf_far_mid hε hε8
  obtain ⟨K2, k2, hK2, hk2, htop⟩ := leaf_far_top hε hε8
  refine ⟨3 * K1 + 3 * K2 + Real.exp 8, k1 + k2, by positivity, by positivity,
    fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hxK1 : K1 ≤ x := by linarith [Real.exp_pos 8]
  have hxK2 : K2 ≤ x := by linarith [Real.exp_pos 8]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) he8
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hD : 0 ≤ M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
    positivity
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT10 : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hT1Y := hT10.trans hT0Y
  have h3 := int52_three (rightInterval ε x) (rightInterval ε x)
    (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
        cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun _ : ℕ => (0 : ℂ))
    (fun m : ℕ => ((c m * (cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m -
        cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
        cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    hT hT0Y
    (fun t => by
      simp only [zero_div, Finset.sum_const_zero, mul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring)
  have hF := add_nonneg
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg hT1Y))
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hT1Y)
  have hn := hmid x hxK1 q hq hqs c M hc i hi
  have hf := htop x hxK2 q hq hqs c M hc i hi
  exact main_arith h3 (int52_zero _ _ _ _) hF hl1 hk1 hk2 hK1 hK2 (Real.exp_pos 8).le hD
    (Real.exp_pos _).le hn hf

example : type_of% @leaf_cut_main_far_of_steps =
    type_of% @Fable1129M1CutSteps.leaf_cut_main_far := rfl

end LeanLab.BHP1997.Fable1129M1CutFar
