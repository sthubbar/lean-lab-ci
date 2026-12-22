/-
Splits `psc_leaf_huxley_short` from `PrimeShortIntervalCharacter_Leaves.lean` into
elementary steps and one HARD analytic leaf. The two true parent leaves of
`SPLIT_prime_short_interval_character.lean` are `leaf_nonprincipal_prime_character_sum`
and `leaf_principal_prime_count_level_one`; the third parent leaf is false as cut
and is refuted on main. This file decomposes the Huxley short interval leaf
(`psc_leaf_huxley_short`) along the proof in §3.1 of the dossier:
* W1–W6 are EASY elementary steps already covered by existing lemmas in
  `PrimeShortIntervalCharacter_Leaves.lean` and `HuxleyWindow873.lean`;
* W7 is a MEDIUM leaf that assumes Theorem H (Huxley log form);
* Theorem H itself is a HARD cited leaf (`leaf_huxley_log_form`).

AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves
import LeanLab.KumchevLiu2007.HuxleyWindow873

namespace LeanLab.KumchevLiu2007.F11632

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.KumchevLiu2007.Task556a

/-- LEAF W1 (EASY): The filtered primeWindow equals the set of integers m with u ≤ m < v.
For real X, Y, u, v with X − Y ≤ u ≤ v ≤ X and every m ∈ ℕ:
[m ≤ ⌊X⌋ ∧ X − Y ≤ m < X ∧ u ≤ m < v] ⟺ [u ≤ m < v].
Hence the filtered primeWindow equals {m ∈ range(⌊X⌋ + 1) : u ≤ m < v},
and also equals the summation set used in `huxley_psi_short`.
(If v ≤ 0 both sides are empty.) -/
theorem LEAF_filtered_primeWindow_eq_Ioc {X Y u v : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
    (hXY : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
      Finset.Ico (⌈u⌉₊) (⌈v⌉₊) := by sorry

/-- LEAF W2 (EASY): The power manipulation (L^B)^{−5} = L^{−5B}.
For L > 0 and real B: (L^B)^{−5} = L^{−5B}, with integer power −5 on the left
and real power on the right. -/
theorem LEAF_log_pow_neg_five {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    (L ^ B : ℝ) ^ (-5 : ℤ) = L ^ (-(5 : ℝ) * B) := by sorry

/-- LEAF W3 (EASY): Telescoping sum for the von Mangoldt difference.
For reals a ≤ u ≤ v and any f : ℕ → ℝ:
∑_{a≤m<v} f(m) − ∑_{a≤m<u} f(m) = ∑_{u≤m<v} f(m), all sums over m ∈ ℕ. -/
theorem LEAF_telescope_vonMangoldt_sum {a u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈v⌉₊), f m) -
      (∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈u⌉₊), f m) =
      ∑ m ∈ Finset.Ico (⌈u⌉₊) (⌈v⌉₊), f m := by sorry

/-- LEAF W4 (EASY, trivial bound): For small h the sum is bounded by 2 Y L^{−A}.
For reals 1 ≤ a ≤ w ≤ X with X ≥ e:
|∑_{m∈ℕ, a≤m<w} (Λ(m) − 1)| ≤ (w − a + 1) log X.
Uses Λ(m) ≤ log m (in Mathlib), Λ ≥ 0, and #{m ∈ ℕ : a ≤ m < w} ≤ w − a + 1. -/
theorem LEAF_trivial_bound_vonMangoldt {X a w : ℝ} (hX : Real.exp 1 ≤ X) (ha : 1 ≤ a) (haw : a ≤ w)
    (hwX : w ≤ X) :
    |∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊), ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
      (w - a + 1) * Real.log X := by sorry

/-- LEAF W5 (EASY, rounding): Relate the integer sum to the Chebyshev ψ function.
For reals 0 < a ≤ w, put x := ⌈a⌉ − 1 ∈ ℕ and k := ⌈w⌉ − ⌈a⌉ ∈ ℕ.
Then:
* ∑_{m∈ℕ, a≤m<w} (Λ(m) − 1) = ψ(x + k) − ψ(x) − k;
* w − a − 1 < k < w − a + 1;
* x ≥ a − 1. -/
theorem LEAF_rounding_to_psi {a w : ℝ} (ha : 0 < a) (haw : a ≤ w) :
    let x : ℕ := ⌈a⌉₊ - 1
    let k : ℕ := ⌈w⌉₊ - ⌈a⌉₊
    (∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊), ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)) =
      (Chebyshev.psi ((x + k : ℕ) : ℝ) - (x + k : ℝ)) -
      (Chebyshev.psi (x : ℝ) - (x : ℝ)) ∧
    (w - a - 1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < (w - a + 1 : ℝ) ∧
    (x : ℝ) ≥ a - 1 := by sorry

/-- LEAF W6 (EASY, sizes): The size facts on the window, already proved in
`psc_window_facts` and `psc_eventually_logpow_le`.
This leaf restates the required size conditions for the proof.
For B > 0, 0 < ε ≤ 11/36 and A = 5B there is X1 such that for all X ≥ X1:
* 2Y + 2 ≤ X;
* X − Y − 1 ≥ X/2;
* Y L^{−A−2} − 1 ≥ X^{7/12+ε/4};
* L ≤ Y L^{−A};
* log(X/2) ≥ L/2;
* L ≥ 1. -/
theorem LEAF_window_size_facts (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    let A : ℝ := 5 * B
    ∃ X1 : ℝ, 2 ≤ X1 ∧ ∀ X : ℝ, X1 ≤ X →
      2 * windowY X ε + 2 ≤ X ∧
      X - windowY X ε - 1 ≥ X / 2 ∧
      windowY X ε * (Real.log X ^ A) ^ (-2 : ℤ) - 1 ≥ X ^ (7 / 12 + ε / 4) ∧
      Real.log X ≤ windowY X ε * (Real.log X ^ A) ^ (-1 : ℤ) ∧
      Real.log (X / 2) ≥ Real.log X / 2 ∧
      1 ≤ Real.log X := by sorry

/-- LEAF W7 (MEDIUM, leaf from Theorem H): Assume Theorem H with δ = ε/4 and A = 5B.
Then the leaf holds with C = 2 max(2, 2^{A+1} C_H) and X0 = max(2, X1, threshold with X/2 ≥ x_H).
This is §3.1 of the dossier.
Theorem H (Huxley log form): For every δ ∈ (0, 5/12) and A > 0 there exist C_H > 0 and x_H ≥ 2
such that for all real x ≥ x_H and h with x^{7/12+δ} ≤ h ≤ x:
|ψ(x + h) − ψ(x) − h| ≤ C_H h (log x)^{−A}. -/
theorem LEAF_from_huxley_log_form (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36)
    (huxley_log_form : ∀ (δ A : ℝ), 0 < δ → δ < 5 / 12 → 0 < A →
      ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
        ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x →
          |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A)) :
    type_of% @LeanLab.KumchevLiu2007.Task556a.psc_leaf_huxley_short := by sorry

/-- LEAF H (HARD, Huxley log form, CITED): The full Huxley short interval estimate
with log saving. This is the analytic input from Huxley 1972 combined with the
Vinogradov–Korobov zero-free region.
For every δ ∈ (0, 5/12) and A > 0 there exist C_H > 0 and x_H ≥ 2 such that
for all real x ≥ x_H and h with x^{7/12+δ} ≤ h ≤ x:
|ψ(x + h) − ψ(x) − h| ≤ C_H h (log x)^{−A}. -/
theorem LEAF_huxley_log_form (δ A : ℝ) (hδ : 0 < δ) (hδ5 : δ < 5 / 12) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by sorry

/-- Assembly theorem: exactly the statement of `psc_leaf_huxley_short`,
proved from the leaves W1–W7 and H with NO sorry. -/
theorem psc_leaf_huxley_short_F11632 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  have hH : ∀ (δ A : ℝ), 0 < δ → δ < 5 / 12 → 0 < A →
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
    intro δ A hδ hδ5 hA
    exact LEAF_huxley_log_form δ A hδ hδ5 hA
  have h_main : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
    have h₁ : type_of% @LeanLab.KumchevLiu2007.Task556a.psc_leaf_huxley_short := by
      exact LEAF_from_huxley_log_form B ε hB hε hε1 hH
    -- Apply the parameters to get the actual existence statement
    exact h₁ B ε hB hε hε1
  exact h_main

end LeanLab.KumchevLiu2007.F11632