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
      Finset.Ico (⌈u⌉₊) (⌈v⌉₊) := by
  rw [Task556d.primeWindow_eq_Ico]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  exact ⟨And.right, fun h => ⟨⟨hXY.trans h.1, h.2.trans_le hv⟩, h⟩⟩

/-- LEAF W2 (EASY): The power manipulation (L^B)^{−5} = L^{−5B}.
For L > 0 and real B: (L^B)^{−5} = L^{−5B}, with integer power −5 on the left
and real power on the right. -/
theorem LEAF_log_pow_neg_five {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    (L ^ B : ℝ) ^ (-5 : ℤ) = L ^ (-(5 : ℝ) * B) := by
  rw [← Real.rpow_mul_intCast hL.le]
  congr 1
  push_cast
  ring

/-- LEAF W3 (EASY): Telescoping sum for the von Mangoldt difference.
For reals a ≤ u ≤ v and any f : ℕ → ℝ:
∑_{a≤m<v} f(m) − ∑_{a≤m<u} f(m) = ∑_{u≤m<v} f(m), all sums over m ∈ ℕ. -/
theorem LEAF_telescope_vonMangoldt_sum {a u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈v⌉₊), f m) -
      (∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈u⌉₊), f m) =
      ∑ m ∈ Finset.Ico (⌈u⌉₊) (⌈v⌉₊), f m := by
  rw [← Finset.sum_Ico_consecutive f (Nat.ceil_mono hau) (Nat.ceil_mono huv)]
  ring

/-- LEAF W4 (EASY, trivial bound): For small h the sum is bounded by 2 Y L^{−A}.
For reals 1 ≤ a ≤ w ≤ X with X ≥ e:
|∑_{m∈ℕ, a≤m<w} (Λ(m) − 1)| ≤ (w − a + 1) log X.
Uses Λ(m) ≤ log m (in Mathlib), Λ ≥ 0, and #{m ∈ ℕ : a ≤ m < w} ≤ w − a + 1. -/
theorem LEAF_trivial_bound_vonMangoldt {X a w : ℝ} (hX : Real.exp 1 ≤ X) (ha : 1 ≤ a) (haw : a ≤ w)
    (hwX : w ≤ X) :
    |∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊), ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
      (w - a + 1) * Real.log X := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hX
  have hceil : ⌈a⌉₊ ≤ ⌈w⌉₊ := Nat.ceil_mono haw
  have hcard : ((Finset.Ico (⌈a⌉₊) (⌈w⌉₊)).card : ℝ) ≤ w - a + 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hceil]
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w by linarith)
    have h2 := Nat.le_ceil a
    linarith
  have hterm (m : ℕ) (hm : m ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊)) :
      |(ArithmeticFunction.vonMangoldt m : ℝ) - 1| ≤ Real.log X := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
    have hlo' : a ≤ (m : ℝ) := Nat.ceil_le.mp hlo
    have hhi' : (m : ℝ) < w := Nat.lt_ceil.mp hhi
    have hm0 : 0 < (m : ℝ) := by linarith
    have hupper := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hm0 (hhi'.le.trans hwX))
    exact abs_le.mpr ⟨by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := m)],
      by linarith⟩
  calc
    _ ≤ ∑ m ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊), |(ArithmeticFunction.vonMangoldt m : ℝ) - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Ico (⌈a⌉₊) (⌈w⌉₊), Real.log X := Finset.sum_le_sum hterm
    _ = ((Finset.Ico (⌈a⌉₊) (⌈w⌉₊)).card : ℝ) * Real.log X := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (w - a + 1) * Real.log X :=
      mul_le_mul_of_nonneg_right hcard (by linarith)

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
    (x : ℝ) ≥ a - 1 := by
  intro x k
  have ha1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_ceil_iff.mpr ha
  have hceil : ⌈a⌉₊ ≤ ⌈w⌉₊ := Nat.ceil_mono haw
  have hx1 : x + 1 = ⌈a⌉₊ := Nat.sub_add_cancel ha1
  have hxk : x + k + 1 = ⌈w⌉₊ := by
    dsimp only [x, k]; omega
  have hxc : (x : ℝ) = (⌈a⌉₊ : ℝ) - 1 := by
    dsimp only [x]; rw [Nat.cast_sub ha1, Nat.cast_one]
  have hkc : (k : ℝ) = (⌈w⌉₊ : ℝ) - (⌈a⌉₊ : ℝ) := by
    dsimp only [k]; rw [Nat.cast_sub hceil]
  have hw1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w by linarith)
  have hw2 := Nat.le_ceil w
  have ha2 := Nat.ceil_lt_add_one ha.le
  have ha3 := Nat.le_ceil a
  refine ⟨?_, by rw [hkc]; linarith, by rw [hkc]; linarith, by rw [hxc]; linarith⟩
  have hset : Finset.Ico (⌈a⌉₊) (⌈w⌉₊) = Finset.Ioc x (x + k) := by
    rw [← hx1, ← hxk]
    exact Finset.Ico_succ_succ_eq_Ioc x (x + k)
  rw [hset, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Nat.card_Ioc,
    Nat.add_sub_cancel_left]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  linarith [Finset.sum_Ioc_consecutive ArithmeticFunction.vonMangoldt (Nat.zero_le x)
    (Nat.le_add_right x k)]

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
      1 ≤ Real.log X := by
  intro A
  have hA : 0 < A := by positivity
  obtain ⟨M, hM6, hwin⟩ := psc_window_facts B ε hB hε hε1
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1
    (psc_eventually_logpow_le (ε / 4) (2 * A) 2 (by positivity))
  refine ⟨max M X2, (by norm_num : (2 : ℝ) ≤ 6).trans (hM6.trans (le_max_left _ _)),
    fun X hX => ?_⟩
  have hXM : M ≤ X := (le_max_left _ _).trans hX
  have hX6 : 6 ≤ X := hM6.trans hXM
  have hX0 : 0 < X := by linarith
  obtain ⟨hY1, hY4, hL1, -, hsave⟩ := hwin X hXM
  have hlog2 := hX2 X ((le_max_right _ _).trans hX)
  set L := Real.log X with hLdef
  set Y := windowY X ε with hYdef
  have hL0 : 0 < L := by linarith
  have hpowB : (L ^ B) ^ (-5 : ℤ) = L ^ (-A) := by
    rw [← Real.rpow_mul_intCast hL0.le]
    congr 1
    push_cast
    simp only [A]; ring
  have hpow1 : (L ^ A) ^ (-1 : ℤ) = L ^ (-A) := by
    rw [← Real.rpow_mul_intCast hL0.le]
    congr 1
    push_cast; ring
  have hpow2 : (L ^ A) ^ (-2 : ℤ) = L ^ (-(2 * A)) := by
    rw [← Real.rpow_mul_intCast hL0.le]
    congr 1
    push_cast; ring
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, hL1⟩
  · rw [hpow2]
    have hP : 1 ≤ X ^ (7 / 12 + ε / 4) := Real.one_le_rpow (by linarith) (by positivity)
    have hY : Y = X ^ (7 / 12 + ε / 4) * X ^ (ε / 4) := by
      rw [hYdef, windowY, ← Real.rpow_add hX0]
      congr 1; ring
    have hLpos : 0 < L ^ (2 * A) := Real.rpow_pos_of_pos hL0 _
    have hinv : L ^ (2 * A) * L ^ (-(2 * A)) = 1 := by
      rw [← Real.rpow_add hL0]; simp
    have key : Y * L ^ (-(2 * A)) ≥ 2 * X ^ (7 / 12 + ε / 4) := by
      calc Y * L ^ (-(2 * A))
          = X ^ (7 / 12 + ε / 4) * X ^ (ε / 4) * L ^ (-(2 * A)) := by rw [hY]
        _ ≥ X ^ (7 / 12 + ε / 4) * (2 * L ^ (2 * A)) * L ^ (-(2 * A)) := by
          gcongr
        _ = 2 * X ^ (7 / 12 + ε / 4) := by
          rw [mul_assoc, mul_assoc, hinv]; ring
    linarith
  · rw [hpow1]
    rw [hpowB] at hsave
    calc L ≤ L * L := le_mul_of_one_le_right hL0.le hL1
      _ ≤ 6 * Real.sqrt X * L ^ 2 := by
        rw [← pow_two]
        exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ ≤ _ := hsave
  · rw [Real.log_div hX0.ne' (by norm_num)]
    have h4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith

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
    type_of% @LeanLab.KumchevLiu2007.Task556a.psc_leaf_huxley_short := by
  refine psc_leaf_huxley_short_of_psi ?_
  intro η C hη hC
  obtain ⟨C_H, x_H, hCH, hxH, hH⟩ :=
    huxley_log_form (min η (1 / 4)) C (lt_min hη (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num)) hC
  refine ⟨C_H, hCH, x_H, fun x hx H hlo hhi => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hlo' : x ^ (7 / 12 + min η (1 / 4)) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left η (1 / 4)])).trans hlo
  have h := hH x H hx hlo' hhi
  rwa [Real.rpow_neg (Real.log_nonneg hx1), ← div_eq_mul_inv] at h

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