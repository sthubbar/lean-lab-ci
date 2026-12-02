/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Case3Split

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Eq33RouteD
open scoped BigOperators Classical

/-- P0088 page 12, the last line of Case 3. The dyadic Type II estimates
give a bound for the full first-variable range with two logarithmic
powers for the dyadic split. -/
theorem case_three_dyadic_energy (x y α P V E : ℝ)
    (hx : 3 ≤ x) (hP : 1 ≤ P) (hPV : P ≤ V) (hV : V ≤ x) (hE : 0 ≤ E)
    (am bk : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ 1)
    (hb : ∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ))
    (hBound : ∀ (M : ℝ), P ≤ M → M ≤ V → ∀ a b : ℕ → ℂ,
      (∀ m, ‖a m‖ ≤ 1) → (∀ k : ℕ, k ≠ 0 → ‖b k‖ ≤ (k.divisors.card : ℝ)) →
      (∫ t in x..2 * x,
        ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            a m * b (n / m)) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ E) :
    (∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ m ∈ n.divisors.filter (fun m : ℕ => P ≤ (m : ℝ) ∧ (m : ℝ) ≤ V),
          am m * bk (n / m)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      9 * Real.log x ^ (2 : ℕ) * E := by
  let N := ⌊V / P⌋₊
  let J := Nat.log 2 N + 1
  have hP0 : 0 < P := by linarith
  have hVP : 1 ≤ V / P := (le_div_iff₀ hP0).mpr (by simpa using hPV)
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hVP)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNx : (N : ℝ) ≤ x :=
    (Nat.floor_le (by linarith : 0 ≤ V / P)).trans ((div_le_self (by linarith) hP).trans hV)
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hj (j : ℕ) (hj : j ∈ Finset.range J) : P * (2 : ℝ) ^ j ≤ V := by
    have hj' : j ≤ Nat.log 2 N := by have := Finset.mem_range.mp hj; dsimp [J] at this; omega
    have hpow : 2 ^ j ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) hj').trans (Nat.pow_log_le_self 2 (by omega))
    have hh : (2 : ℝ) ^ j ≤ V / P :=
      (by exact_mod_cast hpow : (2 : ℝ) ^ j ≤ N).trans (Nat.floor_le (by linarith))
    exact (le_div_iff₀ hP0).mp hh |>.trans_eq' (mul_comm _ _)
  have hJ : (J : ℝ) ≤ 3 * Real.log x := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 N)) (hpow.trans hNx)
    rw [Real.log_pow] at hlog
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
    dsimp [J]
    push_cast
    nlinarith
  let a (m : ℕ) := if (m : ℝ) ≤ V then am m else 0
  have ha' (m : ℕ) : ‖a m‖ ≤ 1 := by dsimp [a]; split_ifs <;> simp [ha]
  simp_rw [range_dyadic_split P V hP0 am bk]
  refine (dyadic_mean_square_le (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) J
    (fun j n => ∑ m ∈ n.divisors.filter
        (fun m : ℕ => P * 2 ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (P * 2 ^ j)),
      a m * bk (n / m))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) y x (2 * x) E
    (by linarith) (fun j hj' => ?_)).trans ?_
  · exact hBound _ (le_mul_of_one_le_right hP0.le (one_le_pow₀ (by norm_num)))
      (hj j hj') a bk ha' hb
  · calc
      _ ≤ (3 * Real.log x) ^ 2 * E := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) hE
      _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
