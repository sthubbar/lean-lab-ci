/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_case_three
import LeanLab.KumchevLiu2007.SPLIT_upper_half_dyadic_coefficients

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 12, Case 3 of Lemma 3.4.
The separated form can use one dyadic interval in the first variable
and divisor bounded coefficients in the second. The logarithmic loss
pays for the four comparisons and the choice of a dyadic interval. -/
theorem upper_half_case_three_general (B x y z D α : ℝ) (hB : 0 < B)
    (hx6 : 6 ≤ x) (hlog : 3 ≤ Real.log x) (_hy : y ≤ x) (hz2 : 2 ≤ z)
    (hz : z ≤ y / Real.sqrt x / Real.log x ^ (2 * B)) :
    let P := Real.log x ^ B
    let V := y / Real.sqrt x / P
    ∃ M : ℝ, P ≤ M ∧ M ≤ V ∧ ∃ w v : ℕ → ℂ,
      (∀ e, ‖w e‖ ≤ 1) ∧ (∀ u, ‖v u‖ ≤ (u.divisors.card : ℝ)) ∧
      (∫ t in x..2 * x,
        ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
            if (Squarefree e ∧ Squarefree f ∧
                (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
            then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
            else 0) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      Real.log x ^ (20 : ℝ) * (∫ t in x..2 * x,
        ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
            w d * v (n / d)) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
  intro P V
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := by linarith
  have hP : 1 < P := Real.one_lt_rpow (by linarith) hB
  have hP0 : 0 < P := by linarith
  have hPP : Real.log x ^ (2 * B) = P * P := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
  have hPV : P * z ≤ V := by
    rw [hPP, le_div_iff₀ (mul_pos hP0 hP0)] at hz
    dsimp only [V]
    rw [le_div_iff₀ hP0]
    linarith only [hz, show P * z * P = z * (P * P) by ring]
  have hPV' : P ≤ V := (le_mul_of_one_le_right hP0.le (by linarith : 1 ≤ z)).trans hPV
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let R := Finset.range (N + 1)
  obtain ⟨J, hJx, hJlog⟩ := dyadic_count (show 3 ≤ x by linarith)
  have hNx : ((N + 1 : ℕ) : ℝ) ≤ x := by
    have hf := Nat.floor_le (Real.sqrt_nonneg (3 * x))
    have hs : Real.sqrt (3 * x) ≤ x - 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (x - 6)]
    push_cast
    dsimp only [N]
    linarith
  have hJN : N + 1 < 2 ^ J := by
    exact_mod_cast hNx.trans_lt hJx
  have hJ0 : 0 < J := by
    by_contra! hJ
    have hJz : J = 0 := by omega
    simp [hJz] at hJN
  let χ (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let W (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let E (w : ℕ → ℂ) :=
    ∫ t in x..2 * x, ‖∑ n ∈ R.filter (W t), w n * χ n‖ ^ 2
  have hxx : x ≤ 2 * x := by linarith
  obtain ⟨a, b, ha, hasupp, hb, hsep⟩ :=
    upper_half_square_case_three R N J (fun n hn => Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      hJN x (2 * x) y hx0.le hxx χ P z D V hP (by linarith) hPV
  let w (j n : ℕ) :=
    ∑ d ∈ n.divisors.filter (fun d : ℕ => (2 : ℝ) ^ j ≤ d ∧ (d : ℝ) < 2 * 2 ^ j),
      a d * b (n / d)
  have hpart (n : ℕ) (hn : n ∈ R) :
      (∑ e ∈ n.divisors, a e * b (n / e)) = ∑ j ∈ Finset.range J, w j n := by
    refine dyadic_partition _ _ _ fun d hd => ⟨(Nat.pos_of_mem_divisors hd).ne', ?_⟩
    have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
    have hnle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact lt_of_le_of_lt (hdle.trans hnle) (lt_trans (Nat.lt_succ_self _) hJN)
  have hpartE : E (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) =
      E (fun n => ∑ j ∈ Finset.range J, w j n) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl
      fun n hn => congrArg (fun u => u * χ n) (hpart n (Finset.mem_filter.mp hn).1))
  obtain ⟨j, _, hpeak⟩ := Finset.exists_max_image (Finset.range J) (fun j => E (w j))
    ⟨0, Finset.mem_range.mpr hJ0⟩
  have hdyadic : E (fun n => ∑ j ∈ Finset.range J, w j n) ≤ (J : ℝ) ^ 2 * E (w j) :=
    dyadic_mean_square_le R J w χ y x (2 * x) (E (w j)) hxx hpeak
  obtain ⟨M, hMP, hMV, a', ha', hBlock⟩ :=
    upper_half_dyadic_coefficients P V (2 ^ j) hPV' a b hasupp
  refine ⟨M, hMP, hMV, a', b, fun n => (ha' n).trans (ha n), hb, ?_⟩
  have hlogJ : (J : ℝ) ^ 10 ≤ Real.log x ^ (20 : ℝ) := by
    calc
      _ ≤ (Real.log x ^ 2) ^ 10 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg J)
        nlinarith only [hJlog, mul_nonneg (show 0 ≤ Real.log x - 3 by linarith) hL.le]
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
  have hwj : 0 ≤ E (w j) := intervalIntegral.integral_nonneg hxx (fun _ _ => sq_nonneg _)
  have hBlockE : E (w j) =
      E (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
        a' d * b (n / d)) := congrArg E (funext hBlock)
  change _ ≤ (J : ℝ) ^ 8 * E (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) at hsep
  rw [hpartE] at hsep
  have hfinal := hsep.trans (mul_le_mul_of_nonneg_left hdyadic (by positivity : 0 ≤ (J : ℝ) ^ 8))
  rw [← mul_assoc, ← pow_add] at hfinal
  change _ ≤ (J : ℝ) ^ 10 * E (w j) at hfinal
  have hout := hfinal.trans (mul_le_mul_of_nonneg_right hlogJ hwj)
  rwa [hBlockE] at hout

end LeanLab.KumchevLiu2007.BlockSplit628
