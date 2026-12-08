/-
P0088 page 11, Case 1 of the proof of Lemma 3.4, on the corrected Type I statement.
Burst-20261208 S2-01. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected
import LeanLab.KumchevLiu2007.SPLIT_lemma34_large_right

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Filter LeanLab.KumchevLiu2007
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11, Case 1 of the proof of Lemma 3.4. Same statement as
Prep1122KLLemma31Cases.case_one_of_lemma31, which rests on the false lemma31.
Here it is proved from upper_half_type_one_corrected with the Moebius coefficient.
The range bound y at least the square root of x times log x to the B follows from z at least 2
and z at most y over the square root of x over log x to the 2 B.
CONDITIONAL ON type_one_offdiagonal. -/
theorem case_one_of_type_one_corrected (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ z : ℝ, 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
        ∀ D : ℝ, 1 ≤ D → D ≤ Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B1, hB1, h⟩ := upper_half_type_one_corrected A hA
  refine ⟨B1, hB1, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, k⟩ := h B hB
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, max x1 (max T 3), hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hD1 hDL
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hxT : T ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hPB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hB0 : 0 < B := lt_of_lt_of_le hB1 hB
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB0.le
  have hPP : Real.log x ^ (2 * B) = Real.log x ^ B * Real.log x ^ B := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
  have h2B : Real.log x ^ (2 * B) ≤ x ^ (1 / 4 : ℝ) := by
    have h := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ)), one_mul] at h
    exact h
  have hDM : D ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
    rw [le_div_iff₀ hPB]
    calc
      D * Real.log x ^ B ≤ Real.log x ^ B * Real.log x ^ B :=
        mul_le_mul_of_nonneg_right hDL hPB.le
      _ = Real.log x ^ (2 * B) := hPP.symm
      _ ≤ x ^ (1 / 4 : ℝ) := h2B
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hyP : Real.sqrt x * Real.log x ^ B ≤ y := by
    have h1 : z * Real.log x ^ (2 * B) ≤ y / Real.sqrt x := by
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hL _)] at hz
    rw [le_div_iff₀ hsq] at h1
    have h2 : 2 * Real.log x ^ (2 * B) ≤ z * Real.log x ^ (2 * B) :=
      mul_le_mul_of_nonneg_right hz2 (Real.rpow_pos_of_pos hL _).le
    rw [hPP] at h1 h2
    nlinarith [mul_pos hPB hPB, mul_pos hsq hPB]
  have hk := k x y hxa hyP hy2 α q a hcop hqP hqQ happ
    (fun m => if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => by simpa using Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z m) D hD1 hDM
  refine le_of_eq_of_le ?_ hk
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  rw [Eq33RouteD.LargeRight1122.moebius_block_eq z D n]

#print axioms case_one_of_type_one_corrected

end LeanLab.KumchevLiu2007.BlockSplit628
