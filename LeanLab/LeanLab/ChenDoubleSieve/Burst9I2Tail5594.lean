import LeanLab.ChenDoubleSieve.Task587R0J11

/-!
Derived tail certificate for Wu 2004 Lemma 5.2, page 26, Table 1 row 1.
AI wrote the Lean code. Binary Goldbach is open.
-/

set_option maxHeartbeats 0
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst9Psi2
open Wu04Functional

/-- For phi at least twelve fifths, the kernel argument is at least three, so the
cap `5644/10000` and the existing reciprocal polynomial moment suffice. -/
theorem I2_r0_11_large_phi {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ}
    (hφ : (12 / 5 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (Task587.r0j11_lo j : ℝ))
      (fun j => (Task587.r0j11_hi j : ℝ)) φ ≤ (2272569/500000000 : ℝ) := by
  have hlo (j : Fin 3) : (0 : ℝ) < Task587.r0j11_lo j := by
    fin_cases j <;> norm_num [Task587.r0j11_lo]
  have hle (j : Fin 3) : Task587.r0j11_lo j ≤ Task587.r0j11_hi j := by
    fin_cases j <;> norm_num [Task587.r0j11_lo, Task587.r0j11_hi]
  have harg (x : Fin 3 → ℝ)
      (hx : x ∈ domain (fun j => (Task587.r0j11_lo j : ℝ))
        (fun j => (Task587.r0j11_hi j : ℝ))) :
      (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    have hs : ∑ j, x j ≤ ∑ j, (Task587.r0j11_hi j : ℝ) :=
      sum_le_sum fun j _ => (hx.2 j).2
    have hc : 3 * (Task587.r0j11_hi 1 : ℝ) +
        ∑ j, (Task587.r0j11_hi j : ℝ) ≤ (12 / 5 : ℝ) := by
      norm_num [Task587.r0j11_hi, Fin.sum_univ_three]
    apply (le_div_iff₀ ((hlo 1).trans_le (hx.2 1).1)).2
    linarith [(hx.2 1).2]
  have hf := Task587.kernel_integrable_above_one hω
    (fun j => (Task587.r0j11_lo j : ℝ)) (fun j => (Task587.r0j11_hi j : ℝ)) φ hlo
    (fun x hx => (by norm_num : (1 : ℝ) ≤ 3).trans (harg x hx))
  have hm := setIntegral_mono_on hf
    ((Task587.cellPoly_integrable 4 (1 : Fin 3) Task587.r0j11_lo
      Task587.r0j11_hi).const_mul (5644 / 10000 : ℝ))
    (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => by
      have hp (j : Fin 3) : 0 < x j := (hlo j).trans_le (hx.2 j).1
      have hd : 0 < (∏ j, x j) * x 1 :=
        mul_pos (prod_pos fun j _ => hp j) (hp 1)
      calc
        _ ≤ (5644 / 10000 : ℝ) / ((∏ j, x j) * x 1) :=
          div_le_div_of_nonneg_right (Task587.buchstab_le_5644 hω (harg x hx)) hd.le
        _ = (5644 / 10000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Task587.reciprocal_le_cellPoly 4 (1 : Fin 3) Task587.r0j11_lo
            Task587.r0j11_hi
            (by intro j; fin_cases j <;> norm_num [Task587.r0j11_lo]) hle hx)
          (by norm_num))
  have hb : buchstabIntegral ω 1 (fun j => (Task587.r0j11_lo j : ℝ))
      (fun j => (Task587.r0j11_hi j : ℝ)) φ ≤
      (5644 / 10000 : ℝ) * ∫ x in domain
        (fun j => (Task587.r0j11_lo j : ℝ)) (fun j => (Task587.r0j11_hi j : ℝ)),
        Task587.cellPoly 4 (1 : Fin 3) Task587.r0j11_lo Task587.r0j11_hi x := by
    simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm
  rw [Task587.r0j11_integral] at hb
  exact hb.trans (by norm_num)

end LeanLab.ChenDoubleSieve.Burst9Psi2

#print axioms LeanLab.ChenDoubleSieve.Burst9Psi2.I2_r0_11_large_phi
