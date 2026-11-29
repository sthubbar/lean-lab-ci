import LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082

/-!
P0015 page 365 last display and P0082 page 363 case ii a with display 13.
Sources: https://doi.org/10.4064/aa-27-1-353-370
and https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task727

open Real Finset
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (Itilde)

/-- LEAF. Class MEDIUM. P0015 page 365 last display, used in P0082 page 363
case ii a through display 13. The finite exceptional convolution is at most
m to beta for nonnegative beta at most one and positive integer m.
Every product k times m minus k is at least m minus one, and there are
at most m minus one terms. The cutoff only removes terms. -/
theorem coprime_Itilde_power727 (β P : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : ℤ) (hm : 1 ≤ m) : |Itilde β P m| ≤ (m : ℝ) ^ β := by
  by_cases hm2 : 2 ≤ m
  · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hM : 0 < (m : ℝ) - 1 := by linarith
    unfold Itilde
    set s := (Finset.Ioo (0 : ℤ) m).filter
      (fun k : ℤ => P < (k : ℝ) ∧ (k : ℝ) < (m : ℝ) - P) with hs
    have hterm : ∀ k ∈ s,
        ((k : ℝ) * ((m : ℝ) - k)) ^ (β - 1) ≤ ((m : ℝ) - 1) ^ (β - 1) := by
      intro k hk
      rw [hs, Finset.mem_filter, Finset.mem_Ioo] at hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1.1
      have hk2 : (1 : ℝ) ≤ (m : ℝ) - k := by
        have h : k + 1 ≤ m := hk.1.2
        have hR : ((k + 1 : ℤ) : ℝ) ≤ m := by exact_mod_cast h
        push_cast at hR
        linarith
      have hprod : (m : ℝ) - 1 ≤ (k : ℝ) * ((m : ℝ) - k) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hk2)]
      exact Real.rpow_le_rpow_of_nonpos hM hprod (by linarith)
    have hsum0 : 0 ≤ ∑ k ∈ s, ((k : ℝ) * ((m : ℝ) - k)) ^ (β - 1) := by
      apply Finset.sum_nonneg
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).1
      have hki := Finset.mem_Ioo.mp hk'
      apply Real.rpow_nonneg
      exact mul_nonneg (by exact_mod_cast hki.1.le)
        (by
          have h : (k : ℝ) ≤ m := by exact_mod_cast hki.2.le
          linarith)
    rw [abs_of_nonneg hsum0]
    have hsum : ∑ k ∈ s, ((k : ℝ) * ((m : ℝ) - k)) ^ (β - 1) ≤
        (s.card : ℝ) * ((m : ℝ) - 1) ^ (β - 1) := by
      simpa using Finset.sum_le_card_nsmul s _ (((m : ℝ) - 1) ^ (β - 1)) hterm
    have hcardZ : (s.card : ℤ) ≤ m - 1 := by
      have h := Finset.card_filter_le (Finset.Ioo (0 : ℤ) m)
        (fun k : ℤ => P < (k : ℝ) ∧ (k : ℝ) < (m : ℝ) - P)
      rw [Int.card_Ioo] at h
      dsimp [s]
      omega
    have hcardR : (s.card : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hcardZ
    calc ∑ k ∈ s, ((k : ℝ) * ((m : ℝ) - k)) ^ (β - 1)
        ≤ (s.card : ℝ) * ((m : ℝ) - 1) ^ (β - 1) := hsum
      _ ≤ ((m : ℝ) - 1) * ((m : ℝ) - 1) ^ (β - 1) :=
        mul_le_mul_of_nonneg_right hcardR (Real.rpow_nonneg hM.le _)
      _ = ((m : ℝ) - 1) ^ β := by
        rw [mul_comm, ← Real.rpow_add_one hM.ne', sub_add_cancel]
      _ ≤ (m : ℝ) ^ β := Real.rpow_le_rpow hM.le (by linarith) hβ0
  · have hm1 : m = 1 := by omega
    subst m
    have hI : Finset.Ioo (0 : ℤ) 1 = ∅ := by
      ext k
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [Itilde, hI]

end LeanLab.ExceptionalSet.Task727
