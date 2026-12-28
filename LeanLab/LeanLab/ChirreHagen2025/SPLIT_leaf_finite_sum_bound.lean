import LeanLab.ChirreHagen2025.DecompJ867

/-!
Split of a finite prime sum into five fixed ranges.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ867

open Real

/-- LEAF: estimate the prime sum on the initial range from 2 inclusive to 100 exclusive. -/
theorem leaf_finite_sum_bound_range_2_100 :
    (∑ p ∈ (Finset.Ico 2 100).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1.5242 : ℝ) := by
  sorry

/-- LEAF: estimate the prime sum on the range from 100 inclusive to 10000 exclusive. -/
theorem leaf_finite_sum_bound_range_100_10000 :
    (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.1774 : ℝ) := by
  sorry

/-- LEAF: estimate the prime sum on the range from 10000 inclusive to 1000000 exclusive. -/
theorem leaf_finite_sum_bound_range_10000_1000000 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0180 : ℝ) := by
  sorry

/-- LEAF: estimate the prime sum on the range from 1000000 inclusive to 10000000 exclusive. -/
theorem leaf_finite_sum_bound_range_1000000_10000000 :
    (∑ p ∈ (Finset.Ico 1000000 10000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0014 : ℝ) := by
  sorry

/-- LEAF: estimate the prime sum on the final range from 10000000 inclusive to 26355868 exclusive. -/
theorem leaf_finite_sum_bound_range_10000000_26355868 :
    (∑ p ∈ (Finset.Ico 10000000 26355868).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0003 : ℝ) := by
  sorry

private theorem sum_Ico_split_finite (g : ℕ → ℝ) :
    (∑ p ∈ Finset.Ico 2 26355868, g p) =
      (∑ p ∈ Finset.Ico 2 100, g p) + (∑ p ∈ Finset.Ico 100 10000, g p) +
      (∑ p ∈ Finset.Ico 10000 1000000, g p) + (∑ p ∈ Finset.Ico 1000000 10000000, g p) +
      (∑ p ∈ Finset.Ico 10000000 26355868, g p) := by
  have h1 := (Finset.sum_Ico_consecutive g (m := 2) (n := 100) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h2 := (Finset.sum_Ico_consecutive g (m := 100) (n := 10000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h3 := (Finset.sum_Ico_consecutive g (m := 10000) (n := 1000000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h4 := (Finset.sum_Ico_consecutive g (m := 1000000) (n := 10000000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  rw [h1, h2, h3, h4]
  ac_rfl

theorem leaf_finite_sum_bound_split (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 n0),
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) < 1.721381 := by
  subst n0
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
  let g : ℕ → ℝ := fun p => if Nat.Prime p then f p else 0
  have hf_nonneg : ∀ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, 0 ≤ f p := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2le : 2 ≤ p := hprime.two_le
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2le
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
    exact div_nonneg hlog hden.le
  have hsub : Finset.filter Nat.Prime (Finset.Icc 1 26355867) ⊆
      (Finset.Ico 2 26355868).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hIcc, hprime⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    refine ⟨Finset.mem_Ico.mpr ⟨hprime.two_le, ?_⟩, hprime⟩
    omega
  have hle_head :
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 26355867), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    exact hf_nonneg p hp
  have e0 : (∑ p ∈ (Finset.Ico 2 100).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 2 100, g p := by
    simp only [g, Finset.sum_filter]
  have e1 : (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 100 10000, g p := by
    simp only [g, Finset.sum_filter]
  have e2 : (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 10000 1000000, g p := by
    simp only [g, Finset.sum_filter]
  have e3 : (∑ p ∈ (Finset.Ico 1000000 10000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 1000000 10000000, g p := by
    simp only [g, Finset.sum_filter]
  have e4 : (∑ p ∈ (Finset.Ico 10000000 26355868).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 10000000 26355868, g p := by
    simp only [g, Finset.sum_filter]
  have b0 : (∑ p ∈ Finset.Ico 2 100, g p) ≤ (1.5242 : ℝ) := by
    rw [← e0]
    exact leaf_finite_sum_bound_range_2_100
  have b1 : (∑ p ∈ Finset.Ico 100 10000, g p) ≤ (0.1774 : ℝ) := by
    rw [← e1]
    exact leaf_finite_sum_bound_range_100_10000
  have b2 : (∑ p ∈ Finset.Ico 10000 1000000, g p) ≤ (0.0180 : ℝ) := by
    rw [← e2]
    exact leaf_finite_sum_bound_range_10000_1000000
  have b3 : (∑ p ∈ Finset.Ico 1000000 10000000, g p) ≤ (0.0014 : ℝ) := by
    rw [← e3]
    exact leaf_finite_sum_bound_range_1000000_10000000
  have b4 : (∑ p ∈ Finset.Ico 10000000 26355868, g p) ≤ (0.0003 : ℝ) := by
    rw [← e4]
    exact leaf_finite_sum_bound_range_10000000_26355868
  have hsum :
      (∑ p ∈ Finset.Ico 2 26355868, g p) ≤
        (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 := by
    rw [sum_Ico_split_finite g]
    linarith [b0, b1, b2, b3, b4]
  have hfilter : (∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 2 26355868, g p := by
    simp only [g, Finset.sum_filter]
  have hnum :
      (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 < 1.721381 := by
    norm_num
  calc
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 26355867), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p := hle_head
    _ = ∑ p ∈ Finset.Ico 2 26355868, g p := hfilter
    _ ≤ (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 := hsum
    _ < 1.721381 := hnum

end LeanLab.ChirreHagen2025.DecompJ867
