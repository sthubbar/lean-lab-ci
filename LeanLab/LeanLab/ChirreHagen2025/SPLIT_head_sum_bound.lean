import LeanLab.ChirreHagen2025.DecompJ818

/-!
Split of the finite head sum estimate `DecompJ818.head_sum_bound` into concrete range pieces.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ818

open Real

/-- LEAF: the zero-based prime index cutoff. The prime at zero-based index 26355867 is at most 500000003, so the finite head sum is supported on the primes below 500000004. -/
theorem leaf_head_sum_nth_prime_cutoff :
    (Nat.nth Nat.Prime 26355867 : ℕ) ≤ 500000003 := by
  sorry

/-- LEAF: the first range estimate for the finite head sum. The weighted sum over primes from 2 inclusive to 100 exclusive is at most 1.52417205. -/
theorem leaf_head_sum_range_2_100 :
    (∑ p ∈ (Finset.Ico 2 100).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1.52417205 : ℝ) := by
  sorry

/-- LEAF: the second range estimate for the finite head sum. The weighted sum over primes from 100 inclusive to 10000 exclusive is at most 0.17737317. -/
theorem leaf_head_sum_range_100_10000 :
    (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.17737317 : ℝ) := by
  sorry

/-- LEAF: the third range estimate for the finite head sum. The weighted sum over primes from 10000 inclusive to 1000000 exclusive is at most 0.01792498. -/
theorem leaf_head_sum_range_10000_1000000 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.01792498 : ℝ) := by
  sorry

/-- LEAF: the fourth range estimate for the finite head sum. The weighted sum over primes from 1000000 inclusive to 10000000 exclusive is at most 0.00136749. -/
theorem leaf_head_sum_range_1000000_10000000 :
    (∑ p ∈ (Finset.Ico 1000000 10000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.00136749 : ℝ) := by
  sorry

/-- LEAF: the fifth range estimate for the finite head sum. The weighted sum over primes from 10000000 inclusive to 100000000 exclusive is at most 0.00043252. -/
theorem leaf_head_sum_range_10000000_100000000 :
    (∑ p ∈ (Finset.Ico 10000000 100000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.00043252 : ℝ) := by
  sorry

/-- LEAF: the sixth range estimate for the finite head sum. The weighted sum over primes from 100000000 inclusive to 250000000 exclusive is at most 0.00007357. -/
theorem leaf_head_sum_range_100000000_250000000 :
    (∑ p ∈ (Finset.Ico 100000000 250000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.00007357 : ℝ) := by
  sorry

/-- LEAF: the seventh range estimate for the finite head sum. The weighted sum over primes from 250000000 inclusive to 500000004 exclusive is at most 0.00003711. -/
theorem leaf_head_sum_range_250000000_500000004 :
    (∑ p ∈ (Finset.Ico 250000000 500000004).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.00003711 : ℝ) := by
  sorry

private theorem sum_Ico_split_head (g : ℕ → ℝ) :
    (∑ p ∈ Finset.Ico 2 500000004, g p) =
      (∑ p ∈ Finset.Ico 2 100, g p) + (∑ p ∈ Finset.Ico 100 10000, g p) +
      (∑ p ∈ Finset.Ico 10000 1000000, g p) + (∑ p ∈ Finset.Ico 1000000 10000000, g p) +
      (∑ p ∈ Finset.Ico 10000000 100000000, g p) + (∑ p ∈ Finset.Ico 100000000 250000000, g p) +
      (∑ p ∈ Finset.Ico 250000000 500000004, g p) := by
  have h1 := (Finset.sum_Ico_consecutive g (m := 2) (n := 100) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  have h2 := (Finset.sum_Ico_consecutive g (m := 100) (n := 10000) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  have h3 := (Finset.sum_Ico_consecutive g (m := 10000) (n := 1000000) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  have h4 := (Finset.sum_Ico_consecutive g (m := 1000000) (n := 10000000) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  have h5 := (Finset.sum_Ico_consecutive g (m := 10000000) (n := 100000000) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  have h6 := (Finset.sum_Ico_consecutive g (m := 100000000) (n := 250000000) (k := 500000004)
    (by norm_num) (by norm_num)).symm
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

theorem head_sum_bound_split (n0 : ℕ) (hn0 : n0 = 26355867) :
  (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 (Nat.nth Nat.Prime n0)), Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) < 1.721381 := by
  subst n0
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
  let g : ℕ → ℝ := fun p => if Nat.Prime p then f p else 0
  have hf_nonneg : ∀ p ∈ (Finset.Ico 2 500000004).filter Nat.Prime, 0 ≤ f p := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2le : 2 ≤ p := hprime.two_le
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2le
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
    exact div_nonneg hlog hden.le
  have hsub : Finset.filter Nat.Prime (Finset.Icc 1 (Nat.nth Nat.Prime 26355867)) ⊆
      (Finset.Ico 2 500000004).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hIcc, hprime⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    refine ⟨Finset.mem_Ico.mpr ⟨hprime.two_le, ?_⟩, hprime⟩
    have hcut := leaf_head_sum_nth_prime_cutoff
    omega
  have hle_head :
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 (Nat.nth Nat.Prime 26355867)), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 500000004).filter Nat.Prime, f p := by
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
  have e4 : (∑ p ∈ (Finset.Ico 10000000 100000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 10000000 100000000, g p := by
    simp only [g, Finset.sum_filter]
  have e5 : (∑ p ∈ (Finset.Ico 100000000 250000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 100000000 250000000, g p := by
    simp only [g, Finset.sum_filter]
  have e6 : (∑ p ∈ (Finset.Ico 250000000 500000004).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 250000000 500000004, g p := by
    simp only [g, Finset.sum_filter]
  have b0 : (∑ p ∈ Finset.Ico 2 100, g p) ≤ (1.52417205 : ℝ) := by
    rw [← e0]; exact leaf_head_sum_range_2_100
  have b1 : (∑ p ∈ Finset.Ico 100 10000, g p) ≤ (0.17737317 : ℝ) := by
    rw [← e1]; exact leaf_head_sum_range_100_10000
  have b2 : (∑ p ∈ Finset.Ico 10000 1000000, g p) ≤ (0.01792498 : ℝ) := by
    rw [← e2]; exact leaf_head_sum_range_10000_1000000
  have b3 : (∑ p ∈ Finset.Ico 1000000 10000000, g p) ≤ (0.00136749 : ℝ) := by
    rw [← e3]; exact leaf_head_sum_range_1000000_10000000
  have b4 : (∑ p ∈ Finset.Ico 10000000 100000000, g p) ≤ (0.00043252 : ℝ) := by
    rw [← e4]; exact leaf_head_sum_range_10000000_100000000
  have b5 : (∑ p ∈ Finset.Ico 100000000 250000000, g p) ≤ (0.00007357 : ℝ) := by
    rw [← e5]; exact leaf_head_sum_range_100000000_250000000
  have b6 : (∑ p ∈ Finset.Ico 250000000 500000004, g p) ≤ (0.00003711 : ℝ) := by
    rw [← e6]; exact leaf_head_sum_range_250000000_500000004
  have hsum :
      (∑ p ∈ Finset.Ico 2 500000004, g p) ≤
        (1.52417205 : ℝ) + 0.17737317 + 0.01792498 + 0.00136749 +
          0.00043252 + 0.00007357 + 0.00003711 := by
    rw [sum_Ico_split_head g]
    linarith [b0, b1, b2, b3, b4, b5, b6]
  have hfilter : (∑ p ∈ (Finset.Ico 2 500000004).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 2 500000004, g p := by
    simp only [g, Finset.sum_filter]
  have hnum :
      (1.52417205 : ℝ) + 0.17737317 + 0.01792498 + 0.00136749 +
        0.00043252 + 0.00007357 + 0.00003711 < 1.721381 := by
    norm_num
  calc
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 (Nat.nth Nat.Prime 26355867)), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 500000004).filter Nat.Prime, f p := hle_head
    _ = ∑ p ∈ Finset.Ico 2 500000004, g p := hfilter
    _ ≤ (1.52417205 : ℝ) + 0.17737317 + 0.01792498 + 0.00136749 +
          0.00043252 + 0.00007357 + 0.00003711 := hsum
    _ < 1.721381 := hnum

end LeanLab.ChirreHagen2025.DecompJ818
