import LeanLab.HeathBrownPuchta.DecompJ417LeavesC2

/-!
Split of `rosser_schoenfeld_342`: the totient ratio is written as its Euler
product over prime factors, reduced to a primorial, and the primorial case is
separated from the finitely many small and low-omega cases.
-/

open Real

namespace LeanLab.HeathBrownPuchta.DecompJ417LeavesC2

open LeanLab.HeathBrownPuchta.SReduction

/-- LEAF: finite check of the target inequality on the range `3 ≤ d < 30`. -/
theorem rosser_schoenfeld_342_split_small_case (d : ℕ) (hd : 3 ≤ d) (hlt : d < 30) :
    (d : ℝ) / (Nat.totient d : ℝ) < uRS d := by
  sorry

/-- LEAF: identity expressing `d / φ(d)` as the product of `p / (p - 1)` over
the distinct prime factors of `d`, for `d ≥ 3`. -/
theorem rosser_schoenfeld_342_split_ratio_eq_product (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  sorry

/-- LEAF: reduction estimate to a primorial when `d ≥ 30` has at least three
distinct prime factors. There is a primorial between `30` and `d` whose
totient ratio dominates the Euler product of `d`. -/
theorem rosser_schoenfeld_342_split_prod_le_primorial (d : ℕ) (hd : 30 ≤ d)
    (hcard : 3 ≤ d.primeFactors.card) :
    ∃ k : ℕ, 30 ≤ primorial k ∧ primorial k ≤ d ∧
      (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
        (primorial k : ℝ) / (Nat.totient (primorial k) : ℝ) := by
  sorry

/-- LEAF: the primorial estimate, the totient ratio of any primorial at least
`30` is bounded by `uRS` at that primorial. -/
theorem rosser_schoenfeld_342_split_primorial_ratio (k : ℕ)
    (hk : 30 ≤ primorial k) :
    (primorial k : ℝ) / (Nat.totient (primorial k) : ℝ) <
      uRS (primorial k) := by
  sorry

/-- LEAF: when `d ≥ 30` has at most two distinct prime factors its totient
ratio is at most `3`. -/
theorem rosser_schoenfeld_342_split_low_omega_ratio (d : ℕ) (hd : 30 ≤ d)
    (hcard : d.primeFactors.card ≤ 2) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ 3 := by
  sorry

/-- LEAF: scalar lower estimate `uRS d > 3` for every `d ≥ 30`. -/
theorem rosser_schoenfeld_342_split_uRS_gt_three (d : ℕ) (hd : 30 ≤ d) :
    (3 : ℝ) < uRS (d : ℝ) := by
  sorry

/-- Assembly of the split target from the six leaves above. -/
theorem rosser_schoenfeld_342_split (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) < uRS d := by
  by_cases hsmall : d < 30
  · exact rosser_schoenfeld_342_split_small_case d hd hsmall
  · have h30 : 30 ≤ d := by omega
    by_cases hcard : d.primeFactors.card ≤ 2
    · have hr := rosser_schoenfeld_342_split_low_omega_ratio d h30 hcard
      have hu := rosser_schoenfeld_342_split_uRS_gt_three d h30
      linarith
    · have hcard3 : 3 ≤ d.primeFactors.card := by omega
      have heq := rosser_schoenfeld_342_split_ratio_eq_product d hd
      obtain ⟨k, hk30, hkd, hprod⟩ :=
        rosser_schoenfeld_342_split_prod_le_primorial d h30 hcard3
      set m := primorial k with hm
      have hm30 : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk30
      have hmd : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
      have hratio : (d : ℝ) / (Nat.totient d : ℝ) ≤
          (m : ℝ) / (Nat.totient m : ℝ) := by
        rw [heq]
        exact hprod
      have hprim := rosser_schoenfeld_342_split_primorial_ratio k hk30
      have hmono := uRS_mono (m : ℝ) (d : ℝ) hm30 hmd
      linarith

end LeanLab.HeathBrownPuchta.DecompJ417LeavesC2
