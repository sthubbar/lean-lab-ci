/-
Split of the prime polynomial bound at the principal character into four ranges. The sign of
the frequency t and the split of the modulus q into q = 1 and 2 <= q are tracked separately,
so each leaf is a single norm estimate on a restricted range of data. The assembly chooses
the matching leaf from the sign of t and from q = 1 or not and takes the maximum constants.
No new definition, no existing statement changed. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upD52_gbig_lemma33

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the prime polynomial estimate of the positive frequency range [exp(log x^(1/3)), x^(11/20+eps)] at the principal character of modulus one. This is the q = 1 and t > 0 step of the proof. -/
theorem gbig52_prime_32_pos_mod_one {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → q = 1 →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t → t ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: the prime polynomial estimate of the positive frequency range [exp(log x^(1/3)), x^(11/20+eps)] at the principal character of modulus q >= 2. This is the q >= 2 and t > 0 step of the proof. -/
theorem gbig52_prime_32_pos_mod_ge_two {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → 2 ≤ q →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t → t ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: the prime polynomial estimate of the negative frequency range [-x^(11/20+eps), -exp(log x^(1/3))] at the principal character of modulus one. This is the q = 1 and t < 0 step of the proof. -/
theorem gbig52_prime_32_neg_mod_one {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → q = 1 →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, -x ^ (11 / 20 + ε) ≤ t → t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: the prime polynomial estimate of the negative frequency range [-x^(11/20+eps), -exp(log x^(1/3))] at the principal character of modulus q >= 2. This is the q >= 2 and t < 0 step of the proof. -/
theorem gbig52_prime_32_neg_mod_ge_two {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → 2 ≤ q →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, -x ^ (11 / 20 + ε) ≤ t → t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- Assembly of the four range leaves into the full prime polynomial estimate. -/
theorem gbig52_prime_32_split {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K1, C1, h1⟩ := gbig52_prime_32_pos_mod_one hε hε8 A' hA'
  obtain ⟨K2, C2, h2⟩ := gbig52_prime_32_pos_mod_ge_two hε hε8 A' hA'
  obtain ⟨K3, C3, h3⟩ := gbig52_prime_32_neg_mod_one hε hε8 A' hA'
  obtain ⟨K4, C4, h4⟩ := gbig52_prime_32_neg_mod_ge_two hε hε8 A' hA'
  let K : ℝ := max (max |K1| |K2|) (max |K3| |K4|)
  let C : ℝ := max (max (max C1 C2) (max C3 C4)) 1
  refine ⟨K, C, ?_⟩
  intro x hx q hq1 hqq P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hP0 : 0 ≤ P :=
    le_trans (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _) hPlo
  have hP12 : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hP0 _
  have hLa : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0 _
  have hC1 : C1 ≤ C :=
    le_trans (le_trans (le_max_left C1 C2) (le_max_left _ _)) (le_max_left _ _)
  have hC2 : C2 ≤ C :=
    le_trans (le_trans (le_max_right C1 C2) (le_max_left _ _)) (le_max_left _ _)
  have hC3 : C3 ≤ C :=
    le_trans (le_trans (le_max_left C3 C4) (le_max_right _ _)) (le_max_left _ _)
  have hC4 : C4 ≤ C :=
    le_trans (le_trans (le_max_right C3 C4) (le_max_right _ _)) (le_max_left _ _)
  have hK1 : K1 ≤ K :=
    le_trans (le_trans (le_abs_self K1) (le_max_left _ _)) (le_max_left _ _)
  have hK2 : K2 ≤ K :=
    le_trans (le_trans (le_abs_self K2) (le_max_right _ _)) (le_max_left _ _)
  have hK3 : K3 ≤ K :=
    le_trans (le_trans (le_abs_self K3) (le_max_left _ _)) (le_max_right _ _)
  have hK4 : K4 ≤ K :=
    le_trans (le_trans (le_abs_self K4) (le_max_right _ _)) (le_max_right _ _)
  have hscale : ∀ K0 : ℝ, K0 ≤ K →
      K0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') ≤
        K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro K0 hK0
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK0 hP12) hLa
  by_cases hq : q = 1
  · by_cases ht : 0 ≤ t
    · have htlo' : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t := by
        simpa [abs_of_nonneg ht] using htlo
      have hthi' : t ≤ x ^ (11 / 20 + ε) := by
        simpa [abs_of_nonneg ht] using hthi
      exact (h1 x (le_trans hC1 hx) q hq1 hqq hq P u v hPlo hPhi hPu huv hv2
        t htlo' hthi').trans (hscale K1 hK1)
    · have htn : t < 0 := not_le.mp ht
      have htlo' : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ -t := by
        simpa [abs_of_neg htn] using htlo
      have hthi' : -t ≤ x ^ (11 / 20 + ε) := by
        simpa [abs_of_neg htn] using hthi
      have hlow : -x ^ (11 / 20 + ε) ≤ t := by linarith
      have hhigh : t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
      exact (h3 x (le_trans hC3 hx) q hq1 hqq hq P u v hPlo hPhi hPu huv hv2
        t hlow hhigh).trans (hscale K3 hK3)
  · have hq2 : 2 ≤ q := by omega
    by_cases ht : 0 ≤ t
    · have htlo' : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t := by
        simpa [abs_of_nonneg ht] using htlo
      have hthi' : t ≤ x ^ (11 / 20 + ε) := by
        simpa [abs_of_nonneg ht] using hthi
      exact (h2 x (le_trans hC2 hx) q hq1 hqq hq2 P u v hPlo hPhi hPu huv hv2
        t htlo' hthi').trans (hscale K2 hK2)
    · have htn : t < 0 := not_le.mp ht
      have htlo' : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ -t := by
        simpa [abs_of_neg htn] using htlo
      have hthi' : -t ≤ x ^ (11 / 20 + ε) := by
        simpa [abs_of_neg htn] using hthi
      have hlow : -x ^ (11 / 20 + ε) ≤ t := by linarith
      have hhigh : t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
      exact (h4 x (le_trans hC4 hx) q hq1 hqq hq2 P u v hPlo hPhi hPu huv hv2
        t hlow hhigh).trans (hscale K4 hK4)

end LeanLab.BHP1997.DecompC165d

#print axioms LeanLab.BHP1997.DecompC165d.gbig52_prime_32_split
