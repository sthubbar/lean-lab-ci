/-
Split of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_low_z_nonprincipal`, the non-principal
part of the mean square of display 1.9 on the shortest windows, into three steps as one NEW file.

The exceptional family E with its page-3 count is one leaf; the mean-square estimate for a single
non-principal character, with the total budget divided by the modulus, is a second leaf; the
cardinality of the kept non-principal character set is at most q, an elementary third leaf. The
assembly sums the per-character bound over the kept characters and absorbs the constants.

The leaves are open; the assembly is complete and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_low_z

namespace LeanLab.BHP1997.LowerShortC165F6484
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Leaves -/

/-- LEAF The exceptional family of characters with its count: for every positive A there is a
family E A x q of characters of modulus q whose cardinality is at most a constant times
q^(1/2) (log x)^(-2A), for all large x and all moduli up to the sieve level. This is the
exceptional-set count stated before display 1.9. -/
theorem leaf_F6484_exceptional_family_count (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  sorry

/-- LEAF The mean-square estimate for one non-principal character on the shortest windows:
for every positive A, every large x, every modulus up to the sieve level, every z in the stated
range and every non-principal character chi, the integral of the squared short-window sum is at
most a constant times the total budget ((q * sieveQ)^2 x^(11/20+eps) (log x)^(-A)) divided by q.
For a non-principal character the delta factor is zero, so the subtraction term vanishes. -/
theorem leaf_F6484_per_char_mean_square (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) / (q : ℝ) := by
  sorry

/-- LEAF The kept non-principal characters of a modulus q are at most q in number, since the
whole character group of modulus q has at most q elements. Elementary counting step used to
turn the per-character budget into the total bound. -/
theorem leaf_F6484_filtered_card_le (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) :
    (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (fun χ => χ ≠ 1)).card ≤ q := by
  sorry

/-! ### Assembly -/

/-- The assembly: take the exceptional family from the count leaf, the per-character bound from
the mean-square leaf, and sum over the kept non-principal characters, whose number is at most q,
which cancels the division by q in the per-character budget. -/
theorem leaf_mean_square_low_z_nonprincipal_F6484 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) → ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (fun χ => χ ≠ 1), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := leaf_F6484_exceptional_family_count h4 h9 ω hω hz hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨Ccard, hcard⟩ := hE A hA
  obtain ⟨C2, hC2⟩ := leaf_F6484_per_char_mean_square h4 h9 ω hω hz hε hε8 A hA
  refine ⟨|Ccard| + |C2| + 1, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 < x := by linarith [abs_nonneg Ccard, abs_nonneg C2]
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hxC1 : Ccard ≤ x := by linarith [le_abs_self Ccard]
  have hxC2 : C2 ≤ x := by linarith [le_abs_self C2]
  have hq0 : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hP : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hL _)
  set Q : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) with hQdef
  have hQ : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
      (Real.rpow_nonneg hL _)
  refine ⟨?_, fun z hzlo hzhi => ?_⟩
  · calc ((E A x q).card : ℝ) ≤ Ccard * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          hcard x hxC1 q hq hqQ
      _ ≤ (|Ccard| + |C2| + 1) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Ccard]) hP
  · have hcardS : (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
        (fun χ => χ ≠ 1)).card ≤ q := leaf_F6484_filtered_card_le q (E A x q)
    have hper : ∀ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
        (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          |C2| * Q / (q : ℝ) := by
      intro χ hχ
      simp only [Finset.mem_filter] at hχ
      exact (hC2 x hxC2 q hq hqQ z hzlo hzhi χ hχ.2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C2) (div_nonneg hQ hq0.le))
    calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
        ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
            (fun χ => χ ≠ 1), |C2| * Q / (q : ℝ) := Finset.sum_le_sum hper
      _ = ((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
            (fun χ => χ ≠ 1)).card : ℝ) * (|C2| * Q / (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (|C2| * Q / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardS)
            (div_nonneg (mul_nonneg (abs_nonneg _) hQ) hq0.le)
      _ = |C2| * Q := by field_simp
      _ ≤ (|Ccard| + |C2| + 1) * Q := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Ccard]) hQ

end LeanLab.BHP1997.LowerShortC165F6484
