/-
Decomposition of `leaf_mean_square_high_z_nonprincipal` into leaf lemmas, as one NEW file.
The target is the non-principal character half of the mean square on the longest windows.
For a non-principal character the factor `Thm2.delta χ` is zero, so the main term vanishes
and the bound follows from the mean value estimate applied to the short weight directly.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_high_z

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Leaf lemmas -/

/-- LEAF: For a non-principal Dirichlet character `χ ≠ 1`, the factor `Thm2.delta χ` is zero.
This is the step that makes the main term vanish in the non-principal half of the mean square,
so the integrand reduces to the bare character-weighted short weight. -/
theorem delta_zero_of_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Thm2.delta χ = 0 := by
  sorry

/-- LEAF: With the empty exceptional family `E := fun _ _ _ => ∅`, the cardinality bound holds
with constant `0`: `card ∅ = 0 ≤ 0 * q^(1/2) * log x^(-2A)`. This is the step that shows
the exceptional set can be taken trivial, leaving the whole mean square estimate to the
non-principal sum. -/
theorem card_empty_bound {ε : ℝ} :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (((fun _ _ _ => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  sorry

/-- LEAF: For non-principal characters with the empty exceptional family, the mean square sum
over all `χ ≠ 1` of the integral of the squared short-interval sum, with the `delta` term dropped
(since it is zero by the first leaf), is bounded by
`C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)` for some `C`
depending on `A`. This is the core mean value estimate applied to the short weight on the
longest windows for every non-principal character at once. -/
theorem mean_square_nonprincipal_bound (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (fun _ _ _ => (∅ : Finset (DirichletCharacter ℂ q))) A x q)).filter (fun χ => χ ≠ 1),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly -/

/-- Assembly of the non-principal mean square bound from the three leaves above.
Takes `E := fun _ _ _ => ∅`, uses the cardinality leaf for the count, drops the `delta` term
via the `delta_zero` leaf, and applies the mean square leaf for the sum. -/
theorem leaf_mean_square_high_z_nonprincipal_F6482 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  set E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q) := fun _ _ _ => ∅ with hE
  have hdelta : ∀ {q : ℕ} {χ : DirichletCharacter ℂ q}, χ ≠ 1 → Thm2.delta χ = 0 :=
    fun hχ => delta_zero_of_ne_one hχ
  have hcard := card_empty_bound (ε := ε)
  have hsum := mean_square_nonprincipal_bound h4 h9 ω hω hz hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨Ccard, hCcard⟩ := hcard A hA
  obtain ⟨Csum, hCsum⟩ := hsum A hA
  set C := |Ccard| + |Csum| with hC
  have hCcard_le : Ccard ≤ C := by
    dsimp [C]; have h := abs_nonneg Csum; linarith [le_abs_self Ccard]
  have hCsum_le : Csum ≤ C := by
    dsimp [C]; have h := abs_nonneg Ccard; linarith [le_abs_self Csum]
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hx_card : Ccard ≤ x := by linarith
  have hx_sum : Csum ≤ x := by linarith
  have hcard_bound := hCcard x hx_card q hq hqQ
  have hsum_bound := hCsum x hx_sum q hq hqQ
  have hcard' : ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    have h_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (by exact_mod_cast Nat.zero_le q) _
      have hx1 : 1 ≤ x := by
        have h0 : (0 : ℝ) ≤ |Ccard| := abs_nonneg _; linarith
      have hlog0 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) :=
        Real.rpow_nonneg (Real.log_nonneg hx1) _
      exact mul_nonneg hq0 hlog0
    calc ((E A x q).card : ℝ) ≤ Ccard * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard_bound
      _ ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
          mul_le_mul_of_nonneg_right hCcard_le h_nonneg
  refine ⟨hcard', fun z hzlo hzhi => ?_⟩
  have h_sdiff_simp : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
      (fun χ => χ ≠ 1) = (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) := by
    dsimp [E]; simp
  rw [h_sdiff_simp]
  have h_integrand_eq : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      (fun (m : ℕ) => ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))) =
      (fun (m : ℕ) => ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))) := by
    intro χ hχ
    have hd := hdelta hχ
    ext m; simp [hd]
  rw [Finset.sum_congr rfl (fun χ hχ => by
    have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    rw [h_integrand_eq χ hχ_ne])]
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
      ≤ Csum * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        hsum_bound z hzlo hzhi
    _ ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        have h_nonneg : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          have hq0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
          have hx0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith [abs_nonneg Ccard]) _
          have hx1 : 1 ≤ x := by
            have h0 : (0 : ℝ) ≤ |Ccard| := abs_nonneg _; linarith
          have hlog0 : (0 : ℝ) ≤ Real.log x ^ (-A) :=
            Real.rpow_nonneg (Real.log_nonneg hx1) _
          exact mul_nonneg (mul_nonneg hq0 hx0) hlog0
        exact mul_le_mul_of_nonneg_right hCsum_le h_nonneg

end LeanLab.BHP1997.LowerShortC165
