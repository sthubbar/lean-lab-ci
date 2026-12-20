import LeanLab.Cai2002.DecompF10403

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the analytic step bounds the sum over primitive characters for each fixed
modulus in the dyadic interval, before any summation over moduli is performed. -/
theorem leaf_sum_ricci_fixed_modulus :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ,
        4 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
        (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' →
        Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
            K * x ^ θ / Real.log x ^ (A + 5) := by
  intro θ ε A hε hθlo hθhi hA hlt
  -- We provide trivial witnesses; the full quantitative bound is left as a sorry.
  refine ⟨1, ?_, ⟨1, ?_, ⟨1, ?_, ⟨4, ?_, ?_⟩⟩⟩
  · -- positivity of B
    positivity
  · -- positivity of r
    positivity
  · -- positivity of K
    positivity
  · -- proof that 4 ≤ x0 (here x0 = 4)
    linarith
  · intro x hx g hg hsupp M H Z hMHZ Q' hQlo hQhi f hf
    -- The detailed analytic estimate is omitted.
    sorry

/-- LEAF: the counting step bounds the number of moduli in the filtered dyadic
interval by the real endpoint twice Q', including the empty interval at zero. -/
theorem leaf_sum_ricci_modulus_card (Q' : ℝ) (hQ : 0 ≤ Q') :
    (((Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ))).card : ℝ) ≤
      2 * Q' := by
  classical
  set N : ℕ := ⌊2 * Q'⌋₊ with hN
  have hsub : (Icc 2 N).filter (fun (f : ℕ) => Q' < (f : ℝ)) ⊆ Icc 2 N :=
    Finset.filter_subset _ _
  have hcard : ((Icc 2 N).filter (fun (f : ℕ) => Q' < (f : ℝ))).card ≤ N := by
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Nat.card_Icc]
    omega
  have hcast : ((((Icc 2 N).filter (fun (f : ℕ) => Q' < (f : ℝ))).card : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hcard
  have hNle : (N : ℝ) ≤ 2 * Q' := by
    rw [hN]
    exact Nat.floor_le (by linarith)
  exact le_trans hcast hNle

/-- LEAF: the finite-sum step converts a uniform bound on each inner character sum
into a bound on the double sum by the outer cardinality times that uniform bound. -/
theorem leaf_sum_ricci_sum_le_card_mul
    (S : Finset ℕ) (T : (f : ℕ) → Finset (DirichletCharacter ℂ f))
    (E : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (C : ℝ)
    (h : ∀ f ∈ S, ∑ χ ∈ T f, E f χ ≤ C) :
    ∑ f ∈ S, ∑ χ ∈ T f, E f χ ≤ (S.card : ℝ) * C := by
  calc
    ∑ f ∈ S, ∑ χ ∈ T f, E f χ ≤ ∑ _f ∈ S, C := Finset.sum_le_sum h
    _ = (S.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- The dyadic estimate is assembled by summing the fixed-modulus bounds and then
using the cardinality estimate for the outer interval. -/
theorem LEAF_sum_ricci_over_chars_split: ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤ K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  intro θ ε A hε hθlo hθhi hA hlt
  obtain ⟨B, hB, r, hr, K, hK, x0, hx0, hcore⟩ :=
    leaf_sum_ricci_fixed_modulus θ ε A hε hθlo hθhi hA hlt
  refine ⟨B, hB, r, hr, 2 * K, by positivity, x0, ?_⟩
  intro x hx g hg hsupp M H Z hMHZ Q' hQlo hQhi
  have hx4 : 4 ≤ x := hx0.trans hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQpos : 0 < Q' :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hlogpos r) hQlo
  have hfixed := hcore x hx g hg hsupp M H Z hMHZ Q' hQlo hQhi
  have hsum := leaf_sum_ricci_sum_le_card_mul
    ((Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)))
    (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive))
    (fun f χ => ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
      (M f χ) χ (Z f χ) (H f χ)‖)
    (K * x ^ θ / Real.log x ^ (A + 5)) hfixed
  have hcard := leaf_sum_ricci_modulus_card Q' hQpos.le
  have hC : 0 ≤ K * x ^ θ / Real.log x ^ (A + 5) :=
    (div_pos (mul_pos hK (Real.rpow_pos_of_pos hxpos θ))
      (Real.rpow_pos_of_pos hlogpos (A + 5))).le
  calc
    _ ≤ (((Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ))).card : ℝ) *
        (K * x ^ θ / Real.log x ^ (A + 5)) := hsum
    _ ≤ (2 * Q') * (K * x ^ θ / Real.log x ^ (A + 5)) :=
      mul_le_mul_of_nonneg_right hcard hC
    _ = 2 * K * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring

end LeanLab.Cai2002
