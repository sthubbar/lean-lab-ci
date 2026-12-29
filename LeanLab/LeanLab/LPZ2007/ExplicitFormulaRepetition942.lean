import LeanLab.LPZ2007.Gamma373

/-!
The distinction between membership and multiplicity in the explicit
formula family. AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The zero-family membership hypothesis on its own cannot bound the
number of indexed zeros. Once the exceptional set is nonempty, any
one member can be repeated arbitrarily often. This checks why the
set count in the Jutila input on page 5 cannot be applied to the indexed
family of Lemma 4.1 without a multiplicity condition. -/
theorem explicit_formula_membership_allows_repetition {X H T P : ℝ}
    (w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) (hw : w ∈ EZero X H T P) (M : ℕ) :
    ∃ (K : ℕ) (r : Fin (K + 1) → ℕ)
      (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
      M < K ∧ r 0 = 1 ∧ χ 0 = 1 ∧ ρ 0 = 1 ∧
      (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈ EZero X H T P) := by
  let K := M + 1
  let F (i : Fin (K + 1)) : Σ q : ℕ, DirichletCharacter ℂ q × ℂ :=
    if i = 0 then ⟨1, 1, 1⟩ else w
  refine ⟨K, (fun i ↦ (F i).1), (fun i ↦ (F i).2.1), (fun i ↦ (F i).2.2),
    Nat.lt_succ_self M, ?_, ?_, ?_, ?_⟩
  · simp [F]
  · rfl
  · simp [F]
  · intro i hi
    have hF : F i = w := ite_eq_right hi
    change F i ∈ EZero X H T P
    rw [hF]
    exact hw

/-- If the nonprincipal pair coefficients meet the small coefficient
bound, their full contribution is bounded by the number of indexed
pairs times the uniform gamma bound. This is the bookkeeping step
between Lemma 4.1 and Corollary 4.2 on P0045 pages 5 and 6. -/
theorem explicit_formula_model_small_pairs942 {K n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (ρ : Fin (K + 1) → ℂ) (Sg : Fin (K + 1) → Fin (K + 1) → ℂ)
    (hρ₀ : ρ 0 = 1) (hS₀ : Sg 0 0 = sing n)
    (hstrip : ∀ i, (1 / 2 : ℝ) ≤ (ρ i).re ∧ (ρ i).re ≤ 1)
    (hsmall : ∀ i j, i ≠ 0 ∨ j ≠ 0 → ‖Sg i j‖ ≤ ε) :
    ‖(∑ i, ∑ j, Sg i j * Aw i * Aw j *
        (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
        (n : ℂ) ^ (ρ i + ρ j - 1)) - (n : ℂ) * sing n‖ ≤
      ((K + 1 : ℕ) : ℝ) ^ 2 * (ε * (Real.pi * n)) := by
  classical
  let ι := Fin (K + 1)
  let P : ι × ι := (0, 0)
  let f (i j : ι) : ℂ := Sg i j * Aw i * Aw j *
    (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
      (n : ℂ) ^ (ρ i + ρ j - 1)
  let F (p : ι × ι) := f p.1 p.2
  let S := (Finset.univ : Finset (ι × ι)).erase P
  have hP : F P = (n : ℂ) * sing n := by
    dsimp only [F, f, P]
    rw [hρ₀, hS₀]
    norm_num [Aw, Complex.Gamma_nat_eq_factorial, Complex.cpow_one]
    ring
  have hsum : (∑ i, ∑ j, f i j) - (n : ℂ) * sing n = ∑ p ∈ S, F p := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset (ι × ι)) F (Finset.mem_univ P)
    change (∑ p ∈ S, F p) + F P = ∑ p, F p at hh
    rw [hP, Fintype.sum_prod_type] at hh
    exact (eq_sub_of_add_eq hh).symm
  change ‖(∑ i, ∑ j, f i j) - (n : ℂ) * sing n‖ ≤ _
  rw [hsum]
  have hAw (i : ι) : ‖Aw i‖ = 1 := by
    by_cases hi : i = 0 <;> simp [Aw, hi]
  have hnorm (p : ι × ι) (hp : p ∈ S) : ‖F p‖ ≤ ε * (Real.pi * n) := by
    have hp₀ := (Finset.mem_erase.mp hp).1
    have hp' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hp₀ (Prod.ext h.1 h.2)
    have hρ := hstrip p.1
    have hσ := hstrip p.2
    have hGamma := Gamma373.gamma_power_le hρ.1 hσ.1 hρ.2 hσ.2
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    dsimp only [F, f]
    rw [mul_assoc (Sg p.1 p.2 * Aw p.1 * Aw p.2), norm_mul, norm_mul, norm_mul,
      hAw, hAw, mul_one, mul_one]
    exact mul_le_mul (hsmall _ _ hp') hGamma (norm_nonneg _) hε
  calc
    _ ≤ ∑ p ∈ S, ‖F p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, ε * (Real.pi * n) := Finset.sum_le_sum hnorm
    _ = (S.card : ℝ) * (ε * (Real.pi * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp [ι, Fintype.card_prod, pow_two])

open Classical in
/-- CONDITIONAL on the Jutila distinct zero count and a uniform bound
on every fiber. This is the finite counting step for the indexed
family in P0045 page 5 Lemma 4.1. -/
theorem explicit_formula_family_count_of_fibers942 (hcount : JutilaBound)
    (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) (D : ℕ) :
    ∃ M : ℕ, ∃ X₀ : ℝ, ∀ X P : ℝ, X₀ ≤ X → PRange X P →
      ∀ (K : ℕ) (w : Fin (K + 1) → Σ q : ℕ, DirichletCharacter ℂ q × ℂ),
        (∀ i, i ≠ 0 → w i ∈ EZero X H T P) →
        (∀ v ∈ EZero X H T P,
          ((Finset.univ.erase (0 : Fin (K + 1))).filter (fun i ↦ w i = v)).card ≤ D) →
        K ≤ M := by
  obtain ⟨C, hC⟩ := hcount
  obtain ⟨Xd, hXd⟩ := hC H T hH hT
  have hTevent : ∀ᶠ X : ℝ in Filter.atTop, T ≤ X ^ (0.4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop T
  obtain ⟨Xr, hXr⟩ := Filter.eventually_atTop.mp hTevent
  refine ⟨⌈(D : ℝ) * C * Real.exp (4 * H)⌉₊, max 1 (max Xd Xr), ?_⟩
  intro X P hX hp K w hw hD
  have hX₁ := (le_max_left 1 _).trans hX
  have hXb := (le_max_right 1 _).trans hX
  have hTP : T ≤ P := (hXr X ((le_max_right _ _).trans hXb)).trans hp.1
  have hPX : P ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hp.2.trans (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
  obtain ⟨hfin, hbound⟩ := hXd X P ((le_max_left _ _).trans hXb) hTP hPX
  let S := Finset.univ.erase (0 : Fin (K + 1))
  let U := hfin.toFinset
  have hS : S.card = K := by simp [S]
  have hwU (i : Fin (K + 1)) (hi : i ∈ S) : w i ∈ U :=
    by simpa [U] using hw i (Finset.mem_erase.mp hi).1
  have hU : (U.card : ℝ) ≤ C * Real.exp (4 * H) := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  have hK : K ≤ U.card * D := by
    calc
      _ = S.card := hS.symm
      _ = ∑ v ∈ U, (S.filter (fun i ↦ w i = v)).card := Finset.card_eq_sum_card_fiberwise hwU
      _ ≤ ∑ _v ∈ U, D := Finset.sum_le_sum fun v hv ↦ hD v (by simpa [U] using hv)
      _ = _ := by simp
  have hreal : (K : ℝ) ≤ (D : ℝ) * C * Real.exp (4 * H) := by
    calc
      (K : ℝ) ≤ (U.card : ℝ) * D := by exact_mod_cast hK
      _ ≤ (C * Real.exp (4 * H)) * D := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
      _ = _ := by ring
  exact_mod_cast hreal.trans (Nat.le_ceil _)

end LeanLab.LPZ2007
