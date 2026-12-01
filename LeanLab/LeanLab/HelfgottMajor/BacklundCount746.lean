import LeanLab.HelfgottMajor.XiRect746
import LeanLab.HelfgottMajor.ThetaStirling746

/-!
The Backlund count and weak Stirling estimate from Helfgott Part I pages 72 and 73.
The proof uses the existing contour integral lemmas and the checked xi factorization.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open Complex
open ZeroCount1623 BookZeroS1127 BookZeroS1127b
open SplitS1Backlund362 SplitS1BacklundK1 SplitS1BacklundK1Rect

/-- The positive ordinate sum of zero orders equals the one-sided book count off ordinates.
Helfgott Part I page 72. -/
private theorem rect_count_wired (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) (Z : Finset ℂ)
    (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) :
    ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) = bookCount χ T := by
  have hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 := by
    intro ρ hz h0 h1 him
    apply zeta_ne_zero_of_real_wired h0 h1
    have : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [← this]
    exact hz
  have hset : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = Z := by
    ext ρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, hZ]
    simp only [stripZeros, Set.mem_ofPred_eq, DirichletCharacter.LFunction_modOne_eq]
    constructor
    · rintro ⟨⟨hz, h0, h1, habs⟩, him⟩
      have hne := hreal ρ hz h0 h1
      have hneT := hord ρ hz h0 h1
      have hle : ρ.im ≤ T := (le_abs_self _).trans habs
      exact ⟨hz, h0, h1, lt_of_le_of_ne him (Ne.symm hne), lt_of_le_of_ne hle hneT⟩
    · rintro ⟨hz, h0, h1, him, hTl⟩
      exact ⟨⟨hz, h0, h1, by rw [abs_of_pos him]; exact hTl.le⟩, him.le⟩
  unfold bookCount
  rw [hset]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, h1, him, hTl⟩ := (hZ ρ).1 hρ
  have hw : halfWeight T ρ.im = 1 := by
    unfold halfWeight
    rw [ite_eq_right]
    rintro (h | h) <;> linarith
  rw [hw, one_mul]
  simp only [mult, DirichletCharacter.LFunction_modOne_eq]

/-- The imaginary rectangle integral counts the zeros with multiplicity. Helfgott Part I page 72. -/
theorem backlund_K1_rect_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    2 * Real.pi * bookCount χ T =
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im := by
  obtain ⟨Z, hZ, U, hU, hRU, h, hh, hh0, hfac⟩ := xi_rect_factor_wired hT hord
  have hZ' : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨-, a, b, c, d⟩ := (hZ ρ).1 hρ
    exact ⟨by linarith, by linarith, c, d⟩
  rw [xi_rect_logDeriv_split hT Z (fun ρ => analyticOrderNatAt riemannZeta ρ) hZ' U hU hRU h hh
    hh0 hfac, rect_cauchy_logDeriv T (by linarith) U hU hRU h hh hh0, add_zero]
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ((∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) - ρ)) +
        (∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I - ρ)) * I) -
        (∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) + (T : ℂ) * I - ρ)) -
        ∫ t in (0 : ℝ)..T, (1 / (-1 + (t : ℂ) * I - ρ)) * I) =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (2 * Real.pi * I) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a, b, c, d⟩ := hZ' ρ hρ
    rw [rect_inv_sub T ρ a b c d]
  rw [hsum, ← Finset.sum_mul, ← rect_count_wired χ hord Z hZ, ← Nat.cast_sum, ← Nat.cast_sum]
  simp [Complex.mul_im]
  ring

/-- The right half of the upper counting rectangle contributes pi times the count.
Helfgott Part I pages 72 and 73. -/
theorem backlund_K1_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  have h1 := backlund_K1_rect_wired χ hT hord
  have h2 := backlund_K1_sym hT hord
  linarith

/-- The exact Backlund count identity off ordinates. Helfgott Part I pages 72 and 73. -/
theorem backlund_362_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    bookCount χ T = rsTheta T / Real.pi + 1 + zetaS T := by
  have hT0 : 0 < T := by linarith
  have hv : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
    intro t
    refine ⟨by simp, ?_, riemannZeta_ne_zero_of_one_le_re (by simp)⟩
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  have hh : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
      ((σ : ℂ) + (T : ℂ) * I) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    have hre : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
    refine ⟨by rw [hre]; linarith [hσ.1], ?_, ?_⟩
    · intro h
      have h' := congrArg Complex.im h
      rw [him] at h'
      simp at h'
      linarith
    · by_cases h1 : 1 ≤ σ
      · exact riemannZeta_ne_zero_of_one_le_re (by rw [hre]; exact h1)
      · intro hz
        exact hord _ hz (by rw [hre]; linarith [hσ.1]) (by rw [hre]; linarith) him
  have hpt : ∀ s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0},
      logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
        Gamma (s / 2) * riemannZeta s) s =
      1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma (s / 2) +
        logDeriv riemannZeta s := by
    intro s hs
    rw [backlund_K2 hs.1 hs.2.1 hs.2.2]
    ring
  have e1 : (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) =
      ∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I) + 1 / (2 + (t : ℂ) * I - 1) +
        -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma ((2 + (t : ℂ) * I) / 2) +
          logDeriv riemannZeta (2 + (t : ℂ) * I)) * I := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [hpt _ (hv t)]
  have e2 : (∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) =
      ∫ σ in (1 / 2 : ℝ)..2, (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1) +
        -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) +
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw [hpt _ (hh σ hσ)]
  have cAC : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2)
      {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := cont_A.add cont_C
  have cACB : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2 +
      1 / 2 * logDeriv Gamma (s / 2)) {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} :=
    cAC.add cont_B
  have l3 := path_add cACB cont_D T hv hh
  have l2 := path_add cAC cont_B T hv hh
  have l1 := path_add cont_A cont_C T hv hh
  beta_reduce at l1 l2 l3
  have hK1 := backlund_K1_wired χ hT hord
  rw [e1, e2, l3, l2, l1] at hK1
  simp only [Complex.add_im] at hK1
  rw [backlund_K3 hT0, backlund_K4 T, backlund_K5 hT0] at hK1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : Real.pi * bookCount χ T = Real.pi * (rsTheta T / Real.pi + 1 + zetaS T) := by
    rw [hK1, rsTheta, zetaS]
    generalize (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) = A
    generalize ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
      ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) = B
    field_simp
    ring
  exact mul_left_cancel₀ hpi key

/-- Off ordinates the loose version of the estimate in Helfgott Part I page 73
holds with its stated constants, with the reciprocal height term included in the error. -/
theorem book_362_weak_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 :=
  book_362_weak_of_count_identity χ hT (backlund_362_wired χ hT hord)

example : type_of% @backlund_K1_rect_wired = type_of% @backlund_K1_rect := rfl
example : type_of% @backlund_K1_wired = type_of% @backlund_K1 := rfl
example : type_of% @backlund_362_wired = type_of% @backlund_362 := rfl
example : type_of% @book_362_weak_wired = type_of% @book_362_weak := rfl

#print axioms rect_count_wired

end LeanLab.HelfgottMajor.Backlund746
