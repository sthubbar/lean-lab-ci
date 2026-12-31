import LeanLab.BHP1997.Fable1129EM0Count

/-!
P0069 pages 19, 43 and 44. Complex conjugation gives the same weighted
moment on the two opposite height bands for real coefficients.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Recut941

open Classical Complex Filter Set Fable1129EM0Count
open scoped ComplexConjugate Topology

/-- For a nonprincipal character, evaluating the L function at the conjugate
point and inverse character conjugates its value. This preserves the zero
condition on page 19. -/
theorem LFunction_inverse_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  let f := DirichletCharacter.LFunction χ⁻¹
  let g := conj ∘ DirichletCharacter.LFunction χ ∘ conj
  have hf : Differentiable ℂ f :=
    DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hχ)
  have hg : Differentiable ℂ g := fun z =>
    differentiableAt_conj_conj_iff.mpr (DirichletCharacter.differentiable_LFunction hχ (conj z))
  have he : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    change 1 < z.re at hz
    change DirichletCharacter.LFunction χ⁻¹ z =
      conj (DirichletCharacter.LFunction χ (conj z))
    rw [DirichletCharacter.LFunction_eq_LSeries _ hz,
      DirichletCharacter.LFunction_eq_LSeries _ (by simpa using hz)]
    simp only [LSeries, Complex.conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    simp only [LSeries.term_of_ne_zero hn, map_div₀]
    have hpow : (n : ℂ) ^ z = conj ((n : ℂ) ^ conj z) := by
      simpa only [map_natCast] using Complex.conj_cpow (n : ℂ) z
        (by simpa only [Complex.natCast_arg] using Real.pi_ne_zero.symm)
    rw [← hpow]
    change χ⁻¹ (n : ZMod q) / (n : ℂ) ^ z =
      conj (χ (n : ZMod q)) / (n : ℂ) ^ z
    exact congrArg (fun w : ℂ => w / (n : ℂ) ^ z) (MulChar.star_apply' χ (n : ZMod q)).symm
  have hf' : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hg' : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hs := congrFun (hf'.eq_of_eventuallyEq hg' he) (conj s)
  simpa only [f, g, Function.comp_apply, starRingEnd_apply, star_star] using hs

open scoped BigOperators

/-- The kernel of display 5.1 on page 43 is even in height. For real
coefficients, conjugation exchanges the negative height integrand with the
positive height integrand at the inverse character. -/
theorem dirichlet_kernel_reflection {q : ℕ} (χ : DirichletCharacter ℂ q)
    (J : Finset ℕ) (a : ℕ → ℝ) (T t : ℝ) :
    ‖∑ m ∈ J, (a m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 / (T ^ 2 + (-t) ^ 2) =
    ‖∑ m ∈ J, (a m : ℂ) * χ⁻¹ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by
    norm_num [s, map_ofNat, map_mul, map_add, ofReal_neg, mul_neg, neg_mul]
  have hterm (m : ℕ) :
      (a m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ conj s =
      conj ((a m : ℂ) * χ⁻¹ (m : ZMod q) / (m : ℂ) ^ s) := by
    have hpow : (m : ℂ) ^ conj s = conj ((m : ℂ) ^ s) := by
      simpa only [map_natCast, starRingEnd_apply, star_star] using Complex.cpow_conj
        (m : ℂ) s (by simpa only [Complex.natCast_arg] using Real.pi_ne_zero.symm)
    have hχ : conj (χ⁻¹ (m : ZMod q)) = χ (m : ZMod q) := by
      have h := MulChar.star_apply' χ⁻¹ (m : ZMod q)
      change conj (χ⁻¹ (m : ZMod q)) = _ at h
      simpa only [inv_inv] using h
    rw [map_div₀, map_mul, Complex.conj_ofReal, hχ, hpow]
  rw [hs, neg_sq]
  simp_rw [hterm]
  rw [← map_sum, Complex.norm_conj]

/-- The page 19 exceptional set is invariant under inversion on
nonprincipal characters. -/
theorem inverse_mem_excSet_iff {ε x : ℝ} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ⁻¹ ∈ excSet ε x q ↔ χ ∈ excSet ε x q := by
  have hforward (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
      (hmem : ψ ∈ excSet ε x q) : ψ⁻¹ ∈ excSet ε x q := by
    unfold excSet at hmem ⊢
    rw [dite_eq_right (NeZero.ne q)] at hmem ⊢
    obtain ⟨ρ, hρ, hlo, hhi, ht⟩ := (Finset.mem_filter.mp hmem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, conj ρ, ?_, ?_, ?_, ?_⟩
    · simp [LFunction_inverse_conj hψ, hρ]
    · simpa only [conj_re] using hlo
    · simpa only [conj_re] using hhi
    · simpa only [conj_im, abs_neg] using ht
  exact ⟨fun h => by simpa only [inv_inv] using hforward χ⁻¹ (inv_ne_one.mpr hχ) h,
    hforward χ hχ⟩

/-- For real coefficients the two opposite height bands of display 5.1
on page 43 have equal integrals after summing outside the page 19 set
and omitting the principal character. -/
theorem outer_dirichlet_moment_reflect {ε x Y T : ℝ} {q : ℕ} [NeZero q]
    (J : Finset ℕ) (a : ℕ → ℝ) :
    let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
    let f (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      ‖∑ m ∈ J, (a m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
    (∑ χ ∈ F, ∫ t in (-Y)..(-T), f χ t) = ∑ χ ∈ F, ∫ t in T..Y, f χ t := by
  dsimp only
  let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖∑ m ∈ J, (a m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  change (∑ χ ∈ F, ∫ t in (-Y)..(-T), f χ t) = ∑ χ ∈ F, ∫ t in T..Y, f χ t
  apply Finset.sum_equiv (Equiv.inv (DirichletCharacter ℂ q))
  · intro χ
    change χ ∈ F ↔ χ⁻¹ ∈ F
    by_cases hχ : χ = 1
    · simp [F, hχ]
    · simp [F, hχ, inv_ne_one.mpr hχ, inverse_mem_excSet_iff hχ]
  · intro χ _
    change (∫ t in (-Y)..(-T), f χ t) = ∫ t in T..Y, f χ⁻¹ t
    have he : (∫ t in (-Y)..(-T), f χ t) = ∫ t in T..Y, f χ (-t) := by norm_num
    rw [he]
    apply intervalIntegral.integral_congr
    intro t _
    exact dirichlet_kernel_reflection χ J a T t

end LeanLab.BHP1997.Recut941
