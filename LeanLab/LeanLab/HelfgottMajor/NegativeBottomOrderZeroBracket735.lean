import LeanLab.HelfgottMajor.ZeroCount1623

/-!
Sign changes for the completed Dirichlet L function on the critical line.
The normalization follows Helfgott Part I page 81, displays 3.81 to 3.83.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Complex
open scoped ComplexConjugate

/-- The functional equation and a change of sign of the real part of the adjusted completed
L function yield a zero on the critical line between the two sample heights. The completed
function differs from the one in display 3.82 by a positive scalar for an odd character. -/
theorem critical_line_zero_of_completed_re_signs {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    {a b : ℝ} (hab : a ≤ b) :
    let s (t : ℝ) : ℂ := 1 / 2 + t * I
    let W (t : ℝ) : ℂ := (q : ℂ) ^ ((s t - 1 / 2) / 2) * χ.completedLFunction (s t)
    (W a).re < 0 → 0 < (W b).re → ∃ t ∈ Set.Icc a b, χ.LFunction (s t) = 0 := by
  let s (t : ℝ) : ℂ := 1 / 2 + t * I
  let A (t : ℝ) : ℂ := (q : ℂ) ^ ((s t - 1 / 2) / 2)
  let W (t : ℝ) : ℂ := A t * χ.completedLFunction (s t)
  change (W a).re < 0 → 0 < (W b).re → ∃ t ∈ Set.Icc a b, χ.LFunction (s t) = 0
  intro ha hb
  have hsre (t : ℝ) : (s t).re = 1 / 2 := by norm_num [s, Complex.mul_re]
  have hconj (t : ℝ) : 1 - conj (s t) = s t := by
    apply Complex.ext <;> simp [s]
    ring
  have hs₀ (t : ℝ) : s t ≠ 0 := by
    intro h
    have := hsre t
    rw [h] at this
    norm_num at this
  have hs₁ (t : ℝ) : s t ≠ 1 := by
    intro h
    have := hsre t
    rw [h] at this
    norm_num at this
  have hodd_inv : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [← ZeroCount1623.conj_chi, show χ (-1) = -1 from hodd, map_neg, map_one]
  have hγ (t : ℝ) : Complex.Gammaℝ (s t + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp [hsre]
    norm_num
  have hcompleted (t : ℝ) : χ.completedLFunction (s t) =
      χ.LFunction (s t) * Complex.Gammaℝ (s t + 1) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inl (hs₀ t)),
      hodd.gammaFactor_def, div_mul_cancel₀ _ (hγ t)]
  have hcompleted_inv (t : ℝ) : DirichletCharacter.completedLFunction χ⁻¹ (conj (s t)) =
      conj (χ.completedLFunction (s t)) := by
    have hc₀ : conj (s t) ≠ 0 := by simpa using (map_ne_zero conj).mpr (hs₀ t)
    have hγ' : Gammaℝ (conj (s t) + 1) ≠ 0 := by
      rw [← map_one conj, ← map_add, Gammaℝ_conj]
      exact (map_ne_zero conj).mpr (hγ t)
    rw [hcompleted, map_mul, ← ZeroCount1623.LFunction_inv_conj χ (hs₁ t),
      ← Gammaℝ_conj, map_add conj (s t) 1, map_one conj,
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ _ (Or.inl hc₀),
      hodd_inv.gammaFactor_def, div_mul_cancel₀ _ hγ']
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hAconj (t : ℝ) : conj (A t) = (q : ℂ) ^ ((conj (s t) - 1 / 2) / 2) := by
    have harg : (q : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Ne.symm Real.pi_ne_zero
    dsimp only [A]
    simpa only [map_natCast, map_div₀, map_sub, map_one, map_ofNat] using
      (Complex.cpow_conj (q : ℂ) ((s t - 1 / 2) / 2) harg).symm
  have hAphase (t : ℝ) : A t * (q : ℂ) ^ (conj (s t) - 1 / 2) = conj (A t) := by
    rw [hAconj]
    dsimp only [A]
    rw [← cpow_add _ _ hq]
    congr 1
    linear_combination -(1 / 2 : ℂ) * hconj t
  have hW (t : ℝ) : W t = χ.rootNumber * conj (W t) := by
    have he := hprim.completedLFunction_one_sub (conj (s t))
    rw [hconj, hcompleted_inv] at he
    calc
      W t = A t * ((q : ℂ) ^ (conj (s t) - 1 / 2) * χ.rootNumber *
          conj (χ.completedLFunction (s t))) := congrArg (A t * ·) he
      _ = χ.rootNumber * conj (W t) := by
        simp only [W, map_mul, ← mul_assoc, hAphase]
        ring
  have hε : 1 + χ.rootNumber ≠ 0 := by
    intro hzero
    have hroot : χ.rootNumber = -1 := by linear_combination hzero
    have he := congrArg Complex.re (hW a)
    rw [hroot, neg_one_mul, neg_re, conj_re] at he
    linarith
  have hscont : Continuous s := by dsimp only [s]; fun_prop
  have hAcont : Continuous A := by
    have hpow := continuous_const_cpow' hq
    exact hpow.comp (by fun_prop : Continuous (fun t : ℝ => (s t - 1 / 2) / 2))
  have hLcont : Continuous (fun t => χ.completedLFunction (s t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (χ.differentiableAt_completedLFunction _ (Or.inl (hs₀ t))
      (Or.inl (hs₁ t))).continuousAt.comp hscont.continuousAt
  have hc : Continuous fun t => (W t).re := Complex.continuous_re.comp (hAcont.mul hLcont)
  obtain ⟨t, ht, hre⟩ := intermediate_value_Icc hab hc.continuousOn
    (show 0 ∈ Set.Icc (W a).re (W b).re from ⟨ha.le, hb.le⟩)
  change (W t).re = 0 at hre
  have hanti : conj (W t) = -W t := by
    apply Complex.ext <;> simp [hre]
  have hzero : (1 + χ.rootNumber) * W t = 0 := by
    have hw := hW t
    rw [hanti] at hw
    linear_combination hw
  have hWt := (mul_eq_zero.mp hzero).resolve_left hε
  have hL : χ.completedLFunction (s t) = 0 :=
    (mul_eq_zero.mp hWt).resolve_left (cpow_ne_zero_iff.mpr (Or.inl hq))
  refine ⟨t, ht, ?_⟩
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inl (hs₀ t)), hL, zero_div]

end LeanLab.HelfgottMajor
