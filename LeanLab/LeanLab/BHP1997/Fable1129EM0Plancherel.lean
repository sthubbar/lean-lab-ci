/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-plancherel, layer 4, stacked on em0-cut layer 3.
PROOF of `Fable1129EM0Cut.leaf_plancherel_cauchy`, the whole line Plancherel identity for the
weight of display 5.1 of page 43 of P0069 Baker Harman Pintz 1997. The identity is a standard
one used by the lab cut argument and is not printed in the paper.

* `fourier_two_sided_exp`: `∫ exp(i b u) exp(-T |u|) du = 2 T / (T^2 + b^2)`, two half lines.
* `cauchy_fourier`: `∫ exp(i a t) / (T^2 + t^2) dt = (π / T) exp(-T |a|)`, the Fourier transform
  of the Cauchy kernel, by Fourier inversion `Continuous.fourierInv_fourier_eq` of Mathlib.
  Reference: Stein and Shakarchi, Fourier Analysis, Chapter 5, the Poisson kernel pair.
* `leaf_plancherel_cauchy_closed`: the leaf, with a `type_of%` twin at the end.

No new definition and no open leaf. AI wrote the Lean code. Binary Goldbach is open; nothing here
changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Cut

namespace LeanLab.BHP1997.Fable1129EM0Plancherel
open Complex MeasureTheory
open scoped BigOperators FourierTransform

/-- The Fourier transform of the two sided exponential: for `T > 0` and real b,
`∫ exp(i b u) exp(-T |u|) du = 2 T / (T^2 + b^2)`, and the integrand is integrable.
Standard; Stein and Shakarchi, Fourier Analysis, Chapter 5. -/
theorem fourier_two_sided_exp {T : ℝ} (hT : 0 < T) (b : ℝ) :
    (∫ u : ℝ, cexp (((b : ℂ) * I) * (u : ℂ)) * ((Real.exp (-T * |u|) : ℝ) : ℂ)) =
        2 * (T : ℂ) / ((T : ℂ) ^ 2 + (b : ℂ) ^ 2) ∧
      Integrable (fun u : ℝ => cexp (((b : ℂ) * I) * (u : ℂ)) *
        ((Real.exp (-T * |u|) : ℝ) : ℂ)) := by
  have hIoi : ∀ u ∈ Set.Ioi (0 : ℝ), cexp (((b : ℂ) * I) * (u : ℂ)) *
      ((Real.exp (-T * |u|) : ℝ) : ℂ) = cexp (((b : ℂ) * I - T) * (u : ℂ)) := by
    intro u hu
    rw [abs_of_pos (Set.mem_Ioi.mp hu), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hIic : ∀ u ∈ Set.Iic (0 : ℝ), cexp (((b : ℂ) * I) * (u : ℂ)) *
      ((Real.exp (-T * |u|) : ℝ) : ℂ) = cexp (((b : ℂ) * I + T) * (u : ℂ)) := by
    intro u hu
    rw [abs_of_nonpos (Set.mem_Iic.mp hu), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha1 : ((b : ℂ) * I - T).re < 0 := by simp [hT]
  have ha2 : 0 < ((b : ℂ) * I + T).re := by simp [hT]
  have hr : IntegrableOn (fun u : ℝ => cexp (((b : ℂ) * I) * (u : ℂ)) *
      ((Real.exp (-T * |u|) : ℝ) : ℂ)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi ha1 0).congr_fun (fun u hu => (hIoi u hu).symm)
      measurableSet_Ioi
  have hl : IntegrableOn (fun u : ℝ => cexp (((b : ℂ) * I) * (u : ℂ)) *
      ((Real.exp (-T * |u|) : ℝ) : ℂ)) (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha2 0).congr_fun (fun u hu => (hIic u hu).symm)
      measurableSet_Iic
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_Iic_add_Ioi hl hr, setIntegral_congr_fun measurableSet_Iic hIic,
      setIntegral_congr_fun measurableSet_Ioi hIoi, integral_exp_mul_complex_Iic ha2,
      integral_exp_mul_complex_Ioi ha1]
    have h1 : ((b : ℂ) * I + T) ≠ 0 := fun h => by rw [h] at ha2; simp at ha2
    have h2 : ((b : ℂ) * I - T) ≠ 0 := fun h => by rw [h] at ha1; simp at ha1
    have h3 : ((T : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
      norm_cast
      positivity
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    ring_nf
    simp only [I_sq]
    ring
  · rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hl.union hr

/-- The Fourier transform of the Cauchy kernel: for `T > 0` and real a,
`∫ exp(i a t) / (T^2 + t^2) dt = (π / T) exp(-T |a|)`. By Fourier inversion applied to the two
sided exponential. Standard; Stein and Shakarchi, Fourier Analysis, Chapter 5. -/
theorem cauchy_fourier {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ t : ℝ, cexp (((a * t : ℝ) : ℂ) * I) / ((T : ℂ) ^ 2 + (t : ℂ) ^ 2)) =
      ((Real.pi / T * Real.exp (-T * |a|) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun u => ((Real.exp (-T * |u|) : ℝ) : ℂ) with hfdef
  have hF : ∀ w : ℝ, 𝓕 f w = 2 * (T : ℂ) / ((T : ℂ) ^ 2 + ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h := (fourier_two_sided_exp hT (-(2 * Real.pi * w))).1
    have e : ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 = ((-(2 * Real.pi * w) : ℝ) : ℂ) ^ 2 := by
      push_cast; ring
    rw [e, ← h]
    congr 1
    ext v
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hf : Integrable f := by
    refine (fourier_two_sided_exp hT 0).2.congr (Filter.Eventually.of_forall fun u => ?_)
    simp [hfdef]
  have hcont : Continuous f := by
    simp only [hfdef]
    fun_prop
  have hFint : Integrable (𝓕 f) := by
    have h : Integrable (fun w : ℝ => 2 / T * (1 + ((2 * Real.pi / T) * w) ^ 2)⁻¹) :=
      (integrable_inv_one_add_mul_sq (b := 2 * Real.pi / T) (by positivity)).const_mul _
    have e : 𝓕 f = fun w : ℝ => ((2 / T * (1 + ((2 * Real.pi / T) * w) ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext w
      rw [hF]
      have : (2 * T / (T ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) =
          2 / T * (1 + ((2 * Real.pi / T) * w) ^ 2)⁻¹ := by
        have : 0 < T ^ 2 + (2 * Real.pi * w) ^ 2 := by positivity
        field_simp
      rw [← this]
      push_cast
      ring
    rw [e]
    exact h.ofReal
  have hinv := congrFun (hcont.fourierInv_fourier_eq hf hFint) a
  rw [Real.fourierInv_eq'] at hinv
  simp only [hF, smul_eq_mul] at hinv
  have h2 := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (((a * t : ℝ) : ℂ) * I) / ((T : ℂ) ^ 2 + (t : ℂ) ^ 2)) (2 * Real.pi)
  have h3 : (∫ v : ℝ, cexp (↑(2 * Real.pi * inner ℝ v a) * I) *
      (2 * (T : ℂ) / ((T : ℂ) ^ 2 + ((2 * Real.pi * v : ℝ) : ℂ) ^ 2))) =
      2 * (T : ℂ) * ∫ v : ℝ, cexp (((a * (2 * Real.pi * v) : ℝ) : ℂ) * I) /
        ((T : ℂ) ^ 2 + ((2 * Real.pi * v : ℝ) : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    congr 1
    ext v
    have : (2 * Real.pi * inner ℝ v a : ℝ) = a * (2 * Real.pi * v) := by
      simp; ring
    rw [this]
    ring
  rw [h3, h2] at hinv
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi)] at hinv
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [Complex.real_smul] at hinv
  generalize (∫ t : ℝ, cexp (((a * t : ℝ) : ℂ) * I) / ((T : ℂ) ^ 2 + (t : ℂ) ^ 2)) = J at hinv ⊢
  have : J = (Real.pi : ℂ) / T * f a := by
    rw [← hinv]
    push_cast
    field_simp
  rw [this]
  simp only [hfdef]
  push_cast
  ring

/-- Each term of the expanded square is integrable against the Cauchy weight. -/
theorem cauchy_term_integrable {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Integrable (fun t : ℝ => cexp (((a * t : ℝ) : ℂ) * I) / ((T : ℂ) ^ 2 + (t : ℂ) ^ 2)) := by
  by_contra h
  have h1 := cauchy_fourier hT a
  rw [integral_undef h] at h1
  have h2 : (0 : ℝ) < Real.pi / T * Real.exp (-T * |a|) := by positivity
  have h3 : (0 : ℝ) = Real.pi / T * Real.exp (-T * |a|) := by exact_mod_cast h1
  linarith

/-- For a positive integer m and real t, `m^(1/2 + it) = sqrt m · exp(i t log m)`. -/
theorem natCast_cpow_half_add (m : ℕ) (hm : m ≠ 0) (t : ℝ) :
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      (Real.sqrt m : ℂ) * cexp (((t * Real.log m : ℝ) : ℂ) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [Complex.cpow_add _ _ hm0]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg m)]
    simp
  · rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.natCast_log]
    congr 1
    push_cast
    ring

/-- Whole line Plancherel for the weight of display 5.1 of page 43, a standard identity used by
the lab cut argument, not printed in P0069 Baker Harman Pintz 1997. PROVED; this closes
`Fable1129EM0Cut.leaf_plancherel_cauchy`. -/
theorem leaf_plancherel_cauchy_closed (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) =
      Real.pi / T * ∑ m ∈ s, ∑ n ∈ s,
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) := by
  set A : ℕ → ℂ := fun m => (c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ) with hA
  have hS : ∀ t : ℝ, (∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ s, A m * cexp (((-(t * Real.log m) : ℝ) : ℂ) * I) := by
    intro t
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [natCast_cpow_half_add m (hs m hm) t, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      div_mul_eq_div_div, div_eq_mul_inv]
  have hpt : ∀ t : ℝ, ((‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, A m * (starRingEnd ℂ) (A n) *
        (cexp ((((Real.log n - Real.log m) * t : ℝ) : ℂ) * I) /
          ((T : ℂ) ^ 2 + (t : ℂ) ^ 2)) := by
    intro t
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [Complex.ofReal_div]
    congr 1
    · rw [Complex.ofReal_pow, ← Complex.mul_conj', hS t, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : cexp ((((Real.log n - Real.log m) * t : ℝ) : ℂ) * I) =
          cexp (((-(t * Real.log m) : ℝ) : ℂ) * I) *
            cexp (((-(t * Real.log n) : ℝ) : ℂ) * -I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    · push_cast
      ring
  have key : ((∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, A m * (starRingEnd ℂ) (A n) *
        ((Real.pi / T * Real.exp (-T * |Real.log n - Real.log m|) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    have hI : ∀ m n : ℕ, Integrable (fun t : ℝ => A m * (starRingEnd ℂ) (A n) *
        (cexp ((((Real.log n - Real.log m) * t : ℝ) : ℂ) * I) /
          ((T : ℂ) ^ 2 + (t : ℂ) ^ 2))) := fun m n =>
      (cauchy_term_integrable hT (Real.log n - Real.log m)).const_mul _
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hI m n))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum _ (fun n _ => hI m n)]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_const_mul, cauchy_fourier hT]
  have key2 := congrArg Complex.re key
  rw [Complex.ofReal_re] at key2
  rw [key2, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hAA : A m * (starRingEnd ℂ) (A n) =
      ((c m * c n / (Real.sqrt m * Real.sqrt n) : ℝ) : ℂ) *
        (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))) := by
    simp only [hA, map_div₀, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [Complex.re_mul_ofReal, hAA, Complex.re_ofReal_mul, abs_sub_comm]
  ring

example : type_of% @leaf_plancherel_cauchy_closed =
    type_of% @LeanLab.BHP1997.Fable1129EM0Cut.leaf_plancherel_cauchy := rfl

end LeanLab.BHP1997.Fable1129EM0Plancherel
