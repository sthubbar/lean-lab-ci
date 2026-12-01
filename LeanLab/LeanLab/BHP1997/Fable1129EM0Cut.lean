/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-cut, layer 3, stacked on em0-split layer 2.
SPLIT of `Fable1129EM0Count.leaf_prefix51_rawLower`, P0069 Baker Harman Pintz 1997, page 43
display 5.1 and page 52.

The paper proves display 5.1 for the FULL sum over J. The prefix form, uniform in a sharp cut,
is a lab addition. This file derives the prefix form from the full form by the window route:

* `leaf_full51_rawLower`, LEAF, HARD: the page 52 sentence, display 5.1 for the raw b0 with
  the full sum over J, off `excSet`. This is what Lemmas 30 to 35 prove.
* `prefix_integrable`, PROVED: the 5.1 integrand is integrable on the whole line.
* `leaf_plancherel_cauchy`, LEAF, MEDIUM: whole line Plancherel, the weighted mean square is
  `π / T` times the double sum with the kernel `exp(-T |log m - log n|)`.
* `leaf_kernel_cut`, LEAF, MEDIUM: the double sum over a prefix is at most the double sum over
  the full set plus `T B^2 (48 N / T^3 + 2 / (N T))`; a positive mixture of triangle kernels
  with density `h T^2 exp(-T h)` and the windows across the cut.
* `window_cut_cost`: for one character, the weighted mean square of a prefix on `[-Y, Y]` is at
  most the whole line weighted mean square of the full polynomial plus
  `π B^2 (48 N / T^3 + 2 / (N T))`. No sorry of its own.
* `leaf_full_tail`, LEAF, MEDIUM: the part of the whole line integral of the full polynomial
  beyond height Y, summed over any set of characters mod q, is at most
  `16 π^3 B^2 (q / Y + N / Y^2)`. Gallagher 1970 Theorem 2 in the proved explicit form
  `Decomp513a.fixed_modulus_hybrid_mean_value` and a dyadic sum over heights.
* `leaf_cut_size`, LEAF, EASY: the size arithmetic, the two costs are below the target
  `C (Y / T2^2) L^(-A')` for large x, with B a bound for `rawLower` on J.
* `leaf_prefix51_rawLower_of_full`, the assembly, with the exact type of the parent leaf.
  No sorry of its own.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Count

namespace LeanLab.BHP1997.Fable1129EM0Cut
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count
open scoped BigOperators FourierTransform
open MeasureTheory FourierTransform

/-- LEAF: page 52 "We have proved (5.1) and (5.2) for b0(m)", display 5.1 on page 43, for the
raw b0 `rawLower` of page 51 with the FULL sum over J, no cut, over the characters outside the
page 19 set `excSet` other than `χ0`. P0069 Baker Harman Pintz 1997: this is the statement that
Lemmas 30 to 35 with the decomposition 5.15 prove. Class HARD. CONDITIONAL on the cited
Theorem 4 and Lemma 9. -/
theorem leaf_full51_rawLower (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- The integrand of display 5.1 of page 43 over any finite set of positive integers is
integrable on the whole line: it is continuous and at most `(Σ |c m|)^2 / (k^2 + t^2)`.
PROVED. -/
theorem prefix_integrable (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  have hcont := prefix_cont s hs q χ c hk
  have hmin : 0 < min 1 (k ^ 2) := lt_min one_pos (pow_pos hk 2)
  refine Integrable.mono' (g := fun t : ℝ => (∑ m ∈ s, |c m|) ^ 2 / min 1 (k ^ 2) *
    (1 + t ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hM0 : 0 ≤ ∑ m ∈ s, |c m| := Finset.sum_nonneg (fun m _ => abs_nonneg _)
  have hP : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ ∑ m ∈ s, |c m| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm0 : 0 < m := Nat.pos_of_ne_zero (hs m hm)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hpow : ‖(m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hm0]
      congr 1
      simp
    have hge : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    rw [norm_div, norm_mul, hpow, Complex.norm_real, Real.norm_eq_abs]
    have hχ : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    rw [div_le_iff₀ (by linarith)]
    calc |c m| * ‖χ (m : ZMod q)‖ ≤ |c m| * 1 :=
          mul_le_mul_of_nonneg_left hχ (abs_nonneg _)
      _ ≤ |c m| * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have hP2 : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ (∑ m ∈ s, |c m|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hP 2
  have hd : 0 < k ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
  have h1t : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)
  have hden : min 1 (k ^ 2) * (1 + t ^ 2) ≤ k ^ 2 + t ^ 2 := by
    have ha : min 1 (k ^ 2) ≤ 1 := min_le_left _ _
    have hb : min 1 (k ^ 2) ≤ k ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg t]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le),
    div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (1 + t ^ 2) (min 1 (k ^ 2)),
    div_le_div_iff₀ hd (mul_pos hmin h1t)]
  calc ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2))
      ≤ (∑ m ∈ s, |c m|) ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_right hP2 (mul_pos hmin h1t).le
    _ ≤ (∑ m ∈ s, |c m|) ^ 2 * (k ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)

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

/-- LEAF: whole line Plancherel for the weight of display 5.1 of page 43, a standard identity
used by the lab cut argument, not printed in P0069 Baker Harman Pintz 1997. For a finite set s
of positive integers, real coefficients c, a character χ and `T > 0`:
`∫ |Σ_m c_m χ(m) m^(-1/2-it)|^2 / (T^2 + t^2) dt =
(π / T) Σ_{m,n} c_m c_n Re(χ(m) conj χ(n)) (m n)^(-1/2) exp(-T |log m - log n|)`.
Proof plan: expand the square into a finite double sum of `a_m conj(a_n) exp(-it log(m/n))`,
integrate term by term with the Fourier transform of the Cauchy kernel,
`∫ exp(-itu) / (T^2 + t^2) dt = (π / T) exp(-T |u|)`, and note that the double sum is real by
the symmetry in m and n. Class MEDIUM. -/
theorem leaf_plancherel_cauchy (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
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


/- Proof plan for `leaf_kernel_cut`. With `a_m = c_m χ(m) m^(-1/2)`:
`exp(-T |u|) = ∫_0^∞ (1 - |u| / h)_+ h T^2 exp(-T h) dh`, and the triangle kernel is the
autocorrelation of a window of logarithmic length h, so the double sum is
`T^2 ∫_0^∞ exp(-T h) ∫ |Σ_{log m ∈ [v, v + h]} a_m|^2 dv dh`. For the prefix a window with no
member above the cut gives the same term as for s, a window with no member below gives zero,
and the windows across the cut fill a v range of length at most h and hold at most `2 N h + 1`
terms of the prefix, each of size at most `B / N^(1/2)`; then `(2 N h + 1)^2 ≤ 8 N^2 h^2 + 2`,
`∫ h^3 exp(-T h) dh = 6 / T^4` and `∫ h exp(-T h) dh = 1 / T^2`. -/
/-- LEAF: the cost of a sharp cut on the physical side, a lab step that P0069 Baker Harman
Pintz 1997 does not have. For real coefficients bounded by B on a set s of integers in
`(N, 2N]`, any character χ, `T > 0` and any cut i, the double sum with the kernel
`exp(-T |log m - log n|)` over the prefix is at most the double sum over s plus
`T B^2 (48 N / T^3 + 2 / (N T))`. Class MEDIUM. The proof plan is in the
comment above. -/
theorem leaf_kernel_cut (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B) (i : ℕ) :
    (∑ m ∈ s.filter (fun m => m ≤ i), ∑ n ∈ s.filter (fun m => m ≤ i),
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) ≤
      (∑ m ∈ s, ∑ n ∈ s,
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) +
      T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) := by
  sorry

/-- The cost of a sharp cut under display 5.1 of page 43, one character: the weighted mean
square of the prefix on `[-Y, Y]` is at most the whole line weighted mean square of the full
polynomial plus `π B^2 (48 N / T^3 + 2 / (N T))`. No sorry of its own; CONDITIONAL ON
`leaf_plancherel_cauchy` and `leaf_kernel_cut`. -/
theorem window_cut_cost (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T Y : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hT : 0 < T) (hY : 0 ≤ Y)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B) (i : ℕ) :
    (∫ t in (-Y)..Y, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) +
      Real.pi * B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)) := by
  have hs0 : ∀ m ∈ s, m ≠ 0 := by
    intro m hm h
    have h1 := (hs m hm).1
    rw [h] at h1
    simp at h1
    linarith
  have hs0' : ∀ m ∈ s.filter (fun m => m ≤ i), m ≠ 0 :=
    fun m hm => hs0 m (Finset.mem_filter.mp hm).1
  have hint := prefix_integrable (s.filter (fun m => m ≤ i)) hs0' q χ c hT
  have h1 : (∫ t in (-Y)..Y, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      ∫ t : ℝ, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun t =>
      div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [leaf_plancherel_cauchy (s.filter (fun m => m ≤ i)) hs0' q χ c hT] at h1
  rw [leaf_plancherel_cauchy s hs0 q χ c hT]
  have h2 := mul_le_mul_of_nonneg_left (leaf_kernel_cut q χ c s hN hB hT hs hc i)
    (div_pos Real.pi_pos hT).le
  have e : Real.pi / T * (T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)))) =
      Real.pi * B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)) := by
    field_simp
  rw [mul_add, e] at h2
  exact h1.trans h2

/- Proof plan for `leaf_full_tail`. each term is the integral
over `|t| > Y` and is not negative, so S may be taken to be all characters; bound the weight by
`1 / t^2`, cut into `2^k Y < |t| ≤ 2^(k+1) Y`, and apply Gallagher 1970 Theorem 2 in the proved
form `Decomp513a.fixed_modulus_hybrid_mean_value`, constant `2 π^3`, at each height
`2^(k+1) Y`, with `Σ |a_n|^2 ≤ 2 B^2`. The dyadic sum gives `4 π^3 B^2 (4 q / Y + 8 N / (3 Y^2))`. -/
/-- LEAF: the tail of display 5.1 of page 43 beyond height Y for the full polynomial, a lab
step that P0069 Baker Harman Pintz 1997 does not need because it never leaves `[-Y, Y]`. For
real coefficients bounded by B on a set s of integers in `(N, 2N]`, `N ≥ 1`, `Y ≥ 1`, `q ≥ 1`
and any set S of characters mod q, the whole line integral minus the integral over `[-Y, Y]`,
summed over S, is at most `16 π^3 B^2 (q / Y + N / Y^2)`. Class MEDIUM. The proof plan is in the
comment above. -/
theorem leaf_full_tail (q : ℕ) (hq : 1 ≤ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T Y : ℝ} (hN : 1 ≤ N) (hY : 1 ≤ Y) (hB : 0 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B)
    (S : Finset (DirichletCharacter ℂ q)) :
    ∑ χ ∈ S, ((∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) -
      ∫ t in (-Y)..Y, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      16 * Real.pi ^ 3 * B ^ 2 * (q / Y + N / Y ^ 2) := by
  sorry

/- Proof plan for `leaf_cut_size`. take
`B = 3 max τ(m)^4` by `Decomp514a.abs_rawLower_le`, at most `x^δ` for every `δ > 0` and large
x; the number of characters is `φ(q) ≤ q`; then the three terms are at most
`48 π B^2 q^2 Q / Y`, `2 π B^2 / (Q Y)` and `32 π^3 B^2 / (q Q^2)` times `Y / T2^2 = q^2 Q^2 / Y`,
and `q ≤ Q ≤ Y^(1/16)` makes each a negative power of x. -/
/-- LEAF: the size arithmetic of the cut under display 5.1 of page 43, P0069 Baker Harman
Pintz 1997, with `Y = x^(11/20+ε)`, `T2 = Y / (q Q)` and Q of page 3. For large x and
`1 ≤ q ≤ Q` there is a bound B for the raw b0 on J such that the window cost of
`window_cut_cost` at `N = Y`, `T = T2`, times the number of characters mod q, plus the
tail bound of `leaf_full_tail`, is at most `C (Y / T2^2) L^(-A')`. Class EASY. The proof plan is in the
comment above. -/
theorem leaf_cut_size {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∃ B : ℝ, 0 ≤ B ∧ (∀ m ∈ rightInterval ε x, |rawLower ε x m| ≤ B) ∧
        (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
            (Real.pi * B ^ 2 * (48 * x ^ (11 / 20 + ε) /
                (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 3 +
              2 / (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε) / (q * sieveQ ε x))))) +
          16 * Real.pi ^ 3 * B ^ 2 *
            (q / x ^ (11 / 20 + ε) + x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε)) ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- The assembly: `Fable1129EM0Count.leaf_prefix51_rawLower`, display 5.1 of page 43 over every
prefix of the raw b0, from the full sum form of page 52 and the cut cost. No sorry of its own;
CONDITIONAL ON `leaf_full51_rawLower`, `leaf_plancherel_cauchy`, `leaf_kernel_cut`,
`leaf_full_tail` and `leaf_cut_size`. -/
theorem leaf_prefix51_rawLower_of_full (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨C1, hC1⟩ := leaf_full51_rawLower h4 h9 hε hε8 A' hA'
  obtain ⟨C3, hC3⟩ := leaf_cut_size hε hε8 A' hA'
  refine ⟨max (max C1 C3) (max 1 (|C1| + |C3|)), fun x hx q hq1 hq2 i _ => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCC : |C1| + |C3| ≤ max (max C1 C3) (max 1 (|C1| + |C3|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have habs : C1 + C3 ≤ |C1| + |C3| := add_le_add (le_abs_self _) (le_abs_self _)
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hxx (by linarith)
  have hY : 0 < x ^ (11 / 20 + ε) := by linarith
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  obtain ⟨B, hB0, hBb, hsz⟩ := hC3 x hx3 q hq1 hq2
  have hfull := hC1 x hx1 q hq1 hq2
  have hs : ∀ m ∈ rightInterval ε x,
      x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hY.le).mp h.1,
      (Nat.le_floor_iff (by linarith)).mp h.2⟩
  have hcost : 0 ≤ Real.pi * B ^ 2 * (48 * x ^ (11 / 20 + ε) /
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 3 +
      2 / (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε) / (q * sieveQ ε x)))) := by
    have := Real.pi_pos
    positivity
  have hpt := fun χ : DirichletCharacter ℂ q =>
    window_cut_cost q χ (rawLower ε x) (rightInterval ε x) hY hB0 hT hY.le hs hBb i
  have htail := leaf_full_tail q hq1 (rawLower ε x) (rightInterval ε x) hY1 hY1 hB0 hT hs hBb
    (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1))
  have hcard : ((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter
      (· ≠ 1)).card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  have hcc := mul_le_mul_of_nonneg_right hcard hcost
  have hS := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
    excSet ε x q).filter (· ≠ 1)) => hpt χ)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hS
  rw [Finset.sum_sub_distrib] at htail
  have hfin : (C1 + C3) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A')) ≤ max (max C1 C3) (max 1 (|C1| + |C3|)) *
      ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
  linarith

example : type_of% @leaf_prefix51_rawLower_of_full =
    type_of% @leaf_prefix51_rawLower := rfl

end LeanLab.BHP1997.Fable1129EM0Cut
