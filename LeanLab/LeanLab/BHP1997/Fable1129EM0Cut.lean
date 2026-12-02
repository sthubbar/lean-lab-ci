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
open MeasureTheory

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

/-! #### Private helpers for `leaf_plancherel_cauchy`

Display 5.1 carries the Cauchy weight `(T ^ 2 + t ^ 2)⁻¹`, whose kernel is the Fourier transform
of the two-sided exponential `exp (-T |x|)`. We compute that transform on the two half lines and
then invert it. Everything here is `private` and sits immediately above its use. -/

/-- `t ↦ (T ^ 2 + t ^ 2)⁻¹` is integrable on the line for `T > 0`. -/
private theorem em0_integrable_inv_sq_add {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => (T ^ 2 + t ^ 2)⁻¹) := by
  have hb : T⁻¹ ≠ 0 := inv_ne_zero hT.ne'
  have h := (integrable_inv_one_add_mul_sq (b := T⁻¹) hb).const_mul (T ^ 2)⁻¹
  refine h.congr (Filter.Eventually.of_forall (fun t => ?_))
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT.ne'
  have hP : (1 + (T⁻¹ * t) ^ 2) ≠ 0 := by positivity
  have hS : T ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp

/-- `x ↦ exp (-(T * |x|))` is integrable on the line for `T > 0`. -/
private theorem em0_integrable_exp_neg_abs {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ => Real.exp (-(T * |x|))) := by
  have hIoi0 : IntegrableOn (fun x : ℝ => Real.exp (-T * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -T) (by linarith) 0
  have hIic0 : IntegrableOn (fun x : ℝ => Real.exp (T * x)) (Set.Iic 0) :=
    integrableOn_exp_mul_Iic (a := T) hT 0
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-(T * |x|))) (Set.Ioi (0 : ℝ)) := by
    refine hIoi0.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_pos hx]
    congr 1
    ring
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-(T * |x|))) (Set.Iic (0 : ℝ)) := by
    refine hIic0.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [abs_of_nonpos hx]
    congr 1
    ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The Fourier transform of the two-sided exponential, for `T > 0`. -/
private theorem em0_fourier_exp_neg_abs {T : ℝ} (hT : 0 < T) (v : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-(T * |x|)) : ℂ)) v =
      ((2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
      (Real.exp (-(T * |x|)) : ℂ)) =
      ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)⁻¹ := by
    have hc : ∀ x ∈ Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
        (Real.exp (-(T * |x|)) : ℂ) =
        Complex.exp ((-((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)) * x) := by
      intro x hx
      rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc,
      integral_exp_mul_complex_Ioi (a := -((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I))
        (by simp; linarith) 0]
    have hz : Complex.exp ((-((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)) * (0 : ℝ)) = 1 := by simp
    rw [hz, neg_div_neg_eq, one_div]
  have hIic : (∫ x in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
      (Real.exp (-(T * |x|)) : ℂ)) =
      ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I)⁻¹ := by
    have hc : ∀ x ∈ Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
        (Real.exp (-(T * |x|)) : ℂ) =
        Complex.exp (((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) * x) := by
      intro x hx
      rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hc,
      integral_exp_mul_complex_Iic (a := ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I))
        (by simp; linarith) 0]
    have hz : Complex.exp (((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) * (0 : ℝ)) = 1 := by simp
    rw [hz, one_div]
  have hI : Integrable (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * v) * I) *
      (Real.exp (-(T * |x|)) : ℂ)) := by
    have h0 : Integrable (fun x : ℝ => ((Real.exp (-(T * |x|)) : ℝ) : ℂ)) :=
      Integrable.ofReal (em0_integrable_exp_neg_abs hT)
    have hmeas : AEStronglyMeasurable (fun x : ℝ =>
        Complex.exp (↑(-2 * Real.pi * x * v) * I) * ((Real.exp (-(T * |x|)) : ℝ) : ℂ))
        (volume : Measure ℝ) := by
      apply Continuous.aestronglyMeasurable
      fun_prop
    refine (integrable_norm_iff hmeas).mp ?_
    refine h0.norm.congr (Filter.Eventually.of_forall (fun x => ?_))
    show ‖((Real.exp (-(T * |x|)) : ℝ) : ℂ)‖ =
      ‖Complex.exp (↑(-2 * Real.pi * x * v) * I) * ((Real.exp (-(T * |x|)) : ℝ) : ℂ)‖
    rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * v) * I) *
      (Real.exp (-(T * |x|)) : ℂ)) =
      (∫ x in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
        (Real.exp (-(T * |x|)) : ℂ)) +
      (∫ x in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * v) * I) *
        (Real.exp (-(T * |x|)) : ℂ)) := by
    rw [← integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hI, Set.compl_Iic]
  rw [hsum, hIic, hIoi]
  have hI2 : ∀ x : ℂ, (x * I) * (x * I) = - x ^ 2 := by
    intro x
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    ring
  have hprod : ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
      ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I) =
      ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ) := by
    calc ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
          ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)
        = (↑T : ℂ) * ↑T - ((↑(2 * Real.pi * v) : ℂ) * I) *
            ((↑(2 * Real.pi * v) : ℂ) * I) := by ring
      _ = (↑T : ℂ) * ↑T - (-((↑(2 * Real.pi * v) : ℂ) ^ 2)) := by
            rw [hI2]
      _ = ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hS : ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < T ^ 2 + (2 * Real.pi * v) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hinv1 : ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I)⁻¹ =
      ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
        ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ = 1 := by
      rw [hprod, mul_inv_cancel₀ hS]
    convert h1 using 1
    ring
  have hinv2 : ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)⁻¹ =
      ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I) *
        ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ = 1 := by
      rw [mul_comm ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I)
        ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I), hprod, mul_inv_cancel₀ hS]
    convert h1 using 1
    ring
  rw [hinv1, hinv2]
  have hfac : ((↑T : ℂ) + (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ +
      ((↑T : ℂ) - (↑(2 * Real.pi * v) : ℂ) * I) *
        ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ =
      (2 * (↑T : ℂ)) * ((T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) : ℂ)⁻¹ := by
    ring
  rw [hfac]
  have hsq : (T ^ 2 + (2 * Real.pi * v) ^ 2 : ℝ) = T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2 := by
    ring
  rw [hsq]
  push_cast
  ring

/-- The Cauchy (Poisson) kernel: `∫ e ^ (i t u) / (T ^ 2 + t ^ 2) = (π / T) e ^ (-T |u|)`. -/
private theorem em0_integral_cexp_div_sq_add {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∫ t : ℝ, Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      ((Real.pi / T * Real.exp (-(T * |u|)) : ℝ) : ℂ) := by
  have hf : Integrable (fun x : ℝ => ((Real.exp (-(T * |x|)) : ℝ) : ℂ)) :=
    Integrable.ofReal (em0_integrable_exp_neg_abs hT)
  have hden : Integrable (fun v : ℝ => (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2)⁻¹) := by
    have hb : (2 * Real.pi / T) ≠ 0 := by positivity
    have h := (integrable_inv_one_add_mul_sq (b := 2 * Real.pi / T) hb).const_mul (T ^ 2)⁻¹
    refine h.congr (Filter.Eventually.of_forall (fun v => ?_))
    have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT.ne'
    have hP : (1 + (2 * Real.pi / T * v) ^ 2) ≠ 0 := by positivity
    have hS : T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hFreal : Integrable (fun v : ℝ => 2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2)) := by
    have h := hden.const_mul (2 * T)
    refine h.congr (Filter.Eventually.of_forall (fun v => ?_))
    ring
  have h'f : Integrable (𝓕 (fun x : ℝ => ((Real.exp (-(T * |x|)) : ℝ) : ℂ))) := by
    have h1 : Integrable (fun v : ℝ => ((2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2) : ℝ) : ℂ)) :=
      Integrable.ofReal hFreal
    refine h1.congr (Filter.Eventually.of_forall (fun v => ?_))
    exact (em0_fourier_exp_neg_abs hT v).symm
  have hinv : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * u) * I) *
      ((2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (-(T * |u|)) : ℝ) : ℂ) := by
    have hcont : ContinuousAt (fun x : ℝ => ((Real.exp (-(T * |x|)) : ℝ) : ℂ)) u := by
      apply Continuous.continuousAt
      fun_prop
    have h := MeasureTheory.Integrable.fourierInv_fourier_eq hf h'f hcont
    rw [Real.fourierInv_eq'] at h
    simp only [smul_eq_mul] at h
    have h2 : ∀ v : ℝ, 𝓕 (fun x : ℝ => ((Real.exp (-(T * |x|)) : ℝ) : ℂ)) v =
        ((2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2) : ℝ) : ℂ) := fun v =>
      em0_fourier_exp_neg_abs hT v
    simp only [h2] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hsub : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * u) * I) /
      ((T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2 : ℝ) : ℂ)) =
      (1 / (2 * Real.pi)) * (∫ t : ℝ, Complex.exp (↑(t * u) * I) /
        ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) := by
    have hc : |(2 * Real.pi)⁻¹| = (1 : ℝ) / (2 * Real.pi) := by
      rw [abs_of_pos (by positivity), one_div]
    set g : ℝ → ℂ := fun y => Complex.exp (↑(y * u) * I) / ((T ^ 2 + y ^ 2 : ℝ) : ℂ) with hg
    have hcl := Measure.integral_comp_mul_left (g := g) (2 * Real.pi)
    have h₁ : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * u) * I) /
        ((T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2 : ℝ) : ℂ)) =
        (∫ x : ℝ, g (2 * Real.pi * x)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      simp only [hg]
      have hu : ((2 * Real.pi * x) * u : ℝ) = 2 * Real.pi * x * u := by ring
      have hd : (T ^ 2 + (2 * Real.pi * x) ^ 2 : ℝ) = T ^ 2 + 4 * Real.pi ^ 2 * x ^ 2 := by
        ring
      rw [hu, hd]
    rw [h₁, hcl, Complex.real_smul, hc]
    have hcast : (↑(1 / (2 * Real.pi)) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
      push_cast
      ring
    rw [hcast]
  have h2T : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * u) * I) *
      ((2 * T / (T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2) : ℝ) : ℂ)) =
      2 * (T : ℂ) * (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * u) * I) /
        ((T ^ 2 + 4 * Real.pi ^ 2 * v ^ 2 : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul (μ := volume) (2 * (T : ℂ))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    push_cast
    ring
  refine mul_left_cancel₀ (a := (T : ℂ) / (Real.pi : ℂ)) ?_ ?_
  · have : ((T : ℂ) / (Real.pi : ℂ)) = ((T / Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast div_ne_zero hT.ne' Real.pi_ne_zero
  · have hstep : ((T : ℂ) / (Real.pi : ℂ)) *
        (∫ t : ℝ, Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-(T * |u|)) : ℝ) : ℂ) := by
      have hcoef : ((T : ℂ) / (Real.pi : ℂ)) =
          2 * (T : ℂ) * (1 / (2 * (Real.pi : ℂ))) := by
        field_simp
      rw [hcoef, mul_assoc, ← hsub, ← h2T]
      exact hinv
    rw [hstep]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hP' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

/-- The integrand of display 5.1 is integrable: bounded by `(T ^ 2 + t ^ 2)⁻¹`. -/
private theorem em0_integrable_cexp_div {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) := by
  have h0 : Integrable (fun t : ℝ => (((T ^ 2 + t ^ 2 : ℝ) : ℂ))⁻¹) := by
    refine (Integrable.ofReal (em0_integrable_inv_sq_add hT)).congr
      (Filter.Eventually.of_forall (fun t => ?_))
    simp
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ) := by
    have hnum : Continuous fun t : ℝ => Complex.exp (↑(t * u) * I) := by fun_prop
    have hden : Continuous fun t : ℝ => ((T ^ 2 + t ^ 2 : ℝ) : ℂ) := by fun_prop
    refine (hnum.div hden (fun t => ?_)).aestronglyMeasurable
    have hD : (0 : ℝ) < T ^ 2 + t ^ 2 := by positivity
    exact_mod_cast hD.ne'
  refine (integrable_norm_iff hmeas).mp ?_
  refine h0.norm.congr (Filter.Eventually.of_forall (fun t => ?_))
  show ‖(((T ^ 2 + t ^ 2 : ℝ) : ℂ))⁻¹‖ =
    ‖Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)‖
  have hD : (0 : ℝ) < T ^ 2 + t ^ 2 := by positivity
  have hE : ‖((T ^ 2 + t ^ 2 : ℝ) : ℂ)‖ = T ^ 2 + t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  have hC : ‖Complex.exp (↑(t * u) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_inv, hE, Complex.norm_div, hC, one_div, hE]

/-- Real part of the Cauchy kernel: `∫ cos (t u) / (T ^ 2 + t ^ 2) = (π / T) exp (-T |u|)`. -/
private theorem em0_integral_cos_mul_inv {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∫ t : ℝ, Real.cos (t * u) * (T ^ 2 + t ^ 2)⁻¹) =
      Real.pi / T * Real.exp (-(T * |u|)) := by
  have hInt := em0_integrable_cexp_div hT u
  have h := congrArg Complex.re (em0_integral_cexp_div_sq_add hT u)
  rw [Complex.ofReal_re] at h
  have hre : (∫ t : ℝ, Complex.re
      (Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ))) =
      Complex.re (∫ t : ℝ, Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) :=
    integral_re hInt
  rw [← hre] at h
  have hpt : ∀ t : ℝ, Complex.re
      (Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      Real.cos (t * u) * (T ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [div_eq_mul_inv]
    have hrw : ((↑(T ^ 2 + t ^ 2 : ℝ) : ℂ))⁻¹ = ↑((T ^ 2 + t ^ 2)⁻¹) := by
      push_cast
      ring
    rw [hrw, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [hpt] at h
  exact h

/-- Imaginary part of the Cauchy kernel: `∫ sin (t u) / (T ^ 2 + t ^ 2) = 0`. -/
private theorem em0_integral_sin_mul_inv {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∫ t : ℝ, Real.sin (t * u) * (T ^ 2 + t ^ 2)⁻¹) = 0 := by
  have hInt := em0_integrable_cexp_div hT u
  have h := congrArg Complex.im (em0_integral_cexp_div_sq_add hT u)
  rw [Complex.ofReal_im] at h
  have him : (∫ t : ℝ, Complex.im
      (Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ))) =
      Complex.im (∫ t : ℝ, Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) :=
    integral_im hInt
  rw [← him] at h
  have hpt : ∀ t : ℝ, Complex.im
      (Complex.exp (↑(t * u) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      Real.sin (t * u) * (T ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [div_eq_mul_inv]
    have hrw : ((↑(T ^ 2 + t ^ 2 : ℝ) : ℂ))⁻¹ = ↑((T ^ 2 + t ^ 2)⁻¹) := by
      push_cast
      ring
    rw [hrw, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  simp only [hpt] at h
  exact h

/-- The Cauchy kernel against a complex amplitude: `∫ ((B e^(i t v)).re) / (T^2 + t^2)`. -/
private theorem em0_integral_re_mul_cexp {T : ℝ} (hT : 0 < T) (v : ℝ) (B : ℂ) :
    (∫ t : ℝ, (B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹) =
      B.re * (Real.pi / T * Real.exp (-T * |v|)) := by
  have hint : Integrable (fun t : ℝ => B * Complex.exp (↑(t * v) * I) /
      ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) := by
    refine ((em0_integrable_cexp_div hT v).const_mul B).congr
      (Filter.Eventually.of_forall (fun t => ?_))
    ring
  have hcomplex : (∫ t : ℝ, B * Complex.exp (↑(t * v) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ))
      = B * ((Real.pi / T * Real.exp (-T * |v|) : ℝ) : ℂ) := by
    rw [show (∫ t : ℝ, B * Complex.exp (↑(t * v) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ))
        = B * ∫ t : ℝ, Complex.exp (↑(t * v) * I) / ((T ^ 2 + t ^ 2 : ℝ) : ℂ) from ?_,
      em0_integral_cexp_div_sq_add hT v]
    simp only [neg_mul]
    rw [← MeasureTheory.integral_const_mul (μ := volume) B]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    ring
  have hpt : ∀ t : ℝ, Complex.re (B * Complex.exp (↑(t * v) * I) /
        ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      (B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹ := by
    intro t
    have hrw : ((↑(T ^ 2 + t ^ 2 : ℝ) : ℂ))⁻¹ = ↑((T ^ 2 + t ^ 2)⁻¹) := by push_cast; ring
    rw [div_eq_mul_inv, hrw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hone : (∫ t : ℝ, (B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹) =
      ∫ t : ℝ, Complex.re (B * Complex.exp (↑(t * v) * I) /
        ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    exact (hpt t).symm
  have hre2 : (∫ t : ℝ, Complex.re (B * Complex.exp (↑(t * v) * I) /
        ((T ^ 2 + t ^ 2 : ℝ) : ℂ))) =
      Complex.re (∫ t : ℝ, B * Complex.exp (↑(t * v) * I) /
        ((T ^ 2 + t ^ 2 : ℝ) : ℂ)) :=
    integral_re hint
  rw [hone, hre2]
  exact hre

/-- The integrand of the double sum is integrable. -/
private theorem em0_integrable_re_mul_cexp {T : ℝ} (hT : 0 < T) (v : ℝ) (B : ℂ) :
    Integrable (fun t : ℝ => (B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹) := by
  have hbase : Integrable (fun t : ℝ => ‖B‖ * (T ^ 2 + t ^ 2)⁻¹) :=
    (em0_integrable_inv_sq_add hT).const_mul ‖B‖
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹)
      (volume : Measure ℝ) := by
    have h1 : Continuous fun t : ℝ => (B * Complex.exp (↑(t * v) * I)).re := by fun_prop
    have hb : Continuous fun t : ℝ => ((T ^ 2 + t ^ 2 : ℝ)) := by fun_prop
    have h2 : Continuous fun t : ℝ => ((T ^ 2 + t ^ 2 : ℝ))⁻¹ :=
      hb.inv₀ (fun t => by positivity)
    exact (h1.mul h2).aestronglyMeasurable
  refine hbase.mono' hmeas (Filter.Eventually.of_forall (fun t => ?_))
  have hD : (0 : ℝ) < T ^ 2 + t ^ 2 := by positivity
  have hE : (0 : ℝ) < (T ^ 2 + t ^ 2)⁻¹ := by positivity
  calc ‖(B * Complex.exp (↑(t * v) * I)).re * (T ^ 2 + t ^ 2)⁻¹‖
      = ‖(B * Complex.exp (↑(t * v) * I)).re‖ * (T ^ 2 + t ^ 2)⁻¹ := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE]
    _ ≤ ‖B * Complex.exp (↑(t * v) * I)‖ * (T ^ 2 + t ^ 2)⁻¹ := by
        have h1 : |(B * Complex.exp (↑(t * v) * I)).re| ≤
            ‖B * Complex.exp (↑(t * v) * I)‖ := Complex.abs_re_le_norm _
        rw [Real.norm_eq_abs]
        gcongr
    _ = ‖B‖ * (T ^ 2 + t ^ 2)⁻¹ := by
        rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `‖z‖ ^ 2 = (z * conj z).re`. -/
private theorem em0_norm_sq_eq_re_conj (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.sq_norm, Complex.mul_conj z, Complex.ofReal_re]

/-- The powers of display 5.1 as an exponential of `t log m`. -/
private theorem em0_cpow_half_add_it {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      (Real.sqrt m : ℂ) * Complex.exp (↑(t * Real.log m) * I) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlog : Complex.log (m : ℂ) = ↑(Real.log m) := (Complex.ofReal_log hmR.le).symm
  have hsq : Real.sqrt m = Real.exp ((1 / 2 : ℝ) * Real.log m) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmR]
    congr 1
    ring
  rw [Complex.cpow_def_of_ne_zero hmC, hlog]
  rw [show ↑(Real.log m) * ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ↑((1 / 2 : ℝ) * Real.log m) + ↑(t * Real.log m) * I by push_cast; ring]
  rw [Complex.exp_add, hsq, Complex.ofReal_exp]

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
  rw [show (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
      = ∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (T ^ 2 + t ^ 2)⁻¹ from by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    exact div_eq_mul_inv _ _]
  set A : ℕ → ℂ := fun m => (c m : ℂ) * χ (m : ZMod q) / (Real.sqrt m : ℂ) with hAdef
  have hFA : ∀ m ∈ s, ∀ t : ℝ,
      (c m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        A m * Complex.exp (-(↑(t * Real.log m) * I)) := by
    intro m hm t
    have hm0 : 0 < m := Nat.pos_of_ne_zero (hs m hm)
    rw [em0_cpow_half_add_it hm0 t, Complex.exp_neg]
    simp only [hAdef, div_eq_mul_inv, mul_inv_rev]
    ring
  have hconj : ∀ y : ℝ, (starRingEnd ℂ) (Complex.exp (-(↑y * I))) = Complex.exp (↑y * I) := by
    intro y
    rw [← Complex.exp_conj]
    congr 1
    rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hsq : ∀ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (T ^ 2 + t ^ 2)⁻¹ =
      ∑ m ∈ s, ∑ n ∈ s,
        ((A m * (starRingEnd ℂ) (A n)) *
          Complex.exp (↑(t * (Real.log n - Real.log m)) * I)).re *
            (T ^ 2 + t ^ 2)⁻¹ := by
    intro t
    have h1 : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∑ m ∈ s, ∑ n ∈ s,
          (((c m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            (starRingEnd ℂ) ((c n : ℂ) * χ (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))).re := by
      rw [em0_norm_sq_eq_re_conj, map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hFA m hm t, hFA n hn t, map_mul, hconj]
    have h2 : Complex.exp (-(↑(t * Real.log m) * I)) *
          Complex.exp (↑(t * Real.log n) * I) =
        Complex.exp (↑(t * (Real.log n - Real.log m)) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show A m * Complex.exp (-(↑(t * Real.log m) * I)) *
          ((starRingEnd ℂ) (A n) * Complex.exp (↑(t * Real.log n) * I)) =
        (A m * (starRingEnd ℂ) (A n)) *
          (Complex.exp (-(↑(t * Real.log m) * I)) *
            Complex.exp (↑(t * Real.log n) * I)) from by ring, h2]
  have hIg : ∀ m ∈ s, ∀ n ∈ s, Integrable (fun t : ℝ =>
      ((A m * (starRingEnd ℂ) (A n)) *
        Complex.exp (↑(t * (Real.log n - Real.log m)) * I)).re * (T ^ 2 + t ^ 2)⁻¹) := by
    intro m hm n hn
    exact em0_integrable_re_mul_cexp hT _ _
  have hval : ∀ m ∈ s, ∀ n ∈ s,
      (∫ t : ℝ, ((A m * (starRingEnd ℂ) (A n)) *
        Complex.exp (↑(t * (Real.log n - Real.log m)) * I)).re * (T ^ 2 + t ^ 2)⁻¹)
        = (A m * (starRingEnd ℂ) (A n)).re *
          (Real.pi / T * Real.exp (-T * |Real.log n - Real.log m|)) := by
    intro m hm n hn
    have h := em0_integral_re_mul_cexp hT (Real.log n - Real.log m)
      (A m * (starRingEnd ℂ) (A n))
    simpa only [neg_mul] using h
  have hcoef : ∀ m ∈ s, ∀ n ∈ s, (A m * (starRingEnd ℂ) (A n)).re =
      c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
        (Real.sqrt m * Real.sqrt n) := by
    intro m hm n hn
    have hm0 : 0 < m := Nat.pos_of_ne_zero (hs m hm)
    have hn0 : 0 < n := Nat.pos_of_ne_zero (hs n hn)
    set Z : ℂ := χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q)) with hZ
    have hkey : A m * (starRingEnd ℂ) (A n) =
        (((c m * c n : ℝ) : ℂ) * Z) * ((↑(Real.sqrt m * Real.sqrt n : ℝ) : ℂ)⁻¹) := by
      simp only [hAdef, hZ, map_div₀, map_mul, Complex.conj_ofReal]
      push_cast
      field_simp
    have hrw : ((↑(Real.sqrt m * Real.sqrt n : ℝ) : ℂ))⁻¹ =
        ↑((Real.sqrt m * Real.sqrt n)⁻¹) := by push_cast; ring
    have hB : (((c m * c n : ℝ) : ℂ) * Z).re = c m * c n * Z.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hkey, hrw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hB,
      div_eq_mul_inv]
  have hstep : (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (T ^ 2 + t ^ 2)⁻¹) =
      ∑ m ∈ s, ∑ n ∈ s, (A m * (starRingEnd ℂ) (A n)).re *
        (Real.pi / T * Real.exp (-T * |Real.log n - Real.log m|)) := by
    rw [show (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (T ^ 2 + t ^ 2)⁻¹) =
        ∫ t : ℝ, ∑ m ∈ s, ∑ n ∈ s,
          ((A m * (starRingEnd ℂ) (A n)) *
            Complex.exp (↑(t * (Real.log n - Real.log m)) * I)).re *
              (T ^ 2 + t ^ 2)⁻¹ from by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => hsq t))]
    rw [integral_finsetSum s (fun m hm =>
      integrable_finsetSum s (fun n hn => hIg m hm n hn))]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [integral_finsetSum s (fun n hn => hIg m hm n hn)]
    exact Finset.sum_congr rfl (fun n hn => hval m hm n hn)
  rw [hstep]
  have hstep2 : (∑ m ∈ s, ∑ n ∈ s, (A m * (starRingEnd ℂ) (A n)).re *
        (Real.pi / T * Real.exp (-T * |Real.log n - Real.log m|))) =
      ∑ m ∈ s, ∑ n ∈ s, (c m * c n * (χ (m : ZMod q) *
        (starRingEnd ℂ) (χ (n : ZMod q))).re / (Real.sqrt m * Real.sqrt n) *
        (Real.pi / T * Real.exp (-T * |Real.log n - Real.log m|))) := by
    refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
    rw [hcoef m hm n hn]
  rw [hstep2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [show |Real.log m - Real.log n| = |Real.log n - Real.log m| from by
    rw [show Real.log m - Real.log n = -(Real.log n - Real.log m) by ring, abs_neg]]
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
