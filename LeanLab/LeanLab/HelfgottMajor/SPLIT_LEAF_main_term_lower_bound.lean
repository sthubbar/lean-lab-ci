import LeanLab.HelfgottMajor.DecompF8919

/-!
# Split of `LEAF_main_term_lower_bound` in `LeanLab.HelfgottMajor.DecompF8919`

The main-term lower bound is reduced to five smaller statements: scaling the
factor `7 ^ (-s)`, dropping the vanishing term at `a = 7`, splitting each
bracket into the finite partial sum and its three tail terms, a uniform bound
on the tail sum, and a lower bound on the finite partial sum. The assembly
combines them by factoring out the positive norm of `7 ^ (-s)` and applying
the reverse triangle inequality.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta DirichletCharacter

/-- LEAF: The scalar factor `(7 : ℂ) ^ (-s)` pulls out of the norm as the
positive real factor `(7 : ℝ) ^ (-s.re)`. This step is the norm-scaling
identity for the main term. -/
theorem LEAF_scale_norm (χ : DirichletCharacter ℂ 7) (s : ℂ) :
    ‖(7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖
      = (7 : ℝ) ^ (-s.re) *
        ‖∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
          ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := by
  have hnorm7 : ‖(7 : ℂ) ^ (-s)‖ = (7 : ℝ) ^ (-s.re) := by
    rw [show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 7)]
    simp only [Complex.neg_re]
  rw [norm_mul, hnorm7]

/-- LEAF: The term at `a = 7` vanishes because `χ 7 = 0`, so the sum over
`Finset.Icc 1 7` equals the sum over `Finset.Icc 1 6`. This step removes the
vanishing endpoint of the character sum. -/
theorem LEAF_drop_seventh_term (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ) :
    ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)
      = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12) := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)
    (f := fun a => χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12))]
  have hχ7 : χ (7 : ℕ) = 0 := by
    haveI : Fact (1 < 7) := ⟨by norm_num⟩
    have h0 : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    rw [h0]
    exact χ.map_zero
  rw [hχ7, zero_mul, add_zero]

/-- LEAF: Each Euler-Maclaurin bracket splits into its finite sum over
`n < 3` plus the three remainder terms, and the character-weighted sum
distributes over this split. This step separates the partial sum from the
tail. -/
theorem LEAF_split_partial_tail (χ : DirichletCharacter ℂ 7) (s : ℂ) :
    ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)
      = (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- LEAF: The finite partial sum over `n < 3` has norm at least
`7 ^ (-s.re) * (sum over a = 1..6 of (3 + a/7) ^ (-s.re)) / 2` after the
scalar factor is accounted for; equivalently its norm is at least
`(sum _a (3 + a/7) ^ (-s.re)) / 2 + 1`, leaving room for the tail. This step
is the main-term lower bound for the finite Hurwitz sum. -/
theorem LEAF_partial_sum_lower_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))‖
      ≥ (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 + 1 := by
  sorry

private lemma sum_chi_Icc_one_six_k9v4m (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) :
    ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a = 0 := by
  haveI : NeZero 7 := ⟨by norm_num⟩
  haveI : Fact (1 < 7) := ⟨by norm_num⟩
  have hne : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hp : χ.conductor = 7 := hχ
    rw [hp] at hc
    norm_num at hc
  have hsumZ : ∑ a : ZMod 7, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hne
  have hsumErase : ∑ b ∈ Finset.univ.erase (0 : ZMod 7), χ b = 0 := by
    rw [Finset.sum_erase (s := Finset.univ) (f := χ) (a := (0 : ZMod 7))
      (χ.map_zero)]
    exact hsumZ
  have hsumIcc : (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a)
      = ∑ b ∈ Finset.univ.erase (0 : ZMod 7), χ b := by
    refine Finset.sum_bij (s := Finset.Icc 1 6)
      (t := Finset.univ.erase (0 : ZMod 7))
      (f := fun a : ℕ => χ (a : ZMod 7)) (g := fun b : ZMod 7 => χ b)
      (fun a _ => (a : ZMod 7)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0
      have hmod : a % 7 = 0 := by
        have hv := congrArg ZMod.val (show (a : ZMod 7) = 0 from h0)
        simpa [ZMod.val_natCast] using hv
      omega
    · intro a1 ha1 a2 ha2 heq
      simp only [Finset.mem_Icc] at ha1 ha2
      have hv := congrArg ZMod.val heq
      simp [ZMod.val_natCast] at hv
      omega
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨b.val, ?_, ZMod.natCast_zmod_val b⟩
      simp only [Finset.mem_Icc]
      have hval_lt : b.val < 7 := b.val_lt
      have hval_ne : b.val ≠ 0 := by
        intro h
        exact hb ((ZMod.val_eq_zero b).mp h)
      omega
    · intro a _
      rfl
  rw [hsumIcc, hsumErase]

private lemma hasDerivAt_tailBracket_k9v4m (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ =>
      (t : ℂ) ^ (1 - s) / (s - 1) + (t : ℂ) ^ (-s) / 2 +
        s * (t : ℂ) ^ (-s - 1) / 12)
      (-(x : ℂ) ^ (-s) - (s / 2) * (x : ℂ) ^ (-s - 1) -
        (s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hs_ne_zero : s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have h_neg_s_ne_neg_one : -s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h_neg_s_ne_zero : -s ≠ 0 := by
    intro h
    exact hs_ne_zero (neg_eq_zero.mp h)
  have h_neg_s_minus_one_ne_zero : -s - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (s - 1))
      (-(x : ℂ) ^ (-s)) x := by
    have hm := hasDerivAt_ofReal_cpow_const' (r := -s) hxne h_neg_s_ne_neg_one
    have hm2 := hm.neg
    have hfun : (fun t : ℝ => (t : ℂ) ^ (1 - s) / (s - 1))
        = fun t : ℝ => -((t : ℂ) ^ ((-s : ℂ) + 1) / ((-s : ℂ) + 1)) := by
      funext t
      change (t : ℂ) ^ (1 - s) / (s - 1)
        = -((t : ℂ) ^ ((-s : ℂ) + 1) / ((-s : ℂ) + 1))
      have h1s : ((-s : ℂ) + 1) = 1 - s := by ring
      rw [h1s]
      have hd1 : (1 : ℂ) - s ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        simp at hr
        linarith
      have hd2 : s - 1 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        simp at hr
        linarith
      field_simp [hd1, hd2]
      ring
    rw [hfun]
    exact hm2
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s) / 2)
      ((-s) * (x : ℂ) ^ (-s - 1) / 2) x := by
    have hm := hasDerivAt_ofReal_cpow_const (r := -s) hxne h_neg_s_ne_zero
    have hm2 := hm.div_const 2
    simpa using hm2
  have h3 : HasDerivAt (fun t : ℝ => s * (t : ℂ) ^ (-s - 1) / 12)
      (s * ((-s - 1) * (x : ℂ) ^ (-s - 2)) / 12) x := by
    have hm := hasDerivAt_ofReal_cpow_const (r := -s - 1) hxne h_neg_s_minus_one_ne_zero
    have hm2 := (hm.const_mul s).div_const 12
    have hexp : (-s - 1) - 1 = -s - 2 := by ring
    simpa [hexp, mul_assoc] using hm2
  have h12 := h1.add h2
  have h123 := h12.add h3
  convert h123 using 1
  ring

private lemma tail_deriv_norm_le_k9v4m (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1)
    {x : ℝ} (hx : 3 ≤ x) :
    ‖-(x : ℂ) ^ (-s) - (s / 2) * (x : ℂ) ^ (-s - 1) -
        (s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ ≤ 3 / 4 := by
  have hxpos : 0 < x := by linarith
  have hs_norm : ‖s‖ ≤ 142 / 100 := by
    have hre_sq : s.re ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - s.re by linarith)
        (show 0 ≤ 1 + s.re by linarith)]
    have him_sq : s.im ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - s.im by linarith)
        (show 0 ≤ 1 + s.im by linarith)]
    have hsq : ‖s‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hsq2 : ‖s‖ ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (142 / 100 : ℝ) ^ 2 := by norm_num
      linarith
    exact (sq_le_sq₀ (norm_nonneg s) (by norm_num)).mp hsq2
  have hsp_norm : ‖s + 1‖ ≤ 224 / 100 := by
    have hre_sq : (s.re + 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 - (s.re + 1) by linarith)
        (show 0 ≤ 2 + (s.re + 1) by linarith)]
    have him_sq : s.im ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - s.im by linarith)
        (show 0 ≤ 1 + s.im by linarith)]
    have hsq : ‖s + 1‖ ^ 2 ≤ 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      nlinarith [hre_sq, him_sq]
    have hsq2 : ‖s + 1‖ ^ 2 ≤ (224 / 100 : ℝ) ^ 2 := by
      have h5 : (5 : ℝ) ≤ (224 / 100 : ℝ) ^ 2 := by norm_num
      linarith
    exact (sq_le_sq₀ (norm_nonneg (s + 1)) (by norm_num)).mp hsq2
  have hA : x ^ (-s.re) ≤ 58 / 100 := by
    have hstep1 : x ^ (-s.re) ≤ (3 : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    have hstep2 : (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hstep3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 58 / 100 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]
      have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [inv_le_iff_one_le_mul₀' hsqrtpos]
      have hle : (100 / 58 : ℝ) ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hmul := mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 58 / 100)
      norm_num at hmul
      linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hnorm1 : ‖(x : ℂ) ^ (-s)‖ = x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.neg_re]
  have hnorm2 : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
  have hnorm3 : ‖(x : ℂ) ^ (-s - 2)‖ = x ^ (-s.re - 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
    norm_num
  have hxinv : x⁻¹ ≤ (1 / 3 : ℝ) := by
    have h := (inv_le_inv₀ hxpos (by norm_num : (0 : ℝ) < 3)).mpr hx
    simpa using h
  have hpow1 : x ^ (-s.re - 1) ≤ (58 / 100) * (1 / 3) := by
    rw [Real.rpow_sub_one (ne_of_gt hxpos) (-s.re), div_eq_mul_inv]
    exact mul_le_mul hA hxinv (inv_nonneg.mpr hxpos.le) (by norm_num)
  have hpow2 : x ^ (-s.re - 2) ≤ (58 / 100) * (1 / 3) * (1 / 3) := by
    rw [show -s.re - 2 = (-s.re - 1) - 1 by ring,
      Real.rpow_sub_one (ne_of_gt hxpos), div_eq_mul_inv]
    exact mul_le_mul hpow1 hxinv (inv_nonneg.mpr hxpos.le) (by norm_num)
  have hb1 : ‖(x : ℂ) ^ (-s)‖ ≤ 58 / 100 := by
    rw [hnorm1]; exact hA
  have hb2 : ‖(x : ℂ) ^ (-s - 1)‖ ≤ (58 / 100) * (1 / 3) := by
    rw [hnorm2]; exact hpow1
  have hb3 : ‖(x : ℂ) ^ (-s - 2)‖ ≤ (58 / 100) * (1 / 3) * (1 / 3) := by
    rw [hnorm3]; exact hpow2
  have htri : ‖-(x : ℂ) ^ (-s) - (s / 2) * (x : ℂ) ^ (-s - 1) -
        (s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ ≤
      ‖(x : ℂ) ^ (-s)‖ +
        ‖(s / 2) * (x : ℂ) ^ (-s - 1)‖ +
        ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ := by
    calc
      ‖-(x : ℂ) ^ (-s) - (s / 2) * (x : ℂ) ^ (-s - 1) -
          (s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖
          ≤ ‖-(x : ℂ) ^ (-s) - (s / 2) * (x : ℂ) ^ (-s - 1)‖ +
              ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ :=
            norm_sub_le ((-(x : ℂ) ^ (-s)) - (s / 2) * (x : ℂ) ^ (-s - 1))
              ((s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2))
      _ ≤ (‖-(x : ℂ) ^ (-s)‖ + ‖(s / 2) * (x : ℂ) ^ (-s - 1)‖) +
              ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ := by
            exact add_le_add
              (norm_sub_le (-(x : ℂ) ^ (-s)) ((s / 2) * (x : ℂ) ^ (-s - 1))) le_rfl
      _ = ‖(x : ℂ) ^ (-s)‖ + ‖(s / 2) * (x : ℂ) ^ (-s - 1)‖ +
              ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ := by rw [norm_neg]
  have hb2' : ‖(s / 2) * (x : ℂ) ^ (-s - 1)‖ ≤
      (142 / 100) / 2 * ((58 / 100) * (1 / 3)) := by
    rw [norm_mul]
    have h2norm : ‖(s / 2)‖ = ‖s‖ / 2 := by
      rw [norm_div]
      norm_num
    rw [h2norm]
    have hcoef : ‖s‖ / 2 ≤ (142 / 100) / 2 :=
      div_le_div_of_nonneg_right (by linarith [hs_norm]) (by norm_num)
    exact mul_le_mul hcoef hb2 (norm_nonneg _) (by norm_num)
  have hb3' : ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ ≤
      ((142 / 100) * (224 / 100) / 12) * ((58 / 100) * (1 / 3) * (1 / 3)) := by
    rw [norm_mul]
    have h3norm : ‖(s * (s + 1) / 12)‖ = ‖s‖ * ‖s + 1‖ / 12 := by
      rw [norm_div, norm_mul]
      norm_num
    rw [h3norm]
    have hcoef : ‖s‖ * ‖s + 1‖ / 12 ≤ (142 / 100) * (224 / 100) / 12 := by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul (by linarith [hs_norm]) (by linarith [hsp_norm])
          (norm_nonneg _) (by norm_num)
      · norm_num
    exact mul_le_mul hcoef hb3 (norm_nonneg _) (by norm_num)
  have hR : (58 / 100 : ℝ) +
      ((142 / 100) / 2 * ((58 / 100) * (1 / 3))) +
      (((142 / 100) * (224 / 100) / 12) * ((58 / 100) * (1 / 3) * (1 / 3))) ≤ 3 / 4 := by
    norm_num
  have hsum_le : ‖(x : ℂ) ^ (-s)‖ +
      ‖(s / 2) * (x : ℂ) ^ (-s - 1)‖ +
      ‖(s * (s + 1) / 12) * (x : ℂ) ^ (-s - 2)‖ ≤ 3 / 4 := by
    linarith [hb1, hb2', hb3', hR]
  exact htri.trans hsum_le

private lemma tail_bracket_diff_le_k9v4m (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (22 / 7 : ℝ) (27 / 7))
    (hy : y ∈ Set.Icc (22 / 7 : ℝ) (27 / 7)) :
    ‖((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
          s * (x : ℂ) ^ (-s - 1) / 12) -
        ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
          s * (y : ℂ) ^ (-s - 1) / 12)‖
      ≤ (3 / 4 : ℝ) * |y - x| := by
  let B : ℝ → ℂ := fun t =>
    (t : ℂ) ^ (1 - s) / (s - 1) + (t : ℂ) ^ (-s) / 2 +
      s * (t : ℂ) ^ (-s - 1) / 12
  have hmem3 : ∀ t ∈ Set.Icc (22 / 7 : ℝ) (27 / 7), 3 ≤ t := by
    intro t ht
    have : (3 : ℝ) < 22 / 7 := by norm_num
    linarith [ht.1]
  have hdiff : ∀ t ∈ Set.Icc (22 / 7 : ℝ) (27 / 7), DifferentiableAt ℝ B t := by
    intro t ht
    have htpos : 0 < t := by linarith [hmem3 t ht]
    exact (hasDerivAt_tailBracket_k9v4m s hs0 hs1 htpos).differentiableAt
  have hbound : ∀ t ∈ Set.Icc (22 / 7 : ℝ) (27 / 7), ‖deriv B t‖ ≤ (3 / 4 : ℝ) := by
    intro t ht
    have htpos : 0 < t := by linarith [hmem3 t ht]
    rw [(hasDerivAt_tailBracket_k9v4m s hs0 hs1 htpos).deriv]
    exact tail_deriv_norm_le_k9v4m s hs0 hs1 ht0 ht1 (hmem3 t ht)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := B)
    (s := Set.Icc (22 / 7 : ℝ) (27 / 7)) (C := (3 / 4 : ℝ))
    hdiff hbound (convex_Icc _ _) hx hy
  have hmvt' : ‖B y - B x‖ ≤ (3 / 4 : ℝ) * |y - x| := by
    simpa [Real.norm_eq_abs] using hmvt
  rw [norm_sub_rev]
  simpa [B] using hmvt'

/-- LEAF: The three-term Euler-Maclaurin tail sum has norm at most 1
throughout the half-box `1/2 ≤ Re s < 1`, `0 < Im s ≤ 1`. This step is the
uniform tail estimate. -/
theorem LEAF_tail_norm_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ ≤ 1 := by
  have hsum0 := sum_chi_Icc_one_six_k9v4m χ hχ
  let B : ℝ → ℂ := fun t =>
    (t : ℂ) ^ (1 - s) / (s - 1) + (t : ℂ) ^ (-s) / 2 +
      s * (t : ℂ) ^ (-s - 1) / 12
  have hEq : (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12))
      = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (B (3 + (a : ℝ) / 7) - B (7 / 2)) := by
    have hzero : ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * B (7 / 2) = 0 := by
      rw [← Finset.sum_mul, hsum0, zero_mul]
    calc
      (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12))
          = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * B (3 + (a : ℝ) / 7) := by
            apply Finset.sum_congr rfl
            intro a _
            have hcast : ((3 : ℂ) + (a : ℂ) / 7) = ((3 + (a : ℝ) / 7 : ℝ) : ℂ) := by
              push_cast
              ring
            simp only [B, hcast]
      _ = (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * B (3 + (a : ℝ) / 7)) -
            ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * B (7 / 2) := by
            rw [hzero, sub_zero]
      _ = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            (χ a * B (3 + (a : ℝ) / 7) - χ a * B (7 / 2)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
            (B (3 + (a : ℝ) / 7) - B (7 / 2)) := by
            apply Finset.sum_congr rfl
            intro a _
            ring
  have hdist : ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
      |(3 + (a : ℝ) / 7) - 7 / 2| = 9 / 7 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 4) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 0) (by norm_num)]
    norm_num
  rw [hEq]
  calc
    ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (B (3 + (a : ℝ) / 7) - B (7 / 2))‖
        ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ‖χ a * (B (3 + (a : ℝ) / 7) - B (7 / 2))‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ‖B (3 + (a : ℝ) / 7) - B (7 / 2)‖ := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod 7))
    _ ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            (3 / 4 : ℝ) * |(3 + (a : ℝ) / 7) - 7 / 2| := by
          apply Finset.sum_le_sum
          intro a ha
          have ha_mem := Finset.mem_Icc.mp ha
          have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_mem.1
          have ha6 : (a : ℝ) ≤ 6 := by exact_mod_cast ha_mem.2
          have hxmem : (3 + (a : ℝ) / 7) ∈ Set.Icc (22 / 7 : ℝ) (27 / 7) := by
            constructor <;> nlinarith
          have hcenter : (7 / 2 : ℝ) ∈ Set.Icc (22 / 7 : ℝ) (27 / 7) := by norm_num
          have hb := tail_bracket_diff_le_k9v4m s hs0 hs1 ht0 ht1 hcenter hxmem
          rw [norm_sub_rev]
          exact hb
    _ = (3 / 4 : ℝ) * (9 / 7) := by rw [← Finset.mul_sum, hdist]
    _ ≤ 1 := by norm_num

/-- Assembly of `LEAF_main_term_lower_bound` from the five leaves. The scalar
`7 ^ (-s)` is pulled out of the norm, the vanishing seventh term is dropped,
the sum is split into its partial-sum and tail parts, and the reverse triangle
inequality combines the partial-sum lower bound with the tail upper bound. -/
theorem LEAF_main_term_lower_bound_split (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖(7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖
      ≥ (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
  have hdrop := LEAF_drop_seventh_term χ hχ s
  have hsplit := LEAF_split_partial_tail χ s
  have hlow := LEAF_partial_sum_lower_bound χ hχ s hs0 hs1 ht0 ht1
  have htail := LEAF_tail_norm_bound χ hχ s hs0 hs1 ht0 ht1
  rw [LEAF_scale_norm χ s, hdrop, hsplit]
  have hrev :
      ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ ≥
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
    have htri := norm_sub_norm_le
      (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)))
      (-(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
          ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)))
    rw [norm_neg, sub_neg_eq_add] at htri
    linarith only [htri, hlow, htail]
  have hp : 0 < (7 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_left hrev (le_of_lt hp)
  have hgoal :
      (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 ≤
      (7 : ℝ) ^ (-s.re) *
        ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := by
    calc
      (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2
          = (7 : ℝ) ^ (-s.re) *
            ((∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2) := by
              ring
      _ ≤ (7 : ℝ) ^ (-s.re) *
          ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
            (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
          ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
            (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
              ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
              s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := hmul
  exact hgoal

end LeanLab.HelfgottMajor.DecompF8919
