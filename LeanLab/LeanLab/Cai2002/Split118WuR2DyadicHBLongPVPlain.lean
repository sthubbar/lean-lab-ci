/-
The plain Polya-Vinogradov inequality, input of `leaf_wu_hb_pv_interval`.
J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121, citing [17]. ROUTE BURST
burst-20261212, session S2, KEEP GOING on target Cai2002, branch claude/Cai2002-S2-b1212-p3,
stacked on claude/Cai2002-S2-b1212-p2. See notes/burst-20261212/Cai2002-S2-b1212-p3.md.

* `leaf_wu_pv_plain`, class EASY, cited: for a primitive character chi mod f, f at least 2, every
  sum of chi(n) over an interval of integers is at most C sqrt f log f.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBLongPV

open Filter Finset Real ZMod
noncomputable section
namespace LeanLab.Cai2002

lemma pv_geom_norm (ζ : ℂ) (h1 : ζ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, ζ ^ n‖ * ‖ζ - 1‖ ≤ ‖ζ‖ ^ (b + 1) + ‖ζ‖ ^ (a + 1) := by
  rcases le_or_gt a b with hab | hab
  · have : ∑ n ∈ Ioc a b, ζ ^ n = ∑ n ∈ range (b + 1), ζ ^ n - ∑ n ∈ range (a + 1), ζ ^ n := by
      rw [← Finset.sum_Ico_eq_sub _ (by omega)]
      congr 1
      ext x; simp [Finset.mem_Ioc, Finset.mem_Ico]
    rw [this, ← norm_mul, sub_mul, geom_sum_mul, geom_sum_mul]
    calc ‖ζ ^ (b + 1) - 1 - (ζ ^ (a + 1) - 1)‖ = ‖ζ ^ (b + 1) - ζ ^ (a + 1)‖ := by ring_nf
      _ ≤ ‖ζ ^ (b + 1)‖ + ‖ζ ^ (a + 1)‖ := norm_sub_le _ _
      _ = _ := by simp
  · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity

lemma pv_geom_bound (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, (Complex.exp (2 * π * Complex.I * m / N)) ^ n‖ ≤
      (N : ℝ) / (2 * m) + (N : ℝ) / (2 * (N - m)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ζ := Complex.exp (2 * π * Complex.I * m / N) with hζ
  have hnorm : ‖ζ‖ = 1 := by
    rw [hζ, Complex.norm_exp]
    have : (2 * π * Complex.I * m / N).re = 0 := by
      simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.natCast_re]
    simp [this]
  have hζ' : ζ = Complex.exp (Complex.I * ((2 * π * m / N : ℝ) : ℂ)) := by
    rw [hζ]; congr 1; push_cast; ring
  have hsin_def : ‖ζ - 1‖ = 2 * Real.sin (π * m / N) := by
    rw [hζ', Complex.norm_exp_I_mul_ofReal_sub_one]
    have : 2 * π * m / N / 2 = π * m / N := by ring
    rw [this]
    have hs : 0 ≤ Real.sin (π * m / N) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos, (by exact_mod_cast hmN.le : (m : ℝ) ≤ N)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmNR : (m : ℝ) < N := by exact_mod_cast hmN
  set x := π * m / N with hx
  have hxpos : 0 < x := by positivity
  have hxlt : x < π := by
    rw [hx, div_lt_iff₀ hN]; nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos hxlt
  have hkey := pv_geom_norm ζ (by
    intro h; rw [h] at hsin_def; simp at hsin_def; linarith) a b
  rw [hnorm, one_pow, one_pow, hsin_def] at hkey
  have hS : ‖∑ n ∈ Ioc a b, ζ ^ n‖ ≤ 1 / Real.sin x := by
    rw [le_div_iff₀ hsinpos]; linarith
  refine hS.trans ?_
  have hpos1 : 0 < (N : ℝ) / (2 * m) := by positivity
  have hpos2 : 0 < (N : ℝ) / (2 * (N - m)) := by
    apply div_pos hN; linarith
  rcases le_or_gt x (π / 2) with hle | hgt
  · have := Real.mul_le_sin hxpos.le hle
    have h2 : 2 / π * x = 2 * m / N := by rw [hx]; field_simp
    rw [h2] at this
    have : 1 / Real.sin x ≤ N / (2 * m) := by
      rw [div_le_div_iff₀ hsinpos (by positivity)]
      have := (div_le_iff₀ hN).1 this
      nlinarith
    linarith
  · have hy : 0 ≤ π - x := by linarith
    have hy2 : π - x ≤ π / 2 := by linarith
    have := Real.mul_le_sin hy hy2
    rw [Real.sin_pi_sub] at this
    have h2 : 2 / π * (π - x) = 2 * (N - m) / N := by rw [hx]; field_simp
    rw [h2] at this
    have : 1 / Real.sin x ≤ N / (2 * (N - m)) := by
      have hNm : (0:ℝ) < N - m := by linarith
      rw [div_le_div_iff₀ hsinpos (by positivity)]
      have := (div_le_iff₀ hN).1 this
      nlinarith
    linarith

lemma pv_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (k : ZMod N) :
    (N : ℂ) * χ k = gaussSum χ stdAddChar * ∑ j : ZMod N, χ⁻¹ (-j) * stdAddChar (j * k) := by
  have h1 : (𝓕⁻ (𝓕 (fun j : ZMod N => χ j))) k = χ k := by
    rw [LinearEquiv.symm_apply_apply]
  rw [invDFT_apply] at h1
  have h2 : ∀ j : ZMod N, 𝓕 (fun j : ZMod N => χ j) j = χ⁻¹ (-j) * gaussSum χ stdAddChar :=
    fun j => hχ.fourierTransform_eq_inv_mul_gaussSum j
  simp only [h2, smul_eq_mul] at h1
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have : (N : ℂ) * χ k = (N : ℂ) * ((N : ℂ)⁻¹ * ∑ j : ZMod N, stdAddChar (j * k) * (χ⁻¹ (-j) * gaussSum χ stdAddChar)) := by rw [h1]
  rw [this, ← mul_assoc, mul_inv_cancel₀ hN, one_mul, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma pv_gauss_norm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = N := by
  have h := pv_inv χ hχ 1
  simp only [mul_one, map_one, mul_one] at h
  have h3 : ∑ j : ZMod N, χ⁻¹ (-j) * stdAddChar j = star (gaussSum χ stdAddChar) := by
    rw [star_gaussSum_eq]
    unfold gaussSum
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [AddChar.inv_apply]
  rw [h3] at h
  have : (‖gaussSum χ stdAddChar‖ : ℂ) ^ 2 = N := by
    rw [← Complex.mul_conj']
    simpa [mul_comm] using h.symm
  exact_mod_cast this

lemma pv_sum_zmod (N : ℕ) [NeZero N] (G : ℕ → ℝ) :
    ∑ j : ZMod N, G j.val = ∑ m ∈ range N, G m := by
  refine Finset.sum_bij (fun j _ => j.val) (fun j _ => ?_) (fun a _ b _ h => ?_)
    (fun m hm => ?_) (fun _ _ => rfl)
  · exact Finset.mem_range.2 (ZMod.val_lt j)
  · exact ZMod.val_injective N h
  · exact ⟨(m : ZMod N), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hm)⟩

lemma pv_harm (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Ico 1 N, ((N : ℝ) / (2 * m) + (N : ℝ) / (2 * (N - m))) ≤ N * (1 + Real.log N) := by
  have hrefl : ∑ m ∈ Ico 1 N, (N : ℝ) / (2 * ((N : ℝ) - m)) = ∑ m ∈ Ico 1 N, (N : ℝ) / (2 * m) := by
    refine Finset.sum_nbij' (fun m => N - m) (fun m => N - m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      rw [Nat.cast_sub (by omega)]
  rw [Finset.sum_add_distrib, hrefl]
  have h1 : ∑ m ∈ Ico 1 N, (N : ℝ) / (2 * m) = (N : ℝ) / 2 * (harmonic (N - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    have : Ico 1 N = Icc 1 (N - 1) := by ext x; simp [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [this]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  have h2 := harmonic_le_one_add_log (N - 1)
  have h3 : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N - 1) with h | h
    · rw [h]; simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : N - 1 ≤ N))
  rw [h1]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans (by linarith : 1 + Real.log ((N - 1 : ℕ) : ℝ) ≤ 1 + Real.log N)) hN0]

lemma pv_inner {N : ℕ} [NeZero N] (j : ZMod N) (hj : j ≠ 0) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, (stdAddChar (j * (n : ZMod N)) : ℂ)‖ ≤
      (N : ℝ) / (2 * j.val) + (N : ℝ) / (2 * (N - j.val)) := by
  have hv : 1 ≤ j.val := Nat.one_le_iff_ne_zero.2 (by simpa [ZMod.val_eq_zero] using hj)
  have hvN : j.val < N := ZMod.val_lt j
  have := pv_geom_bound N j.val hv hvN a b
  refine le_of_eq_of_le ?_ this
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (j * (n : ZMod N)) = (((j.val * n : ℕ) : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, stdAddChar_coe, ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

/-- PROVED: Wu 1993 page 121, citing [17], the Polya-Vinogradov inequality: for a primitive chi mod f,
f at least 2, every sum of chi(n) over an interval a < n at most b is at most 3 sqrt f log f. The
proof expands chi in Gauss sums by Fourier inversion on ZMod f, uses the Gauss sum norm sqrt f,
bounds each geometric sum by 1 over the sine, and sums the harmonic series. -/
theorem leaf_wu_pv_plain :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ∀ a b : ℕ, ‖∑ n ∈ Ioc a b, χ (n : ZMod f)‖ ≤ C * Real.sqrt f * Real.log f := by
  refine ⟨3, by norm_num, ?_⟩
  intro f hf χ hχ a b
  haveI : NeZero f := ⟨by omega⟩
  haveI : Fact (1 < f) := ⟨by omega⟩
  have hfpos : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
  have hτ := pv_gauss_norm χ hχ
  have hexp : (f : ℂ) * ∑ n ∈ Ioc a b, χ (n : ZMod f) =
      gaussSum χ stdAddChar * ∑ j : ZMod f, χ⁻¹ (-j) *
        ∑ n ∈ Ioc a b, (stdAddChar (j * (n : ZMod f)) : ℂ) := by
    rw [Finset.mul_sum]
    simp_rw [pv_inv χ hχ]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hterm : ∀ j : ZMod f, ‖χ⁻¹ (-j) * ∑ n ∈ Ioc a b, (stdAddChar (j * (n : ZMod f)) : ℂ)‖ ≤
      (fun m : ℕ => if m = 0 then (0 : ℝ) else (f : ℝ) / (2 * m) + (f : ℝ) / (2 * (f - m))) j.val := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have : χ⁻¹ (-(0 : ZMod f)) = 0 := by
        rw [neg_zero]; exact MulChar.map_nonunit _ not_isUnit_zero
      rw [this, zero_mul, norm_zero]
      simp
    · have hv : j.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hj
      simp only [hv, if_false]
      rw [norm_mul]
      have h1 : ‖χ⁻¹ (-j)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h2 := pv_inner j hj a b
      calc _ ≤ 1 * ‖∑ n ∈ Ioc a b, (stdAddChar (j * (n : ZMod f)) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h2
  have hsum : ∑ j : ZMod f, ‖χ⁻¹ (-j) * ∑ n ∈ Ioc a b, (stdAddChar (j * (n : ZMod f)) : ℂ)‖ ≤
      f * (1 + Real.log f) := by
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [pv_sum_zmod f (fun m : ℕ => if m = 0 then (0 : ℝ) else (f : ℝ) / (2 * m) + (f : ℝ) / (2 * (f - m)))]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [if_true, zero_add]
    refine le_trans (le_of_eq ?_) (pv_harm f hf)
    refine Finset.sum_congr rfl fun m hm => ?_
    have : m ≠ 0 := by simp [Finset.mem_Ico] at hm; omega
    simp [this]
  have hnorm := congrArg norm hexp
  rw [norm_mul, norm_mul, Complex.norm_natCast] at hnorm
  have hsq : ‖gaussSum χ stdAddChar‖ = Real.sqrt f := by
    rw [← hτ, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq] at hnorm
  have hle : (f : ℝ) * ‖∑ n ∈ Ioc a b, χ (n : ZMod f)‖ ≤ Real.sqrt f * (f * (1 + Real.log f)) := by
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (Real.sqrt_nonneg _)
  have hlog : (1 : ℝ) ≤ 2 * Real.log f := by
    have h2 : Real.log 2 ≤ Real.log f := Real.log_le_log (by norm_num) (by exact_mod_cast hf)
    have := Real.log_two_gt_d9
    linarith
  have hs := Real.sqrt_nonneg (f : ℝ)
  have : ‖∑ n ∈ Ioc a b, χ (n : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
    have : (f : ℝ) * ‖∑ n ∈ Ioc a b, χ (n : ZMod f)‖ ≤ (f : ℝ) * (Real.sqrt f * (1 + Real.log f)) := by
      linarith [hle]
    exact le_of_mul_le_mul_left this hfpos
  nlinarith [mul_nonneg hs (by linarith : 0 ≤ 2 * Real.log f - 1)]

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf_wu_pv_plain
