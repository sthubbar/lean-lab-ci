import LeanLab.Halupczok2012.CharacterWindow831
import LeanLab.Halupczok2012.U1452MainTermMV
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.Halupczok2012.U1462Pointwise
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129
import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136bSigmaZero
import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Minor
import LeanLab.Halupczok2012.Decomp598Pointwise
import LeanLab.Perelli1996.DivMeanSum

/-!
Finite Fourier and progression steps for Kawada 1993 displays 3.5, 3.6 and 4.1 to 4.5,
with the adapted intervals of Halupczok pages 338 to 339. The major arc model counts the
exact integer window in display 3.9 and uses the least common multiple in display 3.14.
https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Kawada831

open Finset Filter MeasureTheory Decomp598Theorem6LeavesKawada
open scoped Classical


/-- LEAF. Kawada page 50 display 4.1. Class MEDIUM.
Bessel on a measurable part of the unit interval for a finite set of frequencies. -/
theorem leaf_restricted_bessel (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Icc a (a + 1)) (T : Finset ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∑ n ∈ T, ‖∫ x in s, Complex.exp (2 * Real.pi * Complex.I * (-(n : ℝ) * x : ℝ)) * f x‖ ^ 2 ≤
      ∫ x in s, ‖f x‖ ^ 2 := by
  let g := s.indicator f
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    (s := Set.Icc a (a + 1))
  have hM0 : 0 ≤ M := (norm_nonneg (f a)).trans (hM a (by simp))
  have hab : a < a + 1 := by linarith
  have hLp : MemLp g 2 (volume.restrict (Set.Ioc a (a + 1))) := by
    apply MemLp.of_bound (hf.measurable.indicator hs).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hm : x ∈ s
    · exact (Set.indicator_of_mem hm f ▸ hM x (hsub hm))
    · simp [Set.indicator_of_notMem hm, hM0]
  have henergy := sum_le_hasSum T (fun _ _ => sq_nonneg _) (hasSum_sq_fourierCoeffOn hab hLp)
  have hset : (volume : Measure ℝ).restrict (Set.Ioc a (a + 1) ∩ s) = volume.restrict s := by
    apply Measure.restrict_congr_set
    filter_upwards [Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a) (b := a + 1)] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx.mpr (hsub h), h⟩⟩
  have hres : (volume.restrict (Set.Ioc a (a + 1))).restrict s = volume.restrict s := by
    rw [Measure.restrict_restrict hs, Set.inter_comm, hset]
  have hcoeff (n : ℤ) : fourierCoeffOn hab g n =
      ∫ x in s, Complex.exp (2 * Real.pi * Complex.I * (-(n : ℝ) * x : ℝ)) * f x := by
    rw [fourierCoeffOn_eq_integral, add_sub_cancel_left, div_one, one_smul,
      intervalIntegral.integral_of_le hab.le, ← hres]
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · simp only [g, Set.indicator_of_mem hx, fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
    · simp [g, Set.indicator_of_notMem hx]
  have hnorm : (∫ x in a..a + 1, ‖g x‖ ^ 2) = ∫ x in s, ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← hres, ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s <;> simp [g, hx]
  simpa only [hcoeff, hnorm, add_sub_cancel_left, inv_one, one_smul] using henergy

/-- LEAF. Kawada page 51 display 4.5. Class EASY.
Summing over the moduli counts each nonzero frequency at most once per positive divisor.
The zero frequency is counted for all positive moduli in the sum. -/
theorem leaf_frequency_divisors (N : ℕ) (T : Finset ℤ) (hzero : 0 ∈ T)
    (F : ℤ → ℝ) (hF : ∀ r ∈ T, 0 ≤ F r) :
    (∑ q ∈ Icc 1 N, ∑ r ∈ T.filter (fun r => (q : ℤ) ∣ r), F r) ≤
      N * F 0 + ∑ r ∈ T.erase 0, (r.natAbs.divisors.card : ℝ) * F r := by
  simp_rw [sum_filter]
  rw [sum_comm, ← sum_erase_add _ _ hzero]
  have hcard (r : ℤ) (hr : r ≠ 0) :
      ((Icc 1 N).filter (fun q : ℕ => (q : ℤ) ∣ r)).card ≤ r.natAbs.divisors.card := by
    apply card_le_card
    intro q hq
    refine Nat.mem_divisors.mpr ⟨?_, by simpa using hr⟩
    simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hq).2
  have hmain (r : ℤ) (hr : r ∈ T.erase 0) :
      (∑ q ∈ Icc 1 N, if (q : ℤ) ∣ r then F r else 0) ≤ (r.natAbs.divisors.card : ℝ) * F r := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard r (ne_of_mem_erase hr))
      (hF r (mem_of_mem_erase hr))
  simpa [Nat.card_Icc, add_comm] using add_le_add_right (sum_le_sum hmain) (N * F 0)

/-- LEAF. Kawada page 51 displays 4.3 and 4.4. Class MEDIUM.
A progression polynomial has one autocorrelation coefficient for each signed difference of
its indices. Each coefficient is bounded by the progression count times the squared weight. -/
theorem leaf_progression_window_energy (a X Y L : ℝ) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (s : Set ℝ) (hsub : s ⊆ Set.Icc a (a + 1)) (H : ℝ → ℝ) (hH : Continuous H)
    (U : Finset ℕ) (q : ℕ) (hq : 0 < q) (w : ℕ → ℝ)
    (hU : ∀ p ∈ U, X < (p : ℝ) ∧ (p : ℝ) ≤ X + Y)
    (hmod : ∀ p ∈ U, ∀ j ∈ U, (p : ℤ) ≡ j [ZMOD q])
    (hw : ∀ p ∈ U, 0 ≤ w p ∧ w p ≤ L) :
    (∫ x in s, H x * ‖∑ p ∈ U, (w p : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((p : ℝ) * x : ℝ))‖ ^ 2) ≤
      (Y / q + 1) * L ^ 2 *
        ∑ r ∈ (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).filter (fun r => (q : ℤ) ∣ r),
          ‖∫ x in s, (H x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) * x : ℝ))‖ := by
  let phase := fun (r : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) * x : ℝ))
  let d := fun u : ℕ × ℕ => (u.1 : ℤ) - u.2
  let T := (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).filter (fun r => (q : ℤ) ∣ r)
  let F := fun r : ℤ => ∫ x in s, (H x : ℂ) * phase r x
  have h0 (r : ℤ) : Continuous fun x : ℝ => (H x : ℂ) * phase r x := by
    dsimp [phase]
    fun_prop
  have hmaps (u : ℕ × ℕ) (hu : u ∈ U ×ˢ U) : d u ∈ T := by
    obtain ⟨hp, hj⟩ := mem_product.mp hu
    have hu1 := hU _ hp
    have hu2 := hU _ hj
    have h1 : |((u.1 : ℝ) - (u.2 : ℝ))| ≤ Y := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : ((d u).natAbs : ℝ) = |(u.1 : ℝ) - (u.2 : ℝ)| := by
      simp [d, Nat.cast_natAbs]
    have hfloor : (d u).natAbs ≤ ⌊Y⌋₊ := Nat.le_floor (habs.trans_le h1)
    have hfloor' : ((d u).natAbs : ℤ) ≤ ⌊Y⌋₊ := by exact_mod_cast hfloor
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, (hmod _ hj _ hp).dvd⟩
    · exact (neg_le_neg hfloor').trans (by omega)
    · exact Int.le_natAbs.trans hfloor'
  have hphase (p j : ℕ) (x : ℝ) :
      phase p x * starRingEnd ℂ (phase j x) = phase ((p : ℤ) - j) x := by
    simp only [phase, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, Int.cast_sub, Int.cast_natCast]
    congr 1
    push_cast
    ring
  have hpoint (x : ℝ) :
      ((H x * ‖∑ p ∈ U, (w p : ℂ) * phase p x‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ U ×ˢ U, ((w u.1 * w u.2 : ℝ) : ℂ) * ((H x : ℂ) * phase (d u) x) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    apply sum_congr rfl
    rintro ⟨p, j⟩ _
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, d]
    rw [← hphase]
    ring
  have hsum :
      ((∫ x in s, H x * ‖∑ p ∈ U, (w p : ℂ) * phase p x‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ U ×ˢ U, ((w u.1 * w u.2 : ℝ) : ℂ) * F (d u) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, F]
    · intro u _
      exact (((h0 (d u)).const_mul _).integrableOn_Icc).mono_set hsub
  have hbound (r : ℤ) :
      ∑ u ∈ (U ×ˢ U).filter (fun u => d u = r), w u.1 * w u.2 * ‖F (d u)‖ ≤
        ((Y / q + 1) * L ^ 2) * ‖F r‖ := by
    let V := (U ×ˢ U).filter (fun u => d u = r)
    have hcount : V.card ≤ U.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro u hu
        exact (mem_product.mp (mem_filter.mp hu).1).1
      · intro u hu v hv huv
        have hdu := (mem_filter.mp (show u ∈ V from hu)).2
        have hdv := (mem_filter.mp (show v ∈ V from hv)).2
        apply Prod.ext huv
        change u.1 = v.1 at huv
        dsimp [d] at hdu hdv
        omega
    have hUcard : (U.card : ℝ) ≤ Y / q + 1 := card_cong_le hq hY hU hmod
    calc
      _ ≤ ∑ _u ∈ V, L ^ 2 * ‖F r‖ := by
        apply sum_le_sum
        intro u hu
        obtain ⟨hu', hr⟩ := mem_filter.mp hu
        obtain ⟨hp, hj⟩ := mem_product.mp hu'
        rw [hr]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [sq] using mul_le_mul (hw _ hp).2 (hw _ hj).2 (hw _ hj).1 hL
      _ = (V.card : ℝ) * (L ^ 2 * ‖F r‖) := by simp
      _ ≤ (Y / q + 1) * (L ^ 2 * ‖F r‖) :=
        mul_le_mul_of_nonneg_right ((show (V.card : ℝ) ≤ U.card by exact_mod_cast hcount).trans hUcard)
          (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  change _ ≤ (Y / q + 1) * L ^ 2 * ∑ r ∈ T, ‖F r‖
  calc
    _ ≤ ‖((∫ x in s, H x * ‖∑ p ∈ U, (w p : ℂ) * phase p x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ∑ u ∈ U ×ˢ U, w u.1 * w u.2 * ‖F (d u)‖ := by
      rw [hsum]
      refine (norm_sum_le _ _).trans_eq ?_
      apply sum_congr rfl
      intro u hu
      obtain ⟨hp, hj⟩ := mem_product.mp hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw _ hp).1 (hw _ hj).1)]
    _ ≤ _ := by
      rw [← sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      exact sum_le_sum fun r _ => hbound r

/-- LEAF. Kawada page 51 display 4.5 and page 52, the proof of display 3.5. Class MEDIUM.
Bessel and the divisor count separate the weighted progression energy into its zero frequency
and a nonzero term controlled by the fourth moment of the unrestricted polynomial. -/
theorem leaf_minor_weighted_energy (a X Y L : ℝ) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Set.Icc a (a + 1))
    (P : ℝ → ℂ) (hP : Continuous P) (U : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (N : ℕ) (hN : (N : ℝ) ≤ Y) (T : Finset ℤ)
    (hU : ∀ q p, p ∈ U q → X < (p : ℝ) ∧ (p : ℝ) ≤ X + Y)
    (hmod : ∀ q p, p ∈ U q → ∀ j ∈ U q, (p : ℤ) ≡ j [ZMOD q])
    (hw : ∀ q p, p ∈ U q → 0 ≤ w p ∧ w p ≤ L) :
    let e := fun (r : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) * x : ℝ))
    (∑ q ∈ Icc 1 N, (q : ℝ) * ∑ m ∈ T,
      ‖∫ x in s, e (-m) x * ((∑ p ∈ U q, (w p : ℂ) * e p x) * P x)‖ ^ 2) ≤
      2 * Y * L ^ 2 * ((N : ℝ) * (∫ x in s, ‖P x‖ ^ 2) +
        Real.sqrt ((∑ r ∈ (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).erase 0,
          (r.natAbs.divisors.card : ℝ) ^ 2) * (∫ x in s, ‖P x‖ ^ 4))) := by
  let e := fun (r : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) * x : ℝ))
  let W := fun q x => ∑ p ∈ U q, (w p : ℂ) * e p x
  let R := Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊
  let G := fun x : ℝ => ‖P x‖ ^ 2
  let F := fun r => ‖∫ x in s, (G x : ℂ) * e r x‖
  have hG : Continuous G := hP.norm.pow 2
  have hF (r : ℤ) : 0 ≤ F r := norm_nonneg _
  have hrow (q : ℕ) (hq : q ∈ Icc 1 N) :
      (q : ℝ) * (∑ m ∈ T, ‖∫ x in s, e (-m) x * (W q x * P x)‖ ^ 2) ≤
        (2 * Y * L ^ 2) * ∑ r ∈ R.filter (fun r => (q : ℤ) ∣ r), F r := by
    have hqpos : 0 < q := (mem_Icc.mp hq).1
    have hqY : (q : ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hN
    have hW : Continuous (W q) := by
      refine continuous_finsetSum _ fun i _ => ?_
      dsimp [e]
      fun_prop
    have hb := leaf_restricted_bessel a s hs hsub T (hW.mul hP)
    have hi := leaf_progression_window_energy a X Y L hY hL s hsub G hG (U q) q hqpos w
      (hU q) (hmod q) (hw q)
    have hnorm : (∫ x in s, ‖W q x * P x‖ ^ 2) = ∫ x in s, G x * ‖W q x‖ ^ 2 := by
      simp only [G, norm_mul, mul_pow, mul_comm]
    have hphase (m : ℤ) (x : ℝ) : e (-m) x =
        Complex.exp (2 * Real.pi * Complex.I * (-(m : ℝ) * x : ℝ)) := by simp [e]
    have hb' : (∑ m ∈ T, ‖∫ x in s, e (-m) x * (W q x * P x)‖ ^ 2) ≤
        (Y / q + 1) * L ^ 2 * ∑ r ∈ R.filter (fun r => (q : ℤ) ∣ r), F r := by
      simp_rw [hphase]
      apply hb.trans
      simp only [Pi.mul_apply, hnorm]
      exact hi
    have hden : (q : ℝ) * (Y / q + 1) = Y + q := by
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      field_simp
    refine (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_assoc, hden]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun r _ => hF r)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hzero : 0 ∈ R := by simp [R]
  have hzeroF : F 0 = ∫ x in s, ‖P x‖ ^ 2 := by
    dsimp [F, e, G]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact integral_nonneg fun x => sq_nonneg _
  have hfour : (∑ r ∈ R.erase 0, F r ^ 2) ≤ ∫ x in s, ‖P x‖ ^ 4 := by
    let Gc := fun x => (G x : ℂ)
    have hc : Continuous Gc := Complex.continuous_ofReal.comp hG
    have hb := leaf_restricted_bessel a s hs hsub ((R.erase 0).image fun r => -r) hc
    rw [sum_image (fun x _ y _ hxy => neg_injective hxy)] at hb
    convert hb using 1
    · apply sum_congr rfl
      intro r _
      simp only [F, Int.cast_neg, neg_neg, e, Gc, mul_comm]
    · apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [Gc, G, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P x‖)]
        ring
  have hcs : (∑ r ∈ R.erase 0, (r.natAbs.divisors.card : ℝ) * F r) ≤
      Real.sqrt ((∑ r ∈ R.erase 0, (r.natAbs.divisors.card : ℝ) ^ 2) * (∫ x in s, ‖P x‖ ^ 4)) := by
    apply Real.le_sqrt_of_sq_le
    exact (sum_mul_sq_le_sq_mul_sq (R.erase 0) (fun r => (r.natAbs.divisors.card : ℝ)) F).trans
      (mul_le_mul_of_nonneg_left hfour (sum_nonneg fun _ _ => sq_nonneg _))
  change _ ≤ (2 * Y * L ^ 2) * _
  calc
    _ ≤ ∑ q ∈ Icc 1 N, (2 * Y * L ^ 2) * ∑ r ∈ R.filter (fun r => (q : ℤ) ∣ r), F r :=
      sum_le_sum hrow
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (leaf_frequency_divisors N R hzero F fun r _ => hF r).trans
      rw [hzeroF]
      exact add_le_add_right hcs _

/-- LEAF. Kawada page 52, the divisor moment used after display 4.5. Class EASY.
The divisor square sum over the signed nonzero frequencies is bounded by twice the
ordinary divisor square sum over the positive frequencies. -/
theorem leaf_signed_divisor_squares (N : ℕ) :
    ∑ r ∈ (Icc (-(N : ℤ)) N).erase 0, (r.natAbs.divisors.card : ℝ) ^ 2 =
      2 * ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 := by
  let U := (Icc 1 N) ×ˢ (univ : Finset Bool)
  let sgn := fun u : ℕ × Bool => if u.2 then (u.1 : ℤ) else -(u.1 : ℤ)
  have hs : U.image sgn = (Icc (-(N : ℤ)) N).erase 0 := by
    ext r
    simp only [mem_image, mem_erase, mem_Icc]
    constructor
    · rintro ⟨⟨n, b⟩, hu, rfl⟩
      have hn := mem_Icc.mp (mem_product.mp hu).1
      cases b <;> dsimp [sgn] <;> omega
    · rintro ⟨hr, hlo, hhi⟩
      refine ⟨⟨r.natAbs, decide (0 ≤ r)⟩, ?_, ?_⟩
      · exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_univ _⟩
      · by_cases h : 0 ≤ r
        · simp [sgn, h, Int.natAbs_of_nonneg h]
        · simp [sgn, h, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
  have hinj : Set.InjOn sgn U := by
    rintro ⟨n, b⟩ hu ⟨m, c⟩ hv he
    have hn := mem_Icc.mp (mem_product.mp (show (n, b) ∈ U from hu)).1
    have hm := mem_Icc.mp (mem_product.mp (show (m, c) ∈ U from hv)).1
    cases b <;> cases c <;> simp [sgn] at he ⊢ <;> omega
  rw [← hs, sum_image hinj, sum_product]
  simp [sgn, two_mul, sum_add_distrib]

/-- LEAF. Kawada page 52, the variance estimate used after display 4.5.
Class EASY. The unrestricted prime polynomial has full period energy at most the
window count times the squared logarithmic weight bound. -/
theorem leaf_p3_period_energy (X1 X2 Y L : ℝ) (hY : 1 ≤ Y) (hL : 0 ≤ L)
    (hlog : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ 2 * X1 + 2 * Y - X2 → Real.log p ≤ L) :
    (∫ x in unitDom X1, ‖P3 X1 X2 Y x‖ ^ 2) ≤ 4 * Y * L ^ 2 := by
  let a := X1 ^ (-(1 / 6) : ℝ)
  let V := (range (⌊2 * X1 + 2 * Y - X2⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
      2 * X1 - X2 - Y < p ∧ (p : ℝ) ≤ 2 * X1 + 2 * Y - X2)
  have hV (p : ℕ) (hp : p ∈ V) : 2 * X1 - X2 - Y < (p : ℝ) ∧
      (p : ℝ) ≤ (2 * X1 - X2 - Y) + 3 * Y := by
    obtain ⟨_, _, hlo, hhi⟩ := mem_filter.mp hp
    exact ⟨hlo, by linarith⟩
  have hw (p : ℕ) (hp : p ∈ V) : 0 ≤ Real.log p ∧ Real.log p ≤ L := by
    obtain ⟨_, hprime, _, hhi⟩ := mem_filter.mp hp
    exact ⟨Real.log_nonneg (by exact_mod_cast hprime.one_le), hlog p hprime hhi⟩
  have h := leaf_progression_window_energy a (2 * X1 - X2 - Y) (3 * Y) L (by positivity) hL
    (Set.Icc a (a + 1)) Set.Subset.rfl (fun _ => 1) continuous_const V 1 (by decide)
    (fun p => Real.log p) hV (fun p _ j _ => Int.modEq_one) hw
  have hphase (r : ℤ) :
      (∫ x in Set.Icc a (a + 1), Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) * x : ℝ))) =
        if r = 0 then 1 else 0 := by
    rw [← Fourier398.phase_integral r a]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
      push_cast
      ring_nf
  simp only [one_mul, Complex.ofReal_one, Nat.cast_one, div_one, one_dvd] at h
  simp_rw [hphase, apply_ite (norm : ℂ → ℝ), norm_one, norm_zero] at h
  rw [Finset.sum_ite_eq', ite_eq_left (by simp)] at h
  simp only [mul_one] at h
  have hu : unitDom X1 = Set.Icc a (a + 1) := by unfold unitDom; rw [add_comm]
  rw [hu]
  unfold P3 eA
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- LEAF. Kawada page 52 and display 3.5. Class MEDIUM.
The pointwise estimate for the unrestricted prime sum supplies the fourth moment
needed for the weighted minor arc estimate, after the diagonal term is absorbed. -/
theorem leaf_minor_moment_of_sup (X1 X2 Y Q A K c : ℝ) (a2 : ℤ)
    (hY : Real.exp 1 ≤ Y) (hQ : Q ≤ Y) (hQs : Q ≤ c * Y ^ (1 / 2 : ℝ))
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsmall : Real.log Y ^ (2 * A + 5) ≤ Y ^ (1 / 2 : ℝ))
    (hlog : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ max (X2 + Y) (2 * X1 + 2 * Y - X2) →
      Real.log p ≤ 3 * Real.log Y)
    (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ unitDom X1)
    (hSup : ∀ x ∈ s, ‖P3 X1 X2 Y x‖ ≤ K * Y * Real.log Y ^ (-(2 * A + 6))) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, (q : ℝ) * ∑ k ∈ kRange X1 Y,
      ‖∫ x in s, circF X1 X2 Y q a2 (2 * k) x‖ ^ 2) ≤
      (648 * c + 432 * K) * Y ^ 3 * Real.log Y ^ (-2 * A - 1) := by
  let L := Real.log Y
  let D := 2 * A + 6
  let P := P3 X1 X2 Y
  let a := X1 ^ (-(1 / 6) : ℝ)
  let T := (kRange X1 Y).image (fun k : ℕ => 2 * (k : ℤ))
  let U := fun q : ℕ => (range (⌊X2 + Y⌋₊ + 1)).filter (fun p : ℕ =>
    p.Prime ∧ X2 < (p : ℝ) ∧ (p : ℝ) ≤ X2 + Y ∧ (p : ℤ) ≡ a2 [ZMOD q])
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hY
  have hL0 : 0 < L := by linarith
  have hN : (⌊Q⌋₊ : ℝ) ≤ Y := by
    by_cases hQ0 : 0 ≤ Q
    · exact (Nat.floor_le hQ0).trans hQ
    · simp [Nat.floor_of_nonpos (le_of_not_ge hQ0), hY0.le]
  have hN' : (⌊Q⌋₊ : ℝ) ≤ c * Y ^ (1 / 2 : ℝ) := by
    by_cases hQ0 : 0 ≤ Q
    · exact (Nat.floor_le hQ0).trans hQs
    · simp [Nat.floor_of_nonpos (le_of_not_ge hQ0), mul_nonneg hc (Real.rpow_nonneg hY0.le _)]
  have hP : Continuous P := by
    unfold P P3
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (eA_continuous.comp (by fun_prop))
  have hu : unitDom X1 = Set.Icc a (a + 1) := by unfold unitDom; rw [add_comm]
  have hsb : s ⊆ Set.Icc a (a + 1) := hu ▸ hsub
  have hU (q p : ℕ) (hp : p ∈ U q) : X2 < (p : ℝ) ∧ (p : ℝ) ≤ X2 + Y :=
    ⟨(mem_filter.mp hp).2.2.1, (mem_filter.mp hp).2.2.2.1⟩
  have hmod (q p : ℕ) (hp : p ∈ U q) (j : ℕ) (hj : j ∈ U q) : (p : ℤ) ≡ j [ZMOD q] :=
    (mem_filter.mp hp).2.2.2.2.trans (mem_filter.mp hj).2.2.2.2.symm
  have hw (q p : ℕ) (hp : p ∈ U q) : 0 ≤ Real.log p ∧ Real.log p ≤ 3 * L := by
    have hPr := (mem_filter.mp hp).2.1
    exact ⟨Real.log_nonneg (by exact_mod_cast hPr.one_le), hlog p hPr ((hU q p hp).2.trans (le_max_left _ _))⟩
  have hB := leaf_minor_weighted_energy a X2 Y (3 * L) hY0.le (by positivity) s hs hsb P hP U
    (fun p => Real.log p) ⌊Q⌋₊ hN T hU hmod hw
  dsimp only at hB
  have hTin : Set.InjOn (fun k : ℕ => 2 * (k : ℤ)) (kRange X1 Y) := by
    intro k _ j _ hj
    change (2 : ℤ) * (k : ℤ) = 2 * (j : ℤ) at hj
    exact_mod_cast mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hj
  simp only [T] at hB
  simp_rw [sum_image hTin] at hB
  have hB' :
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (q : ℝ) * ∑ k ∈ kRange X1 Y,
        ‖∫ x in s, circF X1 X2 Y q a2 (2 * k) x‖ ^ 2) ≤
        2 * Y * (3 * L) ^ 2 * ((⌊Q⌋₊ : ℝ) * (∫ x in s, ‖P x‖ ^ 2) +
          Real.sqrt ((∑ r ∈ (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).erase 0,
            (r.natAbs.divisors.card : ℝ) ^ 2) * (∫ x in s, ‖P x‖ ^ 4))) := by
    refine le_trans (le_of_eq ?_) hB
    refine sum_congr rfl fun q _ => congrArg ((q : ℝ) * ·) ?_
    refine sum_congr rfl fun k _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      unfold circF P2 eA U P
      push_cast
      rw [mul_comm]
  have hmass : (∫ x in s, ‖P x‖ ^ 2) ≤ 36 * Y * L ^ 2 := by
    have hf : IntegrableOn (fun x => ‖P x‖ ^ 2) (unitDom X1) := by
      rw [hu]
      exact (hP.norm.pow 2).integrableOn_Icc
    calc
      _ ≤ ∫ x in unitDom X1, ‖P x‖ ^ 2 :=
        setIntegral_mono_set hf (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (Filter.Eventually.of_forall hsub)
      _ ≤ 4 * Y * (3 * L) ^ 2 := leaf_p3_period_energy X1 X2 Y _ hY1 (by positivity)
        (fun p hp hhi => hlog p hp (hhi.trans (le_max_right _ _)))
      _ = _ := by ring
  let V := K * Y * L ^ (-D)
  have hV : 0 ≤ V := by positivity
  have hfour : (∫ x in s, ‖P x‖ ^ 4) ≤ V ^ 2 * (36 * Y * L ^ 2) := by
    have hfi (n : ℕ) : IntegrableOn (fun x => ‖P x‖ ^ n) s :=
      (hP.norm.pow n).integrableOn_Icc.mono_set hsb
    calc
      _ ≤ ∫ x in s, V ^ 2 * ‖P x‖ ^ 2 := by
        apply integral_mono_ae (hfi 4) ((hfi 2).const_mul _)
        filter_upwards [ae_restrict_mem hs] with x hx
        have hb : ‖P x‖ ^ 2 ≤ V ^ 2 := by gcongr; exact hSup x hx
        calc
          _ = ‖P x‖ ^ 2 * ‖P x‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
  have hdiv : (∑ r ∈ (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).erase 0,
      (r.natAbs.divisors.card : ℝ) ^ 2) ≤ 16 * Y * L ^ 4 := by
    rw [leaf_signed_divisor_squares]
    -- The explicit first moment of the fourfold divisor count gives constant one.
    let N := ⌊Y⌋₊
    have hn1 : 1 ≤ N := Nat.le_floor (by simpa using hY1 : (↑(1 : ℕ) : ℝ) ≤ Y)
    have hn0 : (0 : ℝ) < N := by exact_mod_cast hn1
    have hnY : (N : ℝ) ≤ Y := Nat.floor_le hY0.le
    have hD' : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2) ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
      calc
        _ ≤ ∑ n ∈ Icc 1 N, (LeanLab.Perelli1996.Section2.divisorCount 4 n : ℝ) := by
          apply sum_le_sum
          intro n _
          rw [LeanLab.Perelli1996.DivMean.card_divisors_eq_divisorCount]
          exact_mod_cast LeanLab.Perelli1996.Divisor103.divisorCount_sq_le 2 n
        _ ≤ _ := by
          have hset : Icc 1 N = Ioc 0 N := by ext n; simp; omega
          rw [hset]
          exact LeanLab.Perelli1996.Divisor103.divisor_first_moment 3 N
    have hlogN : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
    have hlogNY : 1 + Real.log (N : ℝ) ≤ 2 * L := by linarith [Real.log_le_log hn0 hnY]
    calc
      _ ≤ 2 * ((N : ℝ) * (1 + Real.log N) ^ 3) := mul_le_mul_of_nonneg_left hD' (by norm_num)
      _ ≤ 2 * (Y * (2 * L) ^ 3) := by gcongr
      _ = 16 * Y * L ^ 3 := by ring
      _ ≤ _ := by have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by decide); gcongr
  have hD0 : 0 ≤ ∫ x in s, ‖P x‖ ^ 4 := integral_nonneg fun _ => by positivity
  have hoff : Real.sqrt ((∑ r ∈ (Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊).erase 0,
      (r.natAbs.divisors.card : ℝ) ^ 2) * (∫ x in s, ‖P x‖ ^ 4)) ≤ 24 * Y * L ^ 3 * V := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (16 * Y * L ^ 4) * (V ^ 2 * (36 * Y * L ^ 2)) :=
        mul_le_mul hdiv hfour hD0 (by positivity)
      _ = _ := by ring
  have hyhalf : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]
    norm_num
  have hdiag : (⌊Q⌋₊ : ℝ) * (∫ x in s, ‖P x‖ ^ 2) ≤
      (36 * c) * Y ^ 2 * L ^ (-2 * A - 3) := by
    have hscale : L ^ 2 ≤ L ^ (-2 * A - 3) * Y ^ (1 / 2 : ℝ) := by
      calc
        _ = L ^ (-2 * A - 3) * L ^ (2 * A + 5) := by
          rw [← Real.rpow_add hL0, show -2 * A - 3 + (2 * A + 5) = (2 : ℝ) by ring]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hL0.le _)
    have hm0 : 0 ≤ ∫ x in s, ‖P x‖ ^ 2 := integral_nonneg fun _ => by positivity
    calc
      _ ≤ (c * Y ^ (1 / 2 : ℝ)) * (36 * Y * L ^ 2) :=
        mul_le_mul hN' hmass hm0 (by positivity)
      _ ≤ (c * Y ^ (1 / 2 : ℝ)) * (36 * Y * (L ^ (-2 * A - 3) * Y ^ (1 / 2 : ℝ))) := by gcongr
      _ = (36 * c) * Y * L ^ (-2 * A - 3) *
          (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hyhalf]; ring
  have hoff' : 24 * Y * L ^ 3 * V = (24 * K) * Y ^ 2 * L ^ (-2 * A - 3) := by
    dsimp [V, D]
    have hh : L ^ 3 * L ^ (-(2 * A + 6)) = L ^ (-2 * A - 3) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [← hh]
    ring
  apply hB'.trans
  rw [hoff'] at hoff
  calc
    _ ≤ 2 * Y * (3 * L) ^ 2 * ((36 * c) * Y ^ 2 * L ^ (-2 * A - 3) +
        (24 * K) * Y ^ 2 * L ^ (-2 * A - 3)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) (by positivity)
    _ = _ := by
      have hh : L ^ 2 * L ^ (-2 * A - 3) = L ^ (-2 * A - 1) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
        congr 1
        push_cast
        ring
      change _ = (648 * c + 432 * K) * Y ^ 3 * L ^ (-2 * A - 1)
      rw [← hh]
      ring

/-- LEAF. Kawada page 46 Lemma 2 and pages 47 to 52 displays 3.5 and 3.6, adapted on
Halupczok pages 338 to 339. Class MEDIUM. CONDITIONAL ON the adapted prime supremum.
The pointwise estimate alone supplies the missing analytic input to the sealed first moment. -/
theorem leaf_minor_arcs_of_prime_sup
    (hP : ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C →
      ∀ c1 : ℝ, 0 < c1 → ∃ K Y0 : ℝ, 0 ≤ K ∧
      ∀ X1 X2 Y : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y → Y ≤ X1 → Y ≤ X2 →
        X2 ≤ 2 * X1 - Y → ∀ x ∈ unitDom X1 \ kMajor A C Y,
          ‖P3 X1 X2 Y x‖ ≤ K * Y * Real.log Y ^ (-(2 * A + 6))) :
    type_of% @Decomp598Theorem6LeavesKawada.leaf_minor_arcs := by
  intro A ε hA hε
  obtain ⟨C0, hh⟩ := hP A ε hA hε
  refine ⟨C0, fun C hC => ⟨1, by norm_num, ?_⟩⟩
  intro c1 c3 hc1 hc3 a2
  obtain ⟨K, Y0, hK, hSup⟩ := hh C hC c1 hc1
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * A + 5)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hsmall
  let M := 648 * c3 + 432 * K
  have hM : 0 ≤ M := by dsimp [M]; linarith
  refine ⟨2 * Real.sqrt M, max (max Y0 Y1) (max (Real.exp 1) (max (4 / c1 ^ 2) (c3 ^ 2))), ?_⟩
  intro X1 X2 Y Q hY0 hlen hYx hYx2 hX2 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY0)
  have hYpos : 0 < Y := (Real.exp_pos 1).trans_le hYe
  have hYone : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX1one : 1 ≤ X1 := hYone.trans hYx
  have hXzero : 0 ≤ X1 := hYpos.le.trans hYx
  let L := Real.log Y
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hYe
  have hL0 : 0 < L := by linarith
  have hc1Y : 4 / c1 ^ 2 ≤ Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY0))
  have hc3Y : c3 ^ 2 ≤ Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY0))
  have hs : c1 * Real.sqrt X1 ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1one (by linarith)) hc1.le).trans hlen
  have hs' : c1 ^ 2 * X1 ≤ Y ^ 2 := by
    calc
      _ = (c1 * Real.sqrt X1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hXzero]
      _ ≤ _ := by gcongr
  have hXpow : 4 * X1 ≤ Y ^ 3 := by
    have h4 : 4 ≤ Y * c1 ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc1)).mp hc1Y
    calc
      _ ≤ (Y * c1 ^ 2) * X1 := mul_le_mul_of_nonneg_right h4 hXzero
      _ = Y * (c1 ^ 2 * X1) := by ring
      _ ≤ Y * Y ^ 2 := mul_le_mul_of_nonneg_left hs' hYpos.le
      _ = _ := by ring
  have hlog (p : ℕ) (hp : p.Prime) (hpX : (p : ℝ) ≤ max (X2 + Y) (2 * X1 + 2 * Y - X2)) :
      Real.log p ≤ 3 * L := by
    have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hx : max (X2 + Y) (2 * X1 + 2 * Y - X2) ≤ 4 * X1 := by
      apply max_le <;> linarith
    have := Real.log_le_log hpp (hpX.trans (hx.trans hXpow))
    simpa [Real.log_pow, L] using this
  have hQsqrt : Q ≤ c3 * Y ^ (1 / 2 : ℝ) := by
    have hxinv : X2 ^ (-(1 / 2) : ℝ) ≤ Y ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hYpos hYx2 (by norm_num)
    have hLinv : L ^ (-1 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
    calc
      _ ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * L ^ (-1 : ℝ) := hQ2
      _ ≤ c3 * Y * Y ^ (-(1 / 2) : ℝ) * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hxinv (by positivity)) hLinv (by positivity) (by positivity)
      _ = _ := by
        rw [mul_one, mul_assoc]
        congr 1
        calc
          _ = Y ^ (1 : ℝ) * Y ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hYpos]; norm_num
  have hQY : Q ≤ Y := by
    apply hQsqrt.trans
    have hcS : c3 ≤ Real.sqrt Y := (Real.le_sqrt hc3.le hYpos.le).mpr hc3Y
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right hcS (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hYpos.le)
  have hcl : L ^ (2 * A + 5) ≤ Y ^ (1 / 2 : ℝ) := by
    have h := hY1 Y ((le_max_right _ _).trans ((le_max_left _ _).trans hY0))
    simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hYpos.le _), one_mul] using h
  let s := unitDom X1 \ kMajor A C Y
  have hsm : MeasurableSet s := measurableSet_Icc.diff (majorArcs_measurable _ _)
  have hmoment := leaf_minor_moment_of_sup X1 X2 Y Q A K c3 a2 hYe hQY hQsqrt hK hc3.le hcl hlog
    s hsm Set.sdiff_subset (hSup X1 X2 Y ((le_max_left _ _).trans ((le_max_left _ _).trans hY0))
      hlen hYx hYx2 hX2)
  let I := fun q k : ℕ => ‖∫ x in s, circF X1 X2 Y q a2 (2 * k) x‖
  have hcs := Decomp598Theorem6LeavesKawadaS136Minor.cauchy_schwarz_display36
    (Icc 1 ⌊Q⌋₊) (kRange X1 Y) I (fun _ _ => norm_nonneg _) (fun q hq => (mem_Icc.mp hq).1)
  have hN : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ1 : (↑(1 : ℕ) : ℝ) ≤ Q)
  have hN0 : (0 : ℝ) < ⌊Q⌋₊ := by exact_mod_cast hN
  have hhr : (∑ q ∈ Icc 1 ⌊Q⌋₊, 1 / (q : ℝ)) ≤ 2 * L := by
    refine (Decomp598Theorem6LeavesKawadaS136Minor.sum_inv_Icc_le _).trans ?_
    have := Real.log_le_log hN0 ((Nat.floor_le (by linarith : 0 ≤ Q)).trans hQY)
    linarith
  have hcard : ((kRange X1 Y).card : ℝ) ≤ 2 * Y := by
    refine (Decomp598Theorem6LeavesKawadaS136Minor.kRange_card_le X1 Y hXzero hYpos.le).trans ?_
    linarith
  have hsquared : (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ k ∈ kRange X1 Y, I q k) ^ 2 ≤
      (2 * Real.sqrt M * Y ^ 2 * L ^ (-A)) ^ 2 := by
    calc
      _ ≤ _ := hcs
      _ ≤ (2 * L) * ((2 * Y) * (M * Y ^ 3 * L ^ (-2 * A - 1))) := by
        have hm : ∑ q ∈ Icc 1 ⌊Q⌋₊, (q : ℝ) * ∑ k ∈ kRange X1 Y, I q k ^ 2 ≤
            M * Y ^ 3 * L ^ (-2 * A - 1) := hmoment
        gcongr
      _ = _ := by
        have hLp : (L ^ (-A)) ^ (2 : ℕ) = L ^ (-2 * A) := by
          rw [← Real.rpow_natCast (L ^ (-A)) 2, ← Real.rpow_mul hL0.le]
          congr 1
          push_cast
          ring
        have hMul : L * L ^ (-2 * A - 1) = L ^ (-2 * A) := by
          calc
            _ = L ^ (1 : ℝ) * L ^ (-2 * A - 1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
        calc
          _ = 4 * M * Y ^ 4 * (L * L ^ (-2 * A - 1)) := by ring
          _ = _ := by rw [hMul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM, hLp]; ring
  exact le_of_sq_le_sq hsquared (by positivity)

/-- LEAF. Halupczok pages 338 to 339 display 2.4 and Kawada page 46 Lemma 2.
Class EASY. The four fifths power term in the full interval Vinogradov upper bound
exceeds the short interval target throughout the eventual range of these exponents. -/
theorem leaf_long_minor_bound_insufficient (A ε K : ℝ) (hA : 0 ≤ A)
    (_hε : 0 < ε) (hε' : ε < 2 / 15) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, K * X ^ (2 / 3 + ε) * Real.log X ^ (-A) < X ^ (4 / 5 : ℝ) := by
  have hg : 0 < (4 / 5 : ℝ) - (2 / 3 + ε) := by linarith
  have hpow := (tendsto_rpow_atTop hg).eventually (eventually_gt_atTop K)
  filter_upwards [hpow, eventually_ge_atTop (Real.exp 1)] with X hX hXe
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hL : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hscale : Real.log X ^ (-A) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr hA)
  calc
    _ ≤ K * X ^ (2 / 3 + ε) := by
      simpa using mul_le_mul_of_nonneg_left hscale (mul_nonneg hK (Real.rpow_nonneg hX0.le _))
    _ < X ^ (4 / 5 : ℝ) := by
      have h := mul_lt_mul_of_pos_right hX (Real.rpow_pos_of_pos hX0 (2 / 3 + ε))
      rwa [← Real.rpow_add hX0, sub_add_cancel] at h

/-- LEAF. Kawada page 46, reduced approximation outside the major arcs. Class MEDIUM.
On a translated unit interval, either the denominator exceeds the arc cutoff or the
approximation lies beyond the arc width. The two endpoint inequalities handle rationals
whose numerators lie outside the listed range. -/
theorem leaf_minor_reduced_approximation (a X R δ α : ℝ)
    (hX : 1 ≤ X) (hδ : 0 ≤ δ)
    (hleft : δ < a) (hright : (a + δ) * R < 1)
    (hα : α ∈ Set.Icc a (a + 1) \ majorArcs R δ) :
    ∃ b : ℤ, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ∧ IsCoprime b (q : ℤ) ∧
      |α - (b : ℝ) / q| ≤ 1 / ((q : ℝ) * X) ∧
      (R < (q : ℝ) ∨ δ < |α - (b : ℝ) / q|) := by
  let N := ⌊X⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hX : (↑(1 : ℕ) : ℝ) ≤ X)
  obtain ⟨f, happ, hqN⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  let b := f.num
  let q := f.den
  have hq : 1 ≤ q := Rat.pos f
  have hcop : IsCoprime b (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [b, q, Int.gcd] using f.reduced
  rw [Rat.cast_def, mul_comm] at happ
  have hqX : (q : ℝ) ≤ X := (Nat.cast_le.mpr hqN).trans (Nat.floor_le (by linarith))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hXN : X ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one X).le
  have happ' : |α - (b : ℝ) / q| ≤ 1 / ((q : ℝ) * X) := by
    apply happ.trans
    apply one_div_le_one_div_of_le (mul_pos hq0 (by linarith))
    exact mul_le_mul_of_nonneg_left hXN hq0.le
  refine ⟨b, q, hq, hqX, hcop, happ', ?_⟩
  by_cases hqR : (q : ℝ) ≤ R
  · right
    by_contra! hnear
    have hlo : (b : ℝ) / q - δ ≤ α := by linarith [(abs_le.mp hnear).1]
    have hhi : α ≤ (b : ℝ) / q + δ := by linarith [(abs_le.mp hnear).2]
    have hbpos : 0 < b := by
      have hbR : 0 < (b : ℝ) / q := by linarith [hα.1.1]
      exact_mod_cast (div_pos_iff_of_pos_right hq0).mp hbR
    have hbq : b ≤ (q : ℤ) := by
      by_contra! hbq'
      have hbq'' : (q : ℝ) + 1 ≤ b := by exact_mod_cast (show (q : ℤ) + 1 ≤ b by omega)
      have hgap : (a + δ) * q < 1 :=
        (mul_le_mul_of_nonneg_left hqR (by linarith)).trans_lt hright
      have hfrac : 1 + a + δ < (b : ℝ) / q := (lt_div_iff₀ hq0).mpr (by nlinarith)
      linarith [hα.1.2]
    apply hα.2
    unfold majorArcs
    have hbcast : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hbpos.le
    have hqmem : q ∈ Icc 1 ⌊R⌋₊ := mem_Icc.mpr ⟨hq, Nat.le_floor hqR⟩
    have hbmem : b.toNat ∈ (Icc 1 q).filter (fun c => Nat.Coprime c q) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change Nat.gcd b.toNat q = 1
      have h : Int.gcd (b.toNat : ℤ) (q : ℤ) = 1 := by
        rw [hbcast]
        exact Int.isCoprime_iff_gcd_eq_one.mp hcop
      change ((b.toNat : ℤ).natAbs).gcd ((q : ℤ).natAbs) = 1 at h
      rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    refine Set.mem_iUnion.mpr ⟨hqmem, ?_⟩
    refine Set.mem_iUnion.mpr ⟨b.toNat, ?_⟩
    refine Set.mem_iUnion.mpr ⟨hbmem, ?_⟩
    have hbcastR : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast hbcast
    simpa only [hbcastR, Set.mem_Icc] using And.intro hlo hhi
  · exact Or.inl (lt_of_not_ge hqR)

/-- LEAF. Kawada page 49 display 3.9, with Halupczok's window on page 339.
Class MEDIUM. The full period coefficient of the two unit weight sums is the
number of integers in the second prime window. -/
theorem leaf_major_model_count (X1 X2 Y a : ℝ) (k : ℕ)
    (hX2 : X2 ≤ 2 * X1 - Y) (hk : k ∈ kRange X1 Y) :
    (∫ x in Set.Icc a (a + 1),
      (∑ p ∈ kRange X2 Y, Decomp398a.phase ((p : ℝ) * x)) *
      (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), Decomp398a.phase ((j : ℝ) * x)) *
      Decomp398a.phase (-(2 * k : ℕ) * x)) = ((kRange X2 Y).card : ℂ) := by
  have hconv := Fourier398.finite_convolution (kRange X2 Y)
    (kRange (2 * X1 - X2 - Y) (3 * Y)) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (2 * k) a
  simp only [one_mul] at hconv
  rw [hconv]
  have hrow (p : ℕ) (hp : p ∈ kRange X2 Y) :
      (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), if p + j = 2 * k then (1 : ℂ) else 0) = 1 := by
    have hp' := (Fourier398.window_mem _ _ _).mp hp
    have hk' := (Fourier398.window_mem _ _ _).mp hk
    have hle : p ≤ 2 * k := by
      exact_mod_cast (show (p : ℝ) ≤ 2 * k by linarith [hp'.2, hk'.1])
    have hj : 2 * k - p ∈ kRange (2 * X1 - X2 - Y) (3 * Y) := by
      have h := Decomp598Pointwise.third_prime_window hk hp' hX2
      exact (Fourier398.window_mem _ _ _).mpr h.2
    rw [sum_eq_single_of_mem (2 * k - p) hj]
    · simp [Nat.add_sub_of_le hle]
    · intro j _ hj'
      exact ite_eq_right (by omega)
  rw [sum_congr rfl hrow]
  simp

/-- LEAF. Kawada page 49 display 3.9, with Halupczok's window on page 339.
Class EASY. The unit weight coefficient differs from the real length by at most one. -/
theorem leaf_major_model_count_error (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |((kRange X Y).card : ℝ) - Y| ≤ 1 := by
  have hXY : 0 ≤ X + Y := by linarith
  have hwindow : kRange X Y = Ioc ⌊X⌋₊ ⌊X + Y⌋₊ := by
    ext n
    rw [Fourier398.window_mem, mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff hXY]
  rw [hwindow, Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor (by linarith))]
  have h1 := Nat.floor_le hX
  have h2 := Nat.lt_floor_add_one X
  have h3 := Nat.floor_le hXY
  have h4 := Nat.lt_floor_add_one (X + Y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- LEAF. Kawada page 50 display 3.14 for two primes. Class EASY.
Summing nonnegative progression discrepancies over the two moduli costs at most the square
of the arc denominator cutoff, after replacing the modulus by the least common multiple. -/
theorem leaf_major_lcm_discrepancy (Q R : ℕ) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ q ∈ Icc 1 Q, ∑ r ∈ Icc 1 R, E (Nat.lcm q r)) ≤
      (R : ℝ) ^ 2 * ∑ m ∈ Icc 1 (Q * R), E m := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _r ∈ Icc 1 R, (R : ℝ) * ∑ m ∈ Icc 1 (Q * R), E m := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr1, hrR⟩ := mem_Icc.mp hr
      let f := fun q : ℕ => (Nat.lcm q r, Nat.gcd q r)
      have hsub : (Icc 1 Q).image f ⊆ (Icc 1 (Q * R)) ×ˢ (Icc 1 R) := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
        change (q.lcm r, q.gcd r) ∈ (Icc 1 (Q * R)) ×ˢ (Icc 1 R)
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.lcm_pos (by omega) (by omega),
          (Nat.lcm_le_mul hq1 hr1).trans (Nat.mul_le_mul hqQ hrR)⟩,
          mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ (by omega), (Nat.gcd_le_right _ (by omega)).trans hrR⟩⟩
      have hinj : Set.InjOn f (Icc 1 Q) := by
        intro q _ q' _ he
        have hg := congrArg Prod.snd he
        have hl := congrArg Prod.fst he
        change Nat.gcd q r = Nat.gcd q' r at hg
        change Nat.lcm q r = Nat.lcm q' r at hl
        have hh : q * r = q' * r := by rw [← Nat.gcd_mul_lcm q r, hg, hl, Nat.gcd_mul_lcm]
        exact Nat.eq_of_mul_eq_mul_right hr1 hh
      calc
        _ = ∑ t ∈ (Icc 1 Q).image f, E t.1 := by rw [sum_image hinj]
        _ ≤ ∑ t ∈ (Icc 1 (Q * R)) ×ˢ Icc 1 R, E t.1 :=
          sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hE t.1
        _ = _ := by simp [sum_product, Nat.card_Icc, ← mul_sum]
    _ = _ := by simp [Nat.card_Icc, sq, mul_assoc]

/-- LEAF. Kawada page 49 display 3.9 and Halupczok page 339. Class MEDIUM.
After summing over the moduli and even arguments, replacing the exact coefficient by
the real window length costs at most a constant times Y times the fourth power of log Y. -/
theorem leaf_major_length_replacement (X1 X2 Y : ℝ) (N : ℕ) (a2 : ℤ)
    (hY : Real.exp 1 ≤ Y) (hXY : Y ≤ X1) (hX1 : X1 ≤ Y ^ 3) (hX2 : 0 ≤ X2)
    (hN : 1 ≤ N) (hNY : (N : ℝ) ≤ Y) :
    (∑ q ∈ Icc 1 N, ∑ k ∈ kRange X1 Y,
      |Sqa (2 * k) q a2 * (((kRange X2 Y).card : ℝ) - Y)|) ≤
      4096 * Kc (1 / 4) * Y * Real.log Y ^ 4 := by
  let L := Real.log Y
  have hYp : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hY
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hY
  have hL0 : 0 ≤ L := by linarith
  have hlg : |Real.log (4 : ℝ)| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have hK : 0 ≤ Kc (1 / 4) := (Kc_pos _).le
  have hlen := leaf_major_model_count_error X2 Y hX2 hYp.le
  have hcard : ((kRange X1 Y).card : ℝ) ≤ 2 * Y := by
    have h := Decomp598Theorem6LeavesKawadaS136Minor.kRange_card_le X1 Y (hYp.le.trans hXY) hYp.le
    linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ _k ∈ kRange X1 Y, 2048 * Kc (1 / 4) * L ^ 4 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkl, hku⟩ := (Fourier398.window_mem _ _ _).mp hk
      have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
      have hm : 1 ≤ 2 * k := by omega
      have hM : 0 < (((2 * k * N : ℕ) : ℝ)) := by exact_mod_cast Nat.mul_pos hm hN
      have hMN : (((2 * k * N : ℕ) : ℝ)) ≤ 4 * Y ^ 4 := by
        push_cast
        have hkX : (k : ℝ) ≤ 2 * Y ^ 3 := by linarith
        calc
          _ ≤ (2 * (2 * Y ^ 3)) * Y := by gcongr
          _ = _ := by ring
      have hlM : 1 + Real.log (((2 * k * N : ℕ) : ℝ)) ≤ 8 * L := by
        have h := Decomp598Pointwise.polynomial_log_bound 4 (by norm_num : (0 : ℝ) < 4) hY hM hMN
        calc
          _ ≤ _ := h
          _ ≤ _ := by gcongr; norm_num; linarith
      have hlN : 1 + Real.log (N : ℝ) ≤ 2 * L := by
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
        linarith [Real.log_le_log hN0 hNY]
      calc
        _ ≤ ∑ q ∈ Icc 1 N, |Sqa (2 * k) q a2| := by
          apply sum_le_sum
          intro q _
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_left hlen (abs_nonneg _)
        _ ≤ _ := Decomp598Pointwise.singular_modulus_sum_le N (2 * k) a2 hN hm
        _ ≤ 2 * (8 * L) ^ 3 * (Kc (1 / 4) * (2 * L)) := by
          have hL' := one_add_log_nonneg (2 * k * N)
          have hN' := one_add_log_nonneg N
          gcongr
        _ = _ := by ring
    _ = ((kRange X1 Y).card : ℝ) * (2048 * Kc (1 / 4) * L ^ 4) := by simp
    _ ≤ (2 * Y) * (2048 * Kc (1 / 4) * L ^ 4) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [L]; ring

/-- LEAF. Kawada page 46 and displays 3.4 and 3.6. Class MEDIUM.
Given the minor arc bound, the admissibility count bounds the zero singular series
contribution to the major arcs. -/
theorem leaf_major_sigma_zero_of_minor
    (hminor : type_of% @Decomp598Theorem6LeavesKawada.leaf_minor_arcs) :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_major_sigma_zero := by
  intro A ε hA hε
  obtain ⟨Cm, hm⟩ := hminor A ε hA hε
  obtain ⟨Bc, hBc, hc⟩ := Decomp598Theorem6LeavesKawadaS136bSigmaZero.leaf_sigma_zero_count A ε hA hε
  refine ⟨Cm, fun C hC => ?_⟩
  obtain ⟨Bm, hBm, hm⟩ := hm C hC
  refine ⟨max Bm Bc, lt_max_of_lt_left hBm, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨Km, Ym, hm⟩ := hm c1 c3 hc1 hc3 a2
  obtain ⟨Kc, Yc, hc⟩ := hc c1 c3 hc1 hc3 a2
  refine ⟨Kc + Km, max (max Ym Yc) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 h1 h2 h3 h4 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos h3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQ : ∀ Bi, Bi ≤ max Bm Bc →
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bi) := fun Bi hBi =>
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBi)) hbase)
  have bm := hm X1 X2 Y Q2 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 (hQ Bm (le_max_left _ _))
  have bc := hc X1 X2 Y Q2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 (hQ Bc (le_max_right _ _))
  have hpt : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∀ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
      ‖∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
        |binSumAP X2 Y q2 a2 (2 * k)| +
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ := by
    intro q2 _ k hk
    have hid := leaf_circle_identity X1 X2 Y q2 a2 k hYpos h4 (mem_filter.mp hk).1
    rw [← circ_split X1 X2 Y q2 a2 (2 * k) (kMajor A C Y) (majorArcs_measurable _ _)] at hid
    have heq : (∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α) =
        ((binSumAP X2 Y q2 a2 (2 * k) : ℝ) : ℂ) -
          ∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α := by
      rw [hid]; ring
    rw [heq]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
      ∑ k ∈ kRange X1 Y,
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ :=
    fun q2 _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
        (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
          |binSumAP X2 Y q2 a2 (2 * k)| +
        ∑ k ∈ kRange X1 Y,
          ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖) := by
      refine sum_le_sum fun q2 hq => ?_
      refine (sum_le_sum fun k hk => hpt q2 hq k hk).trans ?_
      rw [sum_add_distrib]
      exact add_le_add le_rfl (hsub q2 hq)
    _ = _ + _ := sum_add_distrib
    _ ≤ Kc * Y ^ 2 * Real.log Y ^ (-A) + Km * Y ^ 2 * Real.log Y ^ (-A) := add_le_add bc bm
    _ = _ := by ring

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14. Class MEDIUM.
The major arc estimate follows from the minor arc bound for the zero singular series case,
and the truncated major arc approximation and singular series tail for the other case. -/
theorem leaf_major_arcs_of_truncation
    (hminor : type_of% @Decomp598Theorem6LeavesKawada.leaf_minor_arcs)
    (htrunc : type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_major_truncated)
    (htail : type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_singular_truncation) :
    type_of% @Decomp598Theorem6LeavesKawada.leaf_major_arcs := by
  intro A ε hA hε
  obtain ⟨C1, h1⟩ := leaf_major_sigma_zero_of_minor hminor A ε hA hε
  obtain ⟨C2, h2⟩ := htrunc A ε hA hε
  obtain ⟨C3, h3⟩ := htail A ε hA hε
  refine ⟨max C1 (max C2 C3), fun C hC => ?_⟩
  obtain ⟨B1, hB1, g1⟩ := h1 C (le_trans (le_max_left _ _) hC)
  obtain ⟨B2, hB2, g2⟩ := h2 C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨B3, hB3, g3⟩ := h3 C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨K1, Y1, g1⟩ := g1 c1 c3 hc1 hc3 a2
  obtain ⟨K2, Y2, g2⟩ := g2 c1 c3 hc1 hc3 a2
  obtain ⟨K3, Y3, g3⟩ := g3 c1 c3 hc1 hc3 a2
  refine ⟨K1 + K2 + K3, max (max Y1 (max Y2 Y3)) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 e1 e2 e3 e4 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYm : max Y1 (max Y2 Y3) ≤ Y := le_trans (le_max_left _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos e3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQ : ∀ Bi, Bi ≤ max B1 (max B2 B3) →
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bi) := fun Bi hBi =>
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBi)) hbase)
  have b1 := g1 X1 X2 Y Q2 (le_trans (le_max_left _ _) hYm) e1 e2 e3 e4 hQ1
    (hQ B1 (le_max_left _ _))
  have b2 := g2 X1 X2 Y Q2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYm)
    e1 e2 e3 e4 hQ1 (hQ B2 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have b3 := g3 X1 X2 Y Q2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hYm)
    e1 e2 e3 e4 hQ1 (hQ B3 (le_trans (le_max_right _ _) (le_max_right _ _)))
  set I : ℕ → ℕ → ℂ := fun q2 k => ∫ α in unitDom X1 ∩ kMajor A C Y,
    circF X1 X2 Y q2 a2 (2 * k) α with hI
  have hsplit : ∀ q2, ∑ k ∈ kRange X1 Y, ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ ≤
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0), ‖I q2 k‖ +
      (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖I q2 k - Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y) := by
    intro q2
    rw [← sum_filter_add_sum_filter_not (kRange X1 Y) (fun k => Sqa (2 * k) q2 a2 = 0),
      ← sum_add_distrib]
    refine add_le_add (le_of_eq (sum_congr rfl fun k hk => ?_))
      (sum_le_sum fun k hk => ?_)
    · rw [(mem_filter.mp hk).2]
      simp
    · have hcalc : I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ) =
          (I q2 k - Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)) +
            (Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)) * (Y : ℂ) := by
        push_cast
        ring
      rw [hcalc]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
  calc _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖I q2 k‖ +
      (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖I q2 k - Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y)) :=
        sum_le_sum fun q2 _ => hsplit q2
    _ = ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
          ‖I q2 k‖ +
        (∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
          ‖I q2 k - Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
        ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
          ‖Decomp598Theorem6LeavesKawadaS136Major.kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y) := by
      simp_rw [sum_add_distrib]
    _ ≤ K1 * Y ^ 2 * Real.log Y ^ (-A) +
        (K2 * Y ^ 2 * Real.log Y ^ (-A) + K3 * Y ^ 2 * Real.log Y ^ (-A)) :=
        add_le_add b1 (add_le_add b2 b3)
    _ = _ := by ring


open Finset Decomp598Theorem6LeavesKawadaS136Major
open scoped Classical

/-- LEAF. Kawada page 56 display 6.5. Class EASY.
The nonnegative product used to dominate the singular series tail is submultiplicative. -/
theorem leaf_rankin_weight_mul (σ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Hs σ (m * n) ≤ Hs σ m * Hs σ n := by
  let g : ℕ → ℝ := fun p => 1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)
  have hg {p : ℕ} (hp : p.Prime) : 1 ≤ g p := by
    dsimp [g]
    refine le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  change (∏ p ∈ (m * n).primeFactors, g p) ≤ _
  rw [Nat.primeFactors_mul hm hn]
  have hprod := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := g)
  refine (le_mul_of_one_le_right ?_ ?_).trans_eq hprod
  · refine prod_nonneg fun p hp => (zero_le_one : (0 : ℝ) ≤ 1).trans (hg ?_)
    rcases mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  · exact one_le_prod₀ fun p hp => hg (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)

/-- LEAF. Kawada pages 49 and 56 displays 3.13 and 6.5. Class MEDIUM.
The Rankin weight at one quarter has a bounded first moment on the adapted argument window.
The error from the reflected interval is bounded by the square root of its upper scale. -/
theorem leaf_rankin_even_window (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (∑ k ∈ kRange X Y, Hs (1 / 4) (2 * k)) ≤
      Hs (1 / 4) 2 * Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1)) := by
  let N : ℕ := ⌊X + Y⌋₊ + 1
  let W := kRange X Y
  let V := W.image (fun k => N - k)
  have hK (k : ℕ) (hk : k ∈ W) : 0 < k ∧ k < N := by
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    exact ⟨by exact_mod_cast hX.trans_lt hlo, Nat.lt_succ_of_le (Nat.le_floor hhi)⟩
  have hV (v : ℕ) (hv : v ∈ V) : (N : ℝ) - X - Y - 1 < (v : ℝ) ∧
      (v : ℝ) ≤ (N : ℝ) - X - Y - 1 + (Y + 1) ∧ v < N := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have ⟨hk0, hkN⟩ := hK k hk
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    rw [Nat.cast_sub hkN.le]
    exact ⟨by linarith, by linarith, by omega⟩
  have hab := sum_Hs_sq_le (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (show 0 ≤ Y + 1 by linarith) hV
  have hsum : (∑ k ∈ W, Hs (1 / 4) k ^ 2) = ∑ v ∈ V, Hs (1 / 4) (N - v) ^ 2 := by
    unfold V
    rw [sum_image]
    · exact sum_congr rfl fun k hk => by rw [Nat.sub_sub_self (hK k hk).2.le]
    · intro k hk j hj he
      have := (hK k hk).2
      have := (hK j hj).2
      change N - k = N - j at he
      omega
  have h1 (k : ℕ) : 1 ≤ Hs (1 / 4) k := by
    unfold Hs
    apply one_le_prod₀
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith))
  have hN : (N : ℝ) ≤ X + Y + 1 := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ X + Y by linarith)]
  calc
    _ ≤ ∑ k ∈ W, Hs (1 / 4) 2 * Hs (1 / 4) k ^ 2 := by
      apply sum_le_sum
      intro k hk
      refine (leaf_rankin_weight_mul (1 / 4) (m := 2) (by decide) (Nat.ne_of_gt (hK k hk).1)).trans ?_
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (h1 k) (by norm_num)) (Hs_nonneg _ _)
    _ = Hs (1 / 4) 2 * ∑ v ∈ V, Hs (1 / 4) (N - v) ^ 2 := by rw [← mul_sum, hsum]
    _ ≤ Hs (1 / 4) 2 * (Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (Hs_nonneg _ _)
      refine hab.trans ?_
      rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hc : 0 ≤ Kc (1 / 4) := by unfold Kc; positivity
      gcongr
    _ = _ := by ring

/-- LEAF. Kawada page 49 display 3.13 and page 56 display 6.5. Class MEDIUM.
The progression dependent Rankin bound sums over arguments and moduli with one
logarithm in the modulus range. -/
theorem leaf_major_tail_sum_of_rankin (X Y z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hz : 0 < z) (Q : ℕ) (a : ℤ) (D : ℕ → ℕ → ℝ)
    (hD : ∀ q ∈ Icc 1 Q, ∀ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0),
      D q k ≤ z ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) *
        (Hs (1 / 4) (2 * k * q) / q.totient)) :
    (∑ q ∈ Icc 1 Q, ∑ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0), D q k) ≤
      Hs (1 / 4) 2 * Kc (1 / 4) ^ 3 * z ^ (-(1 / 4 : ℝ)) *
        (Y + 1 + Real.sqrt (X + Y + 1)) * (1 + Real.log Q) := by
  let C := z ^ (-(1 / 4 : ℝ)) * Kc (1 / 4)
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hz.le _) (Kc_pos _).le
  have hprod (q : ℕ) (hq : q ∈ Icc 1 Q) (k : ℕ) (hk : k ∈ kRange X Y) :
      Hs (1 / 4) (2 * k * q) ≤ Hs (1 / 4) (2 * k) * Hs (1 / 4) q := by
    have hkpos := hX.trans_lt ((Fourier398.window_mem _ _ _).mp hk).1
    have hk0 : 0 < k := by exact_mod_cast hkpos
    have hq1 := (mem_Icc.mp hq).1
    exact leaf_rankin_weight_mul _ (by omega) (by omega)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0),
        (C * (Hs (1 / 4) q / q.totient)) * Hs (1 / 4) (2 * k) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro k hk
      refine (hD q hq k hk).trans ?_
      change C * (Hs (1 / 4) (2 * k * q) / q.totient) ≤ _
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hprod q hq k (mem_filter.mp hk).1) (Nat.cast_nonneg _)) hC).trans_eq ?_
      ring
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ kRange X Y,
        (C * (Hs (1 / 4) q / q.totient)) * Hs (1 / 4) (2 * k) := by
      apply sum_le_sum
      intro q hq
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by
        exact mul_nonneg (mul_nonneg hC (div_nonneg (Hs_nonneg _ _) (Nat.cast_nonneg _))) (Hs_nonneg _ _)
    _ = C * (∑ q ∈ Icc 1 Q, Hs (1 / 4) q / q.totient) * ∑ k ∈ kRange X Y, Hs (1 / 4) (2 * k) := by
      simp_rw [← mul_sum, mul_assoc C]
      rw [← mul_sum, ← sum_mul, mul_assoc]
    _ ≤ C * (Kc (1 / 4) * (1 + Real.log Q)) *
        (Hs (1 / 4) 2 * Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1))) := by
      have hq := sum_Hs_div_totient_le (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) Q
      have hk := leaf_rankin_even_window X Y hX hY
      have h1 : 0 ≤ C * (Kc (1 / 4) * (1 + Real.log Q)) :=
        mul_nonneg hC (mul_nonneg (Kc_pos _).le (by linarith [Real.log_natCast_nonneg Q]))
      apply mul_le_mul (mul_le_mul_of_nonneg_left hq hC) hk
      · exact sum_nonneg fun _ _ => Hs_nonneg _ _
      · exact h1
    _ = _ := by dsimp [C]; ring

/-- LEAF. Kawada pages 49 and 56 displays 3.12, 3.13 and 6.5. Class MEDIUM.
The Rankin bound for each progression dependent coefficient gives the singular series
truncation estimate on the adapted argument window. -/
theorem leaf_singular_truncation_of_rankin
    (hpoint : ∀ C Y : ℝ, 0 < Y → 1 ≤ Real.log Y → ∀ r q : ℕ, 0 < r → 0 < q →
      ∀ a : ℤ, Sqa r q a ≠ 0 →
      ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
        (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient)) :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_singular_truncation := by
  intro A ε hA hε
  refine ⟨4 * (A + 1), fun C hC => ⟨1, by norm_num, ?_⟩⟩
  intro c1 c3 hc1 hc3 a
  let K := Hs (1 / 4) 2 * Kc (1 / 4) ^ 3
  refine ⟨K * (2 + 2 / c1) * 2, max (Real.exp 1) (c3 ^ 2), ?_⟩
  intro X1 X2 Y Q hY hlen hY1 hY2 _hX2 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  have hYone : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX1one : 1 ≤ X1 := hYone.trans hY1
  let L := Real.log Y
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hLp : 0 < L := by linarith
  have hQY : Q ≤ Y := by
    have hcY : c3 ≤ Real.sqrt Y := (Real.le_sqrt hc3.le hYp.le).mpr ((le_max_right _ _).trans hY)
    have hx : Y ^ (-(1 / 2 : ℝ)) ≥ X2 ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hYp hY2 (by norm_num)
    have hx0 : 0 ≤ X2 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (hYp.le.trans hY2) _
    have hl : L ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    change Q ≤ c3 * Y * X2 ^ (-(1 / 2 : ℝ)) * L ^ (-(1 : ℝ)) at hQ2
    calc
      _ ≤ _ := hQ2
      _ ≤ Real.sqrt Y * Y * Y ^ (-(1 / 2 : ℝ)) * 1 := by gcongr
      _ = _ := by
        rw [Real.rpow_neg hYp.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.2 hYp).ne']
  have hQlog : 1 + Real.log ⌊Q⌋₊ ≤ 2 * L := by
    have hq : 0 < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using hQ1) : 1 ≤ ⌊Q⌋₊)
    have hl := Real.log_le_log hq ((Nat.floor_le (by linarith)).trans hQY)
    dsimp [L] at *
    linarith
  have hsize : Y + 1 + Real.sqrt (X1 + Y + 1) ≤ (2 + 2 / c1) * Y := by
    have hsq : c1 * Real.sqrt X1 ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1one (by linarith)) hc1.le).trans hlen
    have hroot : Real.sqrt (X1 + Y + 1) ≤ 2 * Real.sqrt X1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X1)]
      nlinarith
    have hh : Real.sqrt X1 ≤ Y / c1 := (le_div_iff₀ hc1).mpr (by linarith)
    linarith [hroot, hh, show (2 + 2 / c1) * Y = 2 * Y + 2 * (Y / c1) by ring]
  have hcut : (L ^ C) ^ (-(1 / 4 : ℝ)) * L ≤ L ^ (-A) := by
    rw [← Real.rpow_mul hLp.le]
    conv_lhs => congr; rfl; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hLp]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  let D := fun q k => ‖kTruncS C Y (2 * k) q a - (Sqa (2 * k) q a : ℂ)‖
  have hD q (hq : q ∈ Icc 1 ⌊Q⌋₊) k
      (hk : k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q a ≠ 0)) := by
    have hkp : (0 : ℝ) < k := (by linarith : 0 ≤ X1).trans_lt
      ((Fourier398.window_mem _ _ _).mp (mem_filter.mp hk).1).1
    have hkn : 0 < k := by exact_mod_cast hkp
    have hq1 := (mem_Icc.mp hq).1
    exact hpoint C Y hYp hL1 (2 * k) q (by omega) (by omega) a (mem_filter.mp hk).2
  have hs := leaf_major_tail_sum_of_rankin X1 Y (L ^ C) (by linarith) hYp.le
    (Real.rpow_pos_of_pos hLp _) ⌊Q⌋₊ a D hD
  simp_rw [← sum_mul]
  change (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q a ≠ 0), D q k) * Y ≤ _
  calc
    _ ≤ K * (L ^ C) ^ (-(1 / 4 : ℝ)) * (Y + 1 + Real.sqrt (X1 + Y + 1)) *
        (1 + Real.log ⌊Q⌋₊) * Y := mul_le_mul_of_nonneg_right hs hYp.le
    _ ≤ K * (L ^ C) ^ (-(1 / 4 : ℝ)) * ((2 + 2 / c1) * Y) * (2 * L) * Y := by
      have hK : 0 ≤ K := mul_nonneg (Hs_nonneg _ _) (pow_nonneg (Kc_pos _).le _)
      have hlog : 0 ≤ 1 + Real.log ⌊Q⌋₊ := by linarith [Real.log_natCast_nonneg ⌊Q⌋₊]
      have hpow := Real.rpow_nonneg (Real.rpow_nonneg hLp.le C) (-(1 / 4 : ℝ))
      gcongr
    _ = K * (2 + 2 / c1) * 2 * Y ^ 2 * ((L ^ C) ^ (-(1 / 4 : ℝ)) * L) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left hcut (by dsimp [K]; positivity [Hs_nonneg (1 / 4) 2, Kc_pos (1 / 4)])

open Finset Split398aMajor Decomp398a
open scoped Classical ArithmeticFunction.Moebius

private theorem kawada_pp_phase (x : ℝ) : Decomp398a.phase x = LeanLab.LPZ2007.phase131 x := by
  unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e LeanLab.LPZ2007.phase131
  push_cast
  ring_nf

/-- LEAF. Kawada page 55 display 6.2 for the binary Ramanujan coefficient. Class MEDIUM.
The coefficient of the binary series equals the product of its prime coefficients on
squarefree moduli and vanishes on the other moduli. -/
theorem leaf_ramanujan_squarefree_product (r q : ℕ) :
    ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ)) =
      if Squarefree q then (gS r q 0 : ℂ) else 0 := by
  by_cases hq : Squarefree q
  · rw [ite_eq_left hq]
    let f : ℕ → ℂ := fun n => (μ n : ℂ) ^ 2 * ((n.totient : ℂ) ^ 2)⁻¹ *
      ∑ d ∈ (n.gcd r).divisors, (d : ℂ) * (μ (n / d) : ℂ)
    have hf (n : ℕ) (hn : 0 < n) : ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramanujanSum n (-(r : ℤ)) = f n := by
      simp only [Split398aMajor.ramanujanSum, Split398aMajor.redRes, kawada_pp_phase]
      rw [LeanLab.LPZ2007.ramanujan_kluyver1129 hn, Int.natAbs_neg, Int.natAbs_natCast, div_eq_mul_inv]
    rw [hf q (Nat.pos_of_ne_zero hq.ne_zero)]
    rw [Nat.multiplicative_factorization f (fun _ _ hc => LeanLab.LPZ2007.pintz_pole_term_mul1129 hc r)
      (LeanLab.LPZ2007.pintz_pole_term_one1129 r) hq.ne_zero]
    unfold Finsupp.prod gS gW
    rw [Complex.ofReal_prod]
    apply prod_congr rfl
    intro p hp
    change p ∈ q.primeFactors at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Nat.factorization_eq_one_of_squarefree hq hpp (Nat.dvd_of_mem_primeFactors hp), pow_one]
    have hv := LeanLab.LPZ2007.kluyver_prime_val1129 hpp r
    have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hpp.ne_one)
    dsimp [f]
    rw [hv, ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp, Nat.cast_pred hpp.pos]
    simp only [sub_zero, cPZ, Int.natCast_dvd_natCast]
    split_ifs <;> push_cast <;> field_simp
  · simp [hq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- LEAF. Kawada page 56 display 6.5 in the unprogressed binary case. Class EASY.
The usual positive-argument Ramanujan series truncated by the modulus has a Rankin tail
bounded by a negative power of the cutoff times the Rankin weight of the argument. -/
theorem leaf_ramanujan_rankin_tail {σ z : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) (hz : 0 < z)
    {r : ℕ} (hr : 0 < r) :
    ‖(∑ q ∈ Icc 1 ⌊z⌋₊, ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ))) - (S r : ℂ)‖ ≤
      z ^ (-σ) * (Kc σ * Hs σ r) := by
  have hZ : Zsq z z = (Icc 1 ⌊z⌋₊).filter Squarefree := by
    ext q
    simp only [Zsq, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
      (Nat.le_floor_iff hz.le).mp (mem_Icc.mp h.1).2⟩⟩
  simp_rw [leaf_ramanujan_squarefree_product]
  rw [← sum_filter, ← hZ, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simpa using tail_pointwise (σ := σ) hσ hσ2 (m := 0) (n := r) hr hz le_rfl

open Finset Decomp598Theorem6LeavesKawada Decomp598Theorem6LeavesKawadaS136Major Split398aMajor
open scoped Classical ArithmeticFunction.Moebius

private theorem kawada_phase_lp (x : ℝ) : eA x = LeanLab.LPZ2007.phase131 x := by
  unfold eA LeanLab.LPZ2007.phase131
  ring_nf

/-- LEAF. Kawada page 49 and page 55 display 6.2. Class EASY.
The integer Ramanujan sum of Kawada equals the Kluyver divisor sum. -/
theorem leaf_kawada_ramanujan_divisor {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramC q m = ∑ d ∈ (q.gcd m.natAbs).divisors, (d : ℂ) * (μ (q / d) : ℂ) := by
  unfold ramC
  have he (b : ℕ) : eA ((b : ℝ) / q * m) = LeanLab.LPZ2007.phase131 ((b : ℝ) * (m : ℝ) / q) := by
    rw [kawada_phase_lp]
    congr 1
    ring
  simp_rw [he]
  exact LeanLab.LPZ2007.ramanujan_kluyver1129 hq m

/-- LEAF. Kawada page 54, the multiplicativity before display 6.2. Class EASY.
For coprime positive moduli the integer Ramanujan sums multiply. -/
theorem leaf_kawada_ramanujan_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : q.Coprime r) (m : ℤ) : ramC (q * r) m = ramC q m * ramC r m := by
  rw [leaf_kawada_ramanujan_divisor (Nat.mul_pos hq hr), leaf_kawada_ramanujan_divisor hq,
    leaf_kawada_ramanujan_divisor hr]
  exact LeanLab.LPZ2007.kluyver_mul1129 hq hr hcop _

/-- LEAF. Kawada page 54, the residue class change before display 6.2. Class EASY.
The integer Ramanujan sum depends only on the argument modulo its modulus. -/
theorem leaf_kawada_ramanujan_congr {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : ramC q a = ramC q b := by
  rw [leaf_kawada_ramanujan_divisor hq, leaf_kawada_ramanujan_divisor hq]
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  have hi : q.gcd a.natAbs = q.gcd b.natAbs := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [hi]

/-- LEAF. Kawada page 55, display 6.2 in the binary case. Class MEDIUM.
Summing the shifted Ramanujan sums over all reduced residues multiplies the unshifted
Ramanujan sum by the Möbius value. -/
theorem leaf_kawada_unrestricted_residues {q : ℕ} (hq : 0 < q) (m : ℤ) :
    (∑ d ∈ (Icc 1 q).filter (fun d : ℕ => d.Coprime q), ramC q (m - d)) =
      (μ q : ℂ) * ramC q m := by
  let W := (Icc 1 q).filter (fun d : ℕ => d.Coprime q)
  have hp (b : ℕ) (hb : b ∈ W) : ramC q (-(b : ℤ)) = (μ q : ℂ) := by
    have hc : q.gcd b = 1 := ((mem_filter.mp hb).2.symm).gcd_eq_one
    rw [leaf_kawada_ramanujan_divisor hq, Int.natAbs_neg, Int.natAbs_natCast, hc, Nat.divisors_one, sum_singleton, Nat.div_one]
    norm_num
  have he (u v : ℝ) : eA (u + v) = eA u * eA v := by
    unfold eA
    push_cast
    rw [mul_add, Complex.exp_add]
  change ∑ d ∈ W, ramC q (m - (d : ℤ)) = (μ q : ℂ) * ramC q m
  unfold ramC
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b hb
  have hs (d : ℕ) : eA ((b : ℝ) / q * ((m - (d : ℤ) : ℤ) : ℝ)) =
      eA ((b : ℝ) / q * m) * eA ((d : ℝ) / q * ((-(b : ℤ) : ℤ) : ℝ)) := by
    rw [← he]
    push_cast
    congr 1
    ring
  simp_rw [hs, ← mul_sum]
  have hPb := hp b hb
  unfold ramC at hPb
  rw [hPb, mul_comm]

private theorem kawada_residue_sum_swap {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 0 < q) (f : ℕ → M) (h : f q = f 0) :
    (∑ n ∈ Icc 1 q, f n) = ∑ n ∈ range q, f n := by
  have e : Icc 1 q = Ico 1 (q + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [e, sum_Ico_succ_top (by omega), range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, h, add_comm]

private theorem kawada_gcd_modEq {q : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : Int.gcd a q = Int.gcd b q := by
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  change a.natAbs.gcd q = b.natAbs.gcd q
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

/-- LEAF. Kawada page 54 before display 6.2. Class MEDIUM.
A reduced residue sum with one prescribed congruence splits into the fixed local value
and the unrestricted reduced residue sum over the coprime complement. -/
theorem leaf_kawada_residue_split {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (hgd : g.Coprime d)
    (m a : ℤ) (ha : Int.gcd a g = 1) :
    (∑ b ∈ (Icc 1 (g * d)).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime (g * d)),
      ramC (g * d) (m - b)) =
      ramC g (m - a) * ∑ b ∈ (Icc 1 d).filter (fun b : ℕ => b.Coprime d), ramC d (m - b) := by
  let n := g * d
  have hn : 0 < n := Nat.mul_pos hg hd
  have hgI : (0 : ℤ) < g := by exact_mod_cast hg
  have hm {t u : ℕ} (h : t ≡ u [MOD d]) : (m - (t : ℤ)) ≡ (m - (u : ℤ)) [ZMOD d] :=
    (Int.ModEq.refl m).sub (Int.natCast_modEq_iff.mpr h)
  have hng : n ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hnn : n ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hdd : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hn0 : (n : ℤ) ≡ 0 [ZMOD n] := Int.natCast_modEq_iff.mpr hnn
  have ha0 : ((n : ℤ) ≡ a [ZMOD g]) ↔ (0 : ℤ) ≡ a [ZMOD g] :=
    ⟨fun h => (Int.natCast_modEq_iff.mpr hng).symm.trans h,
      fun h => (Int.natCast_modEq_iff.mpr hng).trans h⟩
  have hc0 : n.Coprime n ↔ (0 : ℕ).Coprime n := by
    change Int.gcd (n : ℤ) n = 1 ↔ Int.gcd (0 : ℤ) n = 1
    rw [kawada_gcd_modEq hn0]
  have hleft (b : ℕ) : b.Coprime n ↔ b.Coprime g ∧ b.Coprime d := Nat.coprime_mul_iff_right
  let f : ℕ → ℂ := fun b => if (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n then ramC n (m - b) else 0
  let j : ℕ → ℂ := fun b => if b.Coprime d then ramC d (m - b) else 0
  have hf0 : f n = f 0 := by
    dsimp [f]
    simp only [ha0, hc0, leaf_kawada_ramanujan_congr hn ((Int.ModEq.refl m).sub hn0)]
  have hj0 : j d = j 0 := by
    have hcc : d.Coprime d ↔ (0 : ℕ).Coprime d := by
      change Int.gcd (d : ℤ) d = 1 ↔ Int.gcd (0 : ℤ) d = 1
      have hdd' : (d : ℤ) ≡ 0 [ZMOD d] := by simpa only [Nat.cast_zero] using Int.natCast_modEq_iff.mpr hdd
      rw [kawada_gcd_modEq hdd']
    dsimp [j]
    simp only [hcc, leaf_kawada_ramanujan_congr hd (hm hdd), Nat.cast_zero]
  change (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n), ramC n (m - b)) = _
  rw [sum_filter, kawada_residue_sum_swap hn f hf0, sum_filter, kawada_residue_sum_swap hd j hj0]
  dsimp [f, j]
  rw [← sum_filter, ← sum_filter, mul_sum]
  let R := (range n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n)
  let T := (range d).filter (fun b : ℕ => b.Coprime d)
  change ∑ b ∈ R, ramC n (m - b) = ∑ b ∈ T, ramC g (m - a) * ramC d (m - b)
  have hmod {b : ℕ} : b % d ≡ b [MOD d] := Nat.mod_modEq _ _
  have hcd {b t : ℕ} (hbt : b ≡ t [MOD d]) : b.Coprime d ↔ t.Coprime d := by
    change Int.gcd (b : ℤ) d = 1 ↔ Int.gcd (t : ℤ) d = 1
    rw [kawada_gcd_modEq (Int.natCast_modEq_iff.mpr hbt)]
  apply sum_bij (fun b _ => b % d)
  · intro b hb
    obtain ⟨_, _, hc⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), (hcd hmod).mpr ((hleft b).mp hc).2⟩
  · intro b hb c hc hbc
    obtain ⟨hb₀, hb₁, _⟩ := mem_filter.mp hb
    obtain ⟨hc₀, hc₁, _⟩ := mem_filter.mp hc
    have h₁ := Int.natCast_modEq_iff.mp (hb₁.trans hc₁.symm)
    have h₂ : b ≡ c [MOD d] := hbc
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hgd).mp ⟨h₁, h₂⟩).eq_of_lt_of_lt (mem_range.mp hb₀) (mem_range.mp hc₀)
  · intro t ht
    let b0 := (a % (g : ℤ)).toNat
    let b : ℕ := Nat.chineseRemainder hgd b0 t
    have hmodg : (b : ℤ) ≡ a [ZMOD g] := by
      have hb : b ≡ b0 [MOD g] := (Nat.chineseRemainder hgd b0 t).2.1
      have h0 : (b0 : ℤ) = a % (g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hgI.ne')
      exact (Int.natCast_modEq_iff.mpr hb).trans (by rw [h0]; exact Int.mod_modEq a (g : ℤ))
    have hmodd : b ≡ t [MOD d] := (Nat.chineseRemainder hgd b0 t).2.2
    have hcopg : b.Coprime g := by
      change Int.gcd (b : ℤ) g = 1
      rw [kawada_gcd_modEq hmodg, ha]
    refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hgd b0 t hg.ne' hd.ne'), hmodg,
      (hleft b).mpr ⟨hcopg, (hcd hmodd).mpr (mem_filter.mp ht).2⟩⟩, ?_⟩
    exact (show b % d = t % d from hmodd).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1))
  · intro b hb
    rw [leaf_kawada_ramanujan_mul hg hd hgd]
    congr 1
    · exact leaf_kawada_ramanujan_congr hg ((Int.ModEq.refl m).sub (mem_filter.mp hb).2.1)
    · exact leaf_kawada_ramanujan_congr hd (hm hmod.symm)

/-- LEAF. Kawada page 55 display 6.2 for two primes. Class MEDIUM.
On the admissible residue classes, each term of the progression dependent truncation
is the ordinary binary Ramanujan term at r times q divided by the totient of q. -/
theorem leaf_kawada_progression_coefficient {r q n : ℕ} (hq : 0 < q) (hn : 0 < n) (a : ℤ)
    (ha : Int.gcd a q = 1) (har : Int.gcd ((r : ℤ) - a) q = 1) :
    (((μ n : ℝ) / ((Nat.totient (Nat.lcm q n) : ℝ) * (n.totient : ℝ)) : ℝ) : ℂ) *
      (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) =
    ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramC n ((r * q : ℕ) : ℤ) / (q.totient : ℂ) := by
  by_cases hsf : Squarefree n
  · let g := n.gcd q
    let d := n / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have hgn : g ∣ n := Nat.gcd_dvd_left _ _
    have hgq : g ∣ q := Nat.gcd_dvd_right _ _
    have hnd : g * d = n := Nat.mul_div_cancel' hgn
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hn.ne' (by simpa [he] using hnd.symm)
    have hgd : g.Coprime d := Nat.coprime_of_squarefree_mul (hnd ▸ hsf)
    have hdq : d.Coprime q := Nat.coprime_div_gcd_of_squarefree hsf hq.ne'
    have hga : Int.gcd a g = 1 := by
      change a.natAbs.gcd g = 1
      apply Nat.dvd_one.mp
      rw [← ha]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hgq)
    have hgr : g.gcd ((r : ℤ) - a).natAbs = 1 := by
      apply Nat.dvd_one.mp
      rw [← har]
      change _ ∣ ((r : ℤ) - a).natAbs.gcd q
      exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hgq)
    have h1 : ramC g ((r : ℤ) - a) = (μ g : ℂ) := by
      rw [leaf_kawada_ramanujan_divisor hg, hgr, Nat.divisors_one, sum_singleton, Nat.div_one]
      norm_num
    have hdg : d.gcd (r * q) = d.gcd r := by
      apply Nat.dvd_antisymm
      · have hv := Nat.gcd_dvd_left d (r * q)
        exact Nat.dvd_gcd hv ((hdq.of_dvd_left hv).dvd_mul_right.mp (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    have h2 : ramC d ((r * q : ℕ) : ℤ) = ramC d (r : ℤ) := by
      rw [leaf_kawada_ramanujan_divisor hd, leaf_kawada_ramanujan_divisor hd, Int.natAbs_natCast,
        Int.natAbs_natCast, hdg]
    have h3 : ramC g ((r * q : ℕ) : ℤ) = (g.totient : ℂ) := by
      obtain ⟨s, hs⟩ := hgq.trans (dvd_mul_left q r)
      have hphase (t : ℤ) : eA (t : ℝ) = 1 := by
        unfold eA
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((t : ℝ) : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I t
      have hap (b : ℕ) : eA ((b : ℝ) / g * (((r * q : ℕ) : ℤ) : ℝ)) = 1 := by
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        rw [show (b : ℝ) / g * (((r * q : ℕ) : ℤ) : ℝ) = (((b * s : ℕ) : ℤ) : ℝ) by
          rw [hs]
          push_cast
          field_simp]
        exact hphase _
      simp only [ramC, hap, sum_const, nsmul_eq_mul, mul_one]
      rw [← card_redRes (q := g)]
      rfl
    have hsum : (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) = (μ n : ℂ) * ramC d (r : ℤ) := by
      have hh := leaf_kawada_residue_split hg hd hgd (r : ℤ) a hga
      rw [← Nat.gcd_comm n q, ← show g = n.gcd q by rfl, ← hnd]
      rw [hh, h1, leaf_kawada_unrestricted_residues hd]
      simp only [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hgd, Int.cast_mul, mul_assoc]
    have hL : Nat.lcm q n = q * d := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * Nat.lcm q n = n * q := by rw [Nat.lcm_comm]; exact Nat.gcd_mul_lcm _ _
        _ = g * (q * d) := by rw [← hnd]; ring
    have hφn : n.totient = g.totient * d.totient := by rw [← hnd, Nat.totient_mul hgd]
    have hφL : (Nat.lcm q n).totient = q.totient * d.totient := by rw [hL, Nat.totient_mul hdq.symm]
    have hrC : ramC n ((r * q : ℕ) : ℤ) = (g.totient : ℂ) * ramC d (r : ℤ) := by
      rw [← hnd, leaf_kawada_ramanujan_mul hg hd hgd, h2, h3]
    rw [hsum, hrC, hφn, hφL]
    have hgφ : (g.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg).ne'
    have hdφ : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hqφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    push_cast
    field_simp
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- LEAF. Kawada pages 49 and 55, displays 3.12 and 6.2. Class MEDIUM.
The admissible progression dependent truncated series is the ordinary truncated series
for the argument times the progression modulus divided by its totient. -/
theorem leaf_kawada_progression_truncation_eq (C Y : ℝ) (r q : ℕ) (hq : 0 < q)
    (a : ℤ) (h : Sqa r q a ≠ 0) :
    kTruncS C Y r q a =
      (∑ n ∈ Icc 1 ⌊Real.log Y ^ C⌋₊,
        ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramanujanSum n (-((r * q : ℕ) : ℤ))) / (q.totient : ℂ) := by
  have h0 : Even r ∧ Int.gcd a q = 1 ∧ Int.gcd (a - (r : ℤ)) q = 1 := by
    by_contra h0
    simp [Sqa, h0] at h
  have h1 : Int.gcd ((r : ℤ) - a) q = 1 := by
    have e : (r : ℤ) - a = -(a - (r : ℤ)) := by ring
    rw [e]
    change (-(a - (r : ℤ))).natAbs.gcd q = 1
    rw [Int.natAbs_neg]
    exact h0.2.2
  rw [kTruncS, sum_div]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hcoef := leaf_kawada_progression_coefficient hq hn1 a h0.2.1 h1
  push_cast at hcoef ⊢
  rw [hcoef]
  congr 1
  congr 1
  change ramC n ((r * q : ℕ) : ℤ) = ramanujanSum n (-((r * q : ℕ) : ℤ))
  rw [leaf_kawada_ramanujan_divisor hn1, Int.natAbs_natCast]
  have hc := LeanLab.LPZ2007.ramanujan_kluyver1129 hn1 (-((r * q : ℕ) : ℤ))
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hc
  rw [← hc]
  apply sum_congr rfl
  intro b _
  unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e LeanLab.LPZ2007.phase131
  push_cast
  ring_nf

/-- LEAF. Kawada page 56 display 6.5 for two primes. Class EASY.
The ordinary Rankin tail gives the pointwise progression dependent truncation bound. -/
theorem leaf_kawada_pointwise_tail (C Y : ℝ) (_hY : 0 < Y) (hL : 1 ≤ Real.log Y)
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (a : ℤ) (h : Sqa r q a ≠ 0) :
    ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
      (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient) := by
  have h0 : Even r ∧ Int.gcd a q = 1 ∧ Int.gcd (a - (r : ℤ)) q = 1 := by
    by_contra h0
    simp [Sqa, h0] at h
  rw [leaf_kawada_progression_truncation_eq C Y r q hq a h]
  rw [Sqa, ite_eq_left h0, Complex.ofReal_div, Complex.ofReal_natCast, ← sub_div, norm_div, Complex.norm_natCast]
  have hb := leaf_ramanujan_rankin_tail (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos (by linarith : 0 < Real.log Y) C) (Nat.mul_pos hr hq)
  refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- LEAF. Kawada pages 49 and 56 displays 3.12, 3.13 and 6.5. Class MEDIUM.
The singular series truncation estimate for the adapted argument window is the exact
statement of the truncation leaf of the major arc assembly. -/
theorem leaf_kawada_singular_truncation :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_singular_truncation :=
  leaf_singular_truncation_of_rankin leaf_kawada_pointwise_tail

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14. Class EASY.
The major arc estimate follows from the minor arc estimate and the major arc approximation
by the truncated series. -/
theorem leaf_major_arcs_of_minor_and_truncated
    (hminor : type_of% @Decomp598Theorem6LeavesKawada.leaf_minor_arcs)
    (htrunc : type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_major_truncated) :
    type_of% @Decomp598Theorem6LeavesKawada.leaf_major_arcs :=
  leaf_major_arcs_of_truncation hminor htrunc leaf_kawada_singular_truncation


open Finset Filter MeasureTheory Decomp598Theorem6LeavesKawada
open scoped Classical

/-- LEAF. Kawada pages 45 and 46, the major arc domains. Class MEDIUM.
With the stated width and the shift of a unit interval, the closed reduced rational
arcs lie in the interval and distinct arcs are disjoint. -/
theorem leaf_major_arc_geometry (R w s : ℝ) (hR : 0 < R) (hw : 0 ≤ w) (hws : w ≤ s)
    (hs : s + w ≤ 1 / R) (hsep : 2 * w * R ^ 2 < 1) :
    (∀ q ∈ Icc 1 ⌊R⌋₊, ∀ a ∈ Split398aMajor.redRes q,
      Set.Icc ((a : ℝ) / q - w) ((a : ℝ) / q + w) ⊆ Set.Icc s (1 + s)) ∧
    (∀ q ∈ Icc 1 ⌊R⌋₊, ∀ a ∈ Split398aMajor.redRes q,
      ∀ q' ∈ Icc 1 ⌊R⌋₊, ∀ a' ∈ Split398aMajor.redRes q', (q, a) ≠ (q', a') →
      Disjoint (Set.Icc ((a : ℝ) / q - w) ((a : ℝ) / q + w))
        (Set.Icc ((a' : ℝ) / q' - w) ((a' : ℝ) / q' + w))) := by
  have hqR {q : ℕ} (hq : q ∈ Icc 1 ⌊R⌋₊) : (0 : ℝ) < q ∧ (q : ℝ) ≤ R :=
    ⟨by exact_mod_cast (mem_Icc.mp hq).1, (Nat.le_floor_iff hR.le).mp (mem_Icc.mp hq).2⟩
  refine ⟨?_, ?_⟩
  · intro q hq a ha x hx
    obtain ⟨hq0, hqr⟩ := hqR hq
    obtain ⟨ha1, haq⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have har : (a : ℝ) ≤ q := by exact_mod_cast haq
    have hsmall : 1 / R ≤ (a : ℝ) / q := (one_div_le_one_div_of_le hq0 hqr).trans
      (div_le_div_of_nonneg_right ha0 hq0.le)
    have hbig : (a : ℝ) / q ≤ 1 := (div_le_one hq0).mpr har
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro q hq a ha q' hq' a' ha' hne
    obtain ⟨hq0, hqr⟩ := hqR hq
    obtain ⟨hq'0, hq'r⟩ := hqR hq'
    let d : ℤ := (a : ℤ) * q' - (a' : ℤ) * q
    have hd : d ≠ 0 := by
      intro he
      have he' : a * q' = a' * q := by
        have hi : (a : ℤ) * q' = (a' : ℤ) * q := by dsimp [d] at he; omega
        exact_mod_cast hi
      obtain ⟨e1, e2⟩ := Split398aMajor.reduced_eq (mem_Icc.mp hq).1
        (mem_filter.mp ha).2 (mem_filter.mp ha').2 he'
      exact hne (by rw [e1, e2])
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    rw [Set.disjoint_left]
    intro x hx hx'
    have hh : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ 2 * w := by
      apply abs_le.mpr
      constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have he : (a : ℝ) / q - (a' : ℝ) / q' = (d : ℝ) / ((q : ℝ) * q') := by
      dsimp [d]
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos (mul_pos hq0 hq'0), div_le_iff₀ (mul_pos hq0 hq'0)] at hh
    have hqq : (q : ℝ) * q' ≤ R ^ 2 := by rw [pow_two]; exact mul_le_mul hqr hq'r hq'0.le hR.le
    have hl : |(d : ℝ)| ≤ 2 * w * R ^ 2 := hh.trans (mul_le_mul_of_nonneg_left hqq (by positivity))
    linarith

/-- LEAF. Kawada pages 45 and 46, with the Halupczok endpoints on page 339. Class MEDIUM.
At all sufficiently large scales the chosen arc width and translated unit interval
satisfy the major arc geometry bounds. -/
theorem leaf_major_width_geometry (A C ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ X Y : ℝ, Y₀ ≤ Y → c * X ^ (2 / 3 + ε) ≤ Y → Y ≤ X →
      let R := Real.log Y ^ C
      let w := Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)
      let s := X ^ (-(1 / 6) : ℝ)
      0 < R ∧ 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ s ∧ s + w ≤ 1 / R ∧ 2 * w * R ^ 2 < 1 := by
  let D := 2 * A + 2 * C + 2
  have h1 := Split398aMajor.log_rpow_le_eventually D (show (0 : ℝ) < 3 / 4 by norm_num)
    (show 0 < c ^ (1 / 4 : ℝ) by positivity)
  have h2 := Split398aMajor.log_rpow_le_eventually C (show (0 : ℝ) < 1 / 6 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h3 := Split398aMajor.log_rpow_le_eventually (D + 2 * C) (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h4 := Split398aMajor.log_rpow_le_eventually D (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨max Y₀ (Real.exp 1), ?_⟩
  intro X Y hY hxy hyx
  obtain ⟨b1, b2, b3, b4⟩ := hY₀ Y ((le_max_left _ _).trans hY)
  let R := Real.log Y ^ C
  let w := Y⁻¹ * Real.log Y ^ D
  let s := X ^ (-(1 / 6) : ℝ)
  change 0 < R ∧ 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ s ∧ s + w ≤ 1 / R ∧ 2 * w * R ^ 2 < 1
  have hYe : Real.exp 1 ≤ Y := (le_max_right _ _).trans hY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX1 := hY1.trans hyx
  have hXp : 0 < X := by linarith
  have hLp : 0 < Real.log Y := by linarith [(Real.le_log_iff_exp_le hYp).mpr hYe]
  have hR : 0 < R := Real.rpow_pos_of_pos hLp _
  have hw : 0 < w := mul_pos (inv_pos.mpr hYp) (Real.rpow_pos_of_pos hLp _)
  have hs : w ≤ s := by
    have hh : c * X ^ (2 / 3 : ℝ) ≤ Y :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hc.le).trans hxy
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ c * X ^ (2 / 3 : ℝ)) hh (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hXp.le (2 / 3 : ℝ)), ← Real.rpow_mul hXp.le,
      show (2 / 3 : ℝ) * (1 / 4) = 1 / 6 by norm_num] at hp
    dsimp [w, s]
    rw [Real.rpow_neg hXp.le, ← one_div (X ^ (1 / 6 : ℝ)), le_div_iff₀ (Real.rpow_pos_of_pos hXp _)]
    calc
      _ ≤ Y⁻¹ * (c ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) * X ^ (1 / 6 : ℝ) := by gcongr
      _ = Y⁻¹ * (Y ^ (3 / 4 : ℝ) * (c ^ (1 / 4 : ℝ) * X ^ (1 / 6 : ℝ))) := by ring
      _ ≤ Y⁻¹ * (Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hYp, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one, inv_mul_cancel₀ hYp.ne']
  refine ⟨hR, hw, ?_, hs, ?_, ?_⟩
  · dsimp [w]
    rw [Real.rpow_one] at b4
    refine (mul_le_mul_of_nonneg_left b4 (inv_nonneg.mpr hYp.le)).trans_eq ?_
    field_simp
  · have hsy : s ≤ Y ^ (-(1 / 6) : ℝ) := Real.rpow_le_rpow_of_nonpos hYp hyx (by norm_num)
    have hSR : (s + w) * R ≤ 1 := by
      calc
        _ ≤ (2 * Y ^ (-(1 / 6) : ℝ)) * ((1 / 2 : ℝ) * Y ^ (1 / 6 : ℝ)) := by
          apply mul_le_mul (by linarith) b2 hR.le (by positivity)
        _ = _ := by
          rw [show (2 * Y ^ (-(1 / 6) : ℝ)) * (1 / 2 * Y ^ (1 / 6 : ℝ)) =
            Y ^ (-(1 / 6) : ℝ) * Y ^ (1 / 6 : ℝ) by ring]
          rw [← Real.rpow_add hYp, show (-(1 / 6) : ℝ) + 1 / 6 = 0 by norm_num, Real.rpow_zero]
    exact (le_div_iff₀ hR).mpr hSR
  · dsimp only [w, R]
    let L := Real.log Y
    change 2 * (Y⁻¹ * L ^ D) * (L ^ C) ^ 2 < 1
    have e : L ^ D * (L ^ C) ^ 2 = L ^ (D + 2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp]
      congr 1
      push_cast
      ring
    rw [Real.rpow_one] at b3
    calc
      _ = 2 * Y⁻¹ * (L ^ D * (L ^ C) ^ 2) := by ring
      _ = 2 * Y⁻¹ * L ^ (D + 2 * C) := by rw [e]
      _ ≤ 2 * Y⁻¹ * ((1 / 4 : ℝ) * Y) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
      _ < _ := by norm_num

/-- LEAF. Kawada pages 45 and 48 display 3.7. Class MEDIUM.
An integral over the disjoint major arcs is the sum of the corresponding translated
integrals on a single interval of the chosen width. -/
theorem leaf_major_translate_integral (R w s : ℝ) (hR : 0 < R) (hw : 0 ≤ w) (hws : w ≤ s)
    (hs : s + w ≤ 1 / R) (hsep : 2 * w * R ^ 2 < 1) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x in Set.Icc s (1 + s) ∩ Decomp598Theorem6LeavesKawada.majorArcs R w, F x) =
      ∑ q ∈ Icc 1 ⌊R⌋₊, ∑ a ∈ Split398aMajor.redRes q,
        ∫ x in Set.Ioo (-w) w, F ((a : ℝ) / q + x) := by
  obtain ⟨hsub, hdisj⟩ := leaf_major_arc_geometry R w s hR hw hws hs hsep
  let S := (Icc 1 ⌊R⌋₊).sigma Split398aMajor.redRes
  let arc := fun p : Σ _ : ℕ, ℕ => Set.Icc ((p.2 : ℝ) / p.1 - w) ((p.2 : ℝ) / p.1 + w)
  have hU : Decomp598Theorem6LeavesKawada.majorArcs R w = ⋃ p ∈ S, arc p := by
    ext x
    simp only [Decomp598Theorem6LeavesKawada.majorArcs, Set.mem_iUnion, S, Split398aMajor.redRes, Finset.mem_sigma,
      exists_prop, Sigma.exists, arc]
    constructor
    · rintro ⟨q, hq, a, ha, h⟩
      exact ⟨q, a, ⟨hq, ha⟩, h⟩
    · rintro ⟨q, a, ⟨hq, ha⟩, h⟩
      exact ⟨q, hq, a, ha, h⟩
  have hbase : Decomp598Theorem6LeavesKawada.majorArcs R w ⊆ Set.Icc s (1 + s) := by
    rw [hU]
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hq, ha⟩ := mem_sigma.mp hp
    exact hsub p.1 hq p.2 ha hx
  rw [Set.inter_eq_right.mpr hbase, hU, integral_biUnion_finset S
    (fun _ _ => measurableSet_Icc) ?_ (fun _ _ => hF.integrableOn_Icc)]
  · unfold S
    rw [sum_sigma]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro a ha
    dsimp [arc]
    rw [integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - w ≤ (a : ℝ) / q + w),
      ← intervalIntegral.integral_of_le (by linarith : -w ≤ w), intervalIntegral.integral_comp_add_left,
      ← sub_eq_add_neg]
  · intro p hp p' hp' hne
    obtain ⟨hq, ha⟩ := mem_sigma.mp (mem_coe.mp hp)
    obtain ⟨hq', ha'⟩ := mem_sigma.mp (mem_coe.mp hp')
    exact hdisj p.1 hq p.2 ha p'.1 hq' p'.2 ha' (fun h => hne
      (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))))

open Finset MeasureTheory Decomp598Theorem6LeavesKawada
open scoped Classical

/-- LEAF. Kawada pages 48 and 53 display 3.8. Class MEDIUM.
On the complement of a centered major arc, the squared Fourier coefficients of a
bounded polynomial times the interval model have sum at most the squared bound
of the polynomial divided by twice the arc width. -/
theorem leaf_major_geometric_tail (X Y w M : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (_hM : 0 ≤ M) (T : Finset ℤ)
    {P : ℝ → ℂ} (hP : Continuous P) (h : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖P x‖ ≤ M) :
    (∑ n ∈ T, ‖∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2) \ Set.Ioo (-w) w,
      eA (-(n : ℝ) * x) * (P x * ∑ k ∈ kRange X Y, eA ((k : ℝ) * x))‖ ^ 2) ≤
        M ^ 2 / (2 * w) := by
  let U := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let S := U \ Set.Ioo (-w) w
  let P₀ := fun x : ℝ => ∑ k ∈ kRange X Y, eA ((k : ℝ) * x)
  have hS : MeasurableSet S := measurableSet_Icc.diff measurableSet_Ioo
  have hSU : S ⊆ U := Set.sdiff_subset
  have hF : Continuous (fun x => P x * P₀ x) := by dsimp [P₀]; unfold eA; fun_prop
  have he :  -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hBes := leaf_restricted_bessel (-(1 / 2 : ℝ)) S hS (by simpa only [he] using hSU) T hF
  refine hBes.trans ?_
  have haux (x : ℝ) (hx : x ∈ S) : w ≤ |x| := by
    by_contra hh
    exact hx.2 (abs_lt.mp (lt_of_not_ge hh))
  have hi : IntegrableOn (fun x : ℝ => 1 / (4 * x ^ 2)) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.diff isOpen_Ioo) ?_
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have := haux x hx
    intro hz
    have hzero : x = 0 := by simpa using hz
    simp [hzero] at this
    linarith
  calc
    _ ≤ ∫ x in S, M ^ 2 * (1 / (4 * x ^ 2)) := by
      apply setIntegral_mono_on ((hF.norm.pow 2).integrableOn_Icc.mono_set hSU) (hi.const_mul _) hS
      intro x hx
      have hp := h x hx.1
      have hx0 : 0 < |x| := hw.trans_le (haux x hx)
      have hx1 : |x| ≤ 1 / 2 := abs_le.mpr hx.1
      have hp0 : ‖P₀ x‖ ≤ 1 / (2 * |x|) := by
        have hp0 := Split398aMajor.window_bound X Y hX hY hx0 hx1
        have e (t : ℝ) : eA t = Decomp398a.phase t := by
          unfold eA Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
          push_cast
          ring_nf
        simpa only [P₀, e] using hp0
      change ‖P x * P₀ x‖ ^ 2 ≤ _
      rw [norm_mul, mul_pow]
      calc
        _ ≤ M ^ 2 * (1 / (2 * |x|)) ^ 2 := by gcongr
        _ = _ := by rw [div_pow, mul_pow, sq_abs, one_pow]; norm_num
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ M ^ 2 * (1 / (2 * w)) :=
          mul_le_mul_of_nonneg_left (Split398aMajor.tail_integral hw hw2) (sq_nonneg M)
        _ = _ := by ring

/-- LEAF. Kawada page 48 display 3.7. Class EASY.
Replacing the second short interval polynomial by a model on one major arc costs
at most the product of the width, the first polynomial bound and the uniform model error. -/
theorem leaf_major_model_replacement (u w M E : ℝ) (hw : 0 ≤ w) (hM : 0 ≤ M)
    (m : ℕ) {P G B : ℝ → ℂ} (hP : Continuous P) (hG : Continuous G) (hB : Continuous B)
    (hp : ∀ x ∈ Set.Ioo (-w) w, ‖P x‖ ≤ M)
    (he : ∀ x ∈ Set.Ioo (-w) w, ‖G x - B x‖ ≤ E) :
    ‖(∫ x in Set.Ioo (-w) w, P x * G x * eA (-(m : ℝ) * (u + x))) -
      ∫ x in Set.Ioo (-w) w, P x * B x * eA (-(m : ℝ) * (u + x))‖ ≤ 2 * w * M * E := by
  have hPh : Continuous (fun x => eA (-(m : ℝ) * (u + x))) := by unfold eA; fun_prop
  have h1 : IntegrableOn (fun x => P x * G x * eA (-(m : ℝ) * (u + x))) (Set.Ioo (-w) w) volume :=
    ((hP.mul hG).mul hPh).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun x => P x * B x * eA (-(m : ℝ) * (u + x))) (Set.Ioo (-w) w) volume :=
    ((hP.mul hB).mul hPh).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← integral_sub h1 h2]
  have hpt (x : ℝ) (hx : x ∈ Set.Ioo (-w) w) :
      ‖P x * G x * eA (-(m : ℝ) * (u + x)) - P x * B x * eA (-(m : ℝ) * (u + x))‖ ≤ M * E := by
    rw [show P x * G x * eA (-(m : ℝ) * (u + x)) - P x * B x * eA (-(m : ℝ) * (u + x)) =
      (P x * (G x - B x)) * eA (-(m : ℝ) * (u + x)) by ring]
    have heA : ‖eA (-(m : ℝ) * (u + x))‖ = 1 := by
      unfold eA
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, norm_mul, heA, mul_one]
    exact mul_le_mul (hp x hx) (he x hx) (norm_nonneg _) hM
  have hv : volume (Set.Ioo (-w) w) < ⊤ := measure_Ioo_lt_top
  have hbound := norm_setIntegral_le_of_norm_le_const hv hpt
  rw [Real.volume_real_Ioo_of_le (by linarith : -w ≤ w)] at hbound
  exact hbound.trans_eq (by ring)

/-- LEAF. Kawada page 49 display 3.10 for two primes. Class MEDIUM.
The sum of the norms of the tail coefficients on a finite frequency set is bounded
by the first polynomial bound times the square root of the frequency count divided
by twice the width. -/
theorem leaf_major_geometric_tail_first_moment (X Y w M : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hM : 0 ≤ M) (T : Finset ℕ)
    {P : ℝ → ℂ} (hP : Continuous P) (h : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖P x‖ ≤ M) :
    (∑ k ∈ T, ‖∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2) \ Set.Ioo (-w) w,
      eA (-(2 * (k : ℝ)) * x) * (P x * ∑ j ∈ kRange X Y, eA ((j : ℝ) * x))‖) ≤
        M * Real.sqrt ((T.card : ℝ) / (2 * w)) := by
  let f := fun k : ℕ => ‖∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2) \ Set.Ioo (-w) w,
    eA (-(2 * (k : ℝ)) * x) * (P x * ∑ j ∈ kRange X Y, eA ((j : ℝ) * x))‖
  let e : ℕ ↪ ℤ := ⟨fun n => 2 * (n : ℤ), by
    intro n k hn
    change (2 : ℤ) * n = 2 * (k : ℤ) at hn
    omega⟩
  have htail := leaf_major_geometric_tail X Y w M hX hY hw hw2 hM (T.map e) hP h
  have he (k : ℕ) : ((e k : ℤ) : ℝ) = 2 * (k : ℝ) := by
    have hek : e k = 2 * (k : ℤ) := rfl
    rw [hek]
    push_cast
    rfl
  have ht : (∑ k ∈ T, f k ^ 2) ≤ M ^ 2 / (2 * w) := by
    simpa only [sum_map, he, f] using htail
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  change (∑ k ∈ T, f k) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (T.card : ℝ) * (M ^ 2 / (2 * w)) := hcs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

open Finset MeasureTheory Decomp598Theorem6LeavesKawada
open scoped Classical

/-- LEAF. Kawada pages 48 and 53 display 3.9. Class MEDIUM.
The full period model with the first prime polynomial reduces to its progression sum
with the rational phase. The second window contains each complementary integer. -/
theorem leaf_major_weighted_model_count (X1 X2 Y : ℝ) (hX2 : X2 ≤ 2 * X1 - Y)
    (q : ℕ) (a : ℤ) (k : ℕ) (hk : k ∈ kRange X1 Y) (β s : ℝ) :
    (∫ x in Set.Icc s (s + 1), P2 X2 Y q a (β + x) *
        (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x)) * eA (-(2 * (k : ℝ)) * x)) =
      P2 X2 Y q a β := by
  let U := (range (⌊X2 + Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ X2 < p ∧ (p : ℝ) ≤ X2 + Y ∧
      (p : ℤ) ≡ a [ZMOD q])
  let V := kRange (2 * X1 - X2 - Y) (3 * Y)
  let v := fun p : ℕ => (Real.log p : ℂ) * eA ((p : ℝ) * β)
  have hkw := (Fourier398.window_mem _ _ _).mp hk
  have hP (x : ℝ) : P2 X2 Y q a (β + x) = ∑ p ∈ U, v p * eA ((p : ℝ) * x) := by
    unfold P2 U v
    apply sum_congr rfl
    intro p hp
    rw [mul_add]
    unfold eA
    push_cast
    rw [mul_add, Complex.exp_add, mul_assoc]
    ring
  have he (x : ℝ) : eA x = Decomp398a.phase x := by
    unfold eA Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
    push_cast
    ring_nf
  have hi : ∀ p ∈ U, (∑ j ∈ V, if p + j = 2 * k then v p * (1 : ℂ) else 0) = v p := by
    intro p hp
    obtain ⟨_, _, hplo, hphi, _⟩ := mem_filter.mp hp
    have hpr : (p : ℝ) ≤ 2 * (k : ℝ) := by linarith [hkw.1]
    have hpN : p ≤ 2 * k := by exact_mod_cast hpr
    have hj : 2 * k - p ∈ V := by
      rw [Fourier398.window_mem]
      rw [Nat.cast_sub hpN, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨by linarith [hkw.1], by linarith [hkw.2]⟩
    rw [sum_eq_single_of_mem _ hj]
    · simp [Nat.add_sub_of_le hpN]
    · intro j _ hjn
      rw [ite_eq_right (by omega)]
  have hf := Fourier398.finite_convolution U V v (fun _ => (1 : ℂ)) (2 * k) s
  simp only [one_mul, Nat.cast_mul, Nat.cast_ofNat] at hf
  simp_rw [hP, he]
  rw [hf, sum_congr rfl hi]
  rfl

/-- LEAF. Kawada pages 49 and 53 display 3.9. Class MEDIUM.
The rational phase progression prime sum differs from its compatible residue model
by the sum of the prime progression discrepancies for the combined moduli. -/
theorem leaf_major_crt_main_error (X Y : ℝ) (n q r c : ℕ) (a : ℤ)
    (hXY : X + Y ≤ n) (hr : 0 < r) (hrX : (r : ℝ) ≤ X)
    {E : ℝ} (hE : ∀ b ∈ crtG a q r, crtErr X Y a q r b ≤ E) :
    ‖(∑ p ∈ P1 n X Y q a, (Real.log p : ℂ) * eA ((c : ℝ) / r * p)) -
        ((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ) *
          ∑ b ∈ crtG a q r, eA ((c : ℝ) / r * b)‖ ≤ (crtG a q r).card * E := by
  let f : ℕ → ℂ := fun p => eA ((c : ℝ) / r * p)
  have hph (t : ℝ) : eA t = LeanLab.PNTPort.LargeSieve.e t := by
    unfold eA LeanLab.PNTPort.LargeSieve.e
    push_cast
    ring_nf
  have hper (p : ℕ) : f p = f (p % r) := by
    unfold f
    rw [hph, hph]
    simpa only [Int.cast_natCast, div_mul_eq_mul_div] using
      LeanLab.PNTPort.Vinogradov.e_mod r hr (c : ℤ) p
  let D := fun b : ℕ => thetaAP X Y (Nat.lcm q r) (crtX a q r b) - Y / ((Nat.lcm q r).totient : ℝ)
  have he : (∑ p ∈ P1 n X Y q a, (Real.log p : ℂ) * f p) -
        ((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ) * ∑ b ∈ crtG a q r, f b =
      ∑ b ∈ crtG a q r, f b * (D b : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, D] using
        perQ_eq (fun p => (f p).re) hr (fun p => congrArg Complex.re (hper p)) hXY hrX
    · simpa only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, zero_add, add_zero, D] using
        perQ_eq (fun p => (f p).im) hr (fun p => congrArg Complex.im (hper p)) hXY hrX
  change ‖(∑ p ∈ P1 n X Y q a, (Real.log p : ℂ) * f p) -
        ((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ) * ∑ b ∈ crtG a q r, f b‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ b ∈ crtG a q r, ‖f b * (D b : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ crtG a q r, E := by
      apply sum_le_sum
      intro b hb
      change ‖eA ((c : ℝ) / r * b) * (D b : ℂ)‖ ≤ E
      rw [norm_mul, hph, LeanLab.PNTPort.LargeSieve.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hE b hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- LEAF. Kawada pages 49 and 53 displays 3.9 and 3.11. Class MEDIUM.
Summing the compatible progression models with the major arc rational phases gives
the specified truncated singular series times the real interval length. -/
theorem leaf_major_crt_model_sum (C Y : ℝ) (m q : ℕ) (a : ℤ) :
    (∑ r ∈ Icc 1 ⌊Real.log Y ^ C⌋₊, ∑ c ∈ Split398aMajor.redRes r,
      ((μ r : ℂ) / (r.totient : ℂ)) * eA (-(m : ℝ) * ((c : ℝ) / r)) *
        (((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ) *
          ∑ b ∈ crtG a q r, eA ((c : ℝ) / r * b))) =
      kTruncS C Y m q a * (Y : ℂ) := by
  have hp (u v : ℝ) : eA (u + v) = eA u * eA v := by
    unfold eA
    push_cast
    rw [mul_add, Complex.exp_add]
  rw [kTruncS, sum_mul]
  apply sum_congr rfl
  intro r hr
  have hr0 : 0 < r := (mem_Icc.mp hr).1
  let R := Split398aMajor.redRes r
  let V := crtG a q r
  let G := fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q r : ℤ)] ∧ b.Coprime r
  let I := (Icc 1 r).filter G
  have hV : V = (range r).filter G := by
    ext b
    rw [mem_crtG, mem_filter, mem_range, crt_exists_iff]
    have hh : ((b : ℤ) ≡ a [ZMOD (Nat.gcd q r : ℤ)]) ↔ (Nat.gcd q r : ℤ) ∣ (b : ℤ) - a :=
      ⟨fun h => h.symm.dvd, fun h => (Int.modEq_of_dvd h).symm⟩
    simp only [G, hh, Nat.Coprime, and_comm]
  have hsvn : ∑ b ∈ V, ramC r ((m : ℤ) - b) = ∑ b ∈ I, ramC r ((m : ℤ) - b) := by
    let f : ℕ → ℂ := fun b => if G b then ramC r ((m : ℤ) - b) else 0
    have hmod : (r : ℤ) ≡ 0 [ZMOD (Nat.gcd q r : ℤ)] := by
      exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast Nat.gcd_dvd_right q r)
    have hmodr : (r : ℤ) ≡ 0 [ZMOD (r : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    have hG : G r ↔ G 0 := by
      have h1 : (r : ℤ) ≡ a [ZMOD (Nat.gcd q r : ℤ)] ↔ (0 : ℤ) ≡ a [ZMOD (Nat.gcd q r : ℤ)] :=
        ⟨fun h => hmod.symm.trans h, fun h => hmod.trans h⟩
      have h2 : r.Coprime r ↔ (0 : ℕ).Coprime r := by
        change Int.gcd (r : ℤ) r = 1 ↔ Int.gcd (0 : ℤ) r = 1
        rw [kawada_gcd_modEq hmodr]
      simpa only [G, Nat.cast_zero] using and_congr h1 h2
    have hf : f r = f 0 := by
      have he := leaf_kawada_ramanujan_congr hr0 ((Int.ModEq.refl (m : ℤ)).sub hmodr)
      simp only [f, hG, he, Nat.cast_zero]
    rw [hV]
    unfold I
    rw [sum_filter, sum_filter]
    exact (kawada_residue_sum_swap hr0 f hf).symm
  let F := fun b c : ℕ => eA (-(m : ℝ) * ((c : ℝ) / r)) * eA ((c : ℝ) / r * b)
  have hinner (b : ℕ) : (∑ c ∈ R, F b c) = ramC r ((m : ℤ) - b) := by
    have hn : ramC r ((b : ℤ) - m) = ramC r ((m : ℤ) - b) := by
      rw [leaf_kawada_ramanujan_divisor hr0, leaf_kawada_ramanujan_divisor hr0,
        show (b : ℤ) - m = -((m : ℤ) - b) by ring, Int.natAbs_neg]
    rw [← hn]
    unfold ramC
    apply sum_congr rfl
    intro c _
    unfold F
    rw [← hp]
    push_cast
    congr 1
    ring
  have hmove : (∑ c ∈ R, eA (-(m : ℝ) * ((c : ℝ) / r)) *
      ∑ b ∈ V, eA ((c : ℝ) / r * b)) = ∑ b ∈ I, ramC r ((m : ℤ) - b) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← hsvn]
    exact sum_congr rfl fun b _ => hinner b
  change (∑ c ∈ R, _) = (_ : ℂ) * (Y : ℂ)
  have hfac : (∑ c ∈ R, ((μ r : ℂ) / (r.totient : ℂ)) * eA (-(m : ℝ) * ((c : ℝ) / r)) *
      (((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ) * ∑ b ∈ V, eA ((c : ℝ) / r * b))) =
      (((μ r : ℂ) / (r.totient : ℂ)) * ((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ)) *
        ∑ c ∈ R, eA (-(m : ℝ) * ((c : ℝ) / r)) * ∑ b ∈ V, eA ((c : ℝ) / r * b) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hfac, hmove]
  push_cast
  ring

/-- LEAF. Kawada pages 48 to 49 displays 3.7 to 3.11 for two primes. Class MEDIUM.
On one translated major arc the summed error is bounded by the model approximation
error, the geometric integral tail and the complete residue model error. -/
theorem leaf_major_arc_fixed_error (X1 X2 Y u w M E D : ℝ)
    (hX2 : X2 ≤ 2 * X1 - Y) (hY : 0 ≤ Y) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (hM : 0 ≤ M) (q : ℕ) (a : ℤ) (T : Finset ℕ) (hT : T ⊆ kRange X1 Y) (b Z : ℂ)
    (hP : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖P2 X2 Y q a (u + x)‖ ≤ M)
    (hE : ∀ x ∈ Set.Ioo (-w) w,
      ‖P3 X1 X2 Y (u + x) - b * (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x))‖ ≤ E)
    (hD : ‖P2 X2 Y q a u - Z‖ ≤ D) :
    (∑ k ∈ T, ‖(∫ x in Set.Ioo (-w) w, circF X1 X2 Y q a (2 * k) (u + x)) -
        b * eA (-(2 * (k : ℝ)) * u) * Z‖) ≤
      (T.card : ℝ) * (2 * w * M * E) + ‖b‖ * (M * Real.sqrt ((T.card : ℝ) / (2 * w))) +
        (T.card : ℝ) * (‖b‖ * D) := by
  let I := Set.Ioo (-w) w
  let U := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let P := fun x => P2 X2 Y q a (u + x)
  let G := fun x => P3 X1 X2 Y (u + x)
  let B := fun x : ℝ => ∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x)
  let F := fun k x => eA (-(2 * (k : ℝ)) * x) * (P x * B x)
  let h := fun k : ℕ => b * eA (-(2 * (k : ℝ)) * u)
  have hPC : Continuous P := by dsimp [P]; unfold P2 eA; fun_prop
  have hGC : Continuous G := by dsimp [G]; unfold P3 eA; fun_prop
  have hBC : Continuous B := by dsimp [B]; unfold eA; fun_prop
  have hFC (k : ℕ) : Continuous (F k) := by
    have hE' : Continuous (fun x : ℝ => eA (-(2 * (k : ℝ)) * x)) := by unfold eA; fun_prop
    exact hE'.mul (hPC.mul hBC)
  have hco (k : ℕ) : ‖h k‖ = ‖b‖ := by
    unfold h
    rw [norm_mul]
    have h1 : ‖eA (-(2 * (k : ℝ)) * u)‖ = 1 := by
      unfold eA
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    rw [h1, mul_one]
  have hI : I ⊆ U := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hps (k : ℕ) : (∫ x in I, P x * (b * B x) * eA (-(2 * (k : ℝ)) * (u + x))) =
      h k * ∫ x in I, F k x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have he (u v : ℝ) : eA (u + v) = eA u * eA v := by
      unfold eA
      push_cast
      rw [mul_add, Complex.exp_add]
    unfold h F
    rw [mul_add, he]
    ring
  have hpt (k : ℕ) (hk : k ∈ T) :
      ‖(∫ x in I, circF X1 X2 Y q a (2 * k) (u + x)) - h k * Z‖ ≤
        2 * w * M * E + ‖b‖ * ‖∫ x in U \ I, F k x‖ + ‖b‖ * D := by
    have hnear := leaf_major_model_replacement u w M E hw.le hM (2 * k) hPC hGC (hBC.const_mul b)
      (fun x hx => hP x (hI hx)) hE
    simp only [I, P, G, B, circF, Nat.cast_mul, Nat.cast_ofNat] at hnear ⊢
    change ‖(∫ x in I, P x * G x * eA (-(2 * (k : ℝ)) * (u + x))) - h k * Z‖ ≤ _
    have hfint : IntegrableOn (F k) U volume := (hFC k).integrableOn_Icc
    have hsub := setIntegral_sdiff measurableSet_Ioo hfint hI
    change (∫ x in U \ I, F k x) = (∫ x in U, F k x) - ∫ x in I, F k x at hsub
    have hfull : (∫ x in U, F k x) = P2 X2 Y q a u := by
      have he : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
      have hf := leaf_major_weighted_model_count X1 X2 Y hX2 q a k (hT hk) u (-(1 / 2))
      rw [he] at hf
      convert hf using 1
      apply integral_congr_ae
      filter_upwards with x
      unfold F P B
      ring
    have hsplit : (∫ x in I, P x * G x * eA (-(2 * (k : ℝ)) * (u + x))) - h k * Z =
        ((∫ x in I, P x * G x * eA (-(2 * (k : ℝ)) * (u + x))) -
          ∫ x in I, P x * (b * B x) * eA (-(2 * (k : ℝ)) * (u + x))) -
          h k * (∫ x in U \ I, F k x) + h k * (P2 X2 Y q a u - Z) := by
      rw [hps, hsub, hfull]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hnear
    · rw [norm_mul, hco]
    · rw [norm_mul, hco]
      exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  have hfar := leaf_major_geometric_tail_first_moment (2 * X1 - X2 - Y) (3 * Y) w M
    (by linarith) (by linarith) hw hw2 hM T hPC hP
  change (∑ k ∈ T, ‖∫ x in U \ I, F k x‖) ≤ _ at hfar
  calc
    _ ≤ ∑ k ∈ T, (2 * w * M * E + ‖b‖ * ‖∫ x in U \ I, F k x‖ + ‖b‖ * D) :=
      sum_le_sum hpt
    _ = (T.card : ℝ) * (2 * w * M * E) + ‖b‖ * (∑ k ∈ T, ‖∫ x in U \ I, F k x‖) +
        (T.card : ℝ) * (‖b‖ * D) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ _ := by gcongr

/-- LEAF. Kawada page 50 display 3.14. Class MEDIUM.
Theorem 3 of Halupczok bounds the sum of the maximum progression discrepancies
for each positive modulus at the same cutoff. -/
theorem leaf_major_bv_discrepancies (h3 : Theorem3) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ c1 c2 : ℝ, 0 < c1 → 0 < c2 →
    ∃ K Y0 : ℝ, ∀ X Y Q : ℝ, Y0 ≤ Y → Y ≤ X → c1 * X ^ (3 / 5 + ε) ≤ Y →
    Q ≤ c2 * Y * X ^ (-(1 / 2) : ℝ) * Real.log X ^ (-B) →
      ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧
        (∀ q : ℕ, 0 < q → ∀ a : ℤ, Int.gcd a q = 1 →
          |thetaAP X Y q a - Y / (q.totient : ℝ)| ≤ E q) ∧
        ∑ q ∈ Icc 1 ⌊Q⌋₊, E q ≤ K * Y * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨B, hB, h⟩ := h3 A ε hA hε
  refine ⟨B, hB, fun c1 c2 hc1 hc2 => ?_⟩
  obtain ⟨K, Y0, hK⟩ := h c1 c2 hc1 hc2
  refine ⟨K, Y0, ?_⟩
  intro X Y Q hY hYX hXY hQ
  let Δ := fun (q : ℕ) (a : ℤ) => |thetaAP X Y q a - Y / (q.totient : ℝ)|
  have hθ {q : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD q]) : thetaAP X Y q a = thetaAP X Y q b := by
    unfold thetaAP
    apply sum_congr _ fun _ _ => rfl
    ext p
    simp only [mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans h⟩
    · exact fun hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans h.symm⟩
  have hex (q : ℕ) : ∃ a : ℤ, Int.gcd a q = 1 ∧
      (0 < q → ∀ b : ℤ, Int.gcd b q = 1 → Δ q b ≤ Δ q a) := by
    by_cases hq : 0 < q
    · let R := (Ico (0 : ℤ) (q : ℤ)).filter (fun a => Int.gcd a q = 1)
      have hqp : (0 : ℤ) < q := by exact_mod_cast hq
      have hR (a : ℤ) (ha : Int.gcd a q = 1) : a % (q : ℤ) ∈ R := by
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hqp.ne', Int.emod_lt_of_pos _ hqp⟩, ?_⟩
        exact (Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_modEq (Int.mod_modEq a (q : ℤ)) ha))
      obtain ⟨a, ha, hmax⟩ := exists_max_image R (Δ q) ⟨(1 : ℤ) % q, hR 1 (by simp)⟩
      refine ⟨a, (mem_filter.mp ha).2, fun _ b hb => ?_⟩
      have hbR := hR b hb
      have he : Δ q b = Δ q (b % (q : ℤ)) := by dsimp [Δ]; rw [hθ (Int.mod_modEq _ _)]
      rw [he]
      exact hmax _ hbR
    · exact ⟨1, by simp, fun h => False.elim (hq h)⟩
  choose a ha hmax using hex
  exact ⟨fun q => Δ q (a q), fun _ => abs_nonneg _, hmax, hK X Y Q hY hYX hXY hQ a ha⟩

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14 for two primes. Class MEDIUM.
For one progression modulus, the major arc truncated approximation is bounded
by the uniform prime polynomial error, the geometric tail and the compatible
progression discrepancies. -/
theorem leaf_major_truncated_fixed_modulus (A C X1 X2 Y M E3 : ℝ)
    (hX2 : X2 ≤ 2 * X1 - Y) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE3 : 0 ≤ E3)
    (q : ℕ) (a : ℤ) (T : Finset ℕ) (hT : T ⊆ kRange X1 Y) (D : ℕ → ℝ)
    (hD0 : ∀ r, 0 ≤ D r)
    (hP2 : ∀ x, ‖P2 X2 Y q a x‖ ≤ M)
    (hD : ∀ r b : ℕ, b ∈ crtG a q r → crtErr X2 Y a q r b ≤ D r) :
    let R := Real.log Y ^ C
    let w := Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)
    let s := X1 ^ (-(1 / 6) : ℝ)
    0 < R → 0 < w → w ≤ 1 / 2 → w ≤ s → s + w ≤ 1 / R → 2 * w * R ^ 2 < 1 → R ≤ X2 →
    (∀ r ∈ Icc 1 ⌊R⌋₊, ∀ c ∈ Split398aMajor.redRes r, ∀ x ∈ Set.Ioo (-w) w,
      ‖P3 X1 X2 Y ((c : ℝ) / r + x) - ((μ r : ℂ) / (r.totient : ℂ)) *
        (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x))‖ ≤ E3) →
    (∑ k ∈ T, ‖(∫ x in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q a (2 * k) x) -
        kTruncS C Y (2 * k) q a * (Y : ℂ)‖) ≤
      (R ^ 2) * ((T.card : ℝ) * (2 * w * M * E3)) +
        R * (M * Real.sqrt ((T.card : ℝ) / (2 * w))) +
        (T.card : ℝ) * ∑ r ∈ Icc 1 ⌊R⌋₊, (r : ℝ) * D r := by
  dsimp only
  let R := Real.log Y ^ C
  let w := Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)
  let s := X1 ^ (-(1 / 6) : ℝ)
  change 0 < R → 0 < w → w ≤ 1 / 2 → w ≤ s → s + w ≤ 1 / R → 2 * w * R ^ 2 < 1 → R ≤ X2 → _
  intro hR hw hw2 hws hs hsep hRX hP3
  let U := Icc 1 ⌊R⌋₊
  let Z := fun (r c : ℕ) => (((Y / ((Nat.lcm q r).totient : ℝ) : ℝ) : ℂ)) *
    ∑ b ∈ crtG a q r, eA ((c : ℝ) / r * b)
  let b := fun r : ℕ => (μ r : ℂ) / (r.totient : ℂ)
  let I := fun (r c k : ℕ) => ∫ x in Set.Ioo (-w) w, circF X1 X2 Y q a (2 * k) ((c : ℝ) / r + x)
  let F := fun (r c k : ℕ) => I r c k - b r * eA (-(2 * (k : ℝ)) * ((c : ℝ) / r)) * Z r c
  let a0 := (T.card : ℝ) * (2 * w * M * E3)
  let a1 := M * Real.sqrt ((T.card : ℝ) / (2 * w))
  have ha0 : 0 ≤ a0 := by dsimp [a0]; positivity
  have ha1 : 0 ≤ a1 := mul_nonneg hM (Real.sqrt_nonneg _)
  have hR' (r : ℕ) (hr : r ∈ U) : (r : ℝ) ≤ R := (Nat.le_floor_iff hR.le).mp (mem_Icc.mp hr).2
  have hcrt (r c : ℕ) (hr : r ∈ U) : ‖P2 X2 Y q a ((c : ℝ) / r) - Z r c‖ ≤ (r : ℝ) * D r := by
    have hb := leaf_major_crt_main_error X2 Y ⌈X2 + Y⌉₊ q r c a (Nat.le_ceil _)
      (mem_Icc.mp hr).1 ((hR' r hr).trans hRX) (hD r)
    have hW : (range (⌊X2 + Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ X2 < p ∧ (p : ℝ) ≤ X2 + Y ∧
        (p : ℤ) ≡ a [ZMOD q]) = P1 ⌈X2 + Y⌉₊ X2 Y q a := by
      ext p
      simp only [P1, mem_filter, mem_range]
      constructor
      · rintro ⟨_, hpr, hlo, hhi, hc⟩
        exact ⟨Nat.lt_succ_of_le (by exact_mod_cast hhi.trans (Nat.le_ceil (X2 + Y))), hpr, hlo, hhi, hc⟩
      · rintro ⟨_, hpr, hlo, hhi, hc⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor hhi), hpr, hlo, hhi, hc⟩
    unfold P2 Z
    rw [hW]
    have hc : ((crtG a q r).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (card_le_card (crtG_subset a q r)).trans_eq (card_range _)
    have he (p : ℕ) : eA ((p : ℝ) * ((c : ℝ) / r)) = eA ((c : ℝ) / r * p) := by rw [mul_comm]
    simp_rw [he]
    exact hb.trans (mul_le_mul_of_nonneg_right hc (hD0 r))
  have hlocal (r c : ℕ) (hr : r ∈ U) (hc : c ∈ Split398aMajor.redRes r) :
      ∑ k ∈ T, ‖F r c k‖ ≤ a0 + ‖b r‖ * a1 + (T.card : ℝ) * (‖b r‖ * ((r : ℝ) * D r)) :=
    leaf_major_arc_fixed_error X1 X2 Y ((c : ℝ) / r) w M E3 ((r : ℝ) * D r)
      hX2 hY hw hw2 hM q a T hT (b r) (Z r c) (fun x _ => hP2 _) (hP3 r hr c hc) (hcrt r c hr)
  have hnorm (r : ℕ) (hr : r ∈ U) :
      (∑ c ∈ Split398aMajor.redRes r, ‖b r‖) ≤ 1 := by
    have hφ : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hr).1
    have hb : ‖(μ r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    unfold b
    rw [norm_div, Complex.norm_natCast, sum_const, nsmul_eq_mul, Split398aMajor.card_redRes]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hφ.le) hφ.le).trans_eq ?_
    field_simp
  have hcard (r : ℕ) (hr : r ∈ U) : ((Split398aMajor.redRes r).card : ℝ) ≤ R := by
    rw [Split398aMajor.card_redRes]
    exact (by exact_mod_cast Nat.totient_le r : (r.totient : ℝ) ≤ r).trans (hR' r hr)
  have hU : (U.card : ℝ) ≤ R := by
    dsimp [U]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le hR.le
  have hsum (k : ℕ) : ‖(∫ x in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q a (2 * k) x) -
      kTruncS C Y (2 * k) q a * (Y : ℂ)‖ ≤ ∑ r ∈ U, ∑ c ∈ Split398aMajor.redRes r, ‖F r c k‖ := by
    have ht : (∫ x in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q a (2 * k) x) =
      ∑ r ∈ U, ∑ c ∈ Split398aMajor.redRes r, I r c k :=
      leaf_major_translate_integral R w s hR hw.le hws hs hsep (circF_continuous X1 X2 Y q a (2 * k))
    have hm : (∑ r ∈ U, ∑ c ∈ Split398aMajor.redRes r,
        b r * eA (-(2 * (k : ℝ)) * ((c : ℝ) / r)) * Z r c) =
        kTruncS C Y (2 * k) q a * (Y : ℂ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using leaf_major_crt_model_sum C Y (2 * k) q a
    rw [ht, ← hm, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
  calc
    _ ≤ ∑ k ∈ T, ∑ r ∈ U, ∑ c ∈ Split398aMajor.redRes r, ‖F r c k‖ := sum_le_sum fun k _ => hsum k
    _ = ∑ r ∈ U, ∑ c ∈ Split398aMajor.redRes r, ∑ k ∈ T, ‖F r c k‖ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      exact sum_comm
    _ ≤ ∑ r ∈ U, (R * a0 + a1 + (T.card : ℝ) * ((r : ℝ) * D r)) := by
      apply sum_le_sum
      intro r hr
      refine (sum_le_sum (fun c hc => hlocal r c hr hc)).trans ?_
      have hnorm' : ((Split398aMajor.redRes r).card : ℝ) * ‖b r‖ ≤ 1 := by
        simpa only [sum_const, nsmul_eq_mul] using hnorm r hr
      have hrD : 0 ≤ (r : ℝ) * D r := mul_nonneg (Nat.cast_nonneg _) (hD0 r)
      have haBound := (mul_le_mul_of_nonneg_right hnorm' ha1).trans_eq (one_mul a1)
      have hDBound := (mul_le_mul_of_nonneg_right hnorm' hrD).trans_eq (one_mul _)
      rw [sum_const, nsmul_eq_mul]
      calc
        _ = ((Split398aMajor.redRes r).card : ℝ) * a0 +
            (((Split398aMajor.redRes r).card : ℝ) * ‖b r‖) * a1 +
            (T.card : ℝ) * ((((Split398aMajor.redRes r).card : ℝ) * ‖b r‖) * ((r : ℝ) * D r)) := by ring
        _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hcard r hr) ha0) haBound)
            (mul_le_mul_of_nonneg_left hDBound (Nat.cast_nonneg _))
    _ = (U.card : ℝ) * (R * a0) + (U.card : ℝ) * a1 + (T.card : ℝ) * ∑ r ∈ U, (r : ℝ) * D r := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ R ^ 2 * a0 + R * a1 + _ := by
      have hRa : 0 ≤ R * a0 := mul_nonneg hR.le ha0
      rw [pow_two, mul_assoc R R a0]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hU hRa) (mul_le_mul_of_nonneg_right hU ha1)) le_rfl

/-- LEAF. Kawada pages 48 and 53 displays 3.7 and 3.9. Class EASY.
The modulus of the first prime polynomial is bounded by the progression weight. -/
theorem leaf_p2_norm_theta (X Y : ℝ) (q : ℕ) (a : ℤ) (x : ℝ) :
    ‖P2 X Y q a x‖ ≤ thetaAP X Y q a := by
  let P := fun p : ℕ => p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + Y ∧ (p : ℤ) ≡ a [ZMOD q]
  have hset : (range (⌊X + Y⌋₊ + 1)).filter P = (range (⌈X + Y⌉₊ + 1)).filter P := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp⟩
      exact ⟨Nat.lt_succ_of_le (by exact_mod_cast hp.2.2.1.trans (Nat.le_ceil _)), hp⟩
    · rintro ⟨_, hp⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hp.2.2.1), hp⟩
  unfold P2 thetaAP
  change ‖∑ p ∈ (range (⌊X + Y⌋₊ + 1)).filter P, (Real.log p : ℂ) * eA (p * x)‖ ≤ _
  rw [hset]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hpp := (mem_filter.mp hp).2.1
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hn : ‖eA ((p : ℝ) * x)‖ = 1 := by
    unfold eA
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14 for two primes. Class MEDIUM.
The adapted prime polynomial approximation of Kawada Lemma 1 and the short
interval progression estimate of Halupczok Theorem 3 imply the truncated
major arc bound. -/
theorem leaf_major_truncated_of_distribution (hBV : Theorem3)
    (hmodel : ∀ F C A ε c1 : ℝ, 0 < F → 0 < ε → 0 < c1 → ∃ K Y₀ : ℝ, 0 ≤ K ∧
      ∀ X1 X2 Y : ℝ, Y₀ ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y → Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      ∀ r ∈ Icc 1 ⌊Real.log Y ^ C⌋₊, ∀ c ∈ Split398aMajor.redRes r,
      ∀ x ∈ Set.Ioo (-(Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2))) (Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)),
      ‖P3 X1 X2 Y ((c : ℝ) / r + x) - ((μ r : ℂ) / (r.totient : ℂ)) *
        (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x))‖ ≤ K * Y * Real.log Y ^ (-F)) :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_major_truncated := by
  intro A ε hA hε
  refine ⟨1, ?_⟩
  intro C hC
  let D := 2 * A + 2 * C + 2
  let F := D + 2 * C + A + 1
  have hF : 0 < F := by dsimp [F, D]; linarith
  have hC' : 0 < A + 3 * C := by linarith
  obtain ⟨B, hB, hBv⟩ := leaf_major_bv_discrepancies hBV (A + 3 * C) (1 / 30) hC' (by norm_num)
  refine ⟨B + C + 1, by linarith, ?_⟩
  intro c1 c3 hc1 hc3 a
  let c := c1 * (2 : ℝ) ^ (-(19 / 30 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K, YB, hBv⟩ := hBv c (c3 * (3 : ℝ) ^ B) hc (by positivity)
  obtain ⟨K3, Y3, hK3, hmodel⟩ := hmodel F C A ε c1 hF hε hc1
  obtain ⟨YG, hgeom⟩ := leaf_major_width_geometry A C ε c1 hε hc1
  obtain ⟨YR, hYR⟩ := eventually_atTop.mp
    (Split398aMajor.log_rpow_le_eventually C (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  let J := Kc (1 / 4)
  let K₀ := 2 * J + max K 0
  refine ⟨(4 * K3 + 1) * K₀ + 2 * max K 0,
    max (max (max YB Y3) (max YG YR)) (max (Real.exp 1) (max (2 / c1 ^ 2) (c3 ^ 2))), ?_⟩
  intro X1 X2 Y Q hY hlen hYX1 hYX2 hX2 hQ hQupper
  have hYl : max (max YB Y3) (max YG YR) ≤ Y := (le_max_left _ _).trans hY
  have hYr : max (Real.exp 1) (max (2 / c1 ^ 2) (c3 ^ 2)) ≤ Y := (le_max_right _ _).trans hY
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hYr
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX11 : 1 ≤ X1 := hY1.trans hYX1
  have hX21 : 1 ≤ X2 := hY1.trans hYX2
  have hX2p : 0 < X2 := hYp.trans_le hYX2
  let L := Real.log Y
  let R := L ^ C
  let w := Y⁻¹ * L ^ D
  let s := X1 ^ (-(1 / 6) : ℝ)
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hL0 : 0 < L := by linarith
  obtain ⟨hR, hw, hw2, hws, hs, hsep⟩ := hgeom X1 Y ((le_max_left _ _).trans ((le_max_right _ _).trans hYl)) hlen hYX1
  change 0 < R at hR
  change 0 < w at hw
  change w ≤ 1 / 2 at hw2
  change w ≤ s at hws
  change s + w ≤ 1 / R at hs
  change 2 * w * R ^ 2 < 1 at hsep
  have hRY : R ≤ Y := by
    simpa only [L, R, Real.rpow_one, one_mul] using hYR Y ((le_max_right _ _).trans ((le_max_right _ _).trans hYl))
  have hQY : Q ≤ Y := by
    have hcs := (le_max_right (2 / c1 ^ 2) (c3 ^ 2)).trans ((le_max_right _ _).trans hYr)
    have hcY : c3 ≤ Real.sqrt Y := (Real.le_sqrt hc3.le hYp.le).mpr hcs
    have hx := Real.rpow_le_rpow_of_nonpos hYp hYX2 (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
    have hx0 : 0 ≤ X2 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX2p.le _
    have hl : L ^ (-(B + C + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    calc
      _ ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * L ^ (-(B + C + 1)) := hQupper
      _ ≤ Real.sqrt Y * Y * Y ^ (-(1 / 2) : ℝ) * 1 := by gcongr
      _ = _ := by rw [Real.rpow_neg hYp.le, ← Real.sqrt_eq_rpow]; field_simp [(Real.sqrt_pos.2 hYp).ne']
  have hQR : Q ≤ Q * R := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hL (by linarith))
  have hlogX2 : Real.log X2 ≤ 3 * L := by
    have hsq : c1 * Real.sqrt X1 ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX11 (by linarith)) hc1.le).trans hlen
    have hxx : X1 ≤ (Y / c1) ^ 2 := by
      have hs1 : Real.sqrt X1 ≤ Y / c1 := (le_div_iff₀ hc1).mpr (by linarith)
      have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs1 2
      rwa [Real.sq_sqrt (by linarith : 0 ≤ X1)] at hp
    have h2 : X2 ≤ Y ^ 3 := by
      have hh : 2 / c1 ^ 2 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hYr)
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg Y)
      calc
        _ ≤ 2 * (Y / c1) ^ 2 := by linarith
        _ = (2 / c1 ^ 2) * Y ^ 2 := by field_simp
        _ ≤ _ := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using (Real.log_le_log hX2p h2)
  have hX2len : c * X2 ^ (3 / 5 + (1 / 30 : ℝ)) ≤ Y := by
    have hX2' : X2 ≤ 2 * X1 := by linarith
    calc
      _ ≤ c * (2 * X1) ^ (19 / 30 : ℝ) := by
        rw [show (3 / 5 : ℝ) + 1 / 30 = 19 / 30 by norm_num]
        gcongr
      _ = c1 * X1 ^ (19 / 30 : ℝ) := by
        dsimp [c]
        rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ X1)]
        rw [show c1 * 2 ^ (-(19 / 30 : ℝ)) * (2 ^ (19 / 30 : ℝ) * X1 ^ (19 / 30 : ℝ)) =
          c1 * X1 ^ (19 / 30 : ℝ) * (2 ^ (-(19 / 30 : ℝ)) * 2 ^ (19 / 30 : ℝ)) by ring]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX11 (by linarith)) hc1.le).trans hlen
  have hBVq : Q * R ≤ c3 * (3 : ℝ) ^ B * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log X2 ^ (-B) := by
    have hX2log : 0 < Real.log X2 := hL0.trans_le (Real.log_le_log hYp hYX2)
    have hpow : L ^ (-B) ≤ (3 : ℝ) ^ B * Real.log X2 ^ (-B) := by
      calc
        _ = (3 : ℝ) ^ B * (3 * L) ^ (-B) := by
          rw [Real.mul_rpow (by norm_num) hL0.le, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
            add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX2log hlogX2 (neg_nonpos.mpr hB.le)) (by positivity)
    have hpow' : L ^ (-(B + C + 1)) * R ≤ L ^ (-B) := by
      dsimp [R]
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    calc
      _ ≤ (c3 * Y * X2 ^ (-(1 / 2) : ℝ) * L ^ (-(B + C + 1))) * R := mul_le_mul_of_nonneg_right hQupper hR.le
      _ = c3 * Y * X2 ^ (-(1 / 2) : ℝ) * (L ^ (-(B + C + 1)) * R) := by ring
      _ ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * ((3 : ℝ) ^ B * Real.log X2 ^ (-B)) :=
        mul_le_mul_of_nonneg_left (hpow'.trans hpow) (by positivity)
      _ = _ := by ring
  obtain ⟨E, hE0, hE, hEs⟩ := hBv X2 Y (Q * R) ((le_max_left _ _).trans ((le_max_left _ _).trans hYl)) hYX2 hX2len hBVq
  let N := ⌊Q⌋₊
  let Rn := ⌊R⌋₊
  let M := fun q : ℕ => Y / q.totient + E q
  have hM0 (q : ℕ) : 0 ≤ M q := add_nonneg (by positivity) (hE0 q)
  have hEsQ : ∑ q ∈ Icc 1 N, E q ≤ max K 0 * Y := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hE0 q)).trans (hEs.trans ?_)
    · exact Icc_subset_Icc_right (Nat.floor_le_floor hQR)
    · have hp : L ^ (-(A + 3 * C)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
      have h0 := Real.rpow_nonneg hL0.le (-(A + 3 * C))
      calc
        _ ≤ max K 0 * Y * L ^ (-(A + 3 * C)) := by gcongr; exact le_max_left _ _
        _ ≤ max K 0 * Y * 1 := by gcongr
        _ = _ := mul_one _
  have hM : ∑ q ∈ Icc 1 N, M q ≤ K₀ * Y * L := by
    have hN : (N : ℝ) ≤ Y := (Nat.floor_le (by linarith)).trans hQY
    have hN1 : (0 : ℝ) < N := by exact_mod_cast (show 1 ≤ N from Nat.le_floor (by simpa using hQ))
    have hlogN : 1 + Real.log N ≤ 2 * L := by linarith [Real.log_le_log hN1 hN]
    have hi := Decomp598Pointwise.reciprocal_totient_sum N
    dsimp only [M]
    simp_rw [div_eq_mul_inv]
    rw [sum_add_distrib, ← mul_sum]
    have hi' : (∑ q ∈ Icc 1 N, ((q.totient : ℝ))⁻¹) ≤ J * (1 + Real.log N) := by
      simpa only [J, one_div] using hi
    calc
      _ ≤ Y * (J * (1 + Real.log N)) + max K 0 * Y := add_le_add (mul_le_mul_of_nonneg_left hi' hYp.le) hEsQ
      _ ≤ Y * (J * (2 * L)) + max K 0 * Y * L := by
        have hJ := (Kc_pos (1 / 4)).le
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN hJ) hYp.le)
          (le_mul_of_one_le_right (by positivity) hL)
      _ = _ := by dsimp [K₀]; ring
  have hLcm : ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 Rn, E (Nat.lcm q r) ≤
      R ^ 2 * (max K 0 * Y * L ^ (-(A + 3 * C))) := by
    have hcap : (Rn : ℝ) ≤ R := Nat.floor_le hR.le
    have hcap' : (N * Rn : ℕ) ≤ ⌊Q * R⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact mul_le_mul (Nat.floor_le (by linarith)) hcap (Nat.cast_nonneg _) (by linarith)
    refine (leaf_major_lcm_discrepancy N Rn E hE0).trans ?_
    calc
      _ ≤ R ^ 2 * (∑ m ∈ Icc 1 ⌊Q * R⌋₊, E m) := by
        apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2)
        · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hcap') (fun m _ _ => hE0 m)
        · exact sum_nonneg fun m _ => hE0 m
        · positivity
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); exact hEs.trans (by gcongr; exact le_max_left _ _)
  let E3 := K3 * Y * L ^ (-F)
  let H := fun q : ℕ => (kRange X1 Y).filter (fun k => Sqa (2 * k) q a ≠ 0)
  let I := fun q k : ℕ => ‖(∫ x in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q a (2 * k) x) -
    kTruncS C Y (2 * k) q a * (Y : ℂ)‖
  have hcount (q : ℕ) : ((H q).card : ℝ) ≤ 2 * Y := by
    refine (by exact_mod_cast card_le_card (filter_subset _ _) : ((H q).card : ℝ) ≤ ((kRange X1 Y).card : ℝ)).trans ?_
    exact (card_kRange_le hYp.le).trans (by linarith)
  have ht (q : ℕ) (hq : q ∈ Icc 1 N) :
      (∑ k ∈ H q, I q k) ≤ R ^ 2 * (2 * Y * (2 * w * M q * E3)) +
        R * (M q * Real.sqrt (Y / w)) + 2 * Y * R * (∑ r ∈ Icc 1 Rn, E (Nat.lcm q r)) := by
    by_cases hqa : Int.gcd a q = 1
    · have hP2 (x : ℝ) : ‖P2 X2 Y q a x‖ ≤ M q := by
        refine (leaf_p2_norm_theta X2 Y q a x).trans ?_
        have hb := hE q (mem_Icc.mp hq).1 a hqa
        linarith [le_abs_self (thetaAP X2 Y q a - Y / q.totient)]
      have hD (r b : ℕ) (hb : b ∈ crtG a q r) : crtErr X2 Y a q r b ≤ E (Nat.lcm q r) := by
        by_cases hrr : r = 0
        · simp [hrr, crtG] at hb
        · exact hE _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (mem_Icc.mp hq).1; omega) hrr)) _ (gcd_crtX hqa hb)
      have hh := leaf_major_truncated_fixed_modulus A C X1 X2 Y (M q) E3 hX2 hYp.le (hM0 q)
        (by dsimp [E3]; positivity) q a (H q) (filter_subset _ _) (fun r => E (Nat.lcm q r))
        (fun r => hE0 _) hP2 hD hR hw hw2 hws hs hsep (hRY.trans hYX2)
        (hmodel X1 X2 Y ((le_max_right _ _).trans ((le_max_left _ _).trans hYl)) hlen hYX1 hYX2 hX2)
      refine hh.trans ?_
      have hsq : ((H q).card : ℝ) / (2 * w) ≤ Y / w := by rw [← mul_div_mul_left Y w (by norm_num : (2 : ℝ) ≠ 0)]; gcongr; exact hcount q
      have hrterm : (∑ r ∈ Icc 1 Rn, (r : ℝ) * E (Nat.lcm q r)) ≤ R * ∑ r ∈ Icc 1 Rn, E (Nat.lcm q r) := by
        rw [mul_sum]
        exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ((Nat.le_floor_iff hR.le).mp (mem_Icc.mp hr).2) (hE0 _)
      have hC0 : 0 ≤ E3 := by dsimp [E3]; positivity
      have hsubt : 0 ≤ ∑ r ∈ Icc 1 Rn, (r : ℝ) * E (Nat.lcm q r) :=
        sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (hE0 _)
      have h₁ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hcount q) (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * w) (hM0 q)) hC0)) (sq_nonneg R)
      have h₂ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (hM0 q)) hR.le
      have h₃ := mul_le_mul (hcount q) hrterm hsubt (by linarith : 0 ≤ 2 * Y)
      rw [mul_assoc (2 * Y)]
      exact add_le_add (add_le_add h₁ h₂) h₃
    · have he : H q = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro k hk hk'
        exact hk' (by simp [Sqa, hqa])
      rw [he, sum_empty]
      have hC0 : 0 ≤ E3 := by dsimp [E3]; positivity
      have hM' := hM0 q
      exact add_nonneg (add_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => hE0 _))
  have hScale : R * Real.sqrt (Y / w) * (Y * L) = Y ^ 2 * L ^ (-A) := by
    change L ^ C * Real.sqrt (Y / (Y⁻¹ * L ^ D)) * (Y * L) = Y ^ 2 * L ^ (-A)
    have he : Y / (Y⁻¹ * L ^ D) = (Y * L ^ (-(D / 2))) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (-(D / 2))) 2, ← Real.rpow_mul hL0.le]
      rw [show -(D / 2) * (↑(2 : ℕ) : ℝ) = -D by push_cast; ring, Real.rpow_neg hL0.le]
      field_simp [(Real.rpow_pos_of_pos hL0 D).ne']
    rw [he, Real.sqrt_sq (by positivity : 0 ≤ Y * L ^ (-(D / 2)))]
    have h1 : L ^ C * L ^ (-(D / 2)) * L = L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      conv_lhs => congr; rfl; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      dsimp [D]
      ring
    rw [← h1]
    ring
  have hMainScale : R ^ 2 * (2 * Y) * (2 * w * E3) * (Y * L) = 4 * K3 * Y ^ 2 * L ^ (-A) := by
    dsimp [R, w, E3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    have h1 : L ^ (C * (↑(2 : ℕ) : ℝ)) * L ^ D * L ^ (-F) * L = L ^ (-A) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      conv_lhs => congr; rfl; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      dsimp [D, F]
      ring
    rw [← h1]
    field_simp
    ring
  have hCRTScale : (2 * Y * R) * (R ^ 2 * (max K 0 * Y * L ^ (-(A + 3 * C)))) =
      2 * max K 0 * Y ^ 2 * L ^ (-A) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    have h1 : L ^ C * L ^ (C * (↑(2 : ℕ) : ℝ)) * L ^ (-(A + 3 * C)) = L ^ (-A) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [← h1]
    ring
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀, J]; positivity [Kc_pos (1 / 4)]
  have hE3p : 0 ≤ E3 := by dsimp [E3]; positivity
  change (∑ q ∈ Icc 1 N, ∑ k ∈ H q, I q k) ≤ ((4 * K3 + 1) * K₀ + 2 * max K 0) * Y ^ 2 * L ^ (-A)
  calc
    _ ≤ ∑ q ∈ Icc 1 N, (R ^ 2 * (2 * Y * (2 * w * M q * E3)) + R * (M q * Real.sqrt (Y / w)) +
        2 * Y * R * (∑ r ∈ Icc 1 Rn, E (Nat.lcm q r))) := sum_le_sum ht
    _ = R ^ 2 * (2 * Y) * (2 * w * E3) * ∑ q ∈ Icc 1 N, M q +
        (R * Real.sqrt (Y / w)) * (∑ q ∈ Icc 1 N, M q) +
          (2 * Y * R) * ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 Rn, E (Nat.lcm q r) := by
      simp only [sum_add_distrib, mul_sum]
      congr 1
      · congr 1
        · exact sum_congr rfl fun _ _ => by ring
        · exact sum_congr rfl fun _ _ => by ring
    _ ≤ R ^ 2 * (2 * Y) * (2 * w * E3) * (K₀ * Y * L) +
        (R * Real.sqrt (Y / w)) * (K₀ * Y * L) +
          (2 * Y * R) * (R ^ 2 * (max K 0 * Y * L ^ (-(A + 3 * C)))) := by gcongr
    _ = _ := by
      rw [show R ^ 2 * (2 * Y) * (2 * w * E3) * (K₀ * Y * L) =
        K₀ * (R ^ 2 * (2 * Y) * (2 * w * E3) * (Y * L)) by ring]
      rw [show R * Real.sqrt (Y / w) * (K₀ * Y * L) = K₀ * (R * Real.sqrt (Y / w) * (Y * L)) by ring]
      rw [hMainScale, hScale, hCRTScale]
      ring


open scoped ArithmeticFunction.vonMangoldt

/-- LEAF. Halupczok page 339 and Kawada page 46 Lemma 1. Class EASY.
Replacing the von Mangoldt polynomial by its prime part costs at most the
Chebyshev prime power error at the upper endpoint. -/
theorem leaf_p3_prime_power_error (X1 X2 Y x : ℝ) (hX2 : X2 ≤ 2 * X1 - Y) :
    let N := 2 * X1 + 2 * Y - X2
    ‖Decomp398a.firstPoly N (3 * Y) x - P3 X1 X2 Y x‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  dsimp only
  let N := 2 * X1 + 2 * Y - X2
  let W := kRange (N - 3 * Y) (3 * Y)
  have hp (t : ℝ) : eA t = Decomp398a.phase t := by
    unfold eA Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
    push_cast
    ring_nf
  have hset : W.filter Nat.Prime = (range (⌊N⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
      2 * X1 - X2 - Y < p ∧ (p : ℝ) ≤ N) := by
    ext n
    simp only [W, mem_filter, Fourier398.window_mem, mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpr⟩
      have hhi' : (n : ℝ) ≤ N := by linarith
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hhi'), hpr, by dsimp [N] at hlo; linarith, hhi'⟩
    · rintro ⟨_, hpr, hlo, hhi⟩
      exact ⟨⟨by dsimp [N]; linarith, by linarith⟩, hpr⟩
  have hp3 : P3 X1 X2 Y x = ∑ p ∈ W.filter Nat.Prime, (Λ p : ℂ) * Decomp398a.phase ((p : ℝ) * x) := by
    unfold P3
    rw [hset]
    apply sum_congr rfl
    intro p hp'
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp').2.1, hp]
  change ‖Decomp398a.firstPoly N (3 * Y) x - P3 X1 X2 Y x‖ ≤ _
  rw [hp3]
  unfold Decomp398a.firstPoly
  change ‖(∑ p ∈ W, (Λ p : ℂ) * Decomp398a.phase ((p : ℝ) * x)) -
    ∑ p ∈ W.filter Nat.Prime, (Λ p : ℂ) * Decomp398a.phase ((p : ℝ) * x)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not W Nat.Prime, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hsub : W.filter (fun n => ¬ n.Prime) ⊆ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime) := by
    intro n hn
    obtain ⟨hw, hnpr⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hw
    have hlo' : (0 : ℝ) < n := by dsimp [N] at hlo; linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hlo', Nat.le_floor (by linarith)⟩, hnpr⟩
  calc
    _ = ∑ n ∈ W.filter (fun n => ¬ n.Prime), Λ n := by
      simp only [norm_mul, Split398aMinor.norm_phase, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_one]
    _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm

/-- LEAF. Kawada page 46 Lemma 1 and Halupczok page 339. Class MEDIUM.
The short interval Siegel Walfisz estimate implies the adapted major arc
prime polynomial approximation with any fixed logarithmic saving. -/
theorem leaf_kawada_major_prime_approximation (hsw : Split398aMajor.ShortSW) :
    ∀ F C A ε c1 : ℝ, 0 < F → 0 < ε → 0 < c1 → ∃ K Y₀ : ℝ, 0 ≤ K ∧
      ∀ X1 X2 Y : ℝ, Y₀ ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y → Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      ∀ r ∈ Icc 1 ⌊Real.log Y ^ C⌋₊, ∀ c ∈ Split398aMajor.redRes r,
      ∀ x ∈ Set.Ioo (-(Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2))) (Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)),
      ‖P3 X1 X2 Y ((c : ℝ) / r + x) - ((μ r : ℂ) / (r.totient : ℂ)) *
        (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x))‖ ≤ K * Y * Real.log Y ^ (-F) := by
  intro F C A ε c1 hF hε hc1
  let A₀ := 1 + |A| + |C|
  let B := Split398aMajor.bigB (1 / 24) A₀
  let D := 2 * A + 2 * C + 2
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hB : 0 < B := by dsimp [B, Split398aMajor.bigB]; positivity
  have hB1 : C ≤ B := by
    dsimp [B, A₀, Split398aMajor.bigB]
    linarith [le_abs_self C, abs_nonneg A, abs_nonneg C]
  have hB2 : D + C + 1 ≤ 2 * B := by
    dsimp [B, A₀, D, Split398aMajor.bigB]
    linarith [le_abs_self A, le_abs_self C, abs_nonneg A, abs_nonneg C]
  obtain ⟨K₁, N₁, hK₁⟩ := CharacterWindow831.a7_first_remainder hsw (1 / 24) A₀
    (2 * B + F) (by norm_num) hA₀ (by positivity)
  obtain ⟨K₂, hK₂⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨Y₃, hY₃⟩ := eventually_atTop.mp
    (Split398aMajor.log_rpow_le_eventually F (show (0 : ℝ) < 1 / 6 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  let G := (3 : ℝ) ^ (5 / 8 : ℝ) / c1
  let Y₀ := max (max N₁ Y₃) (max (Real.exp 3) (G ^ (24 : ℕ)))
  refine ⟨3 * max K₁ 0 + 2 * |K₂| / c1, Y₀, by positivity, ?_⟩
  intro X1 X2 Y hY hlen hYX1 hYX2 hX2 r hr c hc x hx
  have hY₀ := (le_max_right (max N₁ Y₃) (max (Real.exp 3) (G ^ (24 : ℕ)))).trans hY
  have hYe := (le_max_left (Real.exp 3) (G ^ (24 : ℕ))).trans hY₀
  have hYp := (Real.exp_pos (3 : ℝ)).trans_le hYe
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hX11 : 1 ≤ X1 := hY1.trans hYX1
  have hX1p : 0 < X1 := hYp.trans_le hYX1
  let N := 2 * X1 + 2 * Y - X2
  let L := Real.log Y
  have hL : 3 ≤ L := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hL0 : 0 < L := by linarith
  have hNY : 3 * Y ≤ N := by dsimp [N]; linarith
  have hNX : N ≤ 3 * X1 := by dsimp [N]; linarith
  have hNp : 0 < N := by linarith
  have hYN : Y ≤ N := by linarith
  have hLN : L ≤ Real.log N := Real.log_le_log hYp hYN
  have hLp : 0 < Real.log N := hL0.trans_le hLN
  have hLen : N ^ (7 / 12 + (1 / 24 : ℝ)) ≤ 3 * Y := by
    have hG : 0 ≤ G := by dsimp [G]; positivity
    have hGx : G ^ (24 : ℝ) ≤ X1 := by
      rw [show (24 : ℝ) = (↑(24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact ((le_max_right _ _).trans hY₀).trans hYX1
    have hGap : G ≤ X1 ^ (1 / 24 : ℝ) := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hG _) hGx (by norm_num : (0 : ℝ) ≤ 1 / 24)
      rwa [← Real.rpow_mul hG, show (24 : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one] at hh
    have hGap' : (3 : ℝ) ^ (5 / 8 : ℝ) ≤ c1 * X1 ^ (1 / 24 : ℝ) := by
      simpa only [mul_comm c1] using (div_le_iff₀ hc1).mp hGap
    calc
      _ = N ^ (5 / 8 : ℝ) := by norm_num
      _ ≤ (3 * X1) ^ (5 / 8 : ℝ) := Real.rpow_le_rpow hNp.le hNX (by norm_num)
      _ = (3 : ℝ) ^ (5 / 8 : ℝ) * X1 ^ (5 / 8 : ℝ) := by rw [Real.mul_rpow (by norm_num) hX1p.le]
      _ ≤ (c1 * X1 ^ (1 / 24 : ℝ)) * X1 ^ (5 / 8 : ℝ) := by gcongr
      _ = c1 * X1 ^ (2 / 3 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hX1p, show (1 / 24 : ℝ) + 5 / 8 = 2 / 3 by norm_num]
      _ ≤ c1 * X1 ^ (2 / 3 + ε) := by gcongr; linarith
      _ ≤ Y := hlen
      _ ≤ _ := by linarith
  have hr0 := (mem_Icc.mp hr).1
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrL : (r : ℝ) ≤ L ^ C := (Nat.le_floor_iff (Real.rpow_nonneg hL0.le _)).mp (mem_Icc.mp hr).2
  have hrQ : r ∈ Split398aMajor.majorQ N (1 / 24) A₀ := by
    refine mem_Icc.mpr ⟨hr0, Nat.le_floor ?_⟩
    exact hrL.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hB1).trans
      (Real.rpow_le_rpow hL0.le hLN hB.le))
  have hη : x ∈ Split398aMajor.xiArc N (3 * Y) (1 / 24) A₀ r := by
    have hh : |x| < Y⁻¹ * L ^ D := abs_lt.mpr hx
    have h3 : |x| * ((r : ℝ) * (3 * Y)) < (Real.log N) ^ (2 * B) := by
      calc
        _ < (Y⁻¹ * L ^ D) * (r * (3 * Y)) := mul_lt_mul_of_pos_right hh (by positivity)
        _ = 3 * ((r : ℝ) * L ^ D) := by field_simp
        _ ≤ L * (L ^ C * L ^ D) := by gcongr
        _ = L ^ (1 : ℝ) * (L ^ C * L ^ D) := by rw [Real.rpow_one]
        _ = L ^ (D + C + 1) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
          congr 1
          ring
        _ ≤ L ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le (by linarith) hB2
        _ ≤ _ := Real.rpow_le_rpow hL0.le hLN (by positivity)
    exact abs_lt.mp ((lt_div_iff₀ (by positivity : 0 < (r : ℝ) * (3 * Y))).mpr h3)
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (hY.trans hYN))
  have hb := hK₁ N (3 * Y) r c x hN1 hLen hNY hrQ hc hη
  change ‖Split398aMajor.firstR N (3 * Y) r c x‖ ≤ K₁ * (3 * Y) * (Real.log N) ^ (2 * B - (2 * B + F)) at hb
  rw [show 2 * B - (2 * B + F) = -F by ring] at hb
  have hb' : ‖Split398aMajor.firstR N (3 * Y) r c x‖ ≤ 3 * max K₁ 0 * Y * L ^ (-F) := by
    calc
      _ ≤ K₁ * (3 * Y) * (Real.log N) ^ (-F) := hb
      _ ≤ max K₁ 0 * (3 * Y) * (Real.log N) ^ (-F) := by gcongr; exact le_max_left _ _
      _ ≤ max K₁ 0 * (3 * Y) * L ^ (-F) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL0 hLN (neg_nonpos.mpr hF.le)) (by positivity)
      _ = _ := by ring
  have hsmall : Real.sqrt N ≤ (2 / c1) * Y * L ^ (-F) := by
    have hpow : L ^ F ≤ X1 ^ (1 / 6 : ℝ) := by
      have hlogX := Real.log_le_log hYp hYX1
      have hxx := hY₃ X1 ((le_max_right _ _).trans ((le_max_left _ _).trans (hY.trans hYX1)))
      simpa only [one_mul] using (Real.rpow_le_rpow hL0.le hlogX hF.le).trans hxx
    have hLpos : 0 < L ^ F := Real.rpow_pos_of_pos hL0 _
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ hLpos]
    have hroot : Real.sqrt N ≤ 2 * Real.sqrt X1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hX1p.le]
      nlinarith
    calc
      _ ≤ 2 * Real.sqrt X1 * X1 ^ (1 / 6 : ℝ) := by gcongr
      _ = 2 * X1 ^ (2 / 3 : ℝ) := by rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hX1p, show (1 / 2 : ℝ) + 1 / 6 = 2 / 3 by norm_num]
      _ ≤ _ := by
        have hpow := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX11 (by linarith)) hc1.le).trans hlen
        rw [show (2 / c1) * Y = (2 * Y) / c1 by ring, le_div_iff₀ hc1]
        nlinarith
  have hpp : ‖Decomp398a.firstPoly N (3 * Y) ((c : ℝ) / r + x) - P3 X1 X2 Y ((c : ℝ) / r + x)‖ ≤
      (2 * |K₂| / c1) * Y * L ^ (-F) :=
    (leaf_p3_prime_power_error X1 X2 Y _ hX2).trans ((hK₂ N).trans
      (((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))).trans_eq (by ring)))
  have hT : Split398aMajor.firstT N (3 * Y) x = ∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x) := by
    unfold Split398aMajor.firstT
    rw [show N - 3 * Y = 2 * X1 - X2 - Y by dsimp [N]; ring]
    apply sum_congr rfl
    intro j _
    unfold eA Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
    push_cast
    ring_nf
  have hf : P3 X1 X2 Y ((c : ℝ) / r + x) - (μ r : ℂ) / (r.totient : ℂ) *
        (∑ j ∈ kRange (2 * X1 - X2 - Y) (3 * Y), eA ((j : ℝ) * x)) =
      Split398aMajor.firstR N (3 * Y) r c x -
        (Decomp398a.firstPoly N (3 * Y) ((c : ℝ) / r + x) - P3 X1 X2 Y ((c : ℝ) / r + x)) := by
    rw [Split398aMajor.firstR, hT]
    ring
  rw [hf]
  exact (norm_sub_le _ _).trans ((add_le_add hb' hpp).trans_eq (by dsimp [L]; ring))

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14 and Halupczok page 339. Class EASY.
The short interval Siegel Walfisz input and Halupczok Theorem 3 imply the
exact truncated major arc estimate. -/
theorem leaf_major_truncated_of_short_sw_bv (hsw : Split398aMajor.ShortSW) (hBV : Theorem3) :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_major_truncated :=
  leaf_major_truncated_of_distribution hBV (leaf_kawada_major_prime_approximation hsw)

/-- LEAF. Kawada pages 48 to 50 displays 3.7 to 3.14, adapted by Halupczok page 339. Class EASY.
The minor arc input and the two short interval distribution estimates imply the exact
major arc estimate. -/
theorem leaf_major_arcs_of_short_sw_bv (hminor : type_of% @Decomp598Theorem6LeavesKawada.leaf_minor_arcs)
    (hsw : Split398aMajor.ShortSW) (hBV : Theorem3) :
    type_of% @Decomp598Theorem6LeavesKawada.leaf_major_arcs :=
  leaf_major_arcs_of_minor_and_truncated hminor (leaf_major_truncated_of_short_sw_bv hsw hBV)

/-- LEAF. Halupczok pages 338 to 339 display 2.4 and Kawada page 47 display 3.4.
Class EASY. The adapted first moment follows from the short interval prime supremum,
Siegel Walfisz and progression distribution inputs. -/
theorem leaf_kawada_display24_of_short_inputs
    (hP : ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C →
      ∀ c1 : ℝ, 0 < c1 → ∃ K Y0 : ℝ, 0 ≤ K ∧
      ∀ X1 X2 Y : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y → Y ≤ X1 → Y ≤ X2 →
        X2 ≤ 2 * X1 - Y → ∀ x ∈ unitDom X1 \ kMajor A C Y,
          ‖P3 X1 X2 Y x‖ ≤ K * Y * Real.log Y ^ (-(2 * A + 6)))
    (hsw : Split398aMajor.ShortSW) (hBV : Theorem3) :
    type_of% @Decomp598Theorem6LeavesKawada.kawada_thm22_display24_of_leaves := by
  have hminor := leaf_minor_arcs_of_prime_sup hP
  have hmajor := leaf_major_arcs_of_short_sw_bv hminor hsw hBV
  intro A ε hA hε
  obtain ⟨Cm, hm⟩ := hminor A ε hA hε
  obtain ⟨CM, hM⟩ := hmajor A ε hA hε
  obtain ⟨Bm, hBm, hm⟩ := hm (max Cm CM) (le_max_left _ _)
  obtain ⟨BM, hBM, hM⟩ := hM (max Cm CM) (le_max_right _ _)
  refine ⟨max Bm BM, lt_max_of_lt_left hBm, ?_⟩
  intro c1 c3 hc1 hc3 a2
  obtain ⟨Km, Ym, hm⟩ := hm c1 c3 hc1 hc3 a2
  obtain ⟨KM, YM, hM⟩ := hM c1 c3 hc1 hc3 a2
  refine ⟨KM + Km, max (max Ym YM) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 h1 h2 h3 h4 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos h3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQm : Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bm) := by
    refine hQ2.trans (mul_le_mul_of_nonneg_left ?_ hbase)
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (le_max_left _ _))
  have hQM : Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-BM) := by
    refine hQ2.trans (mul_le_mul_of_nonneg_left ?_ hbase)
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (le_max_right _ _))
  have bm := hm X1 X2 Y Q2 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 hQm
  have bM := hM X1 X2 Y Q2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 hQM
  have hpt : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊, ∀ k ∈ kRange X1 Y,
      |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y| ≤
        ‖(∫ α in unitDom X1 ∩ kMajor A (max Cm CM) Y, circF X1 X2 Y q2 a2 (2 * k) α) -
          (Sqa (2 * k) q2 a2 * Y : ℝ)‖ +
        ‖∫ α in unitDom X1 \ kMajor A (max Cm CM) Y, circF X1 X2 Y q2 a2 (2 * k) α‖ := by
    intro q2 _ k hk
    have hid := leaf_circle_identity X1 X2 Y q2 a2 k hYpos h4 hk
    rw [← circ_split X1 X2 Y q2 a2 (2 * k) (kMajor A (max Cm CM) Y)
      (majorArcs_measurable _ _)] at hid
    have hn : |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y| =
        ‖((binSumAP X2 Y q2 a2 (2 * k) : ℝ) : ℂ) - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, hid]
    rw [add_sub_right_comm]
    exact norm_add_le _ _
  calc
    _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ kRange X1 Y,
        (‖(∫ α in unitDom X1 ∩ kMajor A (max Cm CM) Y, circF X1 X2 Y q2 a2 (2 * k) α) -
          (Sqa (2 * k) q2 a2 * Y : ℝ)‖ +
        ‖∫ α in unitDom X1 \ kMajor A (max Cm CM) Y, circF X1 X2 Y q2 a2 (2 * k) α‖) :=
      sum_le_sum fun q2 hq => sum_le_sum fun k hk => hpt q2 hq k hk
    _ = _ + _ := by simp_rw [sum_add_distrib]
    _ ≤ KM * Y ^ 2 * Real.log Y ^ (-A) + Km * Y ^ 2 * Real.log Y ^ (-A) := add_le_add bM bm
    _ = _ := by ring

end LeanLab.Halupczok2012.Kawada831
