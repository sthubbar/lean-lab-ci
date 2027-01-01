/-
Split of the corrected energy estimate into its Fourier setup, two elementary
Cauchy-Schwarz estimates and an eventual parameter threshold.

The target statement is a sealed theorem in the source file. Its four helper
definitions are private there, so in this new file the same definitions are
written out with local let bindings in the theorem types. No new declaration is
introduced.
-/
import LeanLab.BHP1997.GrhRoute1227

namespace LeanLab.BHP1997.GrhRoute1227

open ArithmeticFunction Classical Filter Finset MeasureTheory
open LeanLab.ExceptionalSet.BG2026
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

set_option maxHeartbeats 1000000
/-- LEAF: Fourier setup. From the smoothed Fourier mean-square hypothesis and
the Fejer localization hypothesis, obtain a correction sequence F and a
periodic integrable function f whose real Fourier coefficients equal the
corrected errors on the even window, with the pointwise correction bound and
the squared integral bound. -/
theorem leaf_corrected_energy_fourier_setup :
    let phase : ℝ → ℂ := fun t : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    let principal : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ :=
      fun {q : ℕ} (χ : DirichletCharacter ℂ q) => if χ = 1 then 1 else 0
    let smoothedFourierError : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → ℝ → ℂ :=
      fun {q : ℕ} (χ : DirichletCharacter ℂ q) (X η : ℝ) =>
        (∑' n : ℕ, (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
          (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) -
            principal χ / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))
    let evenWindow : ℝ → ℝ → Finset ℕ := fun X H =>
      (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter Even
    let correctedError : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun X F m =>
      Real.exp (-(m : ℝ) / X) * (r2 m - (m : ℝ) * Thm2.sing (m / 2)) + F m
    (hFourier : ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q)) →
    (hFejer : ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖)) →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ, ∃ f : ℝ → ℂ,
        Function.Periodic f 1 ∧ IntegrableOn f (Set.Icc 0 1) ∧
        IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc 0 1) ∧
        (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ≤ C * X ^ 2 * Real.log X ^ 3 ∧
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∀ m ∈ evenWindow X (X ^ δ),
          correctedError X F m =
            (∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)).re) := by
  sorry

private lemma periodic_interval_le_period_z9w4x {g : ℝ → ℝ}
    (hper : Function.Periodic g 1)
    (h0 : ∀ t : ℝ, 0 ≤ g t)
    (hint : IntervalIntegrable g volume (0 : ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    (∫ t in a..b, g t) ≤ ∫ t in (0 : ℝ)..1, g t := by
  have hintall : ∀ t₁ t₂ : ℝ, IntervalIntegrable g volume t₁ t₂ :=
    fun t₁ t₂ => hper.intervalIntegrable₀ (by norm_num : (1 : ℝ) ≠ 0) hint t₁ t₂
  let k : ℤ := Int.floor a
  have hk_le : (k : ℝ) ≤ a := Int.floor_le a
  have hk_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  set a' : ℝ := a - (k : ℝ) with ha'def
  set b' : ℝ := b - (k : ℝ) with hb'def
  have ha'0 : 0 ≤ a' := by rw [ha'def]; linarith
  have ha'1 : a' < 1 := by rw [ha'def]; linarith
  have hb'a' : a' ≤ b' := by rw [ha'def, hb'def]; linarith
  have hb'a'len : b' - a' = b - a := by rw [ha'def, hb'def]; ring
  have hshift : (∫ t in a..b, g t) = ∫ t in a'..b', g t := by
    rw [ha'def, hb'def]
    have hper_sub : ∀ x : ℝ, g (x - (k : ℝ)) = g x := fun x => by
      have h := hper.sub_int_mul_eq (x := x) k
      simpa using h
    calc
      (∫ t in a..b, g t) = ∫ t in a..b, g (t - (k : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x _
        exact (hper_sub x).symm
      _ = ∫ t in a - (k : ℝ)..b - (k : ℝ), g t := by
        simpa using (intervalIntegral.integral_comp_add_right
          (f := g) (a := a) (b := b) (-(k : ℝ)))
  rw [hshift]
  by_cases hcase : b' ≤ 1
  · exact intervalIntegral.integral_mono_interval ha'0 hb'a' hcase
      (Filter.Eventually.of_forall (fun x => h0 x)) (hintall 0 1)
  · have hb'1 : 1 ≤ b' := le_of_lt (lt_of_not_ge hcase)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hintall a' 1) (hintall 1 b')
    have hright_eq : (∫ t in (1 : ℝ)..b', g t) =
        ∫ t in (0 : ℝ)..(b' - 1), g t := by
      have h := intervalIntegral.integral_comp_add_right
        (f := g) (a := (0 : ℝ)) (b := b' - 1) (d := (1 : ℝ))
      have h' : (∫ x in (0 : ℝ)..(b' - 1), g (x + 1)) =
          ∫ x in (0 : ℝ)..(b' - 1), g x := by
        apply intervalIntegral.integral_congr
        intro x _
        exact hper x
      have h2 : (∫ x in (0 : ℝ)..(b' - 1), g (x + 1)) =
          ∫ x in (1 : ℝ)..b', g x := by
        simpa [add_sub_cancel] using h
      exact h2.symm.trans h'
    have hb'minus0 : 0 ≤ b' - 1 := by linarith
    have hb'minus_le : b' - 1 ≤ a' := by linarith [hb'a'len, hlen]
    have hright : (∫ t in (1 : ℝ)..b', g t) ≤ ∫ t in (0 : ℝ)..a', g t := by
      rw [hright_eq]
      exact intervalIntegral.integral_mono_interval (le_refl (0 : ℝ))
        hb'minus0 hb'minus_le
        (Filter.Eventually.of_forall (fun x => h0 x)) (hintall 0 a')
    have hsum01 : (∫ t in (0 : ℝ)..a', g t) + ∫ t in a'..1, g t =
        ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hintall 0 a') (hintall a' 1)
    calc
      (∫ t in a'..b', g t) = (∫ t in a'..1, g t) + ∫ t in (1 : ℝ)..b', g t :=
        hsplit.symm
      _ ≤ (∫ t in a'..1, g t) + ∫ t in (0 : ℝ)..a', g t :=
        add_le_add (le_refl _) hright
      _ = (∫ t in (0 : ℝ)..a', g t) + ∫ t in a'..1, g t := by ring
      _ = ∫ t in (0 : ℝ)..1, g t := hsum01

private lemma interval_integral_norm_le_sqrt_len_sq_z9w4x
    (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (h1 : IntegrableOn (fun t : ℝ => ‖f t‖) (Set.Icc a b))
    (h2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc a b)) :
    (∫ t in a..b, ‖f t‖) ≤
      Real.sqrt ((b - a) * ∫ t in a..b, ‖f t‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hsub : Set.Ioc a b ⊆ Set.Icc a b := Set.Ioc_subset_Icc_self
  have h1' : Integrable (fun t : ℝ => ‖f t‖) μ := h1.mono_set hsub
  have h2' : Integrable (fun t : ℝ => ‖f t‖ ^ 2) μ := h2.mono_set hsub
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    simp [μ]
  have hIcc : (∫ t in a..b, ‖f t‖) = ∫ t, ‖f t‖ ∂μ := by
    simpa [μ] using intervalIntegral.integral_of_le (μ := volume)
      (f := fun t : ℝ => ‖f t‖) hab
  have hsq : (∫ t, ‖f t‖ ^ 2 ∂μ) =
      ∫ t in a..b, ‖f t‖ ^ 2 := by
    simpa [μ] using (intervalIntegral.integral_of_le (μ := volume)
      (f := fun t : ℝ => ‖f t‖ ^ 2) hab).symm
  have hmem1 : MemLp (fun t : ℝ => ‖f t‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by
      simpa using (ENNReal.ofReal_natCast 2)
    rw [htwo]
    rw [memLp_two_iff_integrable_sq]
    · simpa using h2'
    · exact h1'.aestronglyMeasurable
  have hmemg : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ :=
    memLp_const (1 : ℝ)
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun t : ℝ => ‖f t‖) (g := fun _ : ℝ => (1 : ℝ))
    (p := 2) (q := 2) hpq
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (Filter.Eventually.of_forall (fun _ => zero_le_one))
    hmem1 hmemg
  have hone : (∫ t, (1 : ℝ) ^ (2 : ℝ) ∂μ) = (b - a) := by
    simp [μ, sub_nonneg.mpr hab]
  have hpowf : (∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ) =
      ∫ t, ‖f t‖ ^ 2 ∂μ := by
    congr 1
    funext t
    exact Real.rpow_natCast (‖f t‖) 2
  have hbase : (∫ t, ‖f t‖ ∂μ) ≤
      (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ) := by
    calc
      (∫ t, ‖f t‖ ∂μ) = ∫ t, ‖f t‖ * (1 : ℝ) ∂μ := by simp
      _ ≤ (∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫ t, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hcs
      _ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ) := by
        rw [hone, hpowf]
  have hsq_nonneg : (0 : ℝ) ≤ ∫ t, ‖f t‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hlen_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  calc
    (∫ t in a..b, ‖f t‖) = ∫ t, ‖f t‖ ∂μ := hIcc
    _ ≤ (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (b - a) ^ (1 / 2 : ℝ) := hbase
    _ = Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂μ) * Real.sqrt (b - a) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    _ = Real.sqrt (b - a) * Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂μ) := by ring
    _ = Real.sqrt ((b - a) * ∫ t, ‖f t‖ ^ 2 ∂μ) :=
      (Real.sqrt_mul hlen_nonneg _).symm
    _ = Real.sqrt ((b - a) * ∫ t in a..b, ‖f t‖ ^ 2) := by rw [hsq]

/-- LEAF: Local mass bound. For a periodic function with squared integral at
most I, every interval of length 2 over H has L1 mass at most the square root
of 2 over H times the square root of I. -/
theorem leaf_periodic_local_mass_le (f : ℝ → ℂ) (H I : ℝ)
    (hH : 2 ≤ H) (hI : 0 ≤ I)
    (hper : Function.Periodic f 1)
    (h1 : IntegrableOn f (Set.Icc 0 1))
    (h2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hL2 : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ≤ I) :
    ∀ β : ℝ,
      (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤
        Real.sqrt (2 / H) * Real.sqrt I := by
  intro β
  have hHpos : 0 < H := by linarith
  have hper_norm : Function.Periodic (fun t : ℝ => ‖f t‖) 1 := by
    intro x
    simp [hper x]
  have hper_sq : Function.Periodic (fun t : ℝ => ‖f t‖ ^ 2) 1 := by
    intro x
    simp [hper x]
  have hint1 : IntervalIntegrable (fun t : ℝ => ‖f t‖) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact h1.norm
  have hint2 : IntervalIntegrable (fun t : ℝ => ‖f t‖ ^ 2) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact h2
  set a : ℝ := β - 1 / H with hadef
  set b : ℝ := β + 1 / H with hbdef
  have hinv_nonneg : 0 ≤ 1 / H := by positivity
  have hab : a ≤ b := by
    rw [hadef, hbdef]; linarith
  have hlen : b - a ≤ 1 := by
    rw [hadef, hbdef]
    have heq : (β + 1 / H) - (β - 1 / H) = 2 / H := by
      field_simp
      ring
    rw [heq]
    rw [div_le_one hHpos]
    linarith
  have hloc2 : (∫ t in a..b, ‖f t‖ ^ 2) ≤ I := by
    have hle := periodic_interval_le_period_z9w4x hper_sq (fun t => sq_nonneg (‖f t‖))
      hint2 hab hlen
    exact hle.trans hL2
  have hint1_ab : IntervalIntegrable (fun t : ℝ => ‖f t‖) volume a b :=
    hper_norm.intervalIntegrable₀ (by norm_num : (1 : ℝ) ≠ 0) hint1 a b
  have hint2_ab : IntervalIntegrable (fun t : ℝ => ‖f t‖ ^ 2) volume a b :=
    hper_sq.intervalIntegrable₀ (by norm_num : (1 : ℝ) ≠ 0) hint2 a b
  have hint1_Icc : IntegrableOn (fun t : ℝ => ‖f t‖) (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint1_ab
  have hint2_Icc : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint2_ab
  have hcs := interval_integral_norm_le_sqrt_len_sq_z9w4x f hab hint1_Icc hint2_Icc
  have hlen_eq : b - a = 2 / H := by
    rw [hadef, hbdef]
    field_simp
    ring
  have hloc2_nonneg : 0 ≤ ∫ t in a..b, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (‖f t‖))
  calc
    (∫ t in a..b, ‖f t‖)
        ≤ Real.sqrt ((b - a) * ∫ t in a..b, ‖f t‖ ^ 2) := hcs
    _ = Real.sqrt ((2 / H) * ∫ t in a..b, ‖f t‖ ^ 2) := by rw [hlen_eq]
    _ ≤ Real.sqrt ((2 / H) * I) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hloc2 (by positivity)
    _ = Real.sqrt (2 / H) * Real.sqrt I :=
      Real.sqrt_mul (by positivity) I

/-- LEAF: L1 to L2 comparison on the unit interval. For an integrable function
whose squared norm is integrable with integral at most I, the L1 norm is at
most the square root of I. -/
theorem leaf_integral_le_sqrt_sq (f : ℝ → ℂ) (I : ℝ)
    (hI : 0 ≤ I)
    (h1 : IntegrableOn f (Set.Icc 0 1))
    (h2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hL2 : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ≤ I) :
    (∫ t in (0 : ℝ)..1, ‖f t‖) ≤ Real.sqrt I := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
  have h1' : Integrable f μ := h1.mono_set hsub
  have h2' : Integrable (fun t : ℝ => ‖f t‖ ^ 2) μ := h2.mono_set hsub
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show (Set.univ : Set ℝ) = Set.univ from rfl, Measure.restrict_apply_univ]
    simp [μ]
  have hIcc : (∫ t in (0 : ℝ)..1, ‖f t‖) = ∫ t, ‖f t‖ ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hsq : (∫ t, ‖f t‖ ^ 2 ∂μ) =
      ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hmemf : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by
      simpa using (ENNReal.ofReal_natCast 2)
    rw [htwo]
    exact (memLp_two_iff_integrable_sq_norm h1'.aestronglyMeasurable).mpr h2'
  have hmemg : MemLp (fun _ : ℝ => (1 : ℂ)) (ENNReal.ofReal (2 : ℝ)) μ :=
    memLp_const (1 : ℂ)
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (f := f) (g := fun _ : ℝ => (1 : ℂ))
    (p := 2) (q := 2) hpq hmemf hmemg
  have hone : (∫ t, ‖(1 : ℂ)‖ ^ 2 ∂μ) = (1 : ℝ) := by
    simp [μ]
  have hpowf : (∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ) =
      ∫ t, ‖f t‖ ^ 2 ∂μ := by
    congr 1
    funext t
    exact Real.rpow_natCast (‖f t‖) 2
  have hpow1 : (∫ t, ‖(1 : ℂ)‖ ^ (2 : ℝ) ∂μ) =
      ∫ t, ‖(1 : ℂ)‖ ^ 2 ∂μ := by
    congr 1
    funext t
    exact Real.rpow_natCast (‖(1 : ℂ)‖) 2
  have hsq_le : (∫ t, ‖f t‖ ^ 2 ∂μ) ≤ I := by
    rw [hsq]
    exact hL2
  have hbase : (∫ t, ‖f t‖ ∂μ) ≤ (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    calc
      (∫ t, ‖f t‖ ∂μ) = ∫ t, ‖f t‖ * ‖(1 : ℂ)‖ ∂μ := by
        simp
      _ ≤ (∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫ t, ‖(1 : ℂ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hcs
      _ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [hpowf, hpow1, hone, Real.one_rpow, mul_one]
  have hnonneg : (0 : ℝ) ≤ ∫ t, ‖f t‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  calc
    (∫ t in (0 : ℝ)..1, ‖f t‖) = ∫ t, ‖f t‖ ∂μ := hIcc
    _ ≤ (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hbase
    _ ≤ I ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hnonneg hsq_le (by norm_num)
    _ = Real.sqrt I := (Real.sqrt_eq_rpow I).symm

/-- LEAF: Eventual window thresholds. For a fixed positive exponent delta, for
all sufficiently large real X, X is at least 2, X to the delta is at least 2,
and log X is at least 1. -/
theorem leaf_eventual_window_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 ≤ X ^ δ ∧ 1 ≤ Real.log X := by
  have hlog : Tendsto (fun X : ℝ => Real.log X) atTop atTop := Real.tendsto_log_atTop
  have hev1 : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X := hlog.eventually (eventually_ge_atTop 1)
  have hevX : ∀ᶠ X : ℝ in atTop, 2 ≤ X := eventually_ge_atTop 2
  have hthr : ∀ᶠ X : ℝ in atTop,
      Real.log 2 / δ ≤ Real.log X :=
    hlog.eventually (eventually_ge_atTop (Real.log 2 / δ))
  filter_upwards [hev1, hevX, hthr] with X h1 h2 h3
  refine ⟨h2, ?_, h1⟩
  have hXpos : 0 < X := by linarith
  rw [Real.rpow_def_of_pos hXpos]
  have hmul : Real.log 2 ≤ Real.log X * δ := (div_le_iff₀ hδ).mp h3
  calc
    (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (Real.log X * δ) := Real.exp_le_exp.mpr hmul

/-- Assembly of the Fourier setup, the local mass bound, the L1 bound and the
Fejer localization estimate. CONDITIONAL on the four LEAF theorems of this file. -/
theorem leaf_corrected_energy_split :
    let phase : ℝ → ℂ := fun t : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    let principal : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ :=
      fun {q : ℕ} (χ : DirichletCharacter ℂ q) => if χ = 1 then 1 else 0
    let smoothedFourierError : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → ℝ → ℂ :=
      fun {q : ℕ} (χ : DirichletCharacter ℂ q) (X η : ℝ) =>
        (∑' n : ℕ, (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
          (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) -
            principal χ / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))
    let evenWindow : ℝ → ℝ → Finset ℕ := fun X H =>
      (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter Even
    let correctedError : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun X F m =>
      Real.exp (-(m : ℝ) / X) * (r2 m - (m : ℝ) * Thm2.sing (m / 2)) + F m
    (hFourier : ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q)) →
    (hFejer : ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖)) →
    ∀ {δ : ℝ}, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3 := by
  intro phase principal smoothedFourierError evenWindow correctedError hFourier hFejer δ hδ hδ1
  obtain ⟨C0, hC0pos, hsetup⟩ :=
    leaf_corrected_energy_fourier_setup hFourier hFejer δ hδ hδ1
  obtain ⟨Cf, hCfpos, hFej⟩ := hFejer
  let C : ℝ := max (Cf * Real.sqrt 2 * C0) C0
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCE : Cf * Real.sqrt 2 * C0 ≤ C := le_max_left _ _
  have hC0C : C0 ≤ C := le_max_right _ _
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hsetup, leaf_eventual_window_parameters hδ] with X hX hpar
  obtain ⟨hX2, hH2, hlog1⟩ := hpar
  obtain ⟨F, f, hper, hint, hint2, hL2raw, hFbd, hid⟩ := hX
  set H : ℝ := X ^ δ with hHdef
  set I : ℝ := C0 * X ^ 2 * Real.log X ^ 3 with hIdef
  have hL2 : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ≤ I := by
    simpa only [I] using hL2raw
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hH0le : 0 ≤ H := le_of_lt hH0
  have hI0 : 0 ≤ I := by
    dsimp only [I]
    have hlog0 : 0 ≤ Real.log X := by linarith
    positivity
  have hsqrtI0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  set M : ℝ := Real.sqrt (2 / H) * Real.sqrt I with hMdef
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hwin : ∀ β : ℝ,
      (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M := by
    intro β
    dsimp only [M]
    exact leaf_periodic_local_mass_le f H I (by linarith) hI0 hper hint hint2 hL2 β
  have hL1 : (∫ t in (0 : ℝ)..1, ‖f t‖) ≤ Real.sqrt I :=
    leaf_integral_le_sqrt_sq f I hI0 hint hint2 hL2
  have hFejb := hFej X H M f hX0 (by linarith) hM0 hper hint hwin
  have hsqre : ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    have h := Complex.abs_re_le_norm z
    calc
      z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsum1 :
      (∑ m ∈ (Icc ⌈X⌉₊ ⌊X + X ^ δ⌋₊).filter Even,
          (correctedError X F m) ^ 2) ≤
        ∑ m ∈ (Icc ⌈X⌉₊ ⌊X + X ^ δ⌋₊).filter Even,
          ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro m hm
    have hmem : m ∈ evenWindow X (X ^ δ) := by
      simpa only [evenWindow] using hm
    dsimp only [correctedError]
    rw [hid m hmem]
    simpa only [phase] using
      hsqre (∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t))
  have hsum2 :
      (∑ m ∈ (Icc ⌈X⌉₊ ⌊X + X ^ δ⌋₊).filter Even,
          ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
        Cf * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
    simpa only [evenWindow, H] using hFejb
  have hprod1 : Cf * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖) ≤
      Cf * H * M * Real.sqrt I := by
    exact mul_le_mul_of_nonneg_left hL1
      (mul_nonneg (mul_nonneg hCfpos.le hH0le) hM0)
  have hsqrtI : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI0
  have hHsqrt : H / Real.sqrt H = Real.sqrt H := by
    have hsqH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0le
    have hne : Real.sqrt H ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hH0)
    calc
      H / Real.sqrt H = (Real.sqrt H * Real.sqrt H) / Real.sqrt H := by rw [hsqH]
      _ = Real.sqrt H := mul_div_cancel_left₀ _ hne
  have hsqrtdiv : Real.sqrt (2 / H) = Real.sqrt 2 / Real.sqrt H := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) H]
  have hM_eq : H * M * Real.sqrt I = Real.sqrt 2 * Real.sqrt H * I := by
    calc
      H * M * Real.sqrt I
          = H * (Real.sqrt (2 / H) * Real.sqrt I) * Real.sqrt I := by rfl
      _ = H * Real.sqrt (2 / H) * (Real.sqrt I * Real.sqrt I) := by ring
      _ = H * Real.sqrt (2 / H) * I := by rw [hsqrtI]
      _ = H * (Real.sqrt 2 / Real.sqrt H) * I := by rw [hsqrtdiv]
      _ = Real.sqrt 2 * (H / Real.sqrt H) * I := by ring
      _ = Real.sqrt 2 * Real.sqrt H * I := by rw [hHsqrt]
  have hpow : Real.sqrt H = H ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow H
  refine ⟨F, ?_, ?_⟩
  · intro m hm
    have hmem : m ∈ evenWindow X (X ^ δ) := by
      simpa only [evenWindow] using hm
    have hbd := hFbd m hmem
    have hpow0 : 0 ≤ H ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hH0le _
    have hsqrt0 : 0 ≤ Real.sqrt (Real.log X * Real.log H) := Real.sqrt_nonneg _
    calc
      |F m| ≤ C0 * X * H ^ (-1 / 8 : ℝ) * Real.sqrt (Real.log X * Real.log H) := hbd
      _ ≤ C * X * H ^ (-1 / 8 : ℝ) * Real.sqrt (Real.log X * Real.log H) := by
            gcongr
      _ = C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ)) := by
            rw [← hHdef]
  · calc
      (∑ m ∈ (Icc ⌈X⌉₊ ⌊X + X ^ δ⌋₊).filter Even,
          (correctedError X F m) ^ 2)
          ≤ ∑ m ∈ (Icc ⌈X⌉₊ ⌊X + X ^ δ⌋₊).filter Even,
              ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2 := hsum1
      _ ≤ Cf * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖) := hsum2
      _ ≤ Cf * H * M * Real.sqrt I := hprod1
      _ = Cf * (H * M * Real.sqrt I) := by ring
      _ = Cf * (Real.sqrt 2 * Real.sqrt H * I) := by rw [hM_eq]
      _ = Cf * Real.sqrt 2 * C0 * H ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3 := by
            dsimp only [I]
            rw [hpow]
            ring
      _ = (Cf * Real.sqrt 2 * C0) *
            (H ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) := by ring
      _ ≤ C * (H ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) := by
            apply mul_le_mul_of_nonneg_right hCE
            have hlog0 : 0 ≤ Real.log X := by linarith
            positivity
      _ = C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3 := by
            rw [← hHdef]
            ring

end

end LeanLab.BHP1997.GrhRoute1227
