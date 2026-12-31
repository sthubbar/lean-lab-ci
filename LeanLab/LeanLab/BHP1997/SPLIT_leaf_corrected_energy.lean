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
  sorry

/-- LEAF: L1 to L2 comparison on the unit interval. For an integrable function
whose squared norm is integrable with integral at most I, the L1 norm is at
most the square root of I. -/
theorem leaf_integral_le_sqrt_sq (f : ℝ → ℂ) (I : ℝ)
    (hI : 0 ≤ I)
    (h1 : IntegrableOn f (Set.Icc 0 1))
    (h2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hL2 : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ≤ I) :
    (∫ t in (0 : ℝ)..1, ‖f t‖) ≤ Real.sqrt I := by
  sorry

/-- LEAF: Eventual window thresholds. For a fixed positive exponent delta, for
all sufficiently large real X, X is at least 2, X to the delta is at least 2,
and log X is at least 1. -/
theorem leaf_eventual_window_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 ≤ X ^ δ ∧ 1 ≤ Real.log X := by
  sorry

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
