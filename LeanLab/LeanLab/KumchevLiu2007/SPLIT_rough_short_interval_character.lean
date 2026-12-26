/-
Split of the mean square of the rough short interval character defect.

Four LEAF theorems isolate the steps of the per-t to mean-square argument:

  * `split_principal_pointwise`: the squared defect at one value of t, for the
    principal character, is at most C (q Q)^2 P^(-4) / Y. This is the sieve
    estimate comparing the rough indicator with the displayed smooth weight f2.
  * `split_nonprincipal_pointwise`: the same per-t bound for a non-principal
    character, through the short interval character sum estimate.
  * `split_defect_sq_intervalIntegrable`: the squared defect is a bounded step
    function of t, so the interval integral is a genuine one.
  * `split_integral_le_length_mul_of_pointwise`: a nonnegative constant that
    bounds an integrand above on the t range bounds its integral by Y times it.

The assembly `rough_short_interval_character_split` splits on whether the
character is principal, inserts the corresponding per-t bound, integrates the
constant over the range of length at most Y, and cancels the single factor Y.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex MeasureTheory LeanLab.KumchevLiu2007
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. The per-t sieve estimate for the principal character: at every t in
the second window, the squared defect of the rough indicator against the
displayed smooth weight f2 is at most C (q Q)^2 P^(-4) / Y, uniformly in the
modulus q at most P and in the window length parameter delta at most q Q / Y.
This carries the rough number count on the short square window. -/
theorem split_principal_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          ‖roughCharacterDefect (1 : DirichletCharacter ℂ q)
            (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
  sorry

/-- LEAF. The per-t character sum estimate for a non-principal character: at
every t in the second window the squared defect of the rough indicator is at
most C (q Q)^2 P^(-4) / Y, uniformly in the modulus q at most P, in the
character and in the window length parameter delta at most q Q / Y. The smooth
weight f2 does not occur here because its coefficient vanishes off the
principal character. -/
theorem split_nonprincipal_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
  sorry

/-- P0088 page 5 hypothesis A2.2: a sum over a filtered window is bounded in
norm by the full sum of norms, uniformly in the filter. -/
private theorem filter_sum_norm_le_k7q2 (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (c : ℕ → ℂ) :
    ‖∑ m ∈ s.filter p, c m‖ ≤ ∑ m ∈ s, ‖c m‖ :=
  (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _)

/-- LEAF. The regularity step: the squared defect is a finite sum of real step
functions, hence a bounded measurable function of t, so it is interval
integrable on the second window. This makes the integral in the sealed
statement a genuine integral rather than a default value. -/
theorem split_defect_sq_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y P δ : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) volume
      (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) := by
    unfold roughCharacterDefect
    simp only [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (f := fun t : ℝ => t) (g := fun _ : ℝ => (m : ℝ) ^ 2)
      measurable_id measurable_const).inter
      (measurableSet_le (f := fun _ : ℝ => (m : ℝ) ^ 2) (g := fun t : ℝ => t + δ * t)
        measurable_const (by fun_prop))
  have hb : ∀ t, ‖roughCharacterDefect χ Y P δ t‖ ≤
      ∑ m ∈ squareWindow Y, ‖(roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m -
        (if χ = 1 then (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ)
         else 0)) * χ m‖ := fun t => by
    unfold roughCharacterDefect
    exact filter_sum_norm_le_k7q2 (squareWindow Y)
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t) _
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (∑ m ∈ squareWindow Y,
      ‖(roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m -
        (if χ = 1 then (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ)
         else 0)) * χ m‖) ^ 2) ?_ hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

/-- LEAF. The integration step: a nonnegative constant K bounding a function
above on the second window bounds its interval integral over that window by Y
times K, since the window has length three quarters of Y. -/
theorem split_integral_le_length_mul_of_pointwise (f : ℝ → ℝ) (Y K : ℝ)
    (hY : 0 ≤ Y) (hK : 0 ≤ K) (hint : IntervalIntegrable f volume (Y / 4) Y)
    (hbound : ∀ t ∈ Set.Icc (Y / 4) Y, f t ≤ K) :
    (∫ t in Y / 4..Y, f t) ≤ Y * K := by
  have hle : Y / 4 ≤ Y := by linarith
  have h1 : (∫ t in Y / 4..Y, f t) ≤ ∫ _t in Y / 4..Y, K :=
    intervalIntegral.integral_mono_on hle hint intervalIntegrable_const hbound
  have h2 : (∫ _t in Y / 4..Y, K) = K * (Y - Y / 4) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h2] at h1
  nlinarith

/-- The sealed statement of `rough_short_interval_character`, proved from the
four leaves above with no sorry: split on whether the character is principal,
use the corresponding per-t bound on every t of the second window, integrate
the constant over a range of length at most Y, and cancel the factor Y against
the division by Y in the per-t bound. -/
theorem rough_short_interval_character_split (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C₁, X₁, hC₁, hX₁, h₁⟩ := split_principal_pointwise B ε hB hε
  obtain ⟨C₂, X₂, hC₂, hX₂, h₂⟩ := split_nonprincipal_pointwise B ε hB hε
  refine ⟨max C₁ C₂, max X₁ X₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hHl hHu q hq hqP χ δ hδ hδq
  set Y : ℝ := windowY X ε with hY
  set P : ℝ := Real.log X ^ B with hP
  set Q : ℝ := (q : ℝ) * (H / Real.log X ^ B) with hQ
  have hX₁' : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂' : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ hX₁'
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hHpos : 0 < H :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hHl
  have hPpos : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hL _
  have hPpow : (0 : ℝ) < P ^ (-4 : ℤ) := zpow_pos hPpos _
  have hYpos : 0 < Y := by rw [hY]; exact Real.rpow_pos_of_pos hXpos _
  have hQ2 : (0 : ℝ) ≤ Q ^ 2 := sq_nonneg Q
  have hK : (0 : ℝ) ≤ max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y :=
    div_nonneg (mul_nonneg (mul_nonneg (lt_of_lt_of_le hC₁ (le_max_left _ _)).le hQ2)
      hPpow.le) hYpos.le
  have hbound : ∀ t ∈ Set.Icc (Y / 4) Y,
      ‖roughCharacterDefect χ Y P δ t‖ ^ 2 ≤ max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y := by
    intro t ht
    have ht' : t ∈ Set.Icc (windowY X ε / 4) (windowY X ε) := by
      rw [← hY]; exact ht
    rcases eq_or_ne χ 1 with hχ1 | hχ1
    · subst hχ1
      have hp := h₁ X H hX₁' hHl hHu q hq hqP δ hδ hδq t ht'
      rw [← hY, ← hP, ← hQ] at hp
      refine hp.trans ?_
      apply div_le_div_of_nonneg_right _ hYpos.le
      apply mul_le_mul_of_nonneg_right _ hPpow.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ2
    · have hp := h₂ X H hX₂' hHl hHu q hq hqP χ hχ1 δ hδ hδq t ht'
      rw [← hY, ← hP, ← hQ] at hp
      refine hp.trans ?_
      apply div_le_div_of_nonneg_right _ hYpos.le
      apply mul_le_mul_of_nonneg_right _ hPpow.le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hQ2
  have hint := split_defect_sq_intervalIntegrable χ Y P δ
  have hle := split_integral_le_length_mul_of_pointwise
    (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) Y
    (max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y) hYpos.le hK hint hbound
  refine hle.trans ?_
  have hcancel : Y * (max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y) =
      max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) := by
    field_simp
  rw [hcancel]

end LeanLab.KumchevLiu2007.Task556a
