import LeanLab.KumchevLiu2007.Decomp506f
import LeanLab.KumchevLiu2007.Decomp556a

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15. The prime part of the rough indicator uses primes
at or above the cutoff of page 8 display 34. -/
noncomputable def blockSquarePrimeWeight (X B ε : ℝ) (m : ℕ) : ℂ :=
  if m.Prime ∧ Task506b.z0 X B ε ≤ (m : ℝ) then 1 else 0

/-- P0088 page 15. The semiprime part of the rough indicator uses the
products in the square window with both primes at or above the cutoff. -/
noncomputable def blockSquareSemiprimeWeight (X B ε : ℝ) (m : ℕ) : ℂ :=
  if m ∈ Task506b.semiprimes X B ε then 1 else 0

/-- P0088 page 5 hypothesis A2.2, with the principal correction subtracted
from the twisted coefficient as on the active route. -/
noncomputable def squareCharacterCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q)
    (weight model : ℕ → ℂ) (m : ℕ) : ℂ :=
  weight m * χ m - if χ = 1 then model m else 0

/-- P0088 page 5 hypothesis A2.2. Integrate the squared norm of the
relative square window sum over the range from Y over four to Y. -/
noncomputable def relativeSquareEnergy (Y δ : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in Y / 4..Y, ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2

/-- LEAF. Class EASY. P0088 page 15, after the formula for f2.
The rough weight on the square window splits into the prime and semiprime
indicators once the upper endpoint is below the cube of the cutoff. -/
theorem blockSquareParts_eventually (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ m ∈ squareWindow (windowY X ε),
      roughWeight (Task506b.z0 X B ε) m =
        blockSquarePrimeWeight X B ε m + blockSquareSemiprimeWeight X B ε m := by
  filter_upwards [Task506f.rough_support_parameters B ε hB hε] with X hX m hm
  obtain ⟨hY, hwindow, hz, hcube⟩ := hX
  have hm' : m ∈ Finset.range (⌊Real.sqrt (Task506b.Y X ε)⌋₊ + 1) ∧
      Real.sqrt (Task506b.Y X ε) / 2 ≤ (m : ℝ) ∧ (m : ℝ) < Real.sqrt (Task506b.Y X ε) :=
    Finset.mem_filter.mp hm
  have hsemiprime (hs : m ∈ Task506b.semiprimes X B ε) :
      ¬ m.Prime ∧ ∀ d : ℕ, d.Prime → d ∣ m → Task506b.z0 X B ε ≤ (d : ℝ) := by
    obtain ⟨_, _, _, p, hp, r, hr, hpr, hmul⟩ := Finset.mem_filter.mp hs
    have hp' := (Finset.mem_filter.mp hp).2
    refine ⟨?_, ?_⟩
    · rw [hmul]
      exact Nat.not_prime_mul hp'.1.ne_one hr.ne_one
    intro d hd hdm
    rw [hmul] at hdm
    rcases hd.dvd_mul.mp hdm with hdp | hdr
    · rw [(Nat.prime_dvd_prime_iff_eq hd hp'.1).mp hdp]
      exact hp'.2.1
    · rw [(Nat.prime_dvd_prime_iff_eq hd hr).mp hdr]
      exact hp'.2.1.trans (by exact_mod_cast hpr)
  unfold roughWeight blockSquarePrimeWeight blockSquareSemiprimeWeight
  by_cases hs : m ∈ Task506b.semiprimes X B ε
  · obtain ⟨hnp, hrough⟩ := hsemiprime hs
    rw [ite_eq_left hrough]
    simp [hs, hnp]
  · by_cases hp : m.Prime
    · have hrough : (∀ d : ℕ, d.Prime → d ∣ m → Task506b.z0 X B ε ≤ (d : ℝ)) ↔
          Task506b.z0 X B ε ≤ (m : ℝ) := by
        refine ⟨fun h => h m hp dvd_rfl, ?_⟩
        intro hmz d hd hdm
        rwa [(Nat.prime_dvd_prime_iff_eq hd hp).mp hdm]
      simp [hp, hs, hrough]
    · have hrough : ¬ ∀ d : ℕ, d.Prime → d ∣ m → Task506b.z0 X B ε ≤ (d : ℝ) :=
        fun hr => hs (Task506f.rough_pair_semiprime X B ε m hY hwindow hz hcube
          hm'.1 hm'.2.1 hm'.2.2 hp hr)
      simp [hp, hs, hrough]

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2. For fixed coefficients,
the relative square window gives a bounded measurable step function. -/
theorem relativeSquareEnergy_integrable (Y δ : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2)
      volume (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.const_mul δ)))
  refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2. Only coefficients
inside the square window enter the integral. -/
theorem relativeSquareEnergy_congr {Y δ : ℝ} {a b : ℕ → ℂ}
    (h : ∀ m ∈ squareWindow Y, a m = b m) :
    relativeSquareEnergy Y δ a = relativeSquareEnergy Y δ b := by
  unfold relativeSquareEnergy
  congr 1
  ext t
  rw [Finset.sum_congr rfl (fun m hm => h m (Finset.mem_filter.mp hm).1)]

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
The energy of the sum of the two defects is at most twice the sum of
their individual energies. -/
theorem relativeSquareEnergy_add_le {Y δ : ℝ} (hY : 0 ≤ Y) (a b : ℕ → ℂ) :
    relativeSquareEnergy Y δ (fun m => a m + b m) ≤
      2 * relativeSquareEnergy Y δ a + 2 * relativeSquareEnergy Y δ b := by
  unfold relativeSquareEnergy
  have ha := (relativeSquareEnergy_integrable Y δ a).const_mul (2 : ℝ)
  have hb := (relativeSquareEnergy_integrable Y δ b).const_mul (2 : ℝ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_mono_on (by linarith)
    (relativeSquareEnergy_integrable Y δ _) (ha.add hb) (fun t _ => ?_)
  let S := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
  rw [Finset.sum_add_distrib]
  let u := ∑ m ∈ S, a m
  let v := ∑ m ∈ S, b m
  change ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and the support
condition A2.1. On coprime support a character and its inducing primitive
character give the same corrected coefficient. -/
theorem squareCharacterCoefficient_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (weight model : ℕ → ℂ) (m : ℕ)
    (hsupport : weight m ≠ 0 → m.Coprime q) :
    squareCharacterCoefficient χ weight model m =
      squareCharacterCoefficient χ.primitiveCharacter weight model m := by
  have hprincipal : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
  unfold squareCharacterCoefficient
  simp only [hprincipal]
  by_cases h0 : weight m = 0
  · simp [h0]
  · have hχ := χ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr (hsupport h0))
    push_cast at hχ
    rw [hχ]

end LeanLab.KumchevLiu2007.BlockSplit628
