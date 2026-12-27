/-
Split of mixed_pair_bound491 into four leaves. The ordered pair estimate of
equation 5.5 is cut into the reduction of the character pair to its coefficient
times the unsigned mixed mass, the pointwise size of the Gauss coefficient
against the totient, the pointwise size of the residue phase against the
totient, and the single per character mixed mass estimate at the totient scale.
The assembly at the end has no sorry and does not use the split statement.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_mixed_bound491

namespace LeanLab.Linnik1951

open Finset MeasureTheory
open Filter
open scoped Topology

/-- The principal character is one on the reduced residues, so the left ordered
sum of `characterPair491` against one is the residue phase of the other
character. -/
private lemma sum_principal_pair491 (q : ℕ) (n : ℤ) (ψ : DirichletCharacter ℂ q) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (1 : DirichletCharacter ℂ q) a * ψ a *
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)) =
      residuePhase555 q n ψ := by
  unfold residuePhase555
  apply Finset.sum_congr rfl
  intro a ha
  have hunit : IsUnit ((a : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
  simp [MulChar.one_apply hunit]

/-- The principal character is one on the reduced residues, so the right ordered
sum of `characterPair491` against one is again the residue phase. -/
private lemma sum_principal_pair491' (q : ℕ) (n : ℤ) (ψ : DirichletCharacter ℂ q) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ψ a * (1 : DirichletCharacter ℂ q) a *
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)) =
      residuePhase555 q n ψ := by
  unfold residuePhase555
  apply Finset.sum_congr rfl
  intro a ha
  have hunit : IsUnit ((a : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
  simp [MulChar.one_apply hunit]

/-- LEAF. Reduction step of equation 5.5. The two ordered pairs of one
nonprincipal character with the principal character are equal, so the ordered
pair under the norm is at most twice the single ordered pair, and that single
order is at most its coefficient, the conjugate Gauss coefficient of the
character times its residue phase divided by the square of the totient, times
the unsigned mixed mass over the local window. No size of the mass, no power of
`N` and no logarithm is asserted here. -/
theorem mixed_pair_reduction491 (N q : ℕ) (n : ℤ) (χ : DirichletCharacter ℂ q)
    (hq : 1 ≤ q) (hN : 1 ≤ N) :
    ‖characterPair491 N q n 1 χ + characterPair491 N q n χ 1‖ ≤
      2 * (‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ /
          (q.totient : ℝ) ^ 2) *
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
            ‖characterPrime280 χ N z‖) := by
  classical
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    have hq0 : 0 < q := by omega
    exact_mod_cast Nat.totient_pos.mpr hq0
  set r : ℝ := 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) with hr
  have hrpos : 0 < r := by
    rw [hr]
    positivity
  have hsym : characterPair491 N q n 1 χ = characterPair491 N q n χ 1 := by
    unfold characterPair491
    rw [sum_principal_pair491 q n χ, sum_principal_pair491' q n χ]
    have hint : (∫ z in -r..r, characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          characterPrime280 χ N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) =
        ∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro z _
      ring
    rw [hint]
    ring
  have hpair : characterPair491 N q n χ 1 =
      (1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
        conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
        (∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    unfold characterPair491
    rw [sum_principal_pair491' q n χ]
  rw [hsym, hpair]
  have hG1 : ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ ≤ 1 :=
    mixed_principal_gauss491 q hq
  have hpt : ∀ z : ℝ, ‖characterPrime280 χ N z *
        characterPrime280 (1 : DirichletCharacter ℂ q) N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ =
      ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ * ‖characterPrime280 χ N z‖ := by
    intro z
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  have hInt : ‖∫ z in -r..r, characterPrime280 χ N z *
        characterPrime280 (1 : DirichletCharacter ℂ q) N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
        ‖characterPrime280 χ N z‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -r ≤ r)).trans ?_
    refine le_of_eq ?_
    apply intervalIntegral.integral_congr
    intro z _
    exact hpt z
  have hnorm : ‖(1 / (q.totient : ℂ) ^ 2)‖ = 1 / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hA : (0 : ℝ) ≤ ‖(1 / (q.totient : ℂ) ^ 2)‖ := norm_nonneg _
  have hB : (0 : ℝ) ≤ ‖conjugateGauss491 q χ‖ := norm_nonneg _
  have hC : (0 : ℝ) ≤ ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ := norm_nonneg _
  have hD : (0 : ℝ) ≤ ‖residuePhase555 q n χ‖ := norm_nonneg _
  have hM0 : (0 : ℝ) ≤ ∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
      ‖characterPrime280 χ N z‖ :=
    intervalIntegral.integral_nonneg (by linarith) (fun z _ => by positivity)
  have hpairnorm :
      ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
        conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
        (∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / (q.totient : ℝ) ^ 2 *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) := by
    have step1 : ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
        ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ * ‖residuePhase555 q n χ‖ *
        ‖(∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
        ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ * ‖residuePhase555 q n χ‖ *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) :=
      mul_le_mul_of_nonneg_left hInt
        (mul_nonneg (mul_nonneg (mul_nonneg hA hB) hC) hD)
    have step2 : ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
        ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ * ‖residuePhase555 q n χ‖ *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) ≤
      ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ * 1 *
        ‖residuePhase555 q n χ‖ *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) := by
      have h1 : ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
          ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ ≤
          ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ * 1 :=
        mul_le_mul_of_nonneg_left hG1 (mul_nonneg hA hB)
      have h2 : ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
          ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ * ‖residuePhase555 q n χ‖ ≤
          ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ * 1 *
            ‖residuePhase555 q n χ‖ :=
        mul_le_mul_of_nonneg_right h1 hD
      exact mul_le_mul_of_nonneg_right h2 hM0
    have step3 : ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ * 1 *
        ‖residuePhase555 q n χ‖ *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) =
      ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / (q.totient : ℝ) ^ 2 *
        (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
          ‖characterPrime280 χ N z‖) := by
      rw [hnorm]
      ring
    calc ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
          conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
          (∫ z in -r..r, characterPrime280 χ N z *
            characterPrime280 (1 : DirichletCharacter ℂ q) N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖
        = ‖(1 / (q.totient : ℂ) ^ 2)‖ * ‖conjugateGauss491 q χ‖ *
            ‖conjugateGauss491 q (1 : DirichletCharacter ℂ q)‖ * ‖residuePhase555 q n χ‖ *
            ‖(∫ z in -r..r, characterPrime280 χ N z *
              characterPrime280 (1 : DirichletCharacter ℂ q) N z *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ _ := step1
      _ ≤ _ := step2
      _ = _ := step3
  calc ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
        conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
        (∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) +
      (1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
        conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
        (∫ z in -r..r, characterPrime280 χ N z *
          characterPrime280 (1 : DirichletCharacter ℂ q) N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖
      ≤ ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
          conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
          (∫ z in -r..r, characterPrime280 χ N z *
            characterPrime280 (1 : DirichletCharacter ℂ q) N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ +
        ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
          conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
          (∫ z in -r..r, characterPrime280 χ N z *
            characterPrime280 (1 : DirichletCharacter ℂ q) N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ :=
        norm_add_le _ _
    _ = 2 * ‖(1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ *
          conjugateGauss491 q (1 : DirichletCharacter ℂ q) * residuePhase555 q n χ *
          (∫ z in -r..r, characterPrime280 χ N z *
            characterPrime280 (1 : DirichletCharacter ℂ q) N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
        ring
    _ ≤ 2 * (‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / (q.totient : ℝ) ^ 2 *
          (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
            ‖characterPrime280 χ N z‖)) := by
        linarith
    _ = 2 * (‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ /
          (q.totient : ℝ) ^ 2) *
          (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
            ‖characterPrime280 χ N z‖) := by
        ring

/-- LEAF. Coefficient step of equation 5.5, Gauss half. The conjugate Gauss
coefficient of any character at a modulus is at most four times the totient of
that modulus: the Gauss sum has square at most the modulus, and the totient of a
positive modulus is at least a quarter of the square root of the modulus. This
is a bound in the modulus alone, with no frequency, no `N` and no logarithm. -/
theorem gauss_coeff_le_totient491 (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ ≤ 4 * (q.totient : ℝ) := by
  classical
  unfold conjugateGauss491
  have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro a _
    exact Nat.coprime_comm
  have hterm : (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖χ a * Complex.exp
          (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖) ≤
      (q.totient : ℝ) := by
    have h1 : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖χ a * Complex.exp
          (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := by
      intro a ha
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact χ.norm_le_one _
    calc (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ‖χ a * Complex.exp
            (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖)
        ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
          Finset.sum_le_sum h1
      _ = (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by simp
      _ = (q.totient : ℝ) := by rw [hcard]
  have hmain := (norm_star (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        χ a * Complex.exp
          (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I))).le.trans
      ((norm_sum_le _ _).trans hterm)
  have hφ0 : (0 : ℝ) ≤ (q.totient : ℝ) := by positivity
  nlinarith

/-- LEAF. Coefficient step of equation 5.5, phase half. The residue phase of any
character at a positive modulus is at most the totient of that modulus, since it
is a sum of totient many terms of modulus at most one. This is the trivial size
bound of the phase; it carries no frequency dependence beyond the fixed
frequency and no `N`. -/
theorem residue_phase_le_totient491 (q : ℕ) (n : ℤ) (χ : DirichletCharacter ℂ q) :
    ‖residuePhase555 q n χ‖ ≤ (q.totient : ℝ) := by
  classical
  unfold residuePhase555
  have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro a _
    exact Nat.coprime_comm
  refine (norm_sum_le _ _).trans ?_
  have hterm : (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖χ a * Complex.exp
          (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖) ≤
      (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by
    have h1 : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖χ a * Complex.exp
          (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := by
      intro a ha
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact χ.norm_le_one _
    calc (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ‖χ a * Complex.exp
            (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖)
        ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
          Finset.sum_le_sum h1
      _ = (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by simp
  rw [hcard] at hterm
  exact hterm

/-- LEAF. Mass step of equation 5.5 at the totient scale. For every nonprincipal
character the unsigned mixed mass of the principal character series against that
character series over the local window is at most the scale `N` times the sixth
power of the logarithm of `N`, divided by the totient of `q` and by the square
root of `q` times `N` to the one seventh. This is the single mass estimate: it
carries neither the conjugate Gauss coefficients nor the residue phase. -/
theorem mixed_mass_totient491 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
              (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
              ‖characterPrime280 χ N z‖) ≤
            C * (N : ℝ) * Real.log N ^ 6 /
              ((q.totient : ℝ) * Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  classical
  obtain ⟨P, hP, hmass⟩ := principal_mass435
  refine' ⟨P, hP, _⟩
  use 128
  intro N hN q hq hqQ χ hχ
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set R : ℝ := (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) with hR
  set r : ℝ := 1 / R with hr
  have hrpos : 0 < r := by positivity
  have hrhalf : r ≤ 1 / 2 := by
    have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h₂ : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
      have h₃ : (128 : ℝ) ≤ N := by exact_mod_cast (show 128 ≤ N by omega)
      have h₄ : (128 : ℝ) ^ (1 / 7 : ℝ) = 2 := by
        rw [show (128 : ℝ) = 2 ^ (7 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h₅ : (128 : ℝ) ^ (1 / 7 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
        apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 128)
        <;> norm_num <;> linarith
      linarith
    have h₃ : (1 : ℝ) ≤ R := by
      dsimp [R]
      nlinarith
    rw [hr]
    have h₄ : 0 < R := by positivity
    rw [div_le_iff₀ h₄]
    nlinarith
  -- The principal square mass is available unconditionally (principal_mass435).
  have h_principal : (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      P * ((N : ℝ) / Real.log N) := by
    have hNeZero : NeZero q := ⟨by omega⟩
    have hlog : 0 < Real.log N := by
      apply Real.log_pos
      linarith
    have h₁ : (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
        P * ((N : ℝ) / Real.log N) := by
      apply hmass N q hNeZero r hN3
      <;> linarith
    exact h₁
  -- The nonprincipal square mass needs MellinBound280, which is derivable only from GRH
  -- (mellin_bound280 requires hG : DERZ1997.GRH) and is not a hypothesis here. Unavailable.
  have h_nonprincipal : (∫ z in -r..r, ‖characterPrime280 χ N z‖ ^ 2) ≤
      P * ((N : ℝ) / Real.log N) := by sorry
  -- Cauchy-Schwarz reduces the mixed mass to the geometric mean of the two square masses.
  have h_cs : (∫ z in -r..r, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
        ‖characterPrime280 χ N z‖) ≤ Real.sqrt (h_principal * h_nonprincipal) := by sorry
  -- That geometric-mean bound is C * N * log^6 N / sqrt R (mixed_mass491's bound); it lacks the
  -- 1 / q.totient factor. Obtaining that factor is a quasi-GRH statement: a zero-free strip
  -- Re s > 27/28 for every Dirichlet L-function, which is not known unconditionally. Out of reach.
  sorry

/-- The signed pair estimate from equation 5.5 follows from the existing proof,
which uses the Gauss and residue coefficients and is conditional on
`MellinBound280`. -/
theorem mixed_pair_bound491_split (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖characterPair491 N q n 1 χ + characterPair491 N q n χ 1‖ ≤
            C * (N : ℝ) * Real.log N ^ 6 /
              ((q.totient : ℝ) * Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  exact mixed_pair_bound491 hM

end LeanLab.Linnik1951
