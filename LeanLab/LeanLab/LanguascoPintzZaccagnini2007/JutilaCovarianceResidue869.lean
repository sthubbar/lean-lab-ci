import LeanLab.LanguascoPintzZaccagnini2007.JutilaMixedPair864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaNarrowStrip864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaPairContour864

/-!
Jutila 1977 pages 53 and 54, display 3.7.
The mixed character leaves a principal residue only for equal primitive
character labels. The contour remainder is uniform in the cutoff pair.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex
open scoped ComplexConjugate

open Classical in
/-- A pair from the near-one rectangle gives the principal pole term when
the primitive labels match. The remaining contour integrals satisfy the
uniform weighted pair bound. -/
theorem jutila_covariance_residue869 (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 100) :
    ∃ K : ℝ, 0 < K ∧ ∀ α T Q M N : ℝ, 1 - ε ≤ α → 1 ≤ T → 0 < M → M ≤ N →
      ∀ j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ,
        j ∈ jutilaRect481 α T Q → k ∈ jutilaRect481 α T Q →
        let D := Q ^ 2 * T
        let R := jutR1129 ε D
        let s := (j.2.2 - (α : ℂ)) + conj (k.2.2 - (α : ℂ))
        let A := (range (⌊R⌋₊ + 1)).filter (fun r => r.Coprime j.1 ∧ Squarefree r)
        let L := ⟨j.1, j.2.1⟩ = (⟨k.1, k.2.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q)
        let F (w : ℂ) := Lfun481 (1 : DirichletCharacter ℂ j.1) (1 + s + w) *
          ((N : ℂ) ^ w - (M : ℂ) ^ w) * Gamma w
        let P := if L then
          (↑(∑ r ∈ A, (Nat.totient r : ℝ) / (r : ℝ) ^ 2) : ℂ) * residue F (-s) else 0
        ‖(∑' n, (jutB1129 M N n : ℂ) *
            (jutV1129 ε D α j n * conj (jutV1129 ε D α k n))) - P‖ ≤
          K * D ^ (1 / 2 : ℝ) * M ^ (ε - 1) * R ^ 2 := by
  classical
  obtain ⟨K, hK, hbound⟩ := jutila_weighted_pair_error864 ε hε hε₁
  refine ⟨K, hK, ?_⟩
  intro α T Q M N hα hT hM hMN j k hj hk D R s A L F P
  let m := Nat.lcm j.1 k.1
  let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left j.1 k.1) j.2.1 *
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_right j.1 k.1) k.2.1)⁻¹
  have hm : 0 < m := Nat.lcm_pos hj.1 hk.1
  letI : NeZero m := ⟨hm.ne'⟩
  have hχ : χ = 1 ↔ L :=
    jutila_primitive_mixed_principal864 _ _ _ _ hj.2.2.1 hk.2.2.1
  have hs₀ : 0 ≤ s.re := by
    simp only [s, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re]
    linarith [hj.2.2.2.2.1, hk.2.2.2.2.1]
  have hs₂ : s.re ≤ 2 * ε := by
    simp only [s, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re]
    linarith [hj.2.2.2.2.2.1, hk.2.2.2.2.2.1]
  have hsi : |s.im| ≤ 2 * T := by
    simp only [s, Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_im, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, two_mul]
    exact add_le_add hj.2.2.2.2.2.2 hk.2.2.2.2.2.2
  have hmD : (m : ℝ) * T ≤ D := by
    have hm' : (m : ℝ) ≤ (j.1 : ℝ) * (k.1 : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hj.1 hk.1) (Nat.lcm_dvd_mul j.1 k.1)
    have hQ₀ : 0 ≤ Q := (Nat.cast_nonneg j.1).trans hj.2.1
    have hQ := mul_le_mul hj.2.1 hk.2.1 (Nat.cast_nonneg k.1) hQ₀
    dsimp [D]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hm'.trans hQ) (by linarith)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := Real.rpow_nonneg hD _
  have hRcast : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  have hC (q n : ℕ) : jutC1129 (⌊R⌋₊ : ℝ) q n = jutC1129 R q n := by
    simp only [jutC1129, Nat.floor_natCast]
  let A' (q : ℕ) := (range (⌊R⌋₊ + 1)).filter (fun r => r.Coprime q ∧ Squarefree r)
  let G (w : ℂ) := χ.LFunction (1 + s + w) * ((N : ℂ) ^ w - (M : ℂ) ^ w) * Gamma w
  let main := ∑ r ∈ A' j.1, ∑ r' ∈ A' k.1, ∑ d ∈ (r * r').divisors,
    ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
      (if χ = 1 then (χ d / (d : ℂ)) * residue G (-s) else 0)
  have hmain : main = P := by
    by_cases h : L
    · have hq : j.1 = k.1 :=
        congrArg (fun t : Σ q : ℕ, DirichletCharacter ℂ q => t.1) h
      have hmj : m = j.1 := by dsimp [m]; rw [← hq, Nat.lcm_self]
      have heq := hχ.mpr h
      have hG : G = F := by
        funext w
        have hprincipal :
            (1 : DirichletCharacter ℂ m).LFunction (1 + s + w) =
              Lfun481 (1 : DirichletCharacter ℂ j.1) (1 + s + w) := by
          rw [← show Lfun481 (1 : DirichletCharacter ℂ m) (1 + s + w) =
              (1 : DirichletCharacter ℂ m).LFunction (1 + s + w) by simp [Lfun481, hm.ne']]
          exact congrArg (fun q : ℕ => Lfun481 (1 : DirichletCharacter ℂ q) (1 + s + w)) hmj
        change χ.LFunction (1 + s + w) * _ * _ =
          Lfun481 (1 : DirichletCharacter ℂ j.1) (1 + s + w) * _ * _
        rw [heq, hprincipal]
      dsimp [main, P]
      rw [ite_eq_left h, congrArg A' hq.symm]
      simp only [heq, hG]
      have hs := jutila_principal_pair_pole864 m R (residue F (-s))
      change (∑ r ∈ A' j.1, ∑ r' ∈ A' j.1, ∑ d ∈ (r * r').divisors,
        ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
          (((1 : DirichletCharacter ℂ m) d / (d : ℂ)) * residue F (-s))) =
        (↑(∑ r ∈ A' j.1, (Nat.totient r : ℝ) / (r : ℝ) ^ 2) : ℂ) * residue F (-s)
      have hmA : A' m = A' j.1 := congrArg A' hmj
      change (∑ r ∈ A' m, ∑ r' ∈ A' m, ∑ d ∈ (r * r').divisors,
        ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
          (((1 : DirichletCharacter ℂ m) d / (d : ℂ)) * residue F (-s))) =
        (↑(∑ r ∈ A' m, (Nat.totient r : ℝ) / (r : ℝ) ^ 2) : ℂ) * residue F (-s) at hs
      rwa [hmA] at hs
    · have hne : χ ≠ 1 := mt hχ.mp h
      simp only [main, P, ite_eq_right hne, ite_eq_right h, mul_zero, sum_const_zero]
  let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) (1 + s) n *
    ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ))
  have H := hbound m χ j.1 k.1 ⌊R⌋₊ s T M N hs₀ hs₂ hT hsi hM hMN
  change ‖(∑' n : ℕ, ((jutC1129 ⌊R⌋₊ j.1 n * jutC1129 ⌊R⌋₊ k.1 n : ℝ) : ℂ) *
      f n) - main‖ ≤ _ at H
  have hterm : (∑' n : ℕ, ((jutC1129 ⌊R⌋₊ j.1 n * jutC1129 ⌊R⌋₊ k.1 n : ℝ) : ℂ) *
      f n) = ∑' n, (jutB1129 M N n : ℂ) *
        (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) := by
    apply tsum_congr
    intro n
    simp only [hC]
    exact (jutila_smoothed_pair_term864 ε D α M N j k n).symm
  rw [hterm, hmain] at H
  refine H.trans ?_
  have hm0 : 0 ≤ (m : ℝ) * T := by positivity
  have hp := Real.rpow_le_rpow hm0 hmD (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hRpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hRcast 2
  gcongr

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_covariance_residue869
