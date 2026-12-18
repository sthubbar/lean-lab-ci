import LeanLab.LanguascoPintzZaccagnini2007.JutilaCovariance869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMixedPair864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaWeightedPair864

/-!
Jutila 1977 pages 53 and 54, display 3.7.
The full pair sum converges for the printed exponential weights.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex
open scoped ComplexConjugate

/-- The covariance of two pseudocharacter vectors is summable at the
positive cutoffs in display 3.7. -/
theorem jutila_covariance_summable869 (ε D α M N : ℝ) (hD : 0 ≤ D)
    (hM : 0 < M) (hN : 0 < N)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hj : α ≤ j.2.2.re) (hk : α ≤ k.2.2.re) :
    Summable fun n =>
      (jutB1129 M N n : ℂ) * (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) := by
  let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left j.1 k.1) j.2.1 *
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_right j.1 k.1) k.2.1)⁻¹
  let s := (j.2.2 - (α : ℂ)) + conj (k.2.2 - (α : ℂ))
  let R := jutR1129 ε D
  let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) (1 + s) n *
    ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ))
  have hs : 0 ≤ (1 + s).re := by
    simp only [s, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re,
      Complex.one_re]
    linarith
  have hsum : Summable f := by
    simpa only [one_dvd, ite_true, f] using jutila_smoothed_summable864 χ (1 + s) hs M N hM hN 1
  have hR : 0 ≤ R := Real.rpow_nonneg hD _
  refine (hsum.norm.mul_left ((R + 1) ^ 2)).of_norm_bounded fun n => ?_
  have hterm := jutila_smoothed_pair_term864 ε D α M N j k n
  change (jutB1129 M N n : ℂ) * (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) =
    ((jutC1129 R j.1 n * jutC1129 R k.1 n : ℝ) : ℂ) * f n at hterm
  rw [hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (jutC_abs_le1129 R hR j.1 n) (jutC_abs_le1129 R hR k.1 n)
      (abs_nonneg _) (by linarith)) (norm_nonneg _)

/-- The finite form in Jutila's page 54 input is bounded by the full
covariance after multiplying by the two character weights. -/
theorem jutila_native_covariance_extension869 (ε D α M N : ℝ)
    (hD : 0 ≤ D) (hM : 0 < M) (hMN : M < N)
    (S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ)
    (hS : ∀ j ∈ S, α ≤ j.2.2.re) :
    (∑ n ∈ jutIdx1129 ε D, jutB1129 M N n * ‖∑ j ∈ S, η j * jutV1129 ε D α j n‖ ^ 2) ≤
      (∑ j ∈ S, ∑ k ∈ S, (η j * conj (η k)) *
        ∑' n, (jutB1129 M N n : ℂ) *
          (jutV1129 ε D α j n * conj (jutV1129 ε D α k n))).re := by
  let W (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) :=
    (jutB1129 M N n : ℂ) * (jutV1129 ε D α j n * conj (jutV1129 ε D α k n))
  have hsum (j) (hj : j ∈ S) (k) (hk : k ∈ S) : Summable (W j k) :=
    jutila_covariance_summable869 ε D α M N hD hM (hM.trans hMN) j k (hS j hj) (hS k hk)
  have hb (n : ℕ) : 0 ≤ jutB1129 M N n := by
    cases n with
    | zero => simp [jutB1129]
    | succ n => exact (jutB_pos1129 M N hM hMN _ (Nat.succ_pos _)).le
  have hterm (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) :
      (jutB1129 M N n : ℂ) *
        ((η j * jutV1129 ε D α j n) * conj (η k * jutV1129 ε D α k n)) =
        (η j * conj (η k)) * W j k n := by
    rw [map_mul]
    dsimp [W]
    ring
  have hh := jutila_covariance_extension869 S (jutIdx1129 ε D) (jutB1129 M N)
    (fun j n => η j * jutV1129 ε D α j n) hb
    (fun j hj k hk => by simpa only [hterm] using (hsum j hj k hk).mul_left (η j * conj (η k)))
  simpa only [hterm, tsum_mul_left, W] using hh

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_covariance_summable869
#print axioms LeanLab.LPZ2007.jutila_native_covariance_extension869
