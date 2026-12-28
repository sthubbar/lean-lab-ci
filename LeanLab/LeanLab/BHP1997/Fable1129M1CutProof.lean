/- The sharp cutoff inequality under P0069 page 43 display 5.2.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Fable1129M1CutSteps

namespace LeanLab.BHP1997.Fable1129M1Cut
open Classical Complex DecompC165b MeasureTheory
open scoped BigOperators

/-- The truncation step that the lab adds under display 5.2 of P0069 page 43; the
paper's tool for sharp cuts is the truncated Perron formula of its page 22, Titchmarsh
Lemma 3.12. Class HARD, pure harmonic analysis for one fixed x, no number theory: the prefix
integral over `T0 ≤ |t| ≤ Y` is at most `K L^k (F + sqrt(F M^2 D)) + K M^2 D exp(-L^(1/3)/4)`,
with F the full integral over `exp(L^(1/3)/2) ≤ |t| ≤ Y`, `D = Y / T2^2`, `|c| ≤ M` on J.
See the section comment above and notes/fable-20261129/BHP1997-m1-cut.md. -/
theorem leaf_cut_inequality {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        K * Real.log x ^ k *
          (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
           Real.sqrt (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  exact Fable1129M1CutSteps.leaf_cut_inequality_of_steps hε hε8

example : type_of% @Fable1129M1CutSteps.leaf_cut_inequality_of_steps =
    type_of% @leaf_cut_inequality := rfl

end LeanLab.BHP1997.Fable1129M1Cut
