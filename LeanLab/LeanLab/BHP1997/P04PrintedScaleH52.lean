/-
P0069 page 53. Principal tail estimate for the h coefficient at the printed height.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleH
import LeanLab.BHP1997.Prep1122UpD52Split

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 pages 43, 49 and 53. Display 5.2 for the h coefficient follows from
Lemma 34 with the indicator of primes in the printed range.
CONDITIONAL on Theorem 4, Lemma 9 and the open estimates
upD52_leaf_f_lemma30, upD52_leaf_g_big_lemma33 and upD52_leaf_g_small_iterate. -/
theorem p04_h_printed_52 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (upperH ε (x ^ (11 / 20 + ε)) m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (upperH ε (x ^ (11 / 20 + ε)) m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  let a : ℝ → ℕ → ℝ := fun x p =>
    if p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then 1 else 0
  refine upD52_lemma34_52 h4 h9 hε hε8 a
    (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 0) ⟨1, ?_⟩ ?_
  · intro x p
    dsimp [a]
    split_ifs <;> simp
  · intro x hx m hm
    simpa only [a] using p04_piece_h_convolution hε8 x hx m hm

end LeanLab.BHP1997.DecompC165d
