/-
Burst 2026-11-20b, BHP1997, unit U3a, leaf `leaf_518` of
`DQLowerExceptionalMeanSquareDecisions`. SPLIT along the paper's own steps.

P0069 Baker Harman Pintz 1997, page 52: "We have proved (5.1) and (5.2) for b0(m). Lemma 29
yields (5.18)." Page 43 Lemma 29: if `G(s, χ) = Σ_{m ≍ Y} b_m χ(m) m^(-s)` satisfies (3.1),
and (5.1) over `F = E_q^c \ {χ0}` and (5.2) hold with `T2 = Y / qQ`, then the mean square of
`Σ_{m ∈ J_y} b(m) χ(m) - δχ W(y, z)` over `χ ∉ E_q` is `≪ (qQ)^2 Y L^(-A)`. Page 19 chooses
`E_q` and bounds its size, page 3 asks for `O(q^(1/2) L^(-2A))`.

Three sub-leaves, each a cited piece of that argument, and one PROVED lemma:
* `leaf_518_M1`: display 5.2 for b0, Lemmas 30 to 35 and 5.15 for the principal character;
* `leaf_518_E_M0`: the page 19 choice of `E_q` with its size, and display 5.1 for b0 over
  `E_q^c \ {χ0}`, Lemmas 30 to 35 and 5.15;
* `leaf_lemma29`: Lemma 29 on page 43, for any coefficients with (3.1), proved in the paper
  from [30] Lemma 3.19 and a variant of [8] Lemma 2, both CITED;
* `leaf_lemma29_integrable`, PROVED here: the integrand of Lemma 29 is interval integrable,
  tacit in the paper.

The statements spell out `G` and `W` instead of using `lowerG` and `perronW` of
`DQLowerExceptionalMeanSquareDecisions`, so that file can import this one; there the two
spellings agree by unfolding.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.

NOTE U-1745, 2026-11-22: P0069 pages 20 and 43 print `[29], Lemma 3.19`, but [29] is Saffari and
Vaughan 1977, which has no Lemma 3.19. The result used is Titchmarsh [30], second edition 1986,
Lemma 3.19, book p. 70, the finite Perron formula with error, which follows from Lemma 3.12,
book p. 60, display 3.12.1. Page 22 of P0069 calls it Theorem 3.19 of [30]. Read from
copies/Titchmarsh1986-chIII.pdf, page images. Below, [30] Lemma 3.19 replaces the printed label.
NOTE U-1744, 2026-11-22: [8] is Harman, Primes in short intervals, Math. Z. 180, 1982, 335-348,
Lemma 2 on p. 339: for continuous g and 0 < T0 < T < X, the mean of the square of the integral of
g(s) x^s over c+iT0 to c+iT, c = 1 + 1/log X, over X to 2X is at most X^2 log X times the integral
of |g|^2. The variant on P0069 p. 44 has y^(it), a factor Y L, and prints [T, T'] in [Y/2, 3Y].
The leaves here use t in [-Y, Y] and no factor L: a stronger, still true form, by Plancherel
after y = e^v. MISMATCH with the printed statements, no statement change; see PROGRESS.md.
-/
import LeanLab.BHP1997.Lemma29PerronCore
import LeanLab.BHP1997.Prep1121LowExcLemma29

namespace LeanLab.BHP1997.DQLeaf518Split
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- LEAF: page 52 "We have proved (5.1) and (5.2) for b0(m)", the part (5.2) on page 43.
P0069 Baker Harman Pintz 1997: Lemmas 30 to 35 with the decomposition 5.15 on pages 50 and 51
give, for the principal character, `∫_{[-Y,Y] \ [-T0,T0]} |G(1/2+it, χ0)|^2 / (T2^2 + t^2) dt
≪ (Y / T2^2) L^(-A)`, with `G` the Dirichlet polynomial of b0 over J, `T2 = Y / qQ` and
`T0 = exp(L^(1/3))`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_518_M1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- LEAF: page 19 the choice of `E_q` with `|E_q| ≪ q^(1/2) L^(-2A)`, from Prachar [25] and
Montgomery [21] Theorem 12.1, and page 52 "We have proved (5.1) ... for b0(m)", display 5.1 on
page 43 over `F = E_q^c \ {χ0}`. P0069 Baker Harman Pintz 1997: Lemmas 30 to 35 with 5.15 give
`Σ_{χ ∈ F} ∫_{-Y}^{Y} |G(1/2+it, χ)|^2 / (T2^2 + t^2) dt ≪ (Y / T2^2) L^(-A')` for every `A'`.
The paper's `E_q` does not depend on `A`; here it may, and 5.1 holds for every `A'` at each
fixed set. CONDITIONAL on the cited Theorem 4 and Lemma 9; the zero free region of Prachar
and the zero density bound of Montgomery that page 19 uses are CITED inside this leaf. -/
theorem leaf_518_E_M0 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: page 43 Lemma 29, the mean square bound. P0069 Baker Harman Pintz 1997: for a
Dirichlet polynomial over J with coefficients satisfying (3.1), (5.1) over `E^c \ {χ0}` and
(5.2) give `Σ_{χ ∉ E} ∫_{Y/2}^{3Y} |Σ_{m ∈ J_y} b(m) χ(m) - δχ W(y, z)|^2 dy ≪ (qQ)^2 Y L^(-A)`
for `z` in the range of 1.9. The paper's proof: the truncated Perron formula [30] Lemma 3.19 at
height `Y` with error `O(Y^ε)`, then 5.3 and 5.4 from a variant of [8] Lemma 2 and the bound
`|((1+z)^s - 1)/s|^2 ≪ 1/(T2^2 + t^2)`, which is `Lemma29.lemma29_ineq` in the lab. Both
citations are CITED inside this leaf. The norm is taken over `[Y/2, 3Y]` as in 1.9 and 5.18;
page 43 prints `[Y/2, 3Y/2]`, QUESTION 2 of the 2026-11-20 notes. -/
theorem leaf_lemma29 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A'))
    (h52 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact Prep1121LowExc.leaf_lemma29_split b hε hb E h51 h52

end LeanLab.BHP1997.DQLeaf518Split
