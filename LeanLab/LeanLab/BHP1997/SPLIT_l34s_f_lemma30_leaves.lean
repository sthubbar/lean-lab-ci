/-
P0069 page 49, proof of Lemma 34, the Lemma 30 input for the f-part.
Three LEAFs splitting the f-part coefficient over the ternary divisor cut of the
coefficient index n. Moved here from the existing file SPLIT_l34s_f_lemma30.lean
by the OMOS-fix branch repair so that the existing file gains no sorry; the
assembly theorem l34s_f_lemma30_split there is proved from these three leaves
and l34s_add of Lemma34Glue51.
No definition, abbrev, structure, instance or notation is added.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51
import LeanLab.BHP1997.Lemma30Task988

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: page 49, proof of Lemma 34, the Lemma 30 input for the f-part, low sub-range: divisors
n of m with (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ). The Lemma 30 application is applied to
each dyadic block n ~ N with N at most Y^(1/2), where the 5.5 exponent is smallest. The statement
has the shape of 5.1 with the page 19 set E and its size. CONDITIONAL on Theorem 4 and Lemma 9.
HARD. -/
theorem l34s_f_lemma30_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  refine lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha
    (fun x n => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)) ?_
  intro x n hx hn
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))

set_option maxHeartbeats 350000 in
/-- LEAF: page 49, proof of Lemma 34, the Lemma 30 input for the f-part, middle sub-range:
divisors n of m with (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε). The Lemma 30
application is applied to each dyadic block n ~ N in this sub-range, in the middle of the 5.5
exponent. The statement has the shape of 5.1 with the page 19 set E and its size. CONDITIONAL on
Theorem 4 and Lemma 9. HARD. -/
theorem l34s_f_lemma30_mid (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) := Y x ^ (1 / 2 : ℝ) < (n : ℝ) ∧
    (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

set_option maxHeartbeats 350000 in
/-- LEAF: page 49, proof of Lemma 34, the Lemma 30 input for the f-part, top sub-range: divisors
n of m with (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε). The Lemma 30
application is applied to each dyadic block n ~ N at the edge of the 5.5 exponent, where the cut
of the coefficient is tight. The statement has the shape of 5.1 with the page 19 set E and its
size. CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem l34s_f_lemma30_high (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) := Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
    (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    exact hn.2
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

end LeanLab.BHP1997.DecompC165d
