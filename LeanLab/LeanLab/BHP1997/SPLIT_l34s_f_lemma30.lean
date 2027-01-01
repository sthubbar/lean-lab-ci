/-
Recut 2027-01-01 of this file. The Lemma 34 f-part input of Prep1122Lemma34Split51 is split into
three LEAFs, one per sub-range of the divisor cut of the coefficient n:
n ≤ Y^(1/2), Y^(1/2) < n ≤ Y^(1/2+d) and Y^(1/2+d) < n ≤ Y^(1/2+2d), with d the quarter margin
(2 * (1/16 - 1/10^5)) / 8 - ε and Y = x^(11/20+ε). The assembly theorem `l34s_f_lemma30_split`
proves the exact statement of that input from the three leaves and the union step `l34s_add` of
Prep1122Lemma34Split51, for x ≥ 1 by the ternary divisor cut.
The earlier version of this file proved the assembly through one shared leaf of
SPLIT_l34s_gs_lemma30; that route is replaced by the three leaves below. `l34s_zero51` is kept
with its statement unchanged.
No definition, abbrev, structure, instance or notation is added; no existing statement changes.
The input leaf in Prep1122Lemma34Split51 keeps its own sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Page 43: 5.1 with the page 19 set E and its size holds for the zero coefficient, with E
empty. PROVED. -/
theorem l34s_zero51 (ε : ℝ) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (((fun (_ : ℝ) (_ : ℕ) => (0 : ℝ)) x m : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ _ => ∅, fun A _ A' _ => ⟨3, fun x hx q _ _ => ⟨?_, ?_⟩⟩⟩
  · have hl : 0 < Real.log x := Real.log_pos (by linarith)
    simp only [Finset.card_empty, Nat.cast_zero]
    have := Real.rpow_pos_of_pos hl (-2 * A)
    have := Real.rpow_nonneg (Nat.cast_nonneg q) (1 / 2 : ℝ)
    positivity
  · have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 := Real.rpow_pos_of_pos hl (-A')
    have h2 := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) (11 / 20 + ε)
    simp only [Complex.ofReal_zero, zero_mul, zero_div, Finset.sum_const_zero, norm_zero]
    norm_num
    positivity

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
  sorry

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
  sorry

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
  sorry
/-- Page 43, 5.1 with the page 19 set E and its size: the f-part input of Lemma 34, exactly the
statement of that input. Proved from the three LEAFs below and `l34s_add` of
Prep1122Lemma34Split51: the f-part coefficient splits as low + mid + high over the ternary
divisor cut, and `l34s_add` passes 5.1 through each binary step. CONDITIONAL on Theorem 4 and
Lemma 9. -/
theorem l34s_f_lemma30_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have hbound : (1 / 10 ^ 8 : ℝ) ≤ (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 := by norm_num
  have h12 := l34s_add (ε := ε)
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => (∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) +
      ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    ⟨1, fun x _ m _ => rfl⟩
    (l34s_f_lemma30_low h4 h9 hε hε8 a ha) (l34s_f_lemma30_mid h4 h9 hε hε8 a ha)
  refine l34s_add (ε := ε) _ (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) _
    ⟨1, fun x hx m _ => ?_⟩ h12 (l34s_f_lemma30_high h4 h9 hε hε8 a ha)
  show (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) =
    ((∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
      + (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
    + (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hlo : (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hbound, hε])
  have hmd : (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hbound, hε])
  have hset1 : m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) =
      m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)
      · exact Or.inl ⟨hnS, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, h⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h.trans hlo⟩
      · exact ⟨hnS, h2⟩
  have hset2 : m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) =
      m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)
      · exact Or.inl ⟨hnS, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, h⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h.trans hmd⟩
      · exact ⟨hnS, h2⟩
  have hd1 : Disjoint
      (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2)
  have hd2 : Disjoint
      (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2)
  rw [hset2, Finset.sum_union hd2, hset1, Finset.sum_union hd1]
end LeanLab.BHP1997.DecompC165d
