/-
Split of the middle sub-range leaf l34s_f_lemma30_mid of the f-part input of Lemma 34
into two narrower exponent sub-ranges. The assembly theorem l34s_f_lemma30_mid_split
proves the exact statement of l34s_f_lemma30_mid from the two new leaves and l34s_add
of Lemma34Glue51, for x ≥ 1 by the ternary divisor cut.
No definition, abbrev, structure, instance or notation is added.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l34s_f_lemma30_leaves

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: lower half of the middle sub-range leaf for the f-part: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2). The Lemma 30
application is applied to each dyadic block n ~ N in the lower half of the middle exponent band.
The statement has the shape of 5.1 with the page 19 set E and its size. CONDITIONAL on
Theorem 4 and Lemma 9.
The existing fixed-cutoff estimate supplies this band. -/
theorem l34s_f_lemma30_mid_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) :=
    (Y x) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
      (n : ℝ) ≤ (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

/-- LEAF: upper half of the middle sub-range leaf for the f-part: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε). The Lemma 30
application is applied to each dyadic block n ~ N in the upper half of the middle exponent
band. The statement has the shape of 5.1 with the page 19 set E and its size. CONDITIONAL on
Theorem 4 and Lemma 9.
The existing fixed-cutoff estimate supplies this band. -/
theorem l34s_f_lemma30_mid_high (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) :=
    (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
      (n : ℝ) ≤ (Y x) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

/-- Assembly of the middle sub-range leaf from its two half-band LEAFs through l34s_add: the
divisor filter of the middle band is the disjoint union of the lower and upper half filters
for x ≥ 1, and l34s_add passes the 5.1 bound through the binary sum. CONDITIONAL on Theorem 4
and Lemma 9. -/
theorem l34s_f_lemma30_mid_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  refine l34s_add (ε := ε)
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    ⟨1, fun x hx m _ => ?_⟩
    (l34s_f_lemma30_mid_low h4 h9 hε hε8 a ha)
    (l34s_f_lemma30_mid_high h4 h9 hε hε8 a ha)
  show (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) =
    (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) +
    (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
  have hC : (1 / 10 ^ 8 : ℝ) ≤ (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 := by norm_num
  have hexp1 : (1 / 2 : ℝ) ≤
      1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2 := by
    linarith [hC, hε8, hε]
  have hexp2 : 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2 ≤
      1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε := by
    linarith [hC, hε8, hε]
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hlo : (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hY hexp1
  have hmid : (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hY hexp2
  have hset : m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) =
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)) ∪
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, h1, h2⟩
      by_cases h : (n : ℝ) ≤
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)
      · exact Or.inl ⟨hnS, h1, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, h2⟩
    · rintro (⟨hnS, h1, h2⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h1, h2.trans hmid⟩
      · exact ⟨hnS, lt_of_le_of_lt hlo h1, h2⟩
  have hd : Disjoint
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - ε / 2) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2.2)
  rw [hset, Finset.sum_union hd]

end LeanLab.BHP1997.DecompC165d
