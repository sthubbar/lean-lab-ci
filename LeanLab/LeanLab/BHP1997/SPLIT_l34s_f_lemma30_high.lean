/-
Split of the top sub-range Lemma 34 f-part input over the ternary divisor cut.
The divisors n of m with Y^(1/2+d) < n <= Y^(1/2+2d), where Y = x^(11/20+eps)
and d = (2 * (1/16 - 1/10^5))/8 - eps, are split into two adjacent exponent bands
at the midpoint exponent 1/2 + 3*(2*(1/16 - 1/10^5))/16 - 3*eps/2.
The assembly theorem l34s_f_lemma30_high_split is proved from the two band leaves
using l34s_add of Lemma34Glue51 once.
No definition, abbrev, structure, instance or notation is added.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l34s_f_lemma30_leaves

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: divisor band estimate for the top sub-range, lower band: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε),
the first half of the top sub-range of the Lemma 30 application. CONDITIONAL on Theorem 4 and
Lemma 9. HARD. -/
theorem l34s_f_lemma30_high_lower (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let keep : ℝ → ℕ → Prop := fun x n =>
    (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep (by
    intro x n hx hk
    have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith [hε])
    calc (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
          (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) := hk.2
      _ ≤ (x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hε, hε8]))
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq1 hq2 => ?_⟩
  obtain ⟨hcard, hint⟩ := hC x hx q hq1 hq2
  refine ⟨hcard, ?_⟩
  have hdec : ∀ m : ℕ,
      @Finset.filter ℕ (keep x) (fun a => Classical.propDecidable (keep x a)) m.divisors =
      m.divisors.filter (keep x) := by
    intro m
    exact Finset.filter_congr_decidable m.divisors (keep x) _
  have hfilter : ∀ m : ℕ,
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)) =
      m.divisors.filter (keep x) := by
    intro m
    refine Finset.filter_congr (fun n _ => ?_)
    simp only [keep]
  simpa only [hfilter, hdec] using hint

/-- LEAF: divisor band estimate for the top sub-range, upper band: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε),
the second half of the top sub-range of the Lemma 30 application. CONDITIONAL on Theorem 4 and
Lemma 9. HARD. -/
theorem l34s_f_lemma30_high_upper (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let keep : ℝ → ℕ → Prop := fun x n =>
    (x ^ (11 / 20 + ε)) ^
        (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep (by
    intro x n hx hk
    exact hk.2)
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq1 hq2 => ?_⟩
  obtain ⟨hcard, hint⟩ := hC x hx q hq1 hq2
  refine ⟨hcard, ?_⟩
  have hdec : ∀ m : ℕ,
      @Finset.filter ℕ (keep x) (fun a => Classical.propDecidable (keep x a)) m.divisors =
      m.divisors.filter (keep x) := by
    intro m
    exact Finset.filter_congr_decidable m.divisors (keep x) _
  have hfilter : ∀ m : ℕ,
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^
        (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) =
      m.divisors.filter (keep x) := by
    intro m
    refine Finset.filter_congr (fun n _ => ?_)
    simp only [keep]
  simpa only [hfilter, hdec] using hint

/-- Assembly of the top sub-range Lemma 34 f-part input from the two band leaves using l34s_add
to combine the sums over the disjoint divisor bands into the sum over divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε). -/
theorem l34s_f_lemma30_high_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  refine l34s_add (ε := ε)
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    ⟨1, fun x hx m _ => ?_⟩
    (l34s_f_lemma30_high_lower h4 h9 hε hε8 a ha)
    (l34s_f_lemma30_high_upper h4 h9 hε hε8 a ha)
  show (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) =
    ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
      + (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith [hε])
  have hlo : (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hε, hε8])
  have hmd : (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hε, hε8])
  have hset : m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) =
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, h1, h2⟩
      by_cases h : (n : ℝ) ≤
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)
      · exact Or.inl ⟨hnS, h1, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, h2⟩
    · rintro (⟨hnS, h1, h2⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h1, h2.trans hmd⟩
      · exact ⟨hnS, lt_of_le_of_lt hlo h1, h2⟩
  have hd : Disjoint
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + 3 * (2 * (1 / 16 - 1 / 10 ^ 5)) / 16 - 3 / 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2.2)
  rw [hset, Finset.sum_union hd]
end LeanLab.BHP1997.DecompC165d
