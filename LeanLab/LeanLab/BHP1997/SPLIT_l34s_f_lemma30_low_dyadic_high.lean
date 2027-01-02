/-
Split of the high dyadic band of the low sub-range Lemma 34 f-part input.
The band Y^(1/4) < n <= Y^(1/2) with Y = x^(11/20 + ε) is cut into three
consecutive sub-bands Y^(1/4) < n <= Y^(5/16), Y^(5/16) < n <= Y^(3/8)
and Y^(3/8) < n <= Y^(1/2). The assembly theorem
l34s_f_lemma30_low_dyadic_high_split is proved from the three leaves using
l34s_add of Lemma34Glue51 twice.
No definition, abbrev, structure, instance or notation is added.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l34s_f_lemma30_low

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: first sub-band of the high dyadic band: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ). This is one sub-interval inequality
of the high dyadic band estimate.
The existing fixed-cutoff estimate supplies this band. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34s_f_low_high_band_a (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) :=
    (Y x) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
      (n : ℝ) ≤ (Y x) ^ (5 / 16 : ℝ)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

/-- LEAF: middle sub-band of the high dyadic band: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ). This is one sub-interval inequality
of the high dyadic band estimate.
The existing fixed-cutoff estimate supplies this band. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34s_f_low_high_band_b (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) :=
    (Y x) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
      (n : ℝ) ≤ (Y x) ^ (3 / 8 : ℝ)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

/-- LEAF: last sub-band of the high dyadic band: divisors n of m with
(x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ). This is one sub-interval inequality
of the high dyadic band estimate.
The existing fixed-cutoff estimate supplies this band. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34s_f_low_high_band_c (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let keep (x : ℝ) (n : ℕ) :=
    (Y x) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
      (n : ℝ) ≤ (Y x) ^ (1 / 2 : ℝ)
  have hkeep (x : ℝ) (n : ℕ) (hx : 1 ≤ x) (hn : keep x n) :
      (n : ℝ) ≤ Y x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    have hY : 1 ≤ Y x := Real.one_le_rpow hx (by linarith)
    exact hn.2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num at hε8 ⊢; linarith))
  obtain ⟨E, hE⟩ := lemma34_rough_cut_of_bound h4 h9 hε hε8 a ha keep hkeep
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  simpa only [keep, Y] using hC x hx q hq hqQ

theorem l34s_f_lemma30_low_dyadic_high_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
                      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have h12 := l34s_add (ε := ε)
    (fun x m => (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
    (fun x m => (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
    (fun x m => ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) +
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
    ⟨1, fun x _ m _ => rfl⟩
    (l34s_f_low_high_band_a h4 h9 hε hε8 a ha)
    (l34s_f_low_high_band_b h4 h9 hε hε8 a ha)
  refine l34s_add (ε := ε) _ (fun x m => (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) _ ⟨1, fun x hx m _ => ?_⟩ h12
    (l34s_f_low_high_band_c h4 h9 hε hε8 a ha)
  show ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) =
    (((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) +
      ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))))
    + ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hlow : (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hmid : (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hhi : (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hquarter : (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hset12 : m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)) =
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hlo, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)
      · exact Or.inl ⟨hnS, hlo, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, hlo, h⟩ | ⟨hnS, hh, hn⟩)
      · exact ⟨hnS, hlo, h.trans hmid⟩
      · exact ⟨hnS, lt_of_le_of_lt hlow hh, hn⟩
  have hset123 : m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)) =
      m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hlo, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)
      · exact Or.inl ⟨hnS, hlo, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, hlo, h⟩ | ⟨hnS, hh, hn⟩)
      · exact ⟨hnS, hlo, h.trans hhi⟩
      · exact ⟨hnS, lt_of_le_of_lt hquarter hh, hn⟩
  have hd1 : Disjoint
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (5 / 16 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2.2)
  have hd2 : Disjoint
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 4 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (3 / 8 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2.2)
  rw [hset123, Finset.sum_union hd2, hset12, Finset.sum_union hd1]
end LeanLab.BHP1997.DecompC165d
