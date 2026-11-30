/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-families, layer 4, stacked on em0-cut layer 3
and merged with m1-split layer 2.
SPLIT of `Fable1129EM0Cut.leaf_full51_rawLower`, P0069 Baker Harman Pintz 1997, page 43
display 5.1 and page 52 "We have proved (5.1) and (5.2) for b0(m)".

`Fable1129M1Kept.rawLower_kept_identity`, PROVED in this burst, writes `rawLower` on J for
large x as a signed sum of ten kept families, Buchstab's identity 5.15 of page 50 applied
three times. This file

* defines `Full51 ε b`, display 5.1 of page 43 in the full sum form over J, summed over the
  characters other than `χ0` outside the page 19 set `excSet`. It is the exact shape of
  `Fable1129EM0Cut.leaf_full51_rawLower` with `rawLower ε` replaced by `b`. The definition is
  used because the inline statement is eleven lines and would be repeated in ten LEAFs and
  three glue lemmas;
* PROVES the glue `full51_add`, `full51_neg`, `full51_congr`: display 5.1 in that form is
  closed under sums, sign and equality on J for large x;
* states one LEAF per kept family, each citing the lemma the paper uses for it;
* PROVES `leaf_full51_rawLower_of_families` with the exact type of
  `Fable1129EM0Cut.leaf_full51_rawLower` from the ten LEAFs, the glue and the identity.

One kept family, `leaf_full51_two_prime_product`, is NOT covered by any lemma of the paper:
the products `m = p1 p2` with `p2 < p1 ≤ Z^(1/2)`. See the QUESTION in
notes/fable-20261129/BHP1997-em0-families.md.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Cut
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-! ### Display 5.1, full sum over J, off the page 19 exceptional set, and its linear glue -/

/-- P0069 Baker Harman Pintz 1997, page 43 display 5.1, for a coefficient family `b` on J with
the FULL sum over J, summed over the characters mod q other than `χ0` outside the page 19 set
`excSet`, with `Y = x^(11/20+ε)`, `T2 = Y / (q Q)` and every exponent `A'`: the exact shape of
`Fable1129EM0Cut.leaf_full51_rawLower` with `rawLower ε` replaced by `b`. -/
def Full51 (ε : ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
    1 ≤ q → q ≤ sieveQ ε x →
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
      ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            (b x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A')

/-- Pages 43 and 52: display 5.1 in the full sum form off `excSet` is closed under sums of
coefficient families. Full sum analogue of `Fable1129EM0Count.prefix51_add` and of
`Fable1129M1Kept.prefix52_add`. PROVED. -/
theorem full51_add {ε : ℝ} {b1 b2 : ℝ → ℕ → ℝ} (h1 : Full51 ε b1) (h2 : Full51 ε b2) :
    Full51 ε (fun x m => b1 x m + b2 x m) := by
  intro A' hA'
  obtain ⟨Cu, hCu⟩ := h1 A' hA'
  obtain ⟨Cv, hCv⟩ := h2 A' hA'
  refine ⟨max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))), fun x hx q hq1 hq2 => ?_⟩
  have hxu : Cu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxv : Cv ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCC : 2 * (|Cu| + |Cv|) ≤ max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hIu := hCu x hxu q hq1 hq2
  have hIv := hCv x hxv q hq1 hq2
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have habs : Cu + Cv ≤ |Cu| + |Cv| := add_le_add (le_abs_self _) (le_abs_self _)
  have hs : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    have h := (Finset.mem_Ioc.mp hm).1
    exact (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  have hpt := fun χ : DirichletCharacter ℂ q =>
    prefix_int_add (rightInterval ε x) hs q χ (b1 x) (b2 x) (fun m => b1 x m + b2 x m)
      (fun m _ => rfl) hk hY.le
  have hS1 := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
    excSet ε x q).filter (· ≠ 1)) => hpt χ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS1
  refine hS1.trans ?_
  calc _ ≤ 2 * (Cu * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) +
        2 * (Cv * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by linarith
    _ = (2 * (Cu + Cv)) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
    _ ≤ max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))) *
        ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by ring

/-- Pages 43 and 52: display 5.1 in the full sum form off `excSet` is unchanged when the
coefficients change sign. Full sum analogue of `Fable1129EM0Count.prefix51_neg` and of
`Fable1129M1Kept.prefix52_neg`. PROVED. -/
theorem full51_neg {ε : ℝ} {b : ℝ → ℕ → ℝ} (h : Full51 ε b) :
    Full51 ε (fun x m => -b x m) := by
  intro A' hA'
  obtain ⟨C, hC⟩ := h A' hA'
  refine ⟨C, fun x hx q hq1 hq2 => le_of_eq_of_le ?_ (hC x hx q hq1 hq2)⟩
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  congr 1
  funext t
  simp only [Complex.ofReal_neg, neg_mul, neg_div, Finset.sum_neg_distrib, norm_neg]

/-- Pages 43 and 52: display 5.1 in the full sum form off `excSet` only sees the coefficients
on J for large x. Full sum analogue of `Fable1129M1Kept.prefix52_congr`. Used to pass from the
signed sum of kept families of 5.15 to `rawLower`. PROVED. -/
theorem full51_congr {ε : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Full51 ε b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Full51 ε b' := by
  intro A' hA'
  obtain ⟨C, hC⟩ := h A' hA'
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq1 hq2 => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have e : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun χ t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq1 hq2).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A') := by
    have := Real.rpow_nonneg (Real.log_nonneg hx0) (-A')
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hK0

/-! ### The ten kept families of 5.15, display 5.1

Each LEAF below is the display 5.1 half of the lemma whose display 5.2 half is the LEAF of the
same family in Fable1129M1Kept.lean. The paper's Lemmas 33, 34 and 35 conclude both displays:
page 48 Lemma 33 "then (5.1), (5.2) hold with G = LMN", page 49 Lemma 34 "Then (5.1) and (5.2)
hold." and page 50 Lemma 35 "Then (5.1) and (5.2) hold."; page 51 at display 5.16 "We shall
show that (5.1) and (5.2) hold". The three lemma lines were read on the page images. Truth by hand at `q = 1`: the only character is
`χ0`, the sum over characters is empty and the right side is not negative for `C ≥ 0` and
`x ≥ 1`. At `q = sieveQ ε x`: `T2 = Y / Q^2`, the top of the range of q in Lemmas 33 to 35. -/

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of `n = 1`, "Then (5.1) and (5.2) hold.":
display 5.1 of page 43, full sum over J, off `excSet`, for the first term `ψ(m, Z^c1)` of 5.15
on page 50. P0069 Baker Harman Pintz 1997. Class HARD. Display 5.2 twin:
`Fable1129M1Kept.leaf_kept_sieve`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of primes `Z^c1 ≤ n ≤ Z^(1/2)`: display 5.1
of page 43, full sum over J, off `excSet`, for the second sum `Σ_{p1 n2 = m} ψ(n2, Z^c1)` of
5.15 on page 50. P0069 Baker Harman Pintz 1997. Class HARD. Here `n ≤ 2 Y^(1/2)` is below the
Lemma 34 bound `Y^(1/2 + θ2/4 - 2ε)`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (oneSieve ε) := by
  sorry

/-- LEAF: page 48 Lemma 33, regions R, P1, P2, "then (5.1), (5.2) hold with G = LMN": display 5.1
of page 43, full sum over J, off `excSet`, for the part of the third sum of 5.15 with
`(β1, β2)` in `upperPairRegion` and outside D. P0069 Baker Harman Pintz 1997. Class HARD.
G = LMN with M, N the two prime polynomials. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_two_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q1, "Then (5.1) and (5.2) hold.": display 5.1 of page 43,
full sum over J, off `excSet`, for the part of the third sum of 5.15 with `(β1, β2)` in Q1,
outside D, R, P1, P2. P0069 Baker Harman Pintz 1997. Class HARD. The paper decomposes n3 by
Lemma 34 and applies Lemma 33 with P1. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_two_lemma35_Q1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      regionQ1 ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q2 in the repaired form of F-5023: display 5.1 of
page 43, full sum over J, off `excSet`, for the part of the third sum of 5.15 with `(β1, β2)`
in Q2, outside D, R, P1, P2, Q1. P0069 Baker Harman Pintz 1997. Class HARD. The paper
decomposes n3 by Lemma 34 and applies Lemma 33 with P2. CONDITIONAL on the cited Theorem 4 and
Lemma 9. -/
theorem leaf_full51_two_lemma35_Q2 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- LEAF: NOT COVERED by a lemma of P0069, QUESTION. Display 5.1 of page 43, full sum over J,
off `excSet`, for the part of the third sum of 5.15 with `β1 + 2 β2 > 1`. On J for large x
these are the products `m = p1 p2` of two primes, `p2 < p1 ≤ Z^(1/2)`, cofactor 1. Class HARD.
The printed 5.15 has `p1 < Y^(1/2)` and no such term; an independent falsifier of this burst
confirmed that no lemma of the paper covers the family. Not refuted; needed for the lab
`rawLower`. Display 5.2 twin: `Fable1129M1Kept.leaf_kept_two_prime_product`. -/
theorem leaf_full51_two_prime_product (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2`, `(β1, β2)` in D, and page 51
"we may decompose once to get p1 p2 p3 n4": display 5.1 of page 43, full sum over J, off
`excSet`, for `Σ ψ(n3, Z^c1)` over D. P0069 Baker Harman Pintz 1997. Class HARD. CONDITIONAL
on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_D_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2 p3`, and page 51 "We may
decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε)": display 5.1 of page 43, full sum over
J, off `excSet`, for `Σ ψ(n4, Z^c1)` over that part of D. P0069 Baker Harman Pintz 1997. Class
HARD. Base Z gives `n ≤ Z^(1/2 + θ2/4 - 2ε)`, a constant factor above the printed bound.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_D_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  sorry

/-- LEAF: page 51 display 5.16 with Lemma 33, "We shall show that (5.1) and (5.2) hold":
display 5.1 of page 43, full sum over J, off `excSet`, for `Σ_{p1 p2 p3 n4 = m} ψ(n4, p3)`
over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`. P0069 Baker Harman Pintz 1997. Class HARD.
Lemma 33 with `|4 β4 + β3 - 2| ≤ θ2 - ε`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full51_D_three_516 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  sorry

/-- LEAF: page 51 "Lemma 33 applies to no grouping" read on the complement of E4, with page 48
Lemma 33: display 5.1 of page 43, full sum over J, off `excSet`, for
`Σ_{p1 p2 p3 p4 n5 = m} ψ(n5, p4)` over D with `p1 p2 p3 ≤ Z^(1/2 + θ2/4 - 2ε)` and a grouping
in `lowerFourCovered`. P0069 Baker Harman Pintz 1997. Class HARD. CONDITIONAL on the cited
Theorem 4 and Lemma 9. -/
theorem leaf_full51_D_four_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  sorry

/-! ### The assembly -/

/-- P0069 pages 48 to 52, "We have proved (5.1) and (5.2) for b0(m)": display 5.1 of page 43
for the raw `rawLower`, full sum over J, off `excSet`, with the exact type of
`Fable1129EM0Cut.leaf_full51_rawLower`. PROVED from `Fable1129M1Kept.rawLower_kept_identity`
and the ten family LEAFs by `full51_add`, `full51_neg`, `full51_congr`. No sorry of its own;
CONDITIONAL ON the ten family LEAFs. -/
theorem leaf_full51_rawLower_of_families (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (rawLower ε) := by
  have h0 := leaf_full51_sieve h4 h9 hε hε8
  have h1 := full51_neg (leaf_full51_prime_sieve h4 h9 hε hε8)
  have h2 := leaf_full51_two_lemma33 h4 h9 hε hε8
  have h3 := leaf_full51_two_lemma35_Q1 h4 h9 hε hε8
  have h4' := leaf_full51_two_lemma35_Q2 h4 h9 hε hε8
  have h5 := leaf_full51_two_prime_product h4 h9 hε hε8
  have h6 := leaf_full51_D_sieve h4 h9 hε hε8
  have h7 := full51_neg (leaf_full51_D_three_sieve h4 h9 hε hε8)
  have h8 := full51_neg (leaf_full51_D_three_516 h4 h9 hε hε8)
  have h9' := leaf_full51_D_four_lemma33 h4 h9 hε hε8
  have hsum := full51_add (full51_add (full51_add (full51_add (full51_add
    (full51_add (full51_add (full51_add (full51_add h0 h1) h2) h3) h4') h5) h6) h7) h8) h9'
  obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
  refine full51_congr hsum ⟨X, fun x hx m hm => ?_⟩
  have := hX x hx m hm
  linarith

/-- The assembly has exactly the type of the layer 3 LEAF. -/
example : type_of% @leaf_full51_rawLower_of_families =
    type_of% @Fable1129EM0Cut.leaf_full51_rawLower := rfl

end LeanLab.BHP1997.Fable1129EM0Families
