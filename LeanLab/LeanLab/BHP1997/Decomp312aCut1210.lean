/-
P0069, Baker Harman Pintz 1997, pages 24 to 41. Design queue Q9, run
20261210T1126Z-17963-lean. RE-CUT of the sealed Decomp312a.lower_mean_value_supply.
The earlier cut in DQ7Decisions keeps c0 and b free inside one existential leaf, and its
completeness theorem shows that leaf is the sealed claim again, so it is not smaller.
Here c0 is fixed to the printed lower minorant a0 of pages 32 and 33, zeroed at k equal
to 0, and b is fixed to its tapered Moebius truncation of page 26. Only the data the paper
does not print stay existential, in one leaf: the step cutoff w, the depth 4 discard D4,
which must lie inside the printed regions Gamma and Delta j of Regions1209, the discarded
C6 data D6 and z6, and the truncation exponent g.
Leaves, each OPEN with sorry:
  1. leaf_minorant_le_prime_on_I, pages 32 and 33, a0 at most the prime indicator on I.
  2. leaf_lower_divisor_bounds, page 32 display 4.25 and page 26, divisor bounds.
  3. leaf_truncation_411_412, page 26 displays 4.11 and 4.12, L1 truncation error on I.
  4. leaf_lower_data_page33_41, page 33 Siegel Walfisz density with the page 41 numerics
     and display 4.1 of page 24 for the same unprinted data; these two share D6, so they
     stay one leaf.
Leaves 1 to 3 are universal over all data. Faithfulness note: in the paper the Moebius
truncation acts on the inner psi factors of a0, Lemma 12; here it acts on the outer sift
of section4SiftedFamily, which is the sift the sealed statement fixes.
NOT BUILT: no Lean toolchain on the PC.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.Regions1209
import LeanLab.BHP1997.Decomp528a

namespace LeanLab.BHP1997.Decomp312aCut1210
open Classical DecompC165b Decomp312c Decomp312a
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Regions1209

/-- P0069 pages 26 to 41, the data the paper does not print: the lower cutoff w of the
further Buchstab steps, the depth 4 discard D4, the discarded C6 data D6 and z6, and
the Moebius truncation exponent g. AI wrote the Lean code. Goldbach is open. -/
structure LowerData1210 where
  w : ℝ
  D4 : (Fin 4 → ℝ) → Prop
  D6 : (Fin 6 → ℝ) → Prop
  z6 : (Fin 7 → ℕ) → Fin 7 → ℝ
  g : ℝ

/-- P0069 pages 33 to 41, the printed constraint on the data: every discarded C4 is a
standard path over Gamma or Delta j, and the truncation exponent is positive.
AI wrote the Lean code. Goldbach is open. -/
def PrintedData1210 (d : LowerData1210) : Prop :=
  (∀ a : Fin 4 → ℝ, d.D4 a → lowerDiscard4 d.w a) ∧ 0 < d.g

/-- P0069 pages 32 and 33, the coefficient c0 of the lower sifted family: the minorant
a0 with discard data d, set to 0 at k equal to 0.
AI wrote the Lean code. Goldbach is open. -/
noncomputable def lowerC0 (d : LowerData1210) (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else lowerMinorant d.D4 lowerCut4 d.D6 d.z6 x k

/-- P0069 page 26, the auxiliary family b: c0 times the Moebius truncation at x to the
power g of the sift at exp of log x to the 9/10, with the endpoint taper of Decomp528a.
AI wrote the Lean code. Goldbach is open. -/
noncomputable def lowerAux (d : LowerData1210) (x : ℝ) (k : ℕ) : ℝ :=
  Decomp528a.taper x (k : ℝ) *
    (lowerC0 d x k *
      truncatedMobiusWeight k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ d.g))

/-- LEAF 1. P0069 pages 32 and 33, a0 at most the prime indicator: on I the sifted
minorant is at most the prime indicator, for every discard data. OPEN.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_minorant_le_prime_on_I (d : LowerData1210) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε < 1 / 10) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ k ∈ leftInterval ε x,
        section4SiftedFamily (lowerC0 d) x k ≤ Decomp132.primeWeight k := by
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [Decomp528a.short_width_eventually (show ε < 9 / 20 by linarith),
    Filter.eventually_ge_atTop (4 : ℝ)] with x hwidth hx k hk
  have hk' := Finset.mem_Ioc.mp hk
  have hkpos : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hkpos).mp hk'.1
  have hhi := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hk'.2
  have hk2 : 2 ≤ k := by
    have h : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  unfold section4SiftedFamily siftedWeight
  split_ifs
  · simpa only [mul_one, lowerC0, ite_eq_right hkpos] using
      lowerMinorant_le_primeWeight d.D4 lowerCut4 d.D6 d.z6 hk2 hhi
  · rw [mul_zero]
    unfold Decomp132.primeWeight
    split_ifs <;> norm_num

/-- LEAF 2. P0069 page 32 display 4.25 and page 26, the divisor bounds with exponent 8
for the sifted minorant and for the tapered truncated family, for every discard data.
OPEN. AI wrote the Lean code. Goldbach is open. -/
theorem leaf_lower_divisor_bounds (d : LowerData1210) :
    (∃ C : ℝ, ∀ x k, |section4SiftedFamily (lowerC0 d) x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ (8 : ℝ)) ∧
    (∃ C : ℝ, ∀ x k, |lowerAux d x k| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ (8 : ℝ)) := by
  sorry

/-- LEAF 3. P0069 page 26, displays 4.11 and 4.12: the Moebius truncation at x to the
power g changes the sifted minorant on I by an L1 amount with every logarithmic
saving, for every discard data and every positive g. OPEN.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_truncation_411_412 (d : LowerData1210) (hg : 0 < d.g) (ε : ℝ)
    (hε : 0 < ε) (hε10 : ε < 1 / 10) :
    ShortApproximation ε (section4SiftedFamily (lowerC0 d)) (lowerAux d) := by
  sorry

/-- LEAF 4. P0069 page 33, the Siegel Walfisz density u0 of the auxiliary family with the
page 41 bound u0 above 0.9953, and page 24 display 4.1 for it through Lemmas 13 to 27
and Theorem 4, for one choice of the unprinted data inside the printed regions. OPEN.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_lower_data_page33_41 (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ d : LowerData1210, PrintedData1210 d ∧
        ∃ u0 : ℝ, 0.9953 < u0 ∧ u0 ≤ 1 ∧
          ReferenceDensity u0 (lowerAux d) ∧ MeanValue41 ε (lowerAux d) := by
  sorry

/-- Assembly, CONDITIONAL on the four leaves: the exact statement of the sealed
Decomp312a.lower_mean_value_supply. AI wrote the Lean code. Goldbach is open. -/
theorem lower_mean_value_supply_cut1210 (h4 : Thm4.Theorem4Paper) :
    ∃ B0 η : ℝ, 0 < B0 ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (u0 : ℝ) (c0 b : ℝ → ℕ → ℝ),
        0.9953 < u0 ∧ u0 ≤ 1 ∧
        (∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
          C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        MeanValue41 ε b ∧ ReferenceDensity u0 b ∧
        ShortApproximation ε (section4SiftedFamily c0) b ∧
        ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ k ∈ leftInterval ε x, section4SiftedFamily c0 x k ≤ Decomp132.primeWeight k := by
  obtain ⟨η, hη, h⟩ := leaf_lower_data_page33_41 h4
  refine ⟨8, min η (1 / 10), by norm_num, lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη
  have hε1 : ε < η := lt_of_lt_of_le hεη (min_le_left _ _)
  have hε2 : ε < 1 / 10 := lt_of_lt_of_le hεη (min_le_right _ _)
  obtain ⟨d, hd, u0, hu0, hu1, hden, hmv⟩ := h ε hε hε1
  obtain ⟨hc, hb⟩ := leaf_lower_divisor_bounds d
  exact ⟨u0, lowerC0 d, lowerAux d, hu0, hu1, hc, hb, hmv, hden,
    leaf_truncation_411_412 d hd.2 ε hε hε2,
    leaf_minorant_le_prime_on_I d ε hε hε2⟩

/-- Twin check: the assembly has exactly the type of the sealed leaf. -/
example : type_of% @lower_mean_value_supply_cut1210 =
    type_of% @Decomp312a.lower_mean_value_supply := rfl

/-- The sealed statement, by exact of the assembly. CONDITIONAL on the four leaves.
AI wrote the Lean code. Goldbach is open. -/
theorem lower_mean_value_supply_of_cut1210 :
    type_of% @Decomp312a.lower_mean_value_supply := by
  exact lower_mean_value_supply_cut1210

end LeanLab.BHP1997.Decomp312aCut1210
