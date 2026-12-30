/-
Split of leaf_full_D_four_lemma33 of Fable1129M1KeptFull.

The four prime sum over the region D with a grouping in lowerFourCovered is
split by the grouping alternative: first the four covered triples, then the
four ordered pair regions of a sum of three exponents with the fourth.
Two private lemmas on fourSum and the full-sum display bound addition and
congruence assemble the five LEAFs into the exact parent statement.
No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.Fable1129M1KeptFull
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- A real if-then-else with the same then and else branches respects a
propositional equivalence of its conditions. -/
private theorem split_D_four_ite_congr_x4q7 {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (v : ℝ) : (if p then v else 0) = (if q then v else 0) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

/-- fourSum only depends on its predicate pointwise. -/
private theorem split_D_four_predicate_congr_x4q7 {P Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ a b c d, P a b c d ↔ Q a b c d) (ε x : ℝ) (m : ℕ) :
    fourSum P ε x m = fourSum Q ε x m := by
  unfold fourSum
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  refine Finset.sum_congr rfl fun p4 _ => ?_
  have hpq := h (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  refine split_D_four_ite_congr_x4q7 ?_ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpq.mp h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpq.mpr h9⟩

/-- fiveSum partition: the union of eight predicates on four real variables,
cut into the four-triple block and four mutually exclusive pair-region cases,
decomposes fourSum into the right-associated sum of five fourSums. -/
private theorem split_D_four_cover5_x4q7
    (B d1 d2 d3 d4 d5 d6 d7 d8 : ℝ → ℝ → ℝ → ℝ → Prop)
    (ε x : ℝ) (m : ℕ) :
    fourSum (fun a b c d => B a b c d ∧
      ((d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∨
        (d5 a b c d ∨ d6 a b c d ∨ d7 a b c d ∨ d8 a b c d))) ε x m =
    fourSum (fun a b c d => B a b c d ∧
      (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d)) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧ d5 a b c d) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ d6 a b c d) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ ¬ d6 a b c d ∧ d7 a b c d) ε x m +
    fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ ¬ d6 a b c d ∧ ¬ d7 a b c d ∧ d8 a b c d) ε x m))) := by
  unfold fourSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  refine Finset.sum_congr rfl fun p4 _ => ?_
  by_cases hD : (d1 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d2 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d3 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d4 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4))
  <;> by_cases h5 : d5 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h6 : d6 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h7 : d7 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h8 : d8 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> simp [hD, h5, h6, h7, h8]

/-- Full52 is closed under sums of coefficient families, for any fixed cut
parameter kappa: the same proof as the prefix and cut-one forms, with the
lower end exp(kappa * L^(1/3)) carried through unchanged. -/
private theorem split_full52_add_x4q7 {ε κ : ℝ} {b1 b2 : ℝ → ℕ → ℝ}
    (h1 : Full52 ε κ b1) (h2 : Full52 ε κ b2) :
    Full52 ε κ (fun x m => b1 x m + b2 x m) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := h1 A hA
  obtain ⟨C2, hC2⟩ := h2 A hA
  refine ⟨max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)), fun x hx q hq hqs => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 2 * |C1| + 2 * |C2| ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  have e1 := hC1 x hx1 q hq hqs
  have e2 := hC2 x hx2 q hq hqs
  set χ := (1 : DirichletCharacter ℂ q)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, ((b1 x m + b2 x m : ℝ) : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, ((b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q)) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    Finset.sum_congr rfl fun m _ => by push_cast; ring
  simp_rw [e]
  have hRHS : 2 * C1 * K + 2 * C2 * K ≤
      max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K := by
    have h3 : 2 * C1 + 2 * C2 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) := by
      have := le_abs_self C1; have := le_abs_self C2; linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hK0]
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  rw [hmulK] at e1 e2 ⊢
  by_cases hTY : Real.exp (κ * Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have ia := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT (a := -x ^ (11 / 20 + ε))
      (d := -Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have ib := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT hTY
    try simp only at ia ib
    linarith
  · push_neg at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ t in d..a, ‖∑ m ∈ rightInterval ε x,
          c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) :=
        intervalIntegral.integral_nonneg hda fun t _ => by positivity
      linarith
    have ha := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    try simp only at ha hb
    have : 0 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K :=
      mul_nonneg (le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _))) hK0
    linarith

/-- Full52 only sees the coefficients on J for large x. -/
private theorem split_full52_congr_x4q7 {ε κ : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Full52 ε κ b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Full52 ε κ b' := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq hqs => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : |C| ≤ max (max C X) (max 1 |C|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq hqs).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  have h3 : C ≤ max (max C X) (max 1 |C|) := (le_abs_self C).trans hCc
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 hK0

/-- LEAF: the case where at least one of the four triples among the four
exponents is covered by a two-prime grouping of upperPrimeCovered. -/
theorem leaf_full_D_four_prime_covered_x4q7 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d)) ε) := by
  sorry

/-- LEAF: the case where no triple is covered by a two-prime grouping and the
first ordered pair region, the sum a+b+c paired with d, covers the quadruple. -/
theorem leaf_full_D_four_pair_sum_abc_x4q7 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      upperPairRegion ε (a+b+c) d) ε) := by
  sorry

/-- LEAF: the case where the previous cover tests fail and the second ordered
pair region, the sum a+b+d paired with c, covers the quadruple. -/
theorem leaf_full_D_four_pair_sum_abd_x4q7 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      upperPairRegion ε (a+b+d) c) ε) := by
  sorry

/-- LEAF: the case where the earlier cover tests fail and the third ordered
pair region, the sum a+c+d paired with b, covers the quadruple. -/
theorem leaf_full_D_four_pair_sum_acd_x4q7 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      ¬ upperPairRegion ε (a+b+d) c ∧
      upperPairRegion ε (a+c+d) b) ε) := by
  sorry

/-- LEAF: the case where the earlier cover tests fail and the fourth ordered
pair region, the sum b+c+d paired with a, covers the quadruple. -/
theorem leaf_full_D_four_pair_sum_bcd_x4q7 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      ¬ upperPairRegion ε (a+b+d) c ∧
      ¬ upperPairRegion ε (a+c+d) b ∧
      upperPairRegion ε (b+c+d) a) ε) := by
  sorry

theorem leaf_full_D_four_lemma33_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  have h1 := leaf_full_D_four_prime_covered_x4q7 h4 h9 hε hε8
  have h2 := leaf_full_D_four_pair_sum_abc_x4q7 h4 h9 hε hε8
  have h3 := leaf_full_D_four_pair_sum_abd_x4q7 h4 h9 hε hε8
  have h4' := leaf_full_D_four_pair_sum_acd_x4q7 h4 h9 hε hε8
  have h5 := leaf_full_D_four_pair_sum_bcd_x4q7 h4 h9 hε hε8
  have hsum := split_full52_add_x4q7 h1 (split_full52_add_x4q7 h2 (split_full52_add_x4q7 h3
    (split_full52_add_x4q7 h4' h5)))
  refine split_full52_congr_x4q7 hsum ⟨1, fun x hx m hm => ?_⟩
  let B : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d =>
    pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d
  let d1 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a b c
  let d2 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a b d
  let d3 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a c d
  let d4 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε b c d
  let d5 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+b+c) d
  let d6 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+b+d) c
  let d7 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+c+d) b
  let d8 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (b+c+d) a
  have htarget : fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε x m =
      fourSum (fun a b c d => B a b c d ∧
        ((d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∨
          (d5 a b c d ∨ d6 a b c d ∨ d7 a b c d ∨ d8 a b c d))) ε x m := by
    refine split_D_four_predicate_congr_x4q7 (fun a b c d => ?_) ε x m
    simp only [B, d1, d2, d3, d4, d5, d6, d7, d8, lowerFourCovered]
    tauto
  have hcover := split_D_four_cover5_x4q7 B d1 d2 d3 d4 d5 d6 d7 d8 ε x m
  rw [htarget]
  exact hcover.symm

end LeanLab.BHP1997.Fable1129M1KeptFull
