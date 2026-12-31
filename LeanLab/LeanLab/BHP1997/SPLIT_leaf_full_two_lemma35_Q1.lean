/-
Split of leaf_full_two_lemma35_Q1 of Fable1129M1KeptFull.

The two prime family in quadrilateral Q1 is split by the size of the exponent a
of the larger prime into three contiguous strips: a at most 3/10, 3/10 < a at
most 7/20, and 7/20 < a. The three subfamilies have pairwise disjoint
predicates whose union is the Q1 family, each is strictly smaller than the
parent, and each is stated in the Full52 form. Two private lemmas on twoSum
and two private lemmas on Full52 assemble the three LEAFs into the exact parent
statement. No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.Fable1129M1KeptFull
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- twoSum only depends on its predicate pointwise. -/
private theorem split_q1_twoSum_predicate_congr_m4x9
    {P Q : ℝ → ℝ → Prop} (h : ∀ a b, P a b ↔ Q a b) (ε x : ℝ) (m : ℕ) :
    twoSum P ε x m = twoSum Q ε x m := by
  unfold twoSum
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  have hpq := h (expo ε x p1) (expo ε x p2)
  have hc : (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        P (expo ε x p1) (expo ε x p2)) ↔
      (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := by tauto
  by_cases h1 : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)
  · have h2 : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2) := hc.mp h1
    simp [h1, h2]
  · have h2 : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := fun hh => h1 (hc.mpr hh)
    simp [h1, h2]

/-- twoSum is additive over pointwise disjoint predicates. -/
private theorem split_q1_twoSum_add_m4x9 {ε x : ℝ} {m : ℕ}
    {P Q : ℝ → ℝ → Prop} (hdisj : ∀ a b, ¬(P a b ∧ Q a b)) :
    twoSum (fun a b => P a b ∨ Q a b) ε x m =
      twoSum P ε x m + twoSum Q ε x m := by
  unfold twoSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  have hpq := hdisj (expo ε x p1) (expo ε x p2)
  by_cases hB : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m
  · by_cases hP : P (expo ε x p1) (expo ε x p2)
    · have hQ : ¬ Q (expo ε x p1) (expo ε x p2) := fun hq => hpq ⟨hP, hq⟩
      simp [hB, hP, hQ]
    · by_cases hQ : Q (expo ε x p1) (expo ε x p2)
      · simp [hB, hP, hQ]
      · simp [hB, hP, hQ]
  · have hnotOr : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        (P (expo ε x p1) (expo ε x p2) ∨ Q (expo ε x p1) (expo ε x p2))) := by tauto
    have hnotP : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        P (expo ε x p1) (expo ε x p2)) := by tauto
    have hnotQ : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := by tauto
    simp [hnotOr, hnotP, hnotQ]

/-- Full52 is closed under sums of coefficient families, for any fixed cut
parameter kappa: the same proof as the prefix and cut-one forms, with the
lower end exp(kappa * L^(1/3)) carried through unchanged. -/
private theorem split_full52_add_m4x9 {ε κ : ℝ} {b1 b2 : ℝ → ℕ → ℝ}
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
private theorem split_full52_congr_m4x9 {ε κ : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Full52 ε κ b)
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

/-- LEAF: 1 of 3, the low exponent strip. The step of the proof that treats the
two prime family in Q1 whose larger prime has exponent a at most 3/10. Full52
form, full sum over J, for the part of the Q1 family with a at most 3/10.
Strictly smaller than the family: one more conjunct. -/
theorem leaf_full_two_lemma35_Q1_aLow_m4x9 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      a ≤ (3 : ℝ)/10) ε) := by
  sorry

/-- LEAF: 2 of 3, the middle exponent strip. The step of the proof that treats
the two prime family in Q1 whose larger prime has exponent a with
3/10 < a at most 7/20. Full52 form, full sum over J, for the part of the Q1
family in that strip. Strictly smaller than the family: two more conjuncts. -/
theorem leaf_full_two_lemma35_Q1_aMid_m4x9 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε) := by
  sorry

/-- Arithmetic: the high exponent strip `a > 7/20` is disjoint from `pairBase` and
`regionQ1` for `ε ≤ 1/10^8`. -/
private theorem q1_aHigh_empty_arith_v3w8d {ε a b : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hp : pairBase ε a b) (hq : regionQ1 ε a b) :
    ¬ ((7 : ℝ) / 20 < a) := by
  intro ha
  unfold pairBase at hp
  unfold regionQ1 at hq
  norm_num at hε8 ⊢
  nlinarith [ha, hp.1, hq.1, hε, hε8]

/-- The high exponent predicate of `leaf_full_two_lemma35_Q1_aHigh` is empty. -/
private theorem q1_aHigh_pred_false_v3w8d {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a b : ℝ) :
    ¬ ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (7 : ℝ) / 20 < a) := by
  rintro ⟨⟨hp, -, -, hq⟩, ha⟩
  exact q1_aHigh_empty_arith_v3w8d hε hε8 hp hq ha

/-- A twoSum with an empty predicate vanishes identically. -/
private theorem q1_twoSum_false_v3w8d {P : ℝ → ℝ → Prop} (hP : ∀ a b, ¬ P a b)
    (ε x : ℝ) (m : ℕ) : twoSum P ε x m = 0 := by
  unfold twoSum
  refine Finset.sum_eq_zero (fun p1 _ => Finset.sum_eq_zero (fun p2 _ => ?_))
  have hnot : ¬ (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)) := fun h => hP _ _ h.2.2.2.2
  simp [hnot]

/-- Display 5.2 for the zero coefficient family. -/
private theorem q1_full52_zero_v3w8d (ε : ℝ) :
    Full52 ε (1 / 2) (fun _ _ => (0 : ℝ)) := by
  intro A hA
  refine ⟨0, fun x hx q hq hqs => ?_⟩
  simp

/-- LEAF: 3 of 3, the high exponent strip. The step of the proof that treats the
two prime family in Q1 whose larger prime has exponent a with 7/20 < a. Full52
form, full sum over J, for the part of the Q1 family in that strip. Strictly
smaller than the family: one more conjunct. -/
theorem leaf_full_two_lemma35_Q1_aHigh_m4x9 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (7 : ℝ)/20 < a) ε) := by
  have hpred : ∀ a b : ℝ, ¬ ((pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (7 : ℝ)/20 < a) :=
    fun a b => q1_aHigh_pred_false_v3w8d hε hε8 a b
  have hfun : twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (7 : ℝ)/20 < a) ε =
      (fun _ _ => (0 : ℝ)) := by
    funext x m
    exact q1_twoSum_false_v3w8d hpred ε x m
  rw [hfun]
  exact q1_full52_zero_v3w8d ε

/-- The three disjoint a-strips assemble along the pointwise union identity. The
parent family splits as a at most 3/10, then 3/10 < a at most 7/20, then
7/20 < a; the predicates are pairwise disjoint and their union is the family. -/
theorem leaf_full_two_lemma35_Q1_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full52 ε (1/2) (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε) := by
  have h1 := leaf_full_two_lemma35_Q1_aLow_m4x9 h4 h9 hε hε8
  have h2 := leaf_full_two_lemma35_Q1_aMid_m4x9 h4 h9 hε hε8
  have h3 := leaf_full_two_lemma35_Q1_aHigh_m4x9 h4 h9 hε hε8
  have hsum := split_full52_add_m4x9 h1 (split_full52_add_m4x9 h2 h3)
  refine split_full52_congr_m4x9 hsum ⟨1, fun x hx m hm => ?_⟩
  have hpoint : twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m =
      twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
          a ≤ (3 : ℝ)/10) ε x m +
        (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m +
          twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (7 : ℝ)/20 < a) ε x m) := by
    calc twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m
        = twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧ a ≤ (3 : ℝ)/10) ∨
              (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                  (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∨
                ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                    regionQ1 ε a b) ∧
                  (7 : ℝ)/20 < a))) ε x m := by
            refine split_q1_twoSum_predicate_congr_m4x9 (fun a b => ?_) ε x m
            constructor
            · intro h
              by_cases h1 : a ≤ (3 : ℝ)/10
              · exact Or.inl ⟨h, h1⟩
              · have h1' : (3 : ℝ)/10 < a := not_le.mp h1
                by_cases h2 : a ≤ (7 : ℝ)/20
                · exact Or.inr (Or.inl ⟨h, h1', h2⟩)
                · exact Or.inr (Or.inr ⟨h, not_le.mp h2⟩)
            · rintro (h | h | h) <;> exact h.1
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (3 : ℝ)/10) ε x m +
          twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧
                (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∨
              ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a)) ε x m :=
            split_q1_twoSum_add_m4x9 (fun a b h => by
              obtain ⟨⟨-, h1⟩, hrest⟩ := h
              rcases hrest with h2 | h3
              · linarith [h1, h2.2.1]
              · linarith [h1, h3.2])
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (3 : ℝ)/10) ε x m +
          (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m +
            twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a) ε x m) := by
            rw [split_q1_twoSum_add_m4x9
              (P := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20)
              (Q := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a) (fun a b h => by
                obtain ⟨⟨-, h2⟩, ⟨-, h3⟩⟩ := h
                linarith [h2.2, h3])]
  exact hpoint.symm

end LeanLab.BHP1997.Fable1129M1KeptFull
