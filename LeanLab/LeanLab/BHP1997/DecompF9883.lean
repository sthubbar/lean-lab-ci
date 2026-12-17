/-
Decomposition of `Fable1129M1Kept.leaf_kept_two_lemma35_Q2` for FREE-nv-9 task9883.

The argument follows page 50 of P0069.  The third prime sum in the repaired Q2 region is first
split by Buchstab's identity into the sieve term and the three prime term.  The two analytic
estimates are separate LEAFs.  The assembly below has no `sorry`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept
import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.Fable1129M1Kept

open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- `c ≤ expo ε x r` iff `scaleZ ε x ^ c ≤ r` whenever `scaleZ ε x > 1`, without any
positivity hypothesis on `ε`. -/
private theorem q2_c_le_expo_iff {ε x : ℝ} (hZ1 : 1 < scaleZ ε x) {r : ℕ} (hr : 0 < r)
    (c : ℝ) :
    c ≤ expo ε x r ↔ scaleZ ε x ^ c ≤ (r : ℝ) := by
  have hZpos : 0 < scaleZ ε x := by linarith
  have hlog : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ1
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  unfold expo
  rw [le_div_iff₀ hlog, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hZpos _) hrp,
    Real.log_rpow hZpos]

/-- A prime exponent at least `c1 = (1 + 7 θ2)/15 - ε` forces `scaleZ ε x > 1` for `x ≥ 1`,
without any hypothesis on the sign of `ε`. If `scaleZ ε x ≤ 1` then `x^(11/20+ε) < 1`,
hence `11/20 + ε < 0`, hence `ε < -11/20` and `c1 > 0`, while `expo ε x p ≤ 0`. -/
private theorem q2_scaleZ_gt_one {ε x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p.Prime)
    (hb : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p) : 1 < scaleZ ε x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hZpos : 0 < scaleZ ε x := by
    unfold scaleZ shortY
    exact mul_pos (by norm_num) hYpos
  by_contra hle
  push_neg at hle
  have hlogZ : Real.log (scaleZ ε x) ≤ 0 := Real.log_nonpos hZpos.le hle
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp2
  have hb0 : expo ε x p ≤ 0 := by
    unfold expo
    exact div_nonpos_of_nonneg_of_nonpos hlogp.le hlogZ
  have hxs : x ^ (11 / 20 + ε) < 1 := by
    have h := hle
    unfold scaleZ shortY at h
    nlinarith
  have hlog_lt : Real.log (x ^ (11 / 20 + ε)) < 0 := by
    rw [← Real.log_one]
    exact Real.log_lt_log hYpos hxs
  rw [Real.log_rpow hxpos] at hlog_lt
  have hlogx : 0 < Real.log x := by
    rcases lt_or_eq_of_le (Real.log_nonneg hx) with h | h
    · exact h
    · rw [← h] at hlog_lt
      simp at hlog_lt
  have hsneg : 11 / 20 + ε < 0 := by
    by_contra h
    push_neg at h
    nlinarith
  have hc1 : 0 < (1+7*(2*(1/16-1/10^5)))/15 - ε := by
    have h0 : (0:ℝ) ≤ (1+7*(2*(1/16-1/10^5)))/15 := by norm_num
    linarith
  linarith

/-- LEAF: The Buchstab identity splits each coefficient of the repaired Q2 two prime sum into
the sieve coefficient and the three prime coefficient with the new prime exponent at least
`c1`.  This is one coefficient identity. -/
theorem leaf_q2_buchstab_identity {ε x : ℝ} {m : ℕ} (hx : 1 ≤ x) :
    twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m =
    twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m -
    threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [twoSum, twoSieve, threeSum]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    unfold twoSum twoSieve threeSum
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        (pairBase ε (expo ε x p1) (expo ε x p2) ∧
          ¬regionD ε (expo ε x p1) (expo ε x p2) ∧
          ¬upperPairRegion ε (expo ε x p1) (expo ε x p2) ∧
          ¬regionQ1 ε (expo ε x p1) (expo ε x p2) ∧
          regionQ2 ε (expo ε x p1) (expo ε x p2))
    · rw [if_pos hc, if_pos hc]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
      have hb1 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p2 := h5.1
      have hZ1 : 1 < scaleZ ε x := q2_scaleZ_gt_one hx h2 hb1
      rw [buchstab_reindex m (p1 * p2) p2
        (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos h4
        ((q2_c_le_expo_iff hZ1 h2.pos _).mp hb1)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrpos := Nat.pos_of_mem_divisors hr
      refine ite_iff_congr ?_ _
      constructor
      · rintro ⟨g1, g2, g3, g4⟩
        exact ⟨h1, h2, g1, h3, g3, g4, h5, h6, h7, h8, h9,
          (q2_c_le_expo_iff hZ1 hrpos _).mpr g2⟩
      · rintro ⟨-, -, g1, -, g3, g4, -, -, -, -, -, gC⟩
        exact ⟨g1, (q2_c_le_expo_iff hZ1 hrpos _).mp gC, g3, g4⟩
    · rw [if_neg hc, if_neg hc, zero_sub]
      symm
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun r _ => by
        rw [if_neg]
        rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
        exact hc ⟨g1, g2, g4, (Dvd.intro r rfl).trans g6, g7, g8, g9, g10, g11⟩

/-- LEAF: The sieve part of the repaired Q2 two prime sum satisfies the uniform prefix mean
square estimate in display 5.2.  This is one family estimate after the Buchstab split. -/
theorem leaf_q2_sieve_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  refine Fable1129M1Cut.prefix52_of_full52 hε hε8 le_rfl ?_
    (Fable1129M1KeptFull.logBounded_twoSieve hε hε8
      fun _ _ h => Fable1129M1KeptFull.pairBase_ge h.1)
  sorry

/-- LEAF: The three prime part of the repaired Q2 two prime sum satisfies the uniform prefix
mean square estimate in display 5.2.  The third exponent is at least `c1`.  This is one family
estimate after the Buchstab split. -/
theorem leaf_q2_three_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε) := by
  refine Fable1129M1Cut.prefix52_of_full52 hε hε8 le_rfl ?_
    (Fable1129M1KeptFull.logBounded_threeSum hε hε8
      fun _ _ _ h => ⟨(Fable1129M1KeptFull.pairBase_ge h.1).1,
        (Fable1129M1KeptFull.pairBase_ge h.1).2, h.2.2.2.2.2⟩)
  sorry

/-- The repaired Q2 two prime family has the uniform prefix mean square estimate in display
5.2.  The proof is the Buchstab coefficient identity followed by the two family estimates and
the sign and addition rules for `Prefix52`. -/
theorem leaf_kept_two_lemma35_Q2_F9883 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  have hsieve := leaf_q2_sieve_prefix h4 h9 hε hε8
  have hthree := leaf_q2_three_prefix h4 h9 hε hε8
  have hsum := prefix52_add hsieve (prefix52_neg hthree)
  refine prefix52_congr hsum ⟨1, ?_⟩
  intro x hx m hm
  exact (leaf_q2_buchstab_identity hx).symm

end LeanLab.BHP1997.Fable1129M1Kept
