import LeanLab.Cai2002.Split118SieveTwoRosser

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- The threshold zero used in the laboratory cardinality two split fails at level 400.
The window hypothesis is the dimension bound from Friedlander and Iwaniec page 205,
condition 11.129, in the setting of Cai page 598, Lemma 1. -/
theorem cai_card_two_zero_threshold_counterexample_909 :
    let D : ℝ := 400
    let PP : Finset ℕ := {3, 5, 7}
    let g : ℕ → ℝ := fun _ => 1 / 2
    0 ≤ D ∧
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) ∧
      (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) ∧
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + 140 / Real.log w)) ∧
      (∏ p ∈ PP, (1 - g p)) * (1 / 8) <
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 2),
          ∏ p ∈ T, g p := by
  dsimp only
  let PP : Finset ℕ := {3, 5, 7}
  let T : Finset ℕ := {5, 7}
  let g : ℕ → ℝ := fun _ => 1 / 2
  have hPP : PP.card = 3 := by decide
  have hT : T.card = 2 := by decide
  have hsqrt : Real.sqrt (400 : ℝ) = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hsqrt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · intro p _
    norm_num
  · intro w z' hw hwz hz
    rw [hsqrt] at hz
    let S := PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z')
    have hS : S.card ≤ 3 := (Finset.card_filter_le _ _).trans_eq hPP
    have hlw := Real.log_pos (by linarith : 1 < w)
    have hlogw : log w ≤ 19 :=
      (Real.log_le_sub_one_of_pos (by linarith : 0 < w)).trans (by linarith)
    have hr : 1 ≤ log z' / log w :=
      (one_le_div hlw).2 (Real.log_le_log (by linarith) hwz.le)
    have hbudget : (8 : ℝ) ≤ 1 + 140 / log w := by
      have : 7 ≤ 140 / log w := (le_div_iff₀ hlw).2 (by linarith)
      linarith
    change ∏ _p ∈ S, (1 - (1 / 2 : ℝ))⁻¹ ≤ _
    calc
      _ = (2 : ℝ) ^ S.card := by rw [Finset.prod_const]; norm_num
      _ ≤ 8 := by
        calc
          _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hS
          _ = 8 := by norm_num
      _ ≤ 1 + 140 / log w := hbudget
      _ ≤ _ := le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 8).trans hbudget) hr
  · let admissible (q : ℕ) := (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI 400 T ∧ Even T.card ∧
          400 ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 2)
    let F (q : ℕ) : ℝ := (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ admissible q, ∏ p ∈ T, g p
    change (∏ p ∈ PP, (1 - g p)) * (1 / 8) < ∑ q ∈ PP, F q
    have hrosser : rosserUpper118TwoI 400 T := by
      intro q hq hodd
      have hqt : q = 5 ∨ q = 7 := by simpa [T] using hq
      rcases hqt with rfl | rfl
      · have hno : ¬ Odd (T.filter (fun p => 5 ≤ p)).card := by decide
        exact (hno hodd).elim
      · rw [show T.filter (fun p => 7 < p) = ∅ by decide]
        norm_num
    have htmem : T ∈ admissible 3 := by
      change T ∈ (PP.filter (fun p => 3 < p)).powerset.filter _
      refine Finset.mem_filter.mpr ⟨by decide, ⟨hrosser, by decide, ?_⟩, by decide, hT⟩
      rw [show ∏ p ∈ T, p = 35 by decide]
      norm_num
    have hpT : (∏ p ∈ T, g p) = 1 / 4 := by
      simp [g, Finset.prod_const, hT]
      norm_num
    have hV : (∏ p ∈ PP, (1 - g p)) = 1 / 8 := by
      simp [g, Finset.prod_const, hPP]
      norm_num
    have hF : (1 / 8 : ℝ) ≤ F 3 := by
      have hsum : (∏ p ∈ T, g p) ≤ ∑ T ∈ admissible 3, ∏ p ∈ T, g p :=
        Finset.single_le_sum (f := fun U => ∏ p ∈ U, g p)
          (fun _ _ => Finset.prod_nonneg (fun _ _ => by norm_num [g])) htmem
      rw [hpT] at hsum
      dsimp [F, g]
      rw [show PP.filter (fun p => p < 3) = ∅ by decide, Finset.prod_empty, one_mul]
      linarith
    have htotal : F 3 ≤ ∑ q ∈ PP, F q := by
      apply Finset.single_le_sum _ (by decide)
      intro q hq
      dsimp [F]
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => by norm_num [g]))
        (by norm_num [g])) (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by norm_num [g])))
    rw [hV]
    exact (by norm_num : (1 / 8 : ℝ) * (1 / 8) < 1 / 8).trans_le (hF.trans htotal)
end LeanLab.Cai2002
