/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIGap628
import LeanLab.KumchevLiu2007.CofactorTypeIMultiplicity628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 pages 384 and 385 displays 17 through 20. Apply the
progression estimate at each positive gap and group by the gap times the
least common multiple. The full frequency range is bounded by the
short-window length times the squared first-factor scale over sqrt x. -/
theorem cofactor_typeI_finite_bound (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hRx : 4 * R ^ 2 ≤ Real.sqrt x)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) :
    quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (cofactorTypeIWeight R c) ≤
      8 * H * ∑ j ∈ Finset.Icc 1 ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊,
        (j.divisors.card : ℝ) ^ 5 * G (H / j) (α * (2 * j)) := by
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := min N ⌊H / (2 * Real.sqrt x)⌋₊
  let T := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  let M := cofactorTypeIIBlock R
  let g (n : ℕ) := G (H / n) (α * (2 * n))
  let F (r n : ℕ) : ℂ := quadraticOverlap H x (2 * x) (n + r) n •
    (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))
  let W (r a b : ℕ) : ℂ :=
    ∑ n ∈ (Finset.range (N - r)).filter (fun n => a ∣ n + r ∧ b ∣ n),
      quadraticOverlap H x (2 * x) (n + r) n •
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  have hs := Real.sqrt_pos.2 hx
  have hM (a : ℕ) (ha : a ∈ M) : R ≤ (a : ℝ) ∧ (a : ℝ) < 2 * R := (Finset.mem_filter.mp ha).2
  have hM0 (a : ℕ) (ha : a ∈ M) : 0 < a := by
    have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le (hR.trans (hM a ha).1)
    exact_mod_cast ha0
  have hDr (r : ℕ) (hr : r ∈ Finset.Icc 1 D) : (r : ℝ) ≤ H / (2 * Real.sqrt x) := by
    have hr' : r ≤ ⌊H / (2 * Real.sqrt x)⌋₊ := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
    exact (Nat.le_floor_iff (by positivity)).1 hr'
  have hfreq (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      (r : ℝ) * Nat.lcm a b ≤ 2 * H * R ^ 2 / Real.sqrt x := by
    have hab : (Nat.lcm a b : ℝ) ≤ (a : ℝ) * b := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hM0 a ha) (hM0 b hb)) (Nat.lcm_dvd_mul a b)
    have hab' : (a : ℝ) * b ≤ 4 * R ^ 2 := by
      have h := mul_le_mul (hM a ha).2.le (hM b hb).2.le (Nat.cast_nonneg b) (by positivity)
      nlinarith
    calc
      _ ≤ (H / (2 * Real.sqrt x)) * (4 * R ^ 2) :=
        mul_le_mul (hDr r hr) (hab.trans hab') (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcap : 2 * H * R ^ 2 / Real.sqrt x ≤ H / 2 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hRx hH]
  have hN : (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n := by
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)⟩
    · intro r hr hr'
      apply Finset.sum_eq_zero
      intro n _
      have hW : quadraticOverlap H x (2 * x) (n + r) n = 0 := by
        refine le_antisymm (le_of_not_gt (fun h => ?_)) (le_max_left _ _)
        have rr := (cofactor_overlap_gap_support hx h).2.2
        exact hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          le_min (Finset.mem_Icc.mp hr).2 ((Nat.le_floor_iff (by positivity)).2 rr)⟩)
      simp [F, hW]
  have hExpand : (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, (c a * (starRingEnd ℂ) (c b)) * W r a b := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    exact cofactor_typeI_gap_reindex x H α R hx c N r (Finset.mem_Icc.mp hr).1
  have hW (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖W r a b‖ ≤ 4 * H * g (r * Nat.lcm a b) := by
    have hp := cofactor_typeI_progression_row x H α hx hH a b r N
      (hM0 a ha) (hM0 b hb) (Finset.mem_Icc.mp hr).1 ((hfreq r a b hr ha hb).trans hcap)
    simpa only [W, g, Nat.cast_mul, mul_assoc] using hp
  have hterm (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖(c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * (‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := by
    simp only [norm_mul, Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (hW r a b hr ha hb) (by positivity)).trans_eq ?_
    ring
  have hsum : ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
      (c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
          ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b) := by
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => hterm r a b hr ha hb))
  have hg (n : ℕ) : 0 ≤ g n := G_nonneg (by positivity) _
  have hCount := cofactor_typeI_frequency_multiplicity M D T (fun a => ‖c a‖) g hM0
    (fun a _ => ⟨norm_nonneg _, hc a⟩) hg (fun r hr a ha b hb => by
      apply (Nat.le_floor_iff (by positivity)).2
      push_cast
      exact hfreq r a b hr ha hb)
  rw [cofactor_offDiagonal_by_gap N H α x (2 * x), hN, hExpand]
  calc
    _ ≤ 2 * ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        (c a * (starRingEnd ℂ) (c b)) * W r a b‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
    _ ≤ 2 * (4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc, show (2 : ℝ) * (4 * H) = 8 * H by ring]
      exact mul_le_mul_of_nonneg_left hCount (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
