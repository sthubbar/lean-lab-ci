/-
Split of the nonprime rough root correlation sealed in
LeanLab.KumchevLiu2007.Recut932_SPLIT_low_H_residue_below_theta_leaves.

The signed correlation of distinct nonprime rough roots is the nonprime half
of the off diagonal of the translated minor coefficients. The proof keeps the
same quantifier shape as that statement and divides the root pairs into two
regimes by the gap between the two roots:

  * `split_nonprime_pair_reorder`: the definition of the off diagonal
    regrouped as an ordered sum over distinct root pairs, then recollected
    under the real part. A pure reindexing.
  * `split_nonprime_close_pair_correlation`: the close regime, pairs whose
    members differ by at most the window raised to the one sixth power.
  * `split_nonprime_spread_pair_correlation`: the spread regime, pairs whose
    members differ by more than that threshold.

The assembly `nonprime_root_correlation_split` regroups by pairs, splits each
pair by the threshold, applies the two correlation leaves and takes the sum
of the two constants and the smaller saving exponent.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Recut932_SPLIT_low_H_residue_below_theta_leaves

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF. The off diagonal written as an ordered sum over distinct nonprime
rough roots: interchange the finite sum over the translate integers with the
finite sum over the roots and over the squared-root shifts, then recollect
under the real part. This is the regrouping step that turns the sealed
statement into a per-pair correlation bound. -/
theorem split_nonprime_pair_reorder (X H B ε : ℝ) :
    offDiagonal (intervalNumbers X H)
        ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
        (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  classical
  unfold offDiagonal
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- LEAF. Split the close-pair sum into the nearer pairs and the remaining
middle pairs at the smaller gap threshold. This is the finite-sum partition
used before the two correlation estimates. -/
private theorem split_nonprime_close_pair_sum_split_t4w9 (X H B ε : ℝ)
    (hY : 1 ≤ windowY X ε) :
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0)) =
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 12 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0)) +
        (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if (windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
                |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0)) := by
  classical
  have hpow : windowY X ε ^ (1 / 12 : ℝ) ≤ windowY X ε ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hnear : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 12 : ℝ)
  · have hclose : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) :=
      hnear.trans hpow
    have hmiddle : ¬ (windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
        |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)) := by
      intro h
      exact (not_lt.mpr hnear) h.1
    rw [ite_eq_left hclose, ite_eq_left hnear, ite_eq_right hmiddle, add_zero]
  · have hnearlt : windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| :=
      lt_of_not_ge hnear
    by_cases hclose : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)
    · have hmiddle : windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
          |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) := ⟨hnearlt, hclose⟩
      rw [ite_eq_left hclose, ite_eq_right hnear, ite_eq_left hmiddle, zero_add]
    · have hmiddle : ¬ (windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
          |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)) := by
        intro h
        exact hclose h.2
      rw [ite_eq_right hclose, ite_eq_right hnear, ite_eq_right hmiddle, add_zero]

private theorem card_close_le_t4w9 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    (R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card ≤ 2 * Nat.ceil T + 1 := by
  classical
  have hCT : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
  have hsub : R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) ⊆
      Finset.Icc (m - Nat.ceil T) (m + Nat.ceil T) := by
    intro r hr
    have habs : |(m : ℝ) - (r : ℝ)| ≤ T := (Finset.mem_filter.mp hr).2
    have h1 : (m : ℤ) - (r : ℤ) ≤ (Nat.ceil T : ℤ) := by
      have hle : (m : ℝ) - (r : ℝ) ≤ (Nat.ceil T : ℝ) :=
        ((abs_le.mp habs).2).trans hCT
      exact_mod_cast hle
    have h2 : (r : ℤ) - (m : ℤ) ≤ (Nat.ceil T : ℤ) := by
      have hle : (r : ℝ) - (m : ℝ) ≤ T := by
        have := (abs_le.mp habs).1
        linarith
      have hle2 : (r : ℝ) - (m : ℝ) ≤ (Nat.ceil T : ℝ) := hle.trans hCT
      exact_mod_cast hle2
    simp only [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private theorem card_close_le_five_mul_t4w9 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤ 5 * T := by
  have h := card_close_le_t4w9 R T hT m
  have hcast : ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤
      ((2 * Nat.ceil T + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcast' : ((2 * Nat.ceil T + 1 : ℕ) : ℝ) = 2 * (Nat.ceil T : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast'] at hcast
  nlinarith

private theorem sum_pair_close_le_t4w9 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T)
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m) :
    (∑ m ∈ R, ∑ r ∈ R,
        if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0) ≤
      5 * T * ∑ m ∈ R, A m := by
  classical
  have hterm : ∀ m ∈ R,
      (∑ r ∈ R, if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        ≤ 5 * T * A m := by
    intro m hm
    let Q := R.filter (fun r : ℕ => m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T)
    let Q0 := R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)
    have hsub : Q ⊆ Q0 := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr'.1, hr'.2.2⟩
    have hcardQ : (Q.card : ℝ) ≤ 5 * T :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_close_le_five_mul_t4w9 R T hT m)
    have hsum : (∑ r ∈ R, if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        = (Q.card : ℝ) * A m := by
      rw [← Finset.sum_filter]
      change (∑ r ∈ Q, A m) = (Q.card : ℝ) * A m
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hcardQ (hA m)
  calc
    (∑ m ∈ R, ∑ r ∈ R,
        if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        ≤ ∑ m ∈ R, 5 * T * A m := Finset.sum_le_sum hterm
    _ = 5 * T * ∑ m ∈ R, A m := by rw [Finset.mul_sum]

private theorem near_sum_le_t4w9 (s R : Finset ℕ) (c : ℕ → ℕ → ℂ) (T : ℝ) (hT : 1 ≤ T)
    (D : ℝ) (hD : ∑ n ∈ s, ∑ m ∈ R, ‖c n m‖ ^ 2 ≤ D) :
    (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if |(m : ℝ) - (r : ℝ)| ≤ T then
        (∑ n ∈ s, c n m * (starRingEnd ℂ) (c n r)).re else 0)) ≤
      5 * T * D := by
  classical
  let A : ℕ → ℝ := fun m => ∑ n ∈ s, ‖c n m‖ ^ 2
  have hA : ∀ m, 0 ≤ A m := fun m => Finset.sum_nonneg fun n _ => sq_nonneg _
  have hrewrite : (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if |(m : ℝ) - (r : ℝ)| ≤ T then
        (∑ n ∈ s, c n m * (starRingEnd ℂ) (c n r)).re else 0))
      = ∑ m ∈ R, ∑ r ∈ R,
          if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then
            (∑ n ∈ s, c n m * (starRingEnd ℂ) (c n r)).re else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hstep1 : (∑ m ∈ R, ∑ r ∈ R,
      if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then
        (∑ n ∈ s, c n m * (starRingEnd ℂ) (c n r)).re else 0)
      ≤ ∑ m ∈ R, ∑ r ∈ R,
          if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then
            ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0 := by
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr => ?_
    by_cases hcond : m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T
    · rw [if_pos hcond, if_pos hcond, Complex.re_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      calc (c n m * (starRingEnd ℂ) (c n r)).re
          ≤ ‖c n m * (starRingEnd ℂ) (c n r)‖ := Complex.re_le_norm _
        _ = ‖c n m‖ * ‖c n r‖ := by
            rw [Complex.norm_mul]
            congr 1
            rw [Complex.norm_conj]
    · rw [if_neg hcond, if_neg hcond]
  have hstep2 : (∑ m ∈ R, ∑ r ∈ R,
      if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then
        ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0)
      ≤ ∑ m ∈ R, ∑ r ∈ R,
          if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then (A m + A r) / 2 else 0 := by
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr => ?_
    by_cases hcond : m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T
    · rw [if_pos hcond, if_pos hcond]
      have h2 : 2 * (∑ n ∈ s, ‖c n m‖ * ‖c n r‖) ≤ A m + A r := by
        rw [Finset.mul_sum]
        rw [show A m + A r = ∑ n ∈ s, (‖c n m‖ ^ 2 + ‖c n r‖ ^ 2) by
          simp only [A, Finset.sum_add_distrib]]
        refine Finset.sum_le_sum fun n hn => ?_
        nlinarith [sq_nonneg (‖c n m‖ - ‖c n r‖),
          norm_nonneg (c n m), norm_nonneg (c n r)]
      linarith
    · rw [if_neg hcond, if_neg hcond]
  have hR : (∑ m ∈ R, ∑ r ∈ R,
      if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then (A m + A r) / 2 else 0)
      ≤ 5 * T * D := by
    let Sm := ∑ m ∈ R, ∑ r ∈ R,
      if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0
    let Sr := ∑ m ∈ R, ∑ r ∈ R,
      if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A r else 0
    have hsymm : Sr = Sm := by
      have h1 : Sr = ∑ r ∈ R, ∑ m ∈ R,
          if r ≠ m ∧ |(r : ℝ) - (m : ℝ)| ≤ T then A m else 0 := rfl
      have h2 : (∑ r ∈ R, ∑ m ∈ R,
          if r ≠ m ∧ |(r : ℝ) - (m : ℝ)| ≤ T then A m else 0)
          = ∑ r ∈ R, ∑ m ∈ R,
              if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0 := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun m hm => ?_
        have hcond_symm : (r ≠ m ∧ |(r : ℝ) - (m : ℝ)| ≤ T) ↔
            (m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T) := by
          constructor <;> intro h <;> exact ⟨h.1.symm, by simpa [abs_sub_comm] using h.2⟩
        by_cases h : r ≠ m ∧ |(r : ℝ) - (m : ℝ)| ≤ T
        · rw [if_pos h, if_pos (hcond_symm.mp h)]
        · rw [if_neg h, if_neg (mt hcond_symm.mpr h)]
      have h3 : (∑ r ∈ R, ∑ m ∈ R,
          if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
          = ∑ m ∈ R, ∑ r ∈ R,
              if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0 := by
        exact Finset.sum_comm
      exact h1.trans (h2.trans h3)
    have hterm2 : ∀ m r : ℕ,
        (if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then (A m + A r) / 2 else 0)
          = (1 / 2) * (if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0) +
            (1 / 2) * (if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A r else 0) := by
      intro m r
      by_cases h : m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T <;> simp [h] <;> ring
    have hsplit : (∑ m ∈ R, ∑ r ∈ R,
        if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then (A m + A r) / 2 else 0)
        = (1 / 2) * Sm + (1 / 2) * Sr := by
      simp_rw [hterm2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hb1 : Sm ≤ 5 * T * ∑ m ∈ R, A m := sum_pair_close_le_t4w9 R T hT A hA
    have hb2 : Sr ≤ 5 * T * ∑ m ∈ R, A m := hsymm.trans_le hb1
    have hD' : (∑ m ∈ R, A m) ≤ D := by
      have hDc := hD
      rw [Finset.sum_comm] at hDc
      simpa [A] using hDc
    have h5T : 0 ≤ 5 * T := by linarith
    have hb1D : Sm ≤ 5 * T * D :=
      hb1.trans (mul_le_mul_of_nonneg_left hD' h5T)
    have hb2D : Sr ≤ 5 * T * D :=
      hb2.trans (mul_le_mul_of_nonneg_left hD' h5T)
    calc
      (∑ m ∈ R, ∑ r ∈ R,
          if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then (A m + A r) / 2 else 0)
          = (1 / 2) * Sm + (1 / 2) * Sr := hsplit
      _ ≤ (1 / 2) * (5 * T * D) + (1 / 2) * (5 * T * D) := by nlinarith [hb1D, hb2D]
      _ = 5 * T * D := by ring
  exact hrewrite.le.trans (hstep1.trans (hstep2.trans hR))

private theorem shifted_square_fiber_card_sharp_t4w9 (X Y H : ℝ) (hX : 0 ≤ X)
    (hH : 0 ≤ H) (hY : 1 ≤ Y) (roots : Finset ℕ)
    (hroots : roots ⊆ squareWindow Y) (k : ℤ) :
    (((intervalNumbers X H ×ˢ roots).filter
      (fun v : ℕ × ℕ => (v.1 : ℤ) - (v.2 : ℤ)^2 = k)).card : ℝ) ≤
      H / Real.sqrt Y + 1 := by
  classical
  let fiber := (intervalNumbers X H ×ˢ roots).filter
    (fun v : ℕ × ℕ => (v.1 : ℤ) - (v.2 : ℤ)^2 = k)
  change (fiber.card : ℝ) ≤ H / Real.sqrt Y + 1
  have hrootlo (v : ℕ × ℕ) (hv : v ∈ fiber) :
      Real.sqrt Y / 2 ≤ (v.2 : ℝ) := by
    have hprod := (Finset.mem_filter.mp hv).1
    have hvm : v.2 ∈ roots := (Finset.mem_product.mp hprod).2
    have hw := hroots hvm
    simp only [squareWindow, Finset.mem_filter] at hw
    exact hw.2.1
  have hposY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  by_cases hf : fiber.Nonempty
  · let first := (fiber.image Prod.snd).min' (hf.image _)
    have hfirst : first ∈ fiber.image Prod.snd := Finset.min'_mem _ _
    obtain ⟨v₀, hv₀, hv₀first⟩ := Finset.mem_image.mp hfirst
    have hbounds (v : ℕ × ℕ) (hv : v ∈ fiber) : X < (v.1 : ℝ) ∧
        (v.1 : ℝ) ≤ X + H ∧ (v.1 : ℝ) - (v.2 : ℝ)^2 = (k : ℝ) := by
      have ⟨hprod, hshift⟩ := Finset.mem_filter.mp hv
      have hn := (Finset.mem_product.mp hprod).1
      have hn' := Finset.mem_filter.mp hn
      have hfloor : v.1 ≤ ⌊X + H⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hn'.1)
      exact ⟨hn'.2, (by exact_mod_cast hfloor : (v.1 : ℝ) ≤ ⌊X + H⌋₊).trans
        (Nat.floor_le (add_nonneg hX hH)), by exact_mod_cast hshift⟩
    have hb₀ := hbounds v₀ hv₀
    have hcard : fiber.card ≤ (Finset.Icc first (first + ⌊H / Real.sqrt Y⌋₊)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro v hv
        have hmin : first ≤ v.2 :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hv)
        have hb := hbounds v hv
        have hvlo := hrootlo v hv
        have hv₀lo := hrootlo v₀ hv₀
        have hv₀first' : (v₀.2 : ℝ) = (first : ℝ) := by exact_mod_cast hv₀first
        have hd : 0 ≤ (v.2 : ℝ) - first := sub_nonneg.mpr (by exact_mod_cast hmin)
        have hsum : Real.sqrt Y ≤ (v.2 : ℝ) + (first : ℝ) := by
          rw [← hv₀first']
          linarith
        have hsq : (v.2 : ℝ)^2 - (first : ℝ)^2 = (v.1 : ℝ) - (v₀.1 : ℝ) := by
          rw [← hv₀first']
          linarith [hb.2.2, hb₀.2.2]
        have hmul : ((v.2 : ℝ) - first) * ((v.2 : ℝ) + (first : ℝ)) ≤ H := by
          have hfact : ((v.2 : ℝ) - first) * ((v.2 : ℝ) + (first : ℝ)) =
              (v.2 : ℝ)^2 - (first : ℝ)^2 := by ring
          rw [hfact, hsq]
          linarith [hb.2.1, hb₀.1]
        have hle : (v.2 : ℝ) - first ≤ H / Real.sqrt Y := by
          rw [le_div_iff₀ hposY]
          calc ((v.2 : ℝ) - first) * Real.sqrt Y
              ≤ ((v.2 : ℝ) - first) * ((v.2 : ℝ) + (first : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hsum hd
            _ ≤ H := hmul
        have hfloor : v.2 - first ≤ ⌊H / Real.sqrt Y⌋₊ :=
          Nat.le_floor (by rwa [Nat.cast_sub hmin])
        exact Finset.mem_Icc.mpr ⟨hmin, by omega⟩
      · intro v hv w hw hvw
        have hv' := (Finset.mem_filter.mp hv).2
        have hw' := (Finset.mem_filter.mp hw).2
        apply Prod.ext
        · change v.2 = w.2 at hvw
          rw [hvw] at hv'
          omega
        · exact hvw
    rw [Nat.card_Icc, show first + ⌊H / Real.sqrt Y⌋₊ + 1 - first =
      ⌊H / Real.sqrt Y⌋₊ + 1 by omega] at hcard
    have hcast : (fiber.card : ℝ) ≤ (⌊H / Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith [Nat.floor_le (div_nonneg hH (Real.sqrt_nonneg Y))]
  · have hemp : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ H / Real.sqrt Y := div_nonneg hH (Real.sqrt_nonneg Y)
    linarith

private theorem minor_diagonal_bound_sharp_t4w9 {X Y H : ℝ} (P : ℝ) (hX : 0 ≤ X)
    (hH : 0 ≤ H) (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y) (roots : Finset ℕ)
    (hroots : roots ⊆ squareWindow Y) :
    (∑ n ∈ intervalNumbers X H, ∑ m ∈ roots,
      ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2)‖ ^ 2) ≤
      (H / Real.sqrt Y + 1) * (2 * Y) := by
  classical
  let pairs := intervalNumbers X H ×ˢ roots
  let shift (v : ℕ × ℕ) : ℤ := (v.1 : ℤ) - (v.2 : ℤ)^2
  let indices := pairs.image shift
  rw [← Finset.sum_product (intervalNumbers X H) roots
    (fun v : ℕ × ℕ => ‖primeMinor X Y H P (shift v)‖ ^ 2)]
  change (∑ v ∈ pairs, ‖primeMinor X Y H P (shift v)‖ ^ 2) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (t := indices) (g := shift)
    (fun v hv => Finset.mem_image_of_mem shift hv)
    (fun v => ‖primeMinor X Y H P (shift v)‖ ^ 2)]
  calc
    _ = ∑ k ∈ indices, ((pairs.filter (fun v => shift v = k)).card : ℝ) *
        ‖primeMinor X Y H P k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      trans ∑ v ∈ pairs.filter (fun v => shift v = k), ‖primeMinor X Y H P k‖ ^ 2
      · exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      · simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ indices, (H / Real.sqrt Y + 1) * ‖primeMinor X Y H P k‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
        (shifted_square_fiber_card_sharp_t4w9 X Y H hX hH hY roots hroots k)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (primeMinor_bessel H P hXY hY indices)
        (by have := div_nonneg hH (Real.sqrt_nonneg Y); linarith)

/-- LEAF. Bound the signed correlation over the nearer close pairs, where
the root gap is at most the window raised to the one twelfth power. This is
the first of the two estimates combined by the assembly. -/
private theorem split_nonprime_close_pair_correlation_near_t4w9 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 12 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (3 * A)
      (show (0 : ℝ) < 1 / 144 by norm_num)).bound (show (0 : ℝ) < 1 / 100 by norm_num))
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hεlo hεhi
  refine ⟨1 / 144, by norm_num, 1, max X₁ 2, one_pos, le_max_right _ _, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_max_right X₁ 2) hX
  have hX1le : X₁ ≤ X := le_trans (le_max_left X₁ 2) hX
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  set T := Y ^ (1 / 12 : ℝ) with hT
  have hYone : 1 ≤ Y := Real.one_le_rpow hXone (by linarith [hεlo])
  have hYpos : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    rw [hY]
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
      _ = X := Real.rpow_one X
  have hYrpow : Y = X ^ (7 / 12 + ε / 2) := by
    rw [hY]
    rfl
  have hHnonneg : 0 ≤ H := by
    have h := Real.rpow_nonneg hXpos.le (1 - ε)
    linarith
  have hTone : 1 ≤ T := by
    rw [hT]
    exact Real.one_le_rpow hYone (by norm_num)
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLnonneg : 0 ≤ Real.log X ^ (3 * A) := Real.rpow_nonneg hlogpos.le _
  have hLpos : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hlogpos _
  have hLsmall : 100 * Real.log X ^ (3 * A) ≤ X ^ (1 / 144 : ℝ) := by
    have h := hX₁ X hX1le
    have hnorm1 : ‖Real.log X ^ (3 * A)‖ = Real.log X ^ (3 * A) :=
      Real.norm_of_nonneg hLnonneg
    have hnorm2 : ‖X ^ (1 / 144 : ℝ)‖ = X ^ (1 / 144 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)
    rw [hnorm1, hnorm2] at h
    linarith
  have hLbound : 10 * Real.log X ^ (3 * A) ≤ X ^ (1 / 144 : ℝ) / 10 := by
    linarith
  have hXpow13 : (1 / 10) * X ^ (13 / 144 : ℝ) ≤ H / 2 := by
    have hle : X ^ (13 / 144 : ℝ) ≤ X ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
    have hlt : X ^ (13 / 144 : ℝ) ≤ H := hle.trans hlow.le
    have hpos : 0 ≤ X ^ (13 / 144 : ℝ) := Real.rpow_nonneg hXpos.le _
    nlinarith
  have hI1 : 10 * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A) ≤ (1 / 2) * Y := by
    have hp : 7 / 12 ≤ 7 / 12 + ε / 2 := by linarith [hεlo]
    have he_le_p : (7 / 12 + ε / 2) * (7 / 12) + 1 / 144 ≤ (7 / 12 + ε / 2) := by
      nlinarith [hεlo]
    have hY7 : Y ^ (7 / 12 : ℝ) = X ^ ((7 / 12 + ε / 2) * (7 / 12)) := by
      rw [hYrpow, ← Real.rpow_mul hXpos.le]
    have hcomb : Y ^ (7 / 12 : ℝ) * X ^ (1 / 144 : ℝ) =
        X ^ ((7 / 12 + ε / 2) * (7 / 12) + 1 / 144) := by
      rw [hY7, ← Real.rpow_add hXpos]
    have hY7nonneg : 0 ≤ Y ^ (7 / 12 : ℝ) := Real.rpow_nonneg hYpos.le _
    calc
      10 * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A)
          = Y ^ (7 / 12 : ℝ) * (10 * Real.log X ^ (3 * A)) := by ring
      _ ≤ Y ^ (7 / 12 : ℝ) * (X ^ (1 / 144 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hLbound hY7nonneg
      _ = (1 / 10) * (Y ^ (7 / 12 : ℝ) * X ^ (1 / 144 : ℝ)) := by ring
      _ = (1 / 10) * X ^ ((7 / 12 + ε / 2) * (7 / 12) + 1 / 144) := by rw [hcomb]
      _ ≤ (1 / 10) * Y := by
          rw [hYrpow]
          have hle := Real.rpow_le_rpow_of_exponent_le hXone he_le_p
          nlinarith
      _ ≤ (1 / 2) * Y := by linarith
  have hI2 : 10 * Y ^ (13 / 12 : ℝ) * Real.log X ^ (3 * A) ≤ (1 / 2) * (H * Y) := by
    have hY13 : Y ^ (13 / 12 : ℝ) = Y * Y ^ (1 / 12 : ℝ) := by
      have h := Real.rpow_add hYpos (1 : ℝ) (1 / 12 : ℝ)
      have e : (13 / 12 : ℝ) = 1 + 1 / 12 := by norm_num
      rw [e, h, Real.rpow_one]
    have hY12le : Y ^ (1 / 12 : ℝ) ≤ X ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow hYpos.le hYX (by norm_num)
    have h1312 : 10 * Y ^ (1 / 12 : ℝ) * Real.log X ^ (3 * A) ≤ H / 2 := by
      calc
        10 * Y ^ (1 / 12 : ℝ) * Real.log X ^ (3 * A)
            = Y ^ (1 / 12 : ℝ) * (10 * Real.log X ^ (3 * A)) := by ring
        _ ≤ X ^ (1 / 12 : ℝ) * (X ^ (1 / 144 : ℝ) / 10) :=
            mul_le_mul hY12le hLbound (by positivity) (Real.rpow_nonneg hXpos.le _)
        _ = (1 / 10) * (X ^ (1 / 12 : ℝ) * X ^ (1 / 144 : ℝ)) := by ring
        _ = (1 / 10) * X ^ (13 / 144 : ℝ) := by
            rw [← Real.rpow_add hXpos (1 / 12 : ℝ) (1 / 144 : ℝ)]
            norm_num
        _ ≤ H / 2 := hXpow13
    calc
      10 * Y ^ (13 / 12 : ℝ) * Real.log X ^ (3 * A)
          = Y * (10 * Y ^ (1 / 12 : ℝ) * Real.log X ^ (3 * A)) := by
            rw [hY13]; ring
      _ ≤ Y * (H / 2) := mul_le_mul_of_nonneg_left h1312 hYpos.le
      _ = (1 / 2) * (H * Y) := by ring
  let R := (roughRoots Y P).filter (fun m => ¬m.Prime)
  have hRsub : R ⊆ squareWindow Y := by
    intro m hm
    have h1 := (Finset.mem_filter.mp hm).1
    rw [roughRoots] at h1
    exact (Finset.mem_filter.mp h1).1
  have hD := minor_diagonal_bound_sharp_t4w9 P hXpos.le hHnonneg
    (sub_nonneg.mpr hYX) hYone R hRsub
  have hS := near_sum_le_t4w9 (intervalNumbers X H) R
    (fun n m => primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2)) T hTone _ hD
  have hinner : (H / Real.sqrt Y + 1) * (2 * Y) =
      2 * H * Real.sqrt Y + 2 * Y := by
    have hYdiv : Y / Real.sqrt Y = Real.sqrt Y := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hYpos).ne']
      rw [mul_comm, Real.mul_self_sqrt hYpos.le]
    calc
      (H / Real.sqrt Y + 1) * (2 * Y) = 2 * H * (Y / Real.sqrt Y) + 2 * Y := by ring
      _ = 2 * H * Real.sqrt Y + 2 * Y := by rw [hYdiv]
  have hTsqrt : T * Real.sqrt Y = Y ^ (7 / 12 : ℝ) := by
    rw [hT, Real.sqrt_eq_rpow, ← Real.rpow_add hYpos (1 / 12 : ℝ) (1 / 2 : ℝ)]
    norm_num
  have hTY : T * Y = Y ^ (13 / 12 : ℝ) := by
    rw [hT, show (13 / 12 : ℝ) = 1 / 12 + 1 by norm_num,
      Real.rpow_add hYpos (1 / 12 : ℝ) (1 : ℝ), Real.rpow_one]
  have hprod : 5 * T * ((H / Real.sqrt Y + 1) * (2 * Y)) *
      Real.log X ^ (3 * A) =
      10 * H * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A) +
        10 * Y ^ (13 / 12 : ℝ) * Real.log X ^ (3 * A) := by
    rw [hinner]
    have hring : 5 * T * (2 * H * Real.sqrt Y + 2 * Y) * Real.log X ^ (3 * A) =
        10 * H * (T * Real.sqrt Y) * Real.log X ^ (3 * A) +
          10 * (T * Y) * Real.log X ^ (3 * A) := by ring
    rw [hring, hTsqrt, hTY]
  have hmain : 5 * T * ((H / Real.sqrt Y + 1) * (2 * Y)) ≤
      H * Y / Real.log X ^ (3 * A) := by
    rw [le_div_iff₀ hLpos]
    rw [hprod]
    have hA : 10 * H * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A) ≤
        (1 / 2) * (H * Y) := by
      calc
        10 * H * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A)
            = H * (10 * Y ^ (7 / 12 : ℝ) * Real.log X ^ (3 * A)) := by ring
        _ ≤ H * ((1 / 2) * Y) := mul_le_mul_of_nonneg_left hI1 hHnonneg
        _ = (1 / 2) * (H * Y) := by ring
    linarith [hA, hI2]
  have hmain' : 5 * T * ((H / Real.sqrt Y + 1) * (2 * Y)) ≤
      1 * H * Y / Real.log X ^ (3 * A) := by
    simpa [one_mul] using hmain
  exact hS.trans hmain'


private theorem interval_fourier_norm_le_t4w9 (a b : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in a..b, fourier h (x : AddCircle (1 : ℝ))‖ ≤ 1 / (π * |(h : ℝ)|) := by
  have hpi := Real.pi_pos
  have hc : (2 * π * Complex.I * (h : ℂ) : ℂ) ≠ 0 := by
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpiC, hhC, Complex.I_ne_zero]
  have hfun : (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) =
      fun x : ℝ => Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (x : ℂ)) := by
    funext x
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have hexp (z : ℝ) :
      ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (z : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((2 * π * Complex.I * (h : ℂ)) * (z : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hc_norm : ‖(2 * π * Complex.I * (h : ℂ) : ℂ)‖ = 2 * π * |(h : ℝ)| := by
    rw [show (2 * π * Complex.I * (h : ℂ) : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I * (h : ℂ) by
      push_cast; ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [norm_div]
  have hnum : ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (b : ℂ)) -
      Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (b : ℂ))‖ +
          ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp b, hexp a]; norm_num
  rw [hc_norm]
  have hden : 0 < 2 * π * |(h : ℝ)| := by positivity
  calc ‖_‖ / (2 * π * |(h : ℝ)|) ≤ 2 / (2 * π * |(h : ℝ)|) :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (π * |(h : ℝ)|) := by field_simp [hden.ne']


private theorem Ioc_zero_one_inter_Icc_ae_eq_t4w9 (c d : ℝ) :
    (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc c d) =ᵐ[volume] Set.Ioc (max 0 c) (min 1 d) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply measure_mono_null (t := {max 0 c}) ?_ (measure_singleton (max 0 c))
    intro x hx
    rw [Set.mem_sdiff] at hx
    obtain ⟨hxL, hxR⟩ := hx
    rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc] at hxL
    obtain ⟨⟨hx0, hx1⟩, hxc, hxd⟩ := hxL
    rw [Set.mem_Ioc] at hxR
    have hle : max 0 c ≤ x := max_le hx0.le hxc
    have hlemin : x ≤ min 1 d := le_min hx1 hxd
    have hxm : x = max 0 c := by
      by_contra hne
      have hlt : max 0 c < x := lt_of_le_of_ne hle (Ne.symm hne)
      exact hxR ⟨hlt, hlemin⟩
    simpa [Set.mem_singleton_iff] using hxm
  · apply measure_mono_null (t := (∅ : Set ℝ)) ?_ (by simp)
    intro x hx
    rw [Set.mem_sdiff] at hx
    obtain ⟨hxR, hxnot⟩ := hx
    rw [Set.mem_Ioc] at hxR
    obtain ⟨hlt, hlemin⟩ := hxR
    have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (le_max_left 0 c) hlt
    have hx1 : x ≤ 1 := le_trans hlemin (min_le_left 1 d)
    have hxc : c ≤ x := le_trans (le_max_right 0 c) hlt.le
    have hxd : x ≤ d := le_trans hlemin (min_le_right 1 d)
    exact hxnot ⟨⟨hx0, hx1⟩, hxc, hxd⟩

private theorem setIntegral_Ioc_fourier_norm_le_t4w9 (l u : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in Set.Ioc l u, fourier h (x : AddCircle (1 : ℝ))‖ ≤ 1 / (π * |(h : ℝ)|) := by
  have hbound_nonneg : 0 ≤ 1 / (π * |(h : ℝ)|) := by positivity
  rcases lt_or_ge l u with hlu | hul
  · rw [← intervalIntegral.integral_of_le hlu.le]
    exact interval_fourier_norm_le_t4w9 l u h hh
  · have hempty : Set.Ioc l u = ∅ := by
      rw [Set.Ioc_eq_empty_iff]
      exact not_lt.mpr hul
    rw [hempty, setIntegral_empty, norm_zero]
    exact hbound_nonneg

private theorem setIntegral_Ioc0_inter_Icc_fourier_norm_le_t4w9 (c d : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc c d, fourier h (x : AddCircle (1 : ℝ))‖ ≤
      1 / (π * |(h : ℝ)|) := by
  rw [setIntegral_congr_set (Ioc_zero_one_inter_Icc_ae_eq_t4w9 c d)]
  exact setIntegral_Ioc_fourier_norm_le_t4w9 (max 0 c) (min 1 d) h hh


private theorem majorArcs_eq_iUnion_reduced_t4w9
    (H P : ℝ) (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1) :
    Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P =
      ⋃ v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
          (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1),
        (Set.Ioc (0 : ℝ) 1 ∩
          Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ))) := by
  classical
  have hP0 : 0 < P := by linarith
  have hδ1 : P / H < 1 := by
    have hδ0 : 0 < P / H := div_pos hP0 hH
    have hlt : P / H < 1 / (2 * P) := by
      rw [lt_div_iff₀ (by positivity)]
      calc (P / H) * (2 * P) = 2 * P * (P / H) := by ring
        _ < 1 := hsmall
    have hge : (1 : ℝ) ≤ 2 * P := by linarith
    have hle : (1 : ℝ) / (2 * P) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hge
    linarith
  ext α
  constructor
  · rintro ⟨hα, q, hq1, hqP, a, hcop, habs⟩
    rw [inv_div] at habs
    obtain ⟨hα0, hα1⟩ := hα
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqαpos : 0 < (q : ℝ) * α := mul_pos hq0 hα0
    have hqαle : (q : ℝ) * α ≤ (q : ℝ) := by nlinarith
    have hab := abs_le.mp habs
    have ha0' : (-1 : ℝ) < (a : ℝ) := by
      have : (a : ℝ) ≥ (q : ℝ) * α - P / H := by linarith [hab.2]
      linarith
    have haq' : (a : ℝ) < (q : ℝ) + 1 := by
      have : (a : ℝ) ≤ (q : ℝ) * α + P / H := by linarith [hab.1]
      linarith
    have ha0i : (-1 : ℤ) < a := by exact_mod_cast ha0'
    have haqi : a < (q : ℤ) + 1 := by exact_mod_cast haq'
    lift a to ℕ using (by omega : 0 ≤ a)
    have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have haq : a ≤ q := by exact_mod_cast (by omega : (a : ℤ) ≤ (q : ℤ))
    have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hcopN : Nat.Coprime a q := by simpa [Int.gcd_natCast_natCast] using hg
    have habs' : |(q : ℝ) * α - (a : ℝ)| ≤ P / H := by
      simpa using habs
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(q, a), ?_, ⟨hα0, hα1⟩, ?_⟩
    · have hmem : (q, a) ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
          (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1) := by
        refine Finset.mem_filter.mpr ⟨?_, haq, hcopN⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqfl⟩,
          Finset.mem_range.mpr (by omega)⟩
      simpa using hmem
    · simp only [Prod.fst, Prod.snd]
      constructor
      · rw [div_le_iff₀ hq0, mul_comm α (q : ℝ)]
        have := (abs_le.mp habs').1
        linarith
      · rw [le_div_iff₀ hq0, mul_comm α (q : ℝ)]
        have := (abs_le.mp habs').2
        linarith
  · intro h
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨v, hv, hα, hJ⟩ := h
    have hvG : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1) := by simpa using hv
    obtain ⟨hvprod, haq, hcop⟩ := Finset.mem_filter.mp hvG
    obtain ⟨hqIcc, -⟩ := Finset.mem_product.mp hvprod
    obtain ⟨hq1, hqfl⟩ := Finset.mem_Icc.mp hqIcc
    rw [Set.mem_Ioc] at hα
    obtain ⟨hα0, hα1⟩ := hα
    rw [Set.mem_Icc] at hJ
    obtain ⟨hc, hd⟩ := hJ
    have hq0 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hq1
    have hqP : ((v.1 : ℕ) : ℝ) ≤ P :=
      (Nat.cast_le.mpr hqfl).trans (Nat.floor_le hP0.le)
    have hb : ((v.2 : ℝ) - P / H) ≤ (v.1 : ℝ) * α ∧
        (v.1 : ℝ) * α ≤ (v.2 : ℝ) + P / H := by
      constructor
      · have := (div_le_iff₀ hq0).mp hc
        linarith
      · have := (le_div_iff₀ hq0).mp hd
        linarith
    have habs : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2]
    have hcopI : IsCoprime (v.2 : ℤ) ((v.1 : ℕ) : ℤ) := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      simpa [Int.gcd_natCast_natCast] using hcop
    refine ⟨⟨hα0, hα1⟩, v.1, hq1, hqP, (v.2 : ℤ), hcopI, ?_⟩
    rw [inv_div]
    simpa using habs


private theorem interval_mem_abs_le_t4w9 {q : ℕ} (hq : 0 < (q : ℝ)) {a : ℕ} {δ α : ℝ} :
    α ∈ Set.Icc (((a : ℝ) - δ) / (q : ℝ)) (((a : ℝ) + δ) / (q : ℝ)) ↔
      |(q : ℝ) * α - (a : ℝ)| ≤ δ := by
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · have := (div_le_iff₀ hq).mp hc
      rw [mul_comm α (q : ℝ)] at this
      linarith
    · have := (le_div_iff₀ hq).mp hd
      rw [mul_comm α (q : ℝ)] at this
      linarith
  · rintro ⟨hl, hu⟩
    constructor
    · rw [div_le_iff₀ hq, mul_comm α (q : ℝ)]
      linarith
    · rw [le_div_iff₀ hq, mul_comm α (q : ℝ)]
      linarith

private theorem reduced_intervals_unique_t4w9
    (H P : ℝ) (hP1 : 1 ≤ P) (hsmall : 2 * P * (P / H) < 1)
    {v w : ℕ × ℕ}
    (hv : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hw : w ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    {α : ℝ}
    (h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H)
    (h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H) : v = w := by
  classical
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨hvprod, -, hvc⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvIcc, -⟩ := Finset.mem_product.mp hvprod
  obtain ⟨hv1, hvP⟩ := Finset.mem_Icc.mp hvIcc
  obtain ⟨hwprod, -, hwc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwIcc, -⟩ := Finset.mem_product.mp hwprod
  obtain ⟨hw1, hwP⟩ := Finset.mem_Icc.mp hwIcc
  have hvP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvP).trans (Nat.floor_le hP0)
  have hwP' : (w.1 : ℝ) ≤ P := (Nat.cast_le.mpr hwP).trans (Nat.floor_le hP0)
  set d : ℤ := (w.2 : ℤ) * v.1 - (v.2 : ℤ) * w.1 with hd
  have hdr : (d : ℝ) = (w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ)) -
      (v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ)) := by
    rw [hd]; push_cast; ring
  have hdabs : |(d : ℝ)| < 1 := by
    rw [hdr]
    have e1 : |(w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ))| ≤ P * (P / H) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hwP' h1 (abs_nonneg _) (by linarith)
    have e2 : |(v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ))| ≤ P * (P / H) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hvP' h2 (abs_nonneg _) (by linarith)
    calc _ ≤ |(w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ))| +
          |(v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ))| := abs_sub _ _
      _ ≤ P * (P / H) + P * (P / H) := add_le_add e1 e2
      _ = 2 * P * (P / H) := by ring
      _ < 1 := hsmall
  have hd0 : d = 0 := by
    have : |d| < 1 := by exact_mod_cast (Int.cast_abs (R := ℝ) (a := d)) ▸ hdabs
    rw [abs_lt] at this; omega
  have heq : v.2 * w.1 = w.2 * v.1 := by
    have : (v.2 : ℤ) * w.1 = (w.2 : ℤ) * v.1 := by omega
    exact_mod_cast this
  have hd1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [heq, mul_comm]⟩
    exact (Nat.Coprime.symm hvc).dvd_of_dvd_mul_left this
  have hd2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hwc).dvd_of_dvd_mul_left this
  have hq : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  exact Prod.ext hq ha

private theorem reduced_intervals_disjoint_t4w9
    (H P : ℝ) (hP1 : 1 ≤ P) (hsmall : 2 * P * (P / H) < 1)
    {v w : ℕ × ℕ}
    (hv : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hw : w ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hne : v ≠ w) :
    Disjoint
      (Set.Ioc (0 : ℝ) 1 ∩
        Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1 ∩
        Set.Icc (((w.2 : ℝ) - P / H) / (w.1 : ℝ)) (((w.2 : ℝ) + P / H) / (w.1 : ℝ))) := by
  classical
  rw [Set.disjoint_left]
  intro α hvα hwα
  have hv1 : 1 ≤ v.1 := by
    have h := (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1
    exact (Finset.mem_Icc.mp h).1
  have hw1 : 1 ≤ w.1 := by
    have h := (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
    exact (Finset.mem_Icc.mp h).1
  have hvq : 0 < (v.1 : ℝ) := by exact_mod_cast hv1
  have hwq : 0 < (w.1 : ℝ) := by exact_mod_cast hw1
  have h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H :=
    (interval_mem_abs_le_t4w9 (q := v.1) (a := v.2) (δ := P / H) hvq).mp hvα.2
  have h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H :=
    (interval_mem_abs_le_t4w9 (q := w.1) (a := w.2) (δ := P / H) hwq).mp hwα.2
  exact hne (reduced_intervals_unique_t4w9 H P hP1 hsmall hv hw h1 h2)


private theorem major_fourier_integral_norm_le_t4w9
    (H P : ℝ) (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1)
    (h : ℤ) (hh : h ≠ 0) :
    ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))‖ ≤
      ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / (π * |(h : ℝ)|) := by
  classical
  let G : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
      (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1)
  let S : ℕ × ℕ → Set ℝ := fun v =>
    Set.Ioc (0 : ℝ) 1 ∩
      Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ))
  have hEq : Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P = ⋃ v ∈ G, S v := by
    simpa [G, S] using majorArcs_eq_iUnion_reduced_t4w9 H P hP1 hH hsmall
  have hcardG : (G.card : ℝ) ≤ (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by
    have h1 : G.card ≤
        ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).card :=
      Finset.card_filter_le _ _
    have h1' : G.card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
      simpa [Finset.card_product, Nat.card_Icc, Finset.card_range] using h1
    exact_mod_cast h1'
  have hdisj : Set.Pairwise (↑G) (fun v w => Disjoint (S v) (S w)) := by
    intro v hv w hw hne
    have hvG : v ∈ G := by simpa using hv
    have hwG : w ∈ G := by simpa using hw
    simpa [S, G] using reduced_intervals_disjoint_t4w9 H P hP1 hsmall hvG hwG hne
  have hmeas : ∀ v ∈ G, MeasurableSet (S v) := fun v _ =>
    measurableSet_Ioc.inter measurableSet_Icc
  have hcont : Continuous (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hint : ∀ v ∈ G, IntegrableOn (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) (S v) := by
    intro v hv
    have hbase : IntegrableOn (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ)))
        (Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ))
          (((v.2 : ℝ) + P / H) / (v.1 : ℝ))) :=
      hcont.integrableOn_Icc
    exact hbase.mono_set Set.inter_subset_right
  rw [hEq, MeasureTheory.integral_biUnion_finset G hmeas hdisj hint]
  calc
    ‖∑ v ∈ G, ∫ x in S v, fourier h (x : AddCircle (1 : ℝ))‖
        ≤ ∑ v ∈ G, ‖∫ x in S v, fourier h (x : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ G, 1 / (π * |(h : ℝ)|) := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact setIntegral_Ioc0_inter_Icc_fourier_norm_le_t4w9
        (((v.2 : ℝ) - P / H) / (v.1 : ℝ))
        (((v.2 : ℝ) + P / H) / (v.1 : ℝ)) h hh
    _ = (G.card : ℝ) * (1 / (π * |(h : ℝ)|)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) * (1 / (π * |(h : ℝ)|)) :=
      mul_le_mul_of_nonneg_right hcardG (by positivity)
    _ = ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / (π * |(h : ℝ)|) := by ring


private theorem sum_one_div_Icc_le_log_t4w9 (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  have hq := harmonic_le_one_add_log M
  have hcast : ((harmonic M : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div]
  rwa [hcast] at hq

private theorem sum_inv_abs_int_le_t4w9 (T : Finset ℤ) (M : ℕ) (hM : 0 < M)
    (hT : ∀ h ∈ T, h ≠ 0 ∧ |h| ≤ (M : ℤ)) :
    (∑ h ∈ T, (1 : ℝ) / |(h : ℝ)|) ≤ 2 * (1 + Real.log (M : ℝ)) := by
  classical
  let g : ℤ → ℕ := fun h => Int.natAbs h
  have hsum : (∑ h ∈ T, (1 : ℝ) / |(h : ℝ)|) =
      ∑ n ∈ T.image g, ∑ h ∈ T.filter (fun h => g h = n), (1 : ℝ) / |(h : ℝ)| := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image g) (g := g)
      (fun h hh => Finset.mem_image_of_mem g hh) (fun h => (1 : ℝ) / |(h : ℝ)|)]
  have hsub : T.image g ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨h, hhT, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc]
    constructor
    · exact Int.natAbs_pos.mpr (hT h hhT).1
    · have hle : (Int.natAbs h : ℤ) ≤ (M : ℤ) := by
        rw [← Int.abs_eq_natAbs h]
        exact (hT h hhT).2
      exact_mod_cast hle
  have hfib : ∀ n ∈ T.image g,
      (∑ h ∈ T.filter (fun h => g h = n), (1 : ℝ) / |(h : ℝ)|) ≤
        2 * (1 / (n : ℝ)) := by
    intro n hn
    have hnpos : 0 < n := by
      obtain ⟨h, hhT, rfl⟩ := Finset.mem_image.mp hn
      exact Int.natAbs_pos.mpr (hT h hhT).1
    let F := T.filter (fun h => g h = n)
    have hcard : (F.card : ℝ) ≤ 2 := by
      have hsubF : F ⊆ ({(n : ℤ), -((n : ℤ))} : Finset ℤ) := by
        intro h hh
        have hg : Int.natAbs h = n := (Finset.mem_filter.mp hh).2
        rcases Int.natAbs_eq h with h1 | h1
        · rw [hg] at h1; simp [h1]
        · rw [hg] at h1; simp [h1]
      have hc : F.card ≤ 2 :=
        (Finset.card_le_card hsubF).trans Finset.card_le_two
      exact_mod_cast hc
    have hterm : ∀ h ∈ F, (1 : ℝ) / |(h : ℝ)| = 1 / (n : ℝ) := by
      intro h hh
      have hg : Int.natAbs h = n := (Finset.mem_filter.mp hh).2
      have habsR : |(h : ℝ)| = (n : ℝ) := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.abs_eq_natAbs h)
        simpa [Int.cast_abs, hg] using hcast
      rw [habsR]
    calc
      (∑ h ∈ F, (1 : ℝ) / |(h : ℝ)|) = ∑ h ∈ F, 1 / (n : ℝ) :=
        Finset.sum_congr rfl hterm
      _ = (F.card : ℝ) * (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [hsum]
  calc
    (∑ n ∈ T.image g, ∑ h ∈ T.filter (fun h => g h = n),
        (1 : ℝ) / |(h : ℝ)|)
        ≤ ∑ n ∈ T.image g, 2 * (1 / (n : ℝ)) := Finset.sum_le_sum hfib
    _ = 2 * ∑ n ∈ T.image g, (1 : ℝ) / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => by positivity)
    _ ≤ 2 * (1 + Real.log (M : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_one_div_Icc_le_log_t4w9 M) (by norm_num)


private theorem sum_inv_dist_le_log_t4w9 (S : Finset ℤ) (k : ℤ) (M : ℕ) (hM : 0 < M)
    (hbound : ∀ p ∈ S, p ≠ k → |p - k| ≤ (M : ℤ)) :
    (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) ≤
      2 * (1 + Real.log (M : ℝ)) := by
  classical
  let S' := S.filter (fun p => p ≠ k)
  let T := S'.image (fun p : ℤ => p - k)
  have hsplit : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) =
      ∑ p ∈ S', (1 : ℝ) / |((p - k : ℤ) : ℝ)| := by
    have hL : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) =
        ∑ p ∈ S, if p ≠ k then 1 / |((p - k : ℤ) : ℝ)| else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p = k <;> simp [h]
    rw [hL, show S' = S.filter (fun p => p ≠ k) from rfl, ← Finset.sum_filter]
  have hT : (∑ p ∈ S', (1 : ℝ) / |((p - k : ℤ) : ℝ)|) =
      ∑ h ∈ T, (1 : ℝ) / |(h : ℝ)| := by
    change (∑ p ∈ S.filter (fun p => p ≠ k), (1 : ℝ) / |((p - k : ℤ) : ℝ)|) =
      ∑ h ∈ (S.filter (fun p => p ≠ k)).image (fun p : ℤ => p - k),
        (1 : ℝ) / |(h : ℝ)|
    rw [Finset.sum_image (fun p _ q _ hpq => by omega)]
  have hTsub : ∀ h ∈ T, h ≠ 0 ∧ |h| ≤ (M : ℤ) := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpk : p ≠ k := (Finset.mem_filter.mp hp).2
    exact ⟨sub_ne_zero.mpr hpk, hbound p hpS hpk⟩
  calc
    (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|)
        = ∑ h ∈ T, (1 : ℝ) / |(h : ℝ)| := hsplit.trans hT
    _ ≤ 2 * (1 + Real.log (M : ℝ)) := sum_inv_abs_int_le_t4w9 T M hM hTsub

private theorem setIntegral_Ioc_zero_one_fourier_eq_zero_t4w9 (h : ℤ) (hh : h ≠ 0) :
    (∫ x in Set.Ioc (0 : ℝ) 1, fourier h (x : AddCircle (1 : ℝ))) = 0 := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_of_le hle]
  have hpi := Real.pi_pos
  have hc : (2 * π * Complex.I * (h : ℂ) : ℂ) ≠ 0 := by
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpiC, hhC, Complex.I_ne_zero]
  have hfun : (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) =
      fun x : ℝ => Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (x : ℂ)) := by
    funext x
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have hexp : Complex.exp (2 * π * Complex.I * (h : ℂ)) = 1 := by
    rw [show 2 * π * Complex.I * (h : ℂ) = (h : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hc1 : ((2 * π * Complex.I * (h : ℂ)) * ((1 : ℝ) : ℂ)) =
      (2 * π * Complex.I * (h : ℂ)) := by push_cast; ring
  have hc0 : ((2 * π * Complex.I * (h : ℂ)) * ((0 : ℝ) : ℂ)) = 0 := by push_cast; ring
  rw [hc1, hc0, hexp, Complex.exp_zero, sub_self, zero_div]

private theorem primeMinor_eq_sum_integrals_t4w9 (X Y H P : ℝ) (k : ℤ) :
    primeMinor X Y H P k =
      ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)) := by
  classical
  unfold primeMinor primeSum
  have hcont (h : ℤ) : Continuous (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hterm (p : ℕ) : IntegrableOn
      (fun α : ℝ => fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) :=
    (hcont _).integrableOn_Ioc.mono_set Set.inter_subset_left
  have hcongr : (fun α : ℝ => fourier (-k) (α : AddCircle (1 : ℝ)) *
        ∑ m ∈ (primeWindow X Y).filter Nat.Prime,
          fourier (m : ℤ) (α : AddCircle (1 : ℝ))) =
      fun α : ℝ => ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)) := by
    funext α
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm (fourier (-k) (α : AddCircle (1 : ℝ))) (fourier (p : ℤ) (α : AddCircle (1 : ℝ)))]
    rw [← fourier_add]
    congr 1
  rw [hcongr]
  exact integral_finsetSum _ (fun p _ => hterm p)


private theorem integral_minor_fourier_eq_neg_major_t4w9
    (H P : ℝ) (h : ℤ) (hh : h ≠ 0) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier h (α : AddCircle (1 : ℝ))) =
      -(∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))) := by
  have hcont : Continuous (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hint : IntegrableOn (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) := hcont.integrableOn_Ioc
  have hsplit := MeasureTheory.integral_inter_add_sdiff
    (s := Set.Ioc (0 : ℝ) 1) (t := majorArcs H P)
    (f := fun α : ℝ => fourier h (α : AddCircle (1 : ℝ)))
    (measurableSet_majorArcs H P) hint
  have hzero := setIntegral_Ioc_zero_one_fourier_eq_zero_t4w9 h hh
  have hsd : Set.Ioc (0 : ℝ) 1 \ majorArcs H P =
      Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ := by
    ext x
    simp [Set.diff_eq]
  rw [hsd] at hsplit
  have hsum : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier h (α : AddCircle (1 : ℝ))) = 0 := by
    rw [hsplit]
    exact hzero
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hsum

private theorem primeMinor_norm_le_log_t4w9
    (X Y H P : ℝ) (k : ℤ)
    (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1)
    (hX10 : 10 ≤ X) (hk : |(k : ℝ)| ≤ 4 * X) :
    ‖primeMinor X Y H P k‖ ≤
      10 * (1 + Real.log X) *
        (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π) := by
  classical
  rw [primeMinor_eq_sum_integrals_t4w9]
  let S : Finset ℤ := ((primeWindow X Y).filter Nat.Prime).image (fun p : ℕ => (p : ℤ))
  let A : ℝ := ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π
  have hsum_image : (∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))) =
      ∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ)) := by
    change (∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))) =
      ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).image (fun p : ℕ => (p : ℤ)),
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  have hterm_bound : ∀ p ∈ S,
      ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))‖ ≤
        if p = k then (1 : ℝ) else A / |((p - k : ℤ) : ℝ)| := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    by_cases hpk : (m : ℤ) = k
    · rw [if_pos hpk]
      have hzero_sub : ((m : ℤ) - k) = 0 := sub_eq_zero.mpr hpk
      rw [hzero_sub]
      have hfin : volume (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) < ⊤ := by
        refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
        simp
      have hreal : volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) ≤ 1 := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
        refine le_trans (measure_mono Set.inter_subset_left) ?_
        simp
      calc
        ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
            fourier 0 (α : AddCircle (1 : ℝ))‖
            ≤ (1 : ℝ) * volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) := by
              apply norm_setIntegral_le_of_norm_le_const hfin
              intro α _
              simp [fourier_zero]
        _ = volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) := by ring
        _ ≤ 1 := hreal
    · rw [if_neg hpk]
      have hh : ((m : ℤ) - k) ≠ 0 := sub_ne_zero.mpr hpk
      rw [integral_minor_fourier_eq_neg_major_t4w9 H P ((m : ℤ) - k) hh, norm_neg]
      have hmaj := major_fourier_integral_norm_le_t4w9 H P hP1 hH hsmall ((m : ℤ) - k) hh
      simpa [A, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmaj
  let M : ℕ := Nat.ceil (6 * X) + 1
  have hMpos : 0 < M := by omega
  have hboundM : ∀ p ∈ S, p ≠ k → |p - k| ≤ (M : ℤ) := by
    intro p hp hpk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    have hmwin : m ∈ primeWindow X Y := (Finset.mem_filter.mp hm).1
    have hmlt : (m : ℝ) < X := (Finset.mem_filter.mp hmwin).2.2
    have hrealbound : |((((m : ℤ) - k : ℤ)) : ℝ)| ≤ 6 * X := by
      have hcast : ((((m : ℤ) - k : ℤ)) : ℝ) = (m : ℝ) - (k : ℝ) := by
        push_cast; ring
      rw [hcast]
      calc
        |(m : ℝ) - (k : ℝ)| ≤ |(m : ℝ)| + |(k : ℝ)| := abs_sub _ _
        _ = (m : ℝ) + |(k : ℝ)| := by rw [abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ X + 4 * X := by linarith
        _ = 5 * X := by ring
        _ ≤ 6 * X := by nlinarith [show (0 : ℝ) ≤ X by linarith]
    have hMreal : (6 * X : ℝ) ≤ (M : ℝ) := by
      have hceil : (6 * X : ℝ) ≤ (Nat.ceil (6 * X) : ℝ) := Nat.le_ceil (6 * X)
      have hle : (Nat.ceil (6 * X) : ℝ) ≤ (M : ℝ) := by
        dsimp [M]
        push_cast
        exact le_add_of_nonneg_right (by norm_num)
      linarith
    have hrealM : |((((m : ℤ) - k : ℤ)) : ℝ)| ≤ (M : ℝ) :=
      hrealbound.trans hMreal
    have hcastM : ((|((m : ℤ) - k : ℤ)| : ℤ) : ℝ) ≤ (M : ℝ) := by
      rw [Int.cast_abs]
      exact hrealM
    exact_mod_cast hcastM
  have hHsum := sum_inv_dist_le_log_t4w9 S k M hMpos hboundM
  have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log X := by
    have hMle : (M : ℝ) ≤ X ^ 2 := by
      have hceil_lt : (Nat.ceil (6 * X) : ℝ) < 6 * X + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hMcast : (M : ℝ) = (Nat.ceil (6 * X) : ℝ) + 1 := by
        dsimp [M]; push_cast; ring
      have hX2 : (6 * X + 2 : ℝ) ≤ X ^ 2 := by nlinarith
      linarith
    have hlogle := Real.log_le_log (by positivity : 0 < (M : ℝ)) hMle
    have hX2log : Real.log (X ^ 2) = 2 * Real.log X := by
      rw [Real.log_pow]
      norm_num
    linarith
  have hHsum' : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) ≤
      4 * (1 + Real.log X) := by
    calc
      _ ≤ 2 * (1 + Real.log (M : ℝ)) := hHsum
      _ ≤ 2 * (1 + 2 * Real.log X) := by linarith
      _ ≤ 4 * (1 + Real.log X) := by linarith
  have hind : (∑ p ∈ S, if p = k then (1 : ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter]
    change (∑ p ∈ S.filter (fun p => p = k), (1 : ℝ)) ≤ 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun p => p = k) ⊆ ({k} : Finset ℤ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
      exact hp.2
    have hc : (S.filter (fun p => p = k)).card ≤ 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    exact_mod_cast hc
  have hA0 : 0 ≤ A := by positivity
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hstep1 : ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier (p - k) (α : AddCircle (1 : ℝ))‖ ≤
      (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
        A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := by
    calc
      ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))‖
          ≤ ∑ p ∈ S, ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
              fourier (p - k) (α : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S, (if p = k then (1 : ℝ) else A / |((p - k : ℤ) : ℝ)|) :=
        Finset.sum_le_sum fun p hp => hterm_bound p hp
      _ = (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
          A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpk : p = k
        · simp [hpk]
        · simp [hpk, div_eq_mul_inv]
  calc
    ‖∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))‖
        = ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
            fourier (p - k) (α : AddCircle (1 : ℝ))‖ := by rw [hsum_image]
    _ ≤ (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
        A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := hstep1
    _ ≤ 1 + A * (4 * (1 + Real.log X)) := by
      nlinarith [hind, hHsum', hA0]
    _ ≤ 10 * (1 + Real.log X) * (1 + A) := by
      nlinarith [hA0, hlogX0]


private theorem intervalNumbers_card_le_t4w9 {X H : ℝ} (hX : 0 ≤ X) (hH : 1 ≤ H) :
    ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
  classical
  have hset : intervalNumbers X H = Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊ := by
    ext n
    rw [intervalNumbers]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hnrange, hnX⟩
      have hnle : n ≤ ⌊X + H⌋₊ := by omega
      have hgt : ⌊X⌋₊ < n := by
        by_contra h
        have hnlefloor : n ≤ ⌊X⌋₊ := by omega
        have hcast : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hnlefloor
        have hfloor := Nat.floor_le hX
        linarith
      exact ⟨hgt, hnle⟩
    · rintro ⟨hgt, hnle⟩
      refine ⟨by omega, ?_⟩
      have hlt : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have hfloor : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
  rw [hset, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : X ≤ X + H))]
  have hu := Nat.floor_le (by linarith : 0 ≤ X + H)
  have hl := Nat.sub_one_lt_floor X
  linarith

private theorem roots_card_le_t4w9 (Y P : ℝ) (hY : 1 ≤ Y) :
    (((roughRoots Y P).filter (fun m => ¬m.Prime)).card : ℝ) ≤ 2 * Real.sqrt Y := by
  classical
  have hsub : (roughRoots Y P).filter (fun m => ¬m.Prime) ⊆ squareWindow Y := by
    intro m hm
    have h1 := (Finset.mem_filter.mp hm).1
    rw [roughRoots] at h1
    exact (Finset.mem_filter.mp h1).1
  have hcard1 : ((roughRoots Y P).filter (fun m => ¬m.Prime)).card ≤ (squareWindow Y).card :=
    Finset.card_le_card hsub
  have hcard2 : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    have hsub2 : squareWindow Y ⊆ Finset.range (⌊Real.sqrt Y⌋₊ + 1) := by
      intro m hm
      exact (Finset.mem_filter.mp hm).1
    have := Finset.card_le_card hsub2
    simpa [Finset.card_range] using this
  have hcard3 : ((roughRoots Y P).filter (fun m => ¬m.Prime)).card ≤ ⌊Real.sqrt Y⌋₊ + 1 :=
    hcard1.trans hcard2
  have hcast : (((roughRoots Y P).filter (fun m => ¬m.Prime)).card : ℝ) ≤
      (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast hcard3
  have hfloor := Nat.floor_le (Real.sqrt_nonneg Y)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY
  linarith

private theorem pair_middle_le_t4w9 (s R : Finset ℕ) (c : ℕ → ℕ → ℂ) (T L : ℝ)
    (hT : 1 ≤ T) (hL : 0 ≤ L)
    (hpoint : ∀ n ∈ s, ∀ m ∈ R, ‖c n m‖ ≤ L) :
    (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if |(m : ℝ) - (r : ℝ)| ≤ T then
        ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
      ≤ (R.card : ℝ) * (5 * T) * ((s.card : ℝ) * L ^ 2) := by
  classical
  let Aconst : ℝ := (s.card : ℝ) * L ^ 2
  have hA0 : 0 ≤ Aconst := by positivity
  have hinner : ∀ m ∈ R,
      (∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
      ≤ (5 * T) * Aconst := by
    intro m hm
    have hterm : ∀ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0) ≤
        if |(m : ℝ) - (r : ℝ)| ≤ T then Aconst else 0 := by
      intro r hr
      by_cases hcond : |(m : ℝ) - (r : ℝ)| ≤ T
      · rw [if_pos hcond, if_pos hcond]
        have hrR : r ∈ R := (Finset.mem_erase.mp hr).2
        calc
          (∑ n ∈ s, ‖c n m‖ * ‖c n r‖) ≤ ∑ n ∈ s, L ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hm' := hpoint n hn m hm
            have hr' := hpoint n hn r hrR
            calc ‖c n m‖ * ‖c n r‖ ≤ L * L :=
                  mul_le_mul hm' hr' (norm_nonneg _) hL
              _ = L ^ 2 := by ring
          _ = Aconst := by
            rw [Finset.sum_const, nsmul_eq_mul]
      · rw [if_neg hcond, if_neg hcond]
    calc
      (∑ r ∈ R.erase m,
          (if |(m : ℝ) - (r : ℝ)| ≤ T then
            ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
          ≤ ∑ r ∈ R.erase m, (if |(m : ℝ) - (r : ℝ)| ≤ T then Aconst else 0) :=
            Finset.sum_le_sum hterm
      _ = Aconst * (((R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ Aconst * (5 * T) := by
        have hsub : (R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) ⊆
            R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) := by
          intro r hr
          have h1 := Finset.mem_filter.mp hr
          have hmem := h1.1
          have hcond := h1.2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmem).2, hcond⟩
        have hle1 : (((R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤
            ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hle2 : ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤ 5 * T :=
          card_close_le_five_mul_t4w9 R T hT m
        exact mul_le_mul_of_nonneg_left (hle1.trans hle2) hA0
      _ = (5 * T) * Aconst := by ring
  calc
    (∑ m ∈ R, ∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
        ≤ ∑ m ∈ R, (5 * T) * Aconst := Finset.sum_le_sum hinner
    _ = (R.card : ℝ) * ((5 * T) * Aconst) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R.card : ℝ) * (5 * T) * ((s.card : ℝ) * L ^ 2) := by
      simp [Aconst]
      ring

/-- LEAF. Bound the signed correlation over the middle close pairs, where
the root gap lies between the one twelfth and one sixth powers of the window.
This is the second estimate combined by the assembly. -/
private theorem split_nonprime_close_pair_correlation_middle_t4w9 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if (windowY X ε ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
                |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hεlo hεhi
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B)
      (show (0 : ℝ) < 1 / 12 by norm_num)).bound (show (0 : ℝ) < 1 / 100 by norm_num))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B + 2 + 3 * A)
      (show (0 : ℝ) < 13 / 48 by norm_num)).bound (show (0 : ℝ) < 1 / 100000 by norm_num))
  refine ⟨1 / 144, by norm_num, 1, max (max X1 X2) 10, one_pos, ?_, ?_⟩
  · exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_max_right _ _)
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX10 : 10 ≤ X := le_trans (le_max_right (max X1 X2) 10) hX
  have hX1le : X1 ≤ X :=
    le_trans (le_trans (le_max_left X1 X2) (le_max_left (max X1 X2) 10)) hX
  have hX2le : X2 ≤ X :=
    le_trans (le_trans (le_max_right X1 X2) (le_max_left (max X1 X2) 10)) hX
  have hXpos : 0 < X := by linarith
  have hXone : (1 : ℝ) ≤ X := by linarith
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  set R := (roughRoots Y P).filter (fun m => ¬m.Prime) with hR
  have hYone : 1 ≤ Y := by
    rw [hY]
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hYpos : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    rw [hY]
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
      _ = X := Real.rpow_one X
  have hHpos : 0 < H := lt_trans (Real.rpow_pos_of_pos hXpos (1 - ε)) hlow
  have hHnonneg : 0 ≤ H := hHpos.le
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log X := by
    have hexp : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_three) (by linarith)
    exact (Real.le_log_iff_exp_le hXpos).mpr hexp
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_rpow hlog1 hB0
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP2 : P ^ 2 = Real.log X ^ (2 * B) := by
    rw [hP]
    rw [show (Real.log X ^ B) ^ 2 = (Real.log X ^ B) * (Real.log X ^ B) by ring]
    rw [← Real.rpow_add hlogpos B B]
    congr 1
    ring
  have hsmall_log : 100 * Real.log X ^ (2 * B) ≤ X ^ (1 / 12 : ℝ) := by
    have h := hX1 X hX1le
    have hn1 : ‖Real.log X ^ (2 * B)‖ = Real.log X ^ (2 * B) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _)
    have hn2 : ‖X ^ (1 / 12 : ℝ)‖ = X ^ (1 / 12 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)
    rw [hn1, hn2] at h
    linarith
  have hPsq : 100 * P ^ 2 ≤ X ^ (1 / 12 : ℝ) := by
    rw [hP2]
    exact hsmall_log
  have hpowle : X ^ (1 / 12 : ℝ) ≤ X ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
  have hP2H : 100 * P ^ 2 < H := lt_of_le_of_lt (hPsq.trans hpowle) hlow
  have hsmall : 2 * P * (P / H) < 1 := by
    have heq : 2 * P * (P / H) = 2 * P ^ 2 / H := by
      field_simp [hHpos.ne']
    rw [heq, div_lt_one hHpos]
    linarith
  let T : ℝ := Y ^ (1 / 6 : ℝ)
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact Real.one_le_rpow hYone (by norm_num)
  let L : ℝ := 10 * (1 + Real.log X) *
    (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π)
  have hL0 : 0 ≤ L := by positivity
  have hpoint : ∀ n ∈ intervalNumbers X H, ∀ m ∈ R,
      ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ ≤ L := by
    intro n hn m hm
    have hmroot : m ∈ roughRoots Y P := (Finset.mem_filter.mp hm).1
    have hmsq : m ∈ squareWindow Y := by
      rw [roughRoots] at hmroot
      exact (Finset.mem_filter.mp hmroot).1
    have hsw := Finset.mem_filter.mp hmsq
    have hm_lt_sqrt : (m : ℝ) < Real.sqrt Y := hsw.2.2
    have hmsq_ltY : (m : ℝ) ^ 2 < Y := by
      have hsq := Real.sq_sqrt hYpos.le
      have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsqrtnonneg : (0 : ℝ) ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith [hm_lt_sqrt, hsq, hmnonneg, hsqrtnonneg]
    have hmsq_ltX : (m : ℝ) ^ 2 < X := lt_of_lt_of_le hmsq_ltY hYX
    have hnX : X < (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hnle : (n : ℝ) ≤ X + H := by
      have hrange := (Finset.mem_filter.mp hn).1
      have hlefloor : n ≤ ⌊X + H⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hrange)
      exact (by exact_mod_cast hlefloor : (n : ℝ) ≤ (⌊X + H⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hnle2 : (n : ℝ) ≤ 2 * X := by linarith
    have hm2nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hk_lo : 0 < (n : ℝ) - (m : ℝ) ^ 2 := by linarith
    have hk : |(((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ))| ≤ 4 * X := by
      have hcast : ((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ) =
          (n : ℝ) - (m : ℝ) ^ 2 := by
        push_cast; ring
      rw [hcast, abs_of_pos hk_lo]
      linarith
    simpa [L] using primeMinor_norm_le_log_t4w9 X Y H P ((n : ℤ) - (m : ℤ) ^ 2)
      hP1 hHpos hsmall hX10 hk
  have hsum1 : (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if (Y ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
          |(m : ℝ) - (r : ℝ)| ≤ Y ^ (1 / 6 : ℝ)) then
        (∑ n ∈ intervalNumbers X H,
          primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
            (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))).re
      else 0)) ≤
      ∑ m ∈ R, ∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ intervalNumbers X H,
            ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ *
              ‖primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2)‖ else 0) := by
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr => ?_
    by_cases hmid : (Y ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
        |(m : ℝ) - (r : ℝ)| ≤ Y ^ (1 / 6 : ℝ))
    · have hleT : |(m : ℝ) - (r : ℝ)| ≤ T := by
        dsimp [T]
        exact hmid.2
      rw [if_pos hmid, if_pos hleT]
      calc
        (∑ n ∈ intervalNumbers X H,
          primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
            (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))).re
            ≤ ‖∑ n ∈ intervalNumbers X H,
                primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
                  (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))‖ :=
              Complex.re_le_norm _
        _ ≤ ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
                (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))‖ :=
              norm_sum_le _ _
        _ = ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ *
                ‖primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2)‖ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Complex.norm_mul, Complex.norm_conj]
    · rw [if_neg hmid]
      split_ifs with hleT
      · exact Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · exact le_rfl
  have hsum2 := pair_middle_le_t4w9 (intervalNumbers X H) R
    (fun n m => primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)) T L hTone hL0 hpoint
  have hHge1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ X ^ (1 - ε) := Real.one_le_rpow hXone (by linarith [hεhi])
    linarith
  have hcardI : ((intervalNumbers X H).card : ℝ) ≤ 2 * H :=
    intervalNumbers_card_le_t4w9 hXpos.le hHge1
  have hcardR : (R.card : ℝ) ≤ 2 * Real.sqrt Y := roots_card_le_t4w9 Y P hYone
  have hsqrtT : Real.sqrt Y * T = Y ^ (2 / 3 : ℝ) := by
    rw [show T = Y ^ (1 / 6 : ℝ) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_add hYpos (1 / 2 : ℝ) (1 / 6 : ℝ)]
    norm_num
  have hmain : (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if (Y ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
          |(m : ℝ) - (r : ℝ)| ≤ Y ^ (1 / 6 : ℝ)) then
        (∑ n ∈ intervalNumbers X H,
          primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
            (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))).re
      else 0)) ≤ 20 * H * Y ^ (2 / 3 : ℝ) * L ^ 2 := by
    calc
      (∑ m ∈ R, ∑ r ∈ R.erase m,
        (if (Y ^ (1 / 12 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
            |(m : ℝ) - (r : ℝ)| ≤ Y ^ (1 / 6 : ℝ)) then
          (∑ n ∈ intervalNumbers X H,
            primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2) *
              (starRingEnd ℂ) (primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2))).re
        else 0))
          ≤ ∑ m ∈ R, ∑ r ∈ R.erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ T then
                ∑ n ∈ intervalNumbers X H,
                  ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ *
                    ‖primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2)‖ else 0) := hsum1
      _ ≤ (R.card : ℝ) * (5 * T) * ((intervalNumbers X H).card * L ^ 2) := hsum2
      _ ≤ (2 * Real.sqrt Y) * (5 * T) * ((2 * H) * L ^ 2) := by
        have hA := mul_le_mul_of_nonneg_right hcardR (by positivity : 0 ≤ 5 * T)
        have hB := mul_le_mul_of_nonneg_right hcardI (by positivity : 0 ≤ L ^ 2)
        exact mul_le_mul hA hB (by positivity) (by positivity)
      _ = 20 * H * Y ^ (2 / 3 : ℝ) * L ^ 2 := by
        calc
          (2 * Real.sqrt Y) * (5 * T) * ((2 * H) * L ^ 2)
              = 20 * H * (Real.sqrt Y * T) * L ^ 2 := by ring
          _ = 20 * H * Y ^ (2 / 3 : ℝ) * L ^ 2 := by rw [hsqrtT]
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hfloorP : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hPpos.le
  have hfloor1 : (⌊P⌋₊ : ℝ) + 1 ≤ 2 * P := by linarith
  have hAP : 1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π ≤ 3 * P ^ 2 := by
    have hnum : ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) ≤ 2 * P ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (⌊P⌋₊ : ℝ) := by positivity
      calc
        (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ (⌊P⌋₊ : ℝ) * (2 * P) :=
          mul_le_mul_of_nonneg_left hfloor1 hnonneg
        _ ≤ P * (2 * P) := mul_le_mul_of_nonneg_right hfloorP (by positivity)
        _ = 2 * P ^ 2 := by ring
    have hpi_pos : 0 < π := Real.pi_pos
    have hdiv : ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π ≤ 2 * P ^ 2 := by
      rw [div_le_iff₀ hpi_pos]
      calc
        (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ 2 * P ^ 2 := hnum
        _ = (2 * P ^ 2) * 1 := by ring
        _ ≤ (2 * P ^ 2) * π :=
          mul_le_mul_of_nonneg_left hpi1 (by positivity)
    have hP2ge : 1 ≤ P ^ 2 := by
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ P * P := mul_le_mul hP1 hP1 (by norm_num) (by linarith)
        _ = P ^ 2 := by ring
    linarith
  have hL_le : L ≤ 60 * Real.log X ^ (2 * B + 1) := by
    have hlogXle : 10 * (1 + Real.log X) ≤ 20 * Real.log X := by linarith
    have hA0' : 0 ≤ 1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π := by positivity
    calc
      L = 10 * (1 + Real.log X) *
            (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π) := rfl
      _ ≤ (20 * Real.log X) * (3 * P ^ 2) :=
        mul_le_mul hlogXle hAP hA0' (by positivity)
      _ = 60 * Real.log X * P ^ 2 := by ring
      _ = 60 * Real.log X ^ (2 * B + 1) := by
        rw [hP2]
        have hmul : Real.log X * Real.log X ^ (2 * B) =
            Real.log X ^ (2 * B + 1) := by
          have h := Real.rpow_add hlogpos (2 * B) (1 : ℝ)
          rw [Real.rpow_one] at h
          rw [h]
          ring
        rw [show 60 * Real.log X * Real.log X ^ (2 * B) =
            60 * (Real.log X * Real.log X ^ (2 * B)) by ring, hmul]
  have hL2_le : L ^ 2 ≤ 3600 * Real.log X ^ (4 * B + 2) := by
    have hsq := pow_le_pow_left₀ hL0 hL_le 2
    calc
      L ^ 2 ≤ (60 * Real.log X ^ (2 * B + 1)) ^ 2 := hsq
      _ = 3600 * (Real.log X ^ (2 * B + 1)) ^ 2 := by ring
      _ = 3600 * Real.log X ^ ((2 * B + 1) * 2) := by
        rw [← Real.rpow_mul_natCast hlogpos.le (2 * B + 1) 2]
        norm_num
      _ = 3600 * Real.log X ^ (4 * B + 2) := by
        have hexp : (2 * B + 1) * 2 = 4 * B + 2 := by ring
        rw [hexp]
  have hlog3pos : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hlogpos _
  have hlog3nonneg : 0 ≤ Real.log X ^ (3 * A) := hlog3pos.le
  have hL2log : L ^ 2 * Real.log X ^ (3 * A) ≤
      3600 * Real.log X ^ (4 * B + 2 + 3 * A) := by
    calc
      L ^ 2 * Real.log X ^ (3 * A) ≤
          (3600 * Real.log X ^ (4 * B + 2)) * Real.log X ^ (3 * A) :=
        mul_le_mul_of_nonneg_right hL2_le hlog3nonneg
      _ = 3600 * (Real.log X ^ (4 * B + 2) * Real.log X ^ (3 * A)) := by ring
      _ = 3600 * Real.log X ^ (4 * B + 2 + 3 * A) := by
        rw [← Real.rpow_add hlogpos (4 * B + 2) (3 * A)]
  have hlogD : 100000 * Real.log X ^ (4 * B + 2 + 3 * A) ≤ X ^ (13 / 48 : ℝ) := by
    have h := hX2 X hX2le
    have hn1 : ‖Real.log X ^ (4 * B + 2 + 3 * A)‖ =
        Real.log X ^ (4 * B + 2 + 3 * A) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _)
    have hn2 : ‖X ^ (13 / 48 : ℝ)‖ = X ^ (13 / 48 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)
    rw [hn1, hn2] at h
    linarith
  have hXpow_le_Y : X ^ (13 / 48 : ℝ) ≤ Y ^ (1 / 3 : ℝ) := by
    have hYrpow : Y = X ^ (7 / 12 + ε / 2) := by rw [hY]; rfl
    have hY13 : Y ^ (1 / 3 : ℝ) = X ^ ((7 / 12 + ε / 2) * (1 / 3)) := by
      rw [hYrpow, ← Real.rpow_mul hXpos.le]
    rw [hY13]
    apply Real.rpow_le_rpow_of_exponent_le hXone
    have hexp : (7 / 12 + ε / 2) * (1 / 3) = 7 / 36 + ε / 6 := by ring
    rw [hexp]
    linarith [hεlo]
  have hLbound : 20 * L ^ 2 * Real.log X ^ (3 * A) ≤ Y ^ (1 / 3 : ℝ) := by
    have h1 : L ^ 2 * Real.log X ^ (3 * A) ≤
        3600 * Real.log X ^ (4 * B + 2 + 3 * A) := hL2log
    have h2 : 3600 * Real.log X ^ (4 * B + 2 + 3 * A) ≤
        (3600 / 100000 : ℝ) * X ^ (13 / 48 : ℝ) := by
      have := hlogD
      linarith
    have h3 : (3600 / 100000 : ℝ) * X ^ (13 / 48 : ℝ) ≤
        (1 / 20 : ℝ) * Y ^ (1 / 3 : ℝ) := by
      have hnonneg : 0 ≤ X ^ (13 / 48 : ℝ) := Real.rpow_nonneg hXpos.le _
      have hc : (3600 / 100000 : ℝ) ≤ 1 / 20 := by norm_num
      calc
        (3600 / 100000 : ℝ) * X ^ (13 / 48 : ℝ) ≤
            (1 / 20 : ℝ) * X ^ (13 / 48 : ℝ) :=
          mul_le_mul_of_nonneg_right hc hnonneg
        _ ≤ (1 / 20 : ℝ) * Y ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hXpow_le_Y (by norm_num)
    calc
      20 * L ^ 2 * Real.log X ^ (3 * A)
          = 20 * (L ^ 2 * Real.log X ^ (3 * A)) := by ring
      _ ≤ 20 * (3600 * Real.log X ^ (4 * B + 2 + 3 * A)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 20 * (3600 * Real.log X ^ (4 * B + 2 + 3 * A)) := rfl
      _ ≤ 20 * ((3600 / 100000 : ℝ) * X ^ (13 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 20 * ((1 / 20 : ℝ) * Y ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = Y ^ (1 / 3 : ℝ) := by ring
  have hcore : 20 * L ^ 2 * Y ^ (2 / 3 : ℝ) ≤ Y / Real.log X ^ (3 * A) := by
    rw [le_div_iff₀ hlog3pos]
    have hY23 := Real.rpow_nonneg hYpos.le (2 / 3 : ℝ)
    have hprod := mul_le_mul_of_nonneg_right hLbound hY23
    calc
      20 * L ^ 2 * Y ^ (2 / 3 : ℝ) * Real.log X ^ (3 * A)
          = (20 * L ^ 2 * Real.log X ^ (3 * A)) * Y ^ (2 / 3 : ℝ) := by ring
      _ ≤ Y ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) := hprod
      _ = Y := by
        rw [← Real.rpow_add hYpos (1 / 3 : ℝ) (2 / 3 : ℝ)]
        norm_num
  have hfinal := mul_le_mul_of_nonneg_left hcore hHnonneg
  have hfinal2 : 20 * H * Y ^ (2 / 3 : ℝ) * L ^ 2 ≤
      1 * H * Y / Real.log X ^ (3 * A) := by
    calc
      20 * H * Y ^ (2 / 3 : ℝ) * L ^ 2
          = H * (20 * L ^ 2 * Y ^ (2 / 3 : ℝ)) := by ring
      _ ≤ H * (Y / Real.log X ^ (3 * A)) := hfinal
      _ = 1 * H * Y / Real.log X ^ (3 * A) := by ring
  exact hmain.trans hfinal2


/-- LEAF. The signed correlation over the close nonprime root pairs, the
regime where the two members of a pair differ by at most the window raised to
the one sixth power and the quadratic phase oscillates slowly between them.
One estimate for this regime: the partial sum does not cancel between
neighbouring roots, and the saving comes from the minor arc coefficients of
the prime sum. -/
theorem split_nonprime_close_pair_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, near₁⟩ := split_nonprime_close_pair_correlation_near_t4w9 A hA
  obtain ⟨B₂, hB₂, middle₁⟩ := split_nonprime_close_pair_correlation_middle_t4w9 A hA
  refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, near₂⟩ :=
    near₁ B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, middle₂⟩ :=
    middle₁ B ((le_max_right _ _).trans hB) ε hεlo hεhi
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, C₁ + C₂, max X₁ X₂, add_pos hC₁ hC₂,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ ((le_max_left X₁ X₂).trans hX)
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
  have hx₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ η₂]))
  have h1 := near₂ X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h2 := middle₂ X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  rw [split_nonprime_close_pair_sum_split_t4w9 X H B ε hYone]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C₁ + C₂) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

/-- LEAF. The signed correlation over the spread nonprime root pairs, the
regime where the two members of a pair differ by more than the window raised
to the one sixth power and the quadratic phase oscillates between them. One
estimate for this regime: the separated frequencies give cancellation of the
squared-root exponential sum against the minor arc coefficients of the prime
sum. -/
theorem split_nonprime_spread_pair_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- The sealed statement for the nonprime rough root correlation, proved from
the three leaves above with no sorry: regroup the off diagonal by root pairs,
split the pairs into the close and the spread regime at the window raised to
the one sixth power, apply the two correlation leaves, and take the sum of
the two constants with the smaller of the two saving exponents. -/
theorem nonprime_root_correlation_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, close₁⟩ := split_nonprime_close_pair_correlation A hA
  obtain ⟨B₂, hB₂, spread₁⟩ := split_nonprime_spread_pair_correlation A hA
  refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, close₂⟩ :=
    close₁ B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, spread₂⟩ :=
    spread₁ B ((le_max_right _ _).trans hB) ε hεlo hεhi
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, C₁ + C₂, max X₁ X₂, add_pos hC₁ hC₂,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ ((le_max_left X₁ X₂).trans hX)
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
  have hx₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ η₂]))
  have h1 := close₂ X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h2 := spread₂ X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  rw [split_nonprime_pair_reorder X H B ε]
  rw [show
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re) =
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
          ((if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
            else 0) +
           (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
            else 0))) from
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by
        by_cases hcond : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)
        · rw [ite_eq_left hcond, ite_eq_right (not_lt.mpr hcond), add_zero]
        · have hfar : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge hcond
          rw [ite_eq_right hcond, ite_eq_left hfar, zero_add]]
  simp only [Finset.sum_add_distrib]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C₁ + C₂) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end
end LeanLab.KumchevLiu2007.Recut932
