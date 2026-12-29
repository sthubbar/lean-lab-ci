import LeanLab.KumchevLiu2007.SPLIT_nonprime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF. Split the close-pair sum into the nearer pairs and the remaining
middle pairs at the smaller gap threshold. This is the finite-sum partition
used before the two correlation estimates. -/
theorem split_nonprime_close_pair_sum_split (X H B ε : ℝ)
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

private theorem card_close_le_k7q2 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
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

private theorem card_close_le_five_mul_k7q2 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤ 5 * T := by
  have h := card_close_le_k7q2 R T hT m
  have hcast : ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤
      ((2 * Nat.ceil T + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcast' : ((2 * Nat.ceil T + 1 : ℕ) : ℝ) = 2 * (Nat.ceil T : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast'] at hcast
  nlinarith

private theorem sum_pair_close_le_k7q2 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T)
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
        (card_close_le_five_mul_k7q2 R T hT m)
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

private theorem near_sum_le_k7q2 (s R : Finset ℕ) (c : ℕ → ℕ → ℂ) (T : ℝ) (hT : 1 ≤ T)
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
    have hb1 : Sm ≤ 5 * T * ∑ m ∈ R, A m := sum_pair_close_le_k7q2 R T hT A hA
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

private theorem shifted_square_fiber_card_sharp_k7q2 (X Y H : ℝ) (hX : 0 ≤ X)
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

private theorem minor_diagonal_bound_sharp_k7q2 {X Y H : ℝ} (P : ℝ) (hX : 0 ≤ X)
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
        (shifted_square_fiber_card_sharp_k7q2 X Y H hX hH hY roots hroots k)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (primeMinor_bessel H P hXY hY indices)
        (by have := div_nonneg hH (Real.sqrt_nonneg Y); linarith)

/-- LEAF. Bound the signed correlation over the nearer close pairs, where
the root gap is at most the window raised to the one twelfth power. This is
the first of the two estimates combined by the assembly. -/
theorem split_nonprime_close_pair_correlation_near (A : ℝ) (hA : 2 ≤ A) :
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
  have hD := minor_diagonal_bound_sharp_k7q2 P hXpos.le hHnonneg
    (sub_nonneg.mpr hYX) hYone R hRsub
  have hS := near_sum_le_k7q2 (intervalNumbers X H) R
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


/-- LEAF. Bound the signed correlation over the middle close pairs, where
the root gap lies between the one twelfth and one sixth powers of the window.
This is the second estimate combined by the assembly. -/
theorem split_nonprime_close_pair_correlation_middle (A : ℝ) (hA : 2 ≤ A) :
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
  sorry

/-- Combine the near and middle correlation estimates after partitioning the
close-pair sum at the smaller gap threshold. -/
theorem split_nonprime_close_pair_correlation_split (A : ℝ) (hA : 2 ≤ A) :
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
  obtain ⟨B₁, hB₁, near₁⟩ := split_nonprime_close_pair_correlation_near A hA
  obtain ⟨B₂, hB₂, middle₁⟩ := split_nonprime_close_pair_correlation_middle A hA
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
  rw [split_nonprime_close_pair_sum_split X H B ε hYone]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C₁ + C₂) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end
end LeanLab.KumchevLiu2007.Recut932
