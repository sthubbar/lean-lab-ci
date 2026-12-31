import LeanLab.BHP1997.DecompF9758
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving

open MeasureTheory Real
open LeanLab.BHP1997.Upper312Route

/-- The integral of `1 / log` on `[3, 4]` is positive. -/
private lemma integral_one_div_log_pos_three_four_q4x9m :
    (0 : ℝ) < ∫ w in (3 : ℝ)..4, 1 / Real.log w := by
  have hcont : ContinuousOn (fun w : ℝ => 1 / Real.log w) (Set.uIcc (3 : ℝ) 4) := by
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      intro x hx
      simp only [Set.mem_Icc] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hx.1]
    · intro x hx
      simp only [Set.mem_Icc] at hx
      exact (Real.log_pos (by linarith [hx.1])).ne'
  have hint : IntervalIntegrable (fun w : ℝ => 1 / Real.log w) volume 3 4 :=
    hcont.intervalIntegrable
  have hintc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / Real.log 4) volume 3 4 :=
    intervalIntegrable_const
  have hle : ∫ w in (3 : ℝ)..4, ((1 : ℝ) / Real.log 4) ≤ ∫ w in (3 : ℝ)..4, 1 / Real.log w := by
    refine intervalIntegral.integral_mono_on (a := (3 : ℝ)) (b := 4) (by norm_num) hintc hint ?_
    intro x hx
    simp only [Set.mem_Icc] at hx
    have hlog : Real.log x ≤ Real.log 4 :=
      Real.log_le_log (by linarith [hx.1]) hx.2
    have hxpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    exact one_div_le_one_div_of_le hxpos hlog
  have hval : ∫ w in (3 : ℝ)..4, ((1 : ℝ) / Real.log 4) = 1 / Real.log 4 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have hpos : (0 : ℝ) < 1 / Real.log 4 := by
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  linarith

private lemma s219fAdm_false_235_q4x9m {ε x t : ℝ} (v : ℝ) :
    ¬ s219fAdm ε x t ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) v := by
  intro h
  unfold s219fAdm at h
  have h32 : ((5 : ℕ) : ℝ) < ((3 : ℕ) : ℝ) := h.2.2.2.1
  norm_num at h32

/-- Counterexample to the pointwise error bound: with the trivial empty admissible set and the
reversed interval `(4, 3]`, the conclusion asks a positive quantity to be at most zero. -/
theorem not_s219f_interval_pnt_error :
    ¬ (type_of% @LeanLab.BHP1997.Upper312Route.s219f_interval_pnt_error) := by
  intro h
  have hε : (0 : ℝ) < 1 / 10 ^ 9 := by norm_num
  have hε8 : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8 := by norm_num
  have hprime_two : Nat.Prime 2 := Nat.prime_two
  have hprime_three : Nat.Prime 3 := Nat.prime_three
  have hprime_five : Nat.Prime 5 := Nat.prime_five
  -- the PNT-with-log-saving input in exactly the required uniform form
  have hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) :=
    LeanLab.BHP1997.Upper312Route.prime_count_interval_log_saving_proved
  obtain ⟨C, hC⟩ := h (ε := (1 : ℝ) / 10 ^ 9) hε hε8 hpnt 1 (by norm_num)
  have hx : (0 : ℝ) < 1 := by norm_num
  have ht1 : (1 : ℝ) ^ (11 / 20 + (1 : ℝ) / 10 ^ 9) ≤ 1 := by
    rw [Real.one_rpow]
  have ht2 : (1 : ℝ) ≤ 2 * (1 : ℝ) ^ (11 / 20 + (1 : ℝ) / 10 ^ 9) := by
    rw [Real.one_rpow]; norm_num
  have hcover : ∀ v : ℝ,
      s219fAdm ((1 : ℝ) / 10 ^ 9) 1 1 ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) v ↔
        ∃ iv ∈ ([( (4 : ℝ), (3 : ℝ))] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    intro v
    constructor
    · intro hv
      exact absurd hv (s219fAdm_false_235_q4x9m v)
    · rintro ⟨iv, hiv, h1, h2⟩
      simp only [List.mem_singleton] at hiv
      subst hiv
      linarith
  have hmem : ((4 : ℝ), (3 : ℝ)) ∈ ([( (4 : ℝ), (3 : ℝ))] : List (ℝ × ℝ)) := by simp
  have hbound := hC 1 1 hx ht1 ht2 2 3 5 hprime_two hprime_three hprime_five
    [((4 : ℝ), (3 : ℝ))] hcover 4 3 hmem
  have hIoc : Finset.Ioc ⌊(4 : ℝ)⌋₊ ⌊(3 : ℝ)⌋₊ = (∅ : Finset ℕ) := by
    rw [show ⌊(4 : ℝ)⌋₊ = 4 from Nat.floor_ofNat 4,
      show ⌊(3 : ℝ)⌋₊ = 3 from Nat.floor_ofNat 3]
    exact Finset.Ioc_eq_empty_iff.mpr (by norm_num)
  have hLHSval :
      |(((((Finset.Ioc ⌊(4 : ℝ)⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
          ∫ w in (4 : ℝ)..3, 1 / Real.log w)| =
        ∫ w in (3 : ℝ)..4, 1 / Real.log w := by
    rw [hIoc]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_sub]
    rw [intervalIntegral.integral_symm (a := (3 : ℝ)) (b := 4)]
    rw [neg_neg, abs_of_pos integral_one_div_log_pos_three_four_q4x9m]
  have hRval :
      C * (1 / (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))) *
          Real.log 1 ^ (-(1 : ℝ)) = 0 := by
    rw [Real.log_one, Real.zero_rpow (by norm_num : (-(1 : ℝ)) ≠ 0)]
    ring
  rw [hLHSval, hRval] at hbound
  linarith [integral_one_div_log_pos_three_four_q4x9m]
