import LeanLab.BHP1997.DecompF9758

open MeasureTheory Real
open LeanLab.BHP1997.Upper312Route

/-- One half of the witness: the integral of `1 / log` on `[3, 4]` is positive. -/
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

/-- At the witness parameters `p1 = 2, p2 = 3, p3 = 5`, admissibility is impossible since
`p3 < p2` fails. -/
private lemma s219fAdm_false_235_q4x9m {ε x t : ℝ} (v : ℝ) :
    ¬ s219fAdm ε x t ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) v := by
  intro h
  unfold s219fAdm at h
  have h32 : ((5 : ℕ) : ℝ) < ((3 : ℕ) : ℝ) := h.2.2.2.1
  norm_num at h32

/-- Counterexample: a reversed interval `(4, 3]` covers the empty admissible set and contributes a
negative integral. -/
theorem not_s219f_inner_as_interval_integral :
    ¬ (type_of% @LeanLab.BHP1997.Upper312Route.s219f_inner_as_interval_integral) := by
  intro h
  have hε : (0 : ℝ) < 1 / 10 ^ 9 := by norm_num
  have hε8 : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8 := by norm_num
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
  have heq := h (ε := (1 : ℝ) / 10 ^ 9) hε hε8 1 1 hx ht1 ht2 2 3 5
    Nat.prime_two Nat.prime_three Nat.prime_five [( (4 : ℝ), (3 : ℝ))] hcover
  have hL : s219fInner ((1 : ℝ) / 10 ^ 9) 1 1 ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) = 0 := by
    classical
    unfold s219fInner
    have hzero : ∀ v : ℝ,
        (if s219fAdm ((1 : ℝ) / 10 ^ 9) 1 1 ((2 : ℕ) : ℝ) ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) v
          then 1 / Real.log v else 0) = 0 := by
      intro v
      rw [ite_eq_right (s219fAdm_false_235_q4x9m v)]
    simp_rw [hzero]
    simp
  have hR : (([( (4 : ℝ), (3 : ℝ))] : List (ℝ × ℝ)).map
      (fun iv : ℝ × ℝ => ∫ w in iv.1..iv.2, 1 / Real.log w)).sum =
      ∫ w in (4 : ℝ)..3, 1 / Real.log w := by
    simp
  rw [hL, hR] at heq
  have hneg : ∫ w in (4 : ℝ)..3, 1 / Real.log w < 0 := by
    rw [intervalIntegral.integral_symm (a := (3 : ℝ)) (b := 4)]
    linarith [integral_one_div_log_pos_three_four_q4x9m]
  linarith
