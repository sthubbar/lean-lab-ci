import LeanLab.HelfgottMajor.ZeroCount1623

/-!
Lower bounds from the signed zero count in Helfgott's book, Part IV, page 431.
The proof of Lemma 16.9 cites the main term and display 16.21 gives its error.
Both endpoint errors enter a lower bound for the positive tail in P0014 display 4.33.

AI wrote this Lean code. Binary Goldbach is open.
-/

open Real MeasureTheory Set
open LeanLab.HelfgottMajor.ZeroCount1623

namespace LeanLab.HelfgottMajor.PairingWindow937

/-- The signed zero count main term grows at least as fast as its derivative at the
lower endpoint. This is the main term in Helfgott Part IV, proof of Lemma 16.9. -/
theorem book_main_increment_floor (q : ℕ) [NeZero q] {t d : ℝ}
    (ht : 0 < t) (hd : 0 ≤ d) :
    d / (2 * π) * log ((q : ℝ) * t / (2 * π)) ≤ bookMain q (t + d) - bookMain q t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have htd : 0 < t + d := by positivity
  have hqt : 0 < (q : ℝ) * t := by positivity
  have hqtd : 0 < (q : ℝ) * (t + d) := by positivity
  have hshift : log ((q : ℝ) * (t + d)) = log ((q : ℝ) * t) + log ((t + d) / t) := by
    rw [← log_mul hqt.ne' (by positivity : (t + d) / t ≠ 0)]
    congr 1
    field_simp
  have hlog : d / (t + d) ≤ log ((t + d) / t) := by
    convert one_sub_inv_le_log_of_pos (show 0 < (t + d) / t by positivity) using 1
    field_simp
    ring
  have hprod := mul_le_mul_of_nonneg_left hlog htd.le
  rw [mul_div_cancel₀ d htd.ne'] at hprod
  unfold bookMain
  rw [log_div hqt.ne' (by positivity : 2 * π ≠ 0),
    log_div hqtd.ne' (by positivity), log_div hqt.ne' (by positivity),
    log_mul (by positivity : 2 * π ≠ 0) (exp_pos 1).ne', log_exp, hshift]
  have hdiff : 0 ≤ ((t + d) * log ((t + d) / t) - d) / (2 * π) :=
    div_nonneg (sub_nonneg.mpr hprod) (by positivity)
  calc
    _ ≤ d / (2 * π) * (log ((q : ℝ) * t) - log (2 * π)) +
        ((t + d) * log ((t + d) / t) - d) / (2 * π) := le_add_of_nonneg_right hdiff
    _ = _ := by ring

/-- The book main term grows over twenty units by more than the two endpoint errors. -/
theorem book_twenty_unit_count_floor (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    2.88 * (log ((q : ℝ) * T) - 4.6) + 0.08 ≤
      bookMain q (T + 20) - bookMain q T - bookError q (T + 20) - bookError q T := by
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog100 : 4.6 ≤ log (100 : ℝ) := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, log_pow, log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have hqT : (100 : ℝ) ≤ (q : ℝ) * T := by
    exact hT.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0.le)
  have hlog : 4.6 ≤ log ((q : ℝ) * T) :=
    hlog100.trans (log_le_log (by norm_num) hqT)
  have hlogpi : log (2 * π) ≤ 2 := by
    rw [log_le_iff_le_exp (by positivity), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [pi_lt_d4, exp_one_gt_d9, sq_nonneg (exp 1 - 2.7182818283)]
  have hcoef : 3.18 ≤ 20 / (2 * π) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
    linarith [pi_lt_d4]
  have hqt : 0 < (q : ℝ) * T := by positivity
  have hshift : log ((q : ℝ) * (T + 20)) =
      log ((q : ℝ) * T) + log ((T + 20) / T) := by
    rw [← log_mul hqt.ne' (by positivity : (T + 20) / T ≠ 0)]
    congr 1
    field_simp
  have hupper : log ((T + 20) / T) ≤ 0.2 := by
    calc
      _ ≤ (T + 20) / T - 1 := log_le_sub_one_of_pos (by positivity)
      _ = 20 / T := by
        field_simp
        ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < T)).mpr (by linarith)
  have hmain := book_main_increment_floor q hT0 (show (0 : ℝ) ≤ 20 by norm_num)
  rw [log_div hqt.ne' (by positivity)] at hmain
  have hmain' := (mul_le_mul hcoef (show log ((q : ℝ) * T) - 2 ≤
    log ((q : ℝ) * T) - log (2 * π) by linarith) (by linarith) (by positivity)).trans hmain
  unfold bookError
  rw [hshift]
  linarith only [hmain', hupper]

/-- The signed count with its two endpoint errors gives a lower bound in a window of
twenty-one units. Starting the count one unit above T keeps a zero at T out of the bound. -/
theorem positive_window_mult_floor_of_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 100 ≤ T)
    (hcount : ∀ t : ℝ, 1 ≤ t → |bookCount χ t - bookMain q t| ≤ bookError q t) :
    2.88 * (log ((q : ℝ) * (T + 1)) - 4.6) + 0.08 ≤
      ∑ ρ ∈ (stripZeros_finite χ (T + 21)).toFinset.filter (fun ρ => T < ρ.im),
        (mult χ ρ : ℝ) := by
  classical
  let S := T + 1
  let U := T + 21
  let A := (stripZeros_finite χ S).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  let B := (stripZeros_finite χ U).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  have hSU : S + 20 = U := by dsimp [S, U]; ring
  have hA {ρ : ℂ} (hρ : ρ ∈ A) : ρ ∈ stripZeros χ S ∧ 0 ≤ ρ.im := by
    simpa [A, Finset.mem_filter, Set.Finite.mem_toFinset] using hρ
  have hB {ρ : ℂ} (hρ : ρ ∈ B) : ρ ∈ stripZeros χ U ∧ 0 ≤ ρ.im := by
    simpa [B, Finset.mem_filter, Set.Finite.mem_toFinset] using hρ
  have hAB : A ⊆ B := by
    intro ρ hρ
    obtain ⟨⟨hz, h0, h1, hheight⟩, him⟩ := hA hρ
    simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨hz, h0, h1, hheight.trans (by linarith [hSU])⟩, him⟩
  have hfilter : B.filter (fun ρ => ρ ∈ A) = A := by
    ext ρ
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hρ => ⟨hAB hρ, hρ⟩⟩
  have hlower := book_twenty_unit_count_floor q (T := S) (by dsimp [S]; linarith)
  rw [hSU] at hlower
  have hcountS := abs_le.mp (hcount S (by dsimp [S]; linarith))
  have hcountU := abs_le.mp (hcount U (by dsimp [U]; linarith))
  change _ ≤ ∑ ρ ∈ (stripZeros_finite χ U).toFinset.filter (fun ρ => T < ρ.im),
    (mult χ ρ : ℝ)
  calc
    _ ≤ bookCount χ U - bookCount χ S := by linarith only [hlower, hcountS.2, hcountU.1]
    _ = ∑ ρ ∈ B, (halfWeight U ρ.im * (mult χ ρ : ℝ) -
          if ρ ∈ A then halfWeight S ρ.im * (mult χ ρ : ℝ) else 0) := by
      change (∑ ρ ∈ B, halfWeight U ρ.im * (mult χ ρ : ℝ)) -
        (∑ ρ ∈ A, halfWeight S ρ.im * (mult χ ρ : ℝ)) = _
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter]
    _ ≤ ∑ ρ ∈ B, if T < ρ.im then (mult χ ρ : ℝ) else 0 := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hmult : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
      by_cases hTρ : T < ρ.im
      · simp only [hTρ, ite_true]
        have hw : halfWeight U ρ.im ≤ 1 := by unfold halfWeight; split_ifs <;> norm_num
        have hs : 0 ≤ (if ρ ∈ A then halfWeight S ρ.im * (mult χ ρ : ℝ) else 0) := by
          unfold halfWeight
          split_ifs <;> positivity
        have hu := mul_le_mul_of_nonneg_right hw hmult
        linarith
      · simp only [hTρ, ite_false]
        obtain ⟨⟨hz, h0, h1, _⟩, him⟩ := hB hρ
        have himS : ρ.im < S := by dsimp [S]; linarith [not_lt.mp hTρ]
        have himU : ρ.im < U := by linarith [hSU]
        have hρA : ρ ∈ A := by
          simp only [A, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨hz, h0, h1, by rw [abs_of_nonneg him]; exact himS.le⟩, him⟩
        simp [hρA, halfWeight, himS.ne, himU.ne]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext ρ
      simp only [B, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hρ, _⟩, hheight⟩
        exact ⟨hρ, hheight⟩
      · rintro ⟨hρ, hheight⟩
        exact ⟨⟨hρ, by linarith⟩, hheight⟩

/-- Any nonnegative decreasing weight on the positive ordinates has this tail lower
bound from the signed count and the twenty-one-unit window. -/
theorem positive_weighted_tail_floor_of_count (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 100 ≤ T)
    (hcount : ∀ t : ℝ, 1 ≤ t → |bookCount χ t - bookMain q t| ≤ bookError q t)
    (weight : ℝ → ℝ) (hweight : AntitoneOn weight (Set.Ici T))
    (hnonneg : ∀ t ≥ T, 0 ≤ weight t)
    (hsum : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} => (mult χ ρ : ℝ) * weight ρ.val.im)) :
    (2.88 * (log ((q : ℝ) * (T + 1)) - 4.6) + 0.08) * weight (T + 21) ≤
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, (mult χ ρ : ℝ) * weight ρ.val.im := by
  classical
  let A := (stripZeros_finite χ (T + 21)).toFinset.filter (fun ρ => T < ρ.im)
  let P := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}
  have hwindow {ρ : ℂ} (hρ : ρ ∈ A) : ρ ∈ stripZeros χ (T + 21) ∧ T < ρ.im := by
    simpa only [A, Finset.mem_filter, Set.Finite.mem_toFinset] using hρ
  let e : {ρ // ρ ∈ A} ↪ P :=
    ⟨fun ρ => ⟨ρ.val, by
      obtain ⟨⟨hz, h0, h1, _⟩, hheight⟩ := hwindow ρ.property
      exact ⟨hz, h0, h1, by linarith, hheight⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : P => x.val) h)⟩
  have hconst : 0 ≤ weight (T + 21) := hnonneg _ (by linarith)
  calc
    _ ≤ (∑ ρ ∈ A, (mult χ ρ : ℝ)) * weight (T + 21) :=
      mul_le_mul_of_nonneg_right (positive_window_mult_floor_of_count q χ hT hcount) hconst
    _ = ∑ ρ ∈ A, (mult χ ρ : ℝ) * weight (T + 21) := Finset.sum_mul ..
    _ ≤ ∑ ρ ∈ A, (mult χ ρ : ℝ) * weight ρ.im := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨⟨_, _, _, habs⟩, hheight⟩ := hwindow hρ
      exact mul_le_mul_of_nonneg_left
        (hweight hheight.le (by linarith : T ≤ T + 21) ((le_abs_self _).trans habs))
        (Nat.cast_nonneg _)
    _ = ∑ ρ ∈ A.attach.map e, (mult χ ρ : ℝ) * weight ρ.val.im := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach A (fun ρ => (mult χ ρ : ℝ) * weight ρ.im)).symm
    _ ≤ _ := hsum.sum_le_tsum _ fun ρ _ =>
      mul_nonneg (Nat.cast_nonneg _) (hnonneg _ ρ.property.2.2.2.2.le)

/-- At conductor five and height one hundred the endpoint term alone exceeds the
budget obtained by multiplying the exponential window lower bound by 4.226. -/
theorem endpoint_error_exceeds_positive_window_budget :
    4.226 * (2.88 * (log (5 * (100 + 1)) - 4.6) + 0.08) *
        exp (-0.1598 * (100 + 21)) <
      2 * bookError 5 100 * exp (-0.1598 * 100) := by
  have he (n : ℕ) : (2.7 : ℝ) ^ n ≤ exp (n : ℝ) := by
    rw [← mul_one (n : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n
  have hlog : log (5 * (100 + 1)) ≤ 7 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    exact (show (5 : ℝ) * (100 + 1) ≤ 2.7 ^ 7 by norm_num).trans (he 7)
  have hcoef : 4.226 * (2.88 * (log (5 * (100 + 1)) - 4.6) + 0.08) < 30 := by
    calc
      _ ≤ (4.226 : ℝ) * (2.88 * (7 - 4.6) + 0.08) := by gcongr
      _ < 30 := by norm_num
  have herror : (6.778 : ℝ) ≤ 2 * bookError 5 100 := by
    have hE : (3.389 : ℝ) ≤ bookError 5 100 := by
      change 3.389 ≤ 0.15 * log ((5 : ℝ) * 100) + 3.389
      exact le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (log_nonneg (show (1 : ℝ) ≤ 5 * 100 by norm_num)))
    linarith only [hE]
  have he3 : (19 : ℝ) ≤ exp 3.3558 := by
    calc
      _ ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ exp 3 := he 3
      _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have hsplit : exp (-0.1598 * 100) = exp 3.3558 * exp (-0.1598 * (100 + 21)) := by
    rw [← exp_add]
    norm_num
  rw [hsplit, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  have hproduct := mul_le_mul herror he3 (by norm_num : (0 : ℝ) ≤ 19)
    (show 0 ≤ 2 * bookError 5 100 by linarith)
  linarith only [hcoef, hproduct]

/-- At sufficiently large qT, moving the upper endpoint 7.3 units to the right adds
enough main term to absorb the four errors of the signed count comparison. -/
theorem book_shift_absorbs_count_errors (q : ℕ) [NeZero q] {T t : ℝ}
    (hT : 100 ≤ T) (hheight : T ≤ t) (hlog : 29 ≤ log ((q : ℝ) * T)) :
    2 * bookError q T + bookError q t + bookError q (t + 7.3) ≤
      bookMain q (t + 7.3) - bookMain q t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := hT0.trans_le hheight
  have hlog_mono : log ((q : ℝ) * T) ≤ log ((q : ℝ) * t) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg _))
  have hlog_t := hlog.trans hlog_mono
  have hlog_pi : log (2 * π) ≤ 2 := by
    rw [log_le_iff_le_exp (by positivity), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [pi_lt_d4, exp_one_gt_d9, sq_nonneg (exp 1 - 2.7182818283)]
  have hcoef : 1.16 ≤ 7.3 / (2 * π) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
    linarith [pi_lt_d4]
  have hshift : log ((q : ℝ) * (t + 7.3)) ≤ log ((q : ℝ) * t) + 0.073 := by
    have hlog_shift : log ((t + 7.3) / t) ≤ 0.073 := by
      calc
        _ ≤ (t + 7.3) / t - 1 := log_le_sub_one_of_pos (by positivity)
        _ = 7.3 / t := by
          field_simp
          ring
        _ ≤ _ := (div_le_iff₀ ht0).mpr (by linarith)
    have heq : (q : ℝ) * t * ((t + 7.3) / t) = (q : ℝ) * (t + 7.3) := by
      field_simp
    linarith only [hlog_shift, show log ((q : ℝ) * (t + 7.3)) =
      log ((q : ℝ) * t) + log ((t + 7.3) / t) by rw [← log_mul (by positivity) (by positivity), heq]]
  calc
    _ ≤ 0.6 * log ((q : ℝ) * t) + 13.56695 := by
      unfold bookError
      linarith only [hlog_mono, hshift]
    _ ≤ 1.16 * (log ((q : ℝ) * t) - 2) := by linarith only [hlog_t]
    _ ≤ 7.3 / (2 * π) * log ((q : ℝ) * t / (2 * π)) := by
      rw [log_div (by positivity) (by positivity)]
      exact mul_le_mul hcoef (by linarith only [hlog_pi]) (by linarith only [hlog_t]) (by positivity)
    _ ≤ _ := book_main_increment_floor q ht0 (by norm_num)

/-- An upper count dominated by a shifted lower count gives an exponential tail
comparison with the factor exp of the decay rate times the shift. -/
theorem exp_weighted_integrals_le_of_shift {T d a : ℝ} (hd : 0 ≤ d)
    {A B : ℝ → ℝ} (hA : Measurable A)
    (hnA : ∀ t ∈ Ici T, 0 ≤ A t) (hnB : ∀ t ∈ Ici T, 0 ≤ B t)
    (hB : IntegrableOn (fun t => exp (-a * t) * B t) (Ioi T))
    (hshift : ∀ t ∈ Ici T, A t ≤ B (t + d)) :
    (∫ t in Ioi T, exp (-a * t) * A t) ≤
      exp (a * d) * ∫ t in Ioi T, exp (-a * t) * B t := by
  let F : ℝ → ℝ := fun t => exp (-a * t) * B t
  have hpre : (fun t : ℝ => t + d) ⁻¹' Ioi (T + d) = Ioi T := by
    ext t
    simp
  have hemb : MeasurableEmbedding (fun t : ℝ => t + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmp := measurePreserving_add_right (volume : Measure ℝ) d
  have hsub : Ioi (T + d) ⊆ Ioi T := Ioi_subset_Ioi (by linarith)
  have hFk : IntegrableOn (F ∘ fun t : ℝ => t + d) (Ioi T) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr (hB.mono_set hsub)
  have hproduct (t : ℝ) : exp (a * d) * F (t + d) = exp (-a * t) * B (t + d) := by
    dsimp [F]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  have hscaled : IntegrableOn (fun t => exp (a * d) * F (t + d)) (Ioi T) :=
    hFk.const_mul _
  have hnonneg (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ exp (-a * t) * A t :=
    mul_nonneg (exp_pos _).le (hnA t (mem_Ici.mpr (mem_Ioi.mp ht).le))
  have hle (t : ℝ) (ht : t ∈ Ioi T) : exp (-a * t) * A t ≤ exp (a * d) * F (t + d) := by
    rw [hproduct]
    exact mul_le_mul_of_nonneg_left (hshift t (mem_Ici.mpr (mem_Ioi.mp ht).le)) (exp_pos _).le
  have hAi : IntegrableOn (fun t => exp (-a * t) * A t) (Ioi T) := by
    apply Integrable.mono_nonneg hscaled
      ((Real.continuous_exp.comp (by fun_prop : Continuous (fun t : ℝ => -a * t))).measurable.mul
        hA).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnonneg t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hle t ht
  have htail : (∫ t in Ioi (T + d), F t) ≤ ∫ t in Ioi T, F t := by
    refine setIntegral_mono_set (μ := volume) (s := Ioi (T + d)) (t := Ioi T)
      (f := F) hB ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (hnB t (mem_Ici.mpr (mem_Ioi.mp ht).le))
    · exact Filter.Eventually.of_forall fun _ ht => hsub ht
  calc
    _ ≤ ∫ t in Ioi T, exp (a * d) * F (t + d) :=
      setIntegral_mono_on hAi hscaled measurableSet_Ioi hle
    _ = exp (a * d) * ∫ t in Ioi (T + d), F t := by
      rw [integral_const_mul, ← hpre]
      exact congrArg (exp (a * d) * ·) (hmp.setIntegral_preimage_emb hemb F (Ioi (T + d)))
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (exp_pos _).le

/-- Translating the exponential weight of P0014 display 4.34 by 7.3 units has
a cost below the inverse-character allowance of 3.226. -/
theorem exp_shift_factor_le : exp (0.1598 * 7.3) ≤ 3.226 := by
  have hs := exp_bound' (x := (0.16654 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
  have hb : exp (0.16654 : ℝ) ≤ 1.183 := hs.trans (by norm_num)
  calc
    _ = exp 1 * exp 0.16654 := by rw [← exp_add]; norm_num
    _ ≤ (2.719 : ℝ) * 1.183 := mul_le_mul (exp_one_lt_d9.le.trans (by norm_num))
      hb (exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

/-- The exponential tails of two increasing counts with the signed book error
are comparable at large conductor times height. -/
theorem exp_count_tails_le_of_large_count (q : ℕ) [NeZero q] {T : ℝ}
    (hT : 100 ≤ T) (hlarge : 29 ≤ log ((q : ℝ) * T))
    (P Q : ℝ → ℝ) (hP : Monotone P) (hQ : Monotone Q)
    (hp : ∀ t ∈ Ici T, |P t - bookMain q t| ≤ bookError q t)
    (hq : ∀ t ∈ Ici T, |Q t - bookMain q t| ≤ bookError q t)
    (hI : IntegrableOn (fun t => 0.1598 * exp (-0.1598 * t) * (P t - P T)) (Ioi T)) :
    (∫ t in Ioi T, 0.1598 * exp (-0.1598 * t) * (Q t - Q T)) ≤
      3.226 * ∫ t in Ioi T, 0.1598 * exp (-0.1598 * t) * (P t - P T) := by
  let A (t : ℝ) := 0.1598 * (Q t - Q T)
  let B (t : ℝ) := 0.1598 * (P t - P T)
  have hAn (t : ℝ) (ht : t ∈ Ici T) : 0 ≤ A t :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (hQ (mem_Ici.mp ht)))
  have hBn (t : ℝ) (ht : t ∈ Ici T) : 0 ≤ B t :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (hP (mem_Ici.mp ht)))
  have hs (t : ℝ) (ht : t ∈ Ici T) : A t ≤ B (t + 7.3) := by
    have h1 := abs_le.mp (hq t ht)
    have h2 := abs_le.mp (hq T (mem_Ici.mpr le_rfl))
    have h3 := abs_le.mp (hp (t + 7.3) (mem_Ici.mpr (by linarith [mem_Ici.mp ht])))
    have h4 := abs_le.mp (hp T (mem_Ici.mpr le_rfl))
    have hE := book_shift_absorbs_count_errors q hT (mem_Ici.mp ht) hlarge
    dsimp [A, B]
    linarith only [h1.2, h2.1, h3.1, h4.2, hE]
  have hi : IntegrableOn (fun t => exp (-0.1598 * t) * B t) (Ioi T) := by
    simpa only [B, mul_left_comm, mul_assoc] using hI
  have hm : Measurable A := (hQ.measurable.sub_const _).const_mul _
  have hc := exp_weighted_integrals_le_of_shift (d := 7.3) (by norm_num) hm hAn hBn hi hs
  have hJ : 0 ≤ ∫ t in Ioi T, exp (-0.1598 * t) * B t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (exp_pos _).le (hBn t (mem_Ici.mpr (mem_Ioi.mp ht).le))
  have h := hc.trans (mul_le_mul_of_nonneg_right exp_shift_factor_le hJ)
  simpa only [A, B, mul_left_comm, mul_assoc] using h

end LeanLab.HelfgottMajor.PairingWindow937
