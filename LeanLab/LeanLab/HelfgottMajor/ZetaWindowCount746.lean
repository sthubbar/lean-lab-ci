import LeanLab.HelfgottMajor.XiRect746
import LeanLab.PNTPort.DirichletZF.U1482Jensen
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_band

/-!
Helfgott Part I page 72, Lemma 3.13.
A Jensen window estimate and reflection bound the increase of the one-sided count.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open Complex Real
open ZeroCount1623 BookZeroS1127
open LeanLab.PNTPort.DirichletZF (Z Z_pos)
open LeanLab.PNTPort.DirichletZF.U1482 (RW rw_count_zeta)

/-- The Jensen bound for the right strip and its reflected left strip. -/
private theorem zeta_strip_window_sum_le (s : Finset ℂ) (τ : ℝ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ 1 / 2) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      2 * (Real.log (24 * Z * (|τ| + 4) ^ 2) / Real.log (7 / 6)) := by
  classical
  let p (ρ : ℂ) := (1 / 2 : ℝ) ≤ ρ.re
  have hr := (rw_count_zeta τ).2 (s.filter p) (by
    intro ρ hρ
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, _, h1, him⟩ := hs ρ hm
    exact ⟨hz, hp, h1, him⟩)
  let e : ℂ ↪ ℂ := ⟨fun ρ => 1 - ρ, by
    intro ρ σ he
    exact sub_right_injective he⟩
  have hl := (rw_count_zeta (-τ)).2 ((s.filter fun ρ => ¬ p ρ).map e) (by
    intro w hw
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, h0, h1, him⟩ := hs ρ hm
    change (1 - ρ : ℂ) ∈ RW riemannZeta (-τ)
    have hp' : ρ.re < 1 / 2 := lt_of_not_ge hp
    refine ⟨ZetaFirstZero1123.zeta_zero_one_sub hz h0 h1, ?_, ?_, ?_⟩
    · rw [Complex.sub_re, Complex.one_re]; linarith
    · rw [Complex.sub_re, Complex.one_re]; linarith
    · rw [Complex.sub_im, Complex.one_im, show 0 - ρ.im - -τ = -(ρ.im - τ) by ring, abs_neg]
      exact him)
  rw [Finset.sum_map, abs_neg] at hl
  have heq : (∑ ρ ∈ s.filter (fun ρ => ¬ p ρ), (analyticOrderNatAt riemannZeta (e ρ) : ℝ)) =
      ∑ ρ ∈ s.filter (fun ρ => ¬ p ρ), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h := hs ρ (Finset.mem_filter.mp hρ).1
    change (analyticOrderNatAt riemannZeta (1 - ρ) : ℝ) = _
    rw [zeta_order_one_sub h.2.1 h.2.2.1]
  rw [heq] at hl
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  linarith

/-- Count increase in a unit interval, bounded by the closed-window multiplicity sum. -/
private theorem book_count_step_le_strip_sum (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T) :
    bookCount χ (T + 1) - bookCount χ T ≤
      ∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset.filter (fun ρ => T ≤ ρ.im ∧ ρ.im ≤ T + 1),
        (mult χ ρ : ℝ) := by
  classical
  rw [bookCount_rep χ (le_refl (T + 1)), bookCount_rep χ (le_add_of_nonneg_right zero_le_one : T ≤ T + 1),
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun ρ _ => ?_
  by_cases ht : ρ.im < T
  · simp [halfWeight, ht.ne, show ρ.im ≠ T + 1 by linarith, ht.le,
      show ρ.im ≤ T + 1 by linarith, not_le_of_gt ht]
  · have hlow := le_of_not_gt ht
    have h0 : 0 ≤ ρ.im := hT.le.trans hlow
    by_cases hhi : ρ.im ≤ T + 1
    · rw [show (if T ≤ ρ.im ∧ ρ.im ≤ T + 1 then (mult χ ρ : ℝ) else 0) =
          (mult χ ρ : ℝ) by simp [hlow, hhi], ite_eq_left ⟨h0, hhi⟩]
      have hW : halfWeight (T + 1) ρ.im ≤ 1 := by
        unfold halfWeight
        split_ifs <;> norm_num
      have hb : 0 ≤ (if 0 ≤ ρ.im ∧ ρ.im ≤ T then halfWeight T ρ.im * (mult χ ρ : ℝ) else 0) := by
        unfold halfWeight
        split_ifs <;> positivity
      exact (sub_le_self _ hb).trans (by
        simpa using mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α := ℝ) (mult χ ρ)))
    · have ht' : ¬ ρ.im ≤ T := fun h => hhi (h.trans (by linarith))
      simp [hhi, ht']

/-- Helfgott Part I page 72 Lemma 3.13. The one-sided zeta count increases by at most a constant
multiple of the logarithm over any unit window starting at height at least three. -/
theorem zeta_book_count_unit_window_le_log (χ : DirichletCharacter ℂ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
      |bookCount χ (T + 1) - bookCount χ T| ≤ C * Real.log T := by
  let c := |Real.log (216 * Z)| / Real.log 3 + 2
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2 * c / Real.log (7 / 6), by positivity, ?_⟩
  intro T hT
  rw [abs_of_nonneg (sub_nonneg.mpr (bookCount_mono χ (le_add_of_nonneg_right zero_le_one)))]
  have hT0 : 0 < T := by linarith
  classical
  let W := (stripZeros_finite χ (T + 1)).toFinset.filter (fun ρ => T ≤ ρ.im ∧ ρ.im ≤ T + 1)
  have hW : ∀ ρ ∈ W, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - (T + 1 / 2)| ≤ 1 / 2 := by
    intro ρ hρ
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, h0, h1, _⟩ := (stripZeros_finite χ (T + 1)).mem_toFinset.mp hm
    exact ⟨by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz, h0, h1,
      abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  have hstep := book_count_step_le_strip_sum χ hT0
  simp only [mult, DirichletCharacter.LFunction_modOne_eq] at hstep
  have hLogUpper : Real.log (24 * Z * (|T + 1 / 2| + 4) ^ 2) ≤ c * Real.log T := by
    have hτ : |T + 1 / 2| + 4 ≤ 3 * T := by rw [abs_of_nonneg (by positivity)]; linarith
    have hquad := pow_le_pow_left₀ (by positivity) hτ 2
    have hZ := Z_pos
    have hprod : 24 * Z * (|T + 1 / 2| + 4) ^ 2 ≤ 216 * Z * T ^ 2 := by
      calc
        _ ≤ 24 * Z * (3 * T) ^ 2 := mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = _ := by ring
    have hconst : Real.log (216 * Z) ≤ (|Real.log (216 * Z)| / Real.log 3) * Real.log T := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
      have hag : 0 ≤ |Real.log (216 * Z)| / Real.log 3 := by positivity
      refine (le_abs_self _).trans ?_
      calc
        _ = (|Real.log (216 * Z)| / Real.log 3) * Real.log 3 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h hag
    calc
      _ ≤ Real.log (216 * Z * T ^ 2) := Real.log_le_log (by positivity) hprod
      _ = Real.log (216 * Z) + 2 * Real.log T := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      _ ≤ _ := by dsimp [c]; linarith [hconst]
  calc
    _ ≤ ∑ ρ ∈ W, (analyticOrderNatAt riemannZeta ρ : ℝ) := hstep
    _ ≤ 2 * (Real.log (24 * Z * (|T + 1 / 2| + 4) ^ 2) / Real.log (7 / 6)) :=
      zeta_strip_window_sum_le W (T + 1 / 2) hW
    _ ≤ 2 * (c * Real.log T / Real.log (7 / 6)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogUpper hlog76.le) (by norm_num)
    _ = _ := by ring

#print axioms zeta_strip_window_sum_le
#print axioms book_count_step_le_strip_sum

end LeanLab.HelfgottMajor.Backlund746
