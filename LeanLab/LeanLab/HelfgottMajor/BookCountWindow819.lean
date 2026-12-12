import LeanLab.HardyLittlewood1923.U1482ZeroCount
import LeanLab.HelfgottMajor.SPLIT_book_count_le_main_add_error
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_band

/-!
Helfgott Part I page 85, Lemma 3.19, with the half weights used in the book.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookCountWindow819

open Real ZeroCount1623 LeanLab.HardyLittlewood1923

/-- Lemma 3.19. The increase in the book count over a unit interval starting
at height at least three is bounded by an absolute constant times `log (q * T)`.
The existing Jensen bound applies at the conductor of the inducing character. -/
theorem book_count_unit_window_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 3 ≤ T →
        |bookCount χ (T + 1) - bookCount χ T| ≤ C * log ((q : ℝ) * T) := by
  classical
  obtain ⟨A, hA, hcount⟩ := U1482.zeroCountUnit
  refine ⟨2 * A + 1, by positivity, ?_⟩
  intro q _ χ T hT
  have hT0 : 0 < T := by linarith only [hT]
  have hTU : T ≤ T + 1 := by linarith
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hprimitive (u : ℝ) : bookCount χ u = bookCount ψ u := by
    have hset := Decomp269c.stripZeros_primitiveCharacter q χ u
    have hfin : (stripZeros_finite χ u).toFinset = (stripZeros_finite ψ u).toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset, ψ, hset]
    unfold bookCount
    rw [hfin]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z ∈ stripZeros χ u := by
      rw [hset]
      exact (stripZeros_finite ψ u).mem_toFinset.mp (Finset.mem_filter.mp hz).1
    rw [Decomp269c.mult_eq_primitiveCharacter q χ hz'.2.1 hz'.2.2.1 hz'.1]
  rw [hprimitive (T + 1), hprimitive T,
    abs_of_nonneg (sub_nonneg.mpr (bookCount_mono ψ hTU))]
  let F := (stripZeros_finite ψ (T + 1)).toFinset.filter (fun z => 0 ≤ z.im)
  let W := F.filter (fun z => T ≤ z.im)
  have hrep : bookCount ψ T = ∑ z ∈ F, if z.im ≤ T then
      halfWeight T z.im * (mult ψ z : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hF : (stripZeros_finite ψ T).toFinset.filter (fun z => 0 ≤ z.im) =
        F.filter (fun z => z.im ≤ T) := by
      ext z
      simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, stripZeros]
      constructor
      · rintro ⟨⟨hz, h0, h1, hγ⟩, hγ0⟩
        exact ⟨⟨⟨hz, h0, h1, hγ.trans hTU⟩, hγ0⟩, by rwa [abs_of_nonneg hγ0] at hγ⟩
      · rintro ⟨⟨⟨hz, h0, h1, _⟩, hγ0⟩, hγ⟩
        exact ⟨⟨hz, h0, h1, by rwa [abs_of_nonneg hγ0]⟩, hγ0⟩
    unfold bookCount
    rw [hF]
  have hstep : bookCount ψ (T + 1) - bookCount ψ T ≤ ∑ z ∈ W, (mult ψ z : ℝ) := by
    rw [show W = F.filter (fun z => T ≤ z.im) from rfl, Finset.sum_filter, hrep]
    change (∑ z ∈ F, halfWeight (T + 1) z.im * (mult ψ z : ℝ)) - _ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hγ : z.im < T
    · have hγU : z.im ≠ T + 1 := ne_of_lt (hγ.trans_le hTU)
      simp [halfWeight, hγ.ne, hγU, hγ.le, not_le_of_gt hγ]
    · rw [ite_eq_left (le_of_not_gt hγ)]
      have hweight : halfWeight (T + 1) z.im ≤ 1 := by
        unfold halfWeight
        split_ifs <;> norm_num
      have hsub : 0 ≤ if z.im ≤ T then halfWeight T z.im * (mult ψ z : ℝ) else 0 := by
        unfold halfWeight
        split_ifs <;> positivity
      exact (sub_le_self _ hsub).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg _))
  have hW (z : ℂ) (hz : z ∈ W) : U1479.IsNTZero ψ z ∧ T ≤ |z.im| ∧ |z.im| ≤ T + 1 := by
    obtain ⟨hzF, hγ⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz0, hγ0⟩ := Finset.mem_filter.mp hzF
    obtain ⟨hzL, hre0, hre1, hγU⟩ := (stripZeros_finite ψ (T + 1)).mem_toFinset.mp hz0
    exact ⟨⟨hzL, hre0, hre1⟩, by rwa [abs_of_nonneg hγ0], hγU⟩
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hT0.le
  have hlog : log ((χ.conductor : ℝ) * (T + 2)) ≤ 2 * log ((q : ℝ) * T) := by
    have hcpos : (0 : ℝ) < χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
    have hT2 : T + 2 ≤ T ^ 2 := by
      nlinarith only [hT, mul_nonneg (sub_nonneg.mpr hT) hT0.le]
    calc
      _ ≤ log (((q : ℝ) * T) ^ 2) := by
        apply log_le_log (by positivity)
        calc
          _ ≤ (q : ℝ) * (T + 2) := mul_le_mul_of_nonneg_right hcq (by positivity)
          _ ≤ (q : ℝ) * T ^ 2 := mul_le_mul_of_nonneg_left hT2 (by positivity)
          _ = T * ((q : ℝ) * T) := by ring
          _ ≤ ((q : ℝ) * T) ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right hqT (by positivity)
      _ = _ := by rw [log_pow]; norm_num
  have hlog0 : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by linarith only [hqT, hT])
  calc
    _ ≤ ∑ z ∈ W, (mult ψ z : ℝ) := hstep
    _ ≤ A * log ((χ.conductor : ℝ) * (T + 2)) :=
      (hcount χ.conductor ψ χ.primitiveCharacter_isPrimitive T hT0.le).2 W hW
    _ ≤ A * (2 * log ((q : ℝ) * T)) := mul_le_mul_of_nonneg_left hlog hA
    _ ≤ (2 * A + 1) * log ((q : ℝ) * T) := by linarith only [hlog0]

end LeanLab.HelfgottMajor.BookCountWindow819
