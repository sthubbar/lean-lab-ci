/-
P0059 arXiv 1407.7902v1, page 6 display 2.32 and page 11 Theorem 3.2 part d.
Rosser 1941 page 223 Theorem 19 and Helfgott Part I page 73 display 3.62.
Transfer of the checked Backlund identity to the strict Rosser count.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Backlund200834
import LeanLab.HelfgottMajor.BacklundCount746
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task834

open Filter Finset Real Task259 Task399
open LeanLab.HelfgottMajor
open ZeroCount1623 (bookCount bookMain)
open BookZeroS1127 (zetaS local_sides)
open scoped Topology

open private rect_count_wired from LeanLab.HelfgottMajor.BacklundCount746

/-- Page 5 Section 2.5 and Helfgott Part I page 72. At a height away from
zero ordinates, the strict zero count equals the Backlund count. -/
theorem strict_count_eq_book_count {T : ℝ}
    (hord : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    zeroCount T = bookCount (1 : DirichletCharacter ℂ 1) T := by
  classical
  let Z := (positiveZerosBelow T).image Subtype.val
  have hZ (z : ℂ) : z ∈ Z ↔
      riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < T := by
    constructor
    · intro hz
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hz
      exact ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, mem_positiveZerosBelow.mp hρ⟩
    · rintro ⟨hz, h0, h1, hi, ht⟩
      exact mem_image.mpr ⟨⟨z, hz, h0, h1⟩, mem_positiveZerosBelow.mpr ⟨hi, ht⟩, rfl⟩
  unfold zeroCount
  rw [positiveZeroSum_eq_finite T _ (fun z hz => ite_eq_right (not_lt_of_ge hz)),
    ← rect_count_wired (1 : DirichletCharacter ℂ 1) hord Z hZ]
  dsimp only [Z]
  rw [Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_congr rfl (fun ρ hρ => by simp [(mem_positiveZerosBelow.mp hρ).2])

/-- Page 6 display 2.32 and Helfgott Part I page 73 display 3.62. Above
height 200 the Backlund argument accounts for the strict count error within one thousandth. -/
theorem strict_count_near_backlund_argument {T : ℝ} (hT : 200 ≤ T)
    (hord : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    |zeroCount T - countMain T - zetaS T| ≤ 1 / 1000 := by
  have hP : bookMain 1 T + 7 / 8 = countMain T := by
    unfold bookMain countMain
    have hscale : T / (2 * π * Real.exp 1) = (T / (2 * π)) / Real.exp 1 := by rw [div_div]
    rw [Nat.cast_one, one_mul, hscale,
      Real.log_div (by positivity : T / (2 * π) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h := Backlund746.book_362_weak_wired (1 : DirichletCharacter ℂ 1)
    (show 14 ≤ T by linarith) hord
  have he : zeroCount T - bookMain 1 T - 7 / 8 - zetaS T =
      zeroCount T - countMain T - zetaS T := by rw [← hP]; ring
  rw [← strict_count_eq_book_count hord, he] at h
  have hπT : (3 : ℝ) * 200 ≤ π * T :=
    mul_le_mul Real.pi_gt_three.le hT (by norm_num) Real.pi_pos.le
  have h1 : 5 / (48 * π * T) ≤ (1 / 2000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : 0.068 / T ^ 3 ≤ (1 / 2000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hT 3]
  exact h.trans (by linarith)

/-- Page 6 display 2.32 and page 11 Theorem 3.2 part d. The Rosser count
is CONDITIONAL ON the corresponding Backlund argument bound away from zero ordinates above 200. -/
theorem rosser_count_of_backlund_argument
    (hArg : ∀ T : ℝ, 200 < T →
      (∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) →
      |zetaS T| ≤ countRemainder T - 1 / 1000) : RosserCountBound := by
  apply rosserCountBound_of_above_200
  intro T hT
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨d, hd, _, _, hLeft, hRight⟩ := local_sides (1 : DirichletCharacter ℂ 1) hT0
  have hOff (t : ℝ) (ht : 200 < t)
      (hord : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ t) :
      |zeroCount t - countMain t| ≤ countRemainder t := by
    have h := abs_add_le (zeroCount t - countMain t - zetaS t) (zetaS t)
    rw [sub_add_cancel] at h
    linarith [strict_count_near_backlund_argument ht.le hord, hArg t ht hord]
  have hLow : countMain T - countRemainder T ≤ zeroCount T := by
    have hc : ContinuousAt (fun t => countMain t - countRemainder t) T := by
      unfold countMain countRemainder
      fun_prop (disch := positivity)
    apply le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t => countMain t - countRemainder t) (𝓝[<] T) (𝓝 _))
    have hl : max 200 (T - d) < T := max_lt hT (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hl] with t ht
    have h200 : 200 < t := (le_max_left _ _).trans_lt ht.1
    have hdt : T - d < t := (le_max_right _ _).trans_lt ht.1
    have hh := (abs_le.mp (hOff t h200 (hLeft t hdt ht.2).2)).1
    linarith [zeroCount_mono ht.2.le]
  have hHigh : zeroCount T ≤ countMain T + countRemainder T := by
    have hc : ContinuousAt (fun t => countMain t + countRemainder t) T := by
      unfold countMain countRemainder
      fun_prop (disch := positivity)
    apply ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t => countMain t + countRemainder t) (𝓝[>] T) (𝓝 _))
    have hr : T < T + d := by linarith
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hh := (abs_le.mp (hOff t (hT.trans ht.1) (hRight t ht.1 ht.2).2)).2
    linarith [zeroCount_mono ht.1.le]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanLab.KadiriLumley2014.Task834
