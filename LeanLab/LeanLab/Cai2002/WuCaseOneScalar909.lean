import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Real
open scoped Topology

noncomputable section
namespace LeanLab.Cai2002

/-- The auxiliary scalar factor in Wu 1993 page 119, Case I after display 3.8,
fits the required logarithmic budget under a power saving or sufficient logarithmic saving. -/
theorem wu_R2_case1_scalar_bound_909 (θ ε A C B : ℝ) (hC : 0 < C)
    (hbudget : (7 * θ - 5) / 2 - ε < 1 / 2 ∨
      ((7 * θ - 5) / 2 - ε ≤ 1 / 2 ∧ A + 8 ≤ B)) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      4 * C * (x ^ (θ - 1 / 2) / log x ^ B) *
          (log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) ≤
        (8 * C) * x ^ θ / log x ^ (A + 5) := by
  let t := (7 * θ - 5) / 2 - ε
  let s := max t 0
  let m := A + 8 - B
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ log x :=
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hxlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hratio : ∀ᶠ x : ℝ in atTop, log x ^ m ≤ x ^ ((1 : ℝ) / 2 - s) := by
    rcases hbudget with ht | ⟨ht, hm⟩
    · have hs : s < 1 / 2 := max_lt ht (by norm_num)
      have h := (isLittleO_log_rpow_rpow_atTop m (sub_pos.2 hs)).bound
        (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hlog, hxlarge, h] with x hl hx hh
      simpa only [Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hl) m),
        Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hx) _), one_mul] using hh
    · have hs : s ≤ 1 / 2 := max_le ht (by norm_num)
      filter_upwards [hlog, hxlarge] with x hl hx
      exact (rpow_le_one_of_one_le_of_nonpos hl (by dsimp [m]; linarith)).trans
        (one_le_rpow hx (sub_nonneg.mpr hs))
  have h :=
    hlog.and (hxlarge.and hratio)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 h
  refine ⟨x0, ?_⟩
  intro x hx
  obtain ⟨hl, hx1, hr⟩ := hx0 x hx
  have hp : 0 < x := zero_lt_one.trans_le hx1
  have hlp : 0 < log x := zero_lt_one.trans_le hl
  have ht : x ^ t ≤ x ^ s := rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hs : 1 ≤ x ^ s := one_le_rpow hx1 (le_max_right _ _)
  have hpB : 0 < log x ^ B := rpow_pos_of_pos hlp _
  have hsum : x ^ t + 1 ≤ 2 * x ^ s := by linarith
  have hscale : (4 * C * (x ^ (θ - 1 / 2) / log x ^ B) * log x ^ 3) * (x ^ t + 1) ≤
      (4 * C * (x ^ (θ - 1 / 2) / log x ^ B) * log x ^ 3) * (2 * x ^ s) := by
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  change 4 * C * (x ^ (θ - 1 / 2) / log x ^ B) * (log x ^ 3 * (x ^ t + 1)) ≤ _
  rw [← mul_assoc]
  refine hscale.trans ?_
  have hm : log x ^ (3 : ℕ) * log x ^ (A + 5) = log x ^ m * log x ^ B := by
    rw [← Real.rpow_natCast, ← rpow_add hlp, ← rpow_add hlp]
    congr 1
    dsimp [m]
    ring
  have he : x ^ (θ - 1 / 2) * x ^ s * x ^ (1 / 2 - s) = x ^ θ := by
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    ring
  apply (le_div_iff₀ (rpow_pos_of_pos hlp (A + 5))).2
  calc
    4 * C * (x ^ (θ - 1 / 2) / log x ^ B) * log x ^ 3 * (2 * x ^ s) *
          log x ^ (A + 5) =
        (8 * C * (x ^ (θ - 1 / 2) * x ^ s)) *
          ((log x ^ (3 : ℕ) * log x ^ (A + 5)) / log x ^ B) := by ring
    _ = (8 * C * (x ^ (θ - 1 / 2) * x ^ s)) * log x ^ m := by
      rw [hm, mul_div_cancel_right₀ _ hpB.ne']
    _ ≤ (8 * C * (x ^ (θ - 1 / 2) * x ^ s)) * x ^ (1 / 2 - s) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (8 * C) * x ^ θ := by rw [mul_assoc, he]

/-- Wu 1993 page 119, Case I after display 3.8. The bound on L in the paper
supplies a strict power saving in the laboratory coprime removal estimate
for epsilon at most one hundredth. -/
theorem wu_R2_case1_scalar_bound_paper_range_909 (θ ε A C B : ℝ) (hC : 0 < C)
    (hε : ε ≤ 1 / 100) (hθ : θ ≤ 4 / 5 + 4 * ε / 5) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      4 * C * (x ^ (θ - 1 / 2) / log x ^ B) *
          (log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) ≤
        (8 * C) * x ^ θ / log x ^ (A + 5) :=
  wu_R2_case1_scalar_bound_909 θ ε A C B hC (Or.inl (by linarith))

end LeanLab.Cai2002
