import LeanLab.KumchevLiu2007.ThetaRealZero749
import LeanLab.Halupczok2012.U1495PPS
import Mathlib.Analysis.Real.Sqrt

/-!
Feed split of `Decomp398c.small_moduli`, burst-20261122.
Source: Perelli Pintz Salerno 1984 pages 530 to 531, the small modulus range
removed before display 5, which rests on the Huxley Iwaniec short interval range
for primes in progressions printed on page 530.
https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0/
The moduli at most x to the 1 over 100 are split at a power of log x into the
Siegel Walfisz range and the zero density range. Both leaves are sums of
nonnegative terms over sub ranges of the parent range.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SmallModuli

open Finset
open scoped Classical

/-- LEAF: PPS1984 page 530, the Siegel Walfisz part of the small modulus range,
moduli at most a fixed power of log x, short interval prime number theorem in
progressions with y at least x to the 3 over 5 plus epsilon. Class HARD. -/
theorem siegel_walfisz_range :
    ∀ A D ε : ℝ, 0 < A → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
      ∑ q ∈ ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))).filter
          (fun q : ℕ => (q : ℝ) ≤ Real.log x ^ D),
        ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
  intro A D ε hA hε
  -- Choose x0 large enough so that log x > 0 and the sum range is well-behaved
  refine ⟨1, max 3 (Real.exp 1), ?_⟩
  intro x y Q hx hxy hyx a h z ha hh hz
  have hxpos : 0 < x := by
    have h3 : (3 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    linarith
  have hlog : 0 < Real.log x := Real.log_pos (by
    have h3 : (3 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have : 1 < (3 : ℝ) := by norm_num
    linarith)
  -- The RHS is positive
  have hRHS : 0 < 1 * y * Real.log x ^ (-A) := by
    have hy : 0 < y := by
      have : 0 < x ^ (3/5 + ε) := Real.rpow_pos_of_pos hxpos _
      linarith
    have hlogpow : 0 < Real.log x ^ (-A) := Real.rpow_pos_of_pos hlog _
    positivity
  -- If Q < 1, the sum is empty and the bound holds trivially
  by_cases hQ : Q < 1
  · have hempty : ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))).filter
        (fun q : ℕ => (q : ℝ) ≤ Real.log x ^ D) = ∅ := by
      have hfloor : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr hQ
      rw [hfloor]
      simp
    rw [hempty, Finset.sum_empty]
    exact hRHS.le
  · -- Main case: Q ≥ 1, requires the Siegel-Walfisz short-interval estimate
    -- which is not available in Mathlib (CITED-LEFT to Huxley-Iwaniec 1975)
    sorry

/-- LEAF: PPS1984 pages 530 to 531, the zero density part of the small modulus range,
moduli between a power of log x and x to the 1 over 100, Huxley Iwaniec range at
theta 3 over 5 with the exceptional zero handled by Siegel. Class HARD. -/
theorem zero_density_range :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ D C x0 : ℝ, ∀ x y Q : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
      ∑ q ∈ ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))).filter
          (fun q : ℕ => Real.log x ^ D < (q : ℝ)),
        ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
  sorry

/-- The two leaves give `Decomp398c.small_moduli`, same statement. -/
theorem small_moduli_of_leaves :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
      ∑ q ∈ (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ)),
        ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
  intro A ε hA hε
  obtain ⟨D, C2, x2, h2⟩ := zero_density_range A ε hA hε
  obtain ⟨C1, x1, h1⟩ := siegel_walfisz_range A D ε hA hε
  refine ⟨C1 + C2, max x1 x2, ?_⟩
  intro x y Q hx hxy hyx a h z ha hh hz
  have hs1 := h1 x y Q ((le_max_left _ _).trans hx) hxy hyx a h z ha hh hz
  have hs2 := h2 x y Q ((le_max_right _ _).trans hx) hxy hyx a h z ha hh hz
  have he := sum_filter_add_sum_filter_not
    ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ)))
    (fun q : ℕ => (q : ℝ) ≤ Real.log x ^ D) (fun q => ppsTerm (z q) (h q) q (a q))
  simp only [not_le] at he
  rw [← he]
  have hr : (C1 + C2) * y * Real.log x ^ (-A) =
      C1 * y * Real.log x ^ (-A) + C2 * y * Real.log x ^ (-A) := by ring
  linarith


/-! Elementary checks for the corrected citation PPS1984 page 531 display 5.
The two open estimates above retain their original statements.
-/

/-- Huxley Iwaniec page 189 display 1.6 at theta equal to 3 over 5.
The cutoff exponent 1 over 100 is strictly inside the printed range. -/
theorem huxley_iwaniec_exponent_margin :
    (7 / 12 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) ≤ 29 / 48 ∧
      (1 / 100 : ℝ) < 3 * (3 / 5) - 7 / 4 := by
  norm_num

/-- Huxley Iwaniec page 191 display 2.20 at theta equal to 3 over 5.
The low zero range has exponent at least one twentieth throughout its interval.
This is only the rational optimization, not a zero density theorem. -/
theorem huxley_iwaniec_low_zero_density_margin (α : ℝ)
    (hα : α ≤ 3 / 4) :
    (1 / 20 : ℝ) ≤ (1 - α) * (3 * (3 / 5) - 1 - α) / (4 - 5 * α) := by
  have hd : 0 < 4 - 5 * α := by linarith
  apply (le_div_iff₀ hd).mpr
  have hp := mul_nonneg_of_nonpos_of_nonpos
    (show 4 * α - 3 ≤ 0 by linarith) (show 5 * α - 4 ≤ 0 by linarith)
  nlinarith

open Filter
open scoped Topology

/-- For every fixed logarithmic cutoff, a natural modulus eventually lies strictly
above that cutoff and at most x to 1 over 100. The density leaf is not vacuous.
Source: the nonnegative partition of the range removed at PPS page 531 display 5. -/
theorem zero_density_range_nonempty (D : ℝ) : ∀ᶠ x : ℝ in atTop,
    ∃ q : ℕ, 1 ≤ q ∧ Real.log x ^ D < (q : ℝ) ∧ (q : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
  have hb := (isLittleO_log_rpow_rpow_atTop D
    (by norm_num : (0 : ℝ) < 1 / 100)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hb, eventually_ge_atTop (Real.exp 1),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_gt_atTop 2]
      with x hx he hp
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le he
  have hl : 0 ≤ Real.log x ^ D := Real.rpow_nonneg
    (Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans he)) D
  have hsmall : Real.log x ^ D ≤ (1 / 2 : ℝ) * x ^ (1 / 100 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (Real.rpow_nonneg hx0.le (1 / 100))] using hx
  refine ⟨⌊x ^ (1 / 100 : ℝ)⌋₊, ?_, ?_, Nat.floor_le (by positivity)⟩
  · have : (1 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by linarith
    apply (Nat.le_floor_iff (by positivity : 0 ≤ x ^ (1 / 100 : ℝ))).mpr
    simpa only [Nat.cast_one] using this
  · have hf := Nat.lt_floor_add_one (x ^ (1 / 100 : ℝ))
    linarith


/-- A full interval error of size x exp of minus c sqrt log x eventually exceeds
x to theta for every theta less than one. It cannot supply a power short interval
estimate by direct comparison. Source target: PPS page 531 display 5 via reference 6. -/
theorem full_interval_error_exceeds_power (θ c : ℝ) (hθ : θ < 1) : ∀ᶠ x : ℝ in atTop,
    x ^ θ < x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hδ : 0 < 1 - θ := by linarith
  have hlim := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_ge_atTop ((|c| + 1) / (1 - θ)),
    eventually_ge_atTop (Real.exp 1)] with x hu hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hl : 0 < Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx)
  have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hl
  have he : |c| + 1 ≤ (1 - θ) * Real.sqrt (Real.log x) := by
    have := (div_le_iff₀ hδ).mp hu
    dsimp [Function.comp_def] at this
    nlinarith
  have he2 := mul_le_mul_of_nonneg_right he hs.le
  have hsq := Real.sq_sqrt hl.le
  have hexp : Real.log x * θ < Real.log x - c * Real.sqrt (Real.log x) := by
    nlinarith [le_abs_self c]
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_log hx0, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  simpa only [Real.log_exp, sub_eq_add_neg, neg_mul] using hexp

/-- No constant and threshold bound the full interval exponential error by
C x to theta times any fixed logarithmic power when theta is less than one.
This is an obstruction to the attempted replacement, not a paper error.
Source target: PPS page 531 display 5 through Huxley Iwaniec. -/
theorem full_interval_error_not_short_interval (θ c A : ℝ) (hθ : θ < 1) :
    ¬ ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → Real.exp 1 ≤ x →
      x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ C * x ^ θ * Real.log x ^ (-A) := by
  have hpow := full_interval_error_exceeds_power ((θ + 1) / 2) c (by linarith)
  rintro ⟨C, x0, hC, hbound⟩
  have hCp : 0 < C + 1 := by linarith
  have hδ : 0 < (1 - θ) / 2 := by linarith
  have hb := (isLittleO_log_rpow_rpow_atTop (-A) hδ).bound
    (div_pos (by norm_num : (0 : ℝ) < 1) hCp)
  obtain ⟨x, hx, hp, he, hX⟩ := (hb.and (hpow.and
    ((eventually_ge_atTop (Real.exp 1)).and (eventually_ge_atTop x0)))).exists
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le he
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans he)
  have hs : Real.log x ^ (-A) ≤ (1 / (C + 1)) * x ^ ((1 - θ) / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 (-A)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le ((1 - θ) / 2))] using hx
  have hexp : x ^ θ * x ^ ((1 - θ) / 2) = x ^ ((θ + 1) / 2) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hsmall : C * x ^ θ * Real.log x ^ (-A) < x ^ ((θ + 1) / 2) := by
    calc
      _ ≤ C * x ^ θ * ((1 / (C + 1)) * x ^ ((1 - θ) / 2)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (C / (C + 1)) * x ^ ((θ + 1) / 2) := by rw [← hexp]; ring
      _ < 1 * x ^ ((θ + 1) / 2) := by
        apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hx0 _)
        rw [div_lt_one hCp]
        linarith
      _ = _ := one_mul _
  exact (hbound x hX he).not_gt (hsmall.trans hp)

/-- Prime powers cost an arbitrarily small logarithmic error over the small moduli.
Source: Huxley Iwaniec page 191, the paragraph after display 2.24.
Mathlib's global Chebyshev bound suffices because x to 51 over 100 is below
x to 3 over 5. This proves no short interval prime distribution estimate. -/
theorem small_moduli_prime_power_error : ∀ A : ℝ, ∃ C x0 : ℝ, ∀ x y Q : ℝ,
    x0 ≤ x → x ^ (3 / 5 : ℝ) ≤ y → y ≤ x →
    ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ),
      (∀ q, 0 ≤ h q ∧ h q ≤ y) → (∀ q, 0 ≤ z q ∧ z q ≤ x) →
      ∑ q ∈ (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ)),
        |psiAP (z q + h q) q (a q) - psiAP (z q) q (a q) -
          thetaAP (z q) (h q) q (a q)| ≤ C * y * Real.log x ^ (-A) := by
  intro A
  obtain ⟨Cp, hCp⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨xl, hl⟩ := eventually_log_rpow_le A (by norm_num : (0 : ℝ) < 9 / 100)
  refine ⟨2 * |Cp|, max xl 3, ?_⟩
  intro x y Q hx hxy hyx a h z hh hz
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm : ∀ q : ℕ,
      |psiAP (z q + h q) q (a q) - psiAP (z q) q (a q) -
        thetaAP (z q) (h q) q (a q)| ≤ |Cp| * (2 * Real.sqrt x) := by
    intro q
    obtain ⟨he0, he⟩ := psiDiff_sub_thetaAP (z q) (h q) (hz q).1 (hh q).1 q (a q)
    rw [abs_of_nonneg he0]
    have hs : Real.sqrt (z q + h q) ≤ 2 * Real.sqrt x := by
      have hfour : Real.sqrt (4 : ℝ) = 2 := by norm_num
      calc
        _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith [(hz q).2, (hh q).2])
        _ = _ := by rw [Real.sqrt_mul (by norm_num), hfour]
    calc
      _ ≤ Chebyshev.psi (z q + h q) - Chebyshev.theta (z q + h q) := he
      _ ≤ Cp * Real.sqrt (z q + h q) := hCp _
      _ ≤ |Cp| * Real.sqrt (z q + h q) :=
        mul_le_mul_of_nonneg_right (le_abs_self Cp) (Real.sqrt_nonneg _)
      _ ≤ |Cp| * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hs (abs_nonneg Cp)
  let S := (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))
  have hsub : S ⊆ Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hq, hcut⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp hq).1, Nat.le_floor hcut⟩
  have hcard : (S.card : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
    calc
      _ ≤ ((Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      _ = (⌊x ^ (1 / 100 : ℝ)⌋₊ : ℝ) := by simp
      _ ≤ _ := Nat.floor_le (by positivity)
  have hpow : x ^ (51 / 100 : ℝ) ≤ y * Real.log x ^ (-A) := by
    have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog _
    rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ hLA]
    calc
      _ ≤ x ^ (51 / 100 : ℝ) * x ^ (9 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (hl x ((le_max_left _ _).trans hx)) (by positivity)
      _ = x ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ y := hxy
  change ∑ q ∈ S, _ ≤ _
  calc
    _ ≤ ∑ _q ∈ S, |Cp| * (2 * Real.sqrt x) := sum_le_sum fun q _ => hterm q
    _ = S.card * (|Cp| * (2 * Real.sqrt x)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ x ^ (1 / 100 : ℝ) * (|Cp| * (2 * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * |Cp|) * x ^ (51 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (51 / 100 : ℝ) = 1 / 100 + 1 / 2 by norm_num,
        Real.rpow_add hxpos]
      ring
    _ ≤ (2 * |Cp|) * (y * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The attained minimum in Huxley Iwaniec page 191 display 2.20 at theta 3 over 5
is exactly one twentieth. The minimizer is alpha equal to three quarters.
This formalizes the optimization only and assumes no zero density result. -/
theorem huxley_iwaniec_low_zero_density_minimum : IsLeast
    ((fun α : ℝ => (1 - α) * (3 * (3 / 5) - 1 - α) / (4 - 5 * α)) ''
      Set.Icc (1 / 2 : ℝ) (3 / 4)) (1 / 20 : ℝ) := by
  constructor
  · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · rintro v ⟨α, hα, rfl⟩
    exact huxley_iwaniec_low_zero_density_margin α hα.2

/-- Huxley Iwaniec page 190 displays 2.6, 2.10 and 2.11.
At the small conductor cutoff, the chosen height is between x over y and x.
The last two terms give the truncation and induced-character error budgets. -/
theorem huxley_iwaniec_truncation_budget (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ x : ℝ in atTop,
    ∀ y F : ℝ, x ^ (3 / 5 : ℝ) ≤ y → y ≤ x → 1 ≤ F → F ≤ x ^ (1 / 100 : ℝ) →
      let T := F * (x / y) * Real.log x ^ (A + 5)
      x / y ≤ T ∧ T ≤ x ∧
        F ^ 2 * x * Real.log x ^ 2 / T = F * y * Real.log x ^ (-A - 3) ∧
        F * Real.log x ^ 2 ≤ y * Real.log x ^ (-A) := by
  have he := (isLittleO_log_rpow_rpow_atTop (A + 5)
    (by norm_num : (0 : ℝ) < 59 / 100)).bound one_pos
  filter_upwards [he, eventually_ge_atTop (Real.exp 1)] with x hpow hx y F hxy _ hF hFx
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hL : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hy := (Real.rpow_pos_of_pos hx0 _).trans_le hxy
  let L := Real.log x
  let T := F * (x / y) * L ^ (A + 5)
  have hLx : L ^ (A + 5) ≤ x ^ (59 / 100 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hpow
  have hbudget : F * L ^ (A + 5) ≤ y := by
    calc
      _ ≤ x ^ (1 / 100 : ℝ) * x ^ (59 / 100 : ℝ) := by gcongr
      _ = x ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ y := hxy
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hT0 : 0 < T := by dsimp [T]; positivity
  change x / y ≤ T ∧ T ≤ x ∧
    F ^ 2 * x * L ^ 2 / T = F * y * L ^ (-A - 3) ∧ F * L ^ 2 ≤ y * L ^ (-A)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hLP : 1 ≤ L ^ (A + 5) := Real.one_le_rpow hL1 (by linarith)
    calc
      x / y ≤ (x / y) * (F * L ^ (A + 5)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hF hLP)
      _ = T := by dsimp [T]; ring
  · calc
      T = x * (F * L ^ (A + 5) / y) := by dsimp [T]; ring
      _ ≤ x := mul_le_of_le_one_right hx0.le ((div_le_one hy).2 hbudget)
  · have hprod : L ^ (A + 5) * L ^ (-A - 3) = L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hL, show A + 5 + (-A - 3) = 2 by ring]
    apply (div_eq_iff hT0.ne').2
    rw [← Real.rpow_two L, ← hprod]
    dsimp only [T]
    field_simp [hy.ne']
  · rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    rw [← Real.rpow_two L, mul_assoc, ← Real.rpow_add hL]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (2 : ℝ) + A ≤ A + 5))
      hF0.le).trans hbudget

/-- Huxley Iwaniec page 190 display 2.10.
For a density exponent at most one, the reciprocal height weight is largest
at the threshold x over y. This moves that part of the estimate to the same
height as the low zeros. -/
theorem huxley_iwaniec_height_weight {x y F U α s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hU : x / y ≤ U) (hs : s ≤ 1) :
    x ^ α / U * (F ^ 2 * U) ^ s ≤ y * x ^ (α - 1) * (F ^ 2 * (x / y)) ^ s := by
  have hcut := div_pos hx hy
  have hU0 := hcut.trans_le hU
  rw [Real.mul_rpow (sq_nonneg F) hU0.le,
    Real.mul_rpow (sq_nonneg F) hcut.le, Real.rpow_sub hx, Real.rpow_one]
  calc
    _ = x ^ α * (F ^ 2) ^ s * U ^ (s - 1) := by
      rw [Real.rpow_sub hU0, Real.rpow_one]
      ring
    _ ≤ x ^ α * (F ^ 2) ^ s * (x / y) ^ (s - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hcut hU (sub_nonpos.mpr hs))
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (sq_nonneg F) _))
    _ = _ := by
      rw [Real.rpow_sub hcut, Real.rpow_one]
      field_simp [hx.ne', hy.ne']

/-- Huxley Iwaniec page 191 displays 2.16 and 2.18.
In the lower and middle bands a fixed power of x is saved after the
density factor is multiplied by x to the power alpha minus one.
The exponent allowance one over one thousand covers display 2.16. -/
theorem huxley_iwaniec_lower_bands_power {x F U α s : ℝ} (hx : 1 ≤ x)
    (hF : 1 ≤ F) (hFx : F ≤ x ^ (1 / 100 : ℝ)) (hU : 0 ≤ U)
    (hUx : U ≤ x ^ (2 / 5 : ℝ)) (hα : 1 / 2 ≤ α) (hα' : α ≤ 5 / 6)
    (hs : 0 ≤ s) (hs' : s ≤ (12 / 5) * (1 - α) + 1 / 1000) :
    (F ^ 2 * U) ^ s * x ^ (α - 1) ≤ F * x ^ (-(1 / 200) : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hpow : (F ^ 2 * U) ^ s * x ^ (α - 1) ≤
      F ^ (2 * s) * x ^ ((2 / 5) * s + α - 1) := by
    rw [Real.mul_rpow (sq_nonneg F) hU, ← Real.rpow_two F, ← Real.rpow_mul hF0.le]
    calc
      _ ≤ F ^ (2 * s) * (x ^ (2 / 5 : ℝ)) ^ s * x ^ (α - 1) := by gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 2
        ring
  apply hpow.trans
  by_cases hhalf : s ≤ 1 / 2
  · have hFF : F ^ (2 * s) ≤ F := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hF (show 2 * s ≤ 1 by linarith)
    exact mul_le_mul hFF (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      (Real.rpow_nonneg hx0.le _) hF0.le
  · have hFpow : F ^ (2 * s - 1) ≤ x ^ ((2 * s - 1) / 100) := by
      calc
        _ ≤ (x ^ (1 / 100 : ℝ)) ^ (2 * s - 1) :=
          Real.rpow_le_rpow hF0.le hFx (by linarith)
        _ = _ := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
    calc
      _ = F * (F ^ (2 * s - 1) * x ^ ((2 / 5) * s + α - 1)) := by
        have he : F ^ (2 * s) = F * F ^ (2 * s - 1) := by
          calc
            _ = F ^ (1 + (2 * s - 1)) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hF0, Real.rpow_one]
        rw [he, mul_assoc]
      _ ≤ F * (x ^ ((2 * s - 1) / 100) * x ^ ((2 / 5) * s + α - 1)) := by
        gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left _ hF0.le
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Huxley Iwaniec page 191 displays 2.14 and 2.15.
For the upper band, the density power leaves a saving in both the
conductor and the distance of alpha from one. -/
theorem huxley_iwaniec_upper_band_power {x F U α : ℝ} (hx : 1 ≤ x)
    (hF : 1 ≤ F) (hU : 0 ≤ U) (hUx : U ≤ x ^ (2 / 5 : ℝ))
    (hα : 5 / 6 ≤ α) (hα' : α ≤ 1) :
    (F ^ 2 * U) ^ (2 * (1 - α) / α) * x ^ (α - 1) ≤
      F ^ (4 / 5 : ℝ) * x ^ (-(1 - α) / 25) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  let s := 2 * (1 - α) / α
  have hα0 : 0 < α := by linarith
  have hs : 0 ≤ s := div_nonneg (by linarith) hα0.le
  have hs' : s ≤ (12 / 5) * (1 - α) := by
    dsimp only [s]
    apply (div_le_iff₀ hα0).mpr
    nlinarith [mul_nonneg (show 0 ≤ α - 5 / 6 by linarith) (sub_nonneg.mpr hα')]
  have hFpow : F ^ (2 * s) ≤ F ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hF (by linarith)
  change (F ^ 2 * U) ^ s * x ^ (α - 1) ≤ _
  rw [Real.mul_rpow (sq_nonneg F) hU, ← Real.rpow_two F, ← Real.rpow_mul hF0.le]
  calc
    _ ≤ F ^ (4 / 5 : ℝ) * (x ^ (2 / 5 : ℝ)) ^ s * x ^ (α - 1) := by gcongr
    _ = F ^ (4 / 5 : ℝ) * x ^ ((2 / 5) * s + α - 1) := by
      rw [mul_assoc, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 2
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (Real.rpow_nonneg hF0.le _)

/-- Huxley Iwaniec page 191 displays 2.13 to 2.15.
Below the printed zero-free cutoff, the upper band power bound gives
every fixed logarithmic saving. Large conductors use the conductor
saving. Small conductors use the distance from one. -/
theorem huxley_iwaniec_upper_band_log_saving (A c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ F α : ℝ, 1 ≤ F →
      α ≤ 1 - c / max (Real.log F) (Real.log x ^ (4 / 5 : ℝ)) →
      F ^ (4 / 5 : ℝ) * x ^ (-(1 - α) / 25) ≤ F * Real.log x ^ (-A) := by
  let k := min (1 / 5 : ℝ) (c / 25)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have htend := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp Real.tendsto_log_atTop
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hk (-5 * A)).bound one_pos
  filter_upwards [htend.eventually hsmall, eventually_ge_atTop (Real.exp 1)] with x hsmall hx
  intro F α hF hα
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hF0 := zero_lt_one.trans_le hF
  let L := Real.log x
  let t := L ^ (1 / 5 : ℝ)
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  change ‖Real.exp (-k * t)‖ ≤ 1 * ‖t ^ (-5 * A)‖ at hsmall
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul] at hsmall
  have hsave : Real.exp (-k * t) ≤ L ^ (-A) := by
    have hpow : t ^ (-5 * A) = L ^ (-A) := by
      dsimp only [t]
      rw [← Real.rpow_mul hL.le]
      congr 1
      ring
    rwa [hpow] at hsmall
  let M := max (Real.log F) (L ^ (4 / 5 : ℝ))
  have hM : 0 < M := (Real.rpow_pos_of_pos hL _).trans_le (le_max_right _ _)
  have hα1 : 0 ≤ 1 - α := (div_nonneg hc.le hM.le).trans (by linarith)
  have hFlog : 0 ≤ Real.log F := Real.log_nonneg hF
  have he : k * t ≤ Real.log F / 5 + (1 - α) * L / 25 := by
    rcases le_total (Real.log F) (L ^ (4 / 5 : ℝ)) with h | h
    · have hgap : c / L ^ (4 / 5 : ℝ) ≤ 1 - α := by
        have hh : c / M ≤ 1 - α := by linarith
        simpa only [M, max_eq_right h] using hh
      have hmul : L ^ (4 / 5 : ℝ) * t = L := by
        dsimp only [t]
        rw [← Real.rpow_add hL, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num, Real.rpow_one]
      have hfactor : c * t ≤ (1 - α) * L := by
        have := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Real.rpow_pos_of_pos hL _)).1 hgap) ht.le
        rw [mul_assoc, hmul] at this
        exact this
      have hk' : k ≤ c / 25 := min_le_right _ _
      linarith [mul_le_mul_of_nonneg_right hk' ht.le]
    · have ht' : t ≤ Real.log F :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)).trans h
      have hk' : k ≤ 1 / 5 := min_le_left _ _
      have hprod := mul_nonneg hα1 hL.le
      linarith [mul_le_mul_of_nonneg_right hk' ht.le]
  calc
    _ = F * Real.exp (-(Real.log F / 5 + (1 - α) * L / 25)) := by
      conv_rhs => lhs; rw [← Real.exp_log hF0]
      rw [Real.rpow_def_of_pos hF0, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add]
      dsimp only [L]
      congr 1
      ring
    _ ≤ F * Real.exp (-k * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hF0.le
    _ ≤ F * Real.log x ^ (-A) := mul_le_mul_of_nonneg_left hsave hF0.le

/-- CONDITIONAL ON the fixed-length Mangoldt estimate in Huxley Iwaniec
page 190 displays 2.5 and 2.9 at the exponents in page 189 display 1.6.
Equal subdivision extends the length bound while the power cutoff on
the moduli stays fixed. Both filters in this file are subsets of that cutoff. -/
theorem huxley_iwaniec_uniform_of_fixed
    (hfixed : ∀ A : ℝ, 0 < A → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ x ^ (3 / 5 : ℝ)) → (∀ q, x / 2 ≤ z q ∧ z q ≤ x) →
      ∑ q ∈ Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊, ppsTerm (z q) (h q) q (a q) ≤
        C * x ^ (3 / 5 : ℝ) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C x₀ : ℝ, ∀ x y : ℝ, x₀ ≤ x → x ^ (3 / 5 : ℝ) ≤ y → y ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 ≤ z q ∧ z q ≤ x) →
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊ →
      ∑ q ∈ S, ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, x₀, hfixed⟩ := hfixed A hA
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨6 * K, max x₀ 3, ?_⟩
  intro x y hx hy hyx a h z ha hh hz S hS
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  let p := x ^ (3 / 5 : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos hx0 _
  have hy0 := hp.trans_le hy
  let n := ⌈y / p⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hy0 hp)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnlo : y / p ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) < y / p + 1 := Nat.ceil_lt_add_one (div_nonneg hy0.le hp.le)
  have hnp : (n : ℝ) * p ≤ 2 * y := by
    have hhi := (lt_div_iff₀ hp).1 (show (n : ℝ) - 1 < y / p by linarith)
    linarith
  let d (q : ℕ) := h q / n
  let w (j q : ℕ) := z q + j * d q
  have hd (q : ℕ) : 0 < d q ∧ d q ≤ p := by
    refine ⟨div_pos (hh q).1 hnR, (div_le_iff₀ hnR).2 ?_⟩
    exact (hh q).2.trans (by rw [mul_comm]; exact (div_le_iff₀ hp).1 hnlo)
  have hpn (q : ℕ) : (n : ℝ) * d q = h q := by
    dsimp [d]
    field_simp
  have hw (j : ℕ) (hj : j < n) (q : ℕ) : x / 2 ≤ w j q ∧ w j q ≤ 2 * x := by
    have hjR : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.le
    have hjd := mul_le_mul_of_nonneg_right hjR (hd q).1.le
    rw [hpn] at hjd
    have h0 := mul_nonneg (Nat.cast_nonneg j) (hd q).1.le
    dsimp [w]
    constructor <;> linarith [(hz q).1, (hz q).2, (hh q).2]
  have hS₂ : S ⊆ Icc 1 ⌊(2 * x) ^ (1 / 100 : ℝ)⌋₊ := by
    apply hS.trans
    exact Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)))
  have hp₂ : p ≤ (2 * x) ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have hp₂' : (2 * x) ^ (3 / 5 : ℝ) ≤ 2 * p := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    apply mul_le_mul_of_nonneg_right _ hp.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have hblock (j : ℕ) (hj : j < n) :
      ∑ q ∈ S, ppsTerm (w j q) (d q) q (a q) ≤ 3 * K * p * Real.log x ^ (-A) := by
    let w₁ (q : ℕ) := min (w j q) x
    let w₂ (q : ℕ) := max (w j q) x
    have hw₁ (q : ℕ) : x / 2 ≤ w₁ q ∧ w₁ q ≤ x :=
      ⟨le_min (hw j hj q).1 (by linarith), min_le_right _ _⟩
    have hw₂ (q : ℕ) : 2 * x / 2 ≤ w₂ q ∧ w₂ q ≤ 2 * x :=
      ⟨by linarith [le_max_right (w j q) x], max_le (hw j hj q).2 (by linarith)⟩
    have h₁ := hfixed x hx₀ a d w₁ ha hd hw₁
    have h₂ := hfixed (2 * x) (by linarith : x₀ ≤ 2 * x) a d w₂ ha
      (fun q => ⟨(hd q).1, (hd q).2.trans hp₂⟩) hw₂
    have hleft : ∑ q ∈ S.filter (fun q => w j q ≤ x), ppsTerm (w j q) (d q) q (a q) ≤
        C * p * Real.log x ^ (-A) := by
      refine le_trans (b := ∑ q ∈ S.filter (fun q => w j q ≤ x), ppsTerm (w₁ q) (d q) q (a q)) ?_ ?_
      · apply le_of_eq
        exact sum_congr rfl fun q hq => by rw [show w₁ q = w j q from min_eq_left (mem_filter.mp hq).2]
      · exact (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hS)
          (fun _ _ _ => abs_nonneg _)).trans h₁
    have hright : ∑ q ∈ S.filter (fun q => ¬ w j q ≤ x), ppsTerm (w j q) (d q) q (a q) ≤
        C * (2 * x) ^ (3 / 5 : ℝ) * Real.log (2 * x) ^ (-A) := by
      refine le_trans (b := ∑ q ∈ S.filter (fun q => ¬ w j q ≤ x), ppsTerm (w₂ q) (d q) q (a q)) ?_ ?_
      · apply le_of_eq
        exact sum_congr rfl fun q hq => by
          rw [show w₂ q = w j q from max_eq_left (lt_of_not_ge (mem_filter.mp hq).2).le]
      · exact (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hS₂)
          (fun _ _ _ => abs_nonneg _)).trans h₂
    have hCK : C ≤ K := le_max_left _ _
    have hLg := Real.rpow_nonneg hlog.le (-A)
    have hLg₂ := Real.rpow_nonneg (hlog.le.trans hlog2) (-A)
    have hlast : C * (2 * x) ^ (3 / 5 : ℝ) * Real.log (2 * x) ^ (-A) ≤
        K * (2 * p) * Real.log x ^ (-A) := by
      calc
        _ ≤ K * (2 * x) ^ (3 / 5 : ℝ) * Real.log (2 * x) ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (by positivity) _)) hLg₂
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp₂' hK)
          (Real.rpow_le_rpow_of_nonpos hlog hlog2 (neg_nonpos.mpr hA.le))
          hLg₂ (by positivity)
    have hfirst : C * p * Real.log x ^ (-A) ≤ K * p * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hp.le) hLg
    rw [← sum_filter_add_sum_filter_not S (fun q => w j q ≤ x)]
    linarith [hleft.trans hfirst, hright.trans hlast]
  have hpieces (q : ℕ) : ppsTerm (z q) (h q) q (a q) ≤
      ∑ j ∈ range n, ppsTerm (w j q) (d q) q (a q) := by
    let E (j : ℕ) := psiAP (w j q) q (a q) - w j q / q.totient
    have hstart : w 0 q = z q := by simp [w]
    have hend : w n q = z q + h q := by dsimp [w]; rw [hpn]
    have hwhole : psiAP (z q + h q) q (a q) - psiAP (z q) q (a q) - h q / q.totient =
        E n - E 0 := by
      dsimp only [E]
      rw [hstart, hend]
      ring
    have hstep (j : ℕ) : ppsTerm (w j q) (d q) q (a q) = |E (j + 1) - E j| := by
      have hsucc : w (j + 1) q = w j q + d q := by simp [w, Nat.cast_add]; ring
      unfold ppsTerm
      dsimp only [E]
      rw [hsucc]
      congr 1
      ring
    simp only [hstep]
    unfold ppsTerm
    rw [hwhole, ← sum_range_sub E]
    exact abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ q ∈ S, ∑ j ∈ range n, ppsTerm (w j q) (d q) q (a q) :=
      sum_le_sum fun q _ => hpieces q
    _ = ∑ j ∈ range n, ∑ q ∈ S, ppsTerm (w j q) (d q) q (a q) := sum_comm
    _ ≤ ∑ _j ∈ range n, 3 * K * p * Real.log x ^ (-A) :=
      sum_le_sum fun j hj => hblock j (mem_range.mp hj)
    _ = (3 * K * Real.log x ^ (-A)) * ((n : ℝ) * p) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ (3 * K * Real.log x ^ (-A)) * (2 * y) := by gcongr
    _ = _ := by ring

/-- The weighted closed window of Halupczok journal page 338 Theorem 2.1
differs from the half-open theta sum by at most the logarithm of its
left endpoint. The possible difference is confined to one integer. -/
theorem thetaAP_closed_left_endpoint {x y : ℝ} (hx : 1 ≤ x) (q : ℕ) (a : ℤ) :
    let W := ∑ p ∈ (range (⌈x + y⌉₊ + 1)).filter (fun p : ℕ =>
      p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + y ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p
    0 ≤ W - thetaAP x y q a ∧ W - thetaAP x y q a ≤ Real.log x := by
  let S := (range (⌈x + y⌉₊ + 1)).filter (fun p : ℕ =>
    p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + y ∧ (p : ℤ) ≡ a [ZMOD q])
  change 0 ≤ (∑ p ∈ S, Real.log p) - thetaAP x y q a ∧
    (∑ p ∈ S, Real.log p) - thetaAP x y q a ≤ Real.log x
  have hopen : thetaAP x y q a = ∑ p ∈ S.filter (fun p : ℕ => x < (p : ℝ)), Real.log p := by
    unfold thetaAP
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S, mem_filter]
    constructor
    · rintro ⟨hp, hp', hxp, hu, ha⟩
      exact ⟨⟨hp, hp', hxp.le, hu, ha⟩, hxp⟩
    · rintro ⟨⟨hp, hp', _, hu, ha⟩, hxp⟩
      exact ⟨hp, hp', hxp, hu, ha⟩
  rw [hopen, ← sum_filter_add_sum_filter_not S (fun p : ℕ => x < (p : ℝ)), add_sub_cancel_left]
  refine ⟨sum_nonneg fun p _ => Real.log_natCast_nonneg p, ?_⟩
  have hsub : S.filter (fun p : ℕ => ¬ x < (p : ℝ)) ⊆ {⌊x⌋₊} := by
    intro p hp
    obtain ⟨hpS, hp'⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) = x := le_antisymm (le_of_not_gt hp') (mem_filter.mp hpS).2.2.1
    rw [← hpx, Nat.floor_natCast, mem_singleton]
  calc
    _ ≤ ∑ p ∈ ({⌊x⌋₊} : Finset ℕ), Real.log p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ Real.log x := by
      rw [sum_singleton]
      have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      exact Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hfloor))
        (Nat.floor_le (zero_le_one.trans hx))

/-- Huxley Iwaniec page 190 display 2.8.
The norm of one zero term has an interval length bound at low height
and a reciprocal height bound at high height. -/
theorem huxley_iwaniec_zero_term_bound {x y z h : ℝ} {ρ : ℂ}
    (hx : 0 < x) (hz : x / 2 ≤ z) (hzx : z ≤ x)
    (hh : 0 ≤ h) (hhy : h ≤ y) (hyx : y ≤ x) (hβ : 0 ≤ ρ.re) (hβ' : ρ.re ≤ 1) :
    ‖(((z + h : ℝ) : ℂ) ^ ρ - (z : ℂ) ^ ρ) / ρ‖ ≤
      if |ρ.im| ≤ x / y then 2 * y * x ^ (ρ.re - 1) else 3 * x ^ ρ.re / |ρ.im| := by
  have hz0 : 0 < z := by linarith
  by_cases hγ : |ρ.im| ≤ x / y
  · rw [ite_eq_left hγ]
    have hm : z ^ (ρ.re - 1) ≤ 2 * x ^ (ρ.re - 1) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2) hz
        (sub_nonpos.mpr hβ')).trans ?_
      rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
      calc
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
          (by norm_num) (by norm_num) (show (-1 : ℝ) ≤ ρ.re - 1 by linarith)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    have ht := LeanLab.KumchevLiu2007.Split1122A12Corr.complex_zero_increment_le (ρ := ρ) hβ' hz0 (le_add_of_nonneg_right hh)
    rw [add_sub_cancel_left] at ht
    calc
      _ ≤ h * z ^ (ρ.re - 1) := ht
      _ ≤ y * (2 * x ^ (ρ.re - 1)) := mul_le_mul hhy hm (by positivity) (hh.trans hhy)
      _ = _ := by ring
  · rw [ite_eq_right hγ, norm_div]
    have him : 0 < |ρ.im| := (div_nonneg hx.le (hh.trans hhy)).trans_lt (lt_of_not_ge hγ)
    have hpow : (z + h) ^ ρ.re ≤ 2 * x ^ ρ.re := by
      calc
        _ ≤ (2 * x) ^ ρ.re := Real.rpow_le_rpow (by positivity) (by linarith) hβ
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hx.le]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ'
    have hzpow := Real.rpow_le_rpow hz0.le hzx hβ
    have hnum : ‖((z + h : ℝ) : ℂ) ^ ρ - (z : ℂ) ^ ρ‖ ≤ 3 * x ^ ρ.re := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < z + h),
        Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      linarith
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg ρ)).trans
      (div_le_div_of_nonneg_left (by positivity) him (Complex.abs_im_le_norm ρ))

/-- CONDITIONAL ON the error bound in the explicit formula of
Huxley Iwaniec page 190 display 2.7.
This gives the two finite zero contributions of display 2.10. -/
theorem huxley_iwaniec_explicit_formula_zero_sum {x y z h R : ℝ} {E : ℂ}
    (Z : Finset ℂ) (m : ℂ → ℕ)
    (hx : 0 < x) (hz : x / 2 ≤ z) (hzx : z ≤ x)
    (hh : 0 ≤ h) (hhy : h ≤ y) (hyx : y ≤ x)
    (hZ : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hEF : ‖E + ∑ ρ ∈ Z, (m ρ : ℂ) * ((((z + h : ℝ) : ℂ) ^ ρ - (z : ℂ) ^ ρ) / ρ)‖ ≤ R) :
    ‖E‖ ≤ R + (∑ ρ ∈ Z with |ρ.im| ≤ x / y, (m ρ : ℝ) * (2 * y * x ^ (ρ.re - 1))) +
      ∑ ρ ∈ Z with x / y < |ρ.im|, (m ρ : ℝ) * (3 * x ^ ρ.re / |ρ.im|) := by
  classical
  let f (ρ : ℂ) := (m ρ : ℂ) * ((((z + h : ℝ) : ℂ) ^ ρ - (z : ℂ) ^ ρ) / ρ)
  have hsum : ∑ ρ ∈ Z, ‖f ρ‖ ≤
      (∑ ρ ∈ Z with |ρ.im| ≤ x / y, (m ρ : ℝ) * (2 * y * x ^ (ρ.re - 1))) +
       ∑ ρ ∈ Z with x / y < |ρ.im|, (m ρ : ℝ) * (3 * x ^ ρ.re / |ρ.im|) := by
    rw [← sum_filter_add_sum_filter_not Z (fun ρ : ℂ => |ρ.im| ≤ x / y)]
    simp only [not_le]
    apply add_le_add <;> apply sum_le_sum
    · intro ρ hρ
      obtain ⟨hρZ, hρlo⟩ := mem_filter.mp hρ
      have hterm := huxley_iwaniec_zero_term_bound (ρ := ρ) hx hz hzx hh hhy hyx
        (hZ ρ hρZ).1 (hZ ρ hρZ).2
      rw [ite_eq_left hρlo] at hterm
      simpa only [f, norm_mul, Complex.norm_natCast] using
        mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (m ρ) : (0 : ℝ) ≤ m ρ)
    · intro ρ hρ
      obtain ⟨hρZ, hρhi⟩ := mem_filter.mp hρ
      have hterm := huxley_iwaniec_zero_term_bound (ρ := ρ) hx hz hzx hh hhy hyx
        (hZ ρ hρZ).1 (hZ ρ hρZ).2
      rw [ite_eq_right (not_le.mpr hρhi)] at hterm
      simpa only [f, norm_mul, Complex.norm_natCast] using
        mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (m ρ) : (0 : ℝ) ≤ m ρ)
  change ‖E + ∑ ρ ∈ Z, f ρ‖ ≤ R at hEF
  have hb := norm_sub_le (E + ∑ ρ ∈ Z, f ρ) (∑ ρ ∈ Z, f ρ)
  rw [add_sub_cancel_right] at hb
  exact hb.trans ((add_le_add hEF ((norm_sum_le _ _).trans hsum)).trans_eq (add_assoc ..).symm)

/-- Huxley Iwaniec page 191, the paragraph after display 2.13.
A possible real zero contributes at most an arbitrarily small
logarithmic multiple of the interval length times the conductor scale. -/
theorem huxley_iwaniec_real_zero_budget
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x F : ℝ, Real.exp 8 ≤ x → 1 ≤ F →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ 2 * F → ∀ χ : DirichletCharacter ℂ q,
        χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β ≤ 1 → χ.LFunction (β : ℂ) = 0 →
        ∀ z h : ℝ, x / 2 ≤ z → 0 ≤ h →
        |((z + h) ^ β - z ^ β) / β| ≤ C * F * h * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hsmall⟩ := LeanLab.KumchevLiu2007.Split1122A12Corr.real_zero_short_interval A (A + 1) (by linarith)
  let C := max K 1
  have hC₁ : 1 ≤ C := le_max_right _ _
  refine ⟨C, zero_lt_one.trans_le hC₁, ?_⟩
  intro x F hx hF q _ hq χ hχ hχ2 β hβ hzero z h hz hh
  have hx0 : 0 < x := (Real.exp_pos 8).trans_le hx
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hL8 : 8 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hL : 0 < Real.log x := by linarith
  have hLpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL.le _
  by_cases hFbig : Real.log x ^ A ≤ F
  · have hz1 : 1 ≤ z := by linarith
    have hb : z ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (sub_nonpos.mpr hβ)
    have hfactor : 1 ≤ F * Real.log x ^ (-A) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hL A), one_mul]
      exact hFbig
    have hCF : 1 ≤ C * (F * Real.log x ^ (-A)) :=
      one_le_mul_of_one_le_of_one_le hC₁ hfactor
    have hinc := LeanLab.KumchevLiu2007.Split1122A12Corr.real_zero_increment_le (v := z + h) hβ (zero_lt_one.trans_le hz1)
      (le_add_of_nonneg_right hh)
    calc
      _ ≤ h * z ^ (β - 1) := by simpa only [add_sub_cancel_left] using hinc
      _ ≤ h := mul_le_of_le_one_right hh hb
      _ ≤ h * (C * (F * Real.log x ^ (-A))) := le_mul_of_one_le_right hh hCF
      _ = _ := by ring
  · have hqL : (q : ℝ) ≤ Real.log x ^ (A + 1) := by
      calc
        _ ≤ 2 * F := hq
        _ ≤ Real.log x * Real.log x ^ A := by
          exact mul_le_mul (by linarith) (le_of_not_ge hFbig) (by positivity) hL.le
        _ = _ := by rw [Real.rpow_add hL, Real.rpow_one, mul_comm]
    have hzs : Real.sqrt x ≤ z := by
      apply le_trans _ hz
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ x - 4 by linarith) hx0.le]
    have hCK : K ≤ C * F :=
      (le_max_left K 1).trans (le_mul_of_one_le_right (zero_le_one.trans hC₁) hF)
    have hb := hsmall x (by linarith) hL8 q hqL χ hχ hχ2 β hβ hzero z (z + h) hzs
      (le_add_of_nonneg_right hh)
    rw [add_sub_cancel_left] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hh) hLpow)

/-- Both sealed PPS small modulus ranges follow from the fixed-length
Huxley Iwaniec input at theta equal to three fifths. PPS1984 page 531
display 5 and Huxley Iwaniec pages 189 to 190 displays 1.6, 2.5 and 2.9.
CONDITIONAL ON the fixed-length Mangoldt estimate. -/
theorem small_moduli_ranges_of_huxley_iwaniec
    (hfixed : ∀ A : ℝ, 0 < A → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ x ^ (3 / 5 : ℝ)) → (∀ q, x / 2 ≤ z q ∧ z q ≤ x) →
      ∑ q ∈ Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊, ppsTerm (z q) (h q) q (a q) ≤
        C * x ^ (3 / 5 : ℝ) * Real.log x ^ (-A)) :
    (type_of% @siegel_walfisz_range) ∧ (type_of% @zero_density_range) := by
  have hsub (x Q : ℝ) (p : ℕ → Prop) [DecidablePred p] :
      (((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))).filter p) ⊆
        Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hinner, _⟩ := mem_filter.mp hq
    obtain ⟨hq, hxq⟩ := mem_filter.mp hinner
    exact mem_Icc.mpr ⟨(mem_Icc.mp hq).1, Nat.le_floor hxq⟩
  have huniform (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
      ∃ C x₀ : ℝ, ∀ x y Q : ℝ, x₀ ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
        ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
        (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∀ (p : ℕ → Prop) [DecidablePred p],
        ∑ q ∈ ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))).filter p,
          ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
    obtain ⟨C, x₀, hu⟩ := huxley_iwaniec_uniform_of_fixed hfixed A hA
    refine ⟨C, max x₀ 1, ?_⟩
    intro x y Q hx hxy hyx a h z ha hh hz p _
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hy : x ^ (3 / 5 : ℝ) ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 3 / 5 ≤ 3 / 5 + ε)).trans hxy
    exact hu x y ((le_max_left _ _).trans hx) hy hyx a h z ha hh
      (fun q => ⟨(hz q).1.le, (hz q).2⟩) _ (hsub x Q p)
  constructor
  · intro A D ε hA hε
    obtain ⟨C, x₀, hu⟩ := huniform A ε hA hε
    exact ⟨C, x₀, fun x y Q hx hy hyx a h z ha hh hz =>
      hu x y Q hx hy hyx a h z ha hh hz (fun q => (q : ℝ) ≤ Real.log x ^ D)⟩
  · intro A ε hA hε
    obtain ⟨C, x₀, hu⟩ := huniform A ε hA hε
    exact ⟨1, C, x₀, fun x y Q hx hy hyx a h z ha hh hz =>
      hu x y Q hx hy hyx a h z ha hh hz (fun q => Real.log x ^ (1 : ℝ) < (q : ℝ))⟩


/-- Huxley Iwaniec page 190 display 2.10. Pass from cumulative zero counts
to the sum weighted by x to the real part. Subintervals of width one over
log x cost an explicit logarithmic factor. -/
theorem huxley_iwaniec_weighted_count {ι : Type*} (Z : Finset ι)
    (β m : ι → ℝ) (x B : ℝ) (hx : 1 < x) (hB : 0 ≤ B)
    (hβ : ∀ i ∈ Z, 0 ≤ β i ∧ β i ≤ 1) (hm : ∀ i ∈ Z, 0 ≤ m i)
    (hd : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      x ^ α * ∑ i ∈ Z.filter (fun i => α ≤ β i), m i ≤ B) :
    ∑ i ∈ Z, m i * x ^ β i ≤ (Real.log x + 1) * Real.exp 1 * B := by
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  have hL : 0 < L := Real.log_pos hx
  let n := ⌊L⌋₊
  let j (i : ι) := ⌊β i * L⌋₊
  let f (i : ι) := m i * x ^ β i
  have hj (i : ι) (hi : i ∈ Z) : j i ∈ range (n + 1) := by
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact mul_le_of_le_one_left hL.le (hβ i hi).2
  rw [← sum_fiberwise_of_maps_to hj f]
  have hblock (k : ℕ) (hk : k ∈ range (n + 1)) :
      ∑ i ∈ Z.filter (fun i => j i = k), f i ≤ Real.exp 1 * B := by
    let α := (k : ℝ) / L
    have hα0 : 0 ≤ α := by positivity
    have hkL : (k : ℝ) ≤ L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.floor_le hL.le)
    have hα1 : α ≤ 1 := (div_le_iff₀ hL).mpr (by simpa only [one_mul] using hkL)
    have hleft (i : ι) (hi : i ∈ Z.filter (fun i => j i = k)) : α ≤ β i := by
      have hb := (hβ i (mem_filter.mp hi).1).1
      have hf := Nat.floor_le (mul_nonneg hb hL.le)
      rw [show ⌊β i * L⌋₊ = k from (mem_filter.mp hi).2] at hf
      exact (div_le_iff₀ hL).mpr hf
    have hright (i : ι) (hi : i ∈ Z.filter (fun i => j i = k)) :
        x ^ β i ≤ Real.exp 1 * x ^ α := by
      have hh := Nat.lt_floor_add_one (β i * L)
      rw [show ⌊β i * L⌋₊ = k from (mem_filter.mp hi).2] at hh
      have hαL : L * α = k := by dsimp [α]; field_simp
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by change L * β i ≤ 1 + L * α; rw [hαL]; linarith)
    calc
      _ ≤ ∑ i ∈ Z.filter (fun i => j i = k), m i * (Real.exp 1 * x ^ α) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hright i hi) (hm i (mem_filter.mp hi).1)
      _ ≤ ∑ i ∈ Z.filter (fun i => α ≤ β i), m i * (Real.exp 1 * x ^ α) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, hleft i hi⟩
        · exact fun i hi _ => mul_nonneg (hm i (mem_filter.mp hi).1) (by positivity)
      _ = Real.exp 1 * (x ^ α * ∑ i ∈ Z.filter (fun i => α ≤ β i), m i) := by
        rw [← sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd α hα0 hα1) (Real.exp_pos 1).le
  calc
    _ ≤ ∑ _k ∈ range (n + 1), Real.exp 1 * B := sum_le_sum hblock
    _ = ((n : ℝ) + 1) * (Real.exp 1 * B) := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le hL.le) 1) (by positivity)


end LeanLab.Halupczok2012.Feed1122SmallModuli

#print axioms LeanLab.Halupczok2012.Feed1122SmallModuli.small_moduli_of_leaves
