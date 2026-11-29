/-
Proof of the MEDIUM leaf `prime_count_interval_log_saving` of
SPLIT_upper_self_scaled_deleted_prime_cofactor, which now imports this file and uses
`prime_count_interval_log_saving_proved` in place of its open goal.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53, "from the prime number theorem".
The statement: the number of primes in (u, v] is the integral of 1 / log from u to v up to
C v (log v)^(-A), for every A, uniformly in 2 ≤ u ≤ v.

Input: the lab's ported strong PNT `LeanLab.PNTPort.psi_explicit_strong`, the
de la Vallee Poussin error term for psi. No open goal in this file. Steps, all PROVED here:
- y^B ≤ B^B exp(y), and with it theta(x) = x up to C x (log x)^(-A) from the psi estimate.
- integration by parts for the integral of 1 / log.
- the integral of (log t)^(-(A+2)) from 2 to y is at most C y (log y)^(-A).
- u (log u)^(-A) ≤ (1 + A / log 2)^A v (log v)^(-A) for 2 ≤ u ≤ v.
- partial summation from theta to pi at one point y and in uniform form, CONDITIONAL in form on
  the theta estimate, by Mathlib's `Chebyshev.primeCounting_eq_theta_div_log_add_integral`.
- the primes in the integer interval (a, b] number pi(b) - pi(a); 1 / log is interval integrable.
- the unit statement from the theta estimate, from the psi estimate, and outright.

This file adds no definition and edits no existing file. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import Mathlib
import LeanLab.PNTPort.StrongPNT.Bridge

namespace LeanLab.BHP1997.Upper312Route

/-- PROVED: 1 / log is interval integrable from 2 to y, for y ≥ 2. -/
theorem one_div_log_intervalIntegrable {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable (fun w : ℝ => 1 / Real.log w) MeasureTheory.volume 2 y := by
  apply ContinuousOn.intervalIntegrable_of_Icc hy
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun w hw => by
      simp only [Set.mem_Icc] at hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hw.1])
  · intro w hw
    simp only [Set.mem_Icc] at hw
    exact (Real.log_pos (by linarith [hw.1])).ne'

/-- PROVED: a power is dominated by the exponential, y^B ≤ B^B exp(y) for y ≥ 0 and B > 0. -/
theorem rpow_le_rpow_self_mul_exp {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y) :
    y ^ B ≤ B ^ B * Real.exp y := by
  have h1 : y / B ≤ Real.exp (y / B) := by linarith [Real.add_one_le_exp (y / B)]
  have h2 : (y / B) ^ B ≤ Real.exp (y / B) ^ B :=
    Real.rpow_le_rpow (div_nonneg hy hB.le) h1 hB.le
  rw [← Real.exp_mul, div_mul_cancel₀ y hB.ne', Real.div_rpow hy hB.le,
    div_le_iff₀ (Real.rpow_pos_of_pos hB B)] at h2
  linarith

/-- PROVED, CONDITIONAL ON the cited input: the theta estimate of `theta_log_power_saving`
follows from the prime number theorem for psi with the de la Vallee Poussin error term, in the
exact form of the lab's `LeanLab.PNTPort.psi_explicit_strong`, taken here as a hypothesis because
that module was not in the build cache. Prime powers by Mathlib's
`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`; exp(-c sqrt(log x)) and sqrt x log x against
x (log x)^(-A) by the lemma above. A lane with the PNT port built closes the leaf with
`theta_log_power_saving_of_psi LeanLab.PNTPort.psi_explicit_strong`. -/
theorem theta_log_power_saving_of_psi
    (hψ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨c, hc, K, hK⟩ := hψ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (A + 1) ^ (A + 1) * (2 : ℝ) ^ (A + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 * A) ^ (2 * A) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c ^ (2 * A) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos hc _
  refine ⟨2 * M + |K| * (b / a), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
  have hL : 0 < L := hLdef ▸ Real.log_pos (by linarith)
  have hP : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  have hneg : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL.le A
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hexp : Real.exp (L / 2) = √x := by rw [Real.exp_half, hLdef, Real.exp_log hx0]
  have h2 := rpow_le_rpow_self_mul_exp (B := A + 1) (by linarith) (y := L / 2) (by positivity)
  rw [hexp, Real.div_rpow hL.le (by norm_num), Real.rpow_add_one hL.ne',
    div_le_iff₀ (by positivity)] at h2
  have hpt := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  rw [← hLdef] at hpt
  have hii : 2 * √x * L ≤ 2 * M * x * L ^ (-A) := by
    rw [hneg, le_mul_inv_iff₀ hP]
    calc 2 * √x * L * L ^ A = 2 * √x * (L ^ A * L) := by ring
      _ ≤ 2 * √x * ((A + 1) ^ (A + 1) * √x * (2 : ℝ) ^ (A + 1)) := by gcongr
      _ = 2 * M * (√x * √x) := by rw [hM]; ring
      _ = 2 * M * x := by rw [hsq]
  have hs : 0 ≤ √L := Real.sqrt_nonneg L
  have h3 := rpow_le_rpow_self_mul_exp (B := 2 * A) (by linarith) (y := c * √L) (by positivity)
  have hsA : (√L) ^ (2 * A) = L ^ A := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [Real.mul_rpow hc.le hs, hsA, ← ha, ← hb] at h3
  have hiii : Real.exp (-c * √L) ≤ b / a * L ^ (-A) := by
    rw [hneg, neg_mul, Real.exp_neg, ← sub_nonneg]
    have he : b / a * (L ^ A)⁻¹ - (Real.exp (c * √L))⁻¹ =
        (b * Real.exp (c * √L) - a * L ^ A) / (a * L ^ A * Real.exp (c * √L)) := by
      have := Real.exp_pos (c * √L)
      field_simp
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  have hpx := hK x hx
  rw [← hLdef] at hpx
  have hKx : K * x * Real.exp (-c * √L) ≤ |K| * (b / a) * x * L ^ (-A) := by
    calc K * x * Real.exp (-c * √L) ≤ |K| * x * Real.exp (-c * √L) := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * x * (b / a * L ^ (-A)) := by gcongr
      _ = |K| * (b / a) * x * L ^ (-A) := by ring
  have htri := abs_sub (Chebyshev.psi x - x) (Chebyshev.psi x - Chebyshev.theta x)
  have he : Chebyshev.theta x - x =
      (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
  have hfin : (2 * M + |K| * (b / a)) * x * L ^ (-A) =
      2 * M * x * L ^ (-A) + |K| * (b / a) * x * L ^ (-A) := by ring
  rw [← hLdef, he, hfin]
  linarith

/-- PROVED: the prime number theorem for theta with a saving of every power of log, the input
behind P0069 page 53, "from the prime number theorem". From the lab's
`LeanLab.PNTPort.psi_explicit_strong`, the ported de la Vallee Poussin error term for psi, by
`theta_log_power_saving_of_psi`. -/
theorem theta_log_power_saving :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.log x ^ (-A) :=
  theta_log_power_saving_of_psi LeanLab.PNTPort.psi_explicit_strong

/-- PROVED: integration by parts for the logarithmic integral, a calculus step of the partial
summation behind P0069 page 53. The derivative of w / log w is 1 / log w - 1 / log^2 w, so the
integral of 1 / log from 2 to y is y / log y - 2 / log 2 plus the integral of 1 / log^2. -/
theorem li_integration_by_parts {y : ℝ} (hy : 2 ≤ y) :
    ∫ w in (2 : ℝ)..y, 1 / Real.log w =
      y / Real.log y - 2 / Real.log 2 + ∫ w in (2 : ℝ)..y, 1 / Real.log w ^ 2 := by
  have hI2 : IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hderiv : ∀ w ∈ Set.uIcc 2 y, HasDerivAt (fun w : ℝ => w / Real.log w)
      (1 / Real.log w - 1 / Real.log w ^ 2) w := by
    intro w hw
    rw [Set.uIcc_of_le hy] at hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hL : 0 < Real.log w := Real.log_pos (by linarith [hw.1])
    have h := (hasDerivAt_id w).div (Real.hasDerivAt_log hw0.ne') hL.ne'
    have e : 1 / Real.log w - 1 / Real.log w ^ 2 =
        (1 * Real.log w - id w * w⁻¹) / Real.log w ^ 2 := by
      simp only [id]
      field_simp
    rw [e]
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((one_div_log_intervalIntegrable hy).sub hI2)
  rw [intervalIntegral.integral_sub (one_div_log_intervalIntegrable hy) hI2] at h
  linarith

/-- PROVED: the integral of a negative power of log, a calculus step of the partial summation
behind P0069 page 53. The integral of (log t)^(-(A+2)) from 2 to y is at most C y (log y)^(-A);
split at s = max(2, sqrt y), the part below is at most sqrt y (log 2)^(-(A+2)) and the part
above at most y (log sqrt y)^(-(A+2)). -/
theorem integral_log_rpow_neg_le :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
      ∫ t in (2 : ℝ)..y, Real.log t ^ (-(A + 2)) ≤ C * y * Real.log y ^ (-A) := by
  intro A hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : ∀ a b : ℝ, 2 ≤ a → a ≤ b → ∫ t in a..b, Real.log t ^ (-(A + 2)) ≤
      Real.log a ^ (-(A + 2)) * (b - a) := by
    intro a b ha hab
    have hLa : 0 < Real.log a := Real.log_pos (by linarith)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := Real.log a ^ (-(A + 2))) (f := fun t => Real.log t ^ (-(A + 2))) (fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        have hLx : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hx.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_rpow_of_nonpos hLa hLx (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact le_trans (le_abs_self _) h
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => Real.log t ^ (-(A + 2))) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.rpow_const
    · exact Real.continuousOn_log.mono (fun w hw => by
        simp only [Set.mem_Icc] at hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hw.1])
    · intro w hw
      simp only [Set.mem_Icc] at hw
      exact Or.inl (Real.log_pos (by linarith [hw.1])).ne'
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ, g2 = Real.log 2 ^ (-(A + 2)) := ⟨_, rfl⟩
  have hg20 : 0 ≤ g2 := hg2 ▸ Real.rpow_nonneg hl2.le _
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = Real.log 2 ^ (-(2 : ℝ)) / (2 : ℝ) ^ (-(A + 2)) := ⟨_, rfl⟩
  refine ⟨g2 * ((2 : ℝ) ^ A * A ^ A) + K2, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hL2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hL : 0 < Real.log y := by linarith
  have hsy1 : 1 < √y := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hsy0 : 0 < √y := by linarith
  have hsq : √y * √y = y := Real.mul_self_sqrt hy0.le
  have hsyy : √y ≤ y := by nlinarith
  have hlogs : Real.log (√y) = Real.log y / 2 := Real.log_sqrt hy0.le
  have hexp : Real.exp (Real.log y / 2) = √y := by rw [Real.exp_half, Real.exp_log hy0]
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = Real.log y := ⟨_, rfl⟩
  rw [← hLd] at hL hL2 hlogs hexp ⊢
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max 2 (√y) := ⟨_, rfl⟩
  have hs2 : 2 ≤ s := hs ▸ le_max_left _ _
  have hss : √y ≤ s := hs ▸ le_max_right _ _
  have hsy : s ≤ y := hs ▸ max_le hy hsyy
  have hs2y : s - 2 ≤ √y := by
    rcases max_cases 2 (√y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hs, h] <;> linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 2 s le_rfl hs2) (hint s y hs2 hsy)
  have hp1 := hH 2 s le_rfl hs2
  have hp2 := hH s y hs2 hsy
  have h2 := rpow_le_rpow_self_mul_exp (B := A) hA (y := L / 2) (by positivity)
  rw [hexp, Real.div_rpow hL.le (by norm_num), div_le_iff₀ (by positivity)] at h2
  have hP : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  have hneg : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL.le A
  have hroot : √y ≤ (2 : ℝ) ^ A * A ^ A * y * L ^ (-A) := by
    rw [hneg, le_mul_inv_iff₀ hP]
    calc √y * L ^ A ≤ √y * (A ^ A * √y * (2 : ℝ) ^ A) := by gcongr
      _ = (2 : ℝ) ^ A * A ^ A * (√y * √y) := by ring
      _ = (2 : ℝ) ^ A * A ^ A * y := by rw [hsq]
  have hLA0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL.le _
  have h20 : 0 < (2 : ℝ) ^ (-(A + 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hgs : Real.log s ^ (-(A + 2)) ≤ K2 * L ^ (-A) := by
    have h1 : Real.log s ^ (-(A + 2)) ≤ (L / 2) ^ (-(A + 2)) := by
      rw [← hlogs]
      exact Real.rpow_le_rpow_of_nonpos (Real.log_pos hsy1)
        (Real.log_le_log (by linarith) hss) (by linarith)
    have h3 : (L / 2) ^ (-(A + 2)) = L ^ (-A) * L ^ (-(2 : ℝ)) / (2 : ℝ) ^ (-(A + 2)) := by
      rw [Real.div_rpow hL.le (by norm_num)]
      congr 1
      rw [neg_add, Real.rpow_add hL]
    have h4 : L ^ (-(2 : ℝ)) ≤ Real.log 2 ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hl2 hL2 (by norm_num)
    rw [h3] at h1
    calc Real.log s ^ (-(A + 2)) ≤ L ^ (-A) * L ^ (-(2 : ℝ)) / (2 : ℝ) ^ (-(A + 2)) := h1
      _ ≤ L ^ (-A) * Real.log 2 ^ (-(2 : ℝ)) / (2 : ℝ) ^ (-(A + 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hLA0) h20.le
      _ = K2 * L ^ (-A) := by rw [hK2]; ring
  have hgs0 : 0 ≤ Real.log s ^ (-(A + 2)) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have e1 : Real.log 2 ^ (-(A + 2)) * (s - 2) ≤ g2 * ((2 : ℝ) ^ A * A ^ A * y * L ^ (-A)) := by
    rw [← hg2]
    exact mul_le_mul_of_nonneg_left (hs2y.trans hroot) hg20
  have e2 : Real.log s ^ (-(A + 2)) * (y - s) ≤ K2 * L ^ (-A) * y := by
    calc Real.log s ^ (-(A + 2)) * (y - s) ≤ Real.log s ^ (-(A + 2)) * y :=
          mul_le_mul_of_nonneg_left (by linarith) hgs0
      _ ≤ K2 * L ^ (-A) * y := mul_le_mul_of_nonneg_right hgs hy0.le
  have hfin : (g2 * ((2 : ℝ) ^ A * A ^ A) + K2) * y * L ^ (-A) =
      g2 * ((2 : ℝ) ^ A * A ^ A * y * L ^ (-A)) + K2 * L ^ (-A) * y := by ring
  rw [← hsplit, hfin]
  linarith

/-- PROVED: the majorant u (log u)^(-A) is increasing up to a constant factor on u ≥ 2:
u (log u)^(-A) ≤ (1 + A / log 2)^A v (log v)^(-A) for 2 ≤ u ≤ v. -/
theorem log_power_scale_le {A : ℝ} (hA : 0 < A) {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    u * Real.log u ^ (-A) ≤ (1 + A / Real.log 2) ^ A * (v * Real.log v ^ (-A)) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Lu, hLu⟩ : ∃ Lu : ℝ, Lu = Real.log u := ⟨_, rfl⟩
  obtain ⟨Lv, hLv⟩ : ∃ Lv : ℝ, Lv = Real.log v := ⟨_, rfl⟩
  have hLu2 : Real.log 2 ≤ Lu := hLu ▸ Real.log_le_log (by norm_num) hu
  have hLu0 : 0 < Lu := by linarith
  have hLuv : Lu ≤ Lv := by rw [hLu, hLv]; exact Real.log_le_log hu0 huv
  have hLv0 : 0 < Lv := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = v / u := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hu0]; linarith
  have hur : u * r = v := by rw [hr]; field_simp
  have hlogr : Real.log r = Lv - Lu := by rw [hr, Real.log_div hv0.ne' hu0.ne', hLu, hLv]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r ^ (1 / A) := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := hρ ▸ Real.one_le_rpow hr1 (by positivity)
  have hρA : ρ ^ A = r := by
    rw [hρ, ← Real.rpow_mul (by linarith), one_div_mul_cancel hA.ne', Real.rpow_one]
  have hlog : Real.log r ≤ A * ρ := by
    have := Real.log_le_rpow_div (x := r) (by linarith) (ε := 1 / A) (by positivity)
    rw [← hρ] at this
    calc Real.log r ≤ ρ / (1 / A) := this
      _ = A * ρ := by field_simp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + A / Real.log 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hq : 1 ≤ Lu / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have hLvle : Lv ≤ Lu * κ * ρ := by
    have h1 : A * ρ ≤ Lu / Real.log 2 * (A * ρ) :=
      le_mul_of_one_le_left (by positivity) hq
    have h2 : Lu ≤ Lu * ρ := le_mul_of_one_le_right hLu0.le hρ1
    have h3 : Lu * κ * ρ = Lu * ρ + Lu / Real.log 2 * (A * ρ) := by rw [hκ]; field_simp
    linarith
  have hpow : Lv ^ A ≤ κ ^ A * Lu ^ A * r := by
    calc Lv ^ A ≤ (Lu * κ * ρ) ^ A := Real.rpow_le_rpow hLv0.le hLvle hA.le
      _ = κ ^ A * Lu ^ A * r := by
          rw [Real.mul_rpow (by positivity) (by linarith),
            Real.mul_rpow hLu0.le hκ0.le, hρA]
          ring
  have hPu : 0 < Lu ^ A := Real.rpow_pos_of_pos hLu0 A
  have hPv : 0 < Lv ^ A := Real.rpow_pos_of_pos hLv0 A
  have hκA : 0 < κ ^ A := Real.rpow_pos_of_pos hκ0 A
  rw [← hLu, ← hLv, ← hκ, Real.rpow_neg hLu0.le, Real.rpow_neg hLv0.le]
  have key : u * Lv ^ A ≤ κ ^ A * v * Lu ^ A := by
    calc u * Lv ^ A ≤ u * (κ ^ A * Lu ^ A * r) := by gcongr
      _ = κ ^ A * (u * r) * Lu ^ A := by ring
      _ = κ ^ A * v * Lu ^ A := by rw [hur]
  calc u * (Lu ^ A)⁻¹ = (u * Lv ^ A) * ((Lu ^ A)⁻¹ * (Lv ^ A)⁻¹) := by field_simp
    _ ≤ (κ ^ A * v * Lu ^ A) * ((Lu ^ A)⁻¹ * (Lv ^ A)⁻¹) := by gcongr
    _ = κ ^ A * (v * (Lv ^ A)⁻¹) := by field_simp

/-- PROVED from the two calculus leaves above, CONDITIONAL in form on the theta estimate, taken
as a hypothesis: partial summation from theta to pi at one point, the step between the prime
number theorem and the count of primes used at P0069 page 53. By Mathlib's
`Chebyshev.primeCounting_eq_theta_div_log_add_integral`, pi(y) = theta(y) / log y + the integral
of theta(t) / (t log^2 t) from 2 to y; subtracting the integration by parts identity leaves
(theta(y) - y) / log y + 2 / log 2 + the integral of (theta(t) - t) / (t log^2 t). -/
theorem primeCounting_sub_li_of_theta
    (hθ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - ∫ w in (2 : ℝ)..y, 1 / Real.log w| ≤
        C * y * Real.log y ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0⟩ := hθ A hA
  obtain ⟨D, hD⟩ := integral_log_rpow_neg_le A hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = |C0| := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := hC1def ▸ abs_nonneg C0
  have hC1 : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C1 * x * Real.log x ^ (-A) := by
    intro x hx
    have h0 : 0 ≤ x * Real.log x ^ (-A) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    calc |Chebyshev.theta x - x| ≤ C0 * x * Real.log x ^ (-A) := hC0 x hx
      _ = C0 * (x * Real.log x ^ (-A)) := by ring
      _ ≤ C1 * (x * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (hC1def ▸ le_abs_self C0) h0
      _ = C1 * x * Real.log x ^ (-A) := by ring
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + A / Real.log 2) ^ A := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 * Real.log 2 ^ (-A) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hl2 _)
  refine ⟨C1 / Real.log 2 + 2 / Real.log 2 / m * κ + C1 * D, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hLy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hLy0 : 0 < Real.log y := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = y * Real.log y ^ (-A) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ mul_nonneg hy0.le (Real.rpow_nonneg hLy0.le _)
  have hscale : m ≤ κ * E := by
    rw [hm, hκ, hE]
    exact log_power_scale_le hA le_rfl hy
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hy
  have hli := li_integration_by_parts hy
  have hI1 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq y)
  have hI2 : IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hdiff := intervalIntegral.integral_sub hI1 hI2
  have hg : IntervalIntegrable (fun t => C1 * Real.log t ^ (-(A + 2)))
      MeasureTheory.volume 2 y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hy
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const
    · exact Real.continuousOn_log.mono (fun w hw => by
        simp only [Set.mem_Icc] at hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hw.1])
    · intro w hw
      simp only [Set.mem_Icc] at hw
      exact Or.inl (Real.log_pos (by linarith [hw.1])).ne'
  have hT3 : |∫ t in (2 : ℝ)..y, (Chebyshev.theta t / (t * Real.log t ^ 2) -
      1 / Real.log t ^ 2)| ≤ ∫ t in (2 : ℝ)..y, C1 * Real.log t ^ (-(A + 2)) := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hy _ hg
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht2 : 2 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    have hL : 0 < Real.log t := Real.log_pos (by linarith)
    have e : Real.log t ^ (-(A + 2)) = Real.log t ^ (-A) / Real.log t ^ 2 := by
      rw [neg_add, Real.rpow_add hL, Real.rpow_neg hL.le (2 : ℝ), Real.rpow_two, div_eq_mul_inv]
    have hpos : 0 < t * Real.log t ^ 2 := by positivity
    have e2 : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 =
        (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
    have e3 : C1 * Real.log t ^ (-(A + 2)) * (t * Real.log t ^ 2) =
        C1 * t * Real.log t ^ (-A) := by rw [e]; field_simp
    rw [Real.norm_eq_abs, e2, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, e3]
    exact hC1 t ht2
  rw [intervalIntegral.integral_const_mul] at hT3
  have hT3' : |∫ t in (2 : ℝ)..y, (Chebyshev.theta t / (t * Real.log t ^ 2) -
      1 / Real.log t ^ 2)| ≤ C1 * D * E := by
    calc _ ≤ C1 * ∫ t in (2 : ℝ)..y, Real.log t ^ (-(A + 2)) := hT3
      _ ≤ C1 * (D * y * Real.log y ^ (-A)) := mul_le_mul_of_nonneg_left (hD y hy) hC10
      _ = C1 * D * E := by rw [hE]; ring
  have hT1 : |(Chebyshev.theta y - y) / Real.log y| ≤ C1 / Real.log 2 * E := by
    rw [abs_div, abs_of_pos hLy0, div_le_iff₀ hLy0]
    calc |Chebyshev.theta y - y| ≤ C1 * y * Real.log y ^ (-A) := hC1 y hy
      _ = C1 * E := by rw [hE]; ring
      _ = C1 / Real.log 2 * E * Real.log 2 := by field_simp
      _ ≤ C1 / Real.log 2 * E * Real.log y :=
          mul_le_mul_of_nonneg_left hLy (by positivity)
  have hT2 : 2 / Real.log 2 ≤ 2 / Real.log 2 / m * κ * E := by
    calc 2 / Real.log 2 = 2 / Real.log 2 / m * m := by field_simp
      _ ≤ 2 / Real.log 2 / m * (κ * E) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 2 / Real.log 2 / m * κ * E := by ring
  have hT2a : |2 / Real.log 2| = 2 / Real.log 2 := abs_of_pos (by positivity)
  have hid : (Nat.primeCounting ⌊y⌋₊ : ℝ) - ∫ w in (2 : ℝ)..y, 1 / Real.log w =
      (Chebyshev.theta y - y) / Real.log y + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..y, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2) := by
    rw [hpi, hli, hdiff]
    ring
  have hfin : (C1 / Real.log 2 + 2 / Real.log 2 / m * κ + C1 * D) * y * Real.log y ^ (-A) =
      C1 / Real.log 2 * E + 2 / Real.log 2 / m * κ * E + C1 * D * E := by rw [hE]; ring
  rw [hid, hfin]
  have h1 := abs_add_le ((Chebyshev.theta y - y) / Real.log y + 2 / Real.log 2)
    (∫ t in (2 : ℝ)..y, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
  have h2 := abs_add_le ((Chebyshev.theta y - y) / Real.log y) (2 / Real.log 2)
  linarith

/-- PROVED from the leaf `primeCounting_sub_li_of_theta` and `log_power_scale_le`, CONDITIONAL
in form on the theta estimate: the uniform form, pi(y) is the integral of 1 / log from 2 to y
up to C v (log v)^(-A) for 2 ≤ y ≤ v. -/
theorem primeCounting_sub_li_uniform_of_theta
    (hθ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ y v : ℝ, 2 ≤ y → y ≤ v →
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - ∫ w in (2 : ℝ)..y, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := primeCounting_sub_li_of_theta hθ A hA
  refine ⟨|C| * (1 + A / Real.log 2) ^ A, fun y v hy hyv => ?_⟩
  have h0 : 0 ≤ y * Real.log y ^ (-A) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  calc |(Nat.primeCounting ⌊y⌋₊ : ℝ) - ∫ w in (2 : ℝ)..y, 1 / Real.log w|
      ≤ C * y * Real.log y ^ (-A) := hC y hy
    _ = C * (y * Real.log y ^ (-A)) := by ring
    _ ≤ |C| * (y * Real.log y ^ (-A)) := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * ((1 + A / Real.log 2) ^ A * (v * Real.log v ^ (-A))) :=
        mul_le_mul_of_nonneg_left (log_power_scale_le hA hy hyv) (abs_nonneg C)
    _ = |C| * (1 + A / Real.log 2) ^ A * v * Real.log v ^ (-A) := by ring

/-- PROVED: the primes in the integer interval (a, b] number pi(b) - pi(a). -/
theorem card_primes_Ioc_add_primeCounting {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.primeCounting,
    Nat.primeCounting', Nat.count_eq_card_filter_range, ← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    by_cases hp : n.Prime <;> simp [hp]
    omega
  · rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at h1 h2
    omega

/-- PROVED with no open goal, CONDITIONAL ON the theta estimate as a hypothesis: the statement of
`prime_count_interval_log_saving`, the MEDIUM leaf of
SPLIT_upper_self_scaled_deleted_prime_cofactor, verbatim. P0069 page 53, the step
"from the prime number theorem". The uniform partial summation at the endpoints u and v with the same majorant, the
count of primes in an integer interval, additivity of the integral, the triangle inequality. -/
theorem prime_count_interval_log_saving_of_theta
    (hθ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := primeCounting_sub_li_uniform_of_theta hθ A hA
  refine ⟨2 * C, fun u v hu huv => ?_⟩
  have hv : (2 : ℝ) ≤ v := hu.trans huv
  have h1 := hC u v hu huv
  have h2 := hC v v hv le_rfl
  have hfl : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hcard : (((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊v⌋₊ : ℝ) - (Nat.primeCounting ⌊u⌋₊ : ℝ) := by
    rw [← card_primes_Ioc_add_primeCounting hfl]
    push_cast
    ring
  have hint : ∫ w in u..v, 1 / Real.log w =
      (∫ w in (2 : ℝ)..v, 1 / Real.log w) - ∫ w in (2 : ℝ)..u, 1 / Real.log w :=
    (intervalIntegral.integral_interval_sub_left (one_div_log_intervalIntegrable hv)
      (one_div_log_intervalIntegrable hu)).symm
  rw [hcard, hint]
  have h3 := abs_sub ((Nat.primeCounting ⌊v⌋₊ : ℝ) - ∫ w in (2 : ℝ)..v, 1 / Real.log w)
    ((Nat.primeCounting ⌊u⌋₊ : ℝ) - ∫ w in (2 : ℝ)..u, 1 / Real.log w)
  have h4 : (Nat.primeCounting ⌊v⌋₊ : ℝ) - (Nat.primeCounting ⌊u⌋₊ : ℝ) -
      ((∫ w in (2 : ℝ)..v, 1 / Real.log w) - ∫ w in (2 : ℝ)..u, 1 / Real.log w) =
      ((Nat.primeCounting ⌊v⌋₊ : ℝ) - ∫ w in (2 : ℝ)..v, 1 / Real.log w) -
        ((Nat.primeCounting ⌊u⌋₊ : ℝ) - ∫ w in (2 : ℝ)..u, 1 / Real.log w) := by ring
  rw [h4]
  have h5 : 2 * C * v * Real.log v ^ (-A) =
      C * v * Real.log v ^ (-A) + C * v * Real.log v ^ (-A) := by ring
  rw [h5]
  linarith

/-- PROVED with no open goal, CONDITIONAL ON the cited input as a hypothesis: the statement of
`prime_count_interval_log_saving` from the prime number theorem for psi with the
de la Vallee Poussin error term, in the exact form of the lab's
`LeanLab.PNTPort.psi_explicit_strong`. A lane with the PNT port built proves the unit by
`prime_count_interval_log_saving_of_psi LeanLab.PNTPort.psi_explicit_strong`. -/
theorem prime_count_interval_log_saving_of_psi
    (hψ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) :=
  prime_count_interval_log_saving_of_theta (theta_log_power_saving_of_psi hψ)

/-- PROVED outright, no open goal and no hypothesis: the statement of
`prime_count_interval_log_saving`, the MEDIUM leaf of
SPLIT_upper_self_scaled_deleted_prime_cofactor, verbatim. P0069 page 53, "from the prime number
theorem". From the lab's ported strong PNT `LeanLab.PNTPort.psi_explicit_strong`. -/
theorem prime_count_interval_log_saving_proved :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) :=
  prime_count_interval_log_saving_of_theta theta_log_power_saving

end LeanLab.BHP1997.Upper312Route
