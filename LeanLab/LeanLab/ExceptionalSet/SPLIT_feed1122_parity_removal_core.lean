import LeanLab.ExceptionalSet.Decomp553a
import LeanLab.ExceptionalSet.FourierCutoff553

/-!
Shared core of the three Feed 1122 parity removal leaves
`Decomp553b.feed1122_high_j0_parity_removal`,
`Decomp553d.feed1122_high_j1_parity_removal` and
`Decomp553c.leaf_low_j1_parity_shift`.

Source: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), paper P0082, section 7 on page 370, displays (40)
and (41), with Lemma 4 on page 359.

The proof of displays (40) and (41) has two analytic inputs, the two leaves here.

  * `leaf_parity_trapezoid_fourier` is display (40): the indicator of
    `⌊x⌋ ≡ 0 mod 2` agrees, for `x` at distance at least `A` from the integers, with
    the trapezoid function of ramp width `A`, whose Fourier coefficients in the
    frequencies `h / 2` satisfy `c_h ≪ min(1, A ^ (-1) h ^ (-2))`. Truncating at
    `|h| ≤ H` costs `≪ A ^ (-1) H ^ (-1)`, the kept coefficients have total size
    `≪ A ^ (-1 / 2)`, and everywhere the difference is at most `2` plus the tail.
  * `leaf_lemma4_unit_upper` is Lemma 4 on page 359 at `α = 1`, in the upper bound
    form the paper says suffices: the number of `N / 2 < n ≤ N` with
    `z₁ ≤ {F(n)} < z₂` is at most `(z₂ - z₁) N + C N ℰ ^ (-1)`.

Everything else is proved: the finite Fourier expansion of the restricted sum,
display (41), the count of the `n` near a jump by Lemma 4, and the bookkeeping
with `A = ℰ ^ (-1)` and truncation `H = ⌊ℰ ^ 2⌋`, giving the bound
`N ℰ ^ (-5 / 6)` for the parity restricted sum over any sub-block of
`(N / 2, N]`, for every shift `F(n) - j`, whenever all shifted plain sums at
`t + h / 2`, `|h| ≤ ℰ ^ 2`, are at most `N ℰ ^ (-2)`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Feed1122ParityCore

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC calE)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.ParityFourier553 (coefficientKernel coefficient_uniform
  coefficient_nonzero_bound coefficient_phase_summable corrected_fourier_series)
open LeanLab.ExceptionalSet.FourierCutoff553 (symmetric_annulus_formula
  symmetric_truncation_bound)
open LeanLab.ExceptionalSet.KernelTransform264 (weight weight_one weight_bounds)
open LeanLab.ExceptionalSet.ParityAudit467 (correctedParityPeriodization)

/-- Coefficient decay input: `A ^ (-(1/2))` is the reciprocal square root. -/
private lemma rpow_half_inv_sq (A : ℝ) (hA0 : 0 < A) :
    (1 / A : ℝ) = (A ^ (-(1 / 2 : ℝ))) ^ 2 := by
  rw [Real.rpow_neg hA0.le, inv_pow]
  have h2 : (A ^ ((1 : ℝ) / 2)) ^ 2 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    have : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [h2, one_div]

private lemma one_le_rpow_neg_half (A : ℝ) (hA0 : 0 < A) (hA1 : A ≤ 1) :
    (1 : ℝ) ≤ A ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hA0.le]
  rw [one_le_inv₀ (Real.rpow_pos_of_pos hA0 _)]
  calc A ^ ((1 : ℝ) / 2) ≤ (1 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hA0.le hA1 (by norm_num)
    _ = 1 := Real.one_rpow _

private lemma min_sum_bound (A : ℝ) (hA0 : 0 < A) (hA1 : A ≤ 1) (H : ℕ) :
    (∑ n ∈ Finset.Ioo 0 (H + 1), min (1 / 2 : ℝ) (1 / (A * (n : ℝ) ^ 2)))
      ≤ 4 * A ^ (-(1 / 2 : ℝ)) := by
  set s := A ^ (-(1 / 2 : ℝ)) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hA0 _
  have hs1 : 1 ≤ s := one_le_rpow_neg_half A hA0 hA1
  set N := ⌈s⌉₊ with hNdef
  have hNs : s ≤ (N : ℝ) := Nat.le_ceil s
  have hNlt : (N : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
  have hkey : ∀ n ∈ Finset.Ioo 0 (H + 1),
      min (1 / 2 : ℝ) (1 / (A * (n : ℝ) ^ 2))
        ≤ (if (n : ℝ) ≤ (N : ℝ) then (1 / 2 : ℝ) else 1 / (A * (n : ℝ) ^ 2)) := by
    intro n _
    by_cases h : (n : ℝ) ≤ (N : ℝ)
    · rw [if_pos h]; exact min_le_left _ _
    · rw [if_neg h]; exact min_le_right _ _
  refine (Finset.sum_le_sum hkey).trans ?_
  rw [Finset.sum_ite]
  have hcard : ((Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ))).card ≤ N + 1 := by
    have hsub : (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ))
        ⊆ Finset.range (N + 1) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioo] at hn
      rw [Finset.mem_range]
      have hle : (n : ℝ) ≤ (N : ℝ) := hn.2
      have hle' : n ≤ N := by exact_mod_cast hle
      omega
    calc ((Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ))).card
        ≤ (Finset.range (N + 1)).card := Finset.card_le_card hsub
      _ = N + 1 := Finset.card_range _
  have ha : (∑ n ∈ (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ)),
      (1 / 2 : ℝ)) ≤ (s + 2) / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ))).card : ℝ)
        ≤ (N : ℝ) + 1 := by
      have h1 : (((Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ))).card : ℝ)
          ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa using h1
    nlinarith
  have hb : (∑ n ∈ (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => ¬ (n : ℝ) ≤ (N : ℝ)),
      1 / (A * (n : ℝ) ^ 2)) ≤ 2 * s := by
    have hsub : (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => ¬ (n : ℝ) ≤ (N : ℝ))
        ⊆ Finset.Ioo N (H + 1) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioo] at hn
      rw [Finset.mem_Ioo]
      obtain ⟨⟨h0, hH⟩, hN⟩ := hn
      have hlt : (N : ℝ) < (n : ℝ) := lt_of_not_ge hN
      have hlt' : N < n := by exact_mod_cast hlt
      exact ⟨hlt', hH⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
    have hsplit : (∑ n ∈ Finset.Ioo N (H + 1), 1 / (A * (n : ℝ) ^ 2))
        = (1 / A) * ∑ n ∈ Finset.Ioo N (H + 1), ((n : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioo.mp hn).1
      have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
        positivity
      field_simp
    rw [hsplit]
    have hsq := sum_Ioo_inv_sq_le (α := ℝ) N (H + 1)
    have h1A : (1 / A : ℝ) = s ^ 2 := by
      rw [hsdef]; exact rpow_half_inv_sq A hA0
    have hNs' : s ≤ (N : ℝ) + 1 := by linarith
    have hstep : (2 : ℝ) / ((N : ℝ) + 1) ≤ 2 / s :=
      div_le_div_of_nonneg_left (by norm_num) hs0 hNs'
    have h2 : (1 / A) * ∑ n ∈ Finset.Ioo N (H + 1), ((n : ℝ) ^ 2)⁻¹ ≤ s ^ 2 * (2 / s) := by
      rw [h1A]
      exact mul_le_mul_of_nonneg_left (hsq.trans hstep) (sq_nonneg s)
    refine h2.trans_eq ?_
    field_simp
  have hsum : (∑ n ∈ (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ)),
      (1 / 2 : ℝ)) +
      (∑ n ∈ (Finset.Ioo 0 (H + 1)).filter (fun n : ℕ => ¬ (n : ℝ) ≤ (N : ℝ)),
        1 / (A * (n : ℝ) ^ 2)) ≤ 4 * s := by
    nlinarith
  rw [hsdef] at hsum ⊢
  exact hsum

/-- The truncated coefficient mass is `O(A^{-1/2})`. -/
private lemma coefficient_mass (A : ℝ) (hA0 : 0 < A) (hA1 : A < 1) (hA1' : A ≤ 1) (H : ℕ) :
    (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖coefficientKernel A h‖) ≤ 16 * A ^ (-(1 / 2 : ℝ)) := by
  set s := A ^ (-(1 / 2 : ℝ)) with hsdef
  have hs1 : 1 ≤ s := one_le_rpow_neg_half A hA0 hA1'
  have hpair : ∀ n ∈ Finset.Ioo 0 (H + 1),
      ‖coefficientKernel A (n : ℤ)‖ + ‖coefficientKernel A (-(n : ℤ))‖
        ≤ 2 * min (1 / 2 : ℝ) (1 / (A * (n : ℝ) ^ 2)) := by
    intro n hn
    have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioo.mp hn).1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hu1 := coefficient_uniform A ((n : ℤ) : ℝ) hA0 hA1
    have hu2 := coefficient_uniform A ((-(n : ℤ)) : ℝ) hA0 hA1
    have hb1 : ‖coefficientKernel A ((n : ℤ) : ℝ)‖ ≤ 1 / (A * (n : ℝ) ^ 2) := by
      have := coefficient_nonzero_bound A (n : ℝ) hA0 hA1 (ne_of_gt hnR)
      simpa using this
    have hb2 : ‖coefficientKernel A ((-(n : ℤ)) : ℝ)‖ ≤ 1 / (A * (n : ℝ) ^ 2) := by
      have := coefficient_nonzero_bound A (-(n : ℝ)) hA0 hA1 (by simp [ne_of_gt hnR])
      simpa [neg_sq] using this
    have e1 := le_min hu1 hb1
    have e2 := le_min hu2 hb2
    linarith
  have hann := symmetric_annulus_formula (fun h : ℤ => ‖coefficientKernel A h‖) (0 : ℕ) H
    (Nat.zero_le H)
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] at hann
  have hIoc : Finset.Ioc (0 : ℕ) H = Finset.Ioo 0 (H + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ioo]
    omega
  rw [hIoc] at hann
  have h0 : ‖coefficientKernel A ((0 : ℕ) : ℤ)‖ ≤ 1 / 2 := by
    simpa using coefficient_uniform A ((0 : ℕ) : ℤ) hA0 hA1
  have hmain : (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖coefficientKernel A h‖) - ‖coefficientKernel A 0‖
      = ∑ n ∈ Finset.Ioo 0 (H + 1),
          (‖coefficientKernel A (n : ℤ)‖ + ‖coefficientKernel A (-(n : ℤ))‖) := by
    have h := hann
    simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero] at h ⊢
    linarith
  have hsum := Finset.sum_le_sum hpair
  have hmul : (∑ n ∈ Finset.Ioo 0 (H + 1),
      2 * min (1 / 2 : ℝ) (1 / (A * (n : ℝ) ^ 2)))
      = 2 * ∑ n ∈ Finset.Ioo 0 (H + 1), min (1 / 2 : ℝ) (1 / (A * (n : ℝ) ^ 2)) :=
    (Finset.mul_sum ..).symm
  have hmin := min_sum_bound A hA0 hA1' H
  rw [hsdef]
  linarith [hmain, hsum, hmin, h0, hmul]

/-- Pointwise smoothing error of the corrected parity periodization. -/
private lemma parity_point_error (A x : ℝ) (hA0 : 0 < A) (hA1 : A < 1) :
    ‖((if Even ⌊x⌋ then (1 : ℂ) else 0) - (correctedParityPeriodization A (x / 2) : ℂ))‖
      ≤ (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then 1 else 0) := by
  have hc := LeanLab.ExceptionalSet.ParitySmoothing553.corrected_at_half_argument A x hA0 hA1
  by_cases he : Even ⌊x⌋
  · have hCPP : correctedParityPeriodization A (x / 2) = weight A (2 * Int.fract x - 1) := by
      rw [hc, if_pos he]
    have hind : (if Even ⌊x⌋ then (1 : ℂ) else 0) = 1 := by rw [if_pos he]
    rw [hCPP, hind]
    by_cases hb : Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x
    · have hif : (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then
          (1 : ℝ) else 0) = 1 := by
        rw [if_pos (show Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x)
          from ⟨he, hb⟩)]
      rw [hif]
      have hw := weight_bounds (Δ := A) hA0 hA1 (2 * Int.fract x - 1)
      have heq : ((1 : ℂ) - ((weight A (2 * Int.fract x - 1) : ℝ) : ℂ))
          = (((1 - weight A (2 * Int.fract x - 1) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hw.1, hw.2]
    · have hif : (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then
          (1 : ℝ) else 0) = 0 := by
        rw [if_neg (show ¬(Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x))
          from fun h => hb h.2)]
      rw [hif]
      have hl : A / 2 ≤ Int.fract x := le_of_not_gt (fun h => hb (Or.inl h))
      have hr : Int.fract x ≤ 1 - A / 2 := le_of_not_gt (fun h => hb (Or.inr h))
      have hp : |2 * Int.fract x - 1| ≤ 1 - A := abs_le.mpr ⟨by linarith, by linarith⟩
      have hw1 : weight A (2 * Int.fract x - 1) = 1 := weight_one hA0 hA1 hp
      rw [hw1]
      simp
  · have hCPP : correctedParityPeriodization A (x / 2) = 0 := by rw [hc, if_neg he]
    have hind : (if Even ⌊x⌋ then (1 : ℂ) else 0) = 0 := by rw [if_neg he]
    have hif : (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then
        (1 : ℝ) else 0) = 0 := by
      rw [if_neg (show ¬(Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x))
        from fun h => he h.1)]
    rw [hCPP, hind, hif]
    simp

/-- The tail of the trapezoid Fourier series beyond `|h| ≤ H`. -/
private lemma parity_series_tail (A x : ℝ) (hA0 : 0 < A) (hA1 : A < 1) (H : ℕ) :
    ‖(correctedParityPeriodization A (x / 2) : ℂ) -
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) * (x / 2))‖
      ≤ 4 / (A * (H + 1)) := by
  rw [← corrected_fourier_series A (x / 2) hA0 hA1]
  have h := symmetric_truncation_bound (fun h : ℤ => coefficientKernel A h * eC ((h : ℝ) * (x / 2)))
    (coefficient_phase_summable A (x / 2) hA0 hA1) H 1 A (by norm_num) hA0
    (fun h hh => by
      rw [norm_mul, U1539.norm_eC, mul_one]
      exact coefficient_nonzero_bound A (h : ℝ) hA0 hA1 (by exact_mod_cast hh))
  simpa using h

/-- LEAF: P0082 section 7 page 370, display (40): the trapezoid function. For
`0 < A ≤ 1 / 4` the periodic function equal to one on `[k + A, k + 1 - A]` for
`k` even, zero on it for `k` odd, and linear on the ramps of width `2 A` around
the integers, has Fourier coefficients `c_h` in the frequencies `h / 2` with
`|c_h| ≪ min(1, A ^ (-1) h ^ (-2))`, by Poisson summation. Hence after truncation
at `|h| ≤ H` the kept coefficients have total size `≪ A ^ (-1 / 2)`, the tail is
`≪ A ^ (-1) H ^ (-1)`, the trapezoid equals the indicator of `⌊x⌋` even off the
ramps, and it lies in `[0, 1]` everywhere. Class MEDIUM, a self contained
Fourier computation on the circle with no arithmetic input. -/
theorem leaf_parity_trapezoid_fourier :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → A ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      ∃ c : ℤ → ℂ, (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖) ≤ C * A ^ (-(1 / 2 : ℝ)) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖ ≤
            (if A ≤ Int.fract x ∧ Int.fract x ≤ 1 - A then C / (A * H)
              else 2 + C / (A * H)) := by
  refine ⟨16, by norm_num, fun A hA0 hA4 H hH =>
    ⟨fun h : ℤ => coefficientKernel A (h : ℝ), ?_, ?_⟩⟩
  · have hA1 : A < 1 := by linarith
    exact coefficient_mass A hA0 hA1 (by linarith) H
  · intro x
    have hA1 : A < 1 := by linarith
    have hH1 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hAh : (0 : ℝ) < A * ((H : ℝ) + 1) := mul_pos hA0 (by linarith)
    have hAH : (0 : ℝ) < A * (H : ℝ) := mul_pos hA0 hH1
    have hcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
    have htail4 : 4 / (A * (H + 1)) ≤ 16 / (A * (H : ℝ)) := by
      rw [div_le_div_iff₀ hAh hAH]
      nlinarith [mul_pos hA0 hA0, hH1]
    have hsum_eq : (∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) / 2 * x))
        = ∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) * (x / 2)) := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      congr 1
      ring
    rw [hsum_eq]
    have h1 := parity_point_error A x hA0 hA1
    have h2 := parity_series_tail A x hA0 hA1 H
    have htri : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
        ∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) * (x / 2))‖
        ≤ (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then 1 else 0)
          + 4 / (A * (H + 1)) := by
      have hsplit' : ((if Even ⌊x⌋ then (1 : ℂ) else 0) -
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) * (x / 2)))
          = ((if Even ⌊x⌋ then (1 : ℂ) else 0) - (correctedParityPeriodization A (x / 2) : ℂ))
            + ((correctedParityPeriodization A (x / 2) : ℂ) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, coefficientKernel A h * eC ((h : ℝ) * (x / 2))) := by
        ring
      rw [hsplit']
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    by_cases hc : A ≤ Int.fract x ∧ Int.fract x ≤ 1 - A
    · rw [if_pos hc]
      have hnb : ¬ (Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x)) := by
        rintro ⟨-, hx | hx⟩
        · linarith [hc.1]
        · linarith [hc.2]
      rw [if_neg hnb] at htri
      linarith
    · rw [if_neg hc]
      have hle1 : (if Even ⌊x⌋ ∧ (Int.fract x < A / 2 ∨ 1 - A / 2 < Int.fract x) then
          (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      linarith

section

open LeanLab.ExceptionalSet.U1539 (Lemma4)

/-- Proved, CONDITIONAL ON the hypothesis `U1539.Lemma4`, P0082 Lemma 4 page 359 at `α = 1`.
The upper half of the two sided count, with `N / 2` relaxed to `N` and `κ̃` to `k < κ̃`. -/
theorem leaf_lemma4_unit_upper_of_Lemma4 (hL : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  obtain ⟨κ, B, hκ, hB⟩ := hL γ h1 h2
  refine ⟨κ, hκ, fun k hk hkK => ⟨max B 0, le_max_right _ _, 2,
    fun N hN z₁ z₂ hz1 hz12 hz2 => ?_⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hEinv : 0 ≤ (calE γ k N)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  have hexp : Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤ (calE γ k N)⁻¹ := by
    unfold U1539.calE
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hC : 0 ≤ max B 0 := le_max_right _ _
  rcases eq_or_lt_of_le hz12 with heq | hlt
  · subst heq
    have hempty : (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₁) = ∅ :=
      Finset.filter_false_of_mem (fun n _ hn => lt_irrefl _ (lt_of_le_of_lt hn.1 hn.2))
    rw [hempty, Finset.card_empty, Nat.cast_zero, sub_self, zero_mul, zero_add]
    positivity
  · have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hF1 : 1 < F γ N := by
      unfold BrudernPerelli1998.F
      exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlog γ)
    have hF : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ)| := by
      rw [abs_one]; exact Real.rpow_lt_one_of_one_lt_of_neg hF1 (by norm_num)
    have hb := hB N hN1 1 hF (le_of_eq abs_one) z₂ z₁ hz1 hlt hz2
    simp only [one_mul] at hb
    have hup := (abs_le.mp hb).2
    have h3 : B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤
        max B 0 * N * (calE γ k N)⁻¹ := by
      have hBm : B * N ≤ max B 0 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN0
      have hpos : 0 ≤ Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := (Real.exp_pos _).le
      calc B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))
          ≤ max B 0 * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) :=
            mul_le_mul_of_nonneg_right hBm hpos
        _ ≤ max B 0 * N * (calE γ k N)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hC hN0)
    have h4 : (z₂ - z₁) * N / 2 ≤ (z₂ - z₁) * N := by
      have : 0 ≤ (z₂ - z₁) * N := mul_nonneg (by linarith) hN0
      linarith
    linarith

end

/-- LEAF: P0082 Lemma 4 on page 359 at `α = 1`, in the upper bound form that the
paper notes suffices, with `[BP]` for a simple proof from Theorem 2: there is
`K > 0` such that for `0 < k < K`, uniformly in `0 ≤ z₁ ≤ z₂ ≤ 1`, the number of
`N / 2 < n ≤ N` with `z₁ ≤ {F(n)} < z₂` is at most
`(z₂ - z₁) N + O(N exp(-k (log N) ^ (3 - 2 γ)))`. Class HARD, a cited
consequence of Theorem 2 by Vinogradov's argument. -/
theorem leaf_lemma4_unit_upper (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  exact leaf_lemma4_unit_upper_of_Lemma4 U1539.lemma4 γ h1 h2

theorem eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold U1539.eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold U1539.eC
  rw [Complex.norm_exp]
  simp

/-- Proved helper: a shift `F(n) - j` multiplies every term of a phase sum by the
same unimodular factor, so the norm does not change. -/
theorem shift_sum_norm (B : Finset ℕ) (v : ℕ → ℝ) (s : ℝ) (j : ℤ) :
    ‖∑ n ∈ B, eC (s * (v n - j))‖ = ‖∑ n ∈ B, eC (s * v n)‖ := by
  have : ∑ n ∈ B, eC (s * (v n - j)) = (∑ n ∈ B, eC (s * v n)) * eC (-(s * j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← eC_add]; congr 1; ring
  rw [this, norm_mul, eC_norm, mul_one]

/-- Proved, P0082 page 370 display (41): the finite Fourier expansion of the
parity restricted sum, with the triangle inequality. -/
theorem parity_removal_generic (B : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (g : ℕ → Prop) [DecidablePred g] (f : ℕ → ℝ) (t : ℝ) (I : Finset ℤ) (c : ℤ → ℂ)
    (η Kb V S : ℝ) (hV : 0 ≤ V)
    (hind : ∀ n ∈ B, ‖(if p n then (1 : ℂ) else 0) -
        ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)‖ ≤ if g n then η else Kb)
    (hS : (∑ h ∈ I, ‖c h‖) ≤ S)
    (hsum : ∀ h ∈ I, ‖∑ n ∈ B, eC ((t + (h : ℝ) / 2) * f n)‖ ≤ V) :
    ‖∑ n ∈ B.filter p, eC (t * f n)‖ ≤
      S * V + η * ((B.filter g).card : ℝ) + Kb * ((B.filter (fun n : ℕ => ¬ g n)).card : ℝ) := by
  have hsplit : ∑ n ∈ B.filter p, eC (t * f n) =
      ∑ h ∈ I, c h * ∑ n ∈ B, eC ((t + (h : ℝ) / 2) * f n) +
      ∑ n ∈ B, ((if p n then (1 : ℂ) else 0) - ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)) *
        eC (t * f n) := by
    rw [Finset.sum_filter]
    have h1 : ∀ n ∈ B, (if p n then eC (t * f n) else 0) =
        (∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)) * eC (t * f n) +
        ((if p n then (1 : ℂ) else 0) - ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)) *
          eC (t * f n) := by
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [show (t + (h : ℝ) / 2) * f n = (h : ℝ) / 2 * f n + t * f n by ring, eC_add]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖∑ h ∈ I, c h * ∑ n ∈ B, eC ((t + (h : ℝ) / 2) * f n)‖ ≤ S * V := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ I, ‖c h * ∑ n ∈ B, eC ((t + (h : ℝ) / 2) * f n)‖
        ≤ ∑ h ∈ I, ‖c h‖ * V := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hsum h hh) (norm_nonneg _)
      _ = (∑ h ∈ I, ‖c h‖) * V := by rw [Finset.sum_mul]
      _ ≤ S * V := mul_le_mul_of_nonneg_right hS hV
  have hB : ‖∑ n ∈ B, ((if p n then (1 : ℂ) else 0) -
      ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)) * eC (t * f n)‖ ≤
      η * ((B.filter g).card : ℝ) + Kb * ((B.filter (fun n : ℕ => ¬ g n)).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ B, ‖((if p n then (1 : ℂ) else 0) -
          ∑ h ∈ I, c h * eC ((h : ℝ) / 2 * f n)) * eC (t * f n)‖
        ≤ ∑ n ∈ B, (if g n then η else Kb) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [norm_mul, eC_norm, mul_one]
          exact hind n hn
      _ = η * ((B.filter g).card : ℝ) + Kb * ((B.filter (fun n : ℕ => ¬ g n)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
  linarith

/-- Proved, P0082 page 370 after display (41): the parity restricted sum over any
sub-block `B` of `(N / 2, N]`, for the shift `F(n) - j`, is at most `N ℰ ^ (-5 / 6)`
once all plain sums at `t + h / 2`, `|h| ≤ ℰ ^ 2`, are at most `N ℰ ^ (-2)`.
Uses `A = ℰ ^ (-1)` and `H = ⌊ℰ ^ 2⌋`. CONDITIONAL ON the two leaves above. -/
theorem parity_core (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Finset.Ioc (N / 2) N →
        ∀ (j : ℤ) (t : ℝ),
          (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) →
            ‖∑ n ∈ B, eC ((t + (h : ℝ) / 2) * (F γ n - j))‖ ≤
              (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖∑ n ∈ B.filter (fun n : ℕ => Even ⌊F γ n - j⌋), eC (t * (F γ n - j))‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨C1, hC1, HL1⟩ := leaf_parity_trapezoid_fourier
  obtain ⟨K, hK, HL2⟩ := leaf_lemma4_unit_upper γ h1 h2
  refine ⟨K / 2, by linarith, fun κ hκ hκs => ?_⟩
  obtain ⟨C2, hC2, N₂, HL2⟩ := HL2 κ hκ (by linarith)
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by linarith : 0 < 3 - 2 * γ)).comp hlog).const_mul_atTop hκ)
  set M : ℝ := 3 * C1 + (2 + C1) * (2 * (1 + C2)) with hM
  obtain ⟨N₁, HN₁⟩ := Filter.eventually_atTop.mp
    ((hE.eventually_ge_atTop 4).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hE).eventually_ge_atTop M))
  refine ⟨max N₁ N₂, fun N hN B hB j t hhyp => ?_⟩
  obtain ⟨hE4, hEM⟩ := HN₁ N ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  change M ≤ calE γ κ N ^ (1 / 6 : ℝ) at hEM
  set E := calE γ κ N with hEdef
  have hE0 : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  set A : ℝ := E⁻¹ with hAdef
  have hA0 : 0 < A := inv_pos.mpr hE0
  have hA4 : A ≤ 1 / 4 := by
    rw [hAdef]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hE2 : E ^ (2 : ℝ) = E ^ 2 := by norm_cast
  set H : ℕ := ⌊E ^ (2 : ℝ)⌋₊ with hHdef
  have hHle : (H : ℝ) ≤ E ^ 2 := by
    rw [← hE2]; exact Nat.floor_le (by positivity)
  have hHlt : E ^ 2 < (H : ℝ) + 1 := by
    rw [← hE2]; exact Nat.lt_floor_add_one _
  have hE16 : 16 ≤ E ^ 2 := by nlinarith
  have hHge : E ^ 2 / 2 ≤ (H : ℝ) := by linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  obtain ⟨c, hcS, hcx⟩ := HL1 A hA0 hA4 H hH1
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hV : 0 ≤ (N : ℝ) * E ^ (-2 : ℝ) := mul_nonneg hNR (by positivity)
  have key := parity_removal_generic B (fun n : ℕ => Even ⌊F γ n - j⌋)
    (fun n : ℕ => A ≤ Int.fract (F γ n - j) ∧ Int.fract (F γ n - j) ≤ 1 - A)
    (fun n : ℕ => F γ n - j) t (Finset.Icc (-(H : ℤ)) H) c (C1 / (A * H)) (2 + C1 / (A * H))
    ((N : ℝ) * E ^ (-2 : ℝ)) (C1 * A ^ (-(1 / 2 : ℝ))) hV
    (fun n _ => hcx (F γ n - j)) hcS (fun h hh => by
      apply hhyp h
      have hh' := Finset.mem_Icc.mp hh
      have : |h| ≤ (H : ℤ) := abs_le.mpr ⟨hh'.1, hh'.2⟩
      have : (|h| : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
      rw [hE2]; linarith)
  -- card bounds
  have hcardB : ((B.filter (fun n : ℕ => A ≤ Int.fract (F γ n - j) ∧
      Int.fract (F γ n - j) ≤ 1 - A)).card : ℝ) ≤ N := by
    have h1 := Finset.card_le_card ((Finset.filter_subset (fun n : ℕ => A ≤ Int.fract (F γ n - j) ∧
      Int.fract (F γ n - j) ≤ 1 - A) B).trans hB)
    have h2 : (Finset.Ioc (N / 2) N).card ≤ N := by rw [Nat.card_Ioc]; omega
    exact_mod_cast h1.trans h2
  have hbad : ((B.filter (fun n : ℕ => ¬ (A ≤ Int.fract (F γ n - j) ∧
      Int.fract (F γ n - j) ≤ 1 - A))).card : ℝ) ≤ 2 * (1 + C2) * N * E⁻¹ := by
    have hsub : B.filter (fun n : ℕ => ¬ (A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A)) ⊆
        (Finset.Ioc (N / 2) N).filter
          (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < A) ∪
        (Finset.Ioc (N / 2) N).filter
          (fun n : ℕ => 1 - A ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnB, hng⟩ := hn
      have hfr : Int.fract (F γ n - j) = Int.fract (F γ n) := Int.fract_sub_intCast _ _
      rw [hfr] at hng
      have h0 := Int.fract_nonneg (F γ n)
      have h1' := Int.fract_lt_one (F γ n)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlo : Int.fract (F γ n) < A
      · exact Or.inl ⟨hB hnB, h0, hlo⟩
      · right
        refine ⟨hB hnB, ?_, h1'⟩
        by_contra hc
        exact hng ⟨not_lt.mp hlo, (not_le.mp hc).le⟩
    have hc1 := HL2 N hN2 0 A le_rfl hA0.le (by linarith)
    have hc2 := HL2 N hN2 (1 - A) 1 (by linarith) (by linarith) le_rfl
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hu' : ((B.filter (fun n : ℕ => ¬ (A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A))).card : ℝ) ≤
        (((Finset.Ioc (N / 2) N).filter
          (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < A)).card : ℝ) +
        (((Finset.Ioc (N / 2) N).filter
          (fun n : ℕ => 1 - A ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1)).card : ℝ) := by
      exact_mod_cast hu
    have : (A - 0) * N + C2 * N * E⁻¹ + ((1 - (1 - A)) * N + C2 * N * E⁻¹) =
        2 * (1 + C2) * N * E⁻¹ := by rw [hAdef]; ring
    linarith
  -- the numeric parameters
  have hS : C1 * A ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * E ^ (-2 : ℝ)) ≤ C1 * N * E⁻¹ := by
    have hAp : A ^ (-(1 / 2 : ℝ)) = E ^ (1 / 2 : ℝ) := by
      rw [hAdef, Real.inv_rpow hE0.le, ← Real.rpow_neg hE0.le]; norm_num
    rw [hAp]
    have hp : E ^ (1 / 2 : ℝ) * E ^ (-2 : ℝ) ≤ E⁻¹ := by
      rw [← Real.rpow_add hE0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg hC1.le hNR)
    calc C1 * E ^ (1 / 2 : ℝ) * ((N : ℝ) * E ^ (-2 : ℝ))
        = C1 * N * (E ^ (1 / 2 : ℝ) * E ^ (-2 : ℝ)) := by ring
      _ ≤ C1 * N * E⁻¹ := this
  have hη : C1 / (A * H) ≤ 2 * C1 * E⁻¹ := by
    have hAH : E / 2 ≤ A * H := by
      rw [hAdef, le_inv_mul_iff₀ hE0]
      nlinarith
    calc C1 / (A * H) ≤ C1 / (E / 2) :=
          div_le_div_of_nonneg_left hC1.le (by linarith) hAH
      _ = 2 * C1 * E⁻¹ := by field_simp
  have hη1 : C1 / (A * H) ≤ C1 := by
    have : 2 * C1 * E⁻¹ ≤ C1 := by
      have hEi : E⁻¹ ≤ 1 / 4 := by rw [← hAdef]; exact hA4
      nlinarith
    linarith
  have hEi0 : 0 ≤ E⁻¹ := by positivity
  have hfin : C1 * A ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * E ^ (-2 : ℝ)) +
      C1 / (A * H) * ((B.filter (fun n : ℕ => A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A)).card : ℝ) +
      (2 + C1 / (A * H)) * ((B.filter (fun n : ℕ => ¬ (A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A))).card : ℝ) ≤ M * N * E⁻¹ := by
    have hηn : 0 ≤ C1 / (A * H) := by positivity
    have t2 : C1 / (A * H) * ((B.filter (fun n : ℕ => A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A)).card : ℝ) ≤ 2 * C1 * E⁻¹ * N :=
      mul_le_mul hη hcardB (Nat.cast_nonneg _) (by positivity)
    have t3 : (2 + C1 / (A * H)) * ((B.filter (fun n : ℕ => ¬ (A ≤ Int.fract (F γ n - j) ∧
        Int.fract (F γ n - j) ≤ 1 - A))).card : ℝ) ≤ (2 + C1) * (2 * (1 + C2) * N * E⁻¹) :=
      mul_le_mul (by linarith) hbad (Nat.cast_nonneg _) (by linarith)
    have : M * N * E⁻¹ = C1 * N * E⁻¹ + 2 * C1 * E⁻¹ * N +
        (2 + C1) * (2 * (1 + C2) * N * E⁻¹) := by rw [hM]; ring
    linarith
  have hlast : M * N * E⁻¹ ≤ (N : ℝ) * E ^ (-(5 / 6 : ℝ)) := by
    have he : E ^ (-(5 / 6 : ℝ)) = E ^ (1 / 6 : ℝ) * E⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hE0]; norm_num
    rw [he]
    have := mul_le_mul_of_nonneg_right hEM (mul_nonneg hNR hEi0)
    linarith [this]
  linarith

end LeanLab.ExceptionalSet.Feed1122ParityCore
