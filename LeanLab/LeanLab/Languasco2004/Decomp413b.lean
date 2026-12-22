/-
Perelli and Pintz 1993, pages 45 and 46, displays 7 to 13.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
The cited detailed major arc argument is PP1992 pages 359 to 362.
Source http://www.numdam.org/item/CM_1992__82_3_355_0/.
AI wrote the Lean code. Goldbach is open.
The two analytic inputs stay OPEN. The rational partition is proved.
Existing declarations stay sealed.
-/
import LeanLab.Languasco2004.RationalPartition413
import LeanLab.Languasco2004.Decomp413b_remainder_bound_Leaves

namespace LeanLab.Languasco2004.Decomp413b
open Finset Real MeasureTheory Decomp279b
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. Page 45 display 7: disjoint rational arcs and translation of
Lebesgue integrals identify the geometric partition. No singular main term
or norm estimate occurs in this statement. -/
theorem major_partition :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ,
      majorCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m =
        principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m +
        remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m :=
  RationalPartition413.major_partition_from_geometry

private lemma phase_add6357 (x y : ℝ) : phase x * phase y = phase (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma phase_norm6357 (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
private lemma phase_nat_mul6357 (k : ℕ) (t : ℝ) :
    phase ((k : ℝ) * t) = phase t ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
private lemma phase_int_mul6357 (k : ℤ) (t : ℝ) :
    phase ((k : ℝ) * t) = phase t ^ k := by
  unfold phase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * t : ℝ) : ℂ)
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul]
private lemma phase_int6357 (k : ℤ) : phase (k : ℝ) = 1 := by
  have h := phase_int_mul6357 k 1
  rw [mul_one] at h
  rw [h]
  unfold phase
  simp
private lemma norm_phase_sub_one6357 (t : ℝ) :
    ‖phase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have heq : phase t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
private lemma sin_pi_mul_ne_zero6357 {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have ht_eq : t = (n : ℝ) := by
    have hcomm : (n : ℝ) * Real.pi = t * Real.pi := by rw [hn, mul_comm]
    exact (mul_right_cancel₀ Real.pi_ne_zero hcomm).symm
  have hle : |(n : ℝ)| ≤ 1 / 2 := by simpa [ht_eq] using ht
  have hn0 : n = 0 := by
    have hlt : |(n : ℝ)| < 1 := lt_of_le_of_lt hle (by norm_num)
    have hltZ : |n| < 1 := by exact_mod_cast hlt
    have habs := abs_lt.mp hltZ
    omega
  subst hn0
  simp at ht_eq
  exact ht0 ht_eq
private lemma phase_ne_one6357 {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    phase t ≠ 1 := by
  intro h
  have hnorm : ‖phase t - 1‖ = 0 := by rw [h, sub_self, norm_zero]
  rw [norm_phase_sub_one6357] at hnorm
  have hs : Real.sin (Real.pi * t) = 0 := by
    have hz : |Real.sin (Real.pi * t)| = 0 := by nlinarith [abs_nonneg (Real.sin (Real.pi * t))]
    exact abs_eq_zero.mp hz
  exact sin_pi_mul_ne_zero6357 ht ht0 hs
private lemma geom_Icc_norm_le6357 {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (M : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 M, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hshift : ∑ k ∈ Finset.range M, z ^ (1 + k) = z * ∑ k ∈ Finset.range M, z ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add, pow_one]
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, hshift, geom_sum_eq hne,
    norm_mul, norm_div, hz, one_mul]
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow]; norm_num
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
private lemma model_Ioc_norm_le6357 (a b : ℕ) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖∑ h ∈ Finset.Ioc a b, phase ((h : ℝ) * t)‖ ≤
      1 / |Real.sin (Real.pi * t)| := by
  have hne : phase t ≠ 1 := phase_ne_one6357 ht ht0
  have hden : 0 < ‖phase t - 1‖ := by
    rw [norm_phase_sub_one6357]
    have := abs_pos.mpr (sin_pi_mul_ne_zero6357 ht ht0)
    positivity
  by_cases hab : a < b
  · have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext h
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    have hsum : ∑ h ∈ Finset.Ioc a b, phase ((h : ℝ) * t) =
        phase (((a + 1 : ℕ) : ℝ) * t) *
          ∑ k ∈ Finset.range (b - a), phase t ^ k := by
      rw [hIoc, Finset.sum_Ico_eq_sum_range]
      have hlen : b + 1 - (a + 1) = b - a := by omega
      rw [hlen, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show ((a + 1 + k : ℕ) : ℝ) * t = (((a + 1 : ℕ) : ℝ) + (k : ℝ)) * t by
        push_cast; ring]
      rw [show (((a + 1 : ℕ) : ℝ) + (k : ℝ)) * t =
          ((a + 1 : ℕ) : ℝ) * t + (k : ℝ) * t by ring]
      rw [← phase_nat_mul6357 k t, ← phase_add6357]
    have hgeom : ‖∑ k ∈ Finset.range (b - a), phase t ^ k‖ ≤ 2 / ‖phase t - 1‖ := by
      have hne' : phase t - 1 ≠ 0 := sub_ne_zero.mpr hne
      calc ‖∑ k ∈ Finset.range (b - a), phase t ^ k‖
          = ‖(phase t ^ (b - a) - 1) / (phase t - 1)‖ := by rw [geom_sum_eq hne]
        _ ≤ 2 / ‖phase t - 1‖ := by
            rw [norm_div]
            apply div_le_div_of_nonneg_right _ (norm_nonneg _)
            calc ‖phase t ^ (b - a) - 1‖ ≤ ‖phase t ^ (b - a)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_pow, phase_norm6357, one_pow]; norm_num
    calc ‖∑ h ∈ Finset.Ioc a b, phase ((h : ℝ) * t)‖
        = ‖phase (((a + 1 : ℕ) : ℝ) * t)‖ *
            ‖∑ k ∈ Finset.range (b - a), phase t ^ k‖ := by
          rw [hsum, norm_mul]
      _ ≤ 1 * (2 / ‖phase t - 1‖) := by
          apply mul_le_mul (by rw [phase_norm6357]) hgeom (norm_nonneg _) (by norm_num)
      _ = 2 / ‖phase t - 1‖ := one_mul _
      _ = 1 / |Real.sin (Real.pi * t)| := by
          rw [norm_phase_sub_one6357]
          have hsin : 0 < |Real.sin (Real.pi * t)| :=
            abs_pos.mpr (sin_pi_mul_ne_zero6357 ht ht0)
          field_simp
  · have hempty : Finset.Ioc a b = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro h hh
      rw [Finset.mem_Ioc] at hh
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    have := abs_pos.mpr (sin_pi_mul_ne_zero6357 ht ht0)
    positivity
private lemma secondModel_norm_le6357 (Y : ℝ) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖secondModel Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  have hne : phase t ≠ 1 := phase_ne_one6357 ht ht0
  have hsum : secondModel Y t =
      ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, phase t ^ k := by
    unfold secondModel
    exact Finset.sum_congr rfl (fun k _ => phase_nat_mul6357 k t)
  rw [hsum]
  refine (geom_Icc_norm_le6357 (phase_norm6357 t) hne ⌊Y⌋₊).trans ?_
  rw [norm_phase_sub_one6357]
  have hsin : 0 < |Real.sin (Real.pi * t)| := abs_pos.mpr (sin_pi_mul_ne_zero6357 ht ht0)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  ring_nf
  linarith
private lemma firstModel_norm_le6357 (N Y : ℝ) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖firstModel N Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  unfold firstModel
  exact model_Ioc_norm_le6357 ⌊N - Y⌋₊ ⌊N⌋₊ ht ht0
private lemma integral_phase_int_period6357 (n : ℤ) (a : ℝ) :
    (∫ x in a..(1 + a), phase ((n : ℝ) * x)) =
      if n = 0 then (1 : ℂ) else 0 := by
  have heq : ∀ x : ℝ, phase ((n : ℝ) * x) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (x : ℂ)) := by
    intro x
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [heq]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hreal : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hn)
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) =
          ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hreal) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    rw [div_eq_zero_iff]
    left
    rw [sub_eq_zero]
    have h1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * ((1 + a : ℝ) : ℂ))
        = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (a : ℂ)
            + (n : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma model_integrand_eq_sum6357 (N Y : ℝ) (m : ℕ) (t : ℝ) :
    firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t) =
      ∑ h ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        phase (((((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) : ℝ) * t) := by
  unfold firstModel secondModel
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have harg : ((h : ℝ) * t + (k : ℝ) * t) + (-(m : ℝ) * t) =
      ((((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) : ℝ) * t := by
    push_cast
    ring
  calc phase ((h : ℝ) * t) * phase ((k : ℝ) * t) * phase (-(m : ℝ) * t)
      = (phase ((h : ℝ) * t) * phase ((k : ℝ) * t)) * phase (-(m : ℝ) * t) := by ring
    _ = phase (((h : ℝ) * t) + (k : ℝ) * t) * phase (-(m : ℝ) * t) := by
        rw [phase_add6357]
    _ = phase ((((h : ℝ) * t) + (k : ℝ) * t) + (-(m : ℝ) * t)) := by
        rw [phase_add6357]
    _ = phase (((((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) : ℝ) * t) := by rw [harg]
private lemma pairs_eq6357 (N Y : ℝ) (m : ℕ) (hY0 : 0 ≤ Y) (hNY : 0 ≤ N - Y) :
    pairs N Y m =
      (Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊).filter (fun h => 1 ≤ m - h ∧ m - h ≤ ⌊Y⌋₊) := by
  unfold pairs
  ext h
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hm⟩, h1, h2, h3⟩
    have hh : h ≠ 0 := by omega
    have hk : m - h ≠ 0 := by omega
    refine ⟨⟨(Nat.floor_lt' hh).mpr h1, (Nat.le_floor_iff' hh).mpr h2⟩, ?_, ?_⟩
    · omega
    · exact (Nat.le_floor_iff' hk).mpr h3
  · rintro ⟨⟨hfloor, hNfloor⟩, h1, hYfloor⟩
    have hh : h ≠ 0 := by
      have : 0 ≤ ⌊N - Y⌋₊ := Nat.zero_le _
      omega
    have hk : m - h ≠ 0 := by omega
    refine ⟨⟨by omega, by omega⟩, (Nat.floor_lt' hh).mp hfloor,
      (Nat.le_floor_iff' hh).mp hNfloor, ?_⟩
    exact (Nat.le_floor_iff' hk).mp hYfloor
private lemma double_sum_indicator_eq_unweighted6357 (N Y : ℝ) (m : ℕ)
    (hY0 : 0 ≤ Y) (hNY : 0 ≤ N - Y) :
    (∑ h ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊,
      ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if (h : ℤ) + (k : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)) =
      (unweightedCount N Y m : ℂ) := by
  have hinner : ∀ h : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if (h : ℤ) + (k : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)) =
      (if 1 ≤ m - h ∧ m - h ≤ ⌊Y⌋₊ then (1 : ℂ) else 0) := by
    intro h
    have hcongr : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if (h : ℤ) + (k : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) =
        (if k = m - h then (1 : ℂ) else 0) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hiff : ((h : ℤ) + (k : ℤ) - (m : ℤ) = 0) ↔ k = m - h := by
        omega
      by_cases hh : k = m - h
      · rw [if_pos (hiff.mpr hh), if_pos hh]
      · rw [if_neg (fun h' => hh (hiff.mp h')), if_neg hh]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
  calc (∑ h ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊,
        ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if (h : ℤ) + (k : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0))
      = ∑ h ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊,
          (if 1 ≤ m - h ∧ m - h ≤ ⌊Y⌋₊ then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro h _
        exact hinner h
    _ = ∑ h ∈ (Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊).filter
          (fun h => 1 ≤ m - h ∧ m - h ≤ ⌊Y⌋₊), (1 : ℂ) := by
        rw [Finset.sum_filter]
    _ = (((Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊).filter
          (fun h => 1 ≤ m - h ∧ m - h ≤ ⌊Y⌋₊)).card : ℂ) := by simp
    _ = (unweightedCount N Y m : ℂ) := by
        rw [unweightedCount, ← pairs_eq6357 N Y m hY0 hNY]
        norm_num
private lemma integral_model_period6357 (N Y : ℝ) (m : ℕ) (δ : ℝ)
    (hY0 : 0 ≤ Y) (hNY : 0 ≤ N - Y) :
    (∫ t in (-δ)..(1 - δ),
      firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) =
      (unweightedCount N Y m : ℂ) := by
  rw [show (∫ t in (-δ)..(1 - δ),
      firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) =
      ∫ t in (-δ)..(1 - δ),
        (∑ h ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          phase (((((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) : ℝ) * t)) from
    intervalIntegral.integral_congr (fun t _ => model_integrand_eq_sum6357 N Y m t)]
  rw [← double_sum_indicator_eq_unweighted6357 N Y m hY0 hNY]
  have hcont : ∀ h k : ℕ, Continuous (fun t : ℝ =>
      phase (((((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) : ℝ) * t)) := by
    intro h k
    unfold phase
    fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro h _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      have h := integral_phase_int_period6357
        (((h : ℤ) + (k : ℤ) - (m : ℤ) : ℤ)) (-δ)
      simpa [sub_eq_add_neg] using h
    · intro k _
      exact (hcont h k).intervalIntegrable _ _
  · intro h _
    exact (continuous_finsetSum _ (fun k _ => hcont h k)).intervalIntegrable _ _
private lemma firstModel_add_one6357 (N Y : ℝ) (t : ℝ) :
    firstModel N Y (t + 1) = firstModel N Y t := by
  unfold firstModel
  apply Finset.sum_congr rfl
  intro h _
  rw [show (h : ℝ) * (t + 1) = (h : ℝ) * t + ((h : ℤ) : ℝ) by push_cast; ring]
  rw [← phase_add6357]
  have hh : phase ((h : ℤ) : ℝ) = 1 := phase_int6357 (h : ℤ)
  rw [hh, mul_one]
private lemma secondModel_add_one6357 (Y : ℝ) (t : ℝ) :
    secondModel Y (t + 1) = secondModel Y t := by
  unfold secondModel
  apply Finset.sum_congr rfl
  intro k _
  rw [show (k : ℝ) * (t + 1) = (k : ℝ) * t + ((k : ℤ) : ℝ) by push_cast; ring]
  rw [← phase_add6357]
  have hk : phase ((k : ℤ) : ℝ) = 1 := phase_int6357 (k : ℤ)
  rw [hk, mul_one]
private lemma firstModel_norm_le_sin6357 (N Y : ℝ) {t : ℝ}
    (ht0 : t ≠ 0) (htpos : 0 < t) (htlt : t < 1) :
    ‖firstModel N Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  have hsin0 : 0 < |Real.sin (Real.pi * t)| := by
    apply abs_pos.mpr
    intro hs
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    have ht_eq : t = (n : ℝ) := by
      have hcomm : (n : ℝ) * Real.pi = t * Real.pi := by
        rw [hn, mul_comm]
      exact (mul_right_cancel₀ Real.pi_ne_zero hcomm).symm
    have h1 : (0 : ℝ) < (n : ℝ) := by simpa [ht_eq] using htpos
    have h2 : (n : ℝ) < 1 := by simpa [ht_eq] using htlt
    have hn1 : (0 : ℤ) < n := by exact_mod_cast h1
    have hn2 : n < 1 := by exact_mod_cast h2
    omega
  rcases le_or_gt t (1 / 2) with hle | hgt
  · have habs : |t| ≤ 1 / 2 := by
      rw [abs_of_pos htpos]
      exact hle
    exact firstModel_norm_le6357 N Y habs ht0
  · have ht'lt : t - 1 < 0 := by linarith
    have habs : |t - 1| ≤ 1 / 2 := by
      rw [abs_of_neg ht'lt]
      linarith
    have htm : t = (t - 1) + 1 := by ring
    have heq : firstModel N Y t = firstModel N Y (t - 1) := by
      conv_lhs => rw [htm]
      exact firstModel_add_one6357 N Y (t - 1)
    rw [heq]
    refine (firstModel_norm_le6357 N Y habs (by linarith)).trans ?_
    have hsin : |Real.sin (Real.pi * (t - 1))| = |Real.sin (Real.pi * t)| := by
      rw [show Real.pi * (t - 1) = Real.pi * t - Real.pi by ring, Real.sin_sub_pi, abs_neg]
    rw [hsin]
private lemma secondModel_norm_le_sin6357 (Y : ℝ) {t : ℝ}
    (ht0 : t ≠ 0) (htpos : 0 < t) (htlt : t < 1) :
    ‖secondModel Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  have hsin0 : 0 < |Real.sin (Real.pi * t)| := by
    apply abs_pos.mpr
    intro hs
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    have ht_eq : t = (n : ℝ) := by
      have hcomm : (n : ℝ) * Real.pi = t * Real.pi := by
        rw [hn, mul_comm]
      exact (mul_right_cancel₀ Real.pi_ne_zero hcomm).symm
    have h1 : (0 : ℝ) < (n : ℝ) := by simpa [ht_eq] using htpos
    have h2 : (n : ℝ) < 1 := by simpa [ht_eq] using htlt
    have hn1 : (0 : ℤ) < n := by exact_mod_cast h1
    have hn2 : n < 1 := by exact_mod_cast h2
    omega
  rcases le_or_gt t (1 / 2) with hle | hgt
  · have habs : |t| ≤ 1 / 2 := by
      rw [abs_of_pos htpos]
      exact hle
    exact secondModel_norm_le6357 Y habs ht0
  · have ht'neg : t - 1 < 0 := by linarith
    have habs : |t - 1| ≤ 1 / 2 := by
      rw [abs_of_neg ht'neg]
      linarith
    have htm : t = (t - 1) + 1 := by ring
    have heq : secondModel Y t = secondModel Y (t - 1) := by
      conv_lhs => rw [htm]
      exact secondModel_add_one6357 Y (t - 1)
    rw [heq]
    refine (secondModel_norm_le6357 Y habs (by linarith)).trans ?_
    have hsin : |Real.sin (Real.pi * (t - 1))| = |Real.sin (Real.pi * t)| := by
      rw [show Real.pi * (t - 1) = Real.pi * t - Real.pi by ring, Real.sin_sub_pi, abs_neg]
    rw [hsin]
private lemma integral_inv_sq6357 {a b : ℝ} (ha : (0 : ℝ) ∉ Set.uIcc a b) :
    ∫ x in a..b, (x * x)⁻¹ = a⁻¹ - b⁻¹ := by
  have hfun : (fun x : ℝ => (x * x)⁻¹) = fun x => x ^ (-2 : ℤ) := by
    funext x
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat, sq]
  rw [hfun, integral_zpow (Or.inr ⟨by norm_num, ha⟩),
    show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one, zpow_neg_one]
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha Set.right_mem_uIcc
  have ha' : a ≠ 0 := by
    rintro rfl
    exact ha Set.left_mem_uIcc
  field_simp
  ring
private lemma sin_pi_pos6357 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Real.sin (Real.pi * t) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]
private lemma sin_pi_ge6357 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h := Real.mul_le_sin (x := Real.pi * t) (by positivity)
    (by nlinarith [Real.pi_pos])
  have h2 : (2 / Real.pi) * (Real.pi * t) = 2 * t := by field_simp
  linarith
private lemma csc_sq_le_inv_sq_left6357 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ((Real.sin (Real.pi * t)) ^ 2)⁻¹ ≤ (1 / 4) * (t * t)⁻¹ := by
  have hs := sin_pi_ge6357 ht0 ht1
  have hspos : 0 < Real.sin (Real.pi * t) := by linarith
  have hsq : (2 * t) ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) hs 2
  have htq : 0 < t * t := by positivity
  rw [show (1 / 4 : ℝ) * (t * t)⁻¹ = (4 * (t * t))⁻¹ by field_simp]
  apply inv_anti₀ (by positivity)
  nlinarith
private lemma csc_sq_le_inv_sq_right6357 {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    ((Real.sin (Real.pi * t)) ^ 2)⁻¹ ≤ (1 / 4) * ((1 - t) * (1 - t))⁻¹ := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 1 - t ≤ 1 / 2 := by linarith
  have hs := sin_pi_ge6357 h1 h2
  have hsin : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
    rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
  rw [hsin]
  exact csc_sq_le_inv_sq_left6357 h1 h2
private lemma intervalInt_cont6357 {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable
private lemma integral_csc_sq_le6357 {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (∫ t in δ..(1 - δ), ((Real.sin (Real.pi * t)) ^ 2)⁻¹) ≤ 1 / (2 * δ) := by
  set h : ℝ → ℝ := fun t => ((Real.sin (Real.pi * t)) ^ 2)⁻¹ with hh
  have hδle : δ ≤ 1 - δ := by linarith
  have hcont : ContinuousOn h (Set.uIcc δ (1 - δ)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht0 : 0 < t := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht1 : t < 1 := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact pow_ne_zero 2 (ne_of_gt (sin_pi_pos6357 ht0 ht1))
  have hsub1 : Set.uIcc δ (1 / 2) ⊆ Set.uIcc δ (1 - δ) := by
    intro x hx
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hsub2 : Set.uIcc (1 / 2) (1 - δ) ⊆ Set.uIcc δ (1 - δ) := by
    intro x hx
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hint1 : IntervalIntegrable h volume δ (1 / 2) :=
    intervalInt_cont6357 (hcont.mono hsub1)
  have hint2 : IntervalIntegrable h volume (1 / 2) (1 - δ) :=
    intervalInt_cont6357 (hcont.mono hsub2)
  have hsplit : (∫ t in δ..(1 - δ), h t) =
      (∫ t in δ..(1 / 2), h t) + ∫ t in (1 / 2)..(1 - δ), h t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsplit]
  -- left half bound
  have hg1cont : ContinuousOn (fun t : ℝ => (1 / 4) * (t * t)⁻¹)
      (Set.uIcc δ (1 / 2)) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [Set.mem_uIcc] at hx
    have hx0 : x ≠ 0 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact mul_ne_zero hx0 hx0
  have hg1int : IntervalIntegrable (fun t : ℝ => (1 / 4) * (t * t)⁻¹)
      volume δ (1 / 2) := intervalInt_cont6357 hg1cont
  have hleft : (∫ t in δ..(1 / 2), h t) ≤
      ∫ t in δ..(1 / 2), (1 / 4) * (t * t)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith : δ ≤ 1 / 2) hint1 hg1int
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t ≤ 1 / 2 := by linarith [ht.2]
    exact csc_sq_le_inv_sq_left6357 ht0 ht1
  have hleftval : (∫ t in δ..(1 / 2), (1 / 4) * (t * t)⁻¹) =
      (1 / 4) * (δ⁻¹ - (1 / 2)⁻¹) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    apply integral_inv_sq6357
    rw [Set.mem_uIcc]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
  -- right half bound
  have hg2cont : ContinuousOn (fun t : ℝ => (1 / 4) * ((1 - t) * (1 - t))⁻¹)
      (Set.uIcc (1 / 2) (1 - δ)) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [Set.mem_uIcc] at hx
    have hx1 : x < 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have h1x : 1 - x ≠ 0 := by linarith
    exact mul_ne_zero h1x h1x
  have hg2int : IntervalIntegrable (fun t : ℝ => (1 / 4) * ((1 - t) * (1 - t))⁻¹)
      volume (1 / 2) (1 - δ) := intervalInt_cont6357 hg2cont
  have hright : (∫ t in (1 / 2)..(1 - δ), h t) ≤
      ∫ t in (1 / 2)..(1 - δ), (1 / 4) * ((1 - t) * (1 - t))⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith : (1 / 2 : ℝ) ≤ 1 - δ)
      hint2 hg2int
    intro t ht
    exact csc_sq_le_inv_sq_right6357 (by linarith [ht.1]) (by linarith [ht.2])
  have hrightval : (∫ t in (1 / 2)..(1 - δ),
        (1 / 4) * ((1 - t) * (1 - t))⁻¹) =
      (∫ t in δ..(1 / 2), (1 / 4) * (t * t)⁻¹) := by
    rw [show (∫ t in (1 / 2)..(1 - δ), (1 / 4) * ((1 - t) * (1 - t))⁻¹) =
        ∫ t in (1 / 2)..(1 - δ), (fun u : ℝ => (1 / 4) * (u * u)⁻¹) (1 - t) from rfl]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 / 4) * (u * u)⁻¹) 1]
    congr 1 <;> ring
  have hleftval' : (∫ t in δ..(1 / 2), (1 / 4) * (t * t)⁻¹) = 1 / (4 * δ) - 1 / 2 := by
    rw [hleftval]
    field_simp
    ring
  calc (∫ t in δ..(1 / 2), h t) + ∫ t in (1 / 2)..(1 - δ), h t
      ≤ (∫ t in δ..(1 / 2), (1 / 4) * (t * t)⁻¹) +
          ∫ t in (1 / 2)..(1 - δ), (1 / 4) * ((1 - t) * (1 - t))⁻¹ :=
        add_le_add hleft hright
    _ = 2 * (1 / (4 * δ) - 1 / 2) := by rw [hrightval, hleftval']; ring
    _ ≤ 1 / (2 * δ) := by
        have hδpos : (0 : ℝ) < δ := hδ0
        field_simp
        nlinarith
private lemma integral_model_complement_bound6357 (N Y : ℝ) (m : ℕ) {δ : ℝ}
    (hY0 : 0 ≤ Y) (hNY : 0 ≤ N - Y) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖(∫ t in (-δ)..δ,
      firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) -
      (unweightedCount N Y m : ℂ)‖ ≤ 1 / (2 * δ) := by
  set f : ℝ → ℂ := fun t => firstModel N Y t * secondModel Y t *
    phase (-(m : ℝ) * t) with hf
  have hcont : Continuous f := by
    unfold f firstModel secondModel phase
    fun_prop
  have hper : (∫ t in (-δ)..(1 - δ), f t) = (unweightedCount N Y m : ℂ) := by
    rw [hf]
    exact integral_model_period6357 N Y m δ hY0 hNY
  have hsplit : (∫ t in (-δ)..(1 - δ), f t) =
      (∫ t in (-δ)..δ, f t) + ∫ t in δ..(1 - δ), f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (f := f) (a := -δ) (b := δ) (c := 1 - δ)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hdiff : (∫ t in (-δ)..δ, f t) - (unweightedCount N Y m : ℂ) =
      -(∫ t in δ..(1 - δ), f t) := by
    rw [← hper, hsplit]
    ring
  rw [hdiff, norm_neg]
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
  have hcsc_cont : ContinuousOn (fun t : ℝ => ((Real.sin (Real.pi * t)) ^ 2)⁻¹)
      (Set.uIcc δ (1 - δ)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht0 : 0 < t := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht1 : t < 1 := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact pow_ne_zero 2 (ne_of_gt (sin_pi_pos6357 ht0 ht1))
  have hintn : IntervalIntegrable (fun t : ℝ => ‖f t‖) volume δ (1 - δ) :=
    hcont.norm.continuousOn.intervalIntegrable
  have hintc : IntervalIntegrable (fun t : ℝ => ((Real.sin (Real.pi * t)) ^ 2)⁻¹)
      volume δ (1 - δ) := intervalInt_cont6357 hcsc_cont
  have hbound : (∫ t in δ..(1 - δ), ‖f t‖) ≤
      ∫ t in δ..(1 - δ), ((Real.sin (Real.pi * t)) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith : δ ≤ 1 - δ) hintn hintc
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have h1 : ‖firstModel N Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| :=
      firstModel_norm_le_sin6357 N Y (by linarith) ht0 ht1
    have h2 : ‖secondModel Y t‖ ≤ 1 / |Real.sin (Real.pi * t)| :=
      secondModel_norm_le_sin6357 Y (by linarith) ht0 ht1
    have hp : ‖phase (-(m : ℝ) * t)‖ = 1 := phase_norm6357 _
    have hfn : ‖f t‖ = ‖firstModel N Y t‖ * ‖secondModel Y t‖ *
        ‖phase (-(m : ℝ) * t)‖ := by
      dsimp [f]
      rw [norm_mul, norm_mul]
    rw [hfn, hp, mul_one]
    have hsinpos : 0 < Real.sin (Real.pi * t) := sin_pi_pos6357 ht0 ht1
    have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * t) := abs_of_pos hsinpos
    have h1' : ‖firstModel N Y t‖ ≤ 1 / Real.sin (Real.pi * t) := by
      simpa [habs] using h1
    have h2' : ‖secondModel Y t‖ ≤ 1 / Real.sin (Real.pi * t) := by
      simpa [habs] using h2
    calc ‖firstModel N Y t‖ * ‖secondModel Y t‖
        ≤ (1 / Real.sin (Real.pi * t)) * (1 / Real.sin (Real.pi * t)) :=
          mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
      _ = ((Real.sin (Real.pi * t)) ^ 2)⁻¹ := by
          field_simp
  exact hbound.trans (integral_csc_sq_le6357 hδ0 hδ2)
private lemma card_coprime_Icc6357 (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rcases Nat.eq_or_lt_of_le hq with h | h
  · subst h
    simp [Nat.totient_one]
  · have hq2 : 2 ≤ q := h
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      have haq : a ≠ q := by
        intro he
        subst he
        have hg := hc.gcd_eq_one
        rw [Nat.gcd_self] at hg
        omega
      exact ⟨by omega, by rwa [Nat.coprime_comm]⟩
    · rintro ⟨h1, hc⟩
      have ha0 : a ≠ 0 := by
        intro he
        subst he
        have hg := hc.gcd_eq_one
        rw [Nat.gcd_zero_right] at hg
        omega
      exact ⟨⟨by omega, by omega⟩, by rwa [Nat.coprime_comm]⟩
private lemma norm_coprime_sum_le6357 (q : ℕ) (hq : 1 ≤ q) (m : ℕ) :
    ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      phase (-(m : ℝ) * ((a : ℝ) / q))‖ ≤ (Nat.totient q : ℝ) := by
  calc ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        phase (-(m : ℝ) * ((a : ℝ) / q))‖
      ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖phase (-(m : ℝ) * ((a : ℝ) / q))‖ := norm_sum_le _ _
    _ = ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        exact phase_norm6357 _
    _ = (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by
        simp
    _ = (Nat.totient q : ℝ) := by rw [card_coprime_Icc6357 q hq]
private lemma rationalWeight_sq_norm_le6357 {q : ℕ} (hq : 1 ≤ q) :
    ‖rationalWeight q ^ 2‖ ≤ 1 / (Nat.totient q : ℝ) ^ 2 := by
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hmu : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  unfold rationalWeight
  rw [norm_pow, norm_div, Complex.norm_natCast]
  calc (‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ)) ^ 2
      = ‖(ArithmeticFunction.moebius q : ℂ)‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 := by ring
    _ ≤ 1 / (Nat.totient q : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [norm_nonneg (ArithmeticFunction.moebius q : ℂ)]
private lemma sum_q_div_totient_le6357 (Q : ℝ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q : ℝ) / (Nat.totient q : ℝ)) ≤
      2 * Q * (1 + Real.log Q) := by
  have hQ0 : 0 < Q := by linarith
  have hfloor_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ0.le
  have hsum : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q : ℝ) / (Nat.totient q : ℝ)) ≤
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (2 * (1 + Real.log Q)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q := by
      have hqfloor : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hq).2
      exact hqfloor.trans hfloor_le
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hr := LeanLab.Perelli1996.TotientRatio320.ratio_le_log q (by omega)
    have hl := Real.log_le_log hq0 hqQ
    nlinarith
  calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q : ℝ) / (Nat.totient q : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (2 * (1 + Real.log Q)) := hsum
    _ = ((⌊Q⌋₊ : ℝ)) * (2 * (1 + Real.log Q)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; norm_num
    _ ≤ Q * (2 * (1 + Real.log Q)) := by
        apply mul_le_mul_of_nonneg_right hfloor_le
        have := Real.log_nonneg hQ
        linarith
    _ = 2 * Q * (1 + Real.log Q) := by ring
private lemma principalCoefficient_eq_sum6357 (N Y H B : ℝ) (m : ℕ)
    (hN : 1 < N) (hY : 0 < Y) (hH : 0 < H)
    (hB : 0 ≤ B) (hlog : 0 < Real.log N)
    (hQ : 1 ≤ Real.log N ^ B)
    (hδle : Real.log N ^ (2 * B) / Y ≤ 2 / Real.sqrt H)
    (hgap : Real.log N ^ (2 * B) / Y + 2 / Real.sqrt H ≤ 1 / Real.log N ^ B) :
    principalCoefficient N Y H B m =
      ∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ B⌋₊, rationalWeight q ^ 2 *
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          phase (-(m : ℝ) * ((a : ℝ) / q))) *
        (∫ t in (-(Real.log N ^ (2 * B) / ((q : ℝ) * Y)))..
                    (Real.log N ^ (2 * B) / ((q : ℝ) * Y)),
          firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) := by
  unfold principalCoefficient rationalIntegral
  apply Finset.sum_congr rfl
  intro q hqmem
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem).1
  have hqQ : (q : ℝ) ≤ Real.log N ^ B := by
    have hqfloor : (q : ℝ) ≤ (⌊Real.log N ^ B⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hqmem).2
    exact hqfloor.trans (Nat.floor_le (Real.rpow_nonneg hlog.le B))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hYpos : 0 < Y := hY
  have hHpos : 0 < H := hH
  have hsqrtpos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have haQ : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haqR : (a : ℝ) ≤ q := by exact_mod_cast haQ
  set δq : ℝ := Real.log N ^ (2 * B) / ((q : ℝ) * Y) with hδq
  have hδpos : 0 < δq := by
    rw [hδq]
    exact div_pos (Real.rpow_pos_of_pos hlog (2 * B)) (mul_pos hqpos hYpos)
  have hset : {t : ℝ | |t| < δq ∧ (a : ℝ) / q + t ∈ period H} =
      Set.Ioo (-δq) δq := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, period, Set.mem_Icc, abs_lt]
    constructor
    · rintro ⟨⟨ht1, ht2⟩, hp⟩
      exact ⟨ht1, ht2⟩
    · rintro ⟨ht1, ht2⟩
      refine ⟨⟨ht1, ht2⟩, ?_⟩
      have hδbound : δq ≤ Real.log N ^ (2 * B) / Y := by
        rw [hδq]
        apply div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hlog (2 * B)))
          hYpos
        have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith
      have hbase : (1 : ℝ) / Real.log N ^ B ≤ (a : ℝ) / q := by
        have h1 : (1 : ℝ) / q ≤ (a : ℝ) / q := by
          apply div_le_div_of_nonneg_right haR hqpos.le
        have h2 : (1 : ℝ) / Real.log N ^ B ≤ 1 / q := by
          apply one_div_le_one_div_of_le (by positivity) hqQ
        linarith
      constructor
      · have hlowQ : δq ≤ 1 / Real.log N ^ B - 2 / Real.sqrt H := by
          have hgap' := hgap
          have : Real.log N ^ (2 * B) / Y ≤
              1 / Real.log N ^ B - 2 / Real.sqrt H := by linarith
          linarith
        have hlow : -(2 / Real.sqrt H) ≤ t := by
          have : -δq ≤ t := by linarith
          linarith
        linarith
      · have h1 : (a : ℝ) / q ≤ 1 := by
          rw [div_le_one hqpos]
          exact haqR
        have h2 : t ≤ δq := le_of_lt ht2
        have h3 : δq ≤ 2 / Real.sqrt H := by
          refine le_trans ?_ hδle
          rw [hδq]
          apply div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hlog (2 * B)))
            hYpos
          have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
          nlinarith
        linarith
  rw [hset]
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by linarith : -δq ≤ δq)]
  have hpt : ∀ t : ℝ,
      rationalWeight q ^ 2 * firstModel N Y t * secondModel Y t *
          phase (-(m : ℝ) * ((a : ℝ) / q + t)) =
        (rationalWeight q ^ 2 * phase (-(m : ℝ) * ((a : ℝ) / q))) *
          (firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) := by
    intro t
    have hph : phase (-(m : ℝ) * ((a : ℝ) / q + t)) =
        phase (-(m : ℝ) * ((a : ℝ) / q)) * phase (-(m : ℝ) * t) := by
      rw [phase_add6357]
      congr 1
      ring
    rw [hph]
    ring
  rw [show (∫ t in (-δq)..δq,
      rationalWeight q ^ 2 * firstModel N Y t * secondModel Y t *
        phase (-(m : ℝ) * ((a : ℝ) / q + t))) =
      ∫ t in (-δq)..δq,
        (rationalWeight q ^ 2 * phase (-(m : ℝ) * ((a : ℝ) / q))) *
          (firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) from
    intervalIntegral.integral_congr (fun t _ => hpt t)]
  rw [intervalIntegral.integral_const_mul]
private lemma two_B_ge6357 (η A : ℝ) (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    A + 3 ≤ 2 * arcExponent η A := by
  have hB : 36 ≤ 3 / η := by
    rw [le_div_iff₀ hη]
    nlinarith
  have hpos : 0 ≤ 2 * A + 25 := by linarith
  have hB' : 36 * (2 * A + 25) ≤ arcExponent η A := by
    unfold arcExponent
    calc 36 * (2 * A + 25) ≤ (3 / η) * (2 * A + 25) :=
          mul_le_mul_of_nonneg_right hB hpos
      _ = 3 / η * (2 * A + 25) := rfl
  nlinarith
private lemma log_factor_bound6357 (L B A : ℝ) (hL : 1 ≤ L) (hB : 0 < B) (hA : 0 < A)
    (hA3 : A + 3 ≤ 2 * B) (hLbig : (1 + B) ^ 2 ≤ L) :
    (1 + Real.log (L ^ B)) ^ 2 / (L ^ B) ^ 2 ≤ 1 / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hQpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hlogQ : Real.log (L ^ B) = B * Real.log L := by
    rw [Real.log_rpow hL0]
  have hlogL_le : Real.log L ≤ L := by
    have := Real.log_le_self hL0.le
    linarith
  have h1B : 1 + Real.log (L ^ B) ≤ (1 + B) * L := by
    rw [hlogQ]
    have hB0 : 0 ≤ B := hB.le
    have h2 : B * Real.log L ≤ B * L :=
      mul_le_mul_of_nonneg_left hlogL_le hB0
    have h3 : (1 : ℝ) ≤ L := hL
    calc 1 + B * Real.log L ≤ 1 + B * L := by linarith
      _ ≤ L + B * L := by linarith
      _ = (1 + B) * L := by ring
  have hsquare : (1 + Real.log (L ^ B)) ^ 2 ≤ (1 + B) ^ 2 * L ^ 2 := by
    have h1 : 0 ≤ 1 + Real.log (L ^ B) := by
      have h2 : 0 ≤ Real.log (L ^ B) := by
        rw [hlogQ]
        exact mul_nonneg hB.le (Real.log_nonneg hL)
      linarith
    have h3 : 0 ≤ (1 + B) * L := by positivity
    have := pow_le_pow_left₀ h1 h1B 2
    calc (1 + Real.log (L ^ B)) ^ 2 ≤ ((1 + B) * L) ^ 2 := this
      _ = (1 + B) ^ 2 * L ^ 2 := by ring
  have hexp_le : (1 + B) ^ 2 * L ^ (A + 2) ≤ L ^ (2 * B) := by
    have h1 : L ^ (A + 2) = L ^ A * L ^ 2 := by
      rw [Real.rpow_add hL0 A 2, Real.rpow_two]
    calc (1 + B) ^ 2 * L ^ (A + 2)
        ≤ L * L ^ (A + 2) := mul_le_mul_of_nonneg_right hLbig (by positivity)
      _ = L ^ (A + 3) := by
          rw [show A + 3 = 1 + (A + 2) by ring, Real.rpow_add hL0 1 (A + 2),
            Real.rpow_one]
      _ ≤ L ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le hL hA3
  rw [div_le_div_iff₀ (sq_pos_of_pos hQpos) (Real.rpow_pos_of_pos hL0 A)]
  calc (1 + Real.log (L ^ B)) ^ 2 * L ^ A
      ≤ ((1 + B) ^ 2 * L ^ 2) * L ^ A :=
        mul_le_mul_of_nonneg_right hsquare (Real.rpow_nonneg hL0.le A)
    _ = (1 + B) ^ 2 * L ^ (A + 2) := by
        rw [Real.rpow_add hL0 A 2, Real.rpow_two]
        ring
    _ ≤ L ^ (2 * B) := hexp_le
    _ = (L ^ B) ^ 2 := by rw [sq, ← Real.rpow_add hL0]; congr 1; ring
    _ = 1 * (L ^ B) ^ 2 := by ring
private lemma four_le_sqrt6357 {H : ℝ} (hH : 16 ≤ H) : (4 : ℝ) ≤ Real.sqrt H := by
  have h0 : 0 ≤ H := by linarith
  have hsq : (4 : ℝ) ^ 2 ≤ (Real.sqrt H) ^ 2 := by
    rw [Real.sq_sqrt h0]
    norm_num
    exact hH
  have h4 : 0 ≤ (4 : ℝ) := by norm_num
  have h2 : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  exact (sq_le_sq₀ h4 h2).mp hsq
private lemma two_div_sqrt_le_half6357 {H : ℝ} (hH : 16 ≤ H) :
    2 / Real.sqrt H ≤ 1 / 2 := by
  have hsqrt := four_le_sqrt6357 hH
  have hpos : 0 < Real.sqrt H := by linarith
  rw [div_le_iff₀ hpos]
  linarith
private lemma log_exp_le6357 {N c : ℝ} (h : Real.exp c ≤ N) : c ≤ Real.log N := by
  have hpos : 0 < Real.exp c := Real.exp_pos c
  have := Real.log_le_log hpos h
  simpa using this
private lemma rpow_le_self6357 {N e : ℝ} (hN : 1 ≤ N) (he1 : e ≤ 1) : N ^ e ≤ N := by
  calc N ^ e ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN he1
    _ = N := Real.rpow_one N
private lemma arc_delta_le6357 (N L eY len B : ℝ) (hN0 : 0 < N) (hL0 : 0 < L)
    (hpow1 : L ^ (2 * B) ≤ 2 * N ^ (eY - len / 2)) :
    L ^ (2 * B) / (N ^ eY) ≤ 2 / Real.sqrt (N ^ len) := by
  have hsqrt : Real.sqrt (N ^ len) = N ^ (len / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    congr 1
    ring
  rw [hsqrt, div_le_div_iff₀ (Real.rpow_pos_of_pos hN0 eY)
    (Real.rpow_pos_of_pos hN0 (len / 2))]
  calc L ^ (2 * B) * N ^ (len / 2)
      ≤ (2 * N ^ (eY - len / 2)) * N ^ (len / 2) :=
        mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg hN0.le _)
    _ = 2 * (N ^ (eY - len / 2) * N ^ (len / 2)) := by ring
    _ = 2 * N ^ eY := by
        congr 1
        rw [← Real.rpow_add hN0]
        congr 1
        ring
private lemma arc_Q2div_le6357 (N L B eY : ℝ) (hN0 : 0 < N) (hL0 : 0 < L)
    (hpow2 : L ^ (3 * B) ≤ (1 / 2) * N ^ eY) :
    L ^ (2 * B) / (N ^ eY) ≤ 1 / (2 * L ^ B) := by
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hN0 eY) (by positivity)]
  have hpow3B : L ^ (3 * B) = L ^ (2 * B) * L ^ B := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc L ^ (2 * B) * (2 * L ^ B)
      = 2 * L ^ (3 * B) := by rw [hpow3B]; ring
    _ ≤ 2 * ((1 / 2) * N ^ eY) := by linarith
    _ = 1 * N ^ eY := by ring
private lemma H16_of_pow6357 (N L B len : ℝ) (hN0 : 0 < N) (hL0 : 0 < L)
    (hQ1 : 1 ≤ L ^ B) (hQ2eq : (L ^ B) ^ 2 = L ^ (2 * B))
    (hpow3 : L ^ (2 * B) ≤ (1 / 16) * N ^ len) :
    16 ≤ N ^ len := by
  have h16 : 16 * (L ^ B) ^ 2 ≤ N ^ len := by
    rw [hQ2eq]
    linarith
  have hQ2ge1 : 1 ≤ (L ^ B) ^ 2 := by nlinarith [hQ1]
  nlinarith
private lemma four_mul_le_sqrt6357 {H Q : ℝ} (hQ0 : 0 ≤ Q) (h16 : 16 * Q ^ 2 ≤ H) :
    4 * Q ≤ Real.sqrt H := by
  have hH0 : 0 ≤ H := by nlinarith [sq_nonneg Q]
  have h1 : 0 ≤ 4 * Q := by positivity
  have h2 : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  have hsq : (4 * Q) ^ 2 ≤ (Real.sqrt H) ^ 2 := by
    rw [Real.sq_sqrt hH0]
    nlinarith
  exact (sq_le_sq₀ h1 h2).mp hsq
private lemma arc_params6357 (η A : ℝ) (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      2 ≤ N ∧ 1 ≤ Real.log N ∧
      1 ≤ Real.log N ^ arcExponent η A ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η ≤
        2 / Real.sqrt (windowLength N η) ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η +
          2 / Real.sqrt (windowLength N η) ≤ 1 / Real.log N ^ arcExponent η A ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η ≤ 1 / 2 ∧
      1 ≤ windowLength N η ∧ localization N η ≤ N ∧
      (1 + Real.log (Real.log N ^ arcExponent η A)) ^ 2 /
          (Real.log N ^ arcExponent η A) ^ 2 ≤ 1 / Real.log N ^ A := by
  set B : ℝ := arcExponent η A with hBdef
  set eY : ℝ := 7 / 12 + η with heYdef
  set len : ℝ := lengthExponent η with hlendef
  have hBpos : 0 < B := by rw [hBdef]; unfold arcExponent; positivity
  have heYpos : 0 < eY := by rw [heYdef]; linarith
  have hlenpos : 0 < len := by rw [hlendef]; unfold lengthExponent; positivity
  have heYle1 : eY ≤ 1 := by rw [heYdef]; linarith
  have hBge : A + 3 ≤ 2 * B := by
    rw [hBdef]; exact two_B_ge6357 η A hη hη₀ hA
  have hc1pos : 0 < eY - len / 2 := by
    have hfac : 0 < 5 / 6 - η / 2 := by linarith
    have heq : eY - len / 2 = (7 / 12 + η) * (5 / 6 - η / 2) := by
      rw [heYdef, hlendef]; unfold lengthExponent; ring
    rw [heq]; positivity
  have hO1 : ∀ᶠ N : ℝ in Filter.atTop,
      ‖Real.log N ^ (2 * B)‖ ≤ 2 * ‖N ^ (eY - len / 2)‖ :=
    (isLittleO_log_rpow_rpow_atTop (2 * B) hc1pos).bound (by norm_num : (0 : ℝ) < 2)
  have hO2 : ∀ᶠ N : ℝ in Filter.atTop,
      ‖Real.log N ^ (3 * B)‖ ≤ (1 / 2) * ‖N ^ eY‖ :=
    (isLittleO_log_rpow_rpow_atTop (3 * B) heYpos).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hO3 : ∀ᶠ N : ℝ in Filter.atTop,
      ‖Real.log N ^ (2 * B)‖ ≤ (1 / 16) * ‖N ^ len‖ :=
    (isLittleO_log_rpow_rpow_atTop (2 * B) hlenpos).bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hexp : ∀ᶠ N : ℝ in Filter.atTop,
      2 ≤ N ∧ Real.exp 1 ≤ N ∧ Real.exp ((1 + B) ^ 2) ≤ N := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
      Filter.eventually_ge_atTop (Real.exp 1),
      Filter.eventually_ge_atTop (Real.exp ((1 + B) ^ 2))] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hfinal : ∀ᶠ N : ℝ in Filter.atTop,
      2 ≤ N ∧ 1 ≤ Real.log N ∧
      1 ≤ Real.log N ^ arcExponent η A ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η ≤
        2 / Real.sqrt (windowLength N η) ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η +
          2 / Real.sqrt (windowLength N η) ≤ 1 / Real.log N ^ arcExponent η A ∧
      Real.log N ^ (2 * arcExponent η A) / localization N η ≤ 1 / 2 ∧
      1 ≤ windowLength N η ∧ localization N η ≤ N ∧
      (1 + Real.log (Real.log N ^ arcExponent η A)) ^ 2 /
          (Real.log N ^ arcExponent η A) ^ 2 ≤ 1 / Real.log N ^ A := by
    filter_upwards [hO1, hO2, hO3, hexp] with N h1 h2 h3 hex
    obtain ⟨hN2, hNexp1, hNexpB⟩ := hex
    have hN0 : 0 < N := by linarith
    have hN1 : 1 ≤ N := by linarith
    have hL1 : 1 ≤ Real.log N := by
      have := Real.log_le_log (Real.exp_pos 1) hNexp1
      simpa using this
    have hL0 : 0 < Real.log N := by linarith
    have hpow1 : Real.log N ^ (2 * B) ≤ 2 * N ^ (eY - len / 2) := by
      have := h1
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at this
    have hpow2 : Real.log N ^ (3 * B) ≤ (1 / 2) * N ^ eY := by
      have := h2
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at this
    have hpow3 : Real.log N ^ (2 * B) ≤ (1 / 16) * N ^ len := by
      have := h3
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at this
    have hQ2eq : (Real.log N ^ B) ^ 2 = Real.log N ^ (2 * B) := by
      rw [sq, ← Real.rpow_add hL0]
      congr 1; ring
    have hQ1 : 1 ≤ Real.log N ^ B := Real.one_le_rpow hL1 hBpos.le
    have hdelta := arc_delta_le6357 N (Real.log N) eY len B hN0 hL0 hpow1
    have hqdiv := arc_Q2div_le6357 N (Real.log N) B eY hN0 hL0 hpow2
    have h16 := H16_of_pow6357 N (Real.log N) B len hN0 hL0 hQ1 hQ2eq hpow3
    have h16sq : 16 * (Real.log N ^ B) ^ 2 ≤ N ^ len := by
      rw [hQ2eq]
      nlinarith [hpow3]
    have hsqrtQ := four_mul_le_sqrt6357 (by positivity : 0 ≤ Real.log N ^ B) h16sq
    have hhalf : 2 / Real.sqrt (N ^ len) ≤ 1 / (2 * Real.log N ^ B) := by
      have hpos : 0 < Real.sqrt (N ^ len) :=
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hN0 len)
      have hQB : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hL0 B
      rw [div_le_div_iff₀ hpos (by positivity : 0 < 2 * Real.log N ^ B)]
      calc 2 * (2 * Real.log N ^ B) = 4 * Real.log N ^ B := by ring
        _ ≤ Real.sqrt (N ^ len) := hsqrtQ
        _ = 1 * Real.sqrt (N ^ len) := by ring
    have hgap' : Real.log N ^ (2 * B) / N ^ eY + 2 / Real.sqrt (N ^ len) ≤
        1 / Real.log N ^ B := by
      rw [show (1 : ℝ) / Real.log N ^ B =
        1 / (2 * Real.log N ^ B) + 1 / (2 * Real.log N ^ B) by ring]
      exact add_le_add hqdiv hhalf
    have hδhalf' : Real.log N ^ (2 * B) / N ^ eY ≤ 1 / 2 :=
      hdelta.trans (two_div_sqrt_le_half6357 h16)
    have hHeq : windowLength N η = N ^ len := by rw [hlendef]; rfl
    have hYeq : localization N η = N ^ eY := by rw [heYdef]; rfl
    have hHge1 : 1 ≤ windowLength N η := by
      rw [hHeq]; exact Real.one_le_rpow hN1 hlenpos.le
    have hYleN : localization N η ≤ N := by
      rw [hYeq]; exact rpow_le_self6357 hN1 heYle1
    have hlogbound : (1 + Real.log (Real.log N ^ arcExponent η A)) ^ 2 /
        (Real.log N ^ arcExponent η A) ^ 2 ≤ 1 / Real.log N ^ A := by
      change (1 + Real.log (Real.log N ^ B)) ^ 2 /
        (Real.log N ^ B) ^ 2 ≤ 1 / Real.log N ^ A
      exact log_factor_bound6357 (Real.log N) B A hL1 hBpos hA hBge
        (log_exp_le6357 hNexpB)
    refine ⟨hN2, hL1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 1 ≤ Real.log N ^ B; exact hQ1
    · change Real.log N ^ (2 * B) / localization N η ≤
        2 / Real.sqrt (windowLength N η)
      rwa [hYeq, hHeq]
    · change Real.log N ^ (2 * B) / localization N η +
          2 / Real.sqrt (windowLength N η) ≤ 1 / Real.log N ^ B
      rwa [hYeq, hHeq]
    · change Real.log N ^ (2 * B) / localization N η ≤ 1 / 2
      rwa [hYeq]
    · exact hHge1
    · exact hYleN
    · exact hlogbound
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfinal
  exact ⟨max 2 N₀, le_max_left _ _, fun N hN => hN₀ N ((le_max_right _ _).trans hN)⟩
private lemma kernel_e_eq_phase6357 (x : ℝ) :
    LeanLab.Perelli1996.Kernel.e x = phase x := by
  unfold LeanLab.Perelli1996.Kernel.e phase
  congr 1
  push_cast
  ring
private lemma large_e_eq_phase6357 (x : ℝ) :
    LeanLab.PNTPort.LargeSieve.e x = phase x := by
  unfold LeanLab.PNTPort.LargeSieve.e phase
  congr 1
  push_cast
  ring
private lemma inner_coprime_sum_eq_ramanujan6357 (q m : ℕ) (hq : 1 ≤ q) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        phase (-(m : ℝ) * ((a : ℝ) / q))) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m := by
  unfold LeanLab.Perelli1996.Ramanujan103.ramanujanSum
  simp_rw [kernel_e_eq_phase6357]
  rcases Nat.eq_or_lt_of_le hq with h | h
  · subst h
    have hL : (∑ a ∈ (Finset.Icc 1 1).filter (fun a => Nat.Coprime a 1),
        phase (-(m : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ)))) = 1 := by
      rw [Finset.sum_eq_single 1]
      · have hcast : -(m : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) =
            ((-(m : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        exact phase_int6357 (-(m : ℤ))
      · intro a ha hne
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        omega
      · intro hnot
        exact absurd (by simp) hnot
    have hR : (∑ a ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1),
        phase ((m : ℝ) * (a : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [phase]
      · intro a ha hne
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        omega
      · intro hnot
        exact absurd (by simp) hnot
    rw [hL, hR]
  · have hq2 : 2 ≤ q := h
    refine Finset.sum_bij (fun a _ => q - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨ha1, haq⟩, hacop⟩ := ha
      have ha_lt : a < q := by
        by_contra hge
        have haeq : a = q := by omega
        subst haeq
        have hg := hacop.gcd_eq_one
        rw [Nat.gcd_self] at hg
        omega
      refine ⟨by omega, ?_⟩
      exact (Nat.coprime_self_sub_left (by omega : a ≤ q)).mpr hacop
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨hbq, hbcop⟩ := hb
      have hb0 : b ≠ 0 := by
        intro hzero
        subst hzero
        have hg := hbcop.gcd_eq_one
        rw [Nat.gcd_zero_left] at hg
        omega
      have hblt : b < q := hbq
      refine ⟨q - b, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩,
          (Nat.coprime_self_sub_left (by omega : b ≤ q)).mpr hbcop⟩
      · omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨⟨ha1, haq⟩, hacop⟩ := ha
      have ha_lt : a < q := by
        by_contra hge
        have haeq : a = q := by omega
        subst haeq
        have hg := hacop.gcd_eq_one
        rw [Nat.gcd_self] at hg
        omega
      have hcast : (((q - a : ℕ)) : ℝ) = (q : ℝ) - a := by
        rw [Nat.cast_sub (by omega : a ≤ q)]
      rw [hcast]
      have harg : (m : ℝ) * ((q : ℝ) - a) / q =
          (-(m : ℝ) * ((a : ℝ) / q)) + (m : ℝ) := by
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        field_simp
        ring
      rw [harg, ← phase_add6357]
      have hm : phase (m : ℝ) = 1 := by
        simpa using phase_int6357 (m : ℤ)
      rw [hm, mul_one]
private lemma coeff_eq_weight_inner6357 (q m : ℕ) (hq : 1 ≤ q) :
    rationalWeight q ^ 2 *
      (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        phase (-(m : ℝ) * ((a : ℝ) / q))) =
      LeanLab.Perelli1996.Series320.coefficient m q := by
  unfold LeanLab.Perelli1996.Series320.coefficient
  rw [inner_coprime_sum_eq_ramanujan6357 q m hq]
  unfold rationalWeight
  rw [div_pow]
private theorem arc_completion_pointwise_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ,
      ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
          (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 ≤
        C * localization N η ^ 2 / Real.log N ^ A := by
  obtain ⟨N₀, hN₀2, hpars⟩ := arc_params6357 η A hη hη₀ hA
  refine ⟨1, N₀, ?_⟩
  intro N hN m
  obtain ⟨hN2, hL1, hQ1, hδle, hgap, hδhalf, hHge1, hYleN, hlogbound⟩ := hpars N hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hBpos : 0 < arcExponent η A := by unfold arcExponent; positivity
  have hBnonneg : 0 ≤ arcExponent η A := hBpos.le
  have hYpos : 0 < localization N η := by
    unfold localization
    exact Real.rpow_pos_of_pos hN0 _
  have hHpos : 0 < windowLength N η := by
    unfold windowLength
    exact Real.rpow_pos_of_pos hN0 _
  have hNY : 0 ≤ N - localization N η := by linarith [hYleN]
  have hpc := principalCoefficient_eq_sum6357 N (localization N η) (windowLength N η)
    (arcExponent η A) m hN1 hYpos hHpos hBnonneg hL0 hQ1 hδle hgap
  have hEeq :
      principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
          (unweightedCount N (localization N η) m : ℂ) =
      ∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊,
        rationalWeight q ^ 2 *
          (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            phase (-(m : ℝ) * ((a : ℝ) / q))) *
          ((∫ t in (-(Real.log N ^ (2 * arcExponent η A) /
                ((q : ℝ) * localization N η)))..
              (Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η)),
              firstModel N (localization N η) t * secondModel (localization N η) t *
                phase (-(m : ℝ) * t)) -
            (unweightedCount N (localization N η) m : ℂ)) := by
    rw [hpc]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← coeff_eq_weight_inner6357 q m (Finset.mem_Icc.mp hq).1]
    ring
  have hnorm :
      ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
          (unweightedCount N (localization N η) m : ℂ)‖ ≤
        localization N η * (1 + Real.log (Real.log N ^ arcExponent η A)) /
          Real.log N ^ arcExponent η A := by
    rw [hEeq]
    set Q : ℝ := Real.log N ^ arcExponent η A with hQdef
    set L : ℝ := Real.log N with hLdef
    set Y : ℝ := localization N η with hYdef
    have hQpos : 0 < Q := by rw [hQdef]; exact Real.rpow_pos_of_pos hL0 _
    have hQge1 : 1 ≤ Q := by rw [hQdef]; exact hQ1
    have hLQ : L ^ (2 * arcExponent η A) = Q ^ 2 := by
      rw [hQdef, hLdef, sq, ← Real.rpow_add hL0]
      congr 1
      ring
    calc ‖∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          rationalWeight q ^ 2 *
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              phase (-(m : ℝ) * ((a : ℝ) / q))) *
            ((∫ t in (-(L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)))..
                (L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)),
                firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) -
              (unweightedCount N Y m : ℂ))‖
        ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ‖rationalWeight q ^ 2 *
              (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                phase (-(m : ℝ) * ((a : ℝ) / q))) *
              ((∫ t in (-(L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)))..
                  (L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)),
                  firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) -
                (unweightedCount N Y m : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            (1 / (Nat.totient q : ℝ) ^ 2) * (Nat.totient q : ℝ) *
              (1 / (2 * (L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)))) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqQ : (q : ℝ) ≤ Q := by
            have hqfl : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hq).2
            exact hqfl.trans (Nat.floor_le hQpos.le)
          have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
          have hφpos : (0 : ℝ) < Nat.totient q := by
            exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
          have hδpos : 0 < L ^ (2 * arcExponent η A) / ((q : ℝ) * Y) := by
            apply div_pos
            · exact Real.rpow_pos_of_pos hL0 _
            · positivity
          have hδhalfq : L ^ (2 * arcExponent η A) / ((q : ℝ) * Y) ≤ 1 / 2 := by
            have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
            have hden : Y ≤ (q : ℝ) * Y := by nlinarith [hYpos]
            refine le_trans ?_ (by simpa [Y, L, Q] using hδhalf)
            apply div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hYpos hden
          have hY0 : 0 ≤ Y := hYpos.le
          have hNY' : 0 ≤ N - Y := by simpa [hYdef] using hNY
          have hJ := integral_model_complement_bound6357 N Y m hY0 hNY' hδpos hδhalfq
          have hJ' : ‖(∫ t in (-(L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)))..
                (L ^ (2 * arcExponent η A) / ((q : ℝ) * Y)),
                firstModel N Y t * secondModel Y t * phase (-(m : ℝ) * t)) -
              (unweightedCount N Y m : ℂ)‖ ≤
              1 / (2 * (L ^ (2 * arcExponent η A) / ((q : ℝ) * Y))) := by
            simpa [Y, L] using hJ
          have hS := norm_coprime_sum_le6357 q hq1 m
          have hrw := rationalWeight_sq_norm_le6357 hq1
          rw [norm_mul, norm_mul]
          have h12 : ‖rationalWeight q ^ 2‖ *
              ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                phase (-(m : ℝ) * ((a : ℝ) / q))‖ ≤
              (1 / (Nat.totient q : ℝ) ^ 2) * (Nat.totient q : ℝ) :=
            mul_le_mul hrw hS (norm_nonneg _) (by positivity)
          exact mul_le_mul h12 hJ' (norm_nonneg _) (by positivity)
      _ = (Y / (2 * Q ^ 2)) *
            ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q : ℝ) / (Nat.totient q : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
          have hφpos : (0 : ℝ) < Nat.totient q := by
            exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
          rw [hLQ]
          field_simp
      _ ≤ (Y / (2 * Q ^ 2)) * (2 * Q * (1 + Real.log Q)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_q_div_totient_le6357 Q hQge1
      _ = Y * (1 + Real.log Q) / Q := by
          field_simp
  have hsquare :
      (localization N η * (1 + Real.log (Real.log N ^ arcExponent η A)) /
        Real.log N ^ arcExponent η A) ^ 2 ≤
        localization N η ^ 2 / Real.log N ^ A := by
    set Q : ℝ := Real.log N ^ arcExponent η A with hQdef
    set Y : ℝ := localization N η with hYdef
    have hQpos : 0 < Q := by rw [hQdef]; exact Real.rpow_pos_of_pos hL0 _
    calc (Y * (1 + Real.log Q) / Q) ^ 2
        = Y ^ 2 * ((1 + Real.log Q) ^ 2 / Q ^ 2) := by
          field_simp
      _ ≤ Y ^ 2 * (1 / Real.log N ^ A) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg Y)
          simpa [Q] using hlogbound
      _ = Y ^ 2 / Real.log N ^ A := by ring
  calc ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
          (unweightedCount N (localization N η) m : ℂ)‖ ^ 2
      ≤ (localization N η * (1 + Real.log (Real.log N ^ arcExponent η A)) /
          Real.log N ^ arcExponent η A) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ localization N η ^ 2 / Real.log N ^ A := hsquare
    _ = 1 * localization N η ^ 2 / Real.log N ^ A := by ring
private theorem window_card_F6357 (N η : ℝ) (hN : 1 ≤ N) (hη : 0 ≤ η) :
    ((window N η).card : ℝ) ≤ 2 * windowLength N η := by
  have hH : 1 ≤ windowLength N η := by
    unfold windowLength
    exact Real.one_le_rpow hN (by unfold lengthExponent; positivity)
  unfold window
  have hfilter :
      (((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).filter Even).card : ℝ) ≤
        ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) := by
    exact_mod_cast card_filter_le (Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊) Even
  have hinterval :
      ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) ≤
        windowLength N η + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : N ≤ N + windowLength N η))]
    have hu := Nat.floor_le (by linarith : 0 ≤ N + windowLength N η)
    have hl := Nat.lt_floor_add_one N
    linarith
  linarith
private theorem principal_completion_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  obtain ⟨C, N₀, hpoint⟩ := arc_completion_pointwise_F6357 η A hη hη₀ hA
  refine ⟨2 * C, max 1 N₀, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hR : 0 ≤ C * localization N η ^ 2 / Real.log N ^ A :=
    (sq_nonneg _).trans (hpoint N hNN₀ 0)
  calc _ ≤ ∑ _m ∈ window N η, C * localization N η ^ 2 / Real.log N ^ A :=
      sum_le_sum (fun m _ => hpoint N hNN₀ m)
    _ = ((window N η).card : ℝ) *
        (C * localization N η ^ 2 / Real.log N ^ A) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * windowLength N η) *
        (C * localization N η ^ 2 / Real.log N ^ A) :=
      mul_le_mul_of_nonneg_right (window_card_F6357 N η hN1 hη.le) hR
    _ = _ := by ring
private lemma summable_four_div_sq_primes6357 :
    Summable (fun p : Nat.Primes => 4 / (((p : ℕ) : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ => 4 / ((m : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.2 (by norm_num : (1 : ℕ) < 2)).mul_left 4
  change Summable (fun p : {p : ℕ // p.Prime} =>
    4 / (((p : ℕ) : ℝ) ^ 2))
  exact hnat.subtype (fun p : ℕ => p.Prime)
private lemma multipliable_decomp_factor6357 (m : ℕ) (hm : 0 < m) :
    Multipliable (fun p : Nat.Primes =>
      if (p : ℕ) ∣ m then (1 : ℝ) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have hf : (fun p : Nat.Primes =>
      if (p : ℕ) ∣ m then (1 : ℝ) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) =
      fun p : Nat.Primes =>
        1 + (if (p : ℕ) ∣ m then (0 : ℝ) else -(1 / (((p : ℕ) : ℝ) - 1) ^ 2)) := by
    funext p
    split_ifs <;> ring
  rw [hf]
  apply Real.multipliable_one_add_of_summable
  refine Summable.of_norm_bounded_eventually summable_four_div_sq_primes6357 ?_
  have hfin : {p : Nat.Primes | ¬ (m < (p : ℕ))}.Finite := by
    apply Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ)) _
      Subtype.val_injective.injOn
    apply (Set.finite_Iic m).subset
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hp
    exact hp
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  have hnd : ¬ (p : ℕ) ∣ m := fun h => absurd (Nat.le_of_dvd hm h) (by omega)
  rw [if_neg hnd, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith
private lemma decomp_singular_eq_Sing6357 (m : ℕ) (hm : 0 < m) (he : Even m) :
    LeanLab.Languasco2004.Decomp279a.singular m = LeanLab.Perelli1996.Sing m := by
  have h2dvd : 2 ∣ m := even_iff_two_dvd.mp he
  have hf_mult := multipliable_decomp_factor6357 m hm
  have hg_mult : Multipliable (fun p : Nat.Primes =>
      if (p : ℕ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
        else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    have h := LeanLab.Perelli1996.sing_multipliable (n := m) hm.ne'
    change Multipliable (fun p : {p : ℕ // p.Prime} =>
      if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1)
        else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2)
    have hfun : LeanLab.Perelli1996.singF m =
        (fun p : {p : ℕ // p.Prime} =>
          if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1)
            else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := rfl
    rwa [hfun] at h
  let e : m.primeFactors → Nat.Primes :=
    fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩
  have he_inj : Set.InjOn e (m.primeFactors.attach : Set m.primeFactors) := by
    intro x _ y _ hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  let S : Finset Nat.Primes := m.primeFactors.attach.image e
  let r : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1) else 1
  have hrS : ∀ p ∉ S, r p = 1 := by
    intro p hp
    simp only [r]
    split_ifs with hd
    · exfalso
      apply hp
      have hmem : (p : ℕ) ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩
      exact Finset.mem_image.mpr ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, rfl⟩
    · rfl
  have hr_mult : Multipliable r := multipliable_of_ne_finset_one hrS
  have htr : ∏' p, r p =
      ∏ p ∈ m.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [tprod_eq_prod hrS]
    simp only [S]
    rw [Finset.prod_image he_inj]
    rw [← Finset.prod_attach m.primeFactors (fun p : ℕ => 1 + 1 / ((p : ℝ) - 1))]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    simp only [r, e]
    rw [if_pos (Nat.dvd_of_mem_primeFactors x.2)]
  have hfg : (fun p : Nat.Primes =>
      if (p : ℕ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
        else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) =
      fun p : Nat.Primes =>
        (if (p : ℕ) ∣ m then (1 : ℝ) else
            1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) * r p := by
    funext p
    by_cases hp : (p : ℕ) ∣ m <;> simp [r, hp]
  have htg : ∏' p : Nat.Primes,
      (if (p : ℕ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
        else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) =
      ∏' p : Nat.Primes, (if (p : ℕ) ∣ m then (1 : ℝ) else
        1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) * r p :=
    tprod_congr (fun p => by
      by_cases hp : (p : ℕ) ∣ m <;> simp [r, hp])
  have hSing : LeanLab.Perelli1996.Sing m = ∏' p : Nat.Primes,
      (if (p : ℕ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
        else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    unfold LeanLab.Perelli1996.Sing
    rfl
  rw [hSing, htg, hf_mult.tprod_mul hr_mult, htr]
  unfold LeanLab.Languasco2004.Decomp279a.singular
  rfl
private lemma sum_Ioc_inv_cube_le6357 (M N : ℕ) (hM : 1 ≤ M) :
    (∑ q ∈ Finset.Ioc M N, ((q : ℝ) ^ 3)⁻¹) ≤ 1 / (2 * (M : ℝ) ^ 2) := by
  have hterm : ∀ q : ℕ, M < q →
      ((q : ℝ) ^ 3)⁻¹ ≤
        (1 / 2) * (((((q - 1 : ℕ)) : ℝ) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹) := by
    intro q hq
    have hq2 : 2 ≤ q := by omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hqm : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      linarith
    have hcast : (((q - 1 : ℕ)) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      ring
    rw [hcast]
    have hmain : ((q : ℝ) ^ 3)⁻¹ ≤
        (1 / 2) * ((((q : ℝ) - 1) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹) := by
      rw [show (1 / 2 : ℝ) * ((((q : ℝ) - 1) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹) =
          ((q : ℝ) ^ 2 - ((q : ℝ) - 1) ^ 2) /
            (2 * ((q : ℝ) - 1) ^ 2 * (q : ℝ) ^ 2) by
        field_simp]
      rw [show ((q : ℝ) ^ 3)⁻¹ = 1 / (q : ℝ) ^ 3 by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hqpos]
    exact hmain
  have htele : ∀ K : ℕ,
      (∑ q ∈ Finset.Ioc M (M + K),
        (((((q - 1 : ℕ)) : ℝ) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹)) =
        ((M : ℝ) ^ 2)⁻¹ - (((M + K : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [show M + (K + 1) = (M + K) + 1 by omega,
          Finset.sum_Ioc_succ_top (by omega), ih]
        have hsub : ((M + K + 1 - 1 : ℕ) : ℝ) = ((M + K : ℕ) : ℝ) := by
          rw [show M + K + 1 - 1 = M + K by omega]
        rw [hsub]
        have hsucc : ((M + K + 1 : ℕ) : ℝ) = ((M + K : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        rw [hsucc]
        have hx : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < M + K by omega)
        have hx' : (0 : ℝ) < ((M + K : ℕ) : ℝ) + 1 := by positivity
        field_simp
        ring
  by_cases hNM : N ≤ M
  · have hempty : Finset.Ioc M N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      rw [Finset.mem_Ioc] at hq
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  · have hNK : N = M + (N - M) := by omega
    rw [hNK]
    calc (∑ q ∈ Finset.Ioc M (M + (N - M)), ((q : ℝ) ^ 3)⁻¹)
        ≤ ∑ q ∈ Finset.Ioc M (M + (N - M)),
            (1 / 2) * (((((q - 1 : ℕ)) : ℝ) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_le_sum
          intro q hq
          exact hterm q (Finset.mem_Ioc.mp hq).1
      _ = (1 / 2) * ∑ q ∈ Finset.Ioc M (M + (N - M)),
            (((((q - 1 : ℕ)) : ℝ) ^ 2)⁻¹ - ((q : ℝ) ^ 2)⁻¹) := by
          rw [Finset.mul_sum]
      _ = (1 / 2) * (((M : ℝ) ^ 2)⁻¹ - (((M + (N - M) : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [htele (N - M)]
      _ ≤ 1 / (2 * (M : ℝ) ^ 2) := by
          have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
          have hsqpos : 0 ≤ (((M + (N - M) : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
          have hadd : (1 / 2 : ℝ) * (((M : ℝ) ^ 2)⁻¹ -
              (((M + (N - M) : ℕ) : ℝ) ^ 2)⁻¹) ≤
              (1 / 2) * ((M : ℝ) ^ 2)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            linarith
          calc (1 / 2 : ℝ) * (((M : ℝ) ^ 2)⁻¹ -
                (((M + (N - M) : ℕ) : ℝ) ^ 2)⁻¹)
              ≤ (1 / 2) * ((M : ℝ) ^ 2)⁻¹ := hadd
            _ = 1 / (2 * (M : ℝ) ^ 2) := by field_simp
private lemma sum_inv_phi_cube_le6357 (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) :
    (∑ q ∈ Finset.Ioc M R, 1 / (Nat.totient q : ℝ) ^ 3) ≤
      4 * (1 + Real.log (R : ℝ)) ^ 3 / (M : ℝ) ^ 2 := by
  have hterm : ∀ q ∈ Finset.Ioc M R,
      1 / (Nat.totient q : ℝ) ^ 3 ≤
        (8 * (1 + Real.log (R : ℝ)) ^ 3) * ((q : ℝ) ^ 3)⁻¹ := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    have hq1 : 1 ≤ q := by omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hφpos : (0 : ℝ) < Nat.totient q := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hqR : (q : ℝ) ≤ R := by exact_mod_cast hq.2
    have hratio := LeanLab.Perelli1996.TotientRatio320.ratio_le_log q (by omega : 0 < q)
    have hlog := Real.log_le_log hqpos hqR
    have hbase : (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 * (1 + Real.log (R : ℝ)) := by
      linarith
    have hcube : ((q : ℝ) / (Nat.totient q : ℝ)) ^ 3 ≤
        (2 * (1 + Real.log (R : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hbase 3
    have heq : 1 / (Nat.totient q : ℝ) ^ 3 =
        ((q : ℝ) / (Nat.totient q : ℝ)) ^ 3 * ((q : ℝ) ^ 3)⁻¹ := by
      field_simp [hqpos.ne', hφpos.ne']
    rw [heq]
    calc ((q : ℝ) / (Nat.totient q : ℝ)) ^ 3 * ((q : ℝ) ^ 3)⁻¹
        ≤ (2 * (1 + Real.log (R : ℝ))) ^ 3 * ((q : ℝ) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = (8 * (1 + Real.log (R : ℝ)) ^ 3) * ((q : ℝ) ^ 3)⁻¹ := by ring
  have hlogR : 0 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact Real.log_nonneg this
  calc (∑ q ∈ Finset.Ioc M R, 1 / (Nat.totient q : ℝ) ^ 3)
      ≤ ∑ q ∈ Finset.Ioc M R,
          (8 * (1 + Real.log (R : ℝ)) ^ 3) * ((q : ℝ) ^ 3)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (8 * (1 + Real.log (R : ℝ)) ^ 3) *
          ∑ q ∈ Finset.Ioc M R, ((q : ℝ) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (8 * (1 + Real.log (R : ℝ)) ^ 3) * (1 / (2 * (M : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (sum_Ioc_inv_cube_le6357 M R hM)
        positivity
    _ = 4 * (1 + Real.log (R : ℝ)) ^ 3 / (M : ℝ) ^ 2 := by
        field_simp
        ring
private lemma dualSum_farey_eq_coefficient6357 (M0 R : ℕ) (hM0 : 1 ≤ M0)
    (hM0R : M0 < R) (m : ℕ) :
    LeanLab.PNTPort.LargeSieve.dualSum
        ((LeanLab.PNTPort.LargeSieve.farey R).filter (fun p => M0 < p.1))
        LeanLab.PNTPort.LargeSieve.fareyPt
        (fun p : ℕ × ℕ => rationalWeight p.1 ^ 2) (m : ℤ) =
      ∑ q ∈ Finset.Ioc M0 R,
        LeanLab.Perelli1996.Series320.coefficient m q := by
  unfold LeanLab.PNTPort.LargeSieve.dualSum
  have hs_eq :
      ((LeanLab.PNTPort.LargeSieve.farey R).filter (fun p => M0 < p.1)) =
        ((Finset.Ioc M0 R) ×ˢ (Finset.range R)).filter
          (fun p : ℕ × ℕ => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) := by
    ext p
    rw [Finset.mem_filter, LeanLab.PNTPort.LargeSieve.mem_farey]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hq1, hqR, haq, hcop⟩, hM0q⟩
      exact ⟨⟨⟨by omega, hqR⟩, by omega⟩, haq, hcop⟩
    · rintro ⟨⟨⟨hM0q, hqR⟩, haqR⟩, haq, hcop⟩
      exact ⟨⟨by omega, hqR, haq, hcop⟩, hM0q⟩
  rw [hs_eq, Finset.sum_filter, Finset.sum_product]
  simp only [LeanLab.PNTPort.LargeSieve.fareyPt]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_Ioc] at hq
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfilter : (Finset.range R).filter (fun a => a < q ∧ Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, haq, hcop⟩; exact ⟨haq, hcop⟩
    · rintro ⟨haq, hcop⟩; exact ⟨by omega, haq, hcop⟩
  have hsum1 : (∑ a ∈ Finset.range R,
      (if a < q ∧ Nat.Coprime a q then
        rationalWeight q ^ 2 *
          LeanLab.PNTPort.LargeSieve.e (((m : ℤ) : ℝ) * ((a : ℝ) / (q : ℝ)))
        else 0)) =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        rationalWeight q ^ 2 *
          LeanLab.PNTPort.LargeSieve.e (((m : ℤ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    rw [← Finset.sum_filter, hfilter]
  rw [hsum1]
  have hram : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      LeanLab.PNTPort.LargeSieve.e (((m : ℤ) : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m := by
    unfold LeanLab.Perelli1996.Ramanujan103.ramanujanSum
    apply Finset.sum_congr rfl
    intro a ha
    rw [large_e_eq_phase6357, kernel_e_eq_phase6357]
    congr 1
    push_cast
    ring
  rw [← Finset.mul_sum, hram]
  unfold LeanLab.Perelli1996.Series320.coefficient rationalWeight
  rw [div_pow]
private lemma window_block_sum_le6357 (N η : ℝ) (M0 R : ℕ)
    (hN : 1 ≤ N) (hR : 2 ≤ R) (hM0 : 1 ≤ M0) (hM0R : M0 < R) :
    (∑ m ∈ window N η,
      ‖∑ q ∈ Finset.Ioc M0 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
    ≤ (((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) + 2 * (R : ℝ) ^ 2) *
        ∑ q ∈ Finset.Ioc M0 R, 1 / (Nat.totient q : ℝ) ^ 3 := by
  let Lb : ℕ := ⌊N + windowLength N η⌋₊ - ⌊N⌋₊
  let Mz : ℤ := (⌊N⌋₊ : ℤ)
  let s : Finset (ℕ × ℕ) :=
    (LeanLab.PNTPort.LargeSieve.farey R).filter (fun p => M0 < p.1)
  let b : ℕ × ℕ → ℂ := fun p => rationalWeight p.1 ^ 2
  have hs_spaced : LeanLab.PNTPort.LargeSieve.Spaced s
      LeanLab.PNTPort.LargeSieve.fareyPt (1 / (R : ℝ) ^ 2) := by
    intro r hr r' hr' hne
    have hr0 : r ∈ LeanLab.PNTPort.LargeSieve.farey R :=
      (Finset.mem_filter.mp hr).1
    have hr0' : r' ∈ LeanLab.PNTPort.LargeSieve.farey R :=
      (Finset.mem_filter.mp hr').1
    exact LeanLab.PNTPort.LargeSieve.farey_spaced R r hr0 r' hr0' hne
  have hdual := LeanLab.PNTPort.LargeSieve.dual_large_sieve
    (by positivity : (0 : ℝ) < 1 / (R : ℝ) ^ 2) hs_spaced b Mz Lb
  have hHnonneg : 0 ≤ windowLength N η := by
    unfold windowLength
    exact Real.rpow_nonneg (by linarith) _
  have hfloorle : ⌊N⌋₊ ≤ ⌊N + windowLength N η⌋₊ :=
    Nat.floor_mono (by linarith)
  have himg_sub : (window N η).image (fun m : ℕ => (m : ℤ)) ⊆
      Finset.Ioc Mz (Mz + (Lb : ℤ)) := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    unfold window at hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨hmIoc, -⟩ := hm
    rw [Finset.mem_Ioc]
    have hLb : Mz + (Lb : ℤ) = (⌊N + windowLength N η⌋₊ : ℤ) := by
      dsimp [Mz, Lb]
      omega
    rw [hLb]
    constructor
    · dsimp [Mz]; exact_mod_cast hmIoc.1
    · exact_mod_cast hmIoc.2
  have hsum_image : (∑ z ∈ (window N η).image (fun m : ℕ => (m : ℤ)),
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b z‖ ^ 2) =
      ∑ m ∈ window N η,
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b (m : ℤ)‖ ^ 2 := by
    apply Finset.sum_image
    intro a _ b' _ h
    exact Nat.cast_injective h
  have hsumwin : (∑ m ∈ window N η,
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b (m : ℤ)‖ ^ 2) ≤
      ∑ n ∈ Finset.Ioc Mz (Mz + (Lb : ℤ)),
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b n‖ ^ 2 := by
    rw [← hsum_image]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun n _ _ => by positivity)
  have hdual' : (∑ n ∈ Finset.Ioc Mz (Mz + (Lb : ℤ)),
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b n‖ ^ 2) ≤
      ((Lb : ℝ) + 2 * (R : ℝ) ^ 2) * ∑ p ∈ s, ‖b p‖ ^ 2 := by
    have h := hdual
    rwa [show (2 : ℝ) / (1 / (R : ℝ) ^ 2) = 2 * (R : ℝ) ^ 2 by field_simp] at h
  have hbsum : (∑ p ∈ s, ‖b p‖ ^ 2) ≤
      ∑ q ∈ Finset.Ioc M0 R, 1 / (Nat.totient q : ℝ) ^ 3 := by
    have hs_eq : s =
        ((Finset.Ioc M0 R) ×ˢ (Finset.range R)).filter
          (fun p : ℕ × ℕ => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) := by
      ext p
      dsimp [s]
      rw [Finset.mem_filter, LeanLab.PNTPort.LargeSieve.mem_farey]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hq1, hqR, haq, hcop⟩, hM0q⟩
        exact ⟨⟨⟨by omega, hqR⟩, by omega⟩, haq, hcop⟩
      · rintro ⟨⟨⟨hM0q, hqR⟩, haqR⟩, haq, hcop⟩
        exact ⟨⟨by omega, hqR, haq, hcop⟩, hM0q⟩
    rw [hs_eq, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.mem_Ioc] at hq
    have hfilter : (Finset.range R).filter (fun a => a < q ∧ Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, haq, hcop⟩; exact ⟨haq, hcop⟩
      · rintro ⟨haq, hcop⟩; exact ⟨by omega, haq, hcop⟩
    have hinner : (∑ a ∈ Finset.range R,
        (if a < q ∧ Nat.Coprime a q then ‖b (q, a)‖ ^ 2 else 0)) =
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖rationalWeight q ^ 2‖ ^ 2 := by
      rw [← Finset.sum_filter, hfilter]
    rw [hinner]
    have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card =
        Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      apply Finset.filter_congr
      intro a _
      exact Nat.coprime_comm
    have hq1 : 1 ≤ q := by omega
    have hnrm := rationalWeight_sq_norm_le6357 hq1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
    have hφpos : (0 : ℝ) < Nat.totient q := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖rationalWeight q ^ 2‖ ^ 2)
        = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
            ‖rationalWeight q ^ 2‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient q : ℝ) * ‖rationalWeight q ^ 2‖ ^ 2 := by rw [hcard]
      _ ≤ (Nat.totient q : ℝ) * (1 / (Nat.totient q : ℝ) ^ 2) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (Nat.totient q : ℝ) ^ 3 := by
          field_simp
  have hwin_eq : (∑ m ∈ window N η,
        ‖∑ q ∈ Finset.Ioc M0 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) =
      ∑ m ∈ window N η,
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b (m : ℤ)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [← dualSum_farey_eq_coefficient6357 M0 R hM0 hM0R m]
  rw [hwin_eq]
  calc (∑ m ∈ window N η,
        ‖LeanLab.PNTPort.LargeSieve.dualSum s
          LeanLab.PNTPort.LargeSieve.fareyPt b (m : ℤ)‖ ^ 2)
      ≤ ∑ n ∈ Finset.Ioc Mz (Mz + (Lb : ℤ)),
          ‖LeanLab.PNTPort.LargeSieve.dualSum s
            LeanLab.PNTPort.LargeSieve.fareyPt b n‖ ^ 2 := hsumwin
    _ ≤ ((Lb : ℝ) + 2 * (R : ℝ) ^ 2) * ∑ p ∈ s, ‖b p‖ ^ 2 := hdual'
    _ ≤ ((Lb : ℝ) + 2 * (R : ℝ) ^ 2) *
          ∑ q ∈ Finset.Ioc M0 R, 1 / (Nat.totient q : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hbsum (by positivity)
private lemma two_B_ge6_6357 (η A : ℝ) (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    A + 6 ≤ 2 * arcExponent η A := by
  have hB : 36 ≤ 3 / η := by
    rw [le_div_iff₀ hη]
    nlinarith
  have hpos : 0 ≤ 2 * A + 25 := by linarith
  have hB' : 36 * (2 * A + 25) ≤ arcExponent η A := by
    unfold arcExponent
    calc 36 * (2 * A + 25) ≤ (3 / η) * (2 * A + 25) :=
          mul_le_mul_of_nonneg_right hB hpos
      _ = 3 / η * (2 * A + 25) := rfl
  nlinarith
private lemma logQ_cube_bound6357 (L B A : ℝ) (hL : 1 ≤ L) (hB : 0 < B) (hA : 0 < A)
    (hAB : A + 6 ≤ 2 * B) (hLbig : (1 + B) ^ 4 ≤ L) :
    (1 + Real.log (L ^ B)) ^ 3 / (L ^ B) ^ 2 ≤ 1 / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hQpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hlogQ : Real.log (L ^ B) = B * Real.log L := by rw [Real.log_rpow hL0]
  have hlogL_le : Real.log L ≤ L := by
    have := Real.log_le_self hL0.le
    linarith
  have h1B : 1 + Real.log (L ^ B) ≤ (1 + B) * L := by
    rw [hlogQ]
    have hB0 : 0 ≤ B := hB.le
    have h2 : B * Real.log L ≤ B * L := mul_le_mul_of_nonneg_left hlogL_le hB0
    have h3 : (1 : ℝ) ≤ L := hL
    calc 1 + B * Real.log L ≤ 1 + B * L := by linarith
      _ ≤ L + B * L := by linarith
      _ = (1 + B) * L := by ring
  have h1Bpos : 0 ≤ 1 + Real.log (L ^ B) := by
    have h2 : 0 ≤ Real.log (L ^ B) := by
      rw [hlogQ]
      exact mul_nonneg hB.le (Real.log_nonneg hL)
    linarith
  have hcube : (1 + Real.log (L ^ B)) ^ 3 ≤ (1 + B) ^ 3 * L ^ 3 := by
    have h3 := pow_le_pow_left₀ h1Bpos h1B 3
    calc (1 + Real.log (L ^ B)) ^ 3 ≤ ((1 + B) * L) ^ 3 := h3
      _ = (1 + B) ^ 3 * L ^ 3 := by ring
  have hB3 : (1 + B) ^ 3 ≤ L := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h2 : (1 + B) ^ 3 ≤ (1 + B) ^ 4 := by
      calc (1 + B) ^ 3 = (1 + B) ^ 3 * 1 := by ring
        _ ≤ (1 + B) ^ 3 * (1 + B) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 + B) ^ 4 := by ring
    linarith
  have hcube2 : (1 + Real.log (L ^ B)) ^ 3 ≤ L ^ 4 := by
    calc (1 + Real.log (L ^ B)) ^ 3 ≤ (1 + B) ^ 3 * L ^ 3 := hcube
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right hB3 (by positivity)
      _ = L ^ 4 := by ring
  have hA4 : A + 4 ≤ 2 * B := by linarith
  have hexp : L ^ A * L ^ 4 ≤ (L ^ B) ^ 2 := by
    have h4 : L ^ (4 : ℝ) = L ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc L ^ A * L ^ 4 = L ^ A * L ^ (4 : ℝ) := by rw [h4]
      _ = L ^ (A + 4) := by rw [← Real.rpow_add hL0]
      _ ≤ L ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le hL hA4
      _ = (L ^ B) ^ 2 := by
          rw [sq, ← Real.rpow_add hL0]
          congr 1; ring
  rw [div_le_div_iff₀ (sq_pos_of_pos hQpos) (Real.rpow_pos_of_pos hL0 A)]
  calc (1 + Real.log (L ^ B)) ^ 3 * L ^ A
      ≤ L ^ 4 * L ^ A := mul_le_mul_of_nonneg_right hcube2 (Real.rpow_nonneg hL0.le A)
    _ = L ^ A * L ^ 4 := by ring
    _ ≤ (L ^ B) ^ 2 := hexp
    _ = 1 * (L ^ B) ^ 2 := by ring
private lemma le_two_pow_of_log_div6357 (T J : ℕ) (hT : 0 < T)
    (hJ : Real.log (T : ℝ) / Real.log 2 < (J : ℝ)) :
    (T : ℝ) ≤ (2 : ℝ) ^ J := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : Real.log (T : ℝ) < Real.log 2 * (J : ℝ) := by
    have h := (div_lt_iff₀ hlog2).mp hJ
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hpow : (2 : ℝ) ^ J = Real.exp (Real.log 2 * (J : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) J,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (T : ℝ) = Real.exp (Real.log (T : ℝ)) := (Real.exp_log hTpos).symm
    _ ≤ Real.exp (Real.log 2 * (J : ℝ)) := Real.exp_le_exp.mpr hmul.le
    _ = (2 : ℝ) ^ J := hpow.symm
private lemma two_pow_le_two_mul6357 (T J : ℕ) (hT : 0 < T)
    (hJ : J = Nat.floor (Real.log (T : ℝ) / Real.log 2) + 1) :
    (2 : ℝ) ^ J ≤ 2 * (T : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hnonneg : 0 ≤ Real.log (T : ℝ) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by exact_mod_cast hT)
  have hfloor : (Nat.floor (Real.log (T : ℝ) / Real.log 2) : ℝ) ≤
      Real.log (T : ℝ) / Real.log 2 := Nat.floor_le hnonneg
  have hle : (Nat.floor (Real.log (T : ℝ) / Real.log 2) : ℝ) * Real.log 2 ≤
      Real.log (T : ℝ) := by
    have := mul_le_mul_of_nonneg_right hfloor hlog2.le
    rwa [div_mul_cancel₀ _ hlog2.ne'] at this
  have hJge : 1 ≤ J := by rw [hJ]; omega
  obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hJ'val : J' = Nat.floor (Real.log (T : ℝ) / Real.log 2) := by omega
  have hpow : (2 : ℝ) ^ J = 2 * (2 : ℝ) ^ J' := by
    rw [hJ', pow_succ]; ring
  have hexp : (2 : ℝ) ^ J' ≤ (T : ℝ) := by
    have hpow' : (2 : ℝ) ^ J' = Real.exp (Real.log 2 * (J' : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) J',
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hpow']
    calc Real.exp (Real.log 2 * (J' : ℝ))
        ≤ Real.exp (Real.log (T : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [hJ'val, mul_comm]; exact hle)
      _ = (T : ℝ) := Real.exp_log hTpos
  rw [hpow]
  linarith
private lemma sum_Ioc_dyadic6357 (Q J : ℕ) (f : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc Q (Q * 2 ^ J), f q) =
      ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Ioc (Q * 2 ^ j) (Q * 2 ^ (j + 1)), f q := by
  induction J with
  | zero => simp
  | succ J ih =>
      have h2 : Q * 2 ^ (J + 1) = Q * 2 ^ J + Q * 2 ^ J := by
        rw [pow_succ]; ring
      have hle1 : Q ≤ Q * 2 ^ J := by
        have h : 1 ≤ 2 ^ J := Nat.one_le_two_pow
        nlinarith
      have hle2 : Q * 2 ^ J ≤ Q * 2 ^ J + Q * 2 ^ J := by omega
      have hunion : Finset.Ioc Q (Q * 2 ^ J + Q * 2 ^ J) =
          Finset.Ioc Q (Q * 2 ^ J) ∪
            Finset.Ioc (Q * 2 ^ J) (Q * 2 ^ J + Q * 2 ^ J) :=
        (Finset.Ioc_union_Ioc_eq_Ioc hle1 hle2).symm
      have hdisj : Disjoint (Finset.Ioc Q (Q * 2 ^ J))
          (Finset.Ioc (Q * 2 ^ J) (Q * 2 ^ J + Q * 2 ^ J)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_Ioc] at hx hx'
        omega
      rw [h2, hunion, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
      congr 1
      rw [h2]
private lemma window_block_bound6357 (N η : ℝ) (hN : 1 ≤ N) (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ window N η,
      ‖∑ q ∈ Finset.Ioc M (2 * M),
        LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
    ≤ 4 * (((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log (2 * (M : ℝ))) ^ 3 / (M : ℝ) ^ 2
      + 32 * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hR2 : 2 ≤ 2 * M := by omega
  have hMR : M < 2 * M := by omega
  have h := window_block_sum_le6357 N η M (2 * M) hN hR2 hM hMR
  have hcast : (((2 * M : ℕ)) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast] at h
  have hsum := sum_inv_phi_cube_le6357 M (2 * M) hM (by omega : 1 ≤ 2 * M)
  rw [hcast] at hsum
  have hcoef0 : 0 ≤ (((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) +
      2 * (2 * (M : ℝ)) ^ 2) := by positivity
  calc (∑ m ∈ window N η,
        ‖∑ q ∈ Finset.Ioc M (2 * M),
          LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
      ≤ ((((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) +
          2 * (2 * (M : ℝ)) ^ 2) *
          ∑ q ∈ Finset.Ioc M (2 * M), 1 / (Nat.totient q : ℝ) ^ 3) := h
    _ ≤ ((((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) +
          2 * (2 * (M : ℝ)) ^ 2) *
          (4 * (1 + Real.log (2 * (M : ℝ))) ^ 3 / (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hcoef0
    _ = 4 * (((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log (2 * (M : ℝ))) ^ 3 / (M : ℝ) ^ 2
        + 32 * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
        field_simp [hMpos.ne']
        ring
private lemma norm_sum_sq_le_card_mul6357 (J : ℕ) (g : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range J, g j‖ ^ 2 ≤
      (J : ℝ) * ∑ j ∈ Finset.range J, ‖g j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ Finset.range J, g j‖ ≤ ∑ j ∈ Finset.range J, ‖g j‖ :=
    norm_sum_le _ _
  have h2 : (∑ j ∈ Finset.range J, ‖g j‖) ^ 2 ≤
      ((Finset.range J).card : ℝ) * ∑ j ∈ Finset.range J, ‖g j‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun j => ‖g j‖)
  rw [Finset.card_range] at h2
  calc ‖∑ j ∈ Finset.range J, g j‖ ^ 2
      ≤ (∑ j ∈ Finset.range J, ‖g j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J, ‖g j‖ ^ 2 := h2
private lemma card_divisors_le_self6357 (m : ℕ) (hm : 0 < m) :
    m.divisors.card ≤ m := by
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    have hdvd := Nat.dvd_of_mem_divisors hd
    refine ⟨?_, Nat.le_of_dvd hm hdvd⟩
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0
      simp at hdvd
      omega
    · exact hpos
  calc m.divisors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
    _ = m := by rw [Nat.card_Icc]; omega
private lemma weight_sq_bound6357 {m : ℕ} {N : ℝ}
    (hm : 0 < m) (hmN : (m : ℝ) ≤ 2 * N) (hN : 1 ≤ N) :
    ((m : ℝ) * m.divisors.card / m.totient) ^ 2 ≤
      16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2 := by
  have hφpos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hratio := LeanLab.Perelli1996.TotientRatio320.ratio_le_log m hm
  have htau : (m.divisors.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast card_divisors_le_self6357 m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm : Real.log (m : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log hmpos hmN
  have hratio2 : (m : ℝ) / (Nat.totient m : ℝ) ≤ 2 * (1 + Real.log (2 * N)) := by
    have := hratio
    linarith
  have h1log : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hw : (m : ℝ) * (m.divisors.card : ℝ) / (Nat.totient m : ℝ) ≤
      4 * N * (1 + Real.log (2 * N)) := by
    have heq : (m : ℝ) * (m.divisors.card : ℝ) / (Nat.totient m : ℝ) =
        ((m : ℝ) / (Nat.totient m : ℝ)) * (m.divisors.card : ℝ) := by
      field_simp [hφpos.ne']
    rw [heq]
    have h1 : ((m : ℝ) / (Nat.totient m : ℝ)) * (m.divisors.card : ℝ) ≤
        (2 * (1 + Real.log (2 * N))) * (m : ℝ) :=
      mul_le_mul hratio2 htau (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * (1 + Real.log (2 * N))) * (m : ℝ) ≤
        (2 * (1 + Real.log (2 * N))) * (2 * N) :=
      mul_le_mul_of_nonneg_left hmN (by positivity)
    nlinarith [h1, h2]
  have hsq := pow_le_pow_left₀
    (by positivity : 0 ≤ (m : ℝ) * (m.divisors.card : ℝ) / (Nat.totient m : ℝ)) hw 2
  calc ((m : ℝ) * m.divisors.card / m.totient) ^ 2
      ≤ (4 * N * (1 + Real.log (2 * N))) ^ 2 := hsq
    _ = 16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2 := by ring
private lemma window_floor_len_le6357 (N η : ℝ) (hN : 1 ≤ N) (hη : 0 ≤ η) :
    ((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 * windowLength N η := by
  have hH : 1 ≤ windowLength N η := by
    unfold windowLength
    exact Real.one_le_rpow hN (by unfold lengthExponent; positivity)
  have hfloorle : ⌊N⌋₊ ≤ ⌊N + windowLength N η⌋₊ :=
    Nat.floor_mono (by linarith)
  rw [Nat.cast_sub hfloorle]
  have hu : (⌊N + windowLength N η⌋₊ : ℝ) ≤ N + windowLength N η :=
    Nat.floor_le (by linarith)
  have hl : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  linarith
private lemma window_mem6357 {N η : ℝ} {m : ℕ} (hm : m ∈ window N η) :
    ⌊N⌋₊ < m ∧ m ≤ ⌊N + windowLength N η⌋₊ ∧ Even m := by
  unfold window at hm
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩
private lemma window_pos6357 {N η : ℝ} {m : ℕ} (hm : m ∈ window N η)
    (hN : 2 ≤ N) : 0 < m := by
  obtain ⟨h1, _, _⟩ := window_mem6357 hm
  have hfloor : 1 ≤ ⌊N⌋₊ := (Nat.one_le_floor_iff N).mpr (by linarith)
  omega
private lemma window_le_two_mul6357 {N η : ℝ} {m : ℕ} (hm : m ∈ window N η)
    (hN : 1 ≤ N) (hη : 0 < η) (hη₀ : η < 1 / 12) : (m : ℝ) ≤ 2 * N := by
  obtain ⟨_, h2, _⟩ := window_mem6357 hm
  have hlen : lengthExponent η ≤ 1 := by
    unfold lengthExponent
    have h1 : 7 / 12 + η ≤ 2 / 3 := by linarith
    have h2' : 1 / 3 + η ≤ 5 / 12 := by linarith
    have hpos1 : 0 ≤ 7 / 12 + η := by linarith
    have hpos2 : 0 ≤ 1 / 3 + η := by linarith
    calc (7 / 12 + η) * (1 / 3 + η) ≤ (2 / 3) * (5 / 12) :=
          mul_le_mul h1 h2' hpos2 (by norm_num)
      _ ≤ 1 := by norm_num
  have hwle : windowLength N η ≤ N := by
    unfold windowLength
    calc N ^ lengthExponent η ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN hlen
      _ = N := Real.rpow_one N
  have hw0 : 0 ≤ windowLength N η := by
    unfold windowLength
    exact Real.rpow_nonneg (by linarith) _
  have h2R : (m : ℝ) ≤ (⌊N + windowLength N η⌋₊ : ℝ) := by exact_mod_cast h2
  have hfloor : (⌊N + windowLength N η⌋₊ : ℝ) ≤ N + windowLength N η :=
    Nat.floor_le (by linarith)
  linarith
set_option maxHeartbeats 1000000
private theorem singular_tail_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖(∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) -
          (Decomp279a.singular m : ℂ)‖ ^ 2 ≤
        C * windowLength N η / Real.log N ^ A := by
  obtain ⟨K, hKpos, htail⟩ := LeanLab.Perelli1996.Series320.partial_tail
  set B : ℝ := arcExponent η A with hBdef
  have hBpos : 0 < B := by rw [hBdef]; unfold arcExponent; positivity
  have hAB : A + 6 ≤ 2 * B := by rw [hBdef]; exact two_B_ge6_6357 η A hη hη₀ hA
  have hAc7 : 1 ≤ 2 * B - A - 5 := by linarith
  have hlenpos : 0 < lengthExponent η := by unfold lengthExponent; positivity
  have hC0pos : 0 < 3200 * (B + 11) ^ 3 + 1 := by positivity
  have hEv1 : ∀ᶠ N : ℝ in Filter.atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  have hEv2 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.exp (10000 * (B + 11) ^ 4 + 2) ≤ N := Filter.eventually_ge_atTop _
  have hEv3 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log N ^ (A / 2 + 1) ≤ (1 / (2 * (8 * K + 8) + 1)) * N := by
    have hO := (isLittleO_log_rpow_rpow_atTop (A / 2 + 1)
      (by norm_num : (0 : ℝ) < 1)).bound
      (by positivity : (0 : ℝ) < 1 / (2 * (8 * K + 8) + 1))
    filter_upwards [hO, Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ (1 : ℝ)),
      Real.rpow_one] at hN
    exact hN
  have hEv4 : ∀ᶠ N : ℝ in Filter.atTop,
      (3200 * (B + 11) ^ 3 + 1) * Real.log N ^ (A + 5) ≤ windowLength N η := by
    have hc : (0 : ℝ) < 1 / (3200 * (B + 11) ^ 3 + 1) := by positivity
    have hO := (isLittleO_log_rpow_rpow_atTop (A + 5)
      (by positivity : (0 : ℝ) < lengthExponent η / 2)).bound hc
    filter_upwards [hO, Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ (lengthExponent η / 2))] at hN
    have hstep : N ^ (lengthExponent η / 2) ≤ windowLength N η := by
      unfold windowLength
      calc N ^ (lengthExponent η / 2) ≤ N ^ lengthExponent η :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N ^ lengthExponent η := rfl
    have h1 := mul_le_mul_of_nonneg_left hN hC0pos.le
    have h2 : (3200 * (B + 11) ^ 3 + 1) *
        (1 / (3200 * (B + 11) ^ 3 + 1) * N ^ (lengthExponent η / 2)) =
        N ^ (lengthExponent η / 2) := by
      field_simp
    rw [h2] at h1
    exact h1.trans hstep
  have hev := hEv1.and (hEv2.and (hEv3.and hEv4))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨6, max N₀ 1, ?_⟩
  intro N hN
  have hNbig : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hN2, hExp, hXle0, hH5_0⟩ := hN₀ N hNbig
  set L : ℝ := Real.log N with hLdef
  set Q : ℝ := L ^ B with hQdef
  set Qn : ℕ := ⌊Q⌋₊ with hQndef
  set X : ℝ := (8 * K + 8) * N * (1 + Real.log (2 * N)) * L ^ (A / 2) with hXdef
  set T : ℕ := ⌊X⌋₊ + 1 with hTdef
  set c2 : ℝ := Real.log (T : ℝ) / Real.log 2 with hc2def
  set J : ℕ := ⌊c2⌋₊ + 1 with hJdef
  set R : ℕ := Qn * 2 ^ J with hRdef
  have hXle : L ^ (A / 2 + 1) ≤ (1 / (2 * (8 * K + 8) + 1)) * N := by
    simpa [hLdef] using hXle0
  have hH5 : (3200 * (B + 11) ^ 3 + 1) * L ^ (A + 5) ≤ windowLength N η := by
    simpa [hLdef] using hH5_0
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLge : 10000 * (B + 11) ^ 4 + 2 ≤ L := by
    rw [hLdef]
    have := Real.log_le_log (Real.exp_pos (10000 * (B + 11) ^ 4 + 2)) hExp
    simpa using this
  have hL1 : 1 ≤ L := by
    have hB0 : 0 ≤ B := hBpos.le
    have h11 : 1 ≤ B + 11 := by linarith
    have h4 : 1 ≤ (B + 11) ^ 4 := by
      calc (1 : ℝ) = 1 ^ 4 := by norm_num
        _ ≤ (B + 11) ^ 4 := pow_le_pow_left₀ (by norm_num) h11 4
    nlinarith
  have hL2 : 2 ≤ L := by
    have hB0 : 0 ≤ B := hBpos.le
    have h11 : 1 ≤ B + 11 := by linarith
    have h4 : 1 ≤ (B + 11) ^ 4 := by
      calc (1 : ℝ) = 1 ^ 4 := by norm_num
        _ ≤ (B + 11) ^ 4 := pow_le_pow_left₀ (by norm_num) h11 4
    nlinarith
  have hL0 : 0 < L := by linarith
  have hwlen_ge1 : 1 ≤ windowLength N η := by
    unfold windowLength
    exact Real.one_le_rpow hN1 hlenpos.le
  have hwlen_nonneg : 0 ≤ windowLength N η := by linarith
  have hlog2N_nonneg : 0 ≤ 1 + Real.log (2 * N) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * N)
    linarith
  have hLbig : (1 + B) ^ 4 ≤ L := by
    have hB0 : 0 ≤ B := hBpos.le
    have hle : (1 + B) ^ 4 ≤ (B + 11) ^ 4 := by
      apply pow_le_pow_left₀ (by linarith)
      linarith
    nlinarith [hLge, hle]
  have hC0le : 3200 * (B + 11) ^ 3 + 1 ≤ L := by
    have hB0 : 0 ≤ B := hBpos.le
    have h11 : (11 : ℝ) ≤ B + 11 := by linarith
    have h3pos : 0 ≤ (B + 11) ^ 3 := by positivity
    have h4eq : (B + 11) ^ 4 = (B + 11) ^ 3 * (B + 11) := by ring
    have h3le : 3200 * (B + 11) ^ 3 + 1 ≤ 10000 * (B + 11) ^ 4 + 2 := by
      rw [h4eq]
      nlinarith [h3pos, mul_nonneg h3pos (by linarith : (0 : ℝ) ≤ B)]
    linarith
  have hBge1 : 1 ≤ B := by linarith
  have hQpos : 0 < Q := by rw [hQdef]; exact Real.rpow_pos_of_pos hL0 B
  have hQge2 : 2 ≤ Q := by
    rw [hQdef]
    calc (2 : ℝ) ≤ L := hL2
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 hBge1
  have hQn1 : 1 ≤ Qn := by
    rw [hQndef]
    exact (Nat.one_le_floor_iff Q).mpr (by linarith)
  have hQn_le_Q : (Qn : ℝ) ≤ Q := by
    rw [hQndef]; exact Nat.floor_le (by positivity)
  have hQn_ge_half : Q / 2 ≤ (Qn : ℝ) := by
    rw [hQndef]
    have hlt := Nat.lt_floor_add_one Q
    linarith
  have hQn_posR : (0 : ℝ) < (Qn : ℝ) := by exact_mod_cast hQn1
  have hQn_ge1R : (1 : ℝ) ≤ (Qn : ℝ) := by exact_mod_cast hQn1
  have hXgt : 0 < X := by
    rw [hXdef]
    have hK8 : 0 < 8 * K + 8 := by linarith
    have hlogpos : 0 < 1 + Real.log (2 * N) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * N)
      linarith
    have hNpos : 0 < N := by linarith
    have hLpowpos : 0 < L ^ (A / 2) := Real.rpow_pos_of_pos hL0 _
    positivity
  have hXpos : 0 ≤ X := hXgt.le
  have hTX : X ≤ (T : ℝ) := by
    rw [hTdef]
    have h := Nat.lt_floor_add_one X
    push_cast
    linarith
  have hTpos : 0 < T := by
    rw [hTdef]
    have hfl : 0 ≤ ⌊X⌋₊ := Nat.zero_le _
    omega
  have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hXle_N2 : X ≤ N ^ 2 := by
    rw [hXdef]
    have hlog2N : 1 + Real.log (2 * N) ≤ 2 * L := by
      have hNne : N ≠ 0 := by linarith
      have hmul : Real.log (2 * N) = Real.log 2 + Real.log N := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNne]
      rw [hLdef]
      linarith
    have hLpow_mul : L ^ (A / 2) * L = L ^ (A / 2 + 1) := by
      calc L ^ (A / 2) * L = L ^ (A / 2) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (A / 2 + 1) := by rw [← Real.rpow_add hL0]
    have hK8 : 0 ≤ 8 * K + 8 := by linarith
    have hN0 : 0 ≤ N := by linarith
    have hLpow0 : 0 ≤ L ^ (A / 2) := Real.rpow_nonneg hL0.le _
    have hstep1 : (8 * K + 8) * N * (1 + Real.log (2 * N)) ≤
        (8 * K + 8) * N * (2 * L) :=
      mul_le_mul_of_nonneg_left hlog2N (mul_nonneg hK8 hN0)
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hLpow0
    calc (8 * K + 8) * N * (1 + Real.log (2 * N)) * L ^ (A / 2)
        ≤ (8 * K + 8) * N * (2 * L) * L ^ (A / 2) := hstep2
      _ = 2 * (8 * K + 8) * N * (L ^ (A / 2) * L) := by ring
      _ = 2 * (8 * K + 8) * N * L ^ (A / 2 + 1) := by rw [hLpow_mul]
      _ ≤ 2 * (8 * K + 8) * N * ((1 / (2 * (8 * K + 8) + 1)) * N) := by
          apply mul_le_mul_of_nonneg_left hXle
          positivity
      _ ≤ N ^ 2 := by
          have hden : 0 < 2 * (8 * K + 8) + 1 := by positivity
          have hfrac : 2 * (8 * K + 8) / (2 * (8 * K + 8) + 1) ≤ 1 := by
            rw [div_le_one hden]; linarith
          have heq : 2 * (8 * K + 8) * N * ((1 / (2 * (8 * K + 8) + 1)) * N) =
              (2 * (8 * K + 8) / (2 * (8 * K + 8) + 1)) * N ^ 2 := by
            field_simp [hden.ne']
          rw [heq]
          calc (2 * (8 * K + 8) / (2 * (8 * K + 8) + 1)) * N ^ 2
              ≤ 1 * N ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg N)
            _ = N ^ 2 := by ring
  have hTle : (T : ℝ) ≤ 2 * N ^ 2 := by
    rw [hTdef]
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos
    have hNsq : (1 : ℝ) ≤ N ^ 2 := by nlinarith [hN1]
    push_cast
    linarith
  have hTlog : Real.log (T : ℝ) ≤ 3 * L := by
    have hle := Real.log_le_log hTposR hTle
    have harg : Real.log (2 * N ^ 2) ≤ 3 * L := by
      have hNne : N ≠ 0 := by linarith
      have h1 : Real.log (2 * N ^ 2) = Real.log 2 + (Real.log N + Real.log N) := by
        rw [show (2 : ℝ) * N ^ 2 = 2 * (N * N) by ring,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : N * N ≠ 0),
          Real.log_mul hNne hNne]
      rw [h1, hLdef]
      linarith
    linarith
  have hTlog_nonneg : 0 ≤ Real.log (T : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hTpos)
  have hc2_nonneg : 0 ≤ c2 := by
    rw [hc2def]
    exact div_nonneg hTlog_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hJlt : c2 < (J : ℝ) := by
    rw [hJdef]
    push_cast
    exact Nat.lt_floor_add_one c2
  have hlogT_div : Real.log (T : ℝ) / Real.log 2 < (J : ℝ) := by
    rw [← hc2def]; exact hJlt
  have hT_le_pow2 : (T : ℝ) ≤ (2 : ℝ) ^ J :=
    le_two_pow_of_log_div6357 T J hTpos hlogT_div
  have hJle : (J : ℝ) ≤ 10 * L := by
    rw [hJdef]
    have hfl : (⌊c2⌋₊ : ℝ) ≤ c2 := Nat.floor_le hc2_nonneg
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hc2le : c2 ≤ 6 * L := by
      rw [hc2def]
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      rw [div_le_iff₀ hlog2pos]
      calc Real.log (T : ℝ) ≤ 3 * L := hTlog
        _ = 6 * L * (1 / 2) := by ring
        _ ≤ 6 * L * Real.log 2 := by
            apply mul_le_mul_of_nonneg_left hlog2_ge
            positivity
    push_cast
    linarith only [hfl, hc2le, hL1]
  have hRT : (T : ℝ) ≤ (R : ℝ) := by
    have hpowpos : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
    have h1 : (2 : ℝ) ^ J ≤ (Qn : ℝ) * (2 : ℝ) ^ J := by
      have := mul_le_mul_of_nonneg_right hQn_ge1R hpowpos
      simpa using this
    have h2 : (Qn : ℝ) * (2 : ℝ) ^ J = (R : ℝ) := by
      rw [hRdef]
      push_cast
      ring
    rw [← h2]
    exact le_trans hT_le_pow2 h1
  have hR1 : 1 ≤ (R : ℝ) := le_trans (by exact_mod_cast hTpos) hRT
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1
  have hQnR : Qn ≤ R := by
    rw [hRdef]
    have hpow : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    calc Qn = Qn * 1 := by ring
      _ ≤ Qn * 2 ^ J := Nat.mul_le_mul_left Qn hpow
  have hRlog : 1 + Real.log (R : ℝ) ≤ (B + 11) * L := by
    have hR_le_Q : (R : ℝ) ≤ Q * (2 : ℝ) ^ J := by
      rw [hRdef]
      push_cast
      exact mul_le_mul_of_nonneg_right hQn_le_Q (by positivity)
    have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log (Q * (2 : ℝ) ^ J) :=
      Real.log_le_log hRpos hR_le_Q
    have hlogmul : Real.log (Q * (2 : ℝ) ^ J) =
        Real.log Q + Real.log ((2 : ℝ) ^ J) :=
      Real.log_mul hQpos.ne' h2Jpos.ne'
    have hlogQeq : Real.log Q = B * Real.log L := by
      rw [hQdef, Real.log_rpow hL0]
    have hlog2J : Real.log ((2 : ℝ) ^ J) = (J : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlogL_le : Real.log L ≤ L := by
      have := Real.log_le_self hL0.le
      linarith
    have hJmul : (J : ℝ) * Real.log 2 ≤ 10 * L := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      calc (J : ℝ) * Real.log 2 ≤ (10 * L) * 1 :=
            mul_le_mul hJle hlog2_le hlog2pos.le (by linarith)
        _ = 10 * L := by ring
    have h1 : Real.log (R : ℝ) ≤ B * L + 10 * L := by
      calc Real.log (R : ℝ) ≤ Real.log Q + Real.log ((2 : ℝ) ^ J) := by
            rw [← hlogmul]; exact hlogR_le
        _ = B * Real.log L + (J : ℝ) * Real.log 2 := by
            rw [hlogQeq, hlog2J]
        _ ≤ B * L + 10 * L := by
            have hBL : B * Real.log L ≤ B * L :=
              mul_le_mul_of_nonneg_left hlogL_le hBpos.le
            linarith
    nlinarith [h1, hL1]
  set LbR : ℝ := ((⌊N + windowLength N η⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) with hLbdef
  have hLb_le : LbR ≤ 2 * windowLength N η := by
    rw [hLbdef]
    exact window_floor_len_le6357 N η hN1 hη.le
  have hLb_nonneg : 0 ≤ LbR := by
    rw [hLbdef]
    exact Nat.cast_nonneg _
  have hper : ∀ m ∈ window N η,
      ‖(∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) - (Decomp279a.singular m : ℂ)‖ ^ 2 ≤
        2 * (‖(Decomp279a.singular m : ℂ) -
              ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2 +
            ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) := by
    intro m hm
    obtain ⟨_, _, hm_even⟩ := window_mem6357 hm
    have hmpos : 0 < m := window_pos6357 hm hN2
    have hfin : (∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) =
        ∑ q ∈ Finset.Icc 1 Qn, LeanLab.Perelli1996.Series320.coefficient m q := by
      rw [← hQdef, ← hQndef]
    have hIunion : Finset.Icc 1 R = Finset.Icc 1 Qn ∪ Finset.Ioc Qn R := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro hx
        by_cases hxle : x ≤ Qn
        · exact Or.inl ⟨hx.1, hxle⟩
        · exact Or.inr ⟨by omega, hx.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 hQnR⟩
        · exact ⟨by omega, h2⟩
    have hdisj : Disjoint (Finset.Icc 1 Qn) (Finset.Ioc Qn R) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hx'
      omega
    have hsumR : (∑ q ∈ Finset.Icc 1 R,
          LeanLab.Perelli1996.Series320.coefficient m q) =
        (∑ q ∈ Finset.Icc 1 Qn, LeanLab.Perelli1996.Series320.coefficient m q) +
          ∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q := by
      rw [hIunion, Finset.sum_union hdisj]
    have hdiff : (∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) -
        (Decomp279a.singular m : ℂ) =
        -(((Decomp279a.singular m : ℂ) -
            ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q) +
          ∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q) := by
      rw [hfin, hsumR]
      ring
    rw [hdiff, norm_neg]
    exact Decomp279b.norm_add_sq _ _
  have hsum1 : (∑ m ∈ window N η,
      ‖(Decomp279a.singular m : ℂ) -
        ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
      ≤ windowLength N η / L ^ A := by
    have hterm : ∀ m ∈ window N η,
        ‖(Decomp279a.singular m : ℂ) -
          ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2
        ≤ K ^ 2 / (R : ℝ) ^ 2 *
          (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2) := by
      intro m hm
      obtain ⟨_, _, hm_even⟩ := window_mem6357 hm
      have hmpos : 0 < m := window_pos6357 hm hN2
      have hsing := decomp_singular_eq_Sing6357 m hmpos hm_even
      have htm := htail m hmpos (R : ℝ) hR1
      have hsing2 : (Decomp279a.singular m : ℂ) =
          (LeanLab.Perelli1996.Sing m : ℂ) := by rw [hsing]
      rw [← hsing2, Nat.floor_natCast] at htm
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htm 2
      have hmN := window_le_two_mul6357 hm hN1 hη hη₀
      have hw := weight_sq_bound6357 hmpos hmN hN1
      calc ‖(Decomp279a.singular m : ℂ) -
            ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2
          ≤ (K * ((m : ℝ) * m.divisors.card / m.totient) / (R : ℝ)) ^ 2 := hsq
        _ = K ^ 2 / (R : ℝ) ^ 2 *
              ((m : ℝ) * m.divisors.card / m.totient) ^ 2 := by
            field_simp
        _ ≤ K ^ 2 / (R : ℝ) ^ 2 *
              (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hw
            positivity
    have hRX : X ≤ (R : ℝ) := le_trans hTX hRT
    have hRsq : X ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ hXpos hRX 2
    have hXsq : X ^ 2 = (8 * K + 8) ^ 2 * N ^ 2 *
        (1 + Real.log (2 * N)) ^ 2 * L ^ A := by
      rw [hXdef]
      rw [mul_pow, mul_pow, mul_pow]
      have hsqL : (L ^ (A / 2)) ^ 2 = L ^ A := by
        rw [sq, ← Real.rpow_add hL0]
        congr 1; ring
      rw [hsqL]
    have hcoef : K ^ 2 / (R : ℝ) ^ 2 ≤ K ^ 2 / X ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) hRsq
    calc (∑ m ∈ window N η,
          ‖(Decomp279a.singular m : ℂ) -
            ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
        ≤ ∑ m ∈ window N η, K ^ 2 / (R : ℝ) ^ 2 *
            (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (window N η).card * (K ^ 2 / (R : ℝ) ^ 2 *
            (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * windowLength N η) * (K ^ 2 / (R : ℝ) ^ 2 *
            (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right (window_card_F6357 N η hN1 hη.le)
          positivity
      _ ≤ (2 * windowLength N η) * (K ^ 2 / X ^ 2 *
            (16 * N ^ 2 * (1 + Real.log (2 * N)) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hwlen_nonneg])
          apply mul_le_mul_of_nonneg_right hcoef
          exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg N))
            (sq_nonneg (1 + Real.log (2 * N)))
      _ = (32 * K ^ 2 / (8 * K + 8) ^ 2) * (windowLength N η / L ^ A) := by
          rw [hXsq]
          have h1logpos : 0 < 1 + Real.log (2 * N) := by
            have := Real.log_pos (by linarith : (1 : ℝ) < 2 * N)
            linarith
          have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
          have hK8ne : (8 * K + 8) ≠ 0 := by positivity
          have hNne : N ≠ 0 := by linarith
          field_simp [h1logpos.ne', hLApos.ne', hK8ne, hNne]
          try ring_nf
      _ ≤ windowLength N η / L ^ A := by
          have hcoef2 : 32 * K ^ 2 / (8 * K + 8) ^ 2 ≤ 1 := by
            have hpos : 0 < (8 * K + 8) ^ 2 := by positivity
            rw [div_le_one hpos]
            nlinarith [sq_nonneg K, hKpos]
          calc (32 * K ^ 2 / (8 * K + 8) ^ 2) * (windowLength N η / L ^ A)
              ≤ 1 * (windowLength N η / L ^ A) :=
                mul_le_mul_of_nonneg_right hcoef2
                  (div_nonneg hwlen_nonneg (Real.rpow_pos_of_pos hL0 A).le)
            _ = windowLength N η / L ^ A := by ring
  have hsum2 : (∑ m ∈ window N η,
      ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
      ≤ 2 * (windowLength N η / L ^ A) := by
    have hblock : ∀ j ∈ Finset.range J,
        (∑ m ∈ window N η,
          ‖∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
            LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
        ≤ 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
          + 32 * (1 + Real.log (R : ℝ)) ^ 3 := by
      intro j hj
      rw [Finset.mem_range] at hj
      let Mj : ℕ := Qn * 2 ^ j
      have hMj1 : 1 ≤ Mj := by
        dsimp [Mj]
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact Nat.mul_pos hQn1 hpow
      have hMj_eq : 2 * Mj = Qn * 2 ^ (j + 1) := by
        dsimp [Mj]
        rw [pow_succ]
        ring
      have h := window_block_bound6357 N η hN1 Mj hMj1
      rw [← hLbdef] at h
      have hI : Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)) =
          Finset.Ioc Mj (2 * Mj) := by
        rw [← hMj_eq]
      have h' : (∑ m ∈ window N η,
          ‖∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
            LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
          ≤ 4 * LbR * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 / (Mj : ℝ) ^ 2
              + 32 * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 := by
        rw [hI]
        exact h
      have h2Mj_le_R : 2 * (Mj : ℝ) ≤ (R : ℝ) := by
        have hpowle : 2 ^ (j + 1) ≤ 2 ^ J :=
          pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
        have hnat : Qn * 2 ^ (j + 1) ≤ Qn * 2 ^ J := Nat.mul_le_mul_left Qn hpowle
        have hcast2 : 2 * (Mj : ℝ) = ((2 * Mj : ℕ) : ℝ) := by push_cast; ring
        rw [hcast2, hMj_eq, hRdef]
        exact_mod_cast hnat
      have h2Mj_pos : (0 : ℝ) < 2 * (Mj : ℝ) := by
        have : (1 : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast hMj1
        positivity
      have hlog_le : Real.log (2 * (Mj : ℝ)) ≤ Real.log (R : ℝ) :=
        Real.log_le_log h2Mj_pos h2Mj_le_R
      have hMj1R : (1 : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast hMj1
      have h1log_nonneg : 0 ≤ 1 + Real.log (2 * (Mj : ℝ)) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (Mj : ℝ))
        linarith
      have hcube_le : (1 + Real.log (2 * (Mj : ℝ))) ^ 3 ≤
          (1 + Real.log (R : ℝ)) ^ 3 := by
        apply pow_le_pow_left₀ h1log_nonneg
        linarith
      have hQn_le_Mj : (Qn : ℝ) ≤ (Mj : ℝ) := by
        dsimp [Mj]
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hnat : Qn ≤ Qn * 2 ^ j := by
          calc Qn = Qn * 1 := by ring
            _ ≤ Qn * 2 ^ j := Nat.mul_le_mul_left Qn hpow
        exact_mod_cast hnat
      have hsq_le : (Qn : ℝ) ^ 2 ≤ (Mj : ℝ) ^ 2 :=
        pow_le_pow_left₀ hQn_posR.le hQn_le_Mj 2
      have hinv_le : 1 / (Mj : ℝ) ^ 2 ≤ 1 / (Qn : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa using hsq_le
      calc (∑ m ∈ window N η,
            ‖∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
              LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
          ≤ 4 * LbR * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 / (Mj : ℝ) ^ 2
              + 32 * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 := h'
        _ = (4 * LbR * (1 + Real.log (2 * (Mj : ℝ))) ^ 3) * (1 / (Mj : ℝ) ^ 2)
              + 32 * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 := by ring
        _ ≤ (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3) * (1 / (Qn : ℝ) ^ 2)
              + 32 * (1 + Real.log (R : ℝ)) ^ 3 := by
            apply add_le_add
            · apply mul_le_mul _ hinv_le (by positivity) (by positivity)
              apply mul_le_mul_of_nonneg_left hcube_le (by positivity)
            · apply mul_le_mul_of_nonneg_left hcube_le (by norm_num)
        _ = 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
              + 32 * (1 + Real.log (R : ℝ)) ^ 3 := by ring
    have h_eq : ∀ m : ℕ,
        (∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q) =
          ∑ j ∈ Finset.range J,
            ∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
              LeanLab.Perelli1996.Series320.coefficient m q := by
      intro m
      rw [hRdef]
      exact sum_Ioc_dyadic6357 Qn J (fun q => LeanLab.Perelli1996.Series320.coefficient m q)
    have hRlog3 : (1 + Real.log (R : ℝ)) ^ 3 ≤ ((B + 11) * L) ^ 3 := by
      have h0 : 0 ≤ 1 + Real.log (R : ℝ) := by
        have := Real.log_nonneg hR1
        linarith
      exact pow_le_pow_left₀ h0 hRlog 3
    have hJ2 : (J : ℝ) ^ 2 ≤ 100 * L ^ 2 := by
      have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
      have := pow_le_pow_left₀ hJ0 hJle 2
      nlinarith
    have hQn_inv : 1 / (Qn : ℝ) ^ 2 ≤ 4 / L ^ (2 * B) := by
      have hsq : Q ^ 2 / 4 ≤ (Qn : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith [hQge2] : 0 ≤ Q / 2) hQn_ge_half 2
        nlinarith only [this]
      have hQeq : Q ^ 2 = L ^ (2 * B) := by
        rw [hQdef, sq, ← Real.rpow_add hL0]
        congr 1; ring
      rw [← hQeq]
      have hQ2pos : (0 : ℝ) < Q ^ 2 := by positivity
      have hQn2pos : (0 : ℝ) < (Qn : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hQn2pos hQ2pos]
      nlinarith only [hsq]
    have hAterm : (J : ℝ) ^ 2 *
        (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2)
        ≤ windowLength N η / L ^ A := by
      have hRlog0 : 0 ≤ 1 + Real.log (R : ℝ) := by
        have := Real.log_nonneg hR1
        linarith
      have hRlog3_nonneg : 0 ≤ (1 + Real.log (R : ℝ)) ^ 3 := pow_nonneg hRlog0 3
      have hBL_nonneg : 0 ≤ (B + 11) * L := mul_nonneg (by linarith) hL0.le
      have hBL3_nonneg : 0 ≤ ((B + 11) * L) ^ 3 := pow_nonneg hBL_nonneg 3
      have hQn2_nonneg : 0 ≤ (Qn : ℝ) ^ 2 := sq_nonneg _
      have hL2Bpos : 0 < L ^ (2 * B) := Real.rpow_pos_of_pos hL0 _
      have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
      have hmul1 : 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 ≤
          4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3 := by
        have h1 : 4 * LbR ≤ 4 * (2 * windowLength N η) := by
          have := mul_le_mul_of_nonneg_left hLb_le (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        exact mul_le_mul h1 hRlog3 hRlog3_nonneg (by linarith [hwlen_nonneg])
      have hfactor_nonneg : 0 ≤ 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) hLb_nonneg) hRlog3_nonneg
      have hleft0 : (0 : ℝ) ≤ 4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hBL3_nonneg
      have hmul2 : 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
          ≤ (4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3) *
              (4 / L ^ (2 * B)) := by
        have hinv0 : (0 : ℝ) ≤ 1 / (Qn : ℝ) ^ 2 :=
          div_nonneg (by norm_num) hQn2_nonneg
        calc 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
            = (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3) * (1 / (Qn : ℝ) ^ 2) := by ring
          _ ≤ (4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3) *
                (4 / L ^ (2 * B)) :=
              mul_le_mul hmul1 hQn_inv hinv0 hleft0
      have hJ2nonneg : (0 : ℝ) ≤ 100 * L ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg L)
      have hcore0 : (0 : ℝ) ≤ 4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2 :=
        div_nonneg hfactor_nonneg hQn2_nonneg
      have hmul3 : (J : ℝ) ^ 2 *
          (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2)
          ≤ (100 * L ^ 2) *
            ((4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3) *
              (4 / L ^ (2 * B))) :=
        mul_le_mul hJ2 hmul2 hcore0 hJ2nonneg
      have heq2 : (100 * L ^ 2) *
            ((4 * (2 * windowLength N η) * ((B + 11) * L) ^ 3) *
              (4 / L ^ (2 * B))) =
          3200 * (B + 11) ^ 3 * windowLength N η * L ^ 5 / L ^ (2 * B) := by
        field_simp [hL2Bpos.ne']
        ring
      rw [heq2] at hmul3
      have hP_le : 3200 * (B + 11) ^ 3 ≤ L ^ (2 * B - A - 5) := by
        have hPleL : 3200 * (B + 11) ^ 3 ≤ L := by linarith
        have hLr : L ≤ L ^ (2 * B - A - 5) := by
          calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
            _ ≤ L ^ (2 * B - A - 5) := Real.rpow_le_rpow_of_exponent_le hL1 hAc7
        exact le_trans hPleL hLr
      have hsplit_exp : L ^ (2 * B) =
          L ^ (2 * B - A - 5) * L ^ (A + 5) := by
        rw [← Real.rpow_add hL0]
        congr 1; ring
      have hLA5 : L ^ 5 * L ^ A = L ^ (A + 5) := by
        rw [mul_comm, ← Real.rpow_natCast L 5, ← Real.rpow_add hL0]
        norm_num
      have hbound : 3200 * (B + 11) ^ 3 * windowLength N η * L ^ 5 * L ^ A
          ≤ windowLength N η * (L ^ (2 * B - A - 5) * L ^ (A + 5)) := by
        have h1 : 3200 * (B + 11) ^ 3 * windowLength N η * L ^ 5 * L ^ A
            = (3200 * (B + 11) ^ 3 * L ^ (A + 5)) * windowLength N η := by
          rw [← hLA5]
          ring
        have h2 : (3200 * (B + 11) ^ 3 * L ^ (A + 5)) ≤
            L ^ (2 * B - A - 5) * L ^ (A + 5) :=
          mul_le_mul_of_nonneg_right hP_le (Real.rpow_nonneg hL0.le _)
        calc 3200 * (B + 11) ^ 3 * windowLength N η * L ^ 5 * L ^ A
            = (3200 * (B + 11) ^ 3 * L ^ (A + 5)) * windowLength N η := h1
          _ ≤ (L ^ (2 * B - A - 5) * L ^ (A + 5)) * windowLength N η :=
              mul_le_mul_of_nonneg_right h2 hwlen_nonneg
          _ = windowLength N η * (L ^ (2 * B - A - 5) * L ^ (A + 5)) := by ring
      have h2 : 3200 * (B + 11) ^ 3 * windowLength N η * L ^ 5 / L ^ (2 * B)
          ≤ windowLength N η / L ^ A := by
        rw [hsplit_exp]
        have hden0 : 0 < L ^ (2 * B - A - 5) * L ^ (A + 5) :=
          mul_pos (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _)
        rw [div_le_div_iff₀ hden0 hLApos]
        exact hbound
      exact le_trans hmul3 h2
    have hBterm : (J : ℝ) ^ 2 * (32 * (1 + Real.log (R : ℝ)) ^ 3)
        ≤ windowLength N η / L ^ A := by
      have hRlog0 : 0 ≤ 1 + Real.log (R : ℝ) := by
        have := Real.log_nonneg hR1
        linarith
      have hRlog3_nonneg : 0 ≤ (1 + Real.log (R : ℝ)) ^ 3 := pow_nonneg hRlog0 3
      have h1 : (J : ℝ) ^ 2 * (32 * (1 + Real.log (R : ℝ)) ^ 3)
          ≤ (100 * L ^ 2) * (32 * ((B + 11) * L) ^ 3) := by
        have h32 : 32 * (1 + Real.log (R : ℝ)) ^ 3 ≤ 32 * ((B + 11) * L) ^ 3 :=
          mul_le_mul_of_nonneg_left hRlog3 (by norm_num)
        have hJ2nonneg : (0 : ℝ) ≤ 100 * L ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg L)
        have hleft0 : (0 : ℝ) ≤ 32 * (1 + Real.log (R : ℝ)) ^ 3 :=
          mul_nonneg (by norm_num) hRlog3_nonneg
        exact mul_le_mul hJ2 h32 hleft0 hJ2nonneg
      have heq : (100 * L ^ 2) * (32 * ((B + 11) * L) ^ 3) =
          3200 * (B + 11) ^ 3 * L ^ 5 := by ring
      rw [heq] at h1
      have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
      have hLH : 3200 * (B + 11) ^ 3 * L ^ (A + 5) ≤ windowLength N η := by
        have hC0' : 3200 * (B + 11) ^ 3 ≤ 3200 * (B + 11) ^ 3 + 1 := by linarith
        have h1' := mul_le_mul_of_nonneg_right hC0' (Real.rpow_nonneg hL0.le (A + 5))
        exact h1'.trans hH5
      have hrew : 3200 * (B + 11) ^ 3 * L ^ 5 =
          (3200 * (B + 11) ^ 3 * L ^ (A + 5)) / L ^ A := by
        have hLA5 : L ^ (A + 5) = L ^ A * L ^ 5 := by
          rw [← Real.rpow_natCast L 5, ← Real.rpow_add hL0]
          norm_num
        rw [hLA5]
        field_simp [hLApos.ne']
      rw [hrew] at h1
      calc (J : ℝ) ^ 2 * (32 * (1 + Real.log (R : ℝ)) ^ 3)
          ≤ (3200 * (B + 11) ^ 3 * L ^ (A + 5)) / L ^ A := h1
        _ ≤ windowLength N η / L ^ A :=
            div_le_div_of_nonneg_right hLH hLApos.le
    have hsumJ : (∑ j ∈ Finset.range J,
          (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
            + 32 * (1 + Real.log (R : ℝ)) ^ 3)) =
        (J : ℝ) * (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
            + 32 * (1 + Real.log (R : ℝ)) ^ 3) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ m ∈ window N η,
          ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)
        = ∑ m ∈ window N η,
            ‖∑ j ∈ Finset.range J,
              ∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
                LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2 := by
          simp_rw [h_eq]
      _ ≤ ∑ m ∈ window N η, (J : ℝ) *
            ∑ j ∈ Finset.range J,
              ‖∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
                LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro m _
          exact norm_sum_sq_le_card_mul6357 J
            (fun j => ∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
              LeanLab.Perelli1996.Series320.coefficient m q)
      _ = (J : ℝ) * ∑ j ∈ Finset.range J,
            ∑ m ∈ window N η,
              ‖∑ q ∈ Finset.Ioc (Qn * 2 ^ j) (Qn * 2 ^ (j + 1)),
                LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
      _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J,
            (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
              + 32 * (1 + Real.log (R : ℝ)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
          exact Finset.sum_le_sum hblock
      _ = (J : ℝ) ^ 2 * (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2
              + 32 * (1 + Real.log (R : ℝ)) ^ 3) := by
          rw [hsumJ]
          ring
      _ = (J : ℝ) ^ 2 * (4 * LbR * (1 + Real.log (R : ℝ)) ^ 3 / (Qn : ℝ) ^ 2)
            + (J : ℝ) ^ 2 * (32 * (1 + Real.log (R : ℝ)) ^ 3) := by ring
      _ ≤ windowLength N η / L ^ A + windowLength N η / L ^ A :=
          add_le_add hAterm hBterm
      _ = 2 * (windowLength N η / L ^ A) := by ring
  have htot : (∑ m ∈ window N η,
      ‖(∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) - (Decomp279a.singular m : ℂ)‖ ^ 2)
      ≤ 2 * ((∑ m ∈ window N η,
          ‖(Decomp279a.singular m : ℂ) -
            ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) +
        (∑ m ∈ window N η,
          ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)) := by
    calc (∑ m ∈ window N η,
          ‖(∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) - (Decomp279a.singular m : ℂ)‖ ^ 2)
        ≤ ∑ m ∈ window N η, 2 *
            (‖(Decomp279a.singular m : ℂ) -
                ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2 +
              ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) :=
          Finset.sum_le_sum hper
      _ = 2 * ((∑ m ∈ window N η,
            ‖(Decomp279a.singular m : ℂ) -
              ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) +
          (∑ m ∈ window N η,
            ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc (∑ m ∈ window N η,
        ‖(∑ q ∈ Finset.Icc 1 ⌊L ^ B⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) - (Decomp279a.singular m : ℂ)‖ ^ 2)
      ≤ 2 * ((∑ m ∈ window N η,
          ‖(Decomp279a.singular m : ℂ) -
            ∑ q ∈ Finset.Icc 1 R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2) +
        (∑ m ∈ window N η,
          ‖∑ q ∈ Finset.Ioc Qn R, LeanLab.Perelli1996.Series320.coefficient m q‖ ^ 2)) := htot
    _ ≤ 2 * (windowLength N η / L ^ A + 2 * (windowLength N η / L ^ A)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add hsum1 hsum2
    _ = 6 * windowLength N η / L ^ A := by ring
private theorem count_le_Y_F6357 (N Y : ℝ) (m : ℕ) (hY : 0 ≤ Y) :
    unweightedCount N Y m ≤ Y := by
  have hc : (pairs N Y m).card ≤ (Icc 1 ⌊Y⌋₊).card := by
    apply card_le_card_of_injOn (fun h => m - h)
    · intro h hh
      change m - h ∈ Icc 1 ⌊Y⌋₊
      have hp := mem_filter.mp hh
      have hm := (mem_Ioo.mp hp.1).2
      exact mem_Icc.mpr ⟨by omega,
        (Nat.le_floor_iff' (by omega)).mpr hp.2.2.2⟩
    · intro h hh k hk he
      change m - h = m - k at he
      have hh' := (mem_Ioo.mp (mem_filter.mp hh).1).2
      have hk' := (mem_Ioo.mp (mem_filter.mp hk).1).2
      omega
  have hc' : (pairs N Y m).card ≤ ⌊Y⌋₊ := by
    simpa using hc
  calc unweightedCount N Y m ≤ (⌊Y⌋₊ : ℝ) := by
        unfold unweightedCount
        exact_mod_cast hc'
    _ ≤ Y := Nat.floor_le hY
private theorem principal_error_split_F6357 (z w : ℂ) (s M Y : ℝ)
    (hM : 0 ≤ M) (hMY : M ≤ Y) :
    ‖z - ((s * M : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (‖z - w * (M : ℂ)‖ ^ 2 + Y ^ 2 * ‖w - (s : ℂ)‖ ^ 2) := by
  have hid : z - ((s * M : ℝ) : ℂ) =
      (z - w * (M : ℂ)) + (w - (s : ℂ)) * (M : ℂ) := by
    push_cast
    ring
  have hsq : M ^ 2 ≤ Y ^ 2 := by nlinarith
  rw [hid]
  calc _ ≤ 2 * (‖z - w * (M : ℂ)‖ ^ 2 +
        ‖(w - (s : ℂ)) * (M : ℂ)‖ ^ 2) :=
      Decomp279b.norm_add_sq _ _
    _ = 2 * (‖z - w * (M : ℂ)‖ ^ 2 +
        M ^ 2 * ‖w - (s : ℂ)‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
      ring
    _ ≤ _ := by
      gcongr
/-- LEAF. Page 45 display 8: the principal coefficient after subtracting
the singular main term. This uses the singular series tail and geometric
sums. It contains neither of the two prime sum remainders. -/
theorem principal_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  refine ⟨1 / 12, by norm_num, ?_⟩
  intro η A hη hη₀ hA
  obtain ⟨C₁, N₁, h₁⟩ := principal_completion_F6357 η A hη hη₀ hA
  obtain ⟨C₂, N₂, h₂⟩ := singular_tail_F6357 η A hη hη₀ hA
  refine ⟨2 * (C₁ + C₂), max 1 (max N₁ N₂), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hY : 0 ≤ localization N η := by
    unfold localization
    exact Real.rpow_nonneg (by linarith) _
  have hterm : ∀ m ∈ window N η,
      ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
          (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 +
        localization N η ^ 2 *
          ‖(∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) -
            (Decomp279a.singular m : ℂ)‖ ^ 2) := by
    intro m _
    exact principal_error_split_F6357 _ _ _ _ _
      (by unfold unweightedCount; positivity)
      (count_le_Y_F6357 N (localization N η) m hY)
  calc _ ≤ ∑ m ∈ window N η, 2 *
        (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 +
          localization N η ^ 2 *
            ‖(∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) -
              (Decomp279a.singular m : ℂ)‖ ^ 2) := sum_le_sum hterm
    _ = 2 * ((∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          (∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2) +
        localization N η ^ 2 * ∑ m ∈ window N η,
          ‖(∑ q ∈ Finset.Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) -
            (Decomp279a.singular m : ℂ)‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ 2 * (C₁ * windowLength N η * localization N η ^ 2 / Real.log N ^ A +
        localization N η ^ 2 * (C₂ * windowLength N η / Real.log N ^ A)) := by
      gcongr
      · exact h₁ N hNN₁
      · exact h₂ N hNN₂
    _ = _ := by ring

/-- LEAF. Page 46 displays 9 to 13: the three remainder terms have the
required mean square. The short interval Siegel Walfisz estimate in display 6
controls the first prime sum. The ordinary estimate controls the second.
This statement contains no singular series or principal coefficient. -/
theorem remainder_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A :=
  Decomp413bRemainderLeaves.remainder_bound_from_leaves

/-- Pages 45 and 46 displays 7 to 13 give the exact sealed major_bound.
CONDITIONAL ON principal_bound and remainder_bound.
The geometric major_partition has clean axioms. -/
theorem major_bound_from_parts :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η, ‖majorError N η A m‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  obtain ⟨e₁, he₁, hsplit⟩ := major_partition
  obtain ⟨e₂, he₂, hprincipal⟩ := principal_bound
  obtain ⟨e₃, he₃, hrem⟩ := remainder_bound
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), ?_⟩
  intro η A hη he hA
  obtain ⟨N₁, h₁⟩ := hsplit η A hη (he.trans_le (min_le_left _ _)) hA
  obtain ⟨C₂, N₂, h₂⟩ := hprincipal η A hη
    (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hA
  obtain ⟨C₃, N₃, h₃⟩ := hrem η A hη
    (he.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hA
  refine ⟨2 * (C₂ + C₃), max N₁ (max N₂ N₃), ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hp : ∀ m ∈ window N η, ‖majorError N η A m‖ ^ 2 ≤
      2 * (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 +
        ‖remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m‖ ^ 2) := by
    intro m _
    unfold majorError
    rw [h₁ N hN1 m, add_sub_right_comm]
    exact norm_add_sq _ _
  calc _ ≤ ∑ m ∈ window N η, 2 *
        (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 +
          ‖remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m‖ ^ 2) :=
        sum_le_sum hp
    _ = 2 * ((∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2) +
        ∑ m ∈ window N η,
          ‖remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (C₂ * windowLength N η * localization N η ^ 2 / Real.log N ^ A +
        C₃ * windowLength N η * localization N η ^ 2 / Real.log N ^ A) := by
      gcongr
      · exact h₂ N hN2
      · exact h₃ N hN3
    _ = _ := by ring

#print axioms major_partition
#print axioms principal_bound
#print axioms remainder_bound
#print axioms major_bound_from_parts
end
end LeanLab.Languasco2004.Decomp413b
