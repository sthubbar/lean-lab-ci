import LeanLab.BHP1997.Decomp560a
import LeanLab.PNTPort.LargeSieve.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.LPZ2007

open Finset

noncomputable section

/-- The oscillatory part of the residue average in Jutila 1977 page 53.
One integrated exponential and the Gamma recurrence each give an inverse ordinate factor.
The endpoints are the logarithmic averaging scales.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_residue_integral_bound864 :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (a b : ℝ),
      0 ≤ s.re → s.re ≤ 1 / 2 → s.im ≠ 0 → 0 ≤ a → 0 ≤ b →
      ‖Complex.Gamma (-s) * (∫ x : ℝ in a..b, Complex.exp ((-s) * x))‖ ≤ C / |s.im| ^ 2 := by
  obtain ⟨G, hG, hΓ⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  refine ⟨2 * G, by positivity, ?_⟩
  intro s a b hs0 hs1 ht ha hb
  have hs : s ≠ 0 := by intro h; exact ht (by simp [h])
  have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have he (x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp ((-s) * x)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) hx
  have hInt : ‖∫ x : ℝ in a..b, Complex.exp ((-s) * x)‖ ≤ 2 / ‖s‖ := by
    rw [integral_exp_mul_complex (neg_ne_zero.mpr hs), norm_div, norm_neg]
    apply div_le_div_of_nonneg_right _ hnorm.le
    exact (norm_sub_le _ _).trans (by linarith [he a ha, he b hb])
  have hΓs : ‖Complex.Gamma (-s)‖ ≤ G / ‖s‖ := by
    have hre : (-s + 1).re = 1 - s.re := by simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; ring
    have h := hΓ (-s + 1) (by rw [hre]; linarith) (by rw [hre]; linarith)
    rw [Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs), norm_mul, norm_neg] at h
    exact (le_div_iff₀ hnorm).mpr (by rwa [mul_comm])
  have him := Complex.abs_im_le_norm s
  calc
    ‖Complex.Gamma (-s) * (∫ x : ℝ in a..b, Complex.exp ((-s) * x))‖
        ≤ (G / ‖s‖) * (2 / ‖s‖) := by
          rw [norm_mul]
          exact mul_le_mul hΓs hInt (norm_nonneg _) (by positivity)
    _ = (2 * G) / ‖s‖ ^ 2 := by ring
    _ ≤ (2 * G) / |s.im| ^ 2 := div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos (abs_pos.mpr ht)) ((sq_le_sq₀ (abs_nonneg _) hnorm.le).mpr him)

/-- The absolute residue sum on both sides of the reference ordinate.
Jutila 1977 page 53 uses the spacing to sum the inverse squares. -/
theorem jutila_residue_spaced_sum864 :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (S : Finset ι) (s : ι → ℂ) (a b Δ : ℝ),
      0 ≤ a → 0 ≤ b → 0 < Δ →
      (∀ j ∈ S, 0 ≤ (s j).re ∧ (s j).re ≤ 1 / 2 ∧ Δ ≤ |(s j).im|) →
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → Δ ≤ |(s j).im - (s k).im|) →
      (∑ j ∈ S, ‖Complex.Gamma (-s j) * (∫ x : ℝ in a..b, Complex.exp ((-s j) * x))‖) ≤
        C / Δ ^ 2 := by
  obtain ⟨C, hC, hInt⟩ := jutila_residue_integral_bound864
  refine ⟨4 * C, by positivity, ?_⟩
  intro ι S s a b Δ ha hb hΔ hs hsep
  let t (j : ι) := (s j).im
  have hPos : (∑ j ∈ S.filter (fun j => 0 ≤ t j), 1 / t j ^ 2) ≤ 2 / Δ ^ 2 := by
    apply LeanLab.PNTPort.LargeSieve.sum_inv_sq_sep _ t hΔ
    · intro j hj
      obtain ⟨hS, hj₀⟩ := Finset.mem_filter.mp hj
      rw [← abs_of_nonneg hj₀]
      exact (hs j hS).2.2
    · intro j hj k hk hne
      exact hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hne
  have hNeg : (∑ j ∈ S.filter (fun j => ¬ 0 ≤ t j), 1 / t j ^ 2) ≤ 2 / Δ ^ 2 := by
    have h := LeanLab.PNTPort.LargeSieve.sum_inv_sq_sep
      (S.filter (fun j => ¬ 0 ≤ t j)) (fun j => -t j) hΔ
      (by
        intro j hj
        obtain ⟨hS, hj₀⟩ := Finset.mem_filter.mp hj
        rw [← abs_of_neg (lt_of_not_ge hj₀)]
        exact (hs j hS).2.2)
      (by
        intro j hj k hk hne
        rw [show -t j - -t k = -(t j - t k) by ring, abs_neg]
        exact hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hne)
    simpa only [neg_sq] using h
  have hSum : (∑ j ∈ S, 1 / t j ^ 2) ≤ 4 / Δ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j => 0 ≤ t j)]
    calc
      _ ≤ 2 / Δ ^ 2 + 2 / Δ ^ 2 := add_le_add hPos hNeg
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ S, C * (1 / t j ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hre₀, hre₁, him⟩ := hs j hj
      have hne : (s j).im ≠ 0 := abs_pos.mp (hΔ.trans_le him)
      simpa [t, sq_abs, div_eq_mul_inv] using hInt (s j) a b hre₀ hre₁ hne ha hb
    _ = C * ∑ j ∈ S, 1 / t j ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ C * (4 / Δ ^ 2) := mul_le_mul_of_nonneg_left hSum hC.le
    _ = _ := by ring

/-- The normalized residue average for the two log intervals in Jutila displays 3.4 and 3.5.
The width lower bound and the ordinate spacing control the sum for one reference ordinate.
This is the off-diagonal residue step on pages 53 and 54. -/
theorem jutila_residue_double_average864 :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (S : Finset ι) (s : ι → ℂ) (a b u v Δ L : ℝ),
      0 ≤ a → 0 ≤ u → 0 < Δ → 0 < L → L ≤ b - a → L ≤ v - u →
      (∀ j ∈ S, 0 ≤ (s j).re ∧ (s j).re ≤ 1 / 2 ∧ Δ ≤ |(s j).im|) →
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → Δ ≤ |(s j).im - (s k).im|) →
      (∑ j ∈ S, ‖Complex.Gamma (-s j) *
        ((∫ x : ℝ in u..v, Complex.exp ((-s j) * x)) / (↑(v - u) : ℂ) -
          (∫ x : ℝ in a..b, Complex.exp ((-s j) * x)) / (↑(b - a) : ℂ))‖) ≤
        C / (L * Δ ^ 2) := by
  obtain ⟨C, hC, hSum⟩ := jutila_residue_spaced_sum864
  refine ⟨2 * C, by positivity, ?_⟩
  intro ι S s a b u v Δ L ha hu hΔ hL hba hvu hs hsep
  have hb : 0 ≤ b := by linarith
  have hv : 0 ≤ v := by linarith
  have hbapos := hL.trans_le hba
  have hvupos := hL.trans_le hvu
  let K (a b : ℝ) (j : ι) : ℂ :=
    Complex.Gamma (-s j) * (∫ x : ℝ in a..b, Complex.exp ((-s j) * x))
  calc
    _ = ∑ j ∈ S, ‖K u v j / (↑(v - u) : ℂ) - K a b j / (↑(b - a) : ℂ)‖ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_div_assoc, mul_div_assoc]
    _ ≤ ∑ j ∈ S, (‖K u v j‖ / L + ‖K a b j‖ / L) := by
      apply Finset.sum_le_sum
      intro j _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_of_nonneg hvupos.le, Complex.norm_of_nonneg hbapos.le]
      exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hL hvu)
        (div_le_div_of_nonneg_left (norm_nonneg _) hL hba)
    _ = (∑ j ∈ S, ‖K u v j‖) / L + (∑ j ∈ S, ‖K a b j‖) / L := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ (C / Δ ^ 2) / L + (C / Δ ^ 2) / L := by
      exact add_le_add (div_le_div_of_nonneg_right (hSum S s u v Δ hu hv hΔ hs hsep) hL.le)
        (div_le_div_of_nonneg_right (hSum S s a b Δ ha hb hΔ hs hsep) hL.le)
    _ = _ := by ring

/-- The residue in the page 53 contour shift, with the logarithmic value at zero.
Its Gamma recurrence representation bounds the diagonal contribution by the log interval length. -/
theorem jutila_residue_difference864 :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (a b : ℝ), 0 ≤ s.re → s.re ≤ 1 / 2 → 0 ≤ a → 0 ≤ b →
      let R := if s = 0 then (↑(b - a) : ℂ)
        else Complex.Gamma (-s) * (Complex.exp ((-s) * b) - Complex.exp ((-s) * a))
      R = Complex.Gamma (1 - s) * (∫ x : ℝ in a..b, Complex.exp ((-s) * x)) ∧
        ‖R‖ ≤ C * |b - a| := by
  obtain ⟨C, hC, hΓ⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro s a b hs₀ hs₁ ha hb R
  have hR : R = Complex.Gamma (1 - s) * (∫ x : ℝ in a..b, Complex.exp ((-s) * x)) := by
    by_cases hs : s = 0
    · subst s
      simp [R, Complex.Gamma_one, intervalIntegral.integral_const, Algebra.smul_def]
    · rw [show R = _ from ite_eq_right hs, integral_exp_mul_complex (neg_ne_zero.mpr hs)]
      rw [show 1 - s = -s + 1 by ring, Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs)]
      field_simp
  refine ⟨hR, ?_⟩
  have hI : ‖∫ x : ℝ in a..b, Complex.exp ((-s) * x)‖ ≤ |b - a| := by
    rw [← one_mul |b - a|]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx₀ := (Set.uIoc_subset_uIcc hx).1
    change min a b ≤ x at hx₀
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs₀)
      ((le_min ha hb).trans hx₀)
  have hre : (1 - s).re = 1 - s.re := by simp
  rw [hR, norm_mul]
  exact mul_le_mul (hΓ (1 - s) (by rw [hre]; linarith) (by rw [hre]; linarith)) hI
    (norm_nonneg _) hC.le

/-- The residue average on the diagonal of the form in Jutila page 53.
The intervals are ordered as in displays 3.4 and 3.5. The zero value is the
difference between the two interval midpoints. -/
theorem jutila_residue_diagonal_average864 :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (a b u v : ℝ), 0 ≤ s.re → s.re ≤ 1 / 2 →
      0 ≤ a → a < b → b ≤ u → u < v →
      ‖if s = 0 then (↑((u + v - a - b) / 2) : ℂ)
        else Complex.Gamma (-s) *
          ((∫ x : ℝ in u..v, Complex.exp ((-s) * x)) / (↑(v - u) : ℂ) -
            (∫ x : ℝ in a..b, Complex.exp ((-s) * x)) / (↑(b - a) : ℂ))‖ ≤
        C * (v - a) := by
  obtain ⟨C, hC, hR⟩ := jutila_residue_difference864
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro s a b u v hs₀ hs₁ ha hab hbu huv
  have hav : a ≤ v := hab.le.trans (hbu.trans huv.le)
  by_cases hs : s = 0
  · rw [ite_eq_left hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h : 0 ≤ (2 * C) * (v - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hav)
    nlinarith
  rw [ite_eq_right hs]
  let f (x : ℝ) := Complex.exp ((-s) * x)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hG (x : ℝ) (hx : a ≤ x) :
      ‖Complex.Gamma (-s) * (f x - f a)‖ ≤ C * |x - a| := by
    simpa only [f, ite_eq_right hs] using (hR s a x hs₀ hs₁ ha (ha.trans hx)).2
  have hAvg (p q : ℝ) (hap : a ≤ p) (hqv : q ≤ v) (hpq : p < q) :
      ‖Complex.Gamma (-s) * ((∫ x in p..q, f x) / (↑(q - p) : ℂ) - f a)‖ ≤
        C * (v - a) := by
    have hpq₀ := sub_pos.mpr hpq
    have hpqC : (↑(q - p) : ℂ) ≠ 0 := by exact_mod_cast hpq₀.ne'
    have hEq :
        (∫ x in p..q, Complex.Gamma (-s) * (f x - f a)) =
          (↑(q - p) : ℂ) * (Complex.Gamma (-s) * ((∫ x in p..q, f x) / (↑(q - p) : ℂ) - f a)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hf.intervalIntegrable p q) intervalIntegrable_const,
        intervalIntegral.integral_const, Complex.real_smul]
      field_simp
    have hI :
        ‖∫ x in p..q, Complex.Gamma (-s) * (f x - f a)‖ ≤ C * (v - a) * |q - p| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hpq.le] at hx
      have hax : a ≤ x := hap.trans hx.1.le
      have hxv : x ≤ v := hx.2.trans hqv
      refine (hG x hax).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hax)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxv a) hC.le
    rw [hEq, norm_mul, Complex.norm_of_nonneg hpq₀.le, abs_of_pos hpq₀] at hI
    exact (mul_le_mul_iff_right₀ hpq₀).mp (by simpa only [mul_comm (C * (v - a)) (q - p)] using hI)
  change ‖Complex.Gamma (-s) *
    ((∫ x in u..v, f x) / (↑(v - u) : ℂ) - (∫ x in a..b, f x) / (↑(b - a) : ℂ))‖ ≤ _
  rw [show Complex.Gamma (-s) *
    ((∫ x in u..v, f x) / (↑(v - u) : ℂ) - (∫ x in a..b, f x) / (↑(b - a) : ℂ)) =
      Complex.Gamma (-s) * ((∫ x in u..v, f x) / (↑(v - u) : ℂ) - f a) -
        Complex.Gamma (-s) * ((∫ x in a..b, f x) / (↑(b - a) : ℂ) - f a) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (hAvg u v (hab.le.trans hbu) le_rfl huv)
    (hAvg a b le_rfl (hbu.trans huv.le) hab)).trans ?_)
  linarith

/-- One row of principal residues in Jutila page 53.
Reciprocal logarithmic spacing and log intervals of comparable width leave
a single logarithm after averaging the diagonal and the spaced terms. -/
theorem jutila_residue_row_log864 :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (k : ι) (s : ι → ℂ)
      (D κ H a b u v : ℝ), 1 < D → 0 < κ → 0 ≤ H → 0 ≤ a → b ≤ u →
      κ * Real.log D ≤ b - a → κ * Real.log D ≤ v - u → v - a ≤ H * Real.log D →
      k ∈ S → (∀ j ∈ S, 0 ≤ (s j).re ∧ (s j).re ≤ 1 / 2) →
      (∀ j ∈ S, j ≠ k → 1 / Real.log D ≤ |(s j).im|) →
      (∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → 1 / Real.log D ≤ |(s j).im - (s j').im|) →
      let R (z : ℂ) := if z = 0 then (↑((u + v - a - b) / 2) : ℂ)
        else Complex.Gamma (-z) *
          ((∫ x : ℝ in u..v, Complex.exp ((-z) * x)) / (↑(v - u) : ℂ) -
            (∫ x : ℝ in a..b, Complex.exp ((-z) * x)) / (↑(b - a) : ℂ))
      (∑ j ∈ S, ‖R (s j)‖) ≤ C * (H + κ⁻¹) * Real.log D := by
  obtain ⟨C₁, hC₁, hDiag⟩ := jutila_residue_diagonal_average864
  obtain ⟨C₂, hC₂, hOff⟩ := jutila_residue_double_average864
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro ι _ S k s D κ H a b u v hD hκ hH ha hbu hba hvu hspan hk hs hsep hpair R
  have hlog := Real.log_pos hD
  have hwidth : 0 < κ * Real.log D := mul_pos hκ hlog
  have hab : a < b := sub_pos.mp (hwidth.trans_le hba)
  have huv : u < v := sub_pos.mp (hwidth.trans_le hvu)
  have hu : 0 ≤ u := ha.trans (hab.le.trans hbu)
  have hΔ : 0 < 1 / Real.log D := by positivity
  have h₁ := (hDiag (s k) a b u v (hs k hk).1 (hs k hk).2 ha hab hbu huv).trans
    (mul_le_mul_of_nonneg_left hspan hC₁.le)
  have hOff' := hOff (S.erase k) s a b u v (1 / Real.log D) (κ * Real.log D)
    ha hu hΔ hwidth hba hvu
    (fun j hj => ⟨(hs j (Finset.mem_of_mem_erase hj)).1, (hs j (Finset.mem_of_mem_erase hj)).2,
      hsep j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)⟩)
    (fun j hj j' hj' hne => hpair j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj') hne)
  have h₀ : (∑ j ∈ S.erase k, ‖R (s j)‖) ≤ C₂ * (κ⁻¹ * Real.log D) := by
    calc
      _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : s j ≠ 0 := by
          intro h
          have hh := hsep j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
          simp [h] at hh
          linarith
        exact congrArg norm (ite_eq_right hne)
      _ ≤ _ := hOff'
      _ = _ := by field_simp
  calc
    _ = (∑ j ∈ S.erase k, ‖R (s j)‖) + ‖R (s k)‖ :=
      (Finset.sum_erase_add S (fun j => ‖R (s j)‖) hk).symm
    _ ≤ C₂ * (κ⁻¹ * Real.log D) + C₁ * (H * Real.log D) := add_le_add h₀ h₁
    _ ≤ _ := by
      have hA : 0 ≤ C₁ * (κ⁻¹ * Real.log D) := by positivity
      have hB : 0 ≤ C₂ * (H * Real.log D) := by positivity
      nlinarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_residue_integral_bound864
#print axioms LeanLab.LPZ2007.jutila_residue_spaced_sum864
#print axioms LeanLab.LPZ2007.jutila_residue_double_average864
#print axioms LeanLab.LPZ2007.jutila_residue_difference864
#print axioms LeanLab.LPZ2007.jutila_residue_diagonal_average864
#print axioms LeanLab.LPZ2007.jutila_residue_row_log864
