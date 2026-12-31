/-
Teräväinen, arXiv:1611.08585v2, pages 26 and 43.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.BV.Hyperbolic

open Finset MeasureTheory

namespace LeanLab.Teravainen2016.P06

/-- The Perron cutoff separates the constraint on the product of the convolution indices. -/
theorem linArcPrime_perron_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (H R k m : ℕ) (T : ℝ),
      1 ≤ H → H + 1 ≤ R → 0 < k → 0 < m → k * m ≤ R → 1 ≤ T →
        ‖(∫ t in (-T)..T,
          (Complex.exp (Complex.I * (Real.log (k : ℝ) * t : ℝ)) *
            Complex.exp (Complex.I * (Real.log (m : ℝ) * t : ℝ))) *
              ((Real.sin (Real.log ((H : ℝ) + 1 / 2) * t) / (Real.pi * t) : ℝ) : ℂ)) -
            (if k * m ≤ H then (1 : ℂ) else 0)‖ ≤ C * (R : ℝ) / T := by
  obtain ⟨C, hC, hP⟩ := LeanLab.PNTPort.Perron.perron_cutoff
  refine ⟨2 * C, by positivity, ?_⟩
  intro H R k m T hH hHR hk hm hkm hT
  let n := k * m
  let B := (H : ℝ) + 1 / 2
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.mul_pos hk hm
  have hB : 1 < B := by
    dsimp [B]
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hR : (0 : ℝ) < R := by
    exact_mod_cast (show 0 < R by omega)
  have hBR : B ≤ (R : ℝ) := by
    have : (H : ℝ) + 1 ≤ R := by exact_mod_cast hHR
    dsimp [B]
    linarith
  have hgap {x y : ℝ} (hy : 0 < y) (hxy : y + 1 / 2 ≤ x) (hxR : x ≤ R) :
      1 / (2 * (R : ℝ)) ≤ Real.log x - Real.log y := by
    have hx : 0 < x := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne', inv_div] at h
    refine le_trans ?_ h
    have hfrac : 1 / (2 * (R : ℝ)) ≤ (1 / 2) / x := by
      rw [div_div]
      gcongr
    refine hfrac.trans ?_
    rw [show 1 - y / x = (x - y) / x by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) :=
    abs_of_nonneg (Real.log_nonneg hn)
  have hcases : (|Real.log (n : ℝ)| < Real.log B ↔ n ≤ H) ∧
      1 / (2 * (R : ℝ)) ≤ |(|Real.log (n : ℝ)| - Real.log B)| := by
    rw [habs]
    by_cases h : n ≤ H
    · have hnH : (n : ℝ) ≤ H := by exact_mod_cast h
      have hsep : (n : ℝ) + 1 / 2 ≤ B := by dsimp [B]; linarith
      have hl := Real.log_lt_log (by positivity : (0 : ℝ) < n) (show (n : ℝ) < B by linarith)
      simp only [hl, h, true_and, abs_of_neg (sub_neg.mpr hl), neg_sub]
      exact hgap (by positivity) hsep hBR
    · have hHn : (H : ℝ) + 1 ≤ n := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
      have hsep : B + 1 / 2 ≤ (n : ℝ) := by dsimp [B]; linarith
      have hl := Real.log_lt_log (by positivity : 0 < B) (show B < (n : ℝ) by linarith)
      simp only [h, not_lt_of_ge hl.le, iff_self, true_and, abs_of_pos (sub_pos.mpr hl)]
      exact hgap (by positivity) hsep (by exact_mod_cast hkm)
  have hne : |Real.log (n : ℝ)| ≠ Real.log B := by
    intro h
    have hpos : (0 : ℝ) < 1 / (2 * (R : ℝ)) := by positivity
    rw [h, sub_self, abs_zero] at hcases
    exact hpos.not_ge hcases.2
  have hp := hP T hT (Real.log B) (Real.log_pos hB) (Real.log n) hne
  rw [if_congr hcases.1 rfl rfl] at hp
  have hphase (t : ℝ) :
      Complex.exp (Complex.I * (Real.log (n : ℝ) * t : ℝ)) =
        Complex.exp (Complex.I * (Real.log (k : ℝ) * t : ℝ)) *
          Complex.exp (Complex.I * (Real.log (m : ℝ) * t : ℝ)) := by
    dsimp only [n]
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hphase] at hp
  refine hp.trans ?_
  have hTp : (0 : ℝ) < T := by positivity
  calc
    _ ≤ C / (T * (1 / (2 * (R : ℝ)))) :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (mul_le_mul_of_nonneg_left hcases.2 hTp.le)
    _ = 2 * C * (R : ℝ) / T := by field_simp


/-- The finite Perron transfer for the convolution cutoff in Section 10.5. -/
theorem linArcPrime_perron_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ (H R : ℕ) (T : ℝ), 1 ≤ H → H + 1 ≤ R → 1 ≤ T →
      ∀ (D : Finset ℕ) (S : ℕ → Finset (ℕ × ℕ)) (F : ℕ → ℕ × ℕ → ℂ),
        (∀ d ∈ D, ∀ p ∈ S d, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ R) →
        ∀ B : ℝ, 0 ≤ B →
          (∀ t : ℝ, ∑ d ∈ D, ‖∑ p ∈ S d, F d p *
            (Complex.exp (Complex.I * (Real.log (p.1 : ℝ) * t : ℝ)) *
              Complex.exp (Complex.I * (Real.log (p.2 : ℝ) * t : ℝ)))‖ ≤ B) →
          (∑ d ∈ D, ‖∑ p ∈ S d, if p.1 * p.2 ≤ H then F d p else 0‖) ≤
            2 * (1 + Real.log (1 + Real.log ((H : ℝ) + 1 / 2) * T)) * B +
              C * (R : ℝ) / T * (∑ d ∈ D, ∑ p ∈ S d, ‖F d p‖) := by
  classical
  obtain ⟨C, hC, hcut⟩ := linArcPrime_perron_cutoff
  refine ⟨C, hC, ?_⟩
  intro H R T hH hHR hT D S F hS B hB hbound
  have hTT : -T ≤ T := by linarith
  let β := Real.log ((H : ℝ) + 1 / 2)
  have hβ : 0 < β := by
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    exact Real.log_pos (by linarith)
  let K (t : ℝ) := Real.sin (β * t) / (Real.pi * t)
  let E (t : ℝ) (p : ℕ × ℕ) :=
    Complex.exp (Complex.I * (Real.log (p.1 : ℝ) * t : ℝ)) *
      Complex.exp (Complex.I * (Real.log (p.2 : ℝ) * t : ℝ))
  let G (d : ℕ) (t : ℝ) := ∑ p ∈ S d, F d p * E t p
  let J (p : ℕ × ℕ) := ∫ t in (-T)..T, E t p * (K t : ℂ)
  let err := C * (R : ℝ) / T
  have hE (p : ℕ × ℕ) : Continuous (fun t => E t p) := by unfold E; fun_prop
  have hG (d : ℕ) : Continuous (G d) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (hE p)
  obtain ⟨hKc, hKa⟩ := LeanLab.PNTPort.BV.kernel_integrable hβ T
  have hc (d : ℕ) :
      (∑ p ∈ S d, F d p * J p) = ∫ t in (-T)..T, G d t * (K t : ℂ) := by
    have hi (p : ℕ × ℕ) :
        IntervalIntegrable (fun t => F d p * (E t p * (K t : ℂ))) volume (-T) T :=
      (hKc.continuousOn_mul (hE p).continuousOn).const_mul _
    simp only [G, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum (fun p _ => hi p)]
    exact sum_congr rfl fun p _ => by dsimp only [J]; rw [intervalIntegral.integral_const_mul]
  have hGi (d : ℕ) : IntervalIntegrable (fun t => ‖G d t‖ * |K t|) volume (-T) T :=
    hKa.continuousOn_mul (hG d).norm.continuousOn
  have hnorm (d : ℕ) :
      ‖∫ t in (-T)..T, G d t * (K t : ℂ)‖ ≤ ∫ t in (-T)..T, ‖G d t‖ * |K t| := by
    exact intervalIntegral.norm_integral_le_of_norm_le hTT
      (Filter.Eventually.of_forall fun t _ => by simp [Complex.norm_real, Real.norm_eq_abs])
      (hGi d)
  have hd (d : ℕ) (hd : d ∈ D) :
      ‖∑ p ∈ S d, if p.1 * p.2 ≤ H then F d p else 0‖ ≤
        (∫ t in (-T)..T, ‖G d t‖ * |K t|) + err * ∑ p ∈ S d, ‖F d p‖ := by
    have he (p : ℕ × ℕ) :
        (if p.1 * p.2 ≤ H then F d p else 0) =
          F d p * J p + F d p * ((if p.1 * p.2 ≤ H then 1 else 0) - J p) := by
      split_ifs <;> ring
    simp_rw [he, sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add (by rw [hc]; exact hnorm d) ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp₁, hp₂, hpR⟩ := hS d hd p hp
    rw [norm_mul, mul_comm err, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hcut H R p.1 p.2 T hH hHR hp₁ hp₂ hpR hT) (norm_nonneg _)
  have hmain :
      (∑ d ∈ D, ∫ t in (-T)..T, ‖G d t‖ * |K t|) ≤
        2 * (1 + Real.log (1 + β * T)) * B := by
    rw [← intervalIntegral.integral_finsetSum (fun d _ => hGi d)]
    calc
      _ ≤ ∫ t in (-T)..T, B * |K t| := by
        apply intervalIntegral.integral_mono_on hTT
        · convert IntervalIntegrable.sum D (fun d _ => hGi d) using 1
          ext t
          rw [Finset.sum_apply]
        · exact hKa.const_mul B
        · intro t _
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hbound t) (abs_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, mul_comm (2 * _) B]
        exact mul_le_mul_of_nonneg_left (LeanLab.PNTPort.Perron.integral_abs_sin_div_le T hT β hβ) hB
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add hmain le_rfl

end LeanLab.Teravainen2016.P06
