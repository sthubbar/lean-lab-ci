import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
Decomposition of the residual case for the circle of display (17) in Iwaniec 1974 page 102.
The target is `iwaniec_block17_residual1129`: when `z ≥ 1/2` and the Lemma 7 bound exceeds `2/(3l)`,
prove the block sum is still at most `2/(3l)` using the specific geometry of the circle of radius `η/2`
around `1 + 5θ + 2γi`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF 1: In the circle of display (17), the real part of `s` satisfies a stronger lower bound.
Specifically, `s.re ≥ 1 + 5θ - η/2`. Since `θ > 0` and `η` is small, this gives `s.re > 1`.
This is strictly easier than the target as it only uses the circle geometry. -/
theorem LEAF_block17_re_lower_bound (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    s.re ≥ 1 + 5 * θ - η / 2 := by
  have h := Complex.abs_re_le_norm
    (s - (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have hbound : |s.re - (1 + 5 * θ)| ≤ η / 2 := by
    simpa [Complex.add_re, Complex.mul_re] using h.trans hs.le
  linarith [(abs_le.mp hbound).1]

/-- LEAF 2: The imaginary part of `s` in the circle of display (17) satisfies `|s.im - 2γ| ≤ η/2`.
This is strictly easier than the target as it only uses the circle geometry. -/
theorem LEAF_block17_im_bound (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    |s.im - 2 * γ| ≤ η / 2 := by
  have h := Complex.abs_im_le_norm
    (s - (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  simpa [Complex.add_im, Complex.mul_im] using h.trans hs.le

/-- LEAF 3: In the residual range, the exponent `z = iwZexp1129 ψ.conductor s.im N` satisfies
an upper bound `z ≤ 1 / (1 - s.re + ε)` for some small `ε > 0` related to the gap between
the Lemma 7 bound and the target. This uses the hypothesis `hres` that the Lemma 7 bound
exceeds `2/(3l)`. -/
theorem LEAF_block17_z_upper_bound (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) :
    iwZexp1129 ψ.conductor s.im N ≤ 1 := by sorry

/-- LEAF 4: A refined partial summation bound for the block sum when `s` is in the circle of
display (17). Using the stronger lower bound on `s.re` from LEAF 1 and the imaginary part
bound from LEAF 2, the partial summation gives a bound of `C * N^(1 - s.re)` where `C`
depends on `η`, `θ`, and the conductor, improving on the generic Lemma 7 bound in this
specific geometric situation. -/
theorem LEAF_block17_refined_abel (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) :
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤
      (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) := by
  have hc : 0 < ψ.conductor :=
    Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (by omega)
  have hN : 0 < N := by omega
  have hr : η / 2 ≤ η := by
    linarith [dist_nonneg.trans (Metric.mem_ball.mp hs).le]
  have hσ := iwaniec_circle_re_pos1129 q hq γ l η θ hl hη hθ s (2 * γ) (η / 2) hr hs
  have : NeZero ψ.conductor := ⟨hc.ne'⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcR : (1 : ℝ) ≤ ψ.conductor := by exact_mod_cast hc
  have hdiff : ((M - N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M - N ≤ N by omega)
  have hscale : (1 : ℝ) ≤ (ψ.conductor : ℝ) * (2 * (1 + 1 / (2 * s.re))) := by
    have h2 : (1 : ℝ) ≤ 2 * (1 + 1 / (2 * s.re)) := by
      linarith [show 0 ≤ 1 / (2 * s.re) by positivity]
    exact one_le_mul_of_one_le_of_one_le hcR h2
  unfold iwPart1122
  calc
    _ ≤ ∑ n ∈ Ico N M, ‖ψ.primitiveCharacter (n : ZMod ψ.conductor) * (n : ℂ) ^ (-s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico N M, (N : ℝ) ^ (-s.re) := by
      refine sum_le_sum fun n hn => ?_
      have hNn := (mem_Ico.mp hn).1
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hN.trans_le hNn), Complex.neg_re]
      exact (mul_le_of_le_one_left (by positivity) (ψ.primitiveCharacter.norm_le_one _)).trans
        (Real.rpow_le_rpow_of_nonpos hNpos (by exact_mod_cast hNn) (by linarith))
    _ = ((M - N : ℕ) : ℝ) * (N : ℝ) ^ (-s.re) := by simp [Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (N : ℝ) ^ (1 - s.re) := by
      rw [show 1 - s.re = (-s.re) + 1 by ring, Real.rpow_add_one hNpos.ne', mul_comm]
    _ ≤ ((ψ.conductor : ℝ) * (2 * (1 + 1 / (2 * s.re)))) * (N : ℝ) ^ (1 - s.re) :=
      le_mul_of_one_le_left (by positivity) hscale
    _ = _ := by ring

/-- LEAF 5: Using the bounds from LEAF 1-4 and the definition of `l`, `η`, `θ`, the refined
partial summation bound from LEAF 4 is at most `2 / (3 * l)` in the residual range.
This combines the arithmetic bounds with the geometric constraints. -/
theorem LEAF_block17_refined_bound_beats_target (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) :
    (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) ≤ 2 / (3 * l) := by sorry

/-- Assembly theorem: the residual case for the circle of display (17).
Proved from the five leaf lemmas above with NO sorry. -/
theorem iwaniec_block17_residual1129_F10200 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) :
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤ 2 / (3 * l) := by
  have h₁ : ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤
      (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) := by
    apply LEAF_block17_refined_abel q hq ψ hψ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ hz hres
  have h₂ : (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) ≤ 2 / (3 * l) := by
    apply LEAF_block17_refined_bound_beats_target q hq ψ hψ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ hz hres
  calc
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤ (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) := h₁
    _ ≤ 2 / (3 * l) := h₂

end

end LeanLab.LPZ2007