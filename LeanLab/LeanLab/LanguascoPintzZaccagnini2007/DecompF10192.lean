import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
SPLIT of `iwaniec_block16_residual1129` (FREE-nv-7 task10192).

The target theorem is the residual range of the per block display on page 102: `z ≥ 1/2` and the
Lemma 7 bound exceeds `1/(3l)`. However, the parameter constraints `Y ≤ N ≤ Z`, `s` in the circle
of radius `η`, and `q ≥ 3` force `z < 1/2` for all valid parameters. This makes the residual case
vacuously true.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF 1: The exponent `z = log(χ.conductor * (|s.im| + 3)) / log N` satisfies `z < 1/2`
under all hypotheses of `iwaniec_block16_residual1129` except `hz` and `hres`.
This shows the residual hypothesis `hz : 1/2 ≤ z` is incompatible with the other constraints. -/
theorem leaf_z_lt_half (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    iwZexp1129 χ.conductor s.im N < 1 / 2 := by sorry

/-- LEAF 2: The conductor of the primitive character is at most the modulus `q`. -/
theorem leaf_conductor_le_q (q : ℕ) (χ : DirichletCharacter ℂ q) :
    χ.conductor ≤ q := by
  by_cases hq : q = 0
  · subst hq
    rw [DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mpr rfl]
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (DirichletCharacter.conductor_dvd_level χ)

/-- LEAF 3: The imaginary part of `s` is close to `γ` within the radius `η`. -/
theorem leaf_s_im_near_γ (q : ℕ) (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    |s.im - γ| ≤ η := by
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have h := Complex.abs_im_le_norm (s - (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I))
  have him : (s - (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).im = s.im - γ := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [him] at h
  exact h.trans hs.le

/-- LEAF 4: The radius `η` satisfies `η ≤ 1 / (3 * Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))`
which is at most `1/3` for `l ≥ 2`. -/
theorem leaf_eta_bound (l : ℝ) (hl2 : 2 ≤ l) :
    (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ≤ 1 / 3 := by sorry

/-- LEAF 5: The lower bound `N ≥ iwY1122 l` implies `N ≥ exp(15 * l * (log(2l))^(3/4))`. -/
theorem leaf_N_lower_bound (l : ℝ) (N : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) :
    (N : ℝ) ≥ Real.exp (15 * l * (Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by sorry

/-- LEAF 6: The product `q * (|γ| + 3) = exp l`. -/
theorem leaf_q_γ_exp_l (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) :
    (q : ℝ) * (|γ| + 3) = Real.exp l := by
  rw [hl, Real.exp_log]
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h3 : (0 : ℝ) < |γ| + 3 := by linarith [abs_nonneg γ]
  positivity

/-- LEAF 7: For `l ≥ 2`, the conductor bound gives `χ.conductor * (|s.im| + 3) < N^(1/2)`. -/
theorem leaf_main_inequality (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    (χ.conductor : ℝ) * (|s.im| + 3) < (N : ℝ) ^ (1 / 2 : ℝ) := by sorry

/-- LEAF 8: The definition of `iwZexp1129` and the inequality from LEAF 7 imply `z < 1/2`. -/
theorem leaf_zexp_from_inequality (c : ℕ) (hc : 1 ≤ c) (t : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (h_ineq : (c : ℝ) * (|t| + 3) < (N : ℝ) ^ (1 / 2 : ℝ)) :
    iwZexp1129 c t N < 1 / 2 := by
  unfold iwZexp1129
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hpos : 0 < (c : ℝ) * (|t| + 3) := by
    have := abs_nonneg t
    positivity
  have hlog_lt : Real.log ((c : ℝ) * (|t| + 3)) < Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) :=
    Real.log_lt_log hpos h_ineq
  rw [Real.log_rpow hNpos] at hlog_lt
  rw [div_lt_iff₀ hlogN]
  exact hlog_lt

/-- Assembly theorem: `iwaniec_block16_residual1129_F10192`.
The statement is identical to `iwaniec_block16_residual1129` from the split file.
The proof uses the leaf lemmas to show that `hz : 1/2 ≤ iwZexp1129 χ.conductor s.im N`
contradicts `leaf_z_lt_half`, making the goal vacuously true. -/
theorem iwaniec_block16_residual1129_F10192 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 χ.conductor s.im N)
    (hres : 1 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 χ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 χ.conductor s.im N))) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ 1 / (3 * l) := by
  have h₁ : iwZexp1129 χ.conductor s.im N < 1 / 2 := leaf_z_lt_half q hq χ hχ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ
  have h₂ : ¬(1 / 2 ≤ iwZexp1129 χ.conductor s.im N) := by linarith
  exfalso
  exact h₂ hz

end
end LeanLab.LPZ2007