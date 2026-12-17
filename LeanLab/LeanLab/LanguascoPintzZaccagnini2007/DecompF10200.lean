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
The radius bounds the displacement along the real axis. -/
theorem LEAF_block17_re_lower_bound (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    s.re ≥ 1 + 5 * θ - η / 2 := by
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have hre := Complex.abs_re_le_norm
    (s - (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))
  have hh := (abs_le.mp (hre.trans hs.le)).1
  simp at hh
  linarith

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
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have hi := Complex.abs_im_le_norm
    (s - (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))
  simpa using hi.trans hs.le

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
display 17. The block contains at most N terms and the character norm is at most one.
The positive real part gives the stated power of N. -/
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
  have hη₀ : 0 < η := by
    have h := Metric.mem_ball.mp hs
    linarith [dist_nonneg (x := s) (y := (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))]
  have hs₀ : 0 < s.re :=
    iwaniec_circle_re_pos1129 q hq γ l η θ hl hη hθ s (2 * γ) (η / 2) (by linarith) hs
  have hN₀ : (0 : ℝ) < N :=
    (Real.exp_pos _).trans_le ((Nat.le_ceil (iwY1122 l)).trans (by exact_mod_cast hNY))
  have hC : (1 : ℝ) ≤ ψ.conductor := by
    exact_mod_cast Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (by omega : 0 < q)
  have hC2 : (1 : ℝ) ≤ (ψ.conductor : ℝ) * (2 * (1 + 1 / (2 * s.re))) := by
    have hfac : (1 : ℝ) ≤ 2 * (1 + 1 / (2 * s.re)) := by
      linarith [show (0 : ℝ) ≤ 1 / (2 * s.re) by positivity]
    exact one_le_mul_of_one_le_of_one_le hC hfac
  calc
    _ ≤ ∑ n ∈ Ico N M, ‖ψ.primitiveCharacter (n : ZMod ψ.conductor) * (n : ℂ) ^ (-s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico N M, (N : ℝ) ^ (-s.re) := by
      refine sum_le_sum fun n hn => ?_
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (hN₀.trans_le hNn), Complex.neg_re]
      exact (mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)).trans
        (Real.rpow_le_rpow_of_nonpos hN₀ hNn (neg_nonpos.mpr hs₀.le))
    _ ≤ (N : ℝ) ^ (1 - s.re) := by
      rw [sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.rpow_add hN₀, Real.rpow_one]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (Ico N M).card ≤ N by rw [Nat.card_Ico]; omega)
    _ ≤ _ := by
      calc
        _ ≤ (N : ℝ) ^ (1 - s.re) * ((ψ.conductor : ℝ) * (2 * (1 + 1 / (2 * s.re)))) :=
          le_mul_of_one_le_right (by positivity) hC2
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
This assembly depends on the admitted bound `LEAF_block17_refined_bound_beats_target`.
The counterexample below refutes that bound. -/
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


/-- A point in the left half of the display 17 circle refutes both proposed numerical bounds. -/
theorem iwaniec_block17_numeric_false_task855 :
    ¬ ∀ (q : ℕ) (_hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (_hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (_hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (_hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (_hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (_hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (_hNY : ⌈iwY1122 l⌉₊ ≤ N) (_hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (_hNM : N < M) (_hM2 : M ≤ 2 * N) (_hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (_hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (_hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))),
    iwZexp1129 ψ.conductor s.im N ≤ 1 ∨
    (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) * (2 * (1 + 1 / (2 * s.re))) ≤ 2 / (3 * l) := by
  intro h
  obtain ⟨ψ, hψeval⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (a := (2 : ZMod 3)) (by decide)
  have hψ : ψ ≠ 1 := by
    intro he
    rw [he] at hψeval
    exact hψeval (MulChar.one_apply (by decide : IsUnit (2 : ZMod 3)))
  have hc : ψ.conductor = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp ψ.conductor_dvd_level with h1 | h3
    · exact (hψ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)).elim
    · exact h3
  let l : ℝ := 500000000000
  have hl : 201 ≤ l := by norm_num [l]
  have hl₀ : 0 < l := by linarith
  let L := Real.log (2 * l)
  have hL₁ : 1 ≤ L := by
    dsimp [L]
    apply (Real.le_log_iff_exp_le (by positivity)).2
    linarith [Real.exp_one_lt_d9]
  have hL₂₈ : L ≤ 28 := by
    dsimp [L]
    apply (Real.log_le_iff_le_exp (by positivity)).2
    rw [show Real.exp 28 = Real.exp 1 ^ 28 by rw [← Real.exp_nat_mul]; norm_num]
    exact (by norm_num [l] : 2 * l ≤ (2.7 : ℝ) ^ (28 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 28)
  let A := (l * L) ^ (3 / 4 : ℝ)
  have hA₀ : 0 < A := by positivity
  have hA₄ : A ^ 4 = (l * L) ^ 3 := by
    dsimp [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hA₁ : 100000000 ≤ A := by
    by_contra! ha
    have hp := pow_lt_pow_left₀ ha hA₀.le (by decide : (4 : ℕ) ≠ 0)
    rw [hA₄] at hp
    have hmin := pow_le_pow_left₀ hl₀.le
      (show l ≤ l * L from le_mul_of_one_le_right hl₀.le hL₁) 3
    norm_num [l] at hmin hp
    linarith
  have hA₂ : A ≤ 7500000000 := by
    by_contra! ha
    have hp := pow_lt_pow_left₀ ha (by norm_num : (0 : ℝ) ≤ 7500000000) (by decide : (4 : ℕ) ≠ 0)
    rw [hA₄] at hp
    have hmax := pow_le_pow_left₀ (show 0 ≤ l * L by positivity)
      (show l * L ≤ l * 28 from mul_le_mul_of_nonneg_left hL₂₈ hl₀.le) 3
    norm_num [l] at hmax hp
    linarith
  let E := Real.exp l
  let F := Real.exp (9 * l / 10)
  have hE₉ : 9 ≤ E := by dsimp [E]; linarith [Real.add_one_le_exp l]
  have hE₀ : 0 < E := by positivity
  have hF₀ : 0 < F := by positivity
  have hF₁ : 1 ≤ F := by dsimp [F]; exact Real.one_le_exp (by positivity)
  have hFE : F + 1 < E := by
    have hgap : 2 < Real.exp (l / 10) := by linarith [Real.add_one_le_exp (l / 10)]
    have heq : E = F * Real.exp (l / 10) := by
      dsimp [E, F]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    nlinarith [mul_pos hF₀ (sub_pos.mpr hgap)]
  let γ := E / 3 - 3
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith
  have hScale : (3 : ℝ) * (|γ| + 3) = E := by rw [abs_of_nonneg hγ]; dsimp [γ]; ring
  have hlEq : l = Real.log (((3 : ℕ) : ℝ) * (|γ| + 3)) := by
    rw [Nat.cast_ofNat, hScale, show E = Real.exp l from rfl, Real.log_exp]
  let η := (Real.sqrt l * L ^ (3 / 4 : ℝ))⁻¹
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hη : 1 / 10000000 ≤ η := by
    have hsqrt : Real.sqrt l ≤ 750000 := by
      nlinarith [Real.sq_sqrt hl₀.le, Real.sqrt_nonneg l]
    have hLpow : L ^ (3 / 4 : ℝ) ≤ 13 := by
      by_contra! hb
      have hp := pow_lt_pow_left₀ hb (by norm_num : (0 : ℝ) ≤ 13) (by decide : (4 : ℕ) ≠ 0)
      have heq : (L ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = L ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ L)]
        norm_num
      rw [heq] at hp
      norm_num at hp
      have hbound := pow_le_pow_left₀ (by positivity : 0 ≤ L) hL₂₈ 3
      norm_num at hbound
      linarith
    dsimp [η]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hm : Real.sqrt l * L ^ (3 / 4 : ℝ) ≤ 750000 * 13 :=
      mul_le_mul hsqrt hLpow (by positivity) (by norm_num)
    exact hm.trans (by norm_num)
  let θ := 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) : ℝ) + A))
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hθ : θ ≤ 1 / 4000000000000 := by
    dsimp [θ]
    rw [Nat.prime_three.primeFactors, prod_singleton, Nat.cast_ofNat]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let s := ((1 + 5 * θ - 9 * η / 20 : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I
  have hsim : s.im = 2 * γ := by simp [s]
  have hsre : s.re = 1 + 5 * θ - 9 * η / 20 := by simp [s]
  have hsr : s.re < 1 := by rw [hsre]; linarith
  have hsp : 0 < s.re := by
    have hη1 : η ≤ 1 := by
      dsimp [η]
      apply inv_le_one_of_one_le₀
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith))
        (Real.one_le_rpow hL₁ (by norm_num))
    have hθ₀ : 0 ≤ θ := by
      dsimp [θ]
      rw [Nat.prime_three.primeFactors, prod_singleton, Nat.cast_ofNat]
      positivity
    rw [hsre]
    linarith
  have hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hd : s - (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) =
        ((-(9 * η / 20) : ℝ) : ℂ) := by push_cast [s]; ring
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  let N := ⌈F⌉₊
  let M := N + 1
  have hNY : ⌈iwY1122 l⌉₊ ≤ N := by
    apply Nat.ceil_mono
    exact Real.exp_le_exp.mpr (by change 60 * A ≤ 9 * l / 10; linarith [show l = 500000000000 from rfl])
  have hNd : (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) ^ 100 < N := by
    rw [Nat.prime_three.primeFactors, prod_singleton]
    have h₃ : (3 : ℝ) ^ (100 : ℕ) < F := by
      dsimp [F]
      apply (Real.log_lt_iff_lt_exp (show 0 < (3 : ℝ) ^ (100 : ℕ) by positivity)).mp
      rw [Real.log_pow]
      have hlog : Real.log 3 < 2 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
        linarith
      norm_num
      linarith [show l = 500000000000 from rfl]
    exact_mod_cast h₃.trans_le (Nat.le_ceil F)
  have hNF : (N : ℝ) < E := (Nat.ceil_lt_add_one hF₀.le).trans hFE
  have hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1 := by
    have hEZ : E ≤ iwZ1122 l := by dsimp [E, iwZ1122]; exact Real.exp_le_exp.mpr (by linarith)
    exact Nat.succ_le_succ ((Nat.le_floor_iff (hE₀.le.trans hEZ)).2 (hNF.le.trans hEZ))
  have hN : (1 : ℝ) < N := by
    have h : 1 < F := by
      dsimp [F]
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by positivity)
    exact h.trans_le (Nat.le_ceil F)
  let z := iwZexp1129 ψ.conductor s.im N
  have hz : 1 < z := by
    dsimp [z, iwZexp1129]
    apply (lt_div_iff₀ (Real.log_pos hN)).2
    rw [one_mul, hc, hsim, Nat.cast_ofNat, abs_of_nonneg (by positivity : 0 ≤ 2 * γ)]
    have h3γ : E ≤ 3 * (2 * γ + 3) := by dsimp [γ]; linarith
    exact Real.log_lt_log (by positivity) (hNF.trans_le h3γ)
  have hz' : 1 / 2 ≤ z := by linarith
  have heps : iwEpsK1129 (600 * z) ≤ 1 / 25920000 := by
    have hlog : 8 ≤ Real.log (6 * (600 * z)) := by
      apply (Real.le_log_iff_exp_le (by positivity)).2
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le
        (show Real.exp 1 ≤ (2.75 : ℝ) by linarith [Real.exp_one_lt_d9]) 8
      rw [show Real.exp 1 ^ 8 = Real.exp 8 by rw [← Real.exp_nat_mul]; norm_num] at h
      norm_num at h
      linarith
    rw [iwEpsK1129, ← mul_inv, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hpow : (1800 : ℝ) ^ 2 ≤ (3 * (600 * z)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hm := mul_le_mul hpow hlog (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg (3 * (600 * z)))
    norm_num at hm
    exact hm
  have hres : 2 / (3 * l) < iwGammaK1129 (200 * z) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
    have hΓ : 1 ≤ iwGammaK1129 (200 * z) := by
      apply Real.one_le_exp
      positivity
    have hrpow : 1 ≤ (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
      apply Real.one_le_rpow hN.le
      rw [hsre]
      linarith
    exact (by norm_num [l] : 2 / (3 * l) < 1).trans_le (one_le_mul_of_one_le_of_one_le hΓ hrpow)
  have hM2 : M ≤ 2 * N := by dsimp [M]; omega
  have hbad := h 3 (by norm_num) ψ hψ γ l η θ hlEq rfl rfl s hs N M hNY hNd
    (by dsimp [M]; omega) hM2 hMZ hz' hres
  rcases hbad with hbad | hbad
  · exact hz.not_ge hbad
  · have hrpow := Real.one_le_rpow hN.le (sub_nonneg.mpr hsr.le)
    have hfact : 1 ≤ (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) *
        (2 * (1 + 1 / (2 * s.re))) := by
      have hpos : 0 ≤ 1 / (2 * s.re) := by positivity
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num [hc]) hrpow) (by linarith)
    exact (by norm_num [l] : 2 / (3 * l) < 1).not_ge (hfact.trans hbad)

#print axioms LEAF_block17_re_lower_bound
#print axioms LEAF_block17_im_bound
#print axioms LEAF_block17_refined_abel
#print axioms iwaniec_block17_numeric_false_task855

end

end LeanLab.LPZ2007
