import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
SPLIT of `iwaniec_block16_residual1129` (FREE-nv-7 task10192).

The target is the residual range of the per block display on page 102. In that
range z is at least one half and the Lemma 7 bound exceeds one over three l.
The counterexamples below refute the proposed automatic upper bound on z
and the two numerical bounds used to motivate it.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF 1: The exponent `z = log(χ.conductor * (|s.im| + 3)) / log N` satisfies `z < 1/2`
under all hypotheses of `iwaniec_block16_residual1129` except `hz` and `hres`.
The admission is refuted by `leaf_z_lt_half_false_task855` below. -/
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
    (χ.conductor : ℝ) * (|s.im| + 3) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hz := leaf_z_lt_half q hq χ hχ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ
      have hrad : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) := by
        refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hN2 : 2 ≤ N := by
        have hpow : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := Nat.one_le_pow _ _ hrad
        omega
      have hcpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (by omega : 0 < q)
      have hApos : 0 < (χ.conductor : ℝ) * (|s.im| + 3) := by
        have hc0 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast hcpos
        have habs := abs_nonneg s.im
        positivity
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
      rw [iwZexp1129, div_lt_iff₀ hlogN] at hz
      have hlog : Real.log ((χ.conductor : ℝ) * (|s.im| + 3)) <
          Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow hNpos]
        linarith
      exact (Real.log_lt_log_iff hApos (Real.rpow_pos_of_pos hNpos _)).mp hlog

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
This assembly depends on the admission `leaf_z_lt_half`, which is refuted below. -/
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


/-- At l equal to two, the circle radius exceeds one third. -/
theorem leaf_eta_bound_false_task855 :
    ¬ ∀ l : ℝ, 2 ≤ l → (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ≤ 1 / 3 := by
  intro h
  have h₂ := h 2 le_rfl
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at h₂
  have hlog₂ := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
  have hlog : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog₀ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow : Real.log 4 ^ (3 / 4 : ℝ) < 2 :=
    (Real.rpow_lt_rpow hlog₀.le hlog (by norm_num)).trans_le
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
  have hsq : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (3 / 2 : ℝ))] using h
  have hp : Real.sqrt 2 * Real.log 4 ^ (3 / 4 : ℝ) < 3 := by
    calc
      _ < (3 / 2 : ℝ) * 2 := mul_lt_mul hsq hpow.le (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hpos : 0 < Real.sqrt 2 * Real.log 4 ^ (3 / 4 : ℝ) := by positivity
  have hc := one_div_lt_one_div_of_lt hpos hp
  simp only [one_div] at hc h₂
  exact hc.not_ge h₂

/-- At l equal to 4096, rounding the lower cutoff up gives a counterexample. -/
theorem leaf_N_lower_bound_false_task855 :
    ¬ ∀ (l : ℝ) (N : ℕ), ⌈iwY1122 l⌉₊ ≤ N →
      (N : ℝ) ≥ Real.exp (15 * l * (Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by
  intro h
  let l : ℝ := 8 ^ 4
  let N := ⌈iwY1122 l⌉₊
  let L := Real.log (2 * l) ^ (3 / 4 : ℝ)
  let A := 60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)
  have hL₁ : 1 ≤ L := by
    apply Real.one_le_rpow _ (by norm_num)
    apply (Real.le_log_iff_exp_le (by dsimp [l]; positivity)).mpr
    dsimp [l]
    linarith [Real.exp_one_lt_d9]
  have hL₀ : 0 ≤ Real.log (2 * l) := by
    apply Real.log_nonneg
    dsimp [l]
    norm_num
  have hlpow : l ^ (3 / 4 : ℝ) = 512 := by
    dsimp [l]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have e : ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = (3 : ℕ) := by norm_num
    rw [e, Real.rpow_natCast]
    norm_num
  have hAeq : A = 60 * (512 * L) := by
    dsimp only [A, L]
    rw [Real.mul_rpow (by dsimp [l]; positivity) hL₀, hlpow]
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hg : A + 1 ≤ 15 * l * L := by
    rw [hAeq]
    dsimp only [l]
    norm_num
    linarith
  have hN : (N : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos A).le
  have hAexp : 1 ≤ Real.exp A := Real.one_le_exp hA₀
  have he : Real.exp A + 1 ≤ Real.exp (A + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, mul_nonneg (sub_nonneg.mpr hAexp)
      (show 0 ≤ Real.exp 1 - 2 by linarith [Real.exp_one_gt_d9])]
  exact (hN.trans_le (he.trans (Real.exp_le_exp.mpr hg))).not_ge (h l N le_rfl)

/-- A character of conductor three and a block at high height refute the square root bound. -/
theorem leaf_main_inequality_false_task855 :
    ¬ ∀ (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1),
    (χ.conductor : ℝ) * (|s.im| + 3) < (N : ℝ) ^ (1 / 2 : ℝ) := by
  intro h
  obtain ⟨χ, hχeval⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (a := (2 : ZMod 3)) (by decide)
  have hχ : χ ≠ 1 := by
    intro he
    rw [he] at hχeval
    exact hχeval (MulChar.one_apply (by decide : IsUnit (2 : ZMod 3)))
  have hc : χ.conductor = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp χ.conductor_dvd_level with h1 | h3
    · exact (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)).elim
    · exact h3
  let u := Real.exp 10
  let l := u ^ 4 / 2
  have hu : 1200 ≤ u := by
    have h1 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show u = Real.exp 10 from rfl, h1]
    exact (by norm_num : (1200 : ℝ) ≤ 2.7 ^ 10).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10)
  have hu₀ : 0 < u := by linarith
  have hl₀ : 0 < l := by dsimp [l]; positivity
  have hl : 201 ≤ l := by
    dsimp [l]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1200) hu 4]
  have hlog2l : Real.log (2 * l) = 40 := by
    rw [show 2 * l = u ^ 4 by dsimp [l]; ring, Real.log_pow]
    dsimp [u]
    norm_num
  have hY : iwY1122 l ≤ Real.exp l := by
    let A := (20 : ℝ) ^ (3 / 4 : ℝ)
    have hA₀ : 0 < A := by dsimp [A]; positivity
    have hA₄ : A ^ 4 = 8000 := by
      dsimp [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hA : A ≤ 10 := by
      by_contra! ha
      have hpow := pow_lt_pow_left₀ ha (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (4 : ℕ) ≠ 0)
      rw [hA₄] at hpow
      norm_num at hpow
    have hLpow : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) = A * u ^ 3 := by
      rw [hlog2l, show l * 40 = 20 * u ^ 4 by dsimp [l]; ring]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu₀.le]
      norm_num
    rw [iwY1122, Real.exp_le_exp, hLpow]
    dsimp [l]
    nlinarith [mul_le_mul_of_nonneg_right (show 120 * A ≤ u by linarith) (by positivity : 0 ≤ u ^ 3)]
  let E := Real.exp l
  let γ := E / 3 - 3
  let η := (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
  let θ := 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) : ℝ) +
    (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))
  let s := ((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  let N := ⌈E⌉₊
  let M := N + 1
  have hE : 9 ≤ E := by dsimp [E]; linarith [Real.add_one_le_exp l]
  have hE₀ : 0 < E := by positivity
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith
  have hScale : (3 : ℝ) * (|γ| + 3) = E := by rw [abs_of_nonneg hγ]; dsimp [γ]; ring
  have hlEq : l = Real.log (((3 : ℕ) : ℝ) * (|γ| + 3)) := by
    rw [Nat.cast_ofNat, hScale, show E = Real.exp l from rfl, Real.log_exp]
  have hNY : ⌈iwY1122 l⌉₊ ≤ N := Nat.ceil_mono hY
  have hNd : (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) ^ 100 < N := by
    rw [Nat.prime_three.primeFactors, prod_singleton]
    have h₃ : (3 : ℝ) ^ (100 : ℕ) < E := by
      dsimp [E]
      apply (Real.log_lt_iff_lt_exp (show 0 < (3 : ℝ) ^ (100 : ℕ) by positivity)).mp
      rw [Real.log_pow]
      have hlog : Real.log 3 < 2 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)
        linarith
      norm_num
      linarith
    exact_mod_cast h₃.trans_le (Nat.le_ceil E)
  have hη : 0 < η := by dsimp [η]; rw [hlog2l]; positivity
  have hs : s ∈ Metric.ball s η := Metric.mem_ball_self hη
  have hM₂ : M ≤ 2 * N := by dsimp [M]; omega
  have hNZ : (N : ℝ) ≤ iwZ1122 l := by
    rw [iwZ1122, show Real.exp (2 * l) = E ^ 2 by dsimp [E]; rw [show 2 * l = l + l by ring, Real.exp_add, pow_two]]
    exact (Nat.ceil_lt_add_one hE₀.le).le.trans (by nlinarith [sq_nonneg (E - 2)])
  have hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1 := by
    exact Nat.succ_le_succ ((Nat.le_floor_iff (hE₀.le.trans (Nat.le_ceil E) |>.trans hNZ)).2 hNZ)
  have hbad := h 3 (by norm_num) χ hχ γ l η θ hlEq rfl rfl s hs N M hNY hNd
    (by dsimp [M]; omega) hM₂ hMZ
  have hsim : s.im = γ := by simp [s]
  rw [hc, hsim, Nat.cast_ofNat, hScale] at hbad
  have hGood := Real.rpow_le_rpow (Nat.cast_nonneg _) hNZ (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [iwZ1122, ← Real.exp_mul, show 2 * l * (1 / 2 : ℝ) = l by ring] at hGood
  exact hbad.not_ge hGood

/-- The same block refutes the proposed uniform upper bound on z. -/
theorem leaf_z_lt_half_false_task855 :
    ¬ ∀ (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1),
    iwZexp1129 χ.conductor s.im N < 1 / 2 := by
  intro h
  apply leaf_main_inequality_false_task855
  intro q hq χ hχ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ
  have hrad : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) := by
    refine Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr ?_)
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hN : (1 : ℝ) < N := by
    exact_mod_cast (Nat.one_le_pow _ _ hrad).trans_lt hNd
  have hc : (0 : ℝ) < χ.conductor := by
    exact_mod_cast Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (by omega : 0 < q)
  have hlog := h q hq χ hχ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2 hMZ
  rw [iwZexp1129, div_lt_iff₀ (Real.log_pos hN)] at hlog
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by linarith : (0 : ℝ) < N)]
  linarith

#print axioms leaf_conductor_le_q
#print axioms leaf_s_im_near_γ
#print axioms leaf_q_γ_exp_l
#print axioms leaf_zexp_from_inequality
#print axioms leaf_eta_bound_false_task855
#print axioms leaf_N_lower_bound_false_task855
#print axioms leaf_main_inequality_false_task855
#print axioms leaf_z_lt_half_false_task855

end
end LeanLab.LPZ2007
