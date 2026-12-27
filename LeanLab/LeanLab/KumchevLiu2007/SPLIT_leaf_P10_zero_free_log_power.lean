import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy

/-!
Split of the zero free logarithm power estimate in
SPLIT_P10_vonMangoldt_energy. The classical zero free region away from a real
zero of a real character, Siegel's bound for the exceptional real zero, and two
elementary comparisons of the modulus and height with a logarithm power give
the statement. The four leaf inputs carry sorry. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: the classical zero free region for a primitive character, away from
a real zero of a real character, with denominator the modulus logarithm plus
the two thirds and one third logarithm product at the height. -/
theorem leaf_P10_classical_zero_free_region :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        ¬ (ρ.im = 0 ∧ χ ^ 2 = 1) →
        ρ.re ≤ 1 - c0 / (Real.log (q : ℝ) +
          (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: Siegel's zero bound for a real zero of a real primitive character,
a power saving in the modulus with any positive exponent. -/
theorem leaf_P10_siegel_real_zero_power :
    ∀ δ : ℝ, 0 < δ → ∃ c1 : ℝ, 0 < c1 ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im = 0 →
        ρ.re ≤ 1 - c1 * (q : ℝ) ^ (-δ) := by
  intro δ hδ
  obtain ⟨cs, hcs, hsz⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero δ hδ
  set c1 : ℝ := cs * (8 : ℝ) ^ (-δ) with hc1def
  have hc1 : 0 < c1 := by
    rw [hc1def]
    exact mul_pos hcs (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c1, hc1, ?_⟩
  intro q _ χ hprim hsq ρ hzero hre0 hre1 him
  by_cases hq1 : q = 1
  · subst q
    have hρeq : ρ = ((ρ.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    have hζ : riemannZeta ((ρ.re : ℝ) : ℂ) = 0 := by
      have h := hzero
      rw [hρeq, DirichletCharacter.LFunction_modOne_eq] at h
      exact h
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hre0 hre1).2
    rw [hζ, Complex.zero_re] at hneg
    exact absurd hneg (lt_irrefl (0 : ℝ))
  · have hχne : χ ≠ 1 := by
      intro h
      rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hprim
      exact hq1 hprim.symm
    set M : ℕ := 8 * q with hMdef
    haveI : NeZero M := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne q)⟩
    have hd : q ∣ M := Dvd.intro_left 8 rfl
    have hM8 : 8 ≤ M := by
      rw [hMdef]
      have hq1n : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      calc (8 : ℕ) = 8 * 1 := by ring
        _ ≤ 8 * q := Nat.mul_le_mul_left 8 hq1n
    have hρeq : ρ = ((ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hzero_r : χ.LFunction ((ρ.re : ℝ) : ℂ) = 0 := by
      rw [← hρeq]; exact hzero
    have hlift_zero :
        (DirichletCharacter.changeLevel hd χ).LFunction ((ρ.re : ℝ) : ℂ) = 0 := by
      rw [LeanLab.PNTPort.DirichletZF.L_lift hd hχne, hzero_r, zero_mul]
    have hb := hsz M hM8 (DirichletCharacter.changeLevel hd χ)
      (LeanLab.PNTPort.DirichletZF.lift_ne_one hd hχne)
      (LeanLab.PNTPort.DirichletZF.lift_sq hd hsq)
      ρ.re hre1.le hlift_zero
    have hqpos : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hMcast : (M : ℝ) = 8 * (q : ℝ) := by
      rw [hMdef]; push_cast; ring
    have hmul : (M : ℝ) ^ (-δ) = (8 : ℝ) ^ (-δ) * (q : ℝ) ^ (-δ) := by
      rw [hMcast, Real.mul_rpow (by norm_num) hqpos.le]
    rw [hmul] at hb
    have hrew : c1 * (q : ℝ) ^ (-δ) = cs * ((8 : ℝ) ^ (-δ) * (q : ℝ) ^ (-δ)) := by
      rw [hc1def]; ring
    rw [hrew]
    exact hb

private lemma one_lt_log_abs_add_three_w4z8kn (t : ℝ) :
    (1 : ℝ) < Real.log (|t| + 3) := by
  have h3 : (3 : ℝ) ≤ |t| + 3 := by
    have := abs_nonneg t
    linarith
  have hlog : Real.log 3 ≤ Real.log (|t| + 3) := by
    apply Real.log_le_log (by norm_num) h3
  have h13 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa using h
  linarith

/-- LEAF: the classical denominator is bounded by a constant multiple of
`(log y)^(3/4)` once the modulus is at most `(log y)^(B + 1)` and the height
is at most `y`. -/
theorem leaf_P10_classical_denominator_bound (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ t : ℝ, |t| ≤ y →
        Real.log (q : ℝ) +
          (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) ≤
          C * Real.log y ^ (3 / 4 : ℝ) := by
  set K : ℝ := (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) with hKdef
  set C₁ : ℝ := (B + 1) * (4 / 3) with hC₁def
  set C₂ : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * K with hC₂def
  have hC₁pos : 0 < C₁ := by
    rw [hC₁def]
    have hB1 : 0 < B + 1 := by linarith
    positivity
  have hC₂pos : 0 < C₂ := by
    rw [hC₂def, hKdef]
    positivity
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (3 : ℝ)] with y hLge hy3
  intro q _ hq t ht
  have hLpos : 0 < Real.log y := by linarith
  have hqpos : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hxpos : 0 < |t| + 3 := by positivity
  have hlogx_gt1 : (1 : ℝ) < Real.log (|t| + 3) := one_lt_log_abs_add_three_w4z8kn t
  have hlogx_pos : 0 < Real.log (|t| + 3) := by linarith
  have hloglogx_pos : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlogx_gt1
  have hxle : |t| + 3 ≤ y ^ 2 := by
    have h1 : |t| + 3 ≤ y + 3 := by linarith
    have h2 : y + 3 ≤ y ^ 2 := by nlinarith
    linarith
  have hlog_le : Real.log (|t| + 3) ≤ 2 * Real.log y := by
    have h := Real.log_le_log hxpos hxle
    rwa [Real.log_pow] at h
  have hpow1 : (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) ≤
      (2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ) := by
    calc (Real.log (|t| + 3)) ^ (2 / 3 : ℝ)
        ≤ (2 * Real.log y) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hlogx_pos.le hlog_le (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hLpos.le]
  have hloglog_le : Real.log (Real.log (|t| + 3)) ≤ Real.log (2 * Real.log y) :=
    Real.log_le_log hlogx_pos hlog_le
  have hpow2a : (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) ≤
      (Real.log (2 * Real.log y)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hloglogx_pos.le hloglog_le (by norm_num)
  have h2Lpos : 0 < 2 * Real.log y := by positivity
  have hlog2L : Real.log (2 * Real.log y) ≤ 4 * (2 * Real.log y) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div h2Lpos.le (show (0 : ℝ) < 1 / 4 by norm_num)
    calc Real.log (2 * Real.log y) ≤ (2 * Real.log y) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := h
      _ = 4 * (2 * Real.log y) ^ (1 / 4 : ℝ) := by
          rw [div_eq_mul_inv]
          have h4 : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
          rw [h4, mul_comm]
  have hpow2b : (Real.log (2 * Real.log y)) ^ (1 / 3 : ℝ) ≤
      K * Real.log y ^ (1 / 12 : ℝ) := by
    have hbase : Real.log (2 * Real.log y) ≤
        4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.log y ^ (1 / 4 : ℝ) := by
      calc Real.log (2 * Real.log y) ≤ 4 * (2 * Real.log y) ^ (1 / 4 : ℝ) := hlog2L
        _ = 4 * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.log y ^ (1 / 4 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hLpos.le]
        _ = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.log y ^ (1 / 4 : ℝ) := by ring
    have hlog2Lpos : 0 < Real.log (2 * Real.log y) := Real.log_pos (by linarith)
    have hbase_nonneg : 0 ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.log y ^ (1 / 4 : ℝ) := by
      positivity
    calc (Real.log (2 * Real.log y)) ^ (1 / 3 : ℝ)
        ≤ (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.log y ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hlog2Lpos.le hbase (by norm_num)
      _ = (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) *
            (Real.log y ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _)]
      _ = K * Real.log y ^ (1 / 12 : ℝ) := by
          rw [← hKdef]
          congr 1
          rw [← Real.rpow_mul hLpos.le]
          norm_num
  have hpow2 : (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) ≤
      K * Real.log y ^ (1 / 12 : ℝ) := hpow2a.trans hpow2b
  set T : ℝ := (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
    (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) with hTdef
  have hterm : T ≤ C₂ * Real.log y ^ (3 / 4 : ℝ) := by
    have hb_nonneg : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ) := by
      positivity
    have hprod : T ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ)) *
        (K * Real.log y ^ (1 / 12 : ℝ)) := by
      rw [hTdef]
      exact mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hloglogx_pos.le _) hb_nonneg
    have hLadd : Real.log y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 12 : ℝ) =
        Real.log y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    calc T ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ)) *
          (K * Real.log y ^ (1 / 12 : ℝ)) := hprod
      _ = C₂ * Real.log y ^ (3 / 4 : ℝ) := by
          rw [hC₂def]
          calc ((2 : ℝ) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ)) *
                (K * Real.log y ^ (1 / 12 : ℝ))
              = ((2 : ℝ) ^ (2 / 3 : ℝ) * K) *
                  (Real.log y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 12 : ℝ)) := by ring
            _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * K) * Real.log y ^ (3 / 4 : ℝ) := by rw [hLadd]
  have hlogq : Real.log (q : ℝ) ≤ C₁ * Real.log y ^ (3 / 4 : ℝ) := by
    have hlogq_le : Real.log (q : ℝ) ≤ (B + 1) * Real.log (Real.log y) := by
      have hlogmono := Real.log_le_log hqpos hq
      rwa [Real.log_rpow hLpos] at hlogmono
    have hlogL : Real.log (Real.log y) ≤ (4 / 3) * Real.log y ^ (3 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 3 / 4 by norm_num)
      calc Real.log (Real.log y) ≤ (Real.log y) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ) := h
        _ = (4 / 3) * Real.log y ^ (3 / 4 : ℝ) := by
            rw [div_eq_mul_inv]
            have h43 : ((3 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
            rw [h43, mul_comm]
    calc Real.log (q : ℝ) ≤ (B + 1) * Real.log (Real.log y) := hlogq_le
      _ ≤ (B + 1) * ((4 / 3) * Real.log y ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogL (by linarith)
      _ = C₁ * Real.log y ^ (3 / 4 : ℝ) := by rw [hC₁def]; ring
  calc Real.log (q : ℝ) + T
      ≤ C₁ * Real.log y ^ (3 / 4 : ℝ) + C₂ * Real.log y ^ (3 / 4 : ℝ) :=
        add_le_add hlogq hterm
    _ = (C₁ + C₂) * Real.log y ^ (3 / 4 : ℝ) := by ring

/-- LEAF: the modulus power saving with exponent `3 / (4 * (B + 1))` dominates
`1 / (log y)^(3/4)` once the modulus is at most `(log y)^(B + 1)`. -/
theorem leaf_P10_siegel_log_power_compare (B : ℝ) (hB : 0 < B) :
    ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) →
        1 / Real.log y ^ (3 / 4 : ℝ) ≤
          (q : ℝ) ^ (-(3 / (4 * (B + 1)) : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with y hL
  intro q _ hq
  have hLpos : 0 < Real.log y := by linarith
  have hqpos : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set δ : ℝ := 3 / (4 * (B + 1)) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    have hB1 : 0 < B + 1 := by linarith
    positivity
  have hpow : (Real.log y ^ (B + 1)) ^ (-δ) ≤ (q : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hqpos hq (by linarith)
  have hEq : (Real.log y ^ (B + 1)) ^ (-δ) = 1 / Real.log y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul hLpos.le]
    have hexp : (B + 1) * (-δ) = -(3 / 4 : ℝ) := by
      rw [hδdef]
      have hB1 : B + 1 ≠ 0 := by linarith
      field_simp [hB1]
    rw [hexp, Real.rpow_neg hLpos.le, one_div]
  rw [hEq] at hpow
  exact hpow

private lemma one_lt_log_abs_add_three (t : ℝ) :
    (1 : ℝ) < Real.log (|t| + 3) := by
  have h3 : (3 : ℝ) ≤ |t| + 3 := by
    have := abs_nonneg t
    linarith
  have hlog : Real.log 3 ≤ Real.log (|t| + 3) := by
    apply Real.log_le_log (by norm_num) h3
  have h13 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa using h
  linarith

private lemma classical_denominator_pos (q : ℕ) [NeZero q] (t : ℝ) :
    0 < Real.log (q : ℝ) +
      (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlogt : (1 : ℝ) < Real.log (|t| + 3) := one_lt_log_abs_add_three t
  have hlogtpos : 0 < Real.log (|t| + 3) := by linarith
  have hloglog : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlogt
  have hpow1 : 0 < (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hlogtpos _
  have hpow2 : 0 < (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hloglog _
  have hprod : 0 < (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) :=
    mul_pos hpow1 hpow2
  linarith

/-- The zero free logarithm power estimate, derived from the four leaves. -/
theorem leaf_P10_zero_free_log_power_split (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  obtain ⟨c0, hc0, hClassical⟩ := leaf_P10_classical_zero_free_region
  obtain ⟨C, hC, hDenBound⟩ := leaf_P10_classical_denominator_bound B hB
  let δ : ℝ := 3 / (4 * (B + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    have hB1 : 0 < B + 1 := by linarith
    positivity
  obtain ⟨c1, hc1, hSiegel⟩ := leaf_P10_siegel_real_zero_power δ hδ
  obtain hPowBound := leaf_P10_siegel_log_power_compare B hB
  let c : ℝ := min (c0 / C) c1
  have hc : 0 < c := lt_min (div_pos hc0 hC) hc1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hDenBound, hPowBound,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with y hDeny hPowy hLge
  intro q _ hqle χ hχ ρ hzero hre0 hre1 hγle
  have hqpos : 0 < (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    linarith
  have hLpos : 0 < Real.log y := by linarith
  have hL3pos : 0 < Real.log y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  by_cases hreal : ρ.im = 0 ∧ χ ^ 2 = 1
  · have hS := hSiegel q χ hχ hreal.2 ρ hzero hre0 hre1 hreal.1
    have hP := hPowy q hqle
    have hmul : c1 * (1 / Real.log y ^ (3 / 4 : ℝ)) ≤
        c1 * (q : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hP hc1.le
    have hc_le : c ≤ c1 := min_le_right _ _
    have hdiv : c / Real.log y ^ (3 / 4 : ℝ) ≤
        c1 / Real.log y ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hc_le (le_of_lt hL3pos)
    have hmul' : c1 / Real.log y ^ (3 / 4 : ℝ) ≤ c1 * (q : ℝ) ^ (-δ) := by
      rw [div_eq_mul_one_div]
      exact hmul
    linarith
  · have hCla := hClassical q χ hχ ρ hzero hre0 hre1 hreal
    set D : ℝ := Real.log (q : ℝ) +
      (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) with hDdef
    have hDpos : 0 < D := classical_denominator_pos q ρ.im
    have hDenIneq : D ≤ C * Real.log y ^ (3 / 4 : ℝ) := by
      have h := hDeny q hqle ρ.im hγle
      simpa only [D] using h
    have hCLpos : 0 < C * Real.log y ^ (3 / 4 : ℝ) := mul_pos hC hL3pos
    have hfrac : c0 / (C * Real.log y ^ (3 / 4 : ℝ)) ≤ c0 / D :=
      div_le_div_of_nonneg_left hc0.le hDpos hDenIneq
    have hrew : (c0 / C) / Real.log y ^ (3 / 4 : ℝ) =
        c0 / (C * Real.log y ^ (3 / 4 : ℝ)) := by
      field_simp [hC.ne', hL3pos.ne']
    have hc_le : c ≤ c0 / C := min_le_left _ _
    have hdiv : c / Real.log y ^ (3 / 4 : ℝ) ≤
        (c0 / C) / Real.log y ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hc_le (le_of_lt hL3pos)
    have hle : c / Real.log y ^ (3 / 4 : ℝ) ≤ c0 / D := by
      rw [hrew] at hdiv
      exact hdiv.trans hfrac
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10
