import LeanLab.ExceptionalSet.State1539Data264

/-!
# Statement audit 2026-11-29, area main: checked facts behind the verdicts

Burst fable-20261129, Claude cloud session S8, branch claude/ExceptionalSet-audit1129_main,
unit T1. P0082, J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998) 353 to 378, https://doi.org/10.5802/aif.1621 .

The audit of `DecompJ200.brudernPerelli_assembly` found no FALSE and no DOUBTFUL statement in
the area of Theorem 1 page 354 and sections 1, 2, 3 and 5. Several verdicts rest on small facts
that were argued by hand in the audit. This file proves those facts in Lean, so that the
verdicts do not depend on hand arithmetic. No `sorry`, no new definition, no existing statement
is changed.

* `theorem1_constant_pos`: the implied constant `C` of `Theorem1`, page 354, is forced positive,
  so leaving `0 < C` out of the statement loses nothing.
* `lemma4_constant_nonneg`: the constant `B` in the body of `U1539.Lemma4`, page 359, is forced
  nonnegative at `γ = 5/4`, so leaving `0 ≤ B` out loses nothing.
* `mem_Sp_range_iff`: the index set of `U1539.Sp` is exactly `P < p ≤ X`, page 357.
* `Kfun_zero`: `K(0) = 2 - Δ`, the integral of the weight `w` of display (2), page 356.
* `nu_zero`: `ν_0 = 1`, so `n = 0` is in a window only when `F(N) < 2`.
* `F_gap`, `window_cap_free`: for `N ≥ 1` every `n` with `ν_n ≤ F(N)` has `n ≤ 2N`, so the cap
  `n ≤ 2N` in `DecompJ200.window` loses no member of the printed window `X/2 < ν_n ≤ X` of
  Lemma 8, page 365.

AI wrote the Lean code. Binary Goldbach is open; nothing here proves it.
-/

namespace LeanLab.ExceptionalSet.Audit1129Main

open LeanLab.ExceptionalSet.BrudernPerelli1998
open LeanLab.ExceptionalSet.U1539

/-- P0082 page 354 Theorem 1: any constant `C` that satisfies the bound of `Theorem1` for a
fixed `γ > 0` is positive, because `n = 1` is always an exception, `one_le_Eγ`. -/
theorem theorem1_constant_pos {γ c C : ℝ} (hγ : 0 < γ)
    (h : ∀ N : ℕ, 2 ≤ N →
      (Eγ γ N : ℝ) ≤ C * N * Real.exp (-c * Real.log N ^ (3 - 2 * γ))) :
    0 < C := by
  have h2 := h 2 le_rfl
  have h1 : (1 : ℝ) ≤ Eγ γ 2 := by exact_mod_cast one_le_Eγ hγ (by norm_num)
  by_contra hC
  push_neg at hC
  have h3 : C * ((2 : ℕ) : ℝ) * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ (3 - 2 * γ)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    · exact (Real.exp_pos _).le
  linarith

/-- P0082 page 359 Lemma 4: at `γ = 5/4` any constant `B` that satisfies the body of
`U1539.Lemma4` is nonnegative. The hypotheses are met at `N = 2`, `α = 1`, `z₂ = 0`, `z₁ = 1`
by `vacuity_lemma4`. -/
theorem lemma4_constant_nonneg {κ B : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
      F (5 / 4) N ^ (-(1 / 2 : ℝ)) < |α| → |α| ≤ 1 → ∀ z₁ z₂ : ℝ, 0 ≤ z₂ → z₂ < z₁ → z₁ ≤ 1 →
        |(((Finset.Ioc (N / 2) N).filter (fun n : ℕ =>
            z₂ ≤ Int.fract (α * F (5 / 4) n) ∧ Int.fract (α * F (5 / 4) n) < z₁)).card : ℝ)
          - (z₁ - z₂) * N / 2| ≤
          B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * (5 / 4 : ℝ)))) :
    0 ≤ B := by
  have h2 := h 2 (by norm_num) 1 vacuity_lemma4 (by simp) 1 0 le_rfl one_pos le_rfl
  have h0 := (abs_nonneg _).trans h2
  by_contra hB
  push_neg at hB
  have h3 : B * ((2 : ℕ) : ℝ) *
      Real.exp (-κ * Real.log ((2 : ℕ) : ℝ) ^ (3 - 2 * (5 / 4 : ℝ))) < 0 := by
    apply mul_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos hB (by norm_num)
    · exact Real.exp_pos _
  linarith

/-- P0082 page 357, the sum `S(α)`: for `P, X ≥ 0` the index set `Ioc ⌊P⌋₊ ⌊X⌋₊` of `U1539.Sp`
holds exactly the integers `p` with `P < p ≤ X`. -/
theorem mem_Sp_range_iff {P X : ℝ} (hP : 0 ≤ P) (hX : 0 ≤ X) (p : ℕ) :
    p ∈ Finset.Ioc ⌊P⌋₊ ⌊X⌋₊ ↔ P < p ∧ (p : ℝ) ≤ X := by
  rw [Finset.mem_Ioc, Nat.floor_lt hP, Nat.le_floor_iff hX]

/-- P0082 page 356 displays (2) and (3): `K(0) = 2 - Δ`, the integral of the trapezoid weight
`w` of display (2). -/
theorem Kfun_zero {Δ : ℝ} (hΔ : Δ ≠ 0) : Kfun Δ 0 = 2 - Δ := by
  unfold Kfun
  simp only [mul_zero, Real.sinc_zero]
  field_simp
  ring

/-- P0082 page 354, `ν_n = [F(n)]`: with Lean's `log 0 = 0` one has `ν_0 = 1`. -/
theorem nu_zero {γ : ℝ} (hγ : γ ≠ 0) : nu γ 0 = 1 := by
  simp [nu, F, Real.zero_rpow hγ]

/-- For `γ ≥ 1` and `n ≥ 3`, `n ≤ F(n) = exp((log n)^γ)`, P0082 page 354. -/
theorem F_ge_self {γ : ℝ} (hγ : 1 ≤ γ) {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) ≤ F γ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.log n ≤ Real.log n ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hγ
  unfold F
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
    _ ≤ _ := Real.exp_le_exp.mpr h2

/-- For `γ ≥ 1` and `N ≥ 1` with `log N ≤ 1`, `F(N) ≤ N`, P0082 page 354. -/
theorem F_le_self {γ : ℝ} (hγ : 1 ≤ γ) {N : ℕ} (hN : 1 ≤ N) (h : Real.log N ≤ 1) :
    F γ N ≤ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : Real.log N ^ γ ≤ Real.log N := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h (by norm_num) hγ
  unfold F
  calc _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr h2
    _ = N := Real.exp_log hN0

/-- P0082 page 354, growth of `F`: for `γ ≥ 1`, `N ≥ 1` and `n > 2N`, `F(N) + 1 ≤ F(n)`. -/
theorem F_gap {γ : ℝ} (hγ : 1 ≤ γ) {N n : ℕ} (hN : 1 ≤ N) (hn : 2 * N < n) :
    F γ N + 1 ≤ F γ n := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hn3 : 3 ≤ n := by omega
  rcases le_total (Real.log N) 1 with ha | ha
  · have h1 := F_le_self hγ hN ha
    have h2 := F_ge_self hγ hn3
    have h3 : (N : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : N + 1 ≤ n)
    linarith
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hab : Real.log N + Real.log 2 ≤ Real.log n := by
      have h2N : (2 : ℝ) * N ≤ n := by exact_mod_cast hn.le
      have h := Real.log_le_log (by positivity) h2N
      rwa [Real.log_mul (by norm_num) hN0.ne', add_comm] at h
    have ha0 : 0 < Real.log N := by linarith
    have hb0 : 0 < Real.log n := by linarith
    have hr : 1 ≤ Real.log n / Real.log N := by
      rw [le_div_iff₀ ha0]; linarith
    have h1 : Real.log n / Real.log N ≤ (Real.log n / Real.log N) ^ γ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr hγ
    have h2 : Real.log n ^ γ = Real.log N ^ γ * (Real.log n / Real.log N) ^ γ := by
      rw [← Real.mul_rpow ha0.le (by positivity)]
      congr 1
      field_simp
    have h5 : Real.log N ≤ Real.log N ^ γ := by
      simpa using Real.rpow_le_rpow_of_exponent_le ha hγ
    have h6 : Real.log N ^ γ * (Real.log n / Real.log N) =
        Real.log N ^ γ + (Real.log N ^ γ / Real.log N) * (Real.log n - Real.log N) := by
      field_simp
      ring
    have h7 : 1 ≤ Real.log N ^ γ / Real.log N := by
      rw [le_div_iff₀ ha0]; linarith
    have hpow0 : 0 < Real.log N ^ γ := Real.rpow_pos_of_pos ha0 _
    have h4 : Real.log N ^ γ + Real.log 2 ≤ Real.log n ^ γ := by
      rw [h2]
      have h8 : Real.log N ^ γ * (Real.log n / Real.log N) ≤
          Real.log N ^ γ * (Real.log n / Real.log N) ^ γ :=
        mul_le_mul_of_nonneg_left h1 hpow0.le
      have h9 : Real.log 2 ≤
          (Real.log N ^ γ / Real.log N) * (Real.log n - Real.log N) := by
        nlinarith
      linarith
    have h10 : Real.exp (Real.log N ^ γ + Real.log 2) ≤ Real.exp (Real.log n ^ γ) :=
      Real.exp_le_exp.mpr h4
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h10
    have h11 : 1 ≤ Real.exp (Real.log N ^ γ) := Real.one_le_exp hpow0.le
    show Real.exp (Real.log N ^ γ) + 1 ≤ Real.exp (Real.log n ^ γ)
    linarith

/-- P0082 page 365 Lemma 8, the window `X/2 < ν_n ≤ X` with `X = F(N)`: for `γ ≥ 1` and `N ≥ 1`
every `n` with `ν_n ≤ F(N)` has `n ≤ 2N`. So the cap `n ≤ 2N` in `DecompJ200.window` removes no
member of the printed window. -/
theorem window_cap_free {γ : ℝ} (hγ : 1 ≤ γ) {N n : ℕ} (hN : 1 ≤ N)
    (h : (nu γ n : ℝ) ≤ F γ N) : n ≤ 2 * N := by
  by_contra hc
  push_neg at hc
  have h1 := F_gap hγ hN hc
  have h2 : F γ n < (nu γ n : ℝ) + 1 := by
    unfold nu
    exact Int.lt_floor_add_one _
  linarith

end LeanLab.ExceptionalSet.Audit1129Main

#print axioms LeanLab.ExceptionalSet.Audit1129Main.theorem1_constant_pos
#print axioms LeanLab.ExceptionalSet.Audit1129Main.lemma4_constant_nonneg
#print axioms LeanLab.ExceptionalSet.Audit1129Main.mem_Sp_range_iff
#print axioms LeanLab.ExceptionalSet.Audit1129Main.Kfun_zero
#print axioms LeanLab.ExceptionalSet.Audit1129Main.nu_zero
#print axioms LeanLab.ExceptionalSet.Audit1129Main.F_ge_self
#print axioms LeanLab.ExceptionalSet.Audit1129Main.F_le_self
#print axioms LeanLab.ExceptionalSet.Audit1129Main.F_gap
#print axioms LeanLab.ExceptionalSet.Audit1129Main.window_cap_free
