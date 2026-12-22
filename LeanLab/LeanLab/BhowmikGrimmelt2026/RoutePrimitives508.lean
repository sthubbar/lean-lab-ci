/-
Arithmetic and finite zero mode lemmas used by the sharp formula route.
These declarations keep their existing statements and proofs.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp502a
import LeanLab.BhowmikGrimmelt2026.PrimePowerMinor451
import LeanLab.BhowmikGrimmelt2026.ZeroBoundLeaf150

namespace LeanLab.BhowmikGrimmelt2026

/-- Removing Euler factors adds no zeros in the open right half plane. -/
theorem character_euler_factor_ne508 {r : ℕ} (χ : DirichletCharacter ℂ r)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

/-- The complete imprimitive Euler product is nonzero in the open right half plane. -/
theorem character_euler_product_ne508 {r : ℕ} (χ : DirichletCharacter ℂ r)
    (q : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact character_euler_factor_ne508 χ (Nat.prime_of_mem_primeFactors hp) hs

/-- Inducing a character preserves every zero in the open critical strip. -/
theorem character_zero_changeLevel508 {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (character_euler_product_ne508 χ q hs0)]

/-- Inducing a character preserves analytic multiplicities in the open critical strip. -/
theorem character_mult_changeLevel508 {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mult (DirichletCharacter.changeLevel hd χ) s = mult χ s := by
  let P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - χ (p : ZMod r) * (p : ℂ) ^ (-z))
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  have hP : AnalyticAt ℂ P s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _
      (isOpen_compl_singleton.mem_nhds hs)
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * P z) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hz)
  unfold mult analyticOrderNatAt
  congr 1
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (DirichletCharacter.LFunction χ * P) s = _
  have hP0 : P s ≠ 0 := character_euler_product_ne508 χ q hs0
  have hPo : analyticOrderAt P s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hP0)
  rw [analyticOrderAt_mul hL hP, hPo, add_zero]

/-- P0029 page 11 display 3.5, the finite sharp zero primitive. -/
noncomputable def zeroPartial508 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (n : ℕ) : ℂ :=
  ∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((n : ℂ) ^ ρ / ρ)

/-- P0029 page 15 display 4.6, finite zero modes retained inside Abel summation. -/
noncomputable def zeroTwist508 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (X : ℕ) (β : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
    ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
      (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)))

/-- P0029 page 12, explicit absorption of the logarithmic remainder into a positive power. -/
theorem log_sq_power_budget508 {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ^ 2 ≤ (2 / ε) ^ 2 * x ^ ε := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h := Real.log_le_rpow_div hxp.le (half_pos hε)
  have hp : (x ^ (ε / 2)) ^ 2 = x ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (x ^ (ε / 2) / (ε / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (Real.log_nonneg hx) h 2
    _ = _ := by rw [div_pow, hp]; field_simp

/-- SPLIT piece 2 of `zeroBound_lower150`. P0029 Section 3, page 9, Theorem 3.1:
"every zero of every Dirichlet L-function" includes the modulus one character,
whose L-function is the Riemann zeta function. PROVED from Mathlib.
AI wrote the Lean code. -/
theorem LFunction_modOne_eq_zeta150 (s : ℂ) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s := by
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- SPLIT piece 3 of `zeroBound_lower150`. P0029 Section 3, page 9, hypothesis of
Theorem 3.1 applied to the modulus one character: a zeta zero in the strip
`0 < Re s < 1` has real part at most Θ. PROVED. AI wrote the Lean code. -/
theorem zeroBound_zeta_zero150 {Θ : ℝ} (hZ : ZeroBound Θ) {s : ℂ}
    (hs : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : s.re ≤ Θ := by
  haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  exact hZ 1 (1 : DirichletCharacter ℂ 1) s (by rw [LFunction_modOne_eq_zeta150]; exact hs) h0 h1

/-- LEAF, now SPLIT. Page 12, the best possible zero bound is at least one half.
Derived from the cited Hardy 1914 critical line zero, `hardy_critical_line_zero150`,
and the modulus one case of the zero bound hypothesis, `zeroBound_zeta_zero150`.
CONDITIONAL ON `hardy_critical_line_zero150`, which is OPEN. -/
theorem zeroBound_lower150 {Θ : ℝ} (hZ : ZeroBound Θ) : 1 / 2 ≤ Θ := by
  obtain ⟨t, ht⟩ := hardy_critical_line_zero150
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  have h := zeroBound_zeta_zero150 hZ ht (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rwa [hre] at h

end LeanLab.BhowmikGrimmelt2026
