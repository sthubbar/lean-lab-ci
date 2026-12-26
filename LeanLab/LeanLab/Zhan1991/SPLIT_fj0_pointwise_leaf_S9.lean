/-
Split of `fj0_pointwise_leaf_S9` into five leaves following the pointwise route:
the Perron formula for one dyadic block at `c = 1/2 + 1/log N` with the shift of the
`w`-integral to `Re w = 0` and the horizontal-side error bounded by the hybrid convexity
bound (two leaves, one for the coefficient `log n` and derivative `L'`, one for the
coefficient `1` and `L`), Cauchy-Schwarz in `v` against the weight `1 + |v|`, the weighted
`L^2` bound for the dyadic Perron kernel, and the elementary small dyadic block.
The assembly `fj0_pointwise_leaf_S9_split` is proved from the leaves with no `sorry`.
-/
import LeanLab.Zhan1991.SPLIT_fj0_moment_S9

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- The dyadic Perron kernel `K_x(v)` written as a parameter integral so that it is continuous
at `v = 0` (the removable value there is `log (2x) - log x = log 2`). -/
private lemma kernel_continuous_S9 (x : ℝ) (hx : 1 ≤ x) :
    Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hb1 : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have ha1 : 0 < ⌊2 * x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have ha' : ((⌊2 * x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha1.ne'
  have hb' : ((⌊x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
  have h1 : Continuous (fun p : ℝ × ℝ =>
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊2 * x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl ha')
  have h2 : Continuous (fun p : ℝ × ℝ =>
      ((⌊x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hb')
  exact h1.sub h2

/-- LEAF: Perron's formula for the dyadic block `f_1` with coefficient `log n`, at
`c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L'`. -/
theorem fj0_perron_shift_log_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → j.val = 0 →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  sorry

/-- LEAF: Perron's formula for the dyadic block `f_j` with coefficient `1` (`1 ≤ j.val < 10`),
at `c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L`. -/
theorem fj0_perron_shift_const_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → 1 ≤ j.val →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  sorry

/-- LEAF: Cauchy-Schwarz in `v` against the weight `1 + |v|`: for continuous complex functions
`F` and `G` on the bounded interval, `‖∫ F G‖² ≤ (∫ ‖F‖² (1+|v|)) (∫ ‖G‖² / (1+|v|))`. -/
theorem fj0_cauchy_schwarz_leaf_S9 (N : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
      ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
        * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
  sorry

/-- LEAF: weighted `L²` bound for the dyadic Perron kernel: for `1 ≤ x` and `N ≥ 2`,
`∫_{-N}^{N} |K_x(v)|² (1+|v|) dv ≤ C log N`, because `|K_x(v)| ≤ log 4` uniformly and
`|K_x(v)| ≤ 2/|v|` for large `|v|`. -/
theorem fj0_kernel_l2_leaf_S9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : ℝ), 2 ≤ N → 1 ≤ x →
      ∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|) ≤ C * Real.log N := by
  sorry

/-- LEAF: small dyadic block, `1/2 ≤ x < 1`: then `dyad x = {1}`, so `fj` is `0` when
`j = 0` (coefficient `log 1 = 0`) and `1` when `1 ≤ j < 10` (coefficient `1`), giving
`‖fj‖² ≤ 1`. -/
theorem fj0_small_x_leaf_S9 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hj : j < 10) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    ‖fj (j + 1) x χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 1 := by
  sorry

/-- Elementary algebra: a pointwise bound `‖fj‖ ≤ Kp (1 + ‖I‖)` with `‖I‖² ≤ C L J`
squares into the target bound with constant `2 Km² max C 1 + 1`. -/
private lemma fj0_sq_bound_S9 (x Kp Km C L J : ℝ) (_hx : 0 ≤ x)
    (hKp0 : 0 ≤ Kp) (hKpKm : Kp ≤ Km) (_hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hJ0 : 0 ≤ J)
    (hx2 : x ^ 2 ≤ C * L * J) :
    (Kp * (1 + x)) ^ 2 ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
  have hstep1 : (Kp * (1 + x)) ^ 2 ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := by
    have h1 : (1 + x) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Kp)
    calc (Kp * (1 + x)) ^ 2 = Kp ^ 2 * (1 + x) ^ 2 := by ring
      _ ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := this
  have hstep2 : Kp ^ 2 * (2 + 2 * x ^ 2) ≤ Km ^ 2 * (2 + 2 * C * L * J) := by
    have hKp2 : Kp ^ 2 ≤ Km ^ 2 := by
      have := mul_le_mul hKpKm hKpKm hKp0 (le_trans hKp0 hKpKm)
      nlinarith
    have hx22 : 2 + 2 * x ^ 2 ≤ 2 + 2 * C * L * J := by linarith
    exact mul_le_mul hKp2 hx22 (by positivity) (sq_nonneg Km)
  have hstep3 : Km ^ 2 * (2 + 2 * C * L * J) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
    have hC1 : C ≤ max C 1 := le_max_left _ _
    have h1le : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have hLJ0 : 0 ≤ L * J := mul_nonneg hL0 hJ0
    have hca : C * (L * J) ≤ max C 1 * (L * J) := mul_le_mul_of_nonneg_right hC1 hLJ0
    have h1 : (1 : ℝ) ≤ max C 1 * (L * J + 1) := by
      have hprod : 0 ≤ (max C 1 - 1) * (L * J) := mul_nonneg (sub_nonneg.mpr h1le) hLJ0
      nlinarith
    have hmid : 2 + 2 * C * L * J ≤ 2 * (max C 1 * (L * J + 1)) := by nlinarith
    have hKm2 : 0 ≤ Km ^ 2 := sq_nonneg Km
    calc Km ^ 2 * (2 + 2 * C * L * J) ≤ Km ^ 2 * (2 * (max C 1 * (L * J + 1))) :=
          mul_le_mul_of_nonneg_left hmid hKm2
      _ = (2 * Km ^ 2 * max C 1) * (L * J + 1) := by ring
      _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Assembly of `fj0_pointwise_leaf_S9` from the five leaves: the small dyadic block is
elementary, and the main block uses the Perron-shift bound, Cauchy-Schwarz in `v`, and the
weighted kernel `L²` bound. -/
theorem fj0_pointwise_leaf_S9_split : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20) (χ : DirichletCharacter ℂ q) (t : ℝ), N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ K * (Real.log N * (∫ v in Set.Ioc (-(N : ℝ)) N, ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ) (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) + 1) := by
  intro c1 c2 c3
  obtain ⟨Kl, Nl, hl⟩ := fj0_perron_shift_log_leaf_S9 c1 c2 c3
  obtain ⟨Kc, Nc, hc⟩ := fj0_perron_shift_const_leaf_S9 c1 c2 c3
  obtain ⟨C, hC0, hker⟩ := fj0_kernel_l2_leaf_S9
  set Km : ℝ := max (max Kl Kc) 0 with hKmdef
  have hKm0 : 0 ≤ Km := le_max_right _ _
  have hKlKm : Kl ≤ Km := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKcKm : Kc ≤ Km := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 * Km ^ 2 * max C 1 + 1, max (max Nl Nc) 3, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hCond hj hχ ht
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hNl : Nl ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNc : Nc ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  set G : ℝ → ℂ := fun v : ℝ =>
      iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
        (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I) with hGdef
  set J : ℝ := ∫ v in Set.Ioc (-(N : ℝ)) N, ‖G v‖ ^ 2 / (1 + |v|) with hJdef
  have hJ0 : 0 ≤ J := by
    rw [hJdef]
    exact MeasureTheory.integral_nonneg (fun v => by positivity)
  have hGcont : Continuous G := by
    rw [hGdef]
    have hd := DirichletCharacter.differentiable_LFunction hχ
    have hcont : Continuous (iteratedDeriv (if j.val = 0 then 1 else 0)
        (DirichletCharacter.LFunction χ)) :=
      (hd.contDiff (n := ⊤)).continuous_iteratedDeriv _ (by simp)
    exact hcont.comp (by fun_prop)
  by_cases hx : 1 ≤ Nv j
  · have hKcont : Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) := kernel_continuous_S9 (Nv j) hx
    set I : ℂ := ∫ v in Set.Ioc (-(N : ℝ)) N, (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) * G v with hIdef
    have hI2 : ‖I‖ ^ 2 ≤ C * L * J := by
      have hCS := fj0_cauchy_schwarz_leaf_S9 (N : ℝ)
        (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) G hKcont hGcont
      have hKbound :
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) ≤ C * L := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
        have hkn := hker N (Nv j) (by exact_mod_cast hN2) hx
        simpa [hLdef] using hkn
      have h1 : ‖I‖ ^ 2 ≤
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) * J := by
        simpa [I, J] using hCS
      exact le_trans h1 (mul_le_mul_of_nonneg_right hKbound hJ0)
    have hmain : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
        (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      by_cases hj0 : j.val = 0
      · have hb := hl N A lam q Nv j χ t hNl hH hCond hj hj0 hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kl 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kl 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kl 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKlKm hKm0) hC0 hL0 hJ0 hI2)
      · have hjpos : 1 ≤ j.val := by omega
        have hb := hc N A lam q Nv j χ t hNc hH hCond hj hjpos hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kc 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kc 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kc 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKcKm hKm0) hC0 hL0 hJ0 hI2)
    simpa [hLdef, hJdef, hGdef] using hmain
  · have hxlt : Nv j < 1 := lt_of_not_ge hx
    have hhalf : (1 / 2 : ℝ) ≤ Nv j := hCond.1 j
    have hsmall := fj0_small_x_leaf_S9 j.val (Nv j) q χ t hj hhalf hxlt
    have hJ1 : (0 : ℝ) ≤ L * J := mul_nonneg hL0 hJ0
    have hK1 : (1 : ℝ) ≤ 2 * Km ^ 2 * max C 1 + 1 := by
      have hnonneg : (0 : ℝ) ≤ 2 * Km ^ 2 * max C 1 := by positivity
      linarith
    have hR : (1 : ℝ) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      have hb1 : (1 : ℝ) ≤ L * J + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by gcongr
    refine le_trans hsmall ?_
    simpa [hLdef, hJdef, hGdef] using hR

end

end LeanLab.Zhan1991
