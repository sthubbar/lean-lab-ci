/-
Split of `saffari_vaughan_lemma7_p2` into five leaves: the algebraic square
comparison, the theta-to-psi prime-power error estimate, and the psi mean-square
bound on the three ranges `h ≤ X ^ (1 / 3)`, `X ^ (1 / 3) ≤ h ≤ X ^ (1 / 2)` and
`X ^ (1 / 2) ≤ h ≤ X`, together with the assembly theorem
`saffari_vaughan_lemma7_p2_split`.
-/
import LeanLab.LZPowersOfTwo.Burst8Major

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo

/-! ### Private helpers for the leaves, tag `_sv7p2x9` -/

private theorem abs_le_of_mono_sv7p2x9 {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (_hab : a ≤ b) : ∀ x ∈ Set.Icc a b, |f x| ≤ |f a| + |f b| := by
  intro x hx
  have h1 : f a ≤ f x := hf hx.1
  have h2 : f x ≤ f b := hf hx.2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (f a), le_abs_self (f a), neg_abs_le (f b),
    le_abs_self (f b)]

private theorem intervalIntegrable_sq_bdd_sv7p2x9 {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hmeas : Measurable f) (hM0 : 0 ≤ M)
    (hbd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    IntervalIntegrable (fun x => f x ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hmeas.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with x hx
  have hxI : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, hx.2⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |f x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x hxI) 2
  have h2 : |f x| ^ 2 = f x ^ 2 := sq_abs (f x)
  linarith

/-- LEAF: the pointwise square comparison, an algebraic step: the Selberg
integrand is the square of a sum of the psi discrepancy and the theta-minus-psi
difference, so its integral is at most twice the two squared integrals. -/
theorem saffari_vaughan_lemma7_p2_split_square_bound
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (X h : ℝ) (hX : 0 ≤ X) :
    selbergJ ε X h ≤
      2 * (∫ x in (ε * X)..X, (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) +
      2 * (∫ x in (ε * X)..X,
        ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) := by
  have hεXle : ε * X ≤ X := by nlinarith [mul_le_mul_of_nonneg_right hε'.le hX]
  have hθm : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
  have hψm : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have hθmono : Monotone Chebyshev.theta := Chebyshev.theta_mono
  have hψmono : Monotone Chebyshev.psi := Chebyshev.psi_mono
  -- bounds on the two discrepancy functions
  set Mθ : ℝ := |Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| +
    |Chebyshev.theta (ε * X)| + |Chebyshev.theta X| + |h| with hMθ
  set Mψ : ℝ := |Chebyshev.psi ((ε * X) + h)| + |Chebyshev.psi (X + h)| +
    |Chebyshev.psi (ε * X)| + |Chebyshev.psi X| + |h| with hMψ
  have hMθ0 : 0 ≤ Mθ := by positivity
  have hMψ0 : 0 ≤ Mψ := by positivity
  have hMθ_le : Mθ ≤ Mθ + Mψ := by linarith
  have hMψ_le : Mψ ≤ Mθ + Mψ := by linarith
  -- measurability
  have hma : Measurable (fun x : ℝ =>
      Chebyshev.psi (x + h) - Chebyshev.psi x - h) :=
    ((hψm.comp (measurable_id.add_const h)).sub hψm).sub_const h
  have hmb : Measurable (fun x : ℝ =>
      (Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)) :=
    ((hθm.comp (measurable_id.add_const h)).sub hθm).sub
      ((hψm.comp (measurable_id.add_const h)).sub hψm)
  -- pointwise bounds
  have hbdψ : ∀ x ∈ Set.Icc (ε * X) X,
      |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ Mψ := by
    intro x hx
    have h1 : |Chebyshev.psi (x + h)| ≤
        |Chebyshev.psi ((ε * X) + h)| + |Chebyshev.psi (X + h)| := by
      have hx' : x + h ∈ Set.Icc ((ε * X) + h) (X + h) := by
        constructor <;> linarith [hx.1, hx.2]
      simpa [add_comm, add_left_comm, add_assoc] using
        abs_le_of_mono_sv7p2x9 hψmono (by linarith [hεXle] : (ε * X) + h ≤ X + h) (x + h) hx'
    have h2 : |Chebyshev.psi x| ≤
        |Chebyshev.psi (ε * X)| + |Chebyshev.psi X| :=
      abs_le_of_mono_sv7p2x9 hψmono hεXle x hx
    calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
        ≤ |Chebyshev.psi (x + h)| + |Chebyshev.psi x| + |h| := by
          have := abs_sub (Chebyshev.psi (x + h) - Chebyshev.psi x) h
          have := abs_sub (Chebyshev.psi (x + h)) (Chebyshev.psi x)
          linarith
      _ ≤ Mψ := by dsimp [Mψ]; linarith
  have hbdθψ : ∀ x ∈ Set.Icc (ε * X) X,
      |(Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)| ≤ Mθ + Mψ := by
    intro x hx
    have hθ1 : |Chebyshev.theta (x + h)| ≤
        |Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| := by
      have hx' : x + h ∈ Set.Icc ((ε * X) + h) (X + h) := by
        constructor <;> linarith [hx.1, hx.2]
      simpa [add_comm, add_left_comm, add_assoc] using
        abs_le_of_mono_sv7p2x9 hθmono (by linarith [hεXle] : (ε * X) + h ≤ X + h) (x + h) hx'
    have hθ2 : |Chebyshev.theta x| ≤
        |Chebyshev.theta (ε * X)| + |Chebyshev.theta X| :=
      abs_le_of_mono_sv7p2x9 hθmono hεXle x hx
    have hψ1 : |Chebyshev.psi (x + h)| ≤
        |Chebyshev.psi ((ε * X) + h)| + |Chebyshev.psi (X + h)| := by
      have hx' : x + h ∈ Set.Icc ((ε * X) + h) (X + h) := by
        constructor <;> linarith [hx.1, hx.2]
      simpa [add_comm, add_left_comm, add_assoc] using
        abs_le_of_mono_sv7p2x9 hψmono (by linarith [hεXle] : (ε * X) + h ≤ X + h) (x + h) hx'
    have hψ2 : |Chebyshev.psi x| ≤
        |Chebyshev.psi (ε * X)| + |Chebyshev.psi X| :=
      abs_le_of_mono_sv7p2x9 hψmono hεXle x hx
    have hθdiff : |Chebyshev.theta (x + h) - Chebyshev.theta x| ≤
        |Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| +
          |Chebyshev.theta (ε * X)| + |Chebyshev.theta X| := by
      have := abs_sub (Chebyshev.theta (x + h)) (Chebyshev.theta x)
      linarith
    have hψdiff : |Chebyshev.psi (x + h) - Chebyshev.psi x| ≤
        |Chebyshev.psi ((ε * X) + h)| + |Chebyshev.psi (X + h)| +
          |Chebyshev.psi (ε * X)| + |Chebyshev.psi X| := by
      have := abs_sub (Chebyshev.psi (x + h)) (Chebyshev.psi x)
      linarith
    have hsub := abs_sub (Chebyshev.theta (x + h) - Chebyshev.theta x)
      (Chebyshev.psi (x + h) - Chebyshev.psi x)
    have hsum : |(Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)| ≤
        (|Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| +
          |Chebyshev.theta (ε * X)| + |Chebyshev.theta X|) +
        (|Chebyshev.psi ((ε * X) + h)| + |Chebyshev.psi (X + h)| +
          |Chebyshev.psi (ε * X)| + |Chebyshev.psi X|) :=
      le_trans hsub (add_le_add hθdiff hψdiff)
    dsimp [Mθ, Mψ]
    linarith [hsum, abs_nonneg h]
  have hAii : IntervalIntegrable (fun x : ℝ =>
      (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) volume (ε * X) X :=
    intervalIntegrable_sq_bdd_sv7p2x9 hεXle hma hMψ0 hbdψ
  have hBii : IntervalIntegrable (fun x : ℝ =>
      ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) volume (ε * X) X :=
    intervalIntegrable_sq_bdd_sv7p2x9 hεXle hmb (by positivity) hbdθψ
  have hSii : IntervalIntegrable (fun x : ℝ =>
      (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2) volume (ε * X) X := by
    have hme : Measurable (fun x : ℝ =>
        Chebyshev.theta (x + h) - Chebyshev.theta x - h) :=
      ((hθm.comp (measurable_id.add_const h)).sub hθm).sub_const h
    refine intervalIntegrable_sq_bdd_sv7p2x9 (M := Mθ) hεXle hme hMθ0 ?_
    intro x hx
    have hθ1 : |Chebyshev.theta (x + h)| ≤
        |Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| := by
      have hx' : x + h ∈ Set.Icc ((ε * X) + h) (X + h) := by
        constructor <;> linarith [hx.1, hx.2]
      simpa [add_comm, add_left_comm, add_assoc] using
        abs_le_of_mono_sv7p2x9 hθmono (by linarith [hεXle] : (ε * X) + h ≤ X + h) (x + h) hx'
    have hθ2 : |Chebyshev.theta x| ≤
        |Chebyshev.theta (ε * X)| + |Chebyshev.theta X| :=
      abs_le_of_mono_sv7p2x9 hθmono hεXle x hx
    have hθdiff : |Chebyshev.theta (x + h) - Chebyshev.theta x| ≤
        |Chebyshev.theta ((ε * X) + h)| + |Chebyshev.theta (X + h)| +
          |Chebyshev.theta (ε * X)| + |Chebyshev.theta X| := by
      have := abs_sub (Chebyshev.theta (x + h)) (Chebyshev.theta x)
      linarith
    have := abs_sub (Chebyshev.theta (x + h) - Chebyshev.theta x) h
    dsimp [Mθ]
    linarith [this, hθdiff]
  have hGii : IntervalIntegrable (fun x : ℝ =>
      2 * (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 +
      2 * ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) volume (ε * X) X :=
    (hAii.const_mul 2).add (hBii.const_mul 2)
  have hpt : ∀ x ∈ Set.Icc (ε * X) X,
      (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2 ≤
        2 * (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 +
        2 * ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2 := by
    intro x _
    set a := Chebyshev.psi (x + h) - Chebyshev.psi x - h
    set b := (Chebyshev.theta (x + h) - Chebyshev.theta x) -
      (Chebyshev.psi (x + h) - Chebyshev.psi x)
    have hsq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    have he : Chebyshev.theta (x + h) - Chebyshev.theta x - h = a + b := by
      dsimp [a, b]; ring
    rw [he]
    exact hsq
  unfold selbergJ
  have hint := intervalIntegral.integral_mono_on hεXle hSii hGii hpt
  rw [intervalIntegral.integral_add (hAii.const_mul 2) (hBii.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  exact hint

private theorem nonprime_prime_pow_sv7p2x9 {n : ℕ} (hn : ¬ n.Prime)
    (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n ∧
      ArithmeticFunction.vonMangoldt n = Real.log p := by
  have hpp : IsPrimePow n := by
    by_contra h
    exact hΛ ((ArithmeticFunction.vonMangoldt_eq_zero_iff).mpr h)
  obtain ⟨p, k, hp, hk, hpn⟩ := (isPrimePow_nat_iff n).mp hpp
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := by
      intro h; subst h
      rw [pow_one] at hpn
      exact hn (hpn ▸ hp)
    omega
  refine ⟨p, k, hp, hk2, hpn, ?_⟩
  rw [← hpn, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

private theorem rpow_inv_diff_le_sv7p2x9 {a x y h : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (hx : a ≤ x) (hh : 0 ≤ h) (hy : y = x + h) (hk : 2 ≤ k) :
    y ^ ((1 : ℝ) / k) - x ^ ((1 : ℝ) / k) ≤ h / Real.sqrt a := by
  have hle : x ≤ y := by rw [hy]; linarith
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  set p : ℝ := (1 : ℝ) / k with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp_le : p ≤ 1 / 2 := by
    rw [hpdef]
    exact one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num)
      (by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ))
  have hp_minus : p - 1 ≤ -(1 / 2 : ℝ) := by linarith
  have hderiv : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t := by
    intro t ht
    have htpos : t ≠ 0 := by
      have : 0 < t := by linarith [ht.1]
      positivity
    exact Real.hasDerivAt_rpow_const (Or.inl htpos)
  have hcont_f : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc x y) :=
    (Real.continuous_rpow_const hp0).continuousOn
  have hcont_d : ContinuousOn (fun t : ℝ => p * t ^ (p - 1)) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hle]
    refine continuousOn_const.mul (continuousOn_id.rpow_const ?_)
    intro t ht
    exact Or.inl (ne_of_gt (by linarith [ht.1] : 0 < t))
  have hint : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume x y :=
    hcont_d.intervalIntegrable
  have hFTC : (∫ t in x..y, p * t ^ (p - 1)) = y ^ p - x ^ p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_f
      (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) hint
  have hpt : ∀ t ∈ Set.Icc x y, p * t ^ (p - 1) ≤ a ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have htp : t ^ (p - 1) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 hp_minus
    have hta : t ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha0 (by linarith [ht.1] : a ≤ t) (by norm_num)
    have hpmul : p * t ^ (p - 1) ≤ t ^ (p - 1) := by
      have hnn : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg (by linarith) _
      nlinarith [hp_le, hnn]
    linarith
  have hint_le : (∫ t in x..y, p * t ^ (p - 1)) ≤
      ∫ _t in x..y, a ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
    intro t ht
    exact hpt t ht
  have hconst : (∫ _t in x..y, a ^ (-(1 / 2 : ℝ))) = h * a ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : y - x = h := by rw [hy]; ring
    rw [this]
  have hpow : a ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ha0.le (1 / 2 : ℝ)]
    simp [one_div]
  rw [hFTC] at hint_le
  have hint_le' : y ^ ((1 : ℝ) / k) - x ^ ((1 : ℝ) / k) ≤
      ∫ _t in x..y, a ^ (-(1 / 2 : ℝ)) := by
    simpa [hpdef] using hint_le
  rw [hconst, hpow] at hint_le'
  rw [show y ^ p - x ^ p = y ^ ((1 : ℝ) / k) - x ^ ((1 : ℝ) / k) from by rw [hpdef]]
  simpa [div_eq_mul_inv] using hint_le'

private theorem floor_rpow_sub_le_sv7p2x9 {a x Y h : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (hx : a ≤ x) (hh : 0 ≤ h) (hY : Y = x + h) (hk : 2 ≤ k) :
    (⌊Y ^ ((1 : ℝ) / k)⌋₊ : ℝ) - ⌊x ^ ((1 : ℝ) / k)⌋₊ ≤
      h / Real.sqrt a + 1 := by
  have hxY : x ≤ Y := by rw [hY]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hkpos : (0 : ℝ) ≤ (1 : ℝ) / k := by positivity
  have hmono : x ^ ((1 : ℝ) / k) ≤ Y ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow hx0 hxY hkpos
  have hfloor_mono : ⌊x ^ ((1 : ℝ) / k)⌋₊ ≤ ⌊Y ^ ((1 : ℝ) / k)⌋₊ :=
    Nat.floor_le_floor hmono
  have hYle : (⌊Y ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤ Y ^ ((1 : ℝ) / k) :=
    Nat.floor_le (Real.rpow_nonneg hY0 _)
  have hxlt : x ^ ((1 : ℝ) / k) < (⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff := rpow_inv_diff_le_sv7p2x9 ha hx hh hY hk
  have hmain : (⌊Y ^ ((1 : ℝ) / k)⌋₊ : ℝ) - (⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤
      h / Real.sqrt a + 1 := by
    linarith [hdiff, hYle, hxlt]
  simpa [Nat.cast_sub hfloor_mono] using hmain

private theorem card_prime_powers_le_sv7p2x9
    (ε h X x : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hX4 : 4 ≤ X)
    (ha1 : 1 ≤ ε * X) (hh0 : 0 ≤ h) (hhX : h ≤ X)
    (hxa : ε * X ≤ x) (hxX : x ≤ X) :
    ((((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter
      (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℕ) : ℝ) ≤
      8 * Real.log X * (h / Real.sqrt (ε * X) + 1) := by
  set a : ℝ := ε * X with hadef
  set S : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter
    (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) with hSdef
  set K : ℕ := ⌊2 * Real.log (2 * X)⌋₊ + 1 with hKdef
  have ha_pos : 0 < a := by rw [hadef]; positivity
  have ha_ge1 : 1 ≤ a := by rw [hadef]; exact ha1
  have hxa_a : a ≤ x := by rw [hadef]; exact hxa
  have hx_pos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hx_pos.le
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hlogX_ge : (1 : ℝ) ≤ Real.log X := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_two_gt_d9
      norm_num
      linarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) hX4)
  have hlog2X_pos : 0 < Real.log (2 * X) := by
    apply Real.log_pos
    linarith
  have hlog2X_le : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2_le : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hK_le : (K : ℝ) ≤ 4 * Real.log X + 1 := by
    have hfl : ((⌊2 * Real.log (2 * X)⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log (2 * X) :=
      Nat.floor_le (by positivity)
    have hKeq : (K : ℝ) = ((⌊2 * Real.log (2 * X)⌋₊ : ℕ) : ℝ) + 1 := by
      rw [hKdef]; norm_cast
    rw [hKeq]
    linarith
  have hcardK : ((Finset.Icc 2 K).card : ℝ) ≤ 8 * Real.log X := by
    have hsub : Finset.Icc 2 K ⊆ Finset.range (K + 1) := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    have hcardNat : (Finset.Icc 2 K).card ≤ K + 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hcast : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast hcardNat
    have hK1 : (K : ℝ) + 1 ≤ 8 * Real.log X := by
      have h2le : (2 : ℝ) ≤ 2 * Real.log X := by linarith
      linarith
    linarith
  have hx_bounds : ∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) ≤ x + h := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnIoc := Finset.mem_Ioc.mp hnf.1
    constructor
    · have h1 : ⌊x⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hnIoc.1
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith [Nat.lt_floor_add_one x]
    · have h2 : (n : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hnIoc.2
      have h3 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
      linarith
  let Q : ℕ → Prop := fun n => ∃ q : ℕ × ℕ,
    q.1.Prime ∧ 2 ≤ q.2 ∧ q.1 ^ q.2 = n ∧ x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
  have hQ : ∀ n ∈ S, Q n := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk2, hpn, _⟩ := nonprime_prime_pow_sv7p2x9 hnf.2.1 hnf.2.2
    exact ⟨(p, k), hp, hk2, hpn, (hx_bounds n hn).1, (hx_bounds n hn).2⟩
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 2 K).sigma
    (fun k : ℕ => Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊) (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊))
  have hmemT : ∀ n ∈ S, ∀ q : ℕ × ℕ,
      q.1.Prime → 2 ≤ q.2 → q.1 ^ q.2 = n →
      x < (n : ℝ) → (n : ℝ) ≤ x + h →
      (⟨q.2, q.1⟩ : Σ _ : ℕ, ℕ) ∈ T := by
    intro n hn q hqpr hqk2 hqeq hnb1 hnb2
    have hk_pos_nat : 0 < q.2 := by omega
    have hk_pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hk_pos_nat
    have hq1_pos_nat : 0 < q.1 := hqpr.pos
    have hq1_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq1_pos_nat
    have hpn_le : (q.1 : ℝ) ^ q.2 = (n : ℝ) := by
      rw [← hqeq]; norm_cast
    have hpk_le_xh : (q.1 : ℝ) ^ q.2 ≤ x + h := by rw [hpn_le]; exact hnb2
    -- bound on the exponent k
    have hpk_le_2X : (q.1 : ℝ) ^ q.2 ≤ 2 * X := by linarith
    have hq1_ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
      exact_mod_cast hqpr.two_le
    have h2k_le : (2 : ℝ) ^ q.2 ≤ 2 * X := by
      calc (2 : ℝ) ^ q.2 ≤ (q.1 : ℝ) ^ q.2 :=
            pow_le_pow_left₀ (by norm_num) hq1_ge2 q.2
        _ ≤ 2 * X := hpk_le_2X
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ q.2) h2k_le
    rw [Real.log_pow] at hlog_le
    have hlog2pos : 0 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hq2_div : (q.2 : ℝ) ≤ Real.log (2 * X) / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      simpa [mul_comm] using hlog_le
    have hq2_le_real : (q.2 : ℝ) ≤ 2 * Real.log (2 * X) := by
      have hdiv_le : Real.log (2 * X) / Real.log 2 ≤ 2 * Real.log (2 * X) := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith [hlog2_ge, hlog2X_pos]
      linarith
    have hkK : q.2 ≤ K := by
      have hfloor := Nat.le_floor hq2_le_real
      have : q.2 ≤ ⌊2 * Real.log (2 * X)⌋₊ + 1 := by omega
      simpa [hKdef] using this
    -- upper bound for p
    have hq1_eq_root : (q.1 : ℝ) = ((q.1 : ℝ) ^ q.2) ^ ((1 : ℝ) / q.2) := by
      rw [← Real.rpow_natCast (q.1 : ℝ) q.2, ← Real.rpow_mul hq1_pos.le]
      have hkne : (q.2 : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hmul : (q.2 : ℝ) * ((1 : ℝ) / q.2) = 1 := by field_simp [hkne]
      rw [hmul, Real.rpow_one]
    have hq1_le_root : (q.1 : ℝ) ≤ (x + h) ^ ((1 : ℝ) / q.2) := by
      rw [hq1_eq_root]
      exact Real.rpow_le_rpow (by positivity) hpk_le_xh (by positivity)
    have hq1_le_floor : q.1 ≤ ⌊(x + h) ^ ((1 : ℝ) / q.2)⌋₊ :=
      Nat.le_floor hq1_le_root
    -- lower bound for p
    have hfloor_lt : ⌊x ^ ((1 : ℝ) / q.2)⌋₊ < q.1 := by
      by_contra hle
      push_neg at hle
      have hq1_le_root_x : (q.1 : ℝ) ≤ x ^ ((1 : ℝ) / q.2) := by
        have h1 : (q.1 : ℝ) ≤ (⌊x ^ ((1 : ℝ) / q.2)⌋₊ : ℝ) := by exact_mod_cast hle
        exact h1.trans (Nat.floor_le (Real.rpow_nonneg hx0 _))
      have hpow_le : (q.1 : ℝ) ^ q.2 ≤ x := by
        have hpow := pow_le_pow_left₀ hq1_pos.le hq1_le_root_x q.2
        have hrp : (x ^ ((1 : ℝ) / q.2)) ^ q.2 = x := by
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul hx0]
          have hkne : (q.2 : ℝ) ≠ 0 := ne_of_gt hk_pos
          have hmul : ((1 : ℝ) / q.2) * (q.2 : ℝ) = 1 := by field_simp [hkne]
          rw [hmul, Real.rpow_one]
        linarith
      have hnx : (n : ℝ) ≤ x := by
        rw [← hpn_le]
        exact hpow_le
      linarith
    have hmemIoc : q.1 ∈ Finset.Ioc (⌊x ^ ((1 : ℝ) / q.2)⌋₊)
        (⌊(x + h) ^ ((1 : ℝ) / q.2)⌋₊) :=
      Finset.mem_Ioc.mpr ⟨hfloor_lt, hq1_le_floor⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hqk2, hkK⟩, hmemIoc⟩
  let f : ℕ → (Σ _ : ℕ, ℕ) := fun n =>
    if hn : n ∈ S then
      let q := Classical.choose (hQ n hn)
      (⟨q.2, q.1⟩ : Σ _ : ℕ, ℕ)
    else ⟨0, 0⟩
  have hmaps : Set.MapsTo f (S : Set ℕ) (T : Set (Σ _ : ℕ, ℕ)) := by
    intro n hn
    have hnS : n ∈ S := hn
    let q := Classical.choose (hQ n hnS)
    have hq := Classical.choose_spec (hQ n hnS)
    have hfn : f n = ⟨q.2, q.1⟩ := by simp [f, hnS, q]
    rw [hfn]
    exact hmemT n hnS q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
  have hinj : (S : Set ℕ).InjOn f := by
    intro u hu v hv huv
    have huS : u ∈ S := hu
    have hvS : v ∈ S := hv
    let qu := Classical.choose (hQ u huS)
    let qv := Classical.choose (hQ v hvS)
    have hqu := Classical.choose_spec (hQ u huS)
    have hqv := Classical.choose_spec (hQ v hvS)
    have hfu : f u = ⟨qu.2, qu.1⟩ := by simp [f, huS, qu]
    have hfv : f v = ⟨qv.2, qv.1⟩ := by simp [f, hvS, qv]
    rw [hfu, hfv] at huv
    have hk : qu.2 = qv.2 := congrArg Sigma.fst huv
    have hp : qu.1 = qv.1 := congrArg Sigma.snd huv
    calc u = qu.1 ^ qu.2 := hqu.2.2.1.symm
      _ = qv.1 ^ qv.2 := by rw [hk, hp]
      _ = v := hqv.2.2.1
  have hcardT : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hT_real : (T.card : ℝ) ≤ 8 * Real.log X * (h / Real.sqrt a + 1) := by
    have hsigma : (T.card : ℕ) = ∑ k ∈ Finset.Icc 2 K,
        (Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊) (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊)).card := by
      simpa [T] using Finset.card_sigma (Finset.Icc 2 K)
        (fun k : ℕ => Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊)
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊))
    rw [hsigma, Nat.cast_sum]
    have hsum_le : ∀ k ∈ Finset.Icc 2 K,
        ((Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊)
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊)).card : ℝ) ≤ h / Real.sqrt a + 1 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) ≤ (1 : ℝ) / k := by positivity
      have hmonoF : ⌊x ^ ((1 : ℝ) / k)⌋₊ ≤ ⌊(x + h) ^ ((1 : ℝ) / k)⌋₊ :=
        Nat.floor_le_floor (Real.rpow_le_rpow hx0 (by linarith) hkpos)
      have hcardk : ((Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊)
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊)).card : ℝ) =
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊ : ℝ) - (⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) := by
        rw [Nat.card_Ioc]
        exact Nat.cast_sub hmonoF
      rw [hcardk]
      exact floor_rpow_sub_le_sv7p2x9 ha_ge1 hxa_a hh0 rfl hk2
    have hsum1 : (∑ k ∈ Finset.Icc 2 K,
        ((Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊)
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊)).card : ℝ)) ≤
        ∑ _k ∈ Finset.Icc 2 K, (h / Real.sqrt a + 1) :=
      Finset.sum_le_sum hsum_le
    have hsum2 : (∑ _k ∈ Finset.Icc 2 K, (h / Real.sqrt a + 1)) =
        ((Finset.Icc 2 K).card : ℝ) * (h / Real.sqrt a + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hB0 : 0 ≤ h / Real.sqrt a + 1 := by positivity
    calc (∑ k ∈ Finset.Icc 2 K,
        ((Finset.Ioc (⌊x ^ ((1 : ℝ) / k)⌋₊)
          (⌊(x + h) ^ ((1 : ℝ) / k)⌋₊)).card : ℝ))
        ≤ ∑ _k ∈ Finset.Icc 2 K, (h / Real.sqrt a + 1) := hsum1
      _ = ((Finset.Icc 2 K).card : ℝ) * (h / Real.sqrt a + 1) := hsum2
      _ ≤ 8 * Real.log X * (h / Real.sqrt a + 1) :=
          mul_le_mul_of_nonneg_right hcardK hB0
  have hST : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcardT
  exact hST.trans hT_real

private theorem theta_psi_diff_pointwise_sv7p2x9
    (ε h X x : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hX4 : 4 ≤ X)
    (ha1 : 1 ≤ ε * X) (hh0 : 0 ≤ h) (hhX : h ≤ X)
    (hxa : ε * X ≤ x) (hxX : x ≤ X) :
    |(Chebyshev.theta (x + h) - Chebyshev.theta x) -
      (Chebyshev.psi (x + h) - Chebyshev.psi x)| ≤
      16 * Real.log X ^ 2 * (h / Real.sqrt (ε * X) + 1) := by
  have hlogX_ge : (1 : ℝ) ≤ Real.log X := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_two_gt_d9
      norm_num
      linarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) hX4)
  have hlog2X_le : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2_le : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2X_pos : 0 < Real.log (2 * X) := by
    apply Real.log_pos
    linarith
  let S0 : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊
  let g : ℕ → ℝ := fun n =>
    if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0
  let S : Finset ℕ := S0.filter
    (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have htheta_psi_eq : ∀ y : ℝ, Chebyshev.psi y - Chebyshev.theta y =
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
        (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    intro y
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime y, Finset.sum_filter]
  have hmono_floor : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit := Finset.sum_Ioc_consecutive
    (fun n : ℕ => if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0)
    (Nat.zero_le ⌊x⌋₊) hmono_floor
  have hD : (Chebyshev.theta (x + h) - Chebyshev.theta x) -
      (Chebyshev.psi (x + h) - Chebyshev.psi x) =
      - ∑ n ∈ S0, g n := by
    have h1 := htheta_psi_eq (x + h)
    have h2 := htheta_psi_eq x
    calc (Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)
        = (Chebyshev.psi x - Chebyshev.theta x) -
            (Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) := by ring
      _ = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0)) -
          (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊,
            (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0)) := by
          rw [h1, h2]
      _ = - ∑ n ∈ S0, g n := by
          dsimp only [S0, g]
          linarith [hsplit]
  have hg_nonneg : ∀ n ∈ S0, 0 ≤ g n := by
    intro n hn
    by_cases hp : n.Prime
    · have hg0 : g n = 0 := by simp [g, hp]
      rw [hg0]
    · have hgL : g n = ArithmeticFunction.vonMangoldt n := by simp [g, hp]
      rw [hgL]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hD_abs : |(Chebyshev.theta (x + h) - Chebyshev.theta x) -
      (Chebyshev.psi (x + h) - Chebyshev.psi x)| =
      ∑ n ∈ S0, g n := by
    rw [hD, abs_neg, abs_of_nonneg (Finset.sum_nonneg hg_nonneg)]
  have hsum_eq : (∑ n ∈ S0, g n) = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    dsimp only [S, g]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hL : ArithmeticFunction.vonMangoldt n = 0
      · simp [hp, hL]
      · simp [hp, hL]
  have hx_bounds : ∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) ≤ x + h := by
    intro n hn
    have hnS := Finset.mem_filter.mp hn
    have hnIoc := Finset.mem_Ioc.mp hnS.1
    constructor
    · have h1 : ⌊x⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hnIoc.1
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      have hx1 : (1 : ℝ) ≤ x := le_trans ha1 hxa
      linarith [Nat.lt_floor_add_one x]
    · have h2 : (n : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hnIoc.2
      have h3 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
      linarith
  have hterm_le : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * X) := by
    intro n hn
    have hb := hx_bounds n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have hx1 : (1 : ℝ) ≤ x := le_trans ha1 hxa
      linarith [hb.1]
    have hn_le_2X : (n : ℝ) ≤ 2 * X := by linarith [hb.2, hxX, hhX]
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hn_le_2X
  have hS_sum_le : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤
      (S.card : ℝ) * Real.log (2 * X) := by
    calc (∑ n ∈ S, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ S, Real.log (2 * X) := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * Real.log (2 * X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hS_card := card_prime_powers_le_sv7p2x9 ε h X x hε hε' hX4 ha1 hh0 hhX hxa hxX
  have hcard_S : (S.card : ℝ) ≤ 8 * Real.log X * (h / Real.sqrt (ε * X) + 1) := by
    simpa [S, S0] using hS_card
  have hsqrt_pos : 0 < Real.sqrt (ε * X) := by
    apply Real.sqrt_pos.mpr
    linarith
  have hB0 : 0 ≤ h / Real.sqrt (ε * X) + 1 := by positivity
  have hcardlog_nonneg : 0 ≤ Real.log (2 * X) := hlog2X_pos.le
  calc |(Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)|
      = ∑ n ∈ S0, g n := hD_abs
    _ = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := hsum_eq
    _ ≤ (S.card : ℝ) * Real.log (2 * X) := hS_sum_le
    _ ≤ (8 * Real.log X * (h / Real.sqrt (ε * X) + 1)) * Real.log (2 * X) :=
        mul_le_mul_of_nonneg_right hcard_S hcardlog_nonneg
    _ ≤ (8 * Real.log X * (h / Real.sqrt (ε * X) + 1)) * (2 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left hlog2X_le
        positivity
    _ = 16 * Real.log X ^ 2 * (h / Real.sqrt (ε * X) + 1) := by ring

/-- LEAF: the theta-to-psi comparison, a prime-power error estimate: uniformly
for `0 ≤ h ≤ X`, the integral over `(ε * X, X)` of the squared difference
between `θ(x + h) - θ(x)` and `ψ(x + h) - ψ(x)` is at most
`C * (h ^ 2 + X) * (log X) ^ 4`. -/
theorem saffari_vaughan_lemma7_p2_split_theta_psi
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ X →
      (∫ x in (ε * X)..X,
        ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) ≤
        C * (h ^ 2 + X) * (log X) ^ 4 := by
  refine ⟨512 / ε, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (1 / ε)] with X hX4 hXinv
  intro h hh0 hhX
  have hεinv : 1 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_left hXinv hε.le
    rwa [mul_one_div_cancel hε.ne'] at h
  have hX_pos : 0 < X := by linarith
  have hX_nonneg : 0 ≤ X := hX_pos.le
  have hεX_pos : 0 < ε * X := by positivity
  have hεXle : ε * X ≤ X := by nlinarith [mul_le_mul_of_nonneg_right hε'.le hX_nonneg]
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (ε * X) := Real.sqrt_pos.mpr hεX_pos
  set A : ℝ → ℝ := fun x =>
    (Chebyshev.theta (x + h) - Chebyshev.theta x) -
      (Chebyshev.psi (x + h) - Chebyshev.psi x) with hAdef
  set M0 : ℝ := 16 * Real.log X ^ 2 * (h / Real.sqrt (ε * X) + 1) with hM0def
  have hM0_nonneg : 0 ≤ M0 := by dsimp [M0]; positivity
  have hbd : ∀ x ∈ Set.Icc (ε * X) X, |A x| ≤ M0 := by
    intro x hx
    exact theta_psi_diff_pointwise_sv7p2x9 ε h X x hε hε' hX4 hεinv hh0 hhX hx.1 hx.2
  have hmeas_A : Measurable A := by
    have hθm : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    have hψm : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
    dsimp [A]
    exact ((hθm.comp (measurable_id.add_const h)).sub hθm).sub
      ((hψm.comp (measurable_id.add_const h)).sub hψm)
  have hintA : IntervalIntegrable (fun x : ℝ => A x ^ 2) volume (ε * X) X :=
    intervalIntegrable_sq_bdd_sv7p2x9 hεXle hmeas_A hM0_nonneg hbd
  have hpt_sq : ∀ x ∈ Set.Icc (ε * X) X, A x ^ 2 ≤ M0 ^ 2 := by
    intro x hx
    have h1 := pow_le_pow_left₀ (abs_nonneg (A x)) (hbd x hx) 2
    rwa [sq_abs] at h1
  have hint_const : IntervalIntegrable (fun _x : ℝ => M0 ^ 2) volume (ε * X) X :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hεXle hintA hint_const hpt_sq
  have hconst_int : (∫ _x in (ε * X)..X, M0 ^ 2) = (X - ε * X) * M0 ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst_int] at hmono
  have hM0sq_nonneg : 0 ≤ M0 ^ 2 := sq_nonneg _
  have hle_X : (X - ε * X) * M0 ^ 2 ≤ X * M0 ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hM0sq_nonneg
    nlinarith [hεX_pos]
  have hint_le : (∫ x in (ε * X)..X, A x ^ 2) ≤ X * M0 ^ 2 :=
    hmono.trans hle_X
  have hsq_le : (h / Real.sqrt (ε * X) + 1) ^ 2 ≤
      2 * (h / Real.sqrt (ε * X)) ^ 2 + 2 := by
    nlinarith [sq_nonneg (h / Real.sqrt (ε * X) - 1)]
  have hdiv_sq : (h / Real.sqrt (ε * X)) ^ 2 = h ^ 2 / (ε * X) := by
    rw [div_pow, Real.sq_sqrt hεX_pos.le]
  have hXbound : X * (h / Real.sqrt (ε * X) + 1) ^ 2 ≤ (2 / ε) * (h ^ 2 + X) := by
    have h1 := mul_le_mul_of_nonneg_left hsq_le hX_nonneg
    rw [hdiv_sq] at h1
    have hsimp : X * (2 * (h ^ 2 / (ε * X)) + 2) = 2 * h ^ 2 / ε + 2 * X := by
      field_simp [hε.ne', hX_pos.ne']
    rw [hsimp] at h1
    have hXle : X ≤ X / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [mul_le_mul_of_nonneg_left hε'.le hX_nonneg]
    have h2 : 2 * h ^ 2 / ε + 2 * X ≤ (2 / ε) * (h ^ 2 + X) := by
      have h3 : 2 * h ^ 2 / ε + 2 * (X / ε) = (2 / ε) * (h ^ 2 + X) := by ring
      linarith
    linarith
  have hM0sq : M0 ^ 2 = 256 * Real.log X ^ 4 * (h / Real.sqrt (ε * X) + 1) ^ 2 := by
    dsimp [M0]
    ring
  have hlog4_nonneg : 0 ≤ 256 * Real.log X ^ 4 := by positivity
  calc (∫ x in (ε * X)..X,
        ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2)
      = ∫ x in (ε * X)..X, A x ^ 2 := rfl
    _ ≤ X * M0 ^ 2 := hint_le
    _ = 256 * Real.log X ^ 4 * (X * (h / Real.sqrt (ε * X) + 1) ^ 2) := by
        rw [hM0sq]; ring
    _ ≤ 256 * Real.log X ^ 4 * ((2 / ε) * (h ^ 2 + X)) :=
        mul_le_mul_of_nonneg_left hXbound hlog4_nonneg
    _ = (512 / ε) * (h ^ 2 + X) * (Real.log X) ^ 4 := by ring

/-- LEAF: the short-range psi mean-square bound: for
`X ^ (1 / 6) * (log X) ^ B ≤ h ≤ X ^ (1 / 3)`, the integral over `(ε * X, X)`
of `(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_short
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → h ≤ X ^ ((1 : ℝ) / 3) →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- LEAF: the middle-range psi mean-square bound: for
`X ^ (1 / 3) ≤ h ≤ X ^ (1 / 2)`, the integral over `(ε * X, X)` of
`(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_middle
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → X ^ ((1 : ℝ) / 3) ≤ h →
        h ≤ X ^ ((1 : ℝ) / 2) →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- LEAF: the long-range psi mean-square bound: for
`X ^ (1 / 2) ≤ h ≤ X`, the integral over `(ε * X, X)` of
`(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_long
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → X ^ ((1 : ℝ) / 2) ≤ h →
        h ≤ X →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- Assembly of `saffari_vaughan_lemma7_p2` from the five leaves. -/
theorem saffari_vaughan_lemma7_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → h ≤ X →
        selbergJ ε X h ≤ C * h ^ 2 * X / (log X) ^ A := by
  obtain ⟨C0, hC0, H0⟩ := saffari_vaughan_lemma7_p2_split_theta_psi ε hε hε'
  obtain ⟨B1, hB1, C1, hC1, H1⟩ := saffari_vaughan_lemma7_p2_split_psi_short ε hε hε' A hA
  obtain ⟨B2, hB2, C2, hC2, H2⟩ := saffari_vaughan_lemma7_p2_split_psi_middle ε hε hε' A hA
  obtain ⟨B3, hB3, C3, hC3, H3⟩ := saffari_vaughan_lemma7_p2_split_psi_long ε hε hε' A hA
  have hA0 : 0 < A / 2 + 2 := by linarith
  have hBmax : 0 < max (max (max B1 B2) B3) (A / 2 + 2) := by
    apply lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hB1 (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  refine ⟨max (max (max B1 B2) B3) (A / 2 + 2), hBmax, ?_⟩
  refine ⟨2 * (C1 + C2 + C3) + 8 * C0, by linarith, ?_⟩
  have hlogpow : ∀ᶠ X : ℝ in atTop, (log X) ^ (A + 4) ≤ X := by
    have h := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1)).bound
      (c := (1 : ℝ)) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hlog : 0 ≤ log X := Real.log_nonneg hX1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) _)] at hX
    simpa using hX
  filter_upwards [H0, H1, H2, H3, hlogpow, eventually_ge_atTop (4 : ℝ)] with X h0 h1 h2 h3 hlp hX2
  intro h hlow hup
  have hX0 : 0 < X := by linarith
  have hLpos : 0 < log X := Real.log_pos (by linarith)
  have hL0 : 0 ≤ log X := hLpos.le
  have hL1 : 1 ≤ log X := by
    have h4 : (1 : ℝ) ≤ log 4 := by
      have h2 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    exact le_trans h4 (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ X))
  have hBge1 : B1 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBge2 : B2 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBge3 : B3 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hBgeA : A + 4 ≤ 2 * (max (max (max B1 B2) B3) (A / 2 + 2)) := by
    have hle : A / 2 + 2 ≤ max (max (max B1 B2) B3) (A / 2 + 2) := le_max_right _ _
    linarith
  have hsq : X ^ ((1 : ℝ) / 3) * (log X) ^ (A + 4) ≤ h ^ 2 := by
    have hlow0 : 0 ≤ X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
      mul_nonneg (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hL0 _)
    have hp2 : (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ hlow0 hlow 2
    have heq : (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 =
        X ^ ((1 : ℝ) / 3) * (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 6)) 2,
        ← Real.rpow_natCast ((log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) 2]
      rw [← Real.rpow_mul hX0.le (1 / 6) ((2 : ℕ) : ℝ), ← Real.rpow_mul hL0 _ ((2 : ℕ) : ℝ)]
      congr 1
      · congr 1; norm_num
      · congr 1; push_cast; ring
    have hmono : (log X) ^ (A + 4) ≤ (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hBgeA
    calc X ^ ((1 : ℝ) / 3) * (log X) ^ (A + 4)
        ≤ X ^ ((1 : ℝ) / 3) * (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hX0.le _)
      _ = (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 := heq.symm
      _ ≤ h ^ 2 := hp2
  have hLge : (log X) ^ (A + 4) ≤ h ^ 2 := by
    have hx : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have hp : 0 ≤ (log X) ^ (A + 4) := Real.rpow_nonneg hL0 _
    have := mul_le_mul_of_nonneg_right hx hp
    rw [one_mul] at this
    linarith
  have hterm1 : h ^ 2 * (log X) ^ 4 ≤ h ^ 2 * X / (log X) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
    have e : h ^ 2 * (log X) ^ 4 * (log X) ^ A = h ^ 2 * (log X) ^ (A + 4) := by
      rw [mul_assoc, ← Real.rpow_natCast (log X) 4, ← Real.rpow_add hLpos]
      congr 2; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlp (sq_nonneg h)
  have hterm2 : X * (log X) ^ 4 ≤ h ^ 2 * X / (log X) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
    have e : X * (log X) ^ 4 * (log X) ^ A = X * (log X) ^ (A + 4) := by
      rw [mul_assoc, ← Real.rpow_natCast (log X) 4, ← Real.rpow_add hLpos]
      congr 2; ring
    rw [e, mul_comm (h ^ 2) X]
    exact mul_le_mul_of_nonneg_left hLge hX0.le
  have hS0 : 0 ≤ h ^ 2 * X / (log X) ^ A := by positivity
  have hbound : (h ^ 2 + X) * (log X) ^ 4 ≤ 2 * (h ^ 2 * X / (log X) ^ A) := by
    have hsum : (h ^ 2 + X) * (log X) ^ 4 = h ^ 2 * (log X) ^ 4 + X * (log X) ^ 4 := by ring
    rw [hsum]
    linarith
  have herr0 : C0 * (h ^ 2 + X) * (log X) ^ 4 ≤ 2 * C0 * (h ^ 2 * X / (log X) ^ A) := by
    have := mul_le_mul_of_nonneg_left hbound hC0.le
    linarith
  have hhpos : 0 < h := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hX0 _) (Real.rpow_pos_of_pos hLpos _)) hlow
  have herr_int := h0 h hhpos.le hup
  have herr : (∫ x in (ε * X)..X,
      ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) ≤
      2 * C0 * (h ^ 2 * X / (log X) ^ A) := le_trans herr_int herr0
  have hlow1 : X ^ ((1 : ℝ) / 6) * (log X) ^ B1 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge1) (Real.rpow_nonneg hX0.le _)
  have hlow2 : X ^ ((1 : ℝ) / 6) * (log X) ^ B2 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge2) (Real.rpow_nonneg hX0.le _)
  have hlow3 : X ^ ((1 : ℝ) / 6) * (log X) ^ B3 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge3) (Real.rpow_nonneg hX0.le _)
  have hK0 : 0 ≤ C1 + C2 + C3 := by linarith
  have hpsi : (∫ x in (ε * X)..X,
      (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
      (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) := by
    by_cases hc1 : h ≤ X ^ ((1 : ℝ) / 3)
    · have hle := h1 h (le_trans hlow1 hlow) hc1
      have hC1le : C1 ≤ C1 + C2 + C3 := by linarith
      calc _ ≤ C1 * h ^ 2 * X / (log X) ^ A := hle
        _ = C1 * (h ^ 2 * X / (log X) ^ A) := by ring
        _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
            mul_le_mul_of_nonneg_right hC1le hS0
    · have hc1' : X ^ ((1 : ℝ) / 3) ≤ h := le_of_not_ge hc1
      by_cases hc2 : h ≤ X ^ ((1 : ℝ) / 2)
      · have hle := h2 h (le_trans hlow2 hlow) hc1' hc2
        have hC2le : C2 ≤ C1 + C2 + C3 := by linarith
        calc _ ≤ C2 * h ^ 2 * X / (log X) ^ A := hle
          _ = C2 * (h ^ 2 * X / (log X) ^ A) := by ring
          _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right hC2le hS0
      · have hc2' : X ^ ((1 : ℝ) / 2) ≤ h := le_of_not_ge hc2
        have hle := h3 h (le_trans hlow3 hlow) hc2' hup
        have hC3le : C3 ≤ C1 + C2 + C3 := by linarith
        calc _ ≤ C3 * h ^ 2 * X / (log X) ^ A := hle
          _ = C3 * (h ^ 2 * X / (log X) ^ A) := by ring
          _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right hC3le hS0
  have hsqb := saffari_vaughan_lemma7_p2_split_square_bound ε hε hε' X h hX0.le
  calc selbergJ ε X h
      ≤ 2 * (∫ x in (ε * X)..X, (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) +
        2 * (∫ x in (ε * X)..X,
          ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
            (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) := hsqb
    _ ≤ 2 * ((C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A)) +
        2 * (2 * C0 * (h ^ 2 * X / (log X) ^ A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpsi (by norm_num))
          (mul_le_mul_of_nonneg_left herr (by norm_num))
    _ = (2 * (C1 + C2 + C3) + 4 * C0) * (h ^ 2 * X / (log X) ^ A) := by ring
    _ ≤ (2 * (C1 + C2 + C3) + 8 * C0) * h ^ 2 * X / (log X) ^ A := by
        have h1 : 2 * (C1 + C2 + C3) + 4 * C0 ≤ 2 * (C1 + C2 + C3) + 8 * C0 := by linarith
        calc (2 * (C1 + C2 + C3) + 4 * C0) * (h ^ 2 * X / (log X) ^ A)
            ≤ (2 * (C1 + C2 + C3) + 8 * C0) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right h1 hS0
          _ = (2 * (C1 + C2 + C3) + 8 * C0) * (h ^ 2 * X) / (log X) ^ A :=
              mul_div_assoc' _ _ _
          _ = (2 * (C1 + C2 + C3) + 8 * C0) * h ^ 2 * X / (log X) ^ A := by
              rw [← mul_assoc]

end LeanLab.LZPowersOfTwo.Burst8P2
