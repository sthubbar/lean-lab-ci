/-
AGY task131 route step for `leaf_upper_sifted_tapered` in
LeanLab.BHP1997.Decomp312bFeed1122UpperSupply, P0069 Section 4, pages 24 to 27 and 41 to 42.

The two LEAF statements below are those of Route1127MajorantSplit, with the page 42 taper
written inline as the Mathlib `ContDiffBump` centred at 9/8 with inner radius 3/8 and outer
radius 1/2, equal to 1 on [3/4, 3/2] and supported in (5/8, 13/8). It is the same bump as
`upperTaperBump` of SPLIT_leaf_upper_sifted_tapered, which imports the target file, so it
cannot be reused there. Decomp312bFeed1122UpperSupply imports this file and proves
`leaf_upper_sifted_tapered` from these two leaves with no other sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

namespace LeanLab.BHP1997.Decomp312bFeed1122
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open scoped BigOperators
open Filter

/-! ### Transplants of the route lemmas of `Route1127MajorantSplit` and
`SPLIT_leaf_upper_sifted_tapered`

Those two files are imported by, or import, this one, so their proofs cannot be reused by
import here. The four lemmas below are copied verbatim from them. -/

/-- A prime at least the cutoff passes the basic sieve. PROVED (verbatim from
`Route1127MajorantSplit.siftedWeight_prime`). -/
theorem t131_siftedWeight_prime {k z : ℕ} (hk : k.Prime) (hz : z ≤ k) : siftedWeight k z = 1 := by
  unfold siftedWeight
  exact if_pos (Or.inr (by rw [hk.minFac_eq]; exact hz))

/-- For large `x` the sieve cutoff exp(log^(9/10) x), rounded up, is below 3x/4. PROVED
(verbatim from `Route1127MajorantSplit.eventually_cutoff_le`). -/
theorem t131_eventually_cutoff_le :
    ∀ᶠ x : ℝ in atTop, (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) < 3 / 4 * x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1024 : ℝ),
    eventually_ge_atTop (4 : ℝ)] with x hL hx4
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith
  have h10 : (2 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have h9 : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hsplit : L = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hgap : L ^ (9 / 10 : ℝ) ≤ L - 1 := by
    have : L ^ (9 / 10 : ℝ) * 2 ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left h10 (by linarith)
    linarith
  have hexp : Real.exp (L ^ (9 / 10 : ℝ)) ≤ x / 2 := by
    calc Real.exp (L ^ (9 / 10 : ℝ)) ≤ Real.exp (L - 1) := Real.exp_le_exp.mpr hgap
      _ = x / Real.exp 1 := by rw [Real.exp_sub, hLdef, Real.exp_log hx0]
      _ ≤ x / 2 := by
          apply div_le_div_of_nonneg_left hx0.le (by norm_num)
          have := Real.add_one_le_exp (1 : ℝ); linarith
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (L ^ (9 / 10 : ℝ))).le
  linarith

/-- For large `x` the left end of I1 is at least 3x/4. PROVED (verbatim from
`SPLIT_leaf_upper_sifted_tapered.eventually_left_end_I1`). -/
theorem t131_eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- On I1 the sifted prime indicator is the prime indicator for all large `x`. PROVED
(verbatim from `Route1127PrimeDensity.sifted_prime_eq_on_I1`). -/
theorem t131_sifted_prime_eq_on_I1 :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (fun _ k => primeWeight k) x k = primeWeight k := by
  filter_upwards [t131_eventually_left_end_I1, t131_eventually_cutoff_le,
    eventually_gt_atTop (0 : ℝ)] with x hI1 hz hx0
  intro k hk
  unfold section4SiftedFamily
  simp only []
  by_cases hkp : k.Prime
  · have hlow : x - referenceWidth x < (k : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
    have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
      have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    rw [t131_siftedWeight_prime hkp hzk, mul_one]
  · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
    rw [this, zero_mul]

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED (verbatim
from `Decomp312bFeed1122UpperSupply.referenceDensity_of_eventually_eq`, which is
cycle-blocked). -/
theorem t131_referenceDensity_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-! ### Per-character Siegel-Walfisz

`LeanLab.PNTPort.PsiChi.siegelWalfisz` proves the residue-class form, and its two internal
steps `hprin` and `hnp` are per-character. Transcribing them gives the character-twisted
form used below, uniformly in the character of modulus at most `log y ^ A`. -/

/-- Per-character Siegel-Walfisz: the character-twisted von Mangoldt sum is `delta` times
`y`, up to `exp (-c sqrt (log y))`, for every `y >= 2` and every character of modulus at
most `log y ^ A`. -/
theorem t131_psiChi_delta_bound (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ y : ℝ, 2 ≤ y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ Real.log y ^ A →
        ‖LeanLab.PNTPort.BV.psiChi y χ - Thm2.delta χ * (y : ℂ)‖ ≤
          K * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  obtain ⟨c₁, K₁, hc₁, h₁⟩ := LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound A hA
  obtain ⟨cP, hcP, KP, hP⟩ := LeanLab.PNTPort.psi_explicit_strong
  have hKP : 0 ≤ KP := LeanLab.PNTPort.PsiChi.KP_nonneg hP
  obtain ⟨K₂, hK₂, h₂⟩ := LeanLab.PNTPort.BV.log_rpow_le_sqrt 2
  set c := min c₁ cP with hcdef
  have hc : 0 < c := lt_min hc₁ hcP
  have hMpos : 0 < max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) := by
    have h0 : (0 : ℝ) ≤ max K₁ 0 := le_max_right _ _
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) := by positivity
    linarith
  refine ⟨c, max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2), hc, hMpos, ?_⟩
  intro y hy q hqN χ hq
  haveI : NeZero q := hqN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log y := Real.log_pos (by linarith)
  set L := Real.log y with hLdef
  set E := Real.exp (-c * Real.sqrt L) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : Real.exp (-c₁ * Real.sqrt L) ≤ E := by
    rw [hEdef]
    apply Real.exp_le_exp.mpr
    have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ cP) hs
    linarith
  have hEP : Real.exp (-cP * Real.sqrt L) ≤ E := by
    rw [hEdef]
    apply Real.exp_le_exp.mpr
    have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ cP) hs
    linarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq : Real.log q ≤ A * L := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hle := Real.log_le_log hq0 hq
    rw [Real.log_rpow hL0] at hle
    by_cases h1L : 1 ≤ L
    · have hll : Real.log L ≤ L := Real.log_le_self (by linarith)
      nlinarith
    · have h1L' : L < 1 := lt_of_not_ge h1L
      have hneg : Real.log L < 0 := Real.log_neg (by linarith : 0 < L) h1L'
      nlinarith
  rcases eq_or_ne χ 1 with hχ | hχ
  · -- the principal character
    subst hχ
    have hdelta : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by
      unfold Thm2.delta
      simp
    rw [hdelta, one_mul]
    have hbad : (∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) = LeanLab.PNTPort.BV.psiBad y q := rfl
    have hp1 := LeanLab.PNTPort.BV.norm_psiChi_one_sub (q := q) y
    rw [hbad] at hp1
    have hbad2 : LeanLab.PNTPort.BV.psiBad y q ≤ A / Real.log 2 * L ^ (2 : ℝ) := by
      refine (LeanLab.PNTPort.BV.psiBad_le (by linarith : (1 : ℝ) ≤ y) hq1).trans ?_
      rw [Real.rpow_two]
      have h3 : Real.log q / Real.log 2 ≤ A * L / Real.log 2 :=
        div_le_div_of_nonneg_right hlogq hl2.le
      have h3' : Real.log q / Real.log 2 * L ≤ A * L / Real.log 2 * L :=
        mul_le_mul_of_nonneg_right h3 hL0.le
      calc Real.log q / Real.log 2 * L ≤ A * L / Real.log 2 * L := h3'
        _ = A / Real.log 2 * L ^ 2 := by ring
    have h4 : L ^ (2 : ℝ) ≤ K₂ * Real.sqrt y := h₂ y hy
    have h5 : Real.sqrt y ≤ Real.exp (c ^ 2 / 2) * (y * E) := by
      have hs := LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) (by linarith : (1 : ℝ) ≤ y)
      simpa [hLdef, hEdef] using hs
    have hψ : ‖(((Chebyshev.psi y : ℝ)) : ℂ) - (y : ℂ)‖ ≤ KP * y * E := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (hP y hy).trans ?_
      apply mul_le_mul_of_nonneg_left hEP
      exact mul_nonneg hKP hy0.le
    have hAlog : 0 ≤ A / Real.log 2 := by positivity
    have hK2pos : 0 < K₂ := hK₂
    have hbad3 : LeanLab.PNTPort.BV.psiBad y q ≤
        A / Real.log 2 * (K₂ * (Real.exp (c ^ 2 / 2) * (y * E))) := by
      calc LeanLab.PNTPort.BV.psiBad y q ≤ A / Real.log 2 * L ^ (2 : ℝ) := hbad2
        _ ≤ A / Real.log 2 * (K₂ * Real.sqrt y) := by
            apply mul_le_mul_of_nonneg_left _ hAlog
            exact h4
        _ ≤ A / Real.log 2 * (K₂ * (Real.exp (c ^ 2 / 2) * (y * E))) := by
            apply mul_le_mul_of_nonneg_left _ hAlog
            apply mul_le_mul_of_nonneg_left h5 hK₂.le
    refine (norm_sub_le_norm_sub_add_norm_sub (LeanLab.PNTPort.BV.psiChi y
      (1 : DirichletCharacter ℂ q)) (((Chebyshev.psi y : ℝ)) : ℂ) (y : ℂ)).trans ?_
    have hyE : 0 ≤ y * E := mul_nonneg hy0.le hEpos.le
    have hkey : LeanLab.PNTPort.BV.psiBad y q + KP * y * E ≤
        (max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2)) * y * E := by
      have h0 : (0 : ℝ) ≤ max K₁ 0 := le_max_right _ _
      nlinarith [hbad3, hyE, h0, mul_nonneg h0 hyE, hKP]
    linarith [hp1, hψ, hkey]
  · -- a non-principal character
    have hdelta : Thm2.delta χ = 0 := by
      unfold Thm2.delta
      simp [hχ]
    rw [hdelta, zero_mul, sub_zero]
    have hK1 : K₁ * y * Real.exp (-c₁ * Real.sqrt L) ≤ max K₁ 0 * y * E := by
      have e1 : 0 ≤ Real.exp (-c₁ * Real.sqrt L) := (Real.exp_pos _).le
      calc K₁ * y * Real.exp (-c₁ * Real.sqrt L)
          ≤ max K₁ 0 * y * Real.exp (-c₁ * Real.sqrt L) := by
            apply mul_le_mul_of_nonneg_right _ e1
            exact mul_le_mul_of_nonneg_right (le_max_left K₁ 0) hy0.le
        _ ≤ max K₁ 0 * y * E := by
            apply mul_le_mul_of_nonneg_left hE1
            exact mul_nonneg (le_max_right K₁ 0) hy0.le
    have hstep : max K₁ 0 * y * E ≤
        (max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2)) * y * E := by
      have hpos : 0 ≤ KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) := by positivity
      have hyE : 0 ≤ y * E := mul_nonneg hy0.le hEpos.le
      nlinarith [mul_nonneg hpos hyE]
    calc ‖LeanLab.PNTPort.BV.psiChi y χ‖
        ≤ K₁ * y * Real.exp (-c₁ * Real.sqrt L) := h₁ y hy q χ hχ hq
      _ ≤ max K₁ 0 * y * E := hK1
      _ ≤ (max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2)) * y * E := hstep

/-- `psiChi` splits into the contribution of the primes and of the prime powers. -/
theorem t131_psiChi_split (y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    LeanLab.PNTPort.BV.psiChi y χ =
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) +
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
  unfold LeanLab.PNTPort.BV.psiChi
  have hI : Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) (fun n => n.Prime)
    (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => by
    rw [Finset.mem_filter] at hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hn.2])

/-- The prime-power part of `psiChi` is `psi - theta`, hence of size `sqrt`. -/
theorem t131_not_prime_part_le (y : ℝ) (hy : 1 ≤ y) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      2 * Real.sqrt y * Real.log y := by
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
  refine hstep.trans ?_
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime y]
  exact Chebyshev.psi_sub_theta_le hy

/-- The character-twisted `theta` is `delta` times `y`, up to the exponential error of
Siegel-Walfisz plus the prime-power loss `2 sqrt y log y`. -/
theorem t131_thetaChi_delta_bound (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ y : ℝ, 2 ≤ y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ Real.log y ^ A →
        ‖(∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
            (Real.log n : ℂ) * χ (n : ZMod q)) - Thm2.delta χ * (y : ℂ)‖ ≤
          K * y * Real.exp (-c * Real.sqrt (Real.log y)) + 2 * Real.sqrt y * Real.log y := by
  obtain ⟨c, K, hc, hK, h⟩ := t131_psiChi_delta_bound A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro y hy q hqN χ hq
  haveI : NeZero q := hqN
  set T := ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
      (Real.log n : ℂ) * χ (n : ZMod q) with hT
  set N := ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hN
  have hsplit : LeanLab.PNTPort.BV.psiChi y χ = T + N := t131_psiChi_split y q χ
  have hNle : ‖N‖ ≤ 2 * Real.sqrt y * Real.log y :=
    t131_not_prime_part_le y (by linarith) q χ
  have hkey : T - Thm2.delta χ * (y : ℂ) =
      (LeanLab.PNTPort.BV.psiChi y χ - Thm2.delta χ * (y : ℂ)) - N := by
    rw [hsplit]; ring
  rw [hkey]
  exact (norm_sub_le _ _).trans (add_le_add (h y hy q χ hq) hNle)

/-! ### Absorbing the errors into the interval gain

The reference interval has length `x exp (-3 log x ^ (1/3))`. Every error below is either
`exp (-c sqrt (log x))` or a power of `x`, and both beat that gain eventually. -/

/-- `k ≤ L ^ (1/n)` follows from `k ^ n ≤ L`, for `k ≥ 0` and `n > 0`. -/
theorem t131_rpow_inv_nat_ge {n : ℕ} (hn : 0 < n) {k L : ℝ} (hk : 0 ≤ k) (hL : k ^ n ≤ L) :
    k ≤ L ^ ((1 : ℝ) / n) := by
  have hL0 : (0 : ℝ) ≤ L := le_trans (pow_nonneg hk n) hL
  have hu : (0 : ℝ) ≤ L ^ ((1 : ℝ) / n) := Real.rpow_nonneg hL0 _
  by_contra hcon
  push_neg at hcon
  have h1 : (L ^ ((1 : ℝ) / n)) ^ n = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    have h2 : (1 : ℝ) / n * n = 1 := by
      have hn' : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [h2, Real.rpow_one]
  have h2 : (L ^ ((1 : ℝ) / n)) ^ n < k ^ n := pow_lt_pow_left₀ hcon hu hn.ne'
  rw [h1] at h2
  linarith

/-- `log x ^ N * exp (-lam log x ^ p)` is eventually at most `δ`, for `lam > 0`, `p > 0`. -/
theorem t131_eventually_log_rpow_mul_exp_neg (lam : ℝ) (hlam : 0 < lam) (p : ℝ) (hp : 0 < p)
    (N : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x ^ N * Real.exp (-lam * Real.log x ^ p) ≤ δ := by
  by_cases hN : N ≤ 0
  · set C₀ := max (-Real.log δ) 0 / lam with hC₀
    have hC0 : 0 ≤ C₀ := by
      have h1 : (0 : ℝ) ≤ max (-Real.log δ) 0 := le_max_right _ _
      rw [hC₀]; positivity
    have hC0eq : lam * C₀ = max (-Real.log δ) 0 := by
      rw [hC₀]; field_simp
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (C₀ ^ ((1 : ℝ) / p))] with x hx hxB
    have hL0 : 0 < Real.log x := by linarith
    have htB : C₀ ≤ Real.log x ^ p := by
      rcases lt_or_eq_of_le hC0 with h | h
      · have h1 : (C₀ ^ ((1 : ℝ) / p)) ^ p = C₀ := by
          rw [← Real.rpow_mul h.le]
          have h2 : (1 : ℝ) / p * p = 1 := by field_simp
          rw [h2, Real.rpow_one]
        rw [← h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg h.le _) hxB hp.le
      · rw [← h]
        exact Real.rpow_nonneg hL0.le p
    have h1 : Real.log x ^ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hN
    have h2 : Real.exp (-lam * Real.log x ^ p) ≤ δ := by
      have h5 : -Real.log δ ≤ lam * Real.log x ^ p := by
        have h6 : -Real.log δ ≤ max (-Real.log δ) 0 := le_max_left _ _
        have h7 : lam * C₀ ≤ lam * Real.log x ^ p := mul_le_mul_of_nonneg_left htB hlam.le
        rw [hC0eq] at h7
        linarith
      calc Real.exp (-lam * Real.log x ^ p) ≤ Real.exp (Real.log δ) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = δ := Real.exp_log hδ
    calc Real.log x ^ N * Real.exp (-lam * Real.log x ^ p) ≤ 1 * δ :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = δ := one_mul δ
  · push_neg at hN
    obtain ⟨K, hK, hKle⟩ := LeanLab.PNTPort.BV.rpow_le_mul_exp (N / p) (lam / 2)
      (by positivity) (by positivity)
    set B := (lam / 2)⁻¹ * max (Real.log K - Real.log δ) 1 with hBdef
    have hBpos : 0 < B := by
      have h1 : 0 < (lam / 2)⁻¹ := by positivity
      have h2 : 0 < max (Real.log K - Real.log δ) 1 :=
        lt_of_lt_of_le one_pos (le_max_right _ _)
      exact mul_pos h1 h2
    have hBB : (lam / 2) * B = max (Real.log K - Real.log δ) 1 := by
      rw [hBdef]; field_simp
    have hBk : Real.log K - Real.log δ ≤ (lam / 2) * B := by
      rw [hBB]; exact le_max_left _ _
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (B ^ ((1 : ℝ) / p))] with x hx
    have hBp : 0 < B ^ ((1 : ℝ) / p) := Real.rpow_pos_of_pos hBpos _
    have hL0 : 0 < Real.log x := lt_of_lt_of_le hBp hx
    have ht0 : 0 ≤ Real.log x ^ p := Real.rpow_nonneg hL0.le p
    have htB : B ≤ Real.log x ^ p := by
      have h1 : (B ^ ((1 : ℝ) / p)) ^ p = B := by
        rw [← Real.rpow_mul hBpos.le]
        have h2 : (1 : ℝ) / p * p = 1 := by field_simp
        rw [h2, Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) hx hp.le
    have hLN : Real.log x ^ N = (Real.log x ^ p) ^ (N / p) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      have hp' : p ≠ 0 := hp.ne'
      field_simp
    rw [hLN]
    have h1 : (Real.log x ^ p) ^ (N / p) ≤ K * Real.exp ((lam / 2) * (Real.log x ^ p)) :=
      hKle _ ht0
    have hexp : Real.exp ((lam / 2) * (Real.log x ^ p)) * Real.exp (-lam * Real.log x ^ p) =
        Real.exp (-(lam / 2) * (Real.log x ^ p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hBk2 : Real.log K - Real.log δ ≤ (lam / 2) * (Real.log x ^ p) := by
      have hpos : (0 : ℝ) ≤ lam / 2 := by positivity
      calc Real.log K - Real.log δ ≤ (lam / 2) * B := hBk
        _ ≤ (lam / 2) * (Real.log x ^ p) := mul_le_mul_of_nonneg_left htB hpos
    have h2 : Real.exp (-(lam / 2) * (Real.log x ^ p)) ≤
        Real.exp (-(Real.log K - Real.log δ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc (Real.log x ^ p) ^ (N / p) * Real.exp (-lam * Real.log x ^ p)
        ≤ (K * Real.exp ((lam / 2) * (Real.log x ^ p))) *
            Real.exp (-lam * Real.log x ^ p) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * Real.exp (-(lam / 2) * (Real.log x ^ p)) := by rw [mul_assoc, hexp]
      _ ≤ K * Real.exp (-(Real.log K - Real.log δ)) := mul_le_mul_of_nonneg_left h2 hK.le
      _ = δ := by
          rw [neg_sub, Real.exp_sub, Real.exp_log hK, Real.exp_log hδ]
          field_simp

/-! ### Summation by parts

The passage from the `Λ`-weighted sum to the prime indicator on a short interval, and from
`θ` to `π`, both need summation by parts with the *weight* differenced. -/

/-- `Ioc m n` is `Ioo m n` together with `n`, for `m < n`. -/
theorem t131_Ioc_eq_insert_Ioo {m n : ℕ} (h : m < n) :
    Finset.Ioc m n = insert n (Finset.Ioo m n) := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h2 with h3 | h3
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl h3
  · rintro (rfl | ⟨h1, h2⟩) <;> omega

/-- Summation by parts on `Ioc`, differencing the weight. -/
theorem t131_abel_identity (b : ℕ → ℂ) (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ) =
        (∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ioc_succ_top hmn, ih m hmn, Finset.sum_Ioc_succ_top hmn,
        show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n]
      rcases Nat.lt_or_eq_of_le hmn with h2 | h2
      · have hnin : n ∉ Finset.Ioo m n := by simp
        rw [t131_Ioc_eq_insert_Ioo h2]
        simp only [Finset.sum_insert hnin]
        push_cast
        have hS : (∑ j ∈ Finset.Ioc m n, b j) = b n + ∑ j ∈ Finset.Ioo m n, b j := by
          rw [t131_Ioc_eq_insert_Ioo h2, Finset.sum_insert hnin]
        rw [hS]
        ring
      · subst h2
        simp
    · obtain rfl : m = n + 1 := le_antisymm hm hge
      simp

/-- The telescoping sum of the weight increments over `Ioo`. -/
theorem t131_sum_Ioo_sub_eq (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m < n → ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) = w (m + 1) - w n := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
    · rw [show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n,
        t131_Ioc_eq_insert_Ioo hlt, Finset.sum_insert (by simp), ih m hlt]
      ring
    · subst heq
      rw [show Finset.Ioo m (m + 1) = Finset.Ioc m m from Finset.Ioo_succ_right_eq_Ioc m m]
      simp

/-- The summation-by-parts bound: if every partial sum of `b` over `Ioc m ·` is at most
`M`, and the positive decreasing weight `w` is bounded below by `0`, then the weighted sum
is at most `M * w (m+1)`. -/
theorem t131_abel_bound {b : ℕ → ℂ} {w : ℕ → ℝ} {m n : ℕ} {M : ℝ}
    (hmn : m ≤ n) (hM0 : 0 ≤ M)
    (hM : ∀ k, m ≤ k → k ≤ n → ‖∑ j ∈ Finset.Ioc m k, b j‖ ≤ M)
    (hwpos : ∀ k, m < k → k ≤ n + 1 → 0 < w k)
    (hwdec : ∀ k, m < k → k ≤ n → w (k + 1) ≤ w k) :
    ‖∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ)‖ ≤ M * w (m + 1) := by
  have hwm1 : 0 < w (m + 1) := hwpos (m + 1) (by omega) (by omega)
  rcases Nat.lt_or_eq_of_le hmn with hlt | heq
  · rw [t131_abel_identity b w n m hmn]
    have hwn : 0 < w n := hwpos n hlt (by omega)
    have hSn : ‖∑ j ∈ Finset.Ioc m n, b j‖ ≤ M := hM n hmn le_rfl
    have hp1 : ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ)‖ ≤ M * w n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn]
      exact mul_le_mul_of_nonneg_right hSn hwn.le
    have hp2 : ‖∑ k ∈ Finset.Ioo m n,
        (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        M * (w (m + 1) - w n) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ioo m n,
          ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
            M * (w k - w (k + 1)) := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        have hSk := hM k (le_of_lt hk.1) (le_of_lt hk.2)
        have hwk : 0 < w (k + 1) := hwpos (k + 1) (by omega) (by omega)
        have hmono := hwdec k hk.1 (le_of_lt hk.2)
        have hnn : 0 ≤ w k - w (k + 1) := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right hSk hnn
      calc ∑ k ∈ Finset.Ioo m n, ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ioo m n, M * (w k - w (k + 1)) := Finset.sum_le_sum hterm
        _ = M * ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) := by rw [Finset.mul_sum]
        _ = M * (w (m + 1) - w n) := by rw [t131_sum_Ioo_sub_eq w n m hlt]
    calc ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
        ≤ _ + _ := norm_add_le _ _
      _ ≤ M * w n + M * (w (m + 1) - w n) := add_le_add hp1 hp2
      _ = M * w (m + 1) := by ring
  · subst heq
    have h0 : ‖∑ k ∈ Finset.Ioc m m, b k * (w k : ℂ)‖ = 0 := by simp
    rw [h0]
    exact mul_nonneg hM0 hwm1.le

/-! ### The I1 density of the primes

`ReferenceDensity 1 primeWeight` from the per-character Siegel-Walfisz estimate
`t131_thetaChi_delta_bound`: on `I1` the `log`-weight differs from the constant `log x` by
a relative error of size `y1 / x = exp (-3 log^(1/3) x)`, so the `log`-weighted prime sum
already gives the prime count, and the prime-power loss `sqrt x log x` and the
Siegel-Walfisz error `x exp (-c sqrt (log x))` both beat every `log` power saving of `y1`. -/

/-- `Ioc 0 n` splits at `m ≤ n`. -/
private theorem t131_sum_Ioc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m n : ℕ}
    (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ioc 0 n, f k = (∑ k ∈ Finset.Ioc 0 m, f k) + ∑ k ∈ Finset.Ioc m n, f k := by
  rcases Nat.lt_or_eq_of_le hmn with h | h
  · have hd : Disjoint (Finset.Ioc 0 m) (Finset.Ioc m n) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_Ioc] at ha hb
      omega
    rw [← Finset.sum_union hd]
    congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  · subst h
    simp

/-- The character-twisted prime log sum of `I1` is `delta` times the width of `I1`, up to
the Siegel-Walfisz error and the prime-power loss. -/
private theorem t131_theta_window (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ x : ℝ, 0 < x → 4 ≤ x → 2 * referenceWidth x ≤ x → 4 ≤ Real.log x →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log x ^ A →
      ‖(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (if k.Prime then (Real.log k : ℂ) * χ (k : ZMod q) else 0)) -
          Thm2.delta χ * (referenceWidth x : ℂ)‖ ≤
        2 * K * x * Real.exp (-c * Real.sqrt (Real.log (x - referenceWidth x))) +
          4 * Real.sqrt x * Real.log x := by
  obtain ⟨c, K, hc, hK, h⟩ := t131_thetaChi_delta_bound (2 * A) (by linarith)
  refine ⟨c, K, hc, hK, ?_⟩
  intro x hx0 hx4 hxY hL q hqN χ hq
  haveI : NeZero q := hqN
  set Y := referenceWidth x with hYdef
  set L := Real.log x with hLdef
  have hYpos : 0 < Y := by
    rw [hYdef]
    unfold referenceWidth
    positivity
  have hLpos : (0 : ℝ) < L := by linarith
  have hxm : (2 : ℝ) ≤ x - Y := by linarith
  have hmY0 : (0 : ℝ) < x - Y := by linarith
  have hmx : x - Y ≤ x := by linarith
  have hmn : ⌊x - Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hmx
  set f : ℕ → ℂ := fun k => if k.Prime then (Real.log k : ℂ) * χ (k : ZMod q) else 0
  -- the Siegel-Walfisz exponent `A` is strengthened to `2A` at both endpoints
  have hq2A : (q : ℝ) ≤ L ^ (2 * A) :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hlogY : L / 2 ≤ Real.log (x - Y) := by
    have h1 : Real.log (x / 2) ≤ Real.log (x - Y) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (x / 2) = L - Real.log 2 := by
      rw [Real.log_div hx0.ne' (by norm_num)]
    have h3 : Real.log 2 ≤ L / 2 := by
      have h4 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    linarith
  have hq2AY : (q : ℝ) ≤ Real.log (x - Y) ^ (2 * A) := by
    have hb : L ^ A ≤ (L ^ 2 / 4) ^ A :=
      Real.rpow_le_rpow (le_of_lt hLpos) (by nlinarith) hA.le
    have hb2 : (L ^ 2 / 4) ^ A = (L / 2) ^ (2 * A) := by
      have h1 : L ^ 2 / 4 = (L / 2) ^ 2 := by ring
      rw [h1, ← Real.rpow_natCast (L / 2) 2]
      exact (Real.rpow_mul (x := L / 2) (by positivity) 2 A).symm
    have hb3 : (L / 2) ^ (2 * A) ≤ Real.log (x - Y) ^ (2 * A) :=
      Real.rpow_le_rpow (by positivity) hlogY (by positivity)
    exact hq.trans (hb.trans (hb2.trans_le hb3))
  have b1 := h x (by linarith) q χ hq2A
  have b2 := h (x - Y) hxm q χ hq2AY
  -- the window sum is the difference of the two endpoint sums
  have hPx : (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, f k) =
      ∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k.Prime), (Real.log k : ℂ) * χ (k : ZMod q) := by
    rw [Finset.sum_filter]
  have hPY : (∑ k ∈ Finset.Ioc 0 ⌊x - Y⌋₊, f k) =
      ∑ k ∈ (Finset.Ioc 0 ⌊x - Y⌋₊).filter (fun k => k.Prime),
        (Real.log k : ℂ) * χ (k : ZMod q) := by
    rw [Finset.sum_filter]
  have hsplit := t131_sum_Ioc_split f hmn
  rw [hPx, hPY] at hsplit
  have hwin : (∑ k ∈ Finset.Ioc ⌊x - Y⌋₊ ⌊x⌋₊, f k) =
      (∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k.Prime),
        (Real.log k : ℂ) * χ (k : ZMod q)) -
      (∑ k ∈ (Finset.Ioc 0 ⌊x - Y⌋₊).filter (fun k => k.Prime),
        (Real.log k : ℂ) * χ (k : ZMod q)) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsplit.symm
  have hcast : ((x : ℝ) : ℂ) - ((x - Y : ℝ) : ℂ) = (Y : ℂ) := by
    push_cast [show x - (x - Y) = Y by ring]
    ring
  have hstep : (∑ k ∈ Finset.Ioc ⌊x - Y⌋₊ ⌊x⌋₊, f k) - Thm2.delta χ * (Y : ℂ) =
      ((∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k.Prime),
          (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * (x : ℂ)) -
      ((∑ k ∈ (Finset.Ioc 0 ⌊x - Y⌋₊).filter (fun k => k.Prime),
          (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * ((x - Y : ℝ) : ℂ)) := by
    rw [hwin]
    rw [← hcast]
    ring
  have e1 : K * x * Real.exp (-c * Real.sqrt L) ≤
      K * x * Real.exp (-c * Real.sqrt (Real.log (x - Y))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hs : Real.sqrt (Real.log (x - Y)) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (Real.log_le_log hmY0 hmx)
    nlinarith
  have e2 : K * (x - Y) * Real.exp (-c * Real.sqrt (Real.log (x - Y))) ≤
      K * x * Real.exp (-c * Real.sqrt (Real.log (x - Y))) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith
  have e3 : 2 * Real.sqrt (x - Y) * Real.log (x - Y) ≤ 2 * Real.sqrt x * L := by
    have hs : Real.sqrt (x - Y) ≤ Real.sqrt x := Real.sqrt_le_sqrt hmx
    have hl : Real.log (x - Y) ≤ L := Real.log_le_log hmY0 hmx
    have hl0 : 0 ≤ Real.log (x - Y) := le_trans (by linarith) hlogY
    have h1 : 2 * Real.sqrt (x - Y) * Real.log (x - Y) ≤ 2 * Real.sqrt x * Real.log (x - Y) := by
      apply mul_le_mul_of_nonneg_right _ hl0
      linarith
    have h2 : 2 * Real.sqrt x * Real.log (x - Y) ≤ 2 * Real.sqrt x * L := by
      apply mul_le_mul_of_nonneg_left hl
      positivity
    linarith
  rw [hstep]
  calc ‖((∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k.Prime),
        (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * (x : ℂ)) -
      ((∑ k ∈ (Finset.Ioc 0 ⌊x - Y⌋₊).filter (fun k => k.Prime),
        (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * ((x - Y : ℝ) : ℂ))‖
      ≤ ‖(∑ k ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k.Prime),
          (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * (x : ℂ)‖ +
        ‖(∑ k ∈ (Finset.Ioc 0 ⌊x - Y⌋₊).filter (fun k => k.Prime),
          (Real.log k : ℂ) * χ (k : ZMod q)) - Thm2.delta χ * ((x - Y : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (K * x * Real.exp (-c * Real.sqrt L) + 2 * Real.sqrt x * L) +
        (K * (x - Y) * Real.exp (-c * Real.sqrt (Real.log (x - Y))) +
          2 * Real.sqrt (x - Y) * Real.log (x - Y)) := add_le_add b1 b2
    _ ≤ 2 * K * x * Real.exp (-c * Real.sqrt (Real.log (x - Y))) +
        4 * Real.sqrt x * L := by linarith [e1, e2, e3]

/-! ### The decay lemmas for the three error terms

Each of the three errors of the assembly below is either `exp (-c sqrt (log x))` or a power
of `sqrt x` or `exp (-3 log^(1/3) x)`, and each beats `log x ^ (-A) / y1`. -/

/-- For large `x` the logarithm of the left end of `I1` is at least `log x / 2`. -/
private theorem t131_log_window_lower {x : ℝ} (hx0 : 0 < x) (hL4 : 4 ≤ Real.log x)
    (hleft : 3 / 4 * x ≤ x - referenceWidth x) :
    Real.log x / 2 ≤ Real.log (x - referenceWidth x) := by
  have h1 : Real.log (x / 2) ≤ Real.log (x - referenceWidth x) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (x / 2) = Real.log x - Real.log 2 := by
    rw [Real.log_div hx0.ne' (by norm_num)]
  have h3 : Real.log 2 ≤ Real.log x / 2 := by
    have h4 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  linarith

/-- The Siegel-Walfisz error of `t131_theta_window` beats `log x ^ (-A)` against the length
of `I1`. -/
private theorem t131_eventually_exp_decay (c : ℝ) (hc : 0 < c) (A : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      x * Real.exp (-c * Real.sqrt (Real.log (x - referenceWidth x))) ≤
        δ * referenceWidth x * Real.log x ^ (1 - A) := by
  have hdec := t131_eventually_log_rpow_mul_exp_neg (c / 4) (by positivity) (1 / 2) (by norm_num)
    (A - 1) δ hδ
  have hbig : ∀ᶠ x : ℝ in atTop, (12 / c) ^ 6 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hdec, hbig, t131_eventually_left_end_I1, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)] with x hdec hbig hleft hx4 hL4
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hY : referenceWidth x = x * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    unfold referenceWidth
    rw [hLdef]
  have hlogY : L / 2 ≤ Real.log (x - referenceWidth x) :=
    t131_log_window_lower hx0 hL4 hleft
  -- `sqrt L / 2 <= sqrt (log (x - y1))`
  have hs1 : Real.sqrt L / 2 ≤ Real.sqrt (Real.log (x - referenceWidth x)) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt hlogY)
    have h2 : Real.sqrt 2 ≤ 2 := by
      have h4 : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
    have h2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (by norm_num) h2
    calc Real.sqrt L / 2 = Real.sqrt L * (1 / 2) := by ring
      _ ≤ Real.sqrt L * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg L)
      _ = Real.sqrt L / Real.sqrt 2 := by ring
      _ = Real.sqrt (L / 2) := by
          rw [Real.sqrt_div hL0.le]
  have hstep1 : Real.exp (-c * Real.sqrt (Real.log (x - referenceWidth x))) ≤
      Real.exp (-(c / 2) * Real.sqrt L) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sqrt_nonneg L, hs1]
  have hstep2 : Real.exp (-(c / 2) * Real.sqrt L) =
      Real.exp (-(c / 4) * Real.sqrt L) * Real.exp (-(c / 4) * Real.sqrt L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hL6 : 12 / c ≤ L ^ (1 / 6 : ℝ) := by
    have hb0 : (0 : ℝ) ≤ 12 / c := by positivity
    have hbig' : (12 / c) ^ (6 : ℝ) ≤ L := by simpa using hbig
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hb0 6) hbig'
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rwa [← Real.rpow_mul hb0, show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at h
  have h3le : 3 ≤ (c / 4) * L ^ (1 / 6 : ℝ) := by
    have hc4 : 0 < c / 4 := by linarith
    have hce : (c / 4) * (12 / c) = 3 := by
      field_simp
      ring
    calc (3 : ℝ) = (c / 4) * (12 / c) := hce.symm
      _ ≤ (c / 4) * L ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hL6 hc4.le
  have h3' : 3 * L ^ (1 / 3 : ℝ) ≤ (c / 4) * Real.sqrt L := by
    have hpos : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    calc 3 * L ^ (1 / 3 : ℝ) ≤ ((c / 4) * L ^ (1 / 6 : ℝ)) * L ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h3le hpos.le
      _ = (c / 4) * (L ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ)) := by ring
      _ = (c / 4) * L ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hL0]
          norm_num
      _ = (c / 4) * Real.sqrt L := by rw [Real.sqrt_eq_rpow]
  have hstep3 : Real.exp (-(c / 4) * Real.sqrt L) ≤ Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hstep4 : Real.exp (-(c / 4) * Real.sqrt L) ≤ δ * L ^ (1 - A) := by
    have hq : 0 < L ^ (A - 1) := Real.rpow_pos_of_pos hL0 _
    have h8 : Real.exp (-(c / 4) * Real.sqrt L) * L ^ (A - 1) ≤ δ := by
      calc Real.exp (-(c / 4) * Real.sqrt L) * L ^ (A - 1) =
          L ^ (A - 1) * Real.exp (-(c / 4) * Real.sqrt L) := by ring
        _ = L ^ (A - 1) * Real.exp (-(c / 4) * L ^ (1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
        _ ≤ δ := hdec
    rw [show (1 : ℝ) - A = -(A - 1) by ring, Real.rpow_neg (le_of_lt hL0),
      ← div_eq_mul_inv, le_div_iff₀ hq]
    linarith
  calc x * Real.exp (-c * Real.sqrt (Real.log (x - referenceWidth x)))
      ≤ x * Real.exp (-(c / 2) * Real.sqrt L) := by
        apply mul_le_mul_of_nonneg_left hstep1 hx0.le
    _ = x * (Real.exp (-(c / 4) * Real.sqrt L) * Real.exp (-(c / 4) * Real.sqrt L)) := by
        rw [hstep2]
    _ ≤ x * (Real.exp (-3 * L ^ (1 / 3 : ℝ)) * (δ * L ^ (1 - A))) := by
        apply mul_le_mul_of_nonneg_left _ hx0.le
        have h1 := mul_le_mul hstep4 hstep3 (Real.exp_pos _).le
          (mul_nonneg hδ.le (Real.rpow_nonneg hL0.le _))
        calc Real.exp (-(c / 4) * Real.sqrt L) * Real.exp (-(c / 4) * Real.sqrt L)
            ≤ (δ * L ^ (1 - A)) * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := h1
          _ = Real.exp (-3 * L ^ (1 / 3 : ℝ)) * (δ * L ^ (1 - A)) := by ring
    _ = δ * referenceWidth x * L ^ (1 - A) := by
        rw [hY]
        ring

/-- The prime-power / `sqrt x log x` error beats `log x ^ (-A)` against the length of `I1`. -/
private theorem t131_eventually_sqrt_decay (A : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      Real.sqrt x * Real.log x ≤ δ * referenceWidth x * Real.log x ^ (1 - A) := by
  have hdec := t131_eventually_log_rpow_mul_exp_neg (1 / 4) (by norm_num) 1 (by norm_num) A δ hδ
  have hbig : ∀ᶠ x : ℝ in atTop, (1728 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hdec, hbig, eventually_ge_atTop (4 : ℝ)] with x hdec hbig hx4
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hY : referenceWidth x = x * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    unfold referenceWidth
    rw [hLdef]
  have hxs : Real.exp (L / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    congr 1
    rw [hLdef]
    ring
  have hYexp : referenceWidth x = Real.exp L * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    rw [hY, ← Real.exp_log hx0]
  -- `3 L^(1/3) <= L/4` once `log x >= 1728`
  have hcube : 3 * L ^ (1 / 3 : ℝ) ≤ L / 4 := by
    have hL13 : (12 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1728) hbig
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h1728 : (1728 : ℝ) ^ (1 / 3 : ℝ) = 12 := by
        rw [show (1728 : ℝ) = 12 ^ 3 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h1728] at h
    have hL23 : (144 : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
      have h2 : L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hL0]
        norm_num
      nlinarith [hL13, h2, Real.rpow_pos_of_pos hL0 (1 / 3 : ℝ)]
    have hL1 : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h12 : 12 * L ^ (1 / 3 : ℝ) ≤ L := by
      calc 12 * L ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact le_trans (by norm_num : (12 : ℝ) ≤ 144) hL23
        _ = L := hL1
    linarith
  have hstep1 : Real.exp (-(L / 2)) ≤ Real.exp (-(L / 4)) * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hstep2 : Real.exp (-(L / 4)) * L ^ A ≤ δ := by
    calc Real.exp (-(L / 4)) * L ^ A = L ^ A * Real.exp (-(1 / 4) * L ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ ≤ δ := hdec
  have hstep3 : L ^ A * Real.exp (-(L / 2)) ≤ δ * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    calc L ^ A * Real.exp (-(L / 2))
        ≤ L ^ A * (Real.exp (-(L / 4)) * Real.exp (-3 * L ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg hL0.le _)
      _ = (Real.exp (-(L / 4)) * L ^ A) * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by ring
      _ ≤ δ * Real.exp (-3 * L ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le
  have hsplit : Real.sqrt x * Real.log x * L ^ (A - 1) = Real.sqrt x * L ^ A := by
    have hLA : L * L ^ (A - 1) = L ^ A := by
      have h1 : L * L ^ (A - 1) = L ^ (1 : ℝ) * L ^ (A - 1) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hL0]
      ring_nf
    rw [← hLA]
    ring
  have hkey : Real.sqrt x * Real.log x * L ^ (A - 1) ≤ δ * referenceWidth x := by
    rw [hsplit, hYexp, ← hxs]
    calc Real.exp (L / 2) * L ^ A = Real.exp L * (L ^ A * Real.exp (-(L / 2))) := by
          have he : Real.exp (L / 2) = Real.exp L * Real.exp (-(L / 2)) := by
            rw [← Real.exp_add]
            ring_nf
          rw [he]
          ring
      _ ≤ Real.exp L * (δ * Real.exp (-3 * L ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos _).le
      _ = δ * (Real.exp L * Real.exp (-3 * L ^ (1 / 3 : ℝ))) := by ring
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hL0 (A - 1))).mpr hkey
  refine hdiv.trans_eq ?_
  rw [show (1 : ℝ) - A = -(A - 1) by ring, Real.rpow_neg hL0.le, div_eq_mul_inv]

/-- The width of `I1` relative to its length and `log x` beats `log x ^ (-A)`. -/
private theorem t131_eventually_ratio_decay (A : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      referenceWidth x / ((x - referenceWidth x) * Real.log x) ≤ δ * Real.log x ^ (-A) := by
  have hdec := t131_eventually_log_rpow_mul_exp_neg 3 (by norm_num) (1 / 3) (by norm_num)
    (A - 1) (δ / 2) (by positivity)
  filter_upwards [hdec, t131_eventually_left_end_I1, eventually_ge_atTop (4 : ℝ)]
    with x hdec hleft hx4
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hY : referenceWidth x = x * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    unfold referenceWidth
    rw [hLdef]
  have hxm : x / 2 ≤ x - referenceWidth x := by linarith
  have hYpos : 0 < referenceWidth x := by
    rw [hY]
    positivity
  -- the master decay
  have hmain : 2 * Real.exp (-3 * L ^ (1 / 3 : ℝ)) ≤ δ * L ^ (1 - A) := by
    rw [show (1 : ℝ) - A = -(A - 1) by ring, Real.rpow_neg (le_of_lt hL0),
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    calc 2 * Real.exp (-3 * L ^ (1 / 3 : ℝ)) * L ^ (A - 1)
        = 2 * (Real.exp (-3 * L ^ (1 / 3 : ℝ)) * L ^ (A - 1)) := by ring
      _ ≤ 2 * (δ / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc Real.exp (-3 * L ^ (1 / 3 : ℝ)) * L ^ (A - 1)
              = L ^ (A - 1) * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by ring
            _ ≤ δ / 2 := hdec
      _ = δ := by ring
  have hratio : referenceWidth x / (x - referenceWidth x) ≤ 2 * Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    rw [div_le_iff₀ (by linarith)]
    rw [hY]
    have : x * Real.exp (-3 * L ^ (1 / 3 : ℝ)) ≤
        2 * Real.exp (-3 * L ^ (1 / 3 : ℝ)) * (x - referenceWidth x) := by
      have h2 := hxm
      nlinarith [Real.exp_pos (-3 * L ^ (1 / 3 : ℝ)), hxm, hYpos, hx0]
    exact this
  calc referenceWidth x / ((x - referenceWidth x) * Real.log x)
      = referenceWidth x / (x - referenceWidth x) / L := by
        rw [hLdef]
        field_simp
    _ ≤ 2 * Real.exp (-3 * L ^ (1 / 3 : ℝ)) / L :=
        div_le_div_of_nonneg_right hratio hL0.le
    _ ≤ δ * L ^ (1 - A) / L := div_le_div_of_nonneg_right hmain hL0.le
    _ = δ * L ^ (-A) := by
        rw [show (1 : ℝ) - A = -A + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
        field_simp

/-- The `log`-weighted prime sum over `I1` with the trivial character is the real prime-log
count of `I1`, and it is the width of `I1` up to the Siegel-Walfisz error. -/
private theorem t131_prime_log_count_window (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ x : ℝ, 0 < x → 4 ≤ x → 2 * referenceWidth x ≤ x → 4 ≤ Real.log x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, if k.Prime then Real.log k else 0) -
          referenceWidth x| ≤
        2 * K * x * Real.exp (-c * Real.sqrt (Real.log (x - referenceWidth x))) +
          4 * Real.sqrt x * Real.log x := by
  obtain ⟨c, K, hc, hK, h⟩ := t131_theta_window A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro x hx0 hx4 hxY hL
  have h1 := h x hx0 hx4 hxY hL 1 (1 : DirichletCharacter ℂ 1) (by
    simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Real.log x) hA.le)
  -- the trivial character is one everywhere
  have hχ1 : ∀ k : ℕ, (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    intro k
    rw [show (k : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact MulChar.map_one _
  have hδ : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by
    unfold Thm2.delta
    simp
  rw [hδ, one_mul] at h1
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (if k.Prime then (Real.log k : ℂ) * (1 : DirichletCharacter ℂ 1) (k : ZMod 1) else 0) =
      ((if k.Prime then Real.log k else 0 : ℝ) : ℂ) := by
    intro k hk
    by_cases hkp : k.Prime
    · rw [if_pos hkp, if_pos hkp, hχ1 k, mul_one]
    · rw [if_neg hkp, if_neg hkp]
      simp
  have hsimp := Finset.sum_congr rfl hterm
  have hcast : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      ((if k.Prime then Real.log k else 0 : ℝ) : ℂ)) =
      ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        if k.Prime then Real.log k else 0 : ℝ) : ℂ) :=
    (Complex.ofReal_sum (Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊)
      (fun k : ℕ => if k.Prime then Real.log k else 0)).symm
  rw [hsimp, hcast, ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact h1

/-- LEAF, ROUTE STEP AGY task131: P0069 pages 41 and 42, the discarded regions of the
seven step Buchstab upper construction, Lemma 17 c, Lemma 28 and the page 42 density
count, with display 4.1 of page 24 for the tapered kept family by Theorem 4 and Lemmas 10,
12 to 17. Class HARD. It gives a nonnegative excess `D` with a linear divisor bound, I1
density `v` below 0.0001, and 4.1 for the taper times the sifted family of
`primeWeight + D`. Same statement as Route1127MajorantSplit.leaf_upper_discarded_excess. -/
theorem t131_leaf_upper_discarded_excess (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (v : ℝ) (D : ℝ → ℕ → ℝ),
      0 ≤ v ∧ v < 0.0001 ∧
      (∀ x k, 0 ≤ D x k) ∧
      (∃ C : ℝ, ∀ x k, |D x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      ReferenceDensity v (section4SiftedFamily D) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k + D x k) x k) := by
  sorry

/-- The I1 density of the primes themselves, from the per-character Siegel-Walfisz estimate of
`t131_theta_window`: the `log`-weight on `I1` is `log x` up to a relative error `y1 / x`, so
the `log`-weighted prime sum already counts the primes, and the three errors (Siegel-Walfisz,
the prime-power loss `sqrt x log x`, and the prime count of the interval) all carry the factor
`exp (-3 log^(1/3) x)` of the width of `I1`. -/
theorem t131_prime_density_I1 : ReferenceDensity 1 (fun _ k => primeWeight k) := by
  intro A hA
  obtain ⟨c, K, hc, hK, hθ⟩ := t131_theta_window A hA
  have hExp := t131_eventually_exp_decay c hc A (1 / (12 * (K + 1))) (by positivity)
  have hSqrt := t131_eventually_sqrt_decay A (1 / 100) (by norm_num)
  have hRatio := t131_eventually_ratio_decay A (1 / 6) (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.log x ^ A →
      ‖referenceAverage (fun _ k => primeWeight k) x χ -
        Thm2.delta χ * ((1 : ℝ) : ℂ) / (Real.log x : ℂ)‖ ≤ 1 * Real.log x ^ (-A) := by
    filter_upwards [hExp, hSqrt, hRatio, t131_eventually_left_end_I1,
      eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (100 : ℝ)]
      with x hExp hSqrt hRatio hleft hx4 hL4
    intro q hqN χ hq
    haveI : NeZero q := hqN
    set Y := referenceWidth x with hYdef
    set L := Real.log x with hLdef
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
    have hYpos : 0 < Y := by rw [hYdef]; unfold referenceWidth; positivity
    have hY1 : 1 ≤ Y := by
      rw [hYdef]
      unfold referenceWidth
      have hL13 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 6 := by
        have h1 : (Real.log x) ^ (2 / 3 : ℝ) ≥ 6 := by
          have h2 : ((100 : ℝ)) ^ (2 / 3 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
          have h3 : ((100 : ℝ)) ^ (2 / 3 : ℝ) ≥ 6 := by
            have h4 : ((100 : ℝ)) ^ (2 / 3 : ℝ) * ((100:ℝ)) ^ (1 / 3 : ℝ) = 100 := by
              rw [← Real.rpow_add (by norm_num : (0:ℝ) < 100)]
              norm_num
            have h5 : ((100 : ℝ)) ^ (1 / 3 : ℝ) ≤ 5 := by
              have h6 : ((125 : ℝ)) ^ (1 / 3 : ℝ) = 5 := by
                rw [show (125 : ℝ) = 5 ^ 3 by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]
                norm_num
              rw [← h6]
              exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 100) (1/3:ℝ), h4, h5]
          linarith
        have h2 : Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) = Real.log x := by
          rw [← Real.rpow_add (by linarith)]
          norm_num
        nlinarith [h1, h2, Real.rpow_pos_of_pos hL0 (1 / 3 : ℝ), Real.rpow_pos_of_pos hL0 (2 / 3 : ℝ), hL0]
      calc x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
          = Real.exp (Real.log x) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
            rw [Real.exp_log hx0]
        _ = Real.exp (Real.log x - 3 * Real.log x ^ (1 / 3 : ℝ)) := by
            rw [← Real.exp_add]
            ring_nf
        _ ≥ Real.exp (Real.log x / 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hL13]
        _ ≥ 1 := Real.one_le_exp (by linarith)
    have hxm : x / 2 ≤ x - Y := by linarith
    have hxYpos : 0 < x - Y := by linarith
    have hY2x : 2 * Y ≤ x := by linarith
    set W := Finset.Ioc ⌊x - Y⌋₊ ⌊x⌋₊ with hWdef
    set S1 := ∑ k ∈ W, (if k.Prime then (Real.log k : ℂ) * χ (k : ZMod q) else 0) with hS1
    set T2 := ∑ k ∈ W, (if k.Prime then ((1 : ℂ) - (Real.log k : ℂ) / (L : ℂ)) * χ (k : ZMod q)
      else 0) with hT2
    set S0 := ∑ k ∈ W, (primeWeight k : ℂ) * χ (k : ZMod q) with hS0
    have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have hYne : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
    -- 1. the Siegel-Walfisz input
    have hb1 : ‖S1 - Thm2.delta χ * (Y : ℂ)‖ ≤
        2 * K * x * Real.exp (-c * Real.sqrt (Real.log (x - Y))) + 4 * Real.sqrt x * L := by
      have hL4' : 4 ≤ Real.log x := by
        rw [← hLdef]
        linarith
      simpa [hS1, hWdef, hYdef, hLdef] using hθ x hx0 hx4 hY2x hL4' q χ hq
    -- 2. the prime weight splits into the log weight and the correction
    have hS0eq : S0 = (L : ℂ)⁻¹ * S1 + T2 := by
      rw [hS0, hS1, hT2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkp : k.Prime
      · have hpw : (primeWeight k : ℂ) = 1 := by
          have h1 : primeWeight k = 1 := by unfold primeWeight; simp [hkp]
          rw [h1]; norm_num
        rw [hpw, if_pos hkp, if_pos hkp]
        field_simp
        ring
      · have hpw : (primeWeight k : ℂ) = 0 := by
          have h1 : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
          rw [h1]; norm_num
        rw [hpw, if_neg hkp, if_neg hkp]
        simp
    -- 3. the reference average is `S0 / y1`
    have hrav : referenceAverage (fun _ k => primeWeight k) x χ = S0 / (Y : ℂ) := by
      simp only [referenceAverage, hS0, hWdef, hYdef]
    -- 4. the correction term
    have hT2term : ∀ k ∈ W,
        ‖(if k.Prime then ((1 : ℂ) - (Real.log k : ℂ) / (L : ℂ)) * χ (k : ZMod q) else 0)‖ ≤
          Y / ((x - Y) * L) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      by_cases hkp : k.Prime
      · rw [if_pos hkp, norm_mul]
        have hk1 : x - Y < (k : ℝ) := Nat.lt_of_floor_lt hk.1
        have hk0 : (0 : ℝ) < k := by
          have h := hkp.two_le
          have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
          linarith
        have hkx : (k : ℝ) ≤ x := by
          have h := hk.2
          have h2 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
          linarith [Nat.floor_le (show (0 : ℝ) ≤ x by linarith)]
        have hlogk : Real.log (k : ℝ) ≤ L := by
          rw [hLdef]
          exact Real.log_le_log hk0 hkx
        have hreal : ((1 : ℂ) - (Real.log k : ℂ) / (L : ℂ)) =
            (((L - Real.log (k : ℝ)) / L : ℝ) : ℂ) := by
          have h1 : ((1 : ℂ) - (Real.log (k : ℝ) : ℂ) / (L : ℂ)) =
              ((1 - Real.log (k : ℝ) / L : ℝ) : ℂ) := by
            push_cast
            ring
          rw [h1]
          congr 1
          field_simp
        have hval : (L - Real.log (k : ℝ)) / L ≤ Y / ((x - Y) * L) := by
          have h2 : L - Real.log (k : ℝ) ≤ Y / (x - Y) := by
            have hsplit : L - Real.log (k : ℝ) = Real.log (x / (k : ℝ)) := by
              rw [Real.log_div hx0.ne' (ne_of_gt hk0), hLdef]
            rw [hsplit]
            have hstep1 : Real.log (x / (k : ℝ)) ≤ x / (k : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            have hstep2 : x / (k : ℝ) - 1 = (x - (k : ℝ)) / (k : ℝ) := by
              field_simp
            have hstep3 : (x - (k : ℝ)) / (k : ℝ) ≤ Y / (x - Y) := by
              rw [div_le_div_iff₀ hk0 (by linarith)]
              nlinarith [hk1, hkx, hk0, hYpos]
            linarith [hstep1, hstep2]
          calc (L - Real.log (k : ℝ)) / L ≤ (Y / (x - Y)) / L :=
                div_le_div_of_nonneg_right h2 hL0.le
            _ = Y / ((x - Y) * L) := by
                field_simp
        rw [hreal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by apply div_nonneg; linarith; linarith)]
        calc ((L - Real.log (k : ℝ)) / L) * ‖χ (k : ZMod q)‖
            ≤ ((L - Real.log (k : ℝ)) / L) * 1 :=
              mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
                (by apply div_nonneg; linarith; linarith)
          _ = (L - Real.log (k : ℝ)) / L := mul_one _
          _ ≤ Y / ((x - Y) * L) := hval
      · rw [if_neg hkp]
        simp only [norm_zero]
        positivity

    have hcard : ((W.card : ℕ) : ℝ) ≤ Y + 1 := by
      have h2 : W.card = ⌊x⌋₊ - ⌊x - Y⌋₊ := by
        rw [hWdef]
        exact Nat.card_Ioc _ _
      have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h4 : x - Y < (⌊x - Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h5 : (W.card : ℝ) = (⌊x⌋₊ : ℝ) - (⌊x - Y⌋₊ : ℝ) := by
        rw [h2, Nat.cast_sub (Nat.floor_mono (by linarith))]
      rw [h5]
      linarith
    have hT2bound : ‖T2‖ ≤ (Y + 1) * (Y / ((x - Y) * L)) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ k ∈ W, ‖(if k.Prime then ((1 : ℂ) - (Real.log k : ℂ) / (L : ℂ)) *
          χ (k : ZMod q) else 0)‖ ≤ ∑ _k ∈ W, Y / ((x - Y) * L) :=
        Finset.sum_le_sum hT2term
      have h2 : (∑ _k ∈ W, Y / ((x - Y) * L)) = (W.card : ℝ) * (Y / ((x - Y) * L)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h3 : ((W.card : ℕ) : ℝ) * (Y / ((x - Y) * L)) ≤ (Y + 1) * (Y / ((x - Y) * L)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      calc ∑ k ∈ W, ‖(if k.Prime then ((1 : ℂ) - (Real.log k : ℂ) / (L : ℂ)) *
            χ (k : ZMod q) else 0)‖
          ≤ ∑ _k ∈ W, Y / ((x - Y) * L) := h1
        _ = (W.card : ℝ) * (Y / ((x - Y) * L)) := h2
        _ ≤ (Y + 1) * (Y / ((x - Y) * L)) := h3
    -- 5. the three pieces, each below a fraction of `log x ^ (-A)`
    set E := Real.exp (-c * Real.sqrt (Real.log (x - Y))) with hE
    have hP1 : 2 * K * x * E / (Y * L) ≤ 2 * K * (1 / (12 * (K + 1))) * L ^ (-A) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 * K * (1 / (12 * (K + 1))) * L ^ (-A) * (Y * L) =
          2 * K * (1 / (12 * (K + 1))) * Y * L ^ (1 - A) := by
        rw [show (1 : ℝ) - A = -A + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
        ring
      rw [h2]
      have hstep := mul_le_mul_of_nonneg_left hExp (by positivity : (0 : ℝ) ≤ 2 * K)
      calc 2 * K * x * E = 2 * K * (x * E) := by ring
        _ ≤ 2 * K * (1 / (12 * (K + 1)) * Y * L ^ (1 - A)) := hstep
        _ = 2 * K * (1 / (12 * (K + 1))) * Y * L ^ (1 - A) := by ring
    have hP2 : 4 * Real.sqrt x * L / (Y * L) ≤ 4 * (1 / 100) * L ^ (-A) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 4 * (1 / 100) * L ^ (-A) * (Y * L) = 4 * (1 / 100) * Y * L ^ (1 - A) := by
        rw [show (1 : ℝ) - A = -A + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
        ring
      rw [h2]
      have hstep := mul_le_mul_of_nonneg_left hSqrt (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * Real.sqrt x * L = 4 * (Real.sqrt x * L) := by ring
        _ ≤ 4 * (1 / 100 * Y * L ^ (1 - A)) := hstep
        _ = 4 * (1 / 100) * Y * L ^ (1 - A) := by ring
    have hP3 : (Y + 1) / ((x - Y) * L) ≤ 2 * (1 / 6) * L ^ (-A) := by
      have h1 : (Y + 1) / ((x - Y) * L) ≤ 2 * (Y / ((x - Y) * L)) := by
        have h1a : (Y + 1) / ((x - Y) * L) = Y / ((x - Y) * L) + 1 / ((x - Y) * L) := by
          rw [add_div]
        have h1b : 1 / ((x - Y) * L) ≤ Y / ((x - Y) * L) :=
          div_le_div_of_nonneg_right hY1 (by positivity)
        rw [h1a]
        linarith
      have h2 : 2 * (Y / ((x - Y) * L)) ≤ 2 * ((1 / 6) * L ^ (-A)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [hYdef, hLdef] using hRatio
      linarith
    -- 6. assemble
    have hkey : S0 / (Y : ℂ) - Thm2.delta χ * ((1 : ℝ) : ℂ) / (L : ℂ) =
        (S1 - Thm2.delta χ * (Y : ℂ)) / ((Y : ℂ) * (L : ℂ)) + T2 / (Y : ℂ) := by
      rw [hS0eq]
      field_simp
      push_cast
      ring
    have hsplit : ‖S0 / (Y : ℂ) - Thm2.delta χ * ((1 : ℝ) : ℂ) / (L : ℂ)‖ ≤
        (2 * K * x * E + 4 * Real.sqrt x * L) / (Y * L) + (Y + 1) * (Y / ((x - Y) * L)) / Y := by
      rw [hkey]
      refine (norm_add_le _ _).trans ?_
      have e1 : ‖(S1 - Thm2.delta χ * (Y : ℂ)) / ((Y : ℂ) * (L : ℂ))‖ =
          ‖S1 - Thm2.delta χ * (Y : ℂ)‖ / (Y * L) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hYpos, abs_of_pos hL0]
      have e2 : ‖T2 / (Y : ℂ)‖ = ‖T2‖ / Y := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
      rw [e1, e2]
      exact add_le_add (div_le_div_of_nonneg_right hb1 (by positivity))
        (div_le_div_of_nonneg_right hT2bound hYpos.le)
    rw [hrav]
    refine hsplit.trans ?_
    have hfin : (2 * K * x * E + 4 * Real.sqrt x * L) / (Y * L) + (Y + 1) * (Y / ((x - Y) * L)) / Y
        ≤ 2 * K * (1 / (12 * (K + 1))) * L ^ (-A) + 4 * (1 / 100) * L ^ (-A)
          + 2 * (1 / 6) * L ^ (-A) := by
      have h1 : (2 * K * x * E + 4 * Real.sqrt x * L) / (Y * L) =
          (2 * K * x * E) / (Y * L) + (4 * Real.sqrt x * L) / (Y * L) := by ring
      have h2 : (Y + 1) * (Y / ((x - Y) * L)) / Y = (Y + 1) / ((x - Y) * L) := by
        field_simp
      rw [h1, h2]
      linarith [hP1, hP2, hP3]
    refine hfin.trans ?_
    have hK0 : (0 : ℝ) < K + 1 := by linarith
    have hLpos : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
    have hcoef : 2 * K * (1 / (12 * (K + 1))) + 4 * (1 / 100) + 2 * (1 / 6) ≤ 1 := by
      rw [show 2 * K * (1 / (12 * (K + 1))) = K / (6 * (K + 1)) by field_simp; ring]
      rw [show (4 : ℝ) * (1 / 100) = 1 / 25 by norm_num]
      rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num]
      have h1 : K / (6 * (K + 1)) < 1 / 6 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    calc 2 * K * (1 / (12 * (K + 1))) * L ^ (-A) + 4 * (1 / 100) * L ^ (-A)
          + 2 * (1 / 6) * L ^ (-A)
        = (2 * K * (1 / (12 * (K + 1))) + 4 * (1 / 100) + 2 * (1 / 6)) * L ^ (-A) := by ring
      _ ≤ 1 * L ^ (-A) := by
          apply mul_le_mul_of_nonneg_right hcoef hLpos.le
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  exact ⟨1, X, fun x hx q hq hqA χ => by
    haveI : NeZero q := ⟨by omega⟩
    exact hX x hx q χ hqA⟩

/-- LEAF, ROUTE STEP AGY task131: P0069 pages 24 to 27, the I1 density of the primes, the
Siegel Walfisz theorem on the reference interval I1 of length x exp(-3 log^(1/3) x), with
the principal character counted by delta. Class MEDIUM, a cited classical input. Same
statement as Route1127MajorantSplit.leaf_prime_reference_density. -/
theorem t131_leaf_prime_reference_density :
    ReferenceDensity 1 (section4SiftedFamily (fun _ k => primeWeight k)) :=
  t131_referenceDensity_of_eventually_eq t131_sifted_prime_eq_on_I1 t131_prime_density_I1

end LeanLab.BHP1997.Decomp312bFeed1122
