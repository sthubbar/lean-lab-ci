/-
P0069, Baker Harman Pintz 1997, page 42 with pages 24 to 27. ROUTE BURST S3 burst-20261208,
KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeSifted1208.leaf_sixPrime_density_unsifted`, on branch
claude/BHP1997-S3-01-sifted, by the character. The declaration `sixPrime_density_of_char_leaves`
has its exact statement and is proved from two new LEAF pieces with no other gap:
- for a non principal character the I1 average of the six prime count saves every power of
  log x, by the Siegel Walfisz theorem for p6 in I1 divided by p1 to p5, HARD;
- for the principal character the I1 average is v over log x up to every power of log x, with
  v at most the page 42 integral, by the prime number theorem for p6 and Riemann sums over
  the polytope D, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.T131C5PolytopeDensity866
import LeanLab.BHP1997.T131SixPrimeWindows866
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

namespace LeanLab.BHP1997.T131SixPrimeChar1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators ENNReal
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))



/-! ### Transplanted helpers for `leaf_sixPrime_nonprincipal`

The proof of the nonprincipal leaf exists in the tree, but in modules that import this file
(`Decomp312bFeed1122T131Leaves`, `SPLIT_Decomp312bFeed1122UpperSupply_leaf_upper_sifted_tapered`,
`Decomp312bFeed1122UpperSupply`), so it cannot be imported here. The helper lemmas below are
copied verbatim from those modules, as `private` theorems just above their only use; the only
edits are names, the removal of the `Decomp312bFeed1122.` qualifier, and the inline
replacement of `Decomp529a.upper_five_geometry` by `t131_region42_one_sub_sum`, since
`Decomp529a` is not imported here. -/

/-- For large `x` the left end of I1 is at least 3x/4. PROVED (verbatim from
`SPLIT_leaf_upper_sifted_tapered.eventually_left_end_I1`). -/
private theorem t131_eventually_left_end_I1 :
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


/-! ### Per-character Siegel-Walfisz

`LeanLab.PNTPort.PsiChi.siegelWalfisz` proves the residue-class form, and its two internal
steps `hprin` and `hnp` are per-character. Transcribing them gives the character-twisted
form used below, uniformly in the character of modulus at most `log y ^ A`. -/

/-- Per-character Siegel-Walfisz: the character-twisted von Mangoldt sum is `delta` times
`y`, up to `exp (-c sqrt (log y))`, for every `y >= 2` and every character of modulus at
most `log y ^ A`. -/
private theorem t131_psiChi_delta_bound (A : ℝ) (hA : 0 < A) :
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
private theorem t131_psiChi_split (y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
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
private theorem t131_not_prime_part_le (y : ℝ) (hy : 1 ≤ y) (q : ℕ) [NeZero q]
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
private theorem t131_thetaChi_delta_bound (A : ℝ) (hA : 0 < A) :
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
private theorem t131_rpow_inv_nat_ge {n : ℕ} (hn : 0 < n) {k L : ℝ} (hk : 0 ≤ k) (hL : k ^ n ≤ L) :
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
private theorem t131_eventually_log_rpow_mul_exp_neg (lam : ℝ) (hlam : 0 < lam) (p : ℝ) (hp : 0 < p)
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
private theorem t131_Ioc_eq_insert_Ioo {m n : ℕ} (h : m < n) :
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
private theorem t131_abel_identity (b : ℕ → ℂ) (w : ℕ → ℝ) :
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
private theorem t131_sum_Ioo_sub_eq (w : ℕ → ℝ) :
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
private theorem t131_abel_bound {b : ℕ → ℂ} {w : ℕ → ℝ} {m n : ℕ} {M : ℝ}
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

/-- A `Region42` point has `1 - sum` at least `0.1`: the ordering chain gives
`sum <= 5 a4` and `a4 <= 1 - sum` gives `sum <= 5/6`. This replaces the fourth component of
`Decomp529a.upper_five_geometry` at the one use site in the transplant. -/
private theorem t131_region42_one_sub_sum {a : Fin 5 → ℝ} (h : a ∈ Region42) :
    0.1 ≤ 1 - ∑ i, a i := by
  obtain ⟨h01, h12, h23, h34, h45, h5, h3, h3'⟩ := h
  have hle : ∀ i, a i ≤ a 4 := by
    intro i
    fin_cases i
    · exact h01.trans (h12.trans (h23.trans h34))
    · exact h12.trans (h23.trans h34)
    · exact h23.trans h34
    · exact h34
    · exact le_rfl
  have hS : (∑ i, a i) ≤ 5 * a 4 := by
    calc (∑ i, a i) ≤ ∑ _i : Fin 5, a 4 := Finset.sum_le_sum (fun i _ => hle i)
      _ = 5 * a 4 := by simp
  nlinarith only [hS, h45]


/-- PROVED, transplanted verbatim from
`SPLIT_Decomp312bFeed1122UpperSupply_leaf_upper_sifted_tapered.c5_sum_eq_prime_windows`:
P0069 pages 41 and 42, the discarded C5 character sum with five prime variables fixed first.
The last prime is restricted by the product window and by its ordering after the fifth prime. -/
private theorem t131_c5_sum_eq_prime_windows (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (L U q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ k ∈ Finset.Ioc L U, ((sixPrime D) x k : ℂ) * χ (k : ZMod q)) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
          (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime),
        χ ((∏ i, a i : ℕ) : ZMod q) *
          ∑ p ∈ (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1)) (U / ∏ i, a i)).filter Nat.Prime,
            χ (p : ZMod q) := by
  classical
  let S (k : ℕ) := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => ∏ i, n i = k ∧
      D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
      (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)
  let R := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
    (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime)
  let W (a : Fin 5 → ℕ) := (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1))
    (U / ∏ i, a i)).filter Nat.Prime
  change (∑ k ∈ Finset.Ioc L U, Complex.ofReal (∑ _n ∈ S k, (1 : ℝ)) * χ (k : ZMod q)) =
    ∑ a ∈ R, χ ((∏ i, a i : ℕ) : ZMod q) * ∑ p ∈ W a, χ (p : ZMod q)
  simp only [Complex.ofReal_sum, Complex.ofReal_one, Finset.sum_mul, one_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let f : (Σ _ : ℕ, Fin 6 → ℕ) → (Σ _ : Fin 5 → ℕ, ℕ) :=
    fun z => ⟨fun i => z.2 i.castSucc, z.2 (Fin.last 5)⟩
  let g : (Σ _ : Fin 5 → ℕ, ℕ) → (Σ _ : ℕ, Fin 6 → ℕ) :=
    fun z => ⟨(∏ i, z.1 i) * z.2, Fin.lastCases z.2 z.1⟩
  have hprod (n : Fin 6 → ℕ) : ∏ i, n i = (∏ i : Fin 5, n i.castSucc) * n (Fin.last 5) := by
    rw [Fin.prod_univ_castSucc]
  refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n⟩ hk
    obtain ⟨hLU, hn⟩ := Finset.mem_sigma.mp hk
    change k ∈ Finset.Ioc L U at hLU
    change n ∈ S k at hn
    obtain ⟨hndvd, hnk, hD, hp, horder⟩ := Finset.mem_filter.mp hn
    obtain ⟨hL, hU⟩ := Finset.mem_Ioc.mp hLU
    have haPos : 0 < ∏ i : Fin 5, n i.castSucc := Finset.prod_pos (fun i _ => (hp _).pos)
    have hkMul := hnk.symm.trans (hprod n)
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ⟨(hp _).pos, ?_⟩), hD, fun i => hp _⟩
      have hdvd := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hndvd i.castSucc)
      exact (Nat.le_of_dvd (by omega : 0 < k) hdvd).trans hU
    · change n (Fin.last 5) ∈ W (fun i => n i.castSucc)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨?_, ?_⟩, ?_⟩, hp _⟩
      · apply (Nat.div_lt_iff_lt_mul haPos).mpr
        rw [mul_comm, ← hkMul]
        exact hL
      · have hp5 := (hp (Fin.last 5)).pos
        change n 4 - 1 < n (Fin.last 5)
        change n 4 ≤ n (Fin.last 5) at horder
        omega
      · apply (Nat.le_div_iff_mul_le haPos).mpr
        rw [mul_comm, ← hkMul]
        exact hU
  · rintro ⟨a, p⟩ hp
    obtain ⟨ha, hpW⟩ := Finset.mem_sigma.mp hp
    change a ∈ R at ha
    change p ∈ W a at hpW
    obtain ⟨_, hD, haPrime⟩ := Finset.mem_filter.mp ha
    obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpW
    obtain ⟨hpLo, hpHi⟩ := Finset.mem_Ioc.mp hpRange
    obtain ⟨hpL, hpOrder⟩ := max_lt_iff.mp hpLo
    have haPos : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => (haPrime i).pos)
    have hL := (Nat.div_lt_iff_lt_mul haPos).mp hpL
    have hU := (Nat.le_div_iff_mul_le haPos).mp hpHi
    let n : Fin 6 → ℕ := Fin.lastCases p a
    have hn (i : Fin 6) : (n i).Prime := by
      refine Fin.lastCases (motive := fun j => (n j).Prime) ?_ (fun j => ?_) i
      · simpa only [n, Fin.lastCases_last] using hpPrime
      · simpa only [n, Fin.lastCases_castSucc] using haPrime j
    have hk : 0 < (∏ i, a i) * p := Nat.mul_pos haPos hpPrime.pos
    have hkEq : ∏ i, n i = (∏ i, a i) * p := by
      rw [hprod]
      simp only [n, Fin.lastCases_castSucc, Fin.lastCases_last]
    apply Finset.mem_sigma.mpr
    constructor
    · change (∏ i, a i) * p ∈ Finset.Ioc L U
      exact Finset.mem_Ioc.mpr ⟨by simpa [mul_comm] using hL, by simpa [mul_comm] using hU⟩
    · change n ∈ S ((∏ i, a i) * p)
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_, hk.ne'⟩), hkEq, ?_, hn, ?_⟩
      · rw [← hkEq]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      · simpa only [n, Fin.lastCases_castSucc] using hD
      · have hp0 := hpPrime.pos
        have h : a 4 ≤ p := by omega
        change n ((4 : Fin 5).castSucc) ≤ n (Fin.last 5)
        simpa only [n, Fin.lastCases_castSucc, Fin.lastCases_last] using h
  · rintro ⟨k, n⟩ hkn
    have hnk := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkn).2).2.1
    change (⟨(∏ i : Fin 5, n i.castSucc) * n (Fin.last 5),
      Fin.lastCases (n (Fin.last 5)) (fun i => n i.castSucc)⟩ : Σ _ : ℕ, Fin 6 → ℕ) = ⟨k, n⟩
    rw [← hprod, hnk]
    congr 1
    funext i
    refine Fin.lastCases (motive := fun j =>
      Fin.lastCases (n (Fin.last 5)) (fun l => n l.castSucc) j = n j) ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
  · rintro ⟨a, p⟩ hp
    change (⟨fun i : Fin 5 => Fin.lastCases p a i.castSucc,
      Fin.lastCases p a (Fin.last 5)⟩ : Σ _ : Fin 5 → ℕ, ℕ) = ⟨a, p⟩
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  · rintro ⟨k, n⟩ hkn
    have hnk := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkn).2).2.1
    change χ (k : ZMod q) = χ ((∏ i : Fin 5, n i.castSucc : ℕ) : ZMod q) * χ (n (Fin.last 5) : ZMod q)
    rw [← map_mul, ← Nat.cast_mul, ← hprod, hnk]


/-- PROVED, transplanted verbatim from
`SPLIT_Decomp312bFeed1122UpperSupply_leaf_upper_sifted_tapered.c5_reciprocal_product_sum_le`:
P0069 page 42, summing the inner prime error over the other five variables. -/
private theorem t131_c5_reciprocal_product_sum_le (U : ℕ) (R : Finset (Fin 5 → ℕ))
    (hR : R ⊆ Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 U)) :
    ∑ a ∈ R, (∏ i, (a i : ℝ))⁻¹ ≤ (1 + Real.log U) ^ (5 : ℕ) := by
  classical
  have hsum : (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ≤ 1 + Real.log U := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log U
  calc
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 U), (∏ i, (a i : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun a _ _ => by positivity)
    _ = (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ^ (5 : ℕ) := by
      simp only [← Finset.prod_inv_distrib]
      rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun _ : Fin 5 => fun d : ℕ => (d : ℝ)⁻¹)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun d _ => by positivity)) hsum 5


/-- PROVED, transplanted verbatim from
`Decomp312bFeed1122UpperSupply.c5_nonprincipal_prime_window`: P0069 pages 33 and 42, the
prime sum in the innermost variable after fixing the other five primes. The lower endpoint
may include an ordering cutoff. -/
private theorem t131_c5_nonprincipal_prime_window (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (q : ℝ) ≤ Real.log m ^ A →
        ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          (2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) +
            4 * Real.sqrt n * Real.log n) / Real.log (m + 1) := by
  obtain ⟨c, K, hc, hK, htheta⟩ := t131_thetaChi_delta_bound A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro m n hm hmn q hq0 χ hχ hq
  let b (p : ℕ) : ℂ := if p.Prime then (Real.log p : ℂ) * χ (p : ZMod q) else 0
  let E : ℝ := K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 2 * Real.sqrt n * Real.log n
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hpre (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc 0 k, b p‖ ≤ E := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < m) hmkR
    have hqk := hq.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)) hlog hA.le)
    have hδ : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
    have h := htheta (k : ℝ) hkR q χ hqk
    rw [hδ, zero_mul, sub_zero, Nat.floor_natCast, Finset.sum_filter] at h
    refine h.trans (add_le_add ?_ ?_)
    · have he : Real.exp (-c * Real.sqrt (Real.log k)) ≤
          Real.exp (-c * Real.sqrt (Real.log m)) := by
        apply Real.exp_le_exp.mpr
        have hs := Real.sqrt_le_sqrt hlog
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hs)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hknR hK.le) he (Real.exp_pos _).le (by positivity)
    · gcongr
  have hbound (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc m k, b p‖ ≤ 2 * E := by
    rw [show (∑ p ∈ Finset.Ioc m k, b p) =
        (∑ p ∈ Finset.Ioc 0 k, b p) - ∑ p ∈ Finset.Ioc 0 m, b p by
      rw [eq_sub_iff_add_eq, add_comm]
      exact Finset.sum_Ioc_consecutive b (Nat.zero_le m) hmk]
    calc _ ≤ ‖∑ p ∈ Finset.Ioc 0 k, b p‖ + ‖∑ p ∈ Finset.Ioc 0 m, b p‖ := norm_sub_le _ _
         _ ≤ E + E := add_le_add (hpre k hmk hkn) (hpre m le_rfl hmn)
         _ = 2 * E := by ring
  have hlogpos (k : ℕ) (hk : m < k) : 0 < Real.log k := by
    apply Real.log_pos
    exact_mod_cast show 1 < k by omega
  have habel := t131_abel_bound (b := b) (w := fun k => (Real.log k)⁻¹) hmn
    (by positivity : 0 ≤ 2 * E) hbound
    (fun k hk _ => inv_pos.mpr (hlogpos k hk)) (fun k hk _ => by
      apply inv_anti₀ (hlogpos k hk)
      exact Real.log_le_log (by exact_mod_cast show 0 < k by omega)
        (by exact_mod_cast Nat.le_succ k))
  have hsum : (∑ p ∈ Finset.Ioc m n, b p * ((Real.log p)⁻¹ : ℝ)) =
      ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · simp only [b, ite_eq_left hpr, Complex.ofReal_inv]
      have hlog : (Real.log p : ℂ) ≠ 0 := by
        exact_mod_cast (hlogpos p (Finset.mem_Ioc.mp hp).1).ne'
      rw [mul_comm (Real.log p : ℂ), mul_assoc, mul_inv_cancel₀ hlog, mul_one]
    · simp [b, hpr]
  rw [hsum] at habel
  push_cast at habel
  refine habel.trans_eq ?_
  simp only [E, div_eq_mul_inv]
  ring

/-- LEAF: P0069 page 42 with display 4.2 of page 24, the six prime count of one discarded C5
region against a non principal character. Class HARD. Writing k as m times p6 with m the
product of p1 to p5, the I1 average is a sum over m of chi of m times the chi twisted count
of primes p6 at least p5 in I1 divided by m, an interval of length at least x to the power
0.15 times exp of minus 3 log x to the 1/3; the Siegel Walfisz theorem bounds each count by
that length times exp of minus c root log x, which saves every power of log x. -/
theorem leaf_sixPrime_nonprincipal (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (sixPrime D) x χ‖ ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨c, K, hc, hK, hprime⟩ := t131_c5_nonprincipal_prime_window (2 * A) (by positivity)
  let C : ℝ := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hdec := t131_eventually_log_rpow_mul_exp_neg (c / 10)
    (by positivity) (1 / 2) (by norm_num) (A + 6) 1 one_pos
  have hfar : ∀ᶠ x : ℝ in atTop,
      (30 / c) ^ (6 : ℕ) ≤ Real.log x ∧ 400 ≤ Real.log x ∧ 4 ≤ x ∧ 4 ≤ x ^ (1 / 20 : ℝ) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((30 / c) ^ (6 : ℕ)),
      Real.tendsto_log_atTop.eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (4 : ℝ),
      (tendsto_rpow_atTop (by norm_num : 0 < (1 / 20 : ℝ))).eventually_ge_atTop 4] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hdec.and (hfar.and t131_eventually_left_end_I1))
  refine ⟨32 * C, X, fun x hx q hq hqx χ hχ => ?_⟩
  obtain ⟨hdecX, ⟨hlogbig, hlog400, hx4, hxPow⟩, hleft⟩ := hX x hx
  let ℓ := Real.log x
  let L := ⌊x - referenceWidth x⌋₊
  let U := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hℓ1 : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have hL : x / 2 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one (x - referenceWidth x)
    change x - referenceWidth x < (L : ℝ) + 1 at h
    linarith
  have hU : (U : ℝ) ≤ x := Nat.floor_le hx0.le
  let R := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 U).filter
    (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime)
  let f (a : Fin 5 → ℕ) : ℂ := χ ((∏ i, a i : ℕ) : ZMod q) *
    ∑ p ∈ (Finset.Ioc (max (L / ∏ i, a i) (a 4 - 1)) (U / ∏ i, a i)).filter Nat.Prime,
      χ (p : ZMod q)
  let E := Real.exp (-(c / 5) * Real.sqrt ℓ)
  have hE : 0 < E := Real.exp_pos _
  have hterm (a : Fin 5 → ℕ) (ha : a ∈ R) : ‖f a‖ ≤ C * x * ℓ * E * (∏ i, (a i : ℝ))⁻¹ := by
    obtain ⟨_, hD', haPrime⟩ := Finset.mem_filter.mp ha
    let P := ∏ i, a i
    let m := max (L / P) (a 4 - 1)
    let n := U / P
    have hP : 0 < P := Finset.prod_pos (fun i _ => (haPrime i).pos)
    have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
    have hPone : 1 ≤ (P : ℝ) := by exact_mod_cast hP
    have hPcast : (P : ℝ) = ∏ i, (a i : ℝ) := by simp only [P, Nat.cast_prod]
    have hprodLarge : (P : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
      have hg := (t131_region42_one_sub_sum (hD _ hD'))
      rw [← Finset.sum_div] at hg
      have hs : ∑ i, Real.log (a i : ℝ) ≤ (9 / 10 : ℝ) * ℓ := by
        have hdiv : (∑ i, Real.log (a i : ℝ)) / ℓ ≤ 9 / 10 := by linarith
        exact (div_le_iff₀ hℓ).mp hdiv
      have hlogP : Real.log (P : ℝ) = ∑ i, Real.log (a i : ℝ) := by
        rw [hPcast, Real.log_prod]
        intro i _
        exact_mod_cast (haPrime i).ne_zero
      rw [← Real.exp_log hPr, Real.rpow_def_of_pos hx0, hlogP]
      exact Real.exp_le_exp.mpr (by nlinarith only [hs])
    have hmBig : x ^ (1 / 20 : ℝ) ≤ (m : ℝ) := by
      have hm : L < (m + 1) * P := (Nat.div_lt_iff_lt_mul hP).mp
        (Nat.lt_succ_of_le (le_max_left _ _))
      have hmr : (L : ℝ) < ((m : ℝ) + 1) * P := by exact_mod_cast hm
      have hm' := (hL.trans_lt hmr).trans_le (mul_le_mul_of_nonneg_left hprodLarge (by positivity))
      have hPowPos : 0 < x ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hxEq : x ^ (9 / 10 : ℝ) * (x ^ (1 / 20 : ℝ)) ^ (2 : ℕ) = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        norm_num
      have hh : (x ^ (1 / 20 : ℝ)) ^ 2 / 2 < (m : ℝ) + 1 := by
        apply lt_of_mul_lt_mul_right _ hPowPos.le
        calc
          _ = x / 2 := by linear_combination hxEq / 2
          _ < _ := hm'
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hxPow)
        (show 0 ≤ x ^ (1 / 20 : ℝ) by positivity)]
    by_cases hmn : m ≤ n
    · have hm2 : 2 ≤ m := by exact_mod_cast (le_trans (by linarith : (2 : ℝ) ≤ x ^ (1 / 20 : ℝ)) hmBig)
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm2.trans hmn
      have hnXP : (n : ℝ) ≤ x / P := by
        apply (le_div_iff₀ hPr).mpr
        have hb : (n : ℝ) * P ≤ U := by exact_mod_cast Nat.div_mul_le_self U P
        exact hb.trans hU
      have hnX : (n : ℝ) ≤ x := hnXP.trans (div_le_self hx0.le hPone)
      have hlm : ℓ / 20 ≤ Real.log m := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hmBig
        rw [Real.log_rpow hx0] at h
        dsimp [ℓ]
        linarith
      have hqm : (q : ℝ) ≤ Real.log m ^ (2 * A) := by
        have hlog : ℓ ≤ (Real.log m) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith only [hlog400, hlm, hℓ, mul_nonneg (by linarith :
            0 ≤ Real.log m - ℓ / 20) (by linarith : 0 ≤ Real.log m + ℓ / 20),
            mul_nonneg (by linarith : 0 ≤ ℓ - 400) hℓ.le]
        rw [Real.rpow_mul (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m))]
        exact hqx.trans (Real.rpow_le_rpow hℓ.le hlog hA.le)
      have hSqrt : Real.sqrt ℓ / 5 ≤ Real.sqrt (Real.log m) := by
        have h := Real.sqrt_le_sqrt (show ℓ / 25 ≤ Real.log m by linarith)
        rwa [Real.sqrt_div hℓ.le, show Real.sqrt 25 = 5 by norm_num] at h
      have hExp : Real.exp (-c * Real.sqrt (Real.log m)) ≤ E := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hSqrt)]
      have hExpN : Real.exp (-c * Real.sqrt (Real.log n)) ≤ E := by
        refine (Real.exp_le_exp.mpr ?_).trans hExp
        have hnLog := Real.log_le_log (by positivity : (0 : ℝ) < m) (by exact_mod_cast hmn : (m : ℝ) ≤ n)
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (Real.sqrt_le_sqrt hnLog))]
      have hLogN : Real.log n ≤ ℓ := Real.log_le_log (by positivity) hnX
      have hSqrtN : Real.sqrt n ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
        refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) (by linarith : (1 : ℝ) ≤ n)).trans ?_
        gcongr
      have hmLog : 1 ≤ Real.log (m + 1) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < m)
          (by linarith : (m : ℝ) ≤ m + 1)
        linarith
      have : NeZero q := ⟨by omega⟩
      have hinner := hprime m n hm2 hmn q χ hχ hqm
      have hnn : 0 ≤ 2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 4 * Real.sqrt n * Real.log n := by positivity
      have hnum : 2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 4 * Real.sqrt n * Real.log n ≤
          C * n * ℓ * E := by
        calc
          _ ≤ 2 * K * n * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * ℓ := by gcongr
          _ ≤ 2 * K * n * E * ℓ + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * ℓ := by
            refine add_le_add ?_ le_rfl
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ 2 * K * n * E by positivity)
          _ = _ := by dsimp [C]; ring
      change ‖χ (P : ZMod q) * ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤ _
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (hinner.trans ((div_le_self hnn hmLog).trans hnum)).trans ?_
      rw [← hPcast, ← div_eq_mul_inv]
      calc
        _ ≤ C * (x / P) * ℓ * E := by gcongr
        _ = _ := by ring
    · have he : Finset.Ioc m n = ∅ := Finset.Ioc_eq_empty (by omega)
      change ‖χ (P : ZMod q) * ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤ _
      simp only [he, Finset.filter_empty, Finset.sum_empty, mul_zero, norm_zero]
      positivity
  have htotal : ‖∑ a ∈ R, f a‖ ≤ C * x * ℓ * E * (1 + ℓ) ^ (5 : ℕ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast Nat.floor_pos.mpr (show 1 ≤ x by linarith)
    have hlogU : Real.log U ≤ ℓ := Real.log_le_log (by linarith) hU
    exact (t131_c5_reciprocal_product_sum_le U R (Finset.filter_subset _ _)).trans
      (pow_le_pow_left₀ (by positivity) (show 1 + Real.log U ≤ 1 + ℓ by linarith) 5)
  have hscale : ℓ ^ (6 : ℕ) * E ≤ Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * ℓ ^ (-A) := by
    have hroot := t131_rpow_inv_nat_ge (n := 6) (by decide)
      (by positivity : 0 ≤ 30 / c) hlogbig
    have hroot' : 3 ≤ c / 10 * ℓ ^ (1 / 6 : ℝ) := by
      norm_num at hroot
      have hm := mul_le_mul_of_nonneg_left hroot hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at hm
      linarith
    have hcube : 3 * ℓ ^ (1 / 3 : ℝ) ≤ c / 10 * Real.sqrt ℓ := by
      have hm := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hℓ.le (1 / 3 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hℓ] at hm
      rw [Real.sqrt_eq_rpow]
      convert hm using 2
      norm_num
    have he : E ≤ Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * Real.exp (-(c / 10) * Real.sqrt ℓ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdec' : ℓ ^ (6 : ℕ) * Real.exp (-(c / 10) * Real.sqrt ℓ) ≤ ℓ ^ (-A) := by
      rw [Real.rpow_neg hℓ.le, ← one_div]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hℓ _)).mpr
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, mul_right_comm, ← Real.rpow_add hℓ]
      simpa [ℓ, add_comm] using hdecX
    calc
      _ ≤ ℓ ^ (6 : ℕ) * (Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * Real.exp (-(c / 10) * Real.sqrt ℓ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * (ℓ ^ (6 : ℕ) * Real.exp (-(c / 10) * Real.sqrt ℓ)) := by ring
      _ ≤ _ := by gcongr
  have hraw : ‖∑ a ∈ R, f a‖ ≤ (32 * C) * referenceWidth x * ℓ ^ (-A) := by
    have hp : (1 + ℓ) ^ (5 : ℕ) ≤ (2 * ℓ) ^ (5 : ℕ) := by gcongr; linarith
    calc
      _ ≤ C * x * ℓ * E * (2 * ℓ) ^ (5 : ℕ) := htotal.trans (by gcongr)
      _ = (32 * C) * x * (ℓ ^ (6 : ℕ) * E) := by ring
      _ ≤ _ := by
        unfold referenceWidth
        rw [show (32 * C) * (x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) * ℓ ^ (-A) =
          (32 * C) * x * (Real.exp (-3 * ℓ ^ (1 / 3 : ℝ)) * ℓ ^ (-A)) by dsimp [ℓ]; ring]
        gcongr
  unfold referenceAverage
  rw [t131_c5_sum_eq_prime_windows D x L U q χ, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (referenceWidth_pos hx0)]
  change ‖∑ a ∈ R, f a‖ / referenceWidth x ≤ 32 * C * ℓ ^ (-A)
  exact (div_le_iff₀ (referenceWidth_pos hx0)).mpr (by simpa only [mul_right_comm] using hraw)


/-! ### The principal character on the six prime count

`leaf_sixPrime_principal` splits, as on the S3 burst lane `T131SixPrimePrincipal1208`, into the
principal character reduction `leaf_sixPrime_principal_mod_one` and the character free density
`leaf_sixPrime_trivial_density`. The reduction is PROVED here: on a counted tuple every prime
factor is at least `x ^ (1/20)`, which eventually exceeds the modulus, so the principal
character mod `q` and the trivial character mod `1` agree on the count. The density stays
OPEN; it is the missing input named in `results/BHP1997-T131SixPrimeChar1208-NEXT.md`. -/

/-- The numeric content of `Region42`: every exponent is at least `0.1` and the five exponents
sum to at most `5/6`. -/
private theorem t131_region42_bounds {a : Fin 5 → ℝ} (h : a ∈ Region42) :
    (∀ i, (0.1 : ℝ) ≤ a i) ∧ (∑ i, a i) ≤ 5 / 6 := by
  obtain ⟨h01, h12, h23, h34, h45, -, h3, -⟩ := h
  have hsum : (∑ i, a i) = a 0 + a 1 + a 2 + a 3 + a 4 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hsum] at h45 ⊢
  have hchain : a 0 + a 1 + a 2 + a 3 ≤ 4 * a 4 := by linarith only [h01, h12, h23, h34]
  have hS5 : a 0 + a 1 + a 2 + a 3 + a 4 ≤ 5 * a 4 := by linarith only [hchain]
  have hS56 : a 0 + a 1 + a 2 + a 3 + a 4 ≤ 5 / 6 := by linarith only [hS5, h45]
  have h3le : a 3 ≤ 0.18 := by linarith only [h45, h34, h3]
  have h0 : (0.1 : ℝ) ≤ a 0 := by linarith only [h3, h12, h23, h3le]
  refine ⟨fun i => ?_, hS56⟩
  fin_cases i <;> dsimp <;> linarith only [h0, h01, h12, h23, h34]

/-- For every `A > 0` the modulus bound `log x ^ A` is eventually below `x ^ (1/20)`. -/
private theorem t131_eventually_log_pow_lt_rpow (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < x ^ (0.05 : ℝ) := by
  have hr : 0 < 0.05 / (4 * A) := by positivity
  have hxA : 0.05 / (4 * A) * A = 0.0125 := by
    field_simp
    ring
  have hstep : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ x ^ (0.05 / (4 * A)) / (0.05 / (4 * A)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.log_le_rpow_div (by linarith) hr
  filter_upwards [hstep, eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0125)).eventually_ge_atTop
      ((0.05 / (4 * A)) ^ (-A))] with x h1 hx h2
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlogA : Real.log x ^ A ≤ (x ^ (0.05 / (4 * A)) / (0.05 / (4 * A))) ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h1 hA.le
  have hrw : (x ^ (0.05 / (4 * A)) / (0.05 / (4 * A))) ^ A =
      x ^ (0.0125 : ℝ) * (0.05 / (4 * A)) ^ (-A) := by
    rw [Real.div_rpow (Real.rpow_nonneg hx0 _) hr.le, ← Real.rpow_mul hx0, hxA,
      div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc Real.log x ^ A
      ≤ x ^ (0.0125 : ℝ) * (0.05 / (4 * A)) ^ (-A) := hlogA.trans_eq hrw
    _ ≤ x ^ (0.0125 : ℝ) * x ^ (0.0125 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = x ^ (0.025 : ℝ) := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
    _ < x ^ (0.05 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)

/-- `leaf_sixPrime_principal_mod_one` of `T131SixPrimePrincipal1208`, PROVED: every prime factor
of a counted `k` is at least `x ^ (1/20)`, which eventually exceeds the modulus, so the
principal character mod `q` and the trivial character mod `1` agree term by term. -/
private theorem t131_sixPrime_principal_mod_one (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) := by
  filter_upwards [t131_eventually_log_pow_lt_rpow A hA, t131_eventually_left_end_I1,
    eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (10 : ℝ)]
    with x hsmall hleft hx4 hlog10
  intro q hq hqA
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hℓ : 0 < Real.log x := Real.log_pos (by linarith)
  have hqx : (q : ℝ) < x ^ (0.05 : ℝ) := lt_of_le_of_lt hqA hsmall
  have hfac : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ k → x ^ (0.05 : ℝ) ≤ (p : ℝ) := by
    intro k hk hz p hp hpk
    have hkI := Finset.mem_Ioc.mp hk
    let T : Finset (Fin 6 → ℕ) := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)
    have hzT : T.sum (fun _ => (1 : ℝ)) ≠ 0 := hz
    obtain ⟨n, hnT⟩ : T.Nonempty := by
      rcases Finset.eq_empty_or_nonempty T with h | h
      · rw [h] at hzT
        simp at hzT
      · exact h
    obtain ⟨-, hprod, hD', hprime, -⟩ := Finset.mem_filter.mp hnT
    obtain ⟨hexp, hsum5⟩ := t131_region42_bounds (hD _ hD')
    have hcast : ∀ j : Fin 5, x ^ (0.1 : ℝ) ≤ (n j.castSucc : ℝ) := by
      intro j
      have hj : (0.1 : ℝ) ≤ Real.log (n j.castSucc : ℝ) / Real.log x := hexp j
      rw [le_div_iff₀ hℓ] at hj
      have hpos : (0 : ℝ) < (n j.castSucc : ℝ) := by
        have hpj := (hprime j.castSucc).pos
        exact_mod_cast hpj
      have hlogeq : (0.1 : ℝ) * Real.log x = Real.log (x ^ (0.1 : ℝ)) :=
        (Real.log_rpow hx0 0.1).symm
      rw [hlogeq] at hj
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 0.1) hpos).mp hj
    have hlast : x ^ (0.05 : ℝ) ≤ (n (Fin.last 5) : ℝ) := by
      have hk3 : (3 / 4) * x ≤ (k : ℝ) := by
        have h1 : (⌊x - referenceWidth x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hkI.1
        have h2 : x - referenceWidth x < (⌊x - referenceWidth x⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith only [h1, h2, hleft]
      have hlogk : 0.9 * Real.log x ≤ Real.log (k : ℝ) := by
        have h1 : Real.log (3 / 4 * x) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by linarith) hk3
        have h2 : Real.log (3 / 4 * x) = Real.log (3 / 4) + Real.log x :=
          Real.log_mul (by norm_num) (by linarith)
        have h3 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
          have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
          have h5 : Real.log (4 / 3) = -Real.log (3 / 4) := by
            rw [← Real.log_inv]
            norm_num
          linarith only [h4, h5]
        linarith only [h1, h2, h3, hlog10]
      have hlogprod : Real.log (k : ℝ) = ∑ i : Fin 6, Real.log (n i : ℝ) := by
        rw [← hprod, Nat.cast_prod, Real.log_prod]
        intro i _
        exact_mod_cast (hprime i).ne_zero
      have hsplit : (∑ i : Fin 6, Real.log (n i : ℝ)) =
          (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) + Real.log (n (Fin.last 5) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hS : (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) =
          Real.log x * (∑ j : Fin 5, Real.log (n j.castSucc : ℝ) / Real.log x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (Real.log x), div_mul_cancel₀ _ hℓ.ne']
      have hsum_bound : (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) ≤ Real.log x * (5 / 6) := by
        rw [hS]
        exact mul_le_mul_of_nonneg_left hsum5 hℓ.le
      have hloglast : Real.log (n (Fin.last 5) : ℝ)
          = Real.log (k : ℝ) - (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) := by
        rw [hlogprod, hsplit]
        ring
      have hkey : 0.05 * Real.log x ≤ Real.log (n (Fin.last 5) : ℝ) := by
        have hmid : 0.05 * Real.log x ≤
            Real.log (k : ℝ) - (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) := by
          nlinarith only [hlogk, hsum_bound, hℓ]
        linarith only [hloglast, hmid]
      have hpos : (0 : ℝ) < (n (Fin.last 5) : ℝ) := by
        have hpj := (hprime (Fin.last 5)).pos
        exact_mod_cast hpj
      have hlogeq : Real.log (x ^ (0.05 : ℝ)) = 0.05 * Real.log x := Real.log_rpow hx0 0.05
      rw [← hlogeq] at hkey
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 0.05) hpos).mp hkey
    have hmono : x ^ (0.05 : ℝ) ≤ x ^ (0.1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hdvd : p ∣ ∏ i, n i := by
      rw [hprod]
      exact hpk
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    have hpeq : p = n i := (Nat.prime_dvd_prime_iff_eq hp (hprime i)).mp hi
    rw [hpeq]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hmono.trans (hcast j)
    · exact hlast
  unfold referenceAverage
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hz : (sixPrime D) x k = 0
  · simp [hz]
  · have hc : Nat.Coprime k q := by
      by_contra hnc
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show k.gcd q ≠ 1 from hnc)
      have hpk : p ∣ k := hpg.trans (Nat.gcd_dvd_left k q)
      have hpq : p ≤ q := Nat.le_of_dvd (by omega) (hpg.trans (Nat.gcd_dvd_right k q))
      have hge := hfac k hk hz p hp hpk
      have hle : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      linarith only [hge, hle, hqx]
    have hq1 : (1 : DirichletCharacter ℂ q) (k : ZMod q) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hc)
    have h11 : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
      rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
    simp only [hq1, h11, mul_one]


/-- P0069 page 42, the six prime count of `I1` as a sum over the first five primes of the number
of completions `p6`. PROVED from `c5_sum_eq_prime_windows` at the trivial character: every
character value is `1`, and the inner character sum is the cardinality of the prime set. -/
private theorem t131_sixPrime_count_eq_sum_Icc (D : (Fin 5 → ℝ) → Prop) (x : ℝ) :
    ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 ⌊x⌋₊).filter
          (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime),
        ((((Finset.Ioc (max (⌊x - referenceWidth x⌋₊ / ∏ i, a i) (a 4 - 1))
            (⌊x⌋₊ / ∏ i, a i))).filter Nat.Prime).card : ℝ) := by
  classical
  have hmain := t131_c5_sum_eq_prime_windows D x ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ 1
    (1 : DirichletCharacter ℂ 1)
  have hone : ∀ y : ZMod 1, (1 : DirichletCharacter ℂ 1) y = 1 := by
    intro y
    rw [Subsingleton.elim y 1, map_one]
  simp only [hone] at hmain
  have hcast : ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) : ℂ)
      = ((∑ a ∈ (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 ⌊x⌋₊).filter
          (fun a => D (fun i => Real.log (a i : ℝ) / Real.log x) ∧ ∀ i, (a i).Prime),
          ((((Finset.Ioc (max (⌊x - referenceWidth x⌋₊ / ∏ i, a i) (a 4 - 1))
            (⌊x⌋₊ / ∏ i, a i))).filter Nat.Prime).card : ℕ) : ℝ) : ℂ) := by
    push_cast
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, Complex.ofReal_natCast] using hmain
  exact_mod_cast hcast
/-- P0069 pages 24 and 42. For a region inside the printed C5 envelope,
the ordered six-prime count differs from the weighted reciprocal sum
over its first five factors by an error saving every logarithmic power. -/
theorem c5_principal_count_reciprocal_error (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      let T := (Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 ⌊x⌋₊).filter
        (fun p => D (fun i => Real.log (p i : ℝ) / Real.log x) ∧ ∀ i, (p i).Prime)
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k) -
        referenceWidth x * (∑ p ∈ T, 1 / ((∏ i, (p i : ℝ)) *
          Real.log (x / ∏ i, (p i : ℝ))))| ≤ C * referenceWidth x * Real.log x ^ (-A) := by
  obtain ⟨C, X₀, hC, hX₀⟩ := T131SixPrimeWindows866.c5_ordered_prime_completion_error
    (a := 1 / 20) (by norm_num) A 16 32 (by norm_num) (by norm_num)
  have he := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp Real.tendsto_log_atTop
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    ((he.eventually_ge_atTop 18).and
      ((tendsto_rpow_atTop (show (0 : ℝ) < 7 / 60 by norm_num)).eventually_ge_atTop 2))
  refine ⟨C, max (max X₀ Z) 3, hC, fun x hx => ?_⟩
  intro T
  let L := Real.log x
  let U := ⌊x⌋₊
  let m (p : Fin 5 → ℕ) := ∏ i, p i
  have hxZ : max X₀ Z ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx3
  have hx0 := zero_lt_one.trans hx1
  have hL : 0 < L := Real.log_pos hx1
  have hL1 : 1 ≤ L := by
    rw [show L = Real.log x by rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hx3)
  obtain ⟨hroot, hstep⟩ := hZ x ((le_max_right _ _).trans hxZ)
  have hylo : x ^ (5 / 6 : ℝ) ≤ referenceWidth x := by
    have h := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hL.le (1 / 3 : ℝ))
    change L ^ (1 / 3 : ℝ) * 18 ≤ L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) at h
    rw [← Real.rpow_add hL, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one] at h
    have heq : x ^ (5 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) * x := by
      rw [← Real.rpow_add_one hx0.ne']
      congr 1
      norm_num
    rw [heq, Real.rpow_def_of_pos hx0, mul_comm, referenceWidth]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le
  have hyhi := (referenceWidth_lt_half_x hx3).le
  have hp (p : Fin 5 → ℕ) (hp : p ∈ T) : ∀ i, (p i).Prime := (Finset.mem_filter.mp hp).2.2
  have hpos (p : Fin 5 → ℕ) (ht : p ∈ T) (i : Fin 5) : 0 < p i := (hp p ht i).pos
  have hm0 (p : Fin 5 → ℕ) (ht : p ∈ T) : (0 : ℝ) < m p := by
    exact_mod_cast (Finset.prod_pos fun i _ => hpos p ht i)
  have hdata (p : Fin 5 → ℕ) (ht : p ∈ T) :
      x ^ (1 / 20 : ℝ) ≤ (p (Fin.last 4) : ℝ) ∧
      (m p : ℝ) * (p (Fin.last 4) : ℝ) ≤ x ∧
      (m p : ℝ) ≤ referenceWidth x ∧ x ^ (1 / 20 : ℝ) ≤ (x - referenceWidth x) / (m p : ℝ) := by
    let α : Fin 5 → ℝ := fun i => Real.log (p i : ℝ) / L
    have hα := hD α (Finset.mem_filter.mp ht).2.1
    obtain ⟨hαlo, hαsum⟩ := t131_region42_bounds hα
    have hαlast : α (Fin.last 4) ≤ 1 - ∑ i, α i := hα.2.2.2.2.1
    have hp0 (i : Fin 5) : (0 : ℝ) < p i := by exact_mod_cast hpos p ht i
    have hpLog (i : Fin 5) : α i * L = Real.log (p i : ℝ) :=
      div_mul_cancel₀ _ hL.ne'
    have hmLog : Real.log (m p : ℝ) = (∑ i, α i) * L := by
      simp only [m, Nat.cast_prod]
      rw [Real.log_prod (fun i _ => (hp0 i).ne'), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hpLog i).symm
    have hmUpper : (m p : ℝ) ≤ x ^ (5 / 6 : ℝ) := by
      apply (Real.log_le_log_iff (hm0 p ht) (Real.rpow_pos_of_pos hx0 _)).mp
      rw [hmLog, Real.log_rpow hx0]
      exact mul_le_mul_of_nonneg_right hαsum hL.le
    have hlast : x ^ (1 / 10 : ℝ) ≤ (p (Fin.last 4) : ℝ) := by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (hp0 _)).mp
      rw [Real.log_rpow hx0, ← hpLog]
      exact mul_le_mul_of_nonneg_right (show (1 / 10 : ℝ) ≤ α (Fin.last 4) by convert hαlo (Fin.last 4) using 1 <;> norm_num) hL.le
    have horder : (m p : ℝ) * (p (Fin.last 4) : ℝ) ≤ x := by
      apply (Real.log_le_log_iff (mul_pos (hm0 p ht) (hp0 _)) hx0).mp
      rw [Real.log_mul (hm0 p ht).ne' (hp0 _).ne', hmLog, ← hpLog]
      have h := mul_le_mul_of_nonneg_right hαlast hL.le
      change _ ≤ L
      linarith
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hlast,
      horder, hmUpper.trans hylo, ?_⟩
    have hscale : 2 * x ^ (1 / 20 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      calc
        _ ≤ x ^ (7 / 60 : ℝ) * x ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = _ := by rw [← Real.rpow_add hx0]; norm_num
    have heq : x / x ^ (5 / 6 : ℝ) = x ^ (1 / 6 : ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]
      congr 1
      norm_num
    calc
      _ ≤ x ^ (1 / 6 : ℝ) / 2 := (le_div_iff₀ (by norm_num)).2 (by linarith)
      _ = (x / 2) / x ^ (5 / 6 : ℝ) := by rw [← heq]; ring
      _ ≤ (x / 2) / (m p : ℝ) := div_le_div_of_nonneg_left (by positivity) (hm0 p ht) hmUpper
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (hm0 p ht).le
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 U) := Finset.filter_subset _ _
  have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
    have hU1 : (0 : ℝ) < U := by exact_mod_cast Nat.floor_pos.mpr hx1.le
    have h := Real.log_le_log hU1 (Nat.floor_le hx0.le)
    change Real.log (U : ℝ) ≤ L at h
    linarith
  have hS₅ : (∑ p ∈ T, 1 / (m p : ℝ)) ≤ 32 * L ^ (5 : ℝ) := by
    have h := t131_c5_reciprocal_product_sum_le U T hsub
    simp only [m, Nat.cast_prod, one_div]
    calc
      _ ≤ (1 + Real.log (U : ℝ)) ^ 5 := h
      _ ≤ (2 * L) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hlogU 5
      _ = _ := by rw [Real.rpow_ofNat]; ring
  let R := T.image (fun p => Fin.init p)
  have hR : R ⊆ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 U) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (hsub hp) i.castSucc
  have hsumU : (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ≤ 1 + Real.log (U : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log U
  have hS₄ : (∑ t ∈ R, 1 / ∏ i, (t i : ℝ)) ≤ 16 * L ^ (4 : ℝ) := by
    simp only [one_div, ← Finset.prod_inv_distrib]
    calc
      _ ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 U), ∏ i, (t i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)
      _ = (∑ d ∈ Finset.Icc 1 U, (d : ℝ)⁻¹) ^ (4 : ℕ) := by
        rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun _ : Fin 4 => fun d : ℕ => (d : ℝ)⁻¹)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 * L) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hsumU.trans hlogU) 4
      _ = _ := by rw [Real.rpow_ofNat]; ring
  rw [t131_sixPrime_count_eq_sum_Icc]
  have hlastIdx : (4 : Fin 5) = Fin.last 4 := rfl
  simpa only [m, Nat.cast_prod, T, U, hlastIdx] using hX₀ x ((le_max_left _ _).trans hxZ) T hpos hdata hS₄ hS₅

/-- P0069 page 42. The six-prime interval count has the displayed
five-dimensional density with an error saving every fixed log power. -/
theorem c5_sixPrime_count_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ r, ∑ i, a r i * α i ≤ b r) :
    let v := ∫ α in {α | D α}, 1 / ((∏ i, α i) * (1 - ∑ i, α i))
    0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
        |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k) -
          referenceWidth x / Real.log x * v| ≤ C * referenceWidth x * Real.log x ^ (-A) := by
  classical
  intro v
  let U := Set.pi Set.univ (fun _ : Fin 5 => Set.Ioc (9 / 100 : ℝ) (19 / 100))
  have hRU : Region42 ⊆ U := by
    intro α hα i _
    have hLo := (t131_region42_bounds hα).1 i
    obtain ⟨h01, h12, h23, h34, h45, h5, _, _⟩ := hα
    have hHi : α i < 0.18 := by
      fin_cases i <;> dsimp <;> linarith
    exact ⟨by linarith, by linarith⟩
  let P : Set (Fin 5 → ℝ) := {α | D α}
  have hPU : P ⊆ U := fun α hα => hRU (hD α hα)
  have hP : MeasurableSet P := by
    obtain ⟨m, a, b, hm⟩ := hpoly
    have he : P = ⋂ r, {α | (∑ i, a r i * α i) ≤ b r} := by
      ext α
      simpa only [P, Set.mem_setOf_eq, Set.mem_iInter] using hm α
    rw [he]
    exact MeasurableSet.iInter fun r => measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
      measurable_const
  have hR : MeasurableSet Region42 := by measurability
  have hU : MeasurableSet U := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  let W (α : Fin 5 → ℝ) := (1 - ∑ i, α i)⁻¹
  have hW (α : Fin 5 → ℝ) (hα : α ∈ U) : 0 ≤ W α ∧ W α ≤ 20 := by
    have hsum : ∑ i, α i ≤ 5 * (19 / 100 : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin 5, (19 / 100 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hα i (Set.mem_univ _)).2
        _ = _ := by simp [nsmul_eq_mul]
    have hres : (1 / 20 : ℝ) ≤ 1 - ∑ i, α i := by linarith
    exact ⟨inv_nonneg.mpr (by linarith), by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 20) hres
      norm_num at h
      exact h⟩
  let ν := T131C5Grid866.c5ReciprocalMeasure
  have hνfin : ν U < ⊤ := by
    have hb := T131C5Grid866.c5_reciprocal_measure_le (by norm_num : (0 : ℝ) < 9 / 100)
      hU (fun α hα i => (hα i (Set.mem_univ _)).1.le)
    have hvol : volume U < ⊤ := by
      simp only [U, volume_pi, Measure.pi_pi, Real.volume_Ioc]
      exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
  have hWI : IntegrableOn W U ν := by
    apply Measure.integrableOn_of_bounded (M := 20) hνfin.ne
    · have hm : Measurable W :=
        (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).inv
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hU] with α hα
      rw [Real.norm_eq_abs, abs_of_nonneg (hW α hα).1]
      exact (hW α hα).2
  have hrewrite (G : Set (Fin 5 → ℝ)) (hG : MeasurableSet G) (hGU : G ⊆ U) :
      (∫ α in G, W α ∂ν) = ∫ α in G, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
    rw [T131C5Grid866.c5_reciprocal_setIntegral hG
      (fun α hα i => (by norm_num : (0 : ℝ) < 9 / 100).trans ((hGU hα) i (Set.mem_univ _)).1)]
    congr 1
    funext α
    simp only [W, ← Finset.prod_inv_distrib, one_div, mul_inv]
  have hv0 : 0 ≤ v := by
    change 0 ≤ ∫ α in P, _
    rw [← hrewrite P hP hPU]
    exact setIntegral_nonneg hP (fun α hα => (hW α (hPU hα)).1)
  have hvR : v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
    change (∫ α in P, _) ≤ _
    rw [← hrewrite P hP hPU, ← hrewrite Region42 hR hRU]
    apply setIntegral_mono_set (hWI.mono_set hRU)
    · filter_upwards [ae_restrict_mem hR] with α hα
      exact (hW α (hRU hα)).1
    · exact Filter.Eventually.of_forall fun α hα => hD α hα
  refine ⟨hv0, hvR, fun A hA => ?_⟩
  obtain ⟨C₁, X₁, hC₁, hX₁⟩ := c5_principal_count_reciprocal_error D hD A
  obtain ⟨C₂, X₂, hC₂, hX₂⟩ := T131C5Grid866.c5_prime_polytope_density P hPU hpoly hA.le
  refine ⟨C₁ + C₂, max (max X₁ X₂) 3, add_nonneg hC₁ hC₂, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 3).trans_le hx3
  let L := Real.log x
  let y := referenceWidth x
  have hL1 : 1 ≤ L := by
    rw [show L = Real.log x by rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hx3)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hy : 0 < y := by dsimp [y, referenceWidth]; positivity
  let z (p : ℕ) := Real.log (p : ℝ) / L
  let T := (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 ⌊x⌋₊)).filter
    (fun p => D (fun i => z (p i)) ∧ ∀ i, (p i).Prime)
  let K := ∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, (sixPrime D) x k
  let M := ∑ p ∈ T, W (fun i => z (p i)) * ∏ i, (p i : ℝ)⁻¹
  have hmodel : y * (∑ p ∈ T, 1 / ((∏ i, (p i : ℝ)) * Real.log (x / ∏ i, (p i : ℝ)))) =
      y / L * M := by
    dsimp only [M]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 (i : Fin 5) : (0 : ℝ) < p i := by
      exact_mod_cast ((Finset.mem_filter.mp hp).2.2 i).pos
    have hpProd : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos fun i _ => hp0 i
    have hlog : Real.log (x / ∏ i, (p i : ℝ)) = L * (1 - ∑ i, z (p i)) := by
      rw [Real.log_div hx0.ne' hpProd.ne', Real.log_prod (fun i _ => (hp0 i).ne'),
        mul_sub, Finset.mul_sum, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp [z]
      rw [mul_comm L, div_mul_cancel₀ _ hL.ne']
    dsimp only [W]
    rw [hlog]
    simp only [one_div, Finset.prod_inv_distrib, mul_inv, div_eq_mul_inv]
    ring
  have h₁ := hX₁ x ((le_max_left X₁ X₂).trans ((le_max_left _ _).trans hx))
  have h₂ := hX₂ x ((le_max_right X₁ X₂).trans ((le_max_left _ _).trans hx))
  change |K - y * (∑ p ∈ T, 1 / ((∏ i, (p i : ℝ)) * Real.log (x / ∏ i, (p i : ℝ))))| ≤
    C₁ * y * L ^ (-A) at h₁
  rw [hmodel] at h₁
  change |M - v| ≤ C₂ * L ^ (-A) at h₂
  have hyL : y / L ≤ y := by
    rw [div_le_iff₀ hL]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1 hy.le
  have hdiff : |y / L * M - y / L * v| ≤ C₂ * y * L ^ (-A) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hy.le hL.le)]
    calc
      _ ≤ (y / L) * (C₂ * L ^ (-A)) := by gcongr
      _ ≤ y * (C₂ * L ^ (-A)) := by gcongr
      _ = _ := by ring
  change |K - y / L * v| ≤ _
  rw [show K - y / L * v = (K - y / L * M) + (y / L * M - y / L * v) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ hdiff).trans_eq (by ring))

/-- LEAF: P0069 page 42, the density of the six prime count of one discarded C5 region
against the principal character. Class HARD. Every prime factor exceeds q, so the principal
character is 1 on the count; the prime number theorem for p6 in I1 divided by p1 to p5 and the
prime sums over p1 to p5 as Riemann sums of the polytope D give the density v, the integral
over D of 1 over alpha1 to alpha5 times 1 minus their sum, at most the integral over the
page 42 region. -/
theorem leaf_sixPrime_principal (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨hv0, hvR, hc⟩ := c5_sixPrime_count_density D hD hpoly
  refine ⟨_, hv0, hvR, fun A hA => ?_⟩
  obtain ⟨C, X₁, hC, hX₁⟩ := hc A hA
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (t131_sixPrime_principal_mod_one D hD A hA)
  refine ⟨C, max (max X₁ X₂) 3, fun x hx q hq hqA => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 3).trans_le hx3
  let L := Real.log x
  let y := referenceWidth x
  let v := ∫ α in {α | D α}, 1 / ((∏ i, α i) * (1 - ∑ i, α i))
  let K := ∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, (sixPrime D) x k
  have hy : 0 < y := by dsimp [y, referenceWidth]; positivity
  have hL : 0 < L := Real.log_pos ((by norm_num : (1 : ℝ) < 3).trans_le hx3)
  have hmod := hX₂ x ((le_max_right X₁ X₂).trans ((le_max_left _ _).trans hx)) q hq hqA
  have htriv : referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) = (K : ℂ) / (y : ℂ) := by
    classical
    have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    unfold referenceAverage
    simp only [hone, mul_one, K, y, Complex.ofReal_sum]
  rw [hmod, htriv]
  change ‖(K : ℂ) / (y : ℂ) - (v : ℂ) / (L : ℂ)‖ ≤ C * L ^ (-A)
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hform : K / y - v / L = (K - y / L * v) / y := by field_simp
  rw [hform, abs_div, abs_of_pos hy, div_le_iff₀ hy]
  have h := hX₁ x ((le_max_left X₁ X₂).trans ((le_max_left _ _).trans hx))
  exact h.trans_eq (by ring)

/-- The exact statement of `T131SixPrimeSifted1208.leaf_sixPrime_density_unsifted`, PROVED
from the two LEAF pieces above, since delta of chi is 1 at the principal character and 0
otherwise. -/
theorem sixPrime_density_of_char_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (sixPrime D) := by
  obtain ⟨v, hv0, hvI, hP⟩ := leaf_sixPrime_principal D hD hpoly
  refine ⟨v, hv0, hvI, fun A hA => ?_⟩
  obtain ⟨C1, X1, h1⟩ := leaf_sixPrime_nonprincipal D hD A hA
  obtain ⟨C2, X2, h2⟩ := hP A hA
  refine ⟨max C1 C2, max (max X1 X2) 1, fun x hx' q hq hqA χ => ?_⟩
  have hx : max X1 X2 ≤ x := (le_max_left _ _).trans hx'
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx'
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  by_cases hχ : χ = 1
  · subst hχ
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by
      unfold Thm2.delta; simp
    rw [hd, one_mul]
    exact (h2 x ((le_max_right _ _).trans hx) q hq hqA).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hLA)
  · have hd : Thm2.delta χ = 0 := by
      unfold Thm2.delta; simp [hχ]
    rw [hd, zero_mul, zero_div, sub_zero]
    exact (h1 x ((le_max_left _ _).trans hx) q hq hqA χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hLA)

end LeanLab.BHP1997.T131SixPrimeChar1208

#print axioms LeanLab.BHP1997.T131SixPrimeChar1208.sixPrime_density_of_char_leaves
