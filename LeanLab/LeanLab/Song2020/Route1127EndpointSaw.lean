/-
AI wrote the Lean code. CLOUD S1 ROUTE BURST burst-20261127.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, proof of Lemma 4, pages 4 and 5,
and the page 9 Cauchy step. Route step of `Decomp139b.logarithmic_transfer139`.

The LEAF `SplitLogTransfer139.endpoint_discrepancy139` asks for the pointwise bound
f - g at most C y n^(γ-1) / log^4 n on the endpoint range of the window. This file
pushes that leaf through the first two displays of the proof of Lemma 4, both PROVED
in the lab: the floor characteristic `Decomp139.characteristic_reduction`, which
leaves the sawtooth sum up to n^(3/2-γ), and the Fourier truncation
`Decomp139.fourier_approximation`, which leaves the truncated sum S1 up to the S2
budget. At the explicit truncation H = ⌈n^(2-2γ) log^4 n⌉ both errors are below the
target on the whole window, by the margins of songExponent over 5/2 - 2γ and over
3 - 5γ/2. What is left is one LEAF: the S1 sum at that H with the logarithmic
saving, on the endpoint range only. The exact statements of `endpoint_discrepancy139`
and of `logarithmic_transfer139` follow, CONDITIONAL ON that LEAF and, for the
second, on Lemma 4.
Binary Goldbach is open.
-/
import LeanLab.Song2020.SPLIT_logarithmic_transfer139
import LeanLab.Song2020.Decomp139

namespace LeanLab.Song2020.Route1127EndpointSaw

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139

noncomputable section
open scoped Classical

/-! ### Private helpers transcribed from `Route1127EndpointPS` and
`Route1127EndpointS1`, which import this file: the page 5 partial summation without the
`n ^ ε` factor, the page 5 to 8 von Mangoldt sums at `H = ⌈n^(2-2γ) log^4 n⌉`, the
endpoint errors, and private restatements of the two lemmas of this file they use. -/

/-- PROVED. A power n^a is below the target y n^(γ-1) / log^4 n whenever y exceeds
n^songExponent with a margin η above zero. -/
theorem power_le_target_priv (γ a η : ℝ) (n : ℕ) (y : ℝ) (hn : 1 < (n : ℝ)) (hη : 0 < η)
    (ha : a = songExponent γ + γ - 1 - η) (hy : (n : ℝ) ^ songExponent γ < y) :
    (n : ℝ) ^ a ≤ (4 / η) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsplit : (n : ℝ) ^ a =
      (n : ℝ) ^ (γ - 1) * (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (-η) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ha]
    congr 1
    ring
  have habs := LeanLab.Song2020.Repair591Margin.log_power_absorption591 (n : ℝ) η hn hη
  have hE : 0 ≤ (n : ℝ) ^ (γ - 1) := Real.rpow_nonneg hn0.le _
  have hN : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
  rw [hsplit]
  calc (n : ℝ) ^ (γ - 1) * (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (-η)
      ≤ (n : ℝ) ^ (γ - 1) * y * ((4 / η) ^ 4 / Real.log (n : ℝ) ^ 4) := by
        apply mul_le_mul _ habs hN (mul_nonneg hE ((Real.rpow_nonneg hn0.le _).trans hy.le))
        exact mul_le_mul_of_nonneg_left hy.le hE
    _ = _ := by ring

/-- PROVED. Page 4: the floor characteristic error n^(3/2-γ) is below the target on the
whole window, by the margin (32 - 29γ)/8 of songExponent over 5/2 - 2γ. -/
theorem characteristic_error_le_target_priv (γ : ℝ) (hγ1 : γ < 1) (n : ℕ) (y : ℝ)
    (hn : 1 < (n : ℝ)) (hy : (n : ℝ) ^ songExponent γ < y) :
    (n : ℝ) ^ (3 / 2 - γ) ≤
      (4 / ((32 - 29 * γ) / 8)) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) :=
  power_le_target_priv γ _ _ n y hn (by linarith) (by unfold songExponent; ring) hy

/-- PROVED. At H = ⌈n^(2-2γ) log^4 n⌉ the endpoint error H n^(1/2) of the page 5 partial
summation is below the target on the whole window, by the margin (24 - 21γ)/8 of
songExponent over 7/2 - 3γ. -/
theorem endpoint_error_le_target_priv (γ : ℝ) (hγ1 : γ < 1) (n : ℕ) (y : ℝ)
    (hn : Real.exp 1 ≤ (n : ℝ)) (hy : (n : ℝ) ^ songExponent γ < y) :
    (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      2 * (64 / (24 - 21 * γ)) ^ 4 * (64 / (24 - 21 * γ)) ^ 4 *
        (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  set m : ℝ := (24 - 21 * γ) / 8 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hn1 : (1 : ℝ) < n := lt_of_lt_of_le he1 hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hn
  set X := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4 with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hHle : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have hX1 : 1 ≤ X := by
      rw [hXdef]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1.le (by linarith))
        (one_le_pow₀ hL1)
    have := Nat.ceil_lt_add_one hX0
    linarith
  have hlog4 : L ^ 4 ≤ (8 / m) ^ 4 * (n : ℝ) ^ (m / 2) := by
    have h := Real.log_le_rpow_div hn0.le (by positivity : 0 < m / 8)
    rw [← hL] at h
    have hpow : L ^ 4 ≤ ((n : ℝ) ^ (m / 8) / (m / 8)) ^ 4 := by gcongr
    have hr : ((n : ℝ) ^ (m / 8)) ^ 4 = (n : ℝ) ^ (m / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    calc L ^ 4 ≤ ((n : ℝ) ^ (m / 8) / (m / 8)) ^ 4 := hpow
      _ = (8 / m) ^ 4 * (n : ℝ) ^ (m / 2) := by
          rw [div_pow, hr]; field_simp
  have hpowT : (n : ℝ) ^ (5 / 2 - 2 * γ + m / 2) ≤
      (4 / (m / 2)) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / L ^ 4) :=
    power_le_target_priv γ _ _ n y hn1 (by positivity) (by rw [hm]; unfold songExponent; ring) hy
  have hcomb : (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (m / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) =
      (n : ℝ) ^ (5 / 2 - 2 * γ + m / 2) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  have hc1 : (8 / m) = 64 / (24 - 21 * γ) := by rw [hm]; field_simp; norm_num
  have hc2 : 4 / (m / 2) = 64 / (24 - 21 * γ) := by rw [hm]; field_simp; ring
  have hN : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
  have hP : 0 ≤ (n : ℝ) ^ (2 - 2 * γ) := Real.rpow_nonneg hn0.le _
  calc (⌈X⌉₊ : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (2 * X) * (n : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hHle hN
    _ ≤ 2 * ((n : ℝ) ^ (2 - 2 * γ) * ((8 / m) ^ 4 * (n : ℝ) ^ (m / 2))) *
          (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [hXdef]; gcongr
    _ = 2 * (8 / m) ^ 4 * (n : ℝ) ^ (5 / 2 - 2 * γ + m / 2) := by
        rw [← hcomb]; ring
    _ ≤ 2 * (8 / m) ^ 4 * ((4 / (m / 2)) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / L ^ 4)) := by
        gcongr
    _ = _ := by rw [hc1, hc2]; ring

/-- Song 2020, page 5, the total variation step on a short window: for n at least 12 and
y at most n/12, the sum of 1/x over the window |x - n/3| < y is at most 1. -/
theorem sum_window_inv_le_one_priv (n : ℕ) (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y ≤ (n : ℝ) / 12) :
    ∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
      (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y), (1 : ℝ) / (x : ℝ) ≤ 1 := by
  have hn12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set W := (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
      (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y) with hW
  have hmem : ∀ x ∈ W, (n : ℝ) / 3 - y < x ∧ (x : ℝ) < (n : ℝ) / 3 + y := by
    intro x hx
    rw [hW, Finset.mem_filter, abs_lt] at hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hterm : ∀ x ∈ W, (1 : ℝ) / (x : ℝ) ≤ 4 / (n : ℝ) := by
    intro x hx
    have h1 := (hmem x hx).1
    have hx4 : (n : ℝ) / 4 ≤ x := by linarith
    have hxpos : (0 : ℝ) < x := by linarith
    rw [div_le_div_iff₀ hxpos hn0]
    linarith
  have hcard : (W.card : ℝ) ≤ 2 * y + 1 := by
    obtain ⟨a, b, hab⟩ := RouteS1Abel.window_eq_Ico n y
    rw [← hW] at hab
    rw [hab, Nat.card_Ico]
    rcases Nat.lt_or_ge a b with h | h
    · have ha : a ∈ W := by rw [hab]; exact Finset.mem_Ico.mpr ⟨le_rfl, h⟩
      have hb : b - 1 ∈ W := by rw [hab]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h1 := (hmem a ha).1
      have h2 := (hmem (b - 1) hb).2
      have hcast : ((b - a : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) - a + 1 := by
        rw [Nat.cast_sub h.le, Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
      rw [hcast]
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      linarith
  calc ∑ x ∈ W, (1 : ℝ) / (x : ℝ) ≤ ∑ _x ∈ W, 4 / (n : ℝ) := Finset.sum_le_sum hterm
    _ = (W.card : ℝ) * (4 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * y + 1) * (4 / (n : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 1 := by
        rw [mul_div_assoc', div_le_one hn0]
        linarith

/-- Song 2020, page 5, the generic partial summation and prime power step of
`RouteS1Abel.norm_sum_windowPrimes_le` on a short window, with total variation factor 1. -/
theorem norm_sum_windowPrimes_le_short_priv (n : ℕ) (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : y ≤ (n : ℝ) / 12) (G E : ℕ → ℂ) (B S V P : ℝ)
    (hE : ∀ x : ℕ, ‖E x‖ ≤ 1)
    (hB : ∀ t : ℝ, ‖∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
      (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y ∧ (x : ℝ) ≤ t),
      (ArithmeticFunction.vonMangoldt x : ℂ) * E x‖ ≤ B)
    (hV0 : 0 ≤ V)
    (hS : ∀ x : ℕ, ‖G x / ((Real.log (x : ℝ) : ℝ) : ℂ)‖ ≤ S)
    (hV : ∀ x : ℕ, 1 ≤ x →
      ‖G (x + 1) / ((Real.log ((x + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
        G x / ((Real.log (x : ℝ) : ℝ) : ℂ)‖ ≤ V / (x : ℝ))
    (hP : ∀ x : ℕ, ‖G x‖ ≤ P) :
    ‖∑ p ∈ windowPrimes n y, G p * E p‖ ≤
      (S + V) * B + 2 * P * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hy3 : y ≤ (n : ℝ) / 3 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [RouteS1Abel.sum_windowPrimes_eq n y (fun x => G x * E x)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hcongr : ∀ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
        (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y),
        ((ArithmeticFunction.vonMangoldt x / Real.log (x : ℝ) : ℝ) : ℂ) * (G x * E x) =
          (G x / ((Real.log (x : ℝ) : ℝ) : ℂ)) *
            ((ArithmeticFunction.vonMangoldt x : ℂ) * E x) := by
      intro x _
      push_cast
      ring
    rw [Finset.sum_congr rfl hcongr]
    refine (RouteS1Abel.norm_window_sum_mul_le n y
      (fun x => G x / ((Real.log (x : ℝ) : ℝ) : ℂ))
      (fun x => (ArithmeticFunction.vonMangoldt x : ℂ) * E x) B S hB hS).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hB0
    refine add_le_add le_rfl ?_
    calc ∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
          (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y),
          ‖G (x + 1) / ((Real.log ((x + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
            G x / ((Real.log (x : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
          (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y), V * ((1 : ℝ) / (x : ℝ)) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have h1 := hV x (RouteS1Abel.window_mem_bounds n y hy3 x hx).1
          rw [mul_one_div]
          exact h1
      _ = V * ∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
          (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y), (1 : ℝ) / (x : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ V * 1 := mul_le_mul_of_nonneg_left (sum_window_inv_le_one_priv n hn y hy0 hy) hV0
      _ = V := mul_one V
  · refine RouteS1Abel.norm_sum_properPrimePow_le n hn1 y hy3 (fun x => G x * E x) P
      (fun x => ?_)
    rw [norm_mul]
    calc ‖G x‖ * ‖E x‖ ≤ ‖G x‖ * 1 := mul_le_mul_of_nonneg_left (hE x) (norm_nonneg _)
      _ ≤ P := by rw [mul_one]; exact hP x

/-- Song 2020, page 5, one frequency h on a short window: as in RouteS1Lambda, with the
total variation factor 1 in place of 1 + log n. -/
theorem per_frequency_bound_short_priv (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ)
    (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ (n : ℝ) / 12) (α : ℝ) (h : ℤ) (Bh : ℝ)
    (hB : ∀ t : ℝ, ‖∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
      (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y ∧ (x : ℝ) ≤ t),
      (ArithmeticFunction.vonMangoldt x : ℂ) * eC (α * x + ((-h : ℤ) : ℝ) * (x : ℝ) ^ γ)‖ ≤ Bh) :
    ‖∑ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
        (eC (h * (-((p : ℝ) + 1) ^ γ)) - eC (h * (-(p : ℝ) ^ γ)))‖ ≤
      |(h : ℝ)| * (50 * Bh + 4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  have habs : |(((-h : ℤ) : ℝ))| = |(h : ℝ)| := by
    rw [Int.cast_neg, abs_neg]
  have hcongr : ∀ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
        (eC (h * (-((p : ℝ) + 1) ^ γ)) - eC (h * (-(p : ℝ) ^ γ))) =
      ((psWeight γ p : ℂ) *
          (eC (((-h : ℤ) : ℝ) * (((p : ℝ) + 1) ^ γ - (p : ℝ) ^ γ)) - 1)) *
        eC (α * p + ((-h : ℤ) : ℝ) * (p : ℝ) ^ γ) := by
    intro p _
    rw [← RouteS1Weight.term_identity γ α (((-h : ℤ) : ℝ)) p, Int.cast_neg, neg_neg]
  rw [Finset.sum_congr rfl hcongr]
  have hmain := norm_sum_windowPrimes_le_short_priv n hn y hy0 hy
    (fun x : ℕ => (psWeight γ x : ℂ) *
      (eC (((-h : ℤ) : ℝ) * (((x : ℝ) + 1) ^ γ - (x : ℝ) ^ γ)) - 1))
    (fun x : ℕ => eC (α * x + ((-h : ℤ) : ℝ) * (x : ℝ) ^ γ))
    Bh (10 * |(((-h : ℤ) : ℝ))|) (40 * |(((-h : ℤ) : ℝ))|) (2 * Real.pi * |(((-h : ℤ) : ℝ))|)
    (fun x => (RouteS1Weight.norm_eC _).le)
    hB
    (by positivity)
    (fun x => RouteS1Weight.norm_weight_le γ _ hγ0 hγ1 x)
    (fun x hx => RouteS1Weight.norm_weight_succ_sub_le γ _ hγ0 hγ1 x hx)
    (fun x => RouteS1Weight.norm_phi_le γ _ hγ0 hγ1 x)
  refine hmain.trans (le_of_eq ?_)
  rw [habs]
  ring

/-- Song 2020, page 5, the S1 reduction on a short window, with no factor n^ε: the S1 sum
is at most 98 K times n^(3/2-γ) plus H n^(1/2) plus the sum over 1 ≤ k ≤ H of B k plus
B (-k). -/
theorem s1_lambda_reduction_short_priv (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) (K : ℝ)
    (hK : 1 ≤ K) (a : ℕ → ℤ → ℂ) (ha : ∀ H : ℕ, ∀ h : ℤ, h ≠ 0 → ‖a H h‖ ≤ K / |(h : ℝ)|)
    (n : ℕ) (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ (n : ℝ) / 12) (α : ℝ) (H : ℕ)
    (hH : 1 ≤ H)
    (B : ℤ → ℝ)
    (hB : ∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → ∀ t : ℝ, ‖lambdaSum γ n y α h t‖ ≤ B h) :
    ‖truncatedSum a H γ n y α‖ ≤
      98 * K * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
        ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := by
  have hγ0 : 0 < γ := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hnhalf : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hnslack : 0 ≤ (n : ℝ) ^ (3 / 2 - γ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hBnn : ∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → 0 ≤ B h := fun h h0 hh =>
    (norm_nonneg _).trans (hB h h0 hh 0)
  unfold truncatedSum Decomp139.fourier
  have hswap : ∑ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
      (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0),
          a H h * eC (h * (-((p : ℝ) + 1) ^ γ)) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0),
          a H h * eC (h * (-(p : ℝ) ^ γ))) =
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0), a H h *
        ∑ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
          (eC (h * (-((p : ℝ) + 1) ^ γ)) - eC (h * (-(p : ℝ) ^ γ))) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun p _ => ?_))
    ring
  rw [hswap]
  have hterm : ∀ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0),
      ‖a H h * ∑ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
          (eC (h * (-((p : ℝ) + 1) ^ γ)) - eC (h * (-(p : ℝ) ^ γ)))‖ ≤
        K * (50 * B (-h) + 4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    have hne : h ≠ 0 := hh.2
    have hneg0 : -h ≠ 0 := neg_ne_zero.mpr hne
    have hnegle : |(-h)| ≤ (H : ℤ) := by
      rw [abs_neg]
      exact abs_le.mpr hh.1
    have habspos : 0 < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
    have hper := per_frequency_bound_short_priv γ hγ0 hγ1 n hn y hy0 hy α h (B (-h))
      (fun t => by
        have := hB (-h) hneg0 hnegle t
        simpa only [lambdaSum, subWindow] using this)
    rw [norm_mul]
    calc ‖a H h‖ * ‖∑ p ∈ windowPrimes n y, (psWeight γ p : ℂ) * eC (α * p) *
          (eC (h * (-((p : ℝ) + 1) ^ γ)) - eC (h * (-(p : ℝ) ^ γ)))‖
        ≤ (K / |(h : ℝ)|) * (|(h : ℝ)| * (50 * B (-h) +
            4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2))) :=
          mul_le_mul (ha H h hne) hper (norm_nonneg _) (div_nonneg hK0 habspos.le)
      _ = K * (50 * B (-h) + 4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
          field_simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    RouteS1Abel.sum_nonzero_Icc_eq H (fun h => B (-h)), Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card : ℝ) ≤
      2 * (H : ℝ) + 1 := by
    have hle : ((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card ≤
        (Finset.Icc (-(H : ℤ)) H).card := Finset.card_filter_le _ _
    have hcard2 : (Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hcard2] at hle
    exact_mod_cast hle
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hsumeq : ∑ k ∈ Finset.Icc 1 H, (B (-(k : ℤ)) + B (- -(k : ℤ))) =
      ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))) :=
    Finset.sum_congr rfl (fun k _ => by rw [neg_neg, add_comm])
  rw [hsumeq]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))) := by
    refine Finset.sum_nonneg (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : ℤ) ≠ 0 := by
      have : 1 ≤ k := hk.1
      exact_mod_cast (by omega : k ≠ 0)
    have hkH : |(k : ℤ)| ≤ (H : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hk.2
    have hkH' : |(-(k : ℤ))| ≤ (H : ℤ) := by rw [abs_neg]; exact hkH
    exact add_nonneg (hBnn _ hk0 hkH) (hBnn _ (neg_ne_zero.mpr hk0) hkH')
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpp : (((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card : ℝ) *
      (4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ 48 * ((H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have h3 : (((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card : ℝ) ≤
        3 * (H : ℝ) := by linarith
    have h4 : 4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      nlinarith
    calc _ ≤ 3 * (H : ℝ) * (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = 48 * ((H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
  have hU : 0 ≤ (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := mul_nonneg (by positivity) hnhalf
  have hinner : 50 * ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))) +
      (((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card : ℝ) *
        (4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
      98 * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
        ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := by
    nlinarith [hnslack, hU, hsum0, hpp]
  calc K * (50 * ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))) +
        (((Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => h ≠ 0)).card : ℝ) *
          (4 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2)))
      ≤ K * (98 * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
          ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))))) :=
        mul_le_mul_of_nonneg_left hinner hK0
    _ = _ := by ring

/-- PROVED. The statement of `Route1127EndpointS1.endpoint_partial_summation139_priv`, with
δ = (1 - songExponent)/2, so that on the endpoint range y is at most n/12 for large n. -/
theorem endpoint_partial_summation139_priv :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ a : ℕ → ℤ → ℂ,
        (∀ H : ℕ, ∀ h : ℤ, h ≠ 0 → ‖a H h‖ ≤ K / |(h : ℝ)|) →
        ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
          (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
          y ≤ (n : ℝ) / 3 → ∀ α : ℝ, ∀ H : ℕ, 1 ≤ H → ∀ B : ℤ → ℝ,
            (∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → ∀ t : ℝ, ‖lambdaSum γ n y α h t‖ ≤ B h) →
            ‖truncatedSum a H γ n y α‖ ≤
              C * K * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
                ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := by
  intro γ hγ hγ1
  have hθ := songExponent_mem hγ hγ1
  set δ : ℝ := (1 - songExponent γ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [hθ.2]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (12 : ℝ) ≤ (n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 12
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨δ, hδ0, 98, by norm_num, max 12 N, ?_⟩
  intro K hK a ha n hn y hyθ hyδ _ α H hH B hB
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by
    have : (12 : ℝ) ≤ n := by exact_mod_cast hn12
    linarith
  have hsplit : (n : ℝ) ^ (songExponent γ + δ) * (n : ℝ) ^ δ = n := by
    rw [← Real.rpow_add hn0, show songExponent γ + δ + δ = 1 by rw [hδ]; ring, Real.rpow_one]
  have hy12 : y ≤ (n : ℝ) / 12 := by
    have h12 := hN n hnN
    have hp : 0 < (n : ℝ) ^ (songExponent γ + δ) := Real.rpow_pos_of_pos hn0 _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (Real.rpow_nonneg hn0.le _) hyθ.le
  exact s1_lambda_reduction_short_priv γ hγ hγ1 K hK a ha n hn12 y hy0 hy12 α H hH B hB

/-- LEAF: Song 2020 pages 5 to 8, the Vaughan bounds for the von Mangoldt sums summed
over 1 ≤ |h| ≤ H, at H = ⌈n^(2-2γ) log^4 n⌉ on the endpoint range, with the saving
log^4 n in place of the printed n^ε, QUESTION Q139c. Class HARD. -/
theorem endpoint_lambda_sum139_priv :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
        y ≤ (n : ℝ) / 3 → ∀ α : ℝ, ∃ B : ℤ → ℝ,
          (∀ h : ℤ, h ≠ 0 →
            |h| ≤ (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℤ) →
            ∀ t : ℝ, ‖lambdaSum γ n y α h t‖ ≤ B h) ∧
          ∑ k ∈ Finset.Icc 1 ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊,
              (B k + B (-(k : ℤ))) ≤
            C * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨C, hC, NL, hU⟩ := Route773Discrepancy.lambda_uniform773 γ hγ hγ1
  have hθ := songExponent_mem hγ hγ1
  let δ : ℝ := (1 - songExponent γ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hθ.2]
  have hη : 0 < (1 - γ) / 10 := by linarith
  have h959 : 0 < (1 - γ) * 9 / 100 := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((_root_.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (12 : ℝ))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (((_root_.tendsto_rpow_atTop h959).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((400 / (1 - γ)) ^ 4))
  refine ⟨δ, hδ, 4 * |C|, max 3 (max N₁ (max N₂ NL)), ?_⟩
  intro n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hN1n, hN2n, hNLn⟩ : N₁ ≤ n ∧ N₂ ≤ n ∧ NL ≤ n := by
    have hA : max N₁ (max N₂ NL) ≤ n := le_trans (le_max_right _ _) hn
    have hB : max N₂ NL ≤ n := le_trans (le_max_right _ _) hA
    exact ⟨le_trans (le_max_left _ _) hA, le_trans (le_max_left _ _) hB,
      le_trans (le_max_right _ _) hB⟩
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((le_of_lt Real.exp_one_lt_d9).trans (by linarith : (2.7182818286 : ℝ) ≤ n))
  have hlog0 : 0 < Real.log (n : ℝ) := by linarith
  have hlog4 : Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ ((1 - γ) / 10) := by
    have habs := Repair591Margin.log_power_absorption591 (n : ℝ) ((1 - γ) / 100) hn1
      (by linarith)
    have hconst : (4 / ((1 - γ) / 100)) = 400 / (1 - γ) := by field_simp; ring
    rw [hconst] at habs
    have hlogpos : 0 < Real.log (n : ℝ) ^ 4 := pow_pos hlog0 4
    have hstep := (le_div_iff₀ hlogpos).mp habs
    have hnη : 0 < (n : ℝ) ^ ((1 - γ) / 100) := Real.rpow_pos_of_pos hn0 _
    have hmul := mul_le_mul_of_nonneg_right hstep hnη.le
    have hcancel : (n : ℝ) ^ (-((1 - γ) / 100)) * (n : ℝ) ^ ((1 - γ) / 100) = 1 := by
      rw [← Real.rpow_add hn0]
      norm_num
    calc Real.log (n : ℝ) ^ 4
        = ((n : ℝ) ^ (-((1 - γ) / 100)) * (n : ℝ) ^ ((1 - γ) / 100)) *
            Real.log (n : ℝ) ^ 4 := by rw [hcancel, one_mul]
      _ = ((n : ℝ) ^ (-((1 - γ) / 100)) * Real.log (n : ℝ) ^ 4) *
            (n : ℝ) ^ ((1 - γ) / 100) := by ring
      _ ≤ (400 / (1 - γ)) ^ 4 * (n : ℝ) ^ ((1 - γ) / 100) := hmul
      _ ≤ (n : ℝ) ^ ((1 - γ) * 9 / 100) * (n : ℝ) ^ ((1 - γ) / 100) :=
          mul_le_mul_of_nonneg_right (hN₂ n hN2n) (by positivity)
      _ = (n : ℝ) ^ ((1 - γ) / 10) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
  have hlog8 : Real.log (n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 - γ) / 3) := by
    have hsq : Real.log (n : ℝ) ^ 8 = (Real.log (n : ℝ) ^ 4) ^ 2 := by ring
    rw [hsq]
    calc (Real.log (n : ℝ) ^ 4) ^ 2 ≤ ((n : ℝ) ^ ((1 - γ) / 10)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (pow_pos hlog0 4)) hlog4 2
      _ = (n : ℝ) ^ ((1 - γ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          congr 1
          push_cast
          ring
      _ ≤ (n : ℝ) ^ ((1 - γ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy12 : y ≤ (n : ℝ) / 12 := by
    have hbig : (12 : ℝ) ≤ (n : ℝ) ^ δ := hN₁ n hN1n
    have h12 : (n : ℝ) ^ (songExponent γ + δ) ≤ (n : ℝ) / 12 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
      have hmono := mul_le_mul_of_nonneg_left hbig
        (Real.rpow_nonneg hn0.le (songExponent γ + δ))
      calc (n : ℝ) ^ (songExponent γ + δ) * 12
          = 12 * (n : ℝ) ^ (songExponent γ + δ) := by ring
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (songExponent γ + δ) := by
            simpa only [mul_comm] using hmono
        _ = n := by
            rw [← Real.rpow_add hn0,
              show δ + (songExponent γ + δ) = 1 by dsimp [δ]; ring, Real.rpow_one]
    linarith [hyδ]
  set L := Real.log (n : ℝ) with hL
  have hL1 : 1 ≤ L := by rw [hL]; exact hlog1
  have hLne : L ≠ 0 := by linarith
  set X : ℝ := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4 with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1.le (by linarith))
      (one_le_pow₀ hL1)
  have hXn : X ≤ (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
    rw [hX, hL]
    calc (n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4
        ≤ (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ ((1 - γ) / 10) :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
  have hH : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one hX0
    linarith
  have hceil : (⌈X⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (21 / 10 * (1 - γ)) :=
    hH.trans (mul_le_mul_of_nonneg_left hXn (by norm_num))
  set H : ℕ := ⌈X⌉₊ with hHdef
  set B : ℝ := |C| * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨fun _ => B, fun h hh hfreq t => ?_, ?_⟩
  · have hfreqR : |(h : ℝ)| ≤ (⌈X⌉₊ : ℝ) := by
      rw [hX]
      exact_mod_cast hfreq
    refine (hU n hNLn y hy hy12 α h hh (hfreqR.trans hceil) t).trans ?_
    have hstep : (n : ℝ) ^ (-(10 / 3) * (1 - γ)) ≤
        (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hlog0 8)]
      calc (n : ℝ) ^ (-(10 / 3) * (1 - γ)) * Real.log (n : ℝ) ^ 8
          ≤ (n : ℝ) ^ (-(10 / 3) * (1 - γ)) * (n : ℝ) ^ ((1 - γ) / 3) :=
            mul_le_mul_of_nonneg_left hlog8 (by positivity)
        _ = (n : ℝ) ^ (3 * γ - 3) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
    have hA : y * (n : ℝ) ^ (-(10 / 3) * (1 - γ)) ≤
        y * ((n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left hstep hy0.le
    calc C * (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ)))
        ≤ |C| * (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C)
            (mul_nonneg hy0.le (Real.rpow_nonneg hn0.le _))
      _ ≤ |C| * (y * ((n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8)) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg C)
      _ = B := by rw [hBdef]; ring
  · change (∑ _k ∈ Finset.Icc 1 H, (B + B)) ≤
      4 * |C| * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4)
    have hlog4ne : Real.log (n : ℝ) ^ 4 ≠ 0 := (pow_pos hlog0 4).ne'
    have hlog8ne : Real.log (n : ℝ) ^ 8 ≠ 0 := (pow_pos hlog0 8).ne'
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (H : ℝ) * (B + B) ≤ (2 * X) * (B + B) :=
          mul_le_mul_of_nonneg_right (by rw [hHdef]; exact hH) (add_nonneg hB0 hB0)
      _ = 4 * |C| * (y * ((n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3)) /
            Real.log (n : ℝ) ^ 4) := by
          rw [hBdef, hX, hL]
          field_simp
          ring
      _ = _ := by
          rw [← Real.rpow_add hn0, show 2 - 2 * γ + (3 * γ - 3) = γ - 1 by ring]



/-- LEAF: Song 2020 page 5, the S1 sum of the proof of Lemma 4 at the window endpoint,
as needed on page 9. Class HARD. For y between n^songExponent and
n^(songExponent + δ), and for every Fourier coefficient family with the Lemma 1 bound
K over |h|, the truncated sum at H = ⌈n^(2-2γ) log^4 n⌉ is at most
C K y n^(γ-1) / log^4 n. The paper bounds S1 only by the triangle inequality over h with
this coefficient bound, so the quantifier over all such families is the form the paper
uses; its own S1 bound carries n^ε, the loss named by QUESTION Q139c. -/
theorem endpoint_truncated139 :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ a : ℕ → ℤ → ℂ,
        (∀ H : ℕ, ∀ h : ℤ, h ≠ 0 → ‖a H h‖ ≤ K / |(h : ℝ)|) →
        ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
          (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
          y ≤ (n : ℝ) / 3 → ∀ α : ℝ,
            ‖truncatedSum a ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ γ n y α‖ ≤
              C * K * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by

  intro γ hγ hγ1
  obtain ⟨δ₁, hδ₁, Cp, hCp, N₁, hP⟩ := endpoint_partial_summation139_priv γ hγ hγ1
  obtain ⟨δ₂, hδ₂, CL, N₂, hL⟩ := endpoint_lambda_sum139_priv γ hγ hγ1
  set c1 : ℝ := (4 / ((32 - 29 * γ) / 8)) ^ 4
  set c2 : ℝ := 2 * (64 / (24 - 21 * γ)) ^ 4 * (64 / (24 - 21 * γ)) ^ 4
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Cp * (c1 + c2 + CL), max 3 (max N₁ N₂), ?_⟩
  intro K hK a ha n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hn1 : (1 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((le_of_lt Real.exp_one_lt_d9).trans (by linarith : (2.7182818286 : ℝ) ≤ (n : ℝ)))
  have hy1 : y < (n : ℝ) ^ (songExponent γ + δ₁) :=
    hyδ.trans_le (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith [min_le_left δ₁ δ₂]))
  have hy2 : y < (n : ℝ) ^ (songExponent γ + δ₂) :=
    hyδ.trans_le (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith [min_le_right δ₁ δ₂]))
  set T := y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4 with hT
  set H := ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ with hH
  have hH1 : 1 ≤ H := by
    have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1.le (by linarith))
        (one_le_pow₀ hlog1)
    have : (1 : ℝ) ≤ (H : ℝ) := by rw [hH]; exact hX1.trans (Nat.le_ceil _)
    exact_mod_cast this
  obtain ⟨B, hB, hBsum⟩ := hL n (by omega) y hy hy2 hy3 α
  have hmain := hP K hK a ha n (by omega) y hy hy1 hy3 α H hH1 B hB
  have e1 : (n : ℝ) ^ (3 / 2 - γ) ≤ c1 * T :=
    characteristic_error_le_target_priv γ hγ1 n y hn1 hy
  have e2 : (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ c2 * T :=
    endpoint_error_le_target_priv γ hγ1 n y hne hy
  have hK0 : 0 ≤ K := by linarith
  calc ‖truncatedSum a ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ γ n y α‖
      ≤ Cp * K * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
          ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := hmain
    _ ≤ Cp * K * (c1 * T + c2 * T + CL * T) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCp hK0)
        linarith
    _ = Cp * (c1 + c2 + CL) * K * T := by ring

/-- PROVED. A power n^a is below the target y n^(γ-1) / log^4 n whenever y exceeds
n^songExponent with a margin η above zero. -/
theorem power_le_target (γ a η : ℝ) (n : ℕ) (y : ℝ) (hn : 1 < (n : ℝ)) (hη : 0 < η)
    (ha : a = songExponent γ + γ - 1 - η) (hy : (n : ℝ) ^ songExponent γ < y) :
    (n : ℝ) ^ a ≤ (4 / η) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsplit : (n : ℝ) ^ a =
      (n : ℝ) ^ (γ - 1) * (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (-η) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ha]
    congr 1
    ring
  have habs := LeanLab.Song2020.Repair591Margin.log_power_absorption591 (n : ℝ) η hn hη
  have hE : 0 ≤ (n : ℝ) ^ (γ - 1) := Real.rpow_nonneg hn0.le _
  have hN : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
  rw [hsplit]
  calc (n : ℝ) ^ (γ - 1) * (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (-η)
      ≤ (n : ℝ) ^ (γ - 1) * y * ((4 / η) ^ 4 / Real.log (n : ℝ) ^ 4) := by
        apply mul_le_mul _ habs hN (mul_nonneg hE ((Real.rpow_nonneg hn0.le _).trans hy.le))
        exact mul_le_mul_of_nonneg_left hy.le hE
    _ = _ := by ring

/-- PROVED. Page 4: the floor characteristic error n^(3/2-γ) is below the target on the
whole window, by the margin (32 - 29γ)/8 of songExponent over 5/2 - 2γ. -/
theorem characteristic_error_le_target (γ : ℝ) (hγ1 : γ < 1) (n : ℕ) (y : ℝ)
    (hn : 1 < (n : ℝ)) (hy : (n : ℝ) ^ songExponent γ < y) :
    (n : ℝ) ^ (3 / 2 - γ) ≤
      (4 / ((32 - 29 * γ) / 8)) ^ 4 * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) :=
  power_le_target γ _ _ n y hn (by linarith) (by unfold songExponent; ring) hy

/-- PROVED. Page 5: at H = ⌈n^(2-2γ) log^4 n⌉ the S2 budget is below the target on the
whole window. The term y n^(1-γ) / H is at most the target exactly, and the term
H^(1/2) n^(1-γ/2) is absorbed by the margin (28 - 25γ)/8 of songExponent over
3 - 5γ/2. -/
theorem tail_le_target (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) (n : ℕ) (y : ℝ)
    (hn : Real.exp 1 ≤ (n : ℝ)) (hy : (n : ℝ) ^ songExponent γ < y) :
    1 ≤ ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ ∧
    tailBudget γ n y (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℕ) ≤
      (2 * (64 / (28 - 25 * γ)) ^ 2 * (64 / (28 - 25 * γ)) ^ 4 + 1) *
        (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  set m : ℝ := (28 - 25 * γ) / 8 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hn1 : (1 : ℝ) < n := lt_of_lt_of_le he1 hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hn
  have hL0 : 0 < L := by linarith
  set P := (n : ℝ) ^ (1 - γ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hn1.le (by linarith)
  have hX : (n : ℝ) ^ (2 - 2 * γ) = P ^ 2 := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
  set X := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4 with hXdef
  have hX1 : 1 ≤ X := by
    rw [hXdef, hX]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hL1)
  set H := ⌈X⌉₊ with hH
  have hHX : X ≤ (H : ℝ) := Nat.le_ceil X
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := hX1.trans hHX
    exact_mod_cast this
  have hHle : (H : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    rw [← hH] at this; linarith
  refine ⟨hH1, ?_⟩
  have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos hn0 _) hy
  set T := y * (n : ℝ) ^ (γ - 1) / L ^ 4 with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hHpos : (0 : ℝ) < H := by linarith
  -- second term of the S2 budget
  have h2 : (H : ℝ)⁻¹ * y * (n : ℝ) ^ (1 - γ) ≤ T := by
    have hEP : (n : ℝ) ^ (γ - 1) * P = 1 := by
      rw [hP, ← Real.rpow_add hn0]; simp
    have hXpos : 0 < X := by linarith
    calc (H : ℝ)⁻¹ * y * (n : ℝ) ^ (1 - γ) ≤ X⁻¹ * y * P := by
          rw [← hP]
          apply mul_le_mul_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ P)
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hXpos hHX) hy0.le
      _ = T := by
          rw [hT, hXdef, hX]
          have hE : (n : ℝ) ^ (γ - 1) = P⁻¹ := by
            exact eq_inv_of_mul_eq_one_left hEP
          rw [hE]
          field_simp
  -- first term of the S2 budget
  have hsq : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * P * L ^ 2 := by
    have hZ : (H : ℝ) ≤ (2 * P * L ^ 2) ^ 2 := by
      calc (H : ℝ) ≤ 2 * X := hHle
        _ ≤ 4 * X := by linarith
        _ = (2 * P * L ^ 2) ^ 2 := by rw [hXdef, hX]; ring
    calc (H : ℝ) ^ ((1 : ℝ) / 2) ≤ ((2 * P * L ^ 2) ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hHpos.le hZ (by norm_num)
      _ = 2 * P * L ^ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hlog2 : L ^ 2 ≤ (8 / m) ^ 2 * (n : ℝ) ^ (m / 2) := by
    have h := Real.log_le_rpow_div hn0.le (by positivity : 0 < m / 4)
    rw [← hL] at h
    have hpow : L ^ 2 ≤ ((n : ℝ) ^ (m / 4) / (m / 4)) ^ 2 := by gcongr
    have hr : ((n : ℝ) ^ (m / 4)) ^ 2 = (n : ℝ) ^ (m / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    calc L ^ 2 ≤ ((n : ℝ) ^ (m / 4) / (m / 4)) ^ 2 := hpow
      _ = (8 / m) ^ 2 * (n : ℝ) ^ (m / 2) / 4 := by
          rw [div_pow, hr]; field_simp; ring
      _ ≤ (8 / m) ^ 2 * (n : ℝ) ^ (m / 2) := by
          have : 0 ≤ (8 / m) ^ 2 * (n : ℝ) ^ (m / 2) := by positivity
          linarith
  have hpowT : (n : ℝ) ^ (2 - 3 * γ / 2 + m / 2) ≤ (4 / (m / 2)) ^ 4 * T :=
    power_le_target γ _ _ n y hn1 (by positivity) (by rw [hm]; unfold songExponent; ring) hy
  have h1 : (H : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - γ / 2) ≤
      2 * (8 / m) ^ 2 * (4 / (m / 2)) ^ 4 * T := by
    have hcomb : P * (n : ℝ) ^ (m / 2) * (n : ℝ) ^ (1 - γ / 2) =
        (n : ℝ) ^ (2 - 3 * γ / 2 + m / 2) := by
      rw [hP, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
    have hN : 0 ≤ (n : ℝ) ^ (1 - γ / 2) := Real.rpow_nonneg hn0.le _
    calc (H : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - γ / 2)
        ≤ (2 * P * L ^ 2) * (n : ℝ) ^ (1 - γ / 2) := mul_le_mul_of_nonneg_right hsq hN
      _ ≤ (2 * P * ((8 / m) ^ 2 * (n : ℝ) ^ (m / 2))) * (n : ℝ) ^ (1 - γ / 2) := by
          gcongr
      _ = 2 * (8 / m) ^ 2 * (n : ℝ) ^ (2 - 3 * γ / 2 + m / 2) := by
          rw [← hcomb]; ring
      _ ≤ 2 * (8 / m) ^ 2 * ((4 / (m / 2)) ^ 4 * T) := by gcongr
      _ = _ := by ring
  have hc1 : (8 / m) = 64 / (28 - 25 * γ) := by rw [hm]; field_simp; norm_num
  have hc2 : 4 / (m / 2) = 64 / (28 - 25 * γ) := by rw [hm]; field_simp; ring
  unfold tailBudget
  calc (H : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - γ / 2) + (H : ℝ)⁻¹ * y * (n : ℝ) ^ (1 - γ)
      ≤ 2 * (8 / m) ^ 2 * (4 / (m / 2)) ^ 4 * T + T := add_le_add h1 h2
    _ = _ := by rw [hc1, hc2]; ring

/-- CONDITIONAL ON `endpoint_truncated139`. The exact statement of
`SplitLogTransfer139.endpoint_discrepancy139`: page 4 floor characteristic, page 5
Fourier truncation at H = ⌈n^(2-2γ) log^4 n⌉, and the S1 LEAF. -/
theorem endpoint_discrepancy139_of_leaf :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
        y ≤ (n : ℝ) / 3 → ∀ α : ℝ,
          ‖fS γ n y α - gS n y α‖ ≤
            C * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, CL, NL, hL⟩ := endpoint_truncated139 γ hγ hγ1
  obtain ⟨a, K, hK, ha, CF, hCF, NF, hF⟩ := fourier_approximation γ hγ hγ1
  obtain ⟨CC, hCC, NC, hC⟩ := characteristic_reduction γ hγ hγ1
  set c1 : ℝ := (4 / ((32 - 29 * γ) / 8)) ^ 4
  set c2 : ℝ := 2 * (64 / (28 - 25 * γ)) ^ 2 * (64 / (28 - 25 * γ)) ^ 4 + 1
  refine ⟨δ, hδ, CC * c1 + CF * c2 + CL * K, max 3 (max NL (max NF NC)), ?_⟩
  intro n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hn1 : (1 : ℝ) < n := by linarith
  set T := y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4 with hT
  obtain ⟨hH1, htail⟩ := tail_le_target γ hγ hγ1 n y hne hy
  set H := ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ with hH
  have e1 : ‖fS γ n y α - gS n y α - sawSum γ n y α‖ ≤ CC * (c1 * T) :=
    (hC n (by omega) y hy hy3 α).trans
      (mul_le_mul_of_nonneg_left (characteristic_error_le_target γ hγ1 n y hn1 hy) hCC)
  have e2 : ‖sawSum γ n y α - truncatedSum a H γ n y α‖ ≤ CF * (c2 * T) :=
    (hF n (by omega) y hy hy3 H hH1 α).trans (mul_le_mul_of_nonneg_left htail hCF)
  have e3 : ‖truncatedSum a H γ n y α‖ ≤ CL * K * T :=
    hL K hK a ha n (by omega) y hy hyδ hy3 α
  have hsplit : fS γ n y α - gS n y α =
      (fS γ n y α - gS n y α - sawSum γ n y α) +
      (sawSum γ n y α - truncatedSum a H γ n y α) + truncatedSum a H γ n y α := by ring
  rw [hsplit]
  calc _ ≤ ‖fS γ n y α - gS n y α - sawSum γ n y α‖ +
        ‖sawSum γ n y α - truncatedSum a H γ n y α‖ + ‖truncatedSum a H γ n y α‖ :=
        by
          have h1 := norm_add_le (fS γ n y α - gS n y α - sawSum γ n y α +
            (sawSum γ n y α - truncatedSum a H γ n y α)) (truncatedSum a H γ n y α)
          have h2 := norm_add_le (fS γ n y α - gS n y α - sawSum γ n y α)
            (sawSum γ n y α - truncatedSum a H γ n y α)
          linarith
    _ ≤ CC * (c1 * T) + CF * (c2 * T) + CL * K * T := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

/-- CONDITIONAL ON `endpoint_truncated139` and Lemma 4. The exact statement of
`Decomp139b.logarithmic_transfer139`, page 9, assembled as in
`SplitLogTransfer139.logarithmic_transfer139_split` with the endpoint LEAF replaced by
`endpoint_discrepancy139_of_leaf`. -/
theorem logarithmic_transfer139_of_leaf (H4 : Lemma4) :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
        ∃ D : ℝ, 0 ≤ D ∧ (∀ α : ℝ, ‖fS γ n y α - gS n y α‖ ≤ D) ∧
          2 * D * ((∫ α in (0 : ℝ)..1, ‖fS γ n y α‖ ^ 2) +
            (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2)) ≤
              C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, CL, NL, hL⟩ := endpoint_discrepancy139_of_leaf γ hγ hγ1
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := SplitLogTransfer139.endpoint_transfer139 γ hγ hγ1 δ CL NL hL
  obtain ⟨C₂, hC₂, N₂, h₂⟩ :=
    Repair591Margin.logarithmic_transfer_with_margin591 H4 γ hγ hγ1 δ hδ
  refine ⟨max C₁ C₂, max 1 (max N₁ N₂), ?_⟩
  intro n hn y hy hy3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hR : 0 ≤ y ^ 2 / Real.log (n : ℝ) ^ 4 :=
    div_nonneg (sq_nonneg y) (pow_nonneg (Real.log_nonneg hn1) 4)
  by_cases hyδ : y < (n : ℝ) ^ (songExponent γ + δ)
  · obtain ⟨D, hD0, hD, hb⟩ := h₁ n (by omega) y hy hyδ hy3
    exact ⟨D, hD0, hD, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)⟩
  · obtain ⟨D, hD0, hD, hb⟩ := h₂ n (by omega) y (not_lt.mp hyδ) hy3
    exact ⟨D, hD0, hD, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)⟩

end

end LeanLab.Song2020.Route1127EndpointSaw

#print axioms LeanLab.Song2020.Route1127EndpointSaw.endpoint_truncated139
#print axioms LeanLab.Song2020.Route1127EndpointSaw.power_le_target
#print axioms LeanLab.Song2020.Route1127EndpointSaw.characteristic_error_le_target
#print axioms LeanLab.Song2020.Route1127EndpointSaw.tail_le_target
#print axioms LeanLab.Song2020.Route1127EndpointSaw.endpoint_discrepancy139_of_leaf
#print axioms LeanLab.Song2020.Route1127EndpointSaw.logarithmic_transfer139_of_leaf
