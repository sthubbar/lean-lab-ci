/-
AI wrote the Lean code. CLOUD S1 ROUTE BURST burst-20261127, step p3.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, printed page 5, from "For S1, we first
observe" to "We have shown so far", on the endpoint range of the window.

This file proves the statement of the LEAF
`Route1127EndpointS1.endpoint_partial_summation139`: the page 5 partial summation from S1 to
the von Mangoldt sums without the factor n^ε of `Decomp139.s1_lambda_reduction`. The proof
reuses the weight bounds of RouteS1Weight and the partial summation and prime power steps of
RouteS1Abel, as in RouteS1Lambda. The only change is the total variation step: on the
endpoint range y is at most n/12, so every x of the window is at least n/4 and the sum of
1/x over the window is at most 1, in place of the bound 1 + log n of
`RouteS1Abel.sum_window_inv_le` that forces n^ε when y is close to n/3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Route1127EndpointSaw

namespace LeanLab.Song2020.Route1127EndpointPS

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139
open scoped Classical

noncomputable section

/-- Song 2020, page 5, the total variation step on a short window: for n at least 12 and
y at most n/12, the sum of 1/x over the window |x - n/3| < y is at most 1. -/
theorem sum_window_inv_le_one (n : ℕ) (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y)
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
theorem norm_sum_windowPrimes_le_short (n : ℕ) (hn : 12 ≤ n) (y : ℝ) (hy0 : 0 ≤ y)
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
      _ ≤ V * 1 := mul_le_mul_of_nonneg_left (sum_window_inv_le_one n hn y hy0 hy) hV0
      _ = V := mul_one V
  · refine RouteS1Abel.norm_sum_properPrimePow_le n hn1 y hy3 (fun x => G x * E x) P
      (fun x => ?_)
    rw [norm_mul]
    calc ‖G x‖ * ‖E x‖ ≤ ‖G x‖ * 1 := mul_le_mul_of_nonneg_left (hE x) (norm_nonneg _)
      _ ≤ P := by rw [mul_one]; exact hP x

/-- Song 2020, page 5, one frequency h on a short window: as in RouteS1Lambda, with the
total variation factor 1 in place of 1 + log n. -/
theorem per_frequency_bound_short (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ)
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
  have hmain := norm_sum_windowPrimes_le_short n hn y hy0 hy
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
theorem s1_lambda_reduction_short (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) (K : ℝ)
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
    have hper := per_frequency_bound_short γ hγ0 hγ1 n hn y hy0 hy α h (B (-h))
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

/-- PROVED. The statement of `Route1127EndpointS1.endpoint_partial_summation139`, with
δ = (1 - songExponent)/2, so that on the endpoint range y is at most n/12 for large n. -/
theorem endpoint_partial_summation139_proved :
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
  exact s1_lambda_reduction_short γ hγ hγ1 K hK a ha n hn12 y hy0 hy12 α H hH B hB

end

end LeanLab.Song2020.Route1127EndpointPS

#print axioms LeanLab.Song2020.Route1127EndpointPS.sum_window_inv_le_one
#print axioms LeanLab.Song2020.Route1127EndpointPS.norm_sum_windowPrimes_le_short
#print axioms LeanLab.Song2020.Route1127EndpointPS.per_frequency_bound_short
#print axioms LeanLab.Song2020.Route1127EndpointPS.s1_lambda_reduction_short
#print axioms LeanLab.Song2020.Route1127EndpointPS.endpoint_partial_summation139_proved
