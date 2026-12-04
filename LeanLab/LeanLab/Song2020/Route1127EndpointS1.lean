/-
AI wrote the Lean code. CLOUD S1 ROUTE BURST burst-20261127.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, proof of Lemma 4, pages 5 to 8.
Route step of `Route1127EndpointSaw.endpoint_truncated139`, stacked on that file.

The S1 sum of page 5 is reduced by partial summation to the von Mangoldt sums
`lambdaSum`, sums of Lambda of x times e of alpha x plus h x to the gamma over initial
segments of the window, plus the prime power and endpoint errors n^(3/2-γ) and
H n^(1/2). The lab form `Decomp139.s1_lambda_reduction` of that step carries a factor
n^ε on the h sum, needed only when y is close to n/3; on the endpoint range y is a
power of n below 1 and the paper's reduction has no such loss. This file splits
`endpoint_truncated139` into two LEAF pieces:
- `endpoint_partial_summation139`, MEDIUM: the page 5 reduction on the endpoint
  range without the n^ε factor.
- `endpoint_lambda_sum139`, HARD: the sum over 1 ≤ |h| ≤ H of the uniform bounds for
  the von Mangoldt sums, pages 5 to 8, with the saving log^4 n at the endpoint.
PROVED here: the error H n^(1/2) at H = ⌈n^(2-2γ) log^4 n⌉ is below the target on the
whole window, by the margin (24 - 21γ)/8 of songExponent over 7/2 - 3γ, and the exact
statement of `endpoint_truncated139` follows from the two LEAF pieces.
Step p3 of the same burst: endpoint_partial_summation139 is now PROVED in
Route1127EndpointPS.lean, so endpoint_truncated139 rests on endpoint_lambda_sum139 alone.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Route1127EndpointSaw
import LeanLab.Song2020.Route1127EndpointPS
import LeanLab.Song2020.Route773Discrepancy

namespace LeanLab.Song2020.Route1127EndpointS1

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139
open LeanLab.Song2020.Route1127EndpointSaw

noncomputable section

/-- PROVED, formerly LEAF MEDIUM, CLOUD S1 burst-20261127 p3, by
`Route1127EndpointPS.endpoint_partial_summation139_proved`. Song 2020 page 5, partial
summation from S1 to the von Mangoldt sums, on the endpoint range. This is
`Decomp139.s1_lambda_reduction` without its factor n^ε, which that proof needs only for
y close to n/3. -/
theorem endpoint_partial_summation139 :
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
  exact Route1127EndpointPS.endpoint_partial_summation139_proved

/-- LEAF: Song 2020 pages 5 to 8, the Vaughan bounds for the von Mangoldt sums summed
over 1 ≤ |h| ≤ H, at H = ⌈n^(2-2γ) log^4 n⌉ on the endpoint range, with the saving
log^4 n in place of the printed n^ε, QUESTION Q139c. Class HARD. -/
theorem endpoint_lambda_sum139 :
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

/-- PROVED. At H = ⌈n^(2-2γ) log^4 n⌉ the endpoint error H n^(1/2) of the page 5 partial
summation is below the target on the whole window, by the margin (24 - 21γ)/8 of
songExponent over 7/2 - 3γ. -/
theorem endpoint_error_le_target (γ : ℝ) (hγ1 : γ < 1) (n : ℕ) (y : ℝ)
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
    power_le_target γ _ _ n y hn1 (by positivity) (by rw [hm]; unfold songExponent; ring) hy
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

/-- CONDITIONAL ON `endpoint_partial_summation139` and `endpoint_lambda_sum139`. The
exact statement of `Route1127EndpointSaw.endpoint_truncated139`. -/
theorem endpoint_truncated139_of_leaves :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ a : ℕ → ℤ → ℂ,
        (∀ H : ℕ, ∀ h : ℤ, h ≠ 0 → ‖a H h‖ ≤ K / |(h : ℝ)|) →
        ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
          (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
          y ≤ (n : ℝ) / 3 → ∀ α : ℝ,
            ‖truncatedSum a ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ γ n y α‖ ≤
              C * K * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨δ₁, hδ₁, Cp, hCp, N₁, hP⟩ := endpoint_partial_summation139 γ hγ hγ1
  obtain ⟨δ₂, hδ₂, CL, N₂, hL⟩ := endpoint_lambda_sum139 γ hγ hγ1
  set c1 : ℝ := (4 / ((32 - 29 * γ) / 8)) ^ 4
  set c2 : ℝ := 2 * (64 / (24 - 21 * γ)) ^ 4 * (64 / (24 - 21 * γ)) ^ 4
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Cp * (c1 + c2 + CL), max 3 (max N₁ N₂), ?_⟩
  intro K hK a ha n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hn1 : (1 : ℝ) < n := by linarith
  have hy1 : y < (n : ℝ) ^ (songExponent γ + δ₁) :=
    hyδ.trans_le (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith [min_le_left δ₁ δ₂]))
  have hy2 : y < (n : ℝ) ^ (songExponent γ + δ₂) :=
    hyδ.trans_le (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith [min_le_right δ₁ δ₂]))
  set T := y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4 with hT
  have hH1 := (tail_le_target γ hγ hγ1 n y hne hy).1
  set H := ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ with hH
  obtain ⟨B, hB, hBsum⟩ := hL n (by omega) y hy hy2 hy3 α
  have hmain := hP K hK a ha n (by omega) y hy hy1 hy3 α H hH1 B hB
  have e1 : (n : ℝ) ^ (3 / 2 - γ) ≤ c1 * T := characteristic_error_le_target γ hγ1 n y hn1 hy
  have e2 : (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ c2 * T :=
    endpoint_error_le_target γ hγ1 n y hne hy
  have hK0 : 0 ≤ K := by linarith
  calc ‖truncatedSum a H γ n y α‖
      ≤ Cp * K * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
          ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := hmain
    _ ≤ Cp * K * (c1 * T + c2 * T + CL * T) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCp hK0)
        linarith
    _ = Cp * (c1 + c2 + CL) * K * T := by ring

end

end LeanLab.Song2020.Route1127EndpointS1

#print axioms LeanLab.Song2020.Route1127EndpointS1.endpoint_partial_summation139
#print axioms LeanLab.Song2020.Route1127EndpointS1.endpoint_lambda_sum139
#print axioms LeanLab.Song2020.Route1127EndpointS1.endpoint_error_le_target
#print axioms LeanLab.Song2020.Route1127EndpointS1.endpoint_truncated139_of_leaves
