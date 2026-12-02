/-
AI wrote the Lean code. CODEX task773.
Source: https://arxiv.org/pdf/2012.06322v1, pages 4 to 9.
Proofs of the exact types of the earlier endpoint declarations using the larger
factor estimate. The source files that introduced those declarations stay sealed.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Route1127EndpointLambda
import LeanLab.Song2020.Flag1734

namespace LeanLab.Song2020.Route773Endpoint

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139
open LeanLab.Song2020.Route1127EndpointSaw
open LeanLab.Song2020.Route773Discrepancy

noncomputable section

/-- Pages 2 and 5. A positive margin below exponent one still leaves the endpoint
range inside the short window for all sufficiently large n. -/
theorem endpoint_width773 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (songExponent γ + δ) ≤ (n : ℝ) / 12 := by
  let δ := (1 - songExponent γ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [(songExponent_mem hγ hγ1).2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((_root_.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (12 : ℝ))
  refine ⟨δ, hδ, max 1 N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : (n : ℝ) ^ (songExponent γ + δ) * (n : ℝ) ^ δ = n := by
    rw [← Real.rpow_add hn0, show songExponent γ + δ + δ = 1 by dsimp [δ]; ring, Real.rpow_one]
  have hbig : (12 : ℝ) ≤ (n : ℝ) ^ δ := hN n (by omega)
  linarith [mul_le_mul_of_nonneg_left hbig
    (Real.rpow_nonneg hn0.le (songExponent γ + δ))]

/-- Pages 5 to 8. The uniform endpoint frequency estimate at the earlier cutoff
with the eighth power of the logarithm. -/
theorem endpoint_lambda_uniform773 : type_of% @Route1127EndpointLambda.endpoint_lambda_uniform139 := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, Nw, hw⟩ := endpoint_width773 γ hγ hγ1
  obtain ⟨C, hC, N, hLambda⟩ := lambda_uniform773 γ hγ hγ1
  let η := (1 - γ) / 10
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨NL, hL⟩ := Flag1734.log_pow_four_le_rpow η hη
  refine ⟨δ, hδ, C, max 2 (max Nw (max N NL)), ?_⟩
  intro n hn y hy hyδ _ α h hh hfreq t
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy12 := hyδ.le.trans (hw n (by omega))
  let X := (n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4
  have hlog4 := hL n (by omega)
  have hX : X ≤ (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
    calc
      _ ≤ (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hn0, show 2 - 2 * γ + η = 21 / 10 * (1 - γ) by dsimp [η]; ring]
  have hceil : (⌈X⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X by dsimp [X]; positivity)
    have := Real.one_le_rpow hn1.le (show 0 ≤ 21 / 10 * (1 - γ) by linarith)
    linarith
  have hfreqR : |(h : ℝ)| ≤ (⌈X⌉₊ : ℝ) := by
    dsimp [X]
    exact_mod_cast hfreq
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog8 : Real.log (n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 - γ) / 3) := by
    calc
      _ = (Real.log (n : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ η) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (η * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1.le (by dsimp [η]; linarith)
  refine (hLambda n (by omega) y hy hy12 α h hh (hfreqR.trans hceil) t).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ))) * (n : ℝ) ^ ((1 - γ) / 3) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hn0,
        show -(10 / 3 : ℝ) * (1 - γ) + (1 - γ) / 3 = 3 * γ - 3 by ring]

/-- Pages 5 to 8. Sum the earlier endpoint frequency estimate at the same cutoff. -/
theorem endpoint_lambda_sum773 : type_of% @Route1127EndpointS1.endpoint_lambda_sum139 := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, C, N, hU⟩ := endpoint_lambda_uniform773 γ hγ hγ1
  refine ⟨δ, hδ, 4 * |C|, max 3 N, ?_⟩
  intro n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_of_lt Real.exp_one_lt_d9).trans (by linarith : (2.7182818286 : ℝ) ≤ n))
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  let L := Real.log (n : ℝ)
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hlog1
  let X := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4
  let H := ⌈X⌉₊
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by linarith)) (one_le_pow₀ hlog1)
  have hH : (H : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
    change (H : ℝ) < X + 1 at this
    linarith
  let B := |C| * (y * (n : ℝ) ^ (3 * γ - 3) / L ^ 8)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨fun _ => B, fun h hh hH' t => ?_, ?_⟩
  · exact (hU n (by omega) y hy hyδ hy3 α h hh hH' t).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · change (∑ _ ∈ Finset.Icc 1 H, (B + B)) ≤ 4 * |C| * (y * (n : ℝ) ^ (γ - 1) / L ^ 4)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc
      _ ≤ (2 * X) * (B + B) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = 4 * |C| * (y * ((n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3)) / L ^ 4) := by
        dsimp [B, X]
        field_simp
        ring
      _ = _ := by rw [← Real.rpow_add hn0, show 2 - 2 * γ + (3 * γ - 3) = γ - 1 by ring]

/-- Pages 4 to 8. The earlier endpoint bound for the truncated sawtooth sum,
using its exact coefficient premise and its exact Fourier cutoff. -/
theorem endpoint_truncated773 : type_of% @Route1127EndpointSaw.endpoint_truncated139 := by
  intro γ hγ hγ1
  obtain ⟨δ₁, hδ₁, Cp, hCp, N₁, hP⟩ := Route1127EndpointS1.endpoint_partial_summation139 γ hγ hγ1
  obtain ⟨δ₂, hδ₂, CL, N₂, hS⟩ := endpoint_lambda_sum773 γ hγ hγ1
  let c₁ := (4 / ((32 - 29 * γ) / 8)) ^ 4
  let c₂ := 2 * (64 / (24 - 21 * γ)) ^ 4 * (64 / (24 - 21 * γ)) ^ 4
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Cp * (c₁ + c₂ + CL), max 3 (max N₁ N₂), ?_⟩
  intro K hK a ha n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := (le_of_lt Real.exp_one_lt_d9).trans (by linarith : (2.7182818286 : ℝ) ≤ n)
  have hn1 : (1 : ℝ) < n := by linarith
  have hcut (d : ℝ) (hd : min δ₁ δ₂ ≤ d) : y < (n : ℝ) ^ (songExponent γ + d) :=
    hyδ.trans_le (Real.rpow_le_rpow_of_exponent_le hn1.le (add_le_add le_rfl hd))
  let H := ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊
  let T := y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4
  have hH : 1 ≤ H := (tail_le_target γ hγ hγ1 n y hne hy).1
  obtain ⟨B, hB, hsum⟩ := hS n (by omega) y hy (hcut δ₂ (min_le_right _ _)) hy3 α
  have hmain := hP K hK a ha n (by omega) y hy (hcut δ₁ (min_le_left _ _)) hy3 α H hH B hB
  have h₁ : (n : ℝ) ^ (3 / 2 - γ) ≤ c₁ * T := characteristic_error_le_target γ hγ1 n y hn1 hy
  have h₂ : (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ c₂ * T :=
    Route1127EndpointS1.endpoint_error_le_target γ hγ1 n y hne hy
  have hK0 : 0 ≤ K := by linarith
  calc
    _ ≤ Cp * K * ((n : ℝ) ^ (3 / 2 - γ) + (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) +
        ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ)))) := hmain
    _ ≤ Cp * K * (c₁ * T + c₂ * T + CL * T) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) hsum) (mul_nonneg hCp hK0)
    _ = _ := by change _ = Cp * (c₁ + c₂ + CL) * K * T; ring

/-- Pages 4 and 9. The exact statement of the earlier endpoint discrepancy bound. -/
theorem endpoint_discrepancy773 : type_of% @SplitLogTransfer139.endpoint_discrepancy139 := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, Nw, hw⟩ := endpoint_width773 γ hγ hγ1
  obtain ⟨C, hC, Ns, hs⟩ := discrepancy_short773 γ hγ hγ1
  let η := (1 - γ) / 10
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨δ, hδ, C * (4 / η) ^ 4, max 2 (max Ns Nw), ?_⟩
  intro n hn y hy hyδ _ α
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy12 := hyδ.le.trans (hw n (by omega))
  have hlog := Repair591Margin.log_power_absorption591 (n : ℝ) η hn1 hη
  calc
    _ ≤ C * (y * (n : ℝ) ^ (γ - 1 - η)) := hs n (by omega) y hy hy12 α
    _ = C * (y * (n : ℝ) ^ (γ - 1) * (n : ℝ) ^ (-η)) := by
      rw [sub_eq_add_neg (γ - 1), Real.rpow_add hn0, mul_assoc y]
    _ ≤ C * (y * (n : ℝ) ^ (γ - 1) * ((4 / η) ^ 4 / Real.log (n : ℝ) ^ 4)) := by gcongr
    _ = _ := by ring

end

end LeanLab.Song2020.Route773Endpoint

#print axioms LeanLab.Song2020.Route773Endpoint.endpoint_width773
#print axioms LeanLab.Song2020.Route773Endpoint.endpoint_lambda_uniform773
#print axioms LeanLab.Song2020.Route773Endpoint.endpoint_lambda_sum773
#print axioms LeanLab.Song2020.Route773Endpoint.endpoint_truncated773
#print axioms LeanLab.Song2020.Route773Endpoint.endpoint_discrepancy773
