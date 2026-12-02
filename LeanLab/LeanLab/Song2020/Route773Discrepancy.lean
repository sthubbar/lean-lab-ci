/-
AI wrote the Lean code. CODEX task773.
Source: https://arxiv.org/pdf/2012.06322v1, printed pages 4 to 8.
The larger factor Type II estimate gives a power saving for the discrepancy on
windows with y at most n over twelve, including the exact lower power threshold.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Route773Vaughan

namespace LeanLab.Song2020.Route773Discrepancy

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139

noncomputable section

/-- Page 8 with the larger factor Type II bound. The von Mangoldt sum has a
positive power margin up to twice the power used for the Fourier cutoff. -/
theorem lambda_uniform773 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 12 →
      ∀ α : ℝ, ∀ h : ℤ, h ≠ 0 → |(h : ℝ)| ≤ 2 * (n : ℝ) ^ (21 / 10 * (1 - γ)) →
      ∀ t : ℝ, ‖lambdaSum γ n y α h t‖ ≤ C * (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ))) := by
  let ε := (1 - γ) / 100
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC, N₀, hbound⟩ := Route773Vaughan.vaughan_large_factor773 γ hγ hγ1 ε hε
  refine ⟨14 * C, by positivity, max 1 N₀, ?_⟩
  intro n hn y hy hy12 α h hh hk t
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hyn : y ≤ (n : ℝ) := by linarith
  have hθ1 : songExponent γ ≤ 1 := (songExponent_mem hγ hγ1).2.le
  let κ := 21 / 10 * (1 - γ)
  let aU := 1 / 2 - 4 * (1 - γ)
  let aV := 1 / 4 + 2 * (1 - γ)
  let u := (n : ℝ) ^ aU
  let v := (n : ℝ) ^ aV
  let k := |(h : ℝ)|
  let d := -(10 / 3) * (1 - γ)
  let T := y * (n : ℝ) ^ d
  have hk1 : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast Int.one_le_abs hh
  have hk0 : 0 ≤ k := by linarith
  have hv : 1 ≤ v := Real.one_le_rpow hn1 (by dsimp [aV]; linarith)
  have hvu : v ≤ u := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [aU, aV]; linarith)
  have huv : u * v ^ 2 = n := by
    dsimp [u, v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    rw [show aU + aV * ((2 : ℕ) : ℝ) = 1 by dsimp [aU, aV]; norm_num; ring, Real.rpow_one]
  have hm (a b c : ℝ) (hb : b ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
      (hex : ε + a + κ * c + songExponent γ * (b - 1) ≤ d) :
      (n : ℝ) ^ ε * ((n : ℝ) ^ a * y ^ b * k ^ c) ≤ 2 * T := by
    have hkc := Real.rpow_le_rpow hk0 hk hc
    change k ^ c ≤ (2 * (n : ℝ) ^ κ) ^ c at hkc
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hn0.le] at hkc
    have hcmp := monomial_le (n : ℝ) y (songExponent γ) (ε + a + κ * c) b d 1 hn1 hy.le hyn
      hex (by nlinarith only [hex, mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hb)])
    have hc2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc1).trans_eq
      (Real.rpow_one 2)
    calc
      _ ≤ (n : ℝ) ^ ε * ((n : ℝ) ^ a * y ^ b * ((2 : ℝ) ^ c * (n : ℝ) ^ (κ * c))) := by gcongr
      _ = (2 : ℝ) ^ c * ((n : ℝ) ^ (ε + a + κ * c) * y ^ b) := by
        rw [Real.rpow_add hn0, Real.rpow_add hn0]; ring
      _ ≤ (2 : ℝ) ^ c * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [T, mul_comm] using hcmp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (by dsimp [T]; positivity)
  have hneg (a c : ℝ) (hc : 0 ≤ c) (hex : ε + a - songExponent γ ≤ d) :
      (n : ℝ) ^ ε * ((n : ℝ) ^ a * k ^ (-c)) ≤ 2 * T := by
    have hk' : k ^ (-c) ≤ 1 := by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_of_nonpos zero_lt_one hk1 (neg_nonpos.mpr hc))
    have hb := hm a 0 0 (by norm_num) (by norm_num) (by norm_num) (by linarith)
    simp only [Real.rpow_zero, mul_one] at hb
    calc
      _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ a := by
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hk') (by positivity)
      _ ≤ _ := hb
  have h1 : (n : ℝ) ^ ε * (u * (k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (γ / 2 - 1) * y)) ≤ 2 * T := by
    calc
      _ = (n : ℝ) ^ ε * ((n : ℝ) ^ (aU + (γ / 2 - 1)) * y ^ (1 : ℝ) * k ^ ((1 : ℝ) / 2)) := by
        rw [Real.rpow_one, Real.rpow_add hn0]
        dsimp [u]
        ring
      _ ≤ _ := hm _ _ _ (by norm_num) (by norm_num) (by norm_num) (by
        dsimp [ε, κ, aU, d]; linarith)
  have h2 := hneg (1 - γ / 2) (1 / 2) (by norm_num) (by
    dsimp [ε, d]; unfold songExponent; linarith)
  have h3 : (n : ℝ) ^ ε * ((n : ℝ) * v ^ (-(1 : ℝ) / 2)) ≤ 2 * T := by
    calc
      _ = (n : ℝ) ^ ε * ((n : ℝ) ^ (1 - aV / 2) * y ^ (0 : ℝ) * k ^ (0 : ℝ)) := by
        dsimp [v]
        rw [← Real.rpow_mul hn0.le, show 1 - aV / 2 = 1 + aV * (-(1 : ℝ) / 2) by ring,
          Real.rpow_add hn0, Real.rpow_one, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      _ ≤ _ := hm _ _ _ (by norm_num) (by norm_num) (by norm_num) (by
        dsimp [ε, κ, aV, d]; unfold songExponent; linarith)
  have h4 := hneg (1 - γ / 4) (1 / 4) (by norm_num) (by
    dsimp [ε, d]; unfold songExponent; linarith)
  have h5 := hm (5 / 8) (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num) (by
    dsimp [ε, κ, d]; unfold songExponent; linarith)
  simp only [Real.rpow_zero, mul_one] at h5
  have h6 := hm ((2 * γ + 5) / 12) (1 / 3) (1 / 6) (by norm_num) (by norm_num) (by norm_num) (by
    dsimp [ε, κ, d]; unfold songExponent; linarith)
  have h7 := hm ((2 * γ + 1) / 8) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by
    dsimp [ε, κ, d]; unfold songExponent; linarith)
  have hbound' := hbound n (by omega) y hy hy12 α h hh t u v hv hvu huv
  change _ ≤ (14 * C) * T
  refine hbound'.trans ?_
  calc
    _ ≤ C * (14 * T) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      change (n : ℝ) ^ ε *
        (u * (k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (γ / 2 - 1) * y) +
          (n : ℝ) ^ (1 - γ / 2) * k ^ (-(1 : ℝ) / 2) +
          ((n : ℝ) * v ^ (-(1 : ℝ) / 2) + (n : ℝ) ^ (1 - γ / 4) * k ^ (-(1 : ℝ) / 4) +
            (n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4) +
            (n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * k ^ ((1 : ℝ) / 6) +
            (n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * k ^ ((1 : ℝ) / 4))) ≤ _
      simp only [mul_add]
      linarith only [h1, h2, h3, h4, h5, h6, h7]
    _ = _ := by ring

/-- Pages 4 to 8, the discrepancy on the short window with the larger factor bound.
There is a power saving of `(1 - γ) / 10` over `y * n ^ (γ - 1)`. -/
theorem discrepancy_short773 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 12 → ∀ α : ℝ,
      ‖fS γ n y α - gS n y α‖ ≤ C * (y * (n : ℝ) ^ (γ - 1 - (1 - γ) / 10)) := by
  let ε := (1 - γ) / 100
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C₀, hC₀, N₀, hchar⟩ := characteristic_reduction γ hγ hγ1
  obtain ⟨a, K, hK, ha, C₂, hC₂, N₂, hfour⟩ := fourier_approximation γ hγ hγ1
  obtain ⟨C₁, hC₁, N₁, hs1⟩ := s1_lambda_reduction γ hγ hγ1 ε hε
  obtain ⟨CL, hCL, NL, hlam⟩ := lambda_uniform773 γ hγ hγ1
  have hK0 : 0 ≤ K := by linarith
  refine ⟨C₀ + 3 * C₂ + C₁ * K * (3 + 4 * CL), by positivity,
    max 1 (max N₀ (max N₁ (max N₂ NL))), ?_⟩
  intro n hn y hy hy12 α
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy3 : y ≤ (n : ℝ) / 3 := by linarith
  let κ := 21 / 10 * (1 - γ)
  let d := -(10 / 3) * (1 - γ)
  let e := γ - 1 - (1 - γ) / 10
  let X := (n : ℝ) ^ κ
  let H := ⌈X⌉₊
  let T := y * (n : ℝ) ^ e
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hX1 : 1 ≤ X := Real.one_le_rpow hn1 hκ.le
  have hXH : X ≤ (H : ℝ) := Nat.le_ceil _
  have hH1 : 1 ≤ H := by exact_mod_cast hX1.trans hXH
  have hH2 : (H : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
    change (H : ℝ) < X + 1 at this
    linarith
  have hp (a : ℝ) (ha : a ≤ songExponent γ + e) : (n : ℝ) ^ a ≤ T := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1 ha).trans ?_
    rw [Real.rpow_add hn0]
    exact mul_le_mul_of_nonneg_right hy.le (by positivity)
  have hcharPower : (n : ℝ) ^ (3 / 2 - γ) ≤ T :=
    hp _ (by dsimp [e]; unfold songExponent; linarith)
  have hprimePower : (H : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * T := by
    calc
      _ ≤ (2 * X) * (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
      _ = 2 * (n : ℝ) ^ (κ + 1 / 2) := by dsimp [X]; rw [Real.rpow_add hn0, mul_assoc]
      _ ≤ _ := by gcongr; exact hp _ (by dsimp [κ, e]; unfold songExponent; linarith)
  have hS₂ : tailBudget γ n y H ≤ 3 * T := by
    have hHsqrt : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (n : ℝ) ^ (κ / 2) := by
      calc
        _ ≤ (2 * X) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hH2 (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (κ / 2) := by
          dsimp [X]
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hn0.le]
          ring_nf
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq (Real.rpow_one 2)
    have hfirst : (H : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - γ / 2) ≤ 2 * T := by
      calc
        _ ≤ (2 * (n : ℝ) ^ (κ / 2)) * (n : ℝ) ^ (1 - γ / 2) := by gcongr
        _ = 2 * (n : ℝ) ^ (κ / 2 + (1 - γ / 2)) := by rw [Real.rpow_add hn0, mul_assoc]
        _ ≤ _ := by gcongr; exact hp _ (by dsimp [κ, e]; unfold songExponent; linarith)
    have hsecond : (H : ℝ)⁻¹ * y * (n : ℝ) ^ (1 - γ) ≤ T := by
      calc
        _ ≤ X⁻¹ * y * (n : ℝ) ^ (1 - γ) := by gcongr
        _ = T := by
          dsimp [T, X]
          rw [← Real.rpow_neg hn0.le, mul_right_comm, ← Real.rpow_add hn0]
          rw [show -κ + (1 - γ) = e by dsimp [κ, e]; ring, mul_comm]
    unfold tailBudget
    linarith only [hfirst, hsecond]
  let B : ℤ → ℝ := fun _ => CL * (y * (n : ℝ) ^ d)
  have hB (h : ℤ) (hh : h ≠ 0) (hH : |h| ≤ (H : ℤ)) (t : ℝ) :
      ‖lambdaSum γ n y α h t‖ ≤ B h := by
    have hHr : |(h : ℝ)| ≤ H := by exact_mod_cast hH
    exact hlam n (by omega) y hy hy12 α h hh (hHr.trans hH2) t
  have hsum : (n : ℝ) ^ ε * ∑ k ∈ Finset.Icc 1 H, (B k + B (-(k : ℤ))) ≤ 4 * CL * T := by
    simp only [B, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc
      _ ≤ (n : ℝ) ^ ε * ((2 * X) * (CL * (y * (n : ℝ) ^ d) + CL * (y * (n : ℝ) ^ d))) := by gcongr
      _ = 4 * CL * (y * (n : ℝ) ^ (ε + κ + d)) := by
        dsimp [X]
        rw [Real.rpow_add hn0, Real.rpow_add hn0]
        ring
      _ ≤ _ := by
        dsimp [T]
        have he : ε + κ + d ≤ e := by dsimp [ε, κ, d, e]; linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 he) hy0.le)
          (by positivity)
  have h₀ := (hchar n (by omega) y hy hy3 α).trans
    (mul_le_mul_of_nonneg_left hcharPower hC₀)
  have h₂ := (hfour n (by omega) y hy hy3 H hH1 α).trans
    (mul_le_mul_of_nonneg_left hS₂ hC₂)
  have h₁ := (hs1 K hK a ha n (by omega) y hy hy3 α H hH1 B hB).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcharPower hprimePower) hsum)
      (mul_nonneg hC₁ hK0))
  have htri (z w v : ℂ) : ‖z‖ ≤ ‖z - w‖ + ‖w - v‖ + ‖v‖ := by
    conv_lhs => rw [show z = (z - w) + (w - v) + v by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change _ ≤ (C₀ + 3 * C₂ + C₁ * K * (3 + 4 * CL)) * T
  refine (htri (fS γ n y α - gS n y α) (sawSum γ n y α) (truncatedSum a H γ n y α)).trans ?_
  nlinarith only [h₀, h₂, h₁]

end

end LeanLab.Song2020.Route773Discrepancy

#print axioms LeanLab.Song2020.Route773Discrepancy.lambda_uniform773
#print axioms LeanLab.Song2020.Route773Discrepancy.discrepancy_short773
