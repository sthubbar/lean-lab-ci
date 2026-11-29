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
  obtain ⟨C, hC, N₀, hL⟩ :=
    Decomp139.optimized_truncated_bound γ hγ hγ1 (1 / 100) (by norm_num)
  refine ⟨1 / 100, by norm_num, C, N₀, ?_⟩
  intro K hK a ha n hn y hy hyδ hy3 α
  obtain ⟨H, hH, hbound⟩ := hL K hK a ha n hn y hy hy3 α
  sorry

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
