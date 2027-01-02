import LeanLab.ChenDoubleSieve.Decomp349c

noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)


/-! ### Private helpers for `pair_high_upper` (chat tag q7v4t9) -/

theorem poly_le_etaTheta_q7v4t9 (η : ℝ) (hη : 0 < η) {a b : ℝ}
    (ha : a < 1) (hb : 0 ≤ b) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b ≤ η * Θ N := by
  have htw : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  obtain ⟨N1, h1⟩ := rpow_mul_log_pow_le_a7m4 (a := a) ha (b := b + 2) (by linarith)
    (c := η * LeanLab.ChenExplicit.twinC) (by positivity)
  refine ⟨max N1 2, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_of_max_le_left hN
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hLnonneg : 0 ≤ Real.log (N : ℝ) := hLpos.le
  have hpow : (Real.log (N : ℝ)) ^ (b + 2) =
      (Real.log (N : ℝ)) ^ b * (Real.log (N : ℝ)) ^ 2 := by
    rw [show b + 2 = b + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hb0 : 0 ≤ (Real.log (N : ℝ)) ^ b := Real.rpow_nonneg hLnonneg b
  have hL2pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
  have hN0r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hstep := h1 N hN1'
  rw [hpow] at hstep
  have h1' : (N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b ≤
      (η * LeanLab.ChenExplicit.twinC) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hL2pos]
    calc ((N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ a * ((Real.log (N : ℝ)) ^ b * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (η * LeanLab.ChenExplicit.twinC) * (N : ℝ) := hstep
  have hth := sws_Theta_lower_a7m4 N hN2
  calc (N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b
      ≤ η * LeanLab.ChenExplicit.twinC * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := h1'
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by ring
    _ ≤ η * Θ N := mul_le_mul_of_nonneg_left hth hη.le

theorem refpair_props_q7v4t9 {N : ℕ} (hN : 2 ≤ N) {q : ℕ × ℕ}
    (hq : q ∈ refinedPairs N) :
    q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
      q.1 < q.2 ∧ (q.2 : ℝ) < Real.sqrt ((N : ℝ) / (q.1 : ℝ)) ∧
      (N : ℝ) ^ kappa1 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < (N : ℝ) ^ sigma1 ∧
      (N : ℝ) ^ sigma1 ≤ (q.2 : ℝ) ∧ q.1 * q.2 ≤ N ∧
      ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
      (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) ∧
      (1 / 3 : ℝ) * Real.log (N : ℝ) ≤
        Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by
  have hmem := hq
  simp only [refinedPairs, Wu08Sum.P2, Finset.mem_filter, Finset.mem_product] at hmem
  rcases hmem with ⟨_, hP1, hP2, hc1, hc2, hκ1, hplt, hqge, hsqrt⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hP1.pos
  have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hP2.pos
  have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by linarith
  have hlt : q.1 < q.2 := by exact_mod_cast hltR
  have hq2sq : ((q.2 : ℝ)) ^ 2 < (N : ℝ) / q.1 :=
    (Real.lt_sqrt hq2pos.le).mp hsqrt
  have hprod_lt : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
    rw [hcast]
    have h1 : (q.1 : ℝ) * (q.2 : ℝ) < (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) :=
      mul_lt_mul_of_pos_left hsqrt hq1pos
    have h2 : (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) = Real.sqrt ((N : ℝ) * q.1) := by
      calc (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1)
          = Real.sqrt ((q.1 : ℝ) ^ 2) * Real.sqrt ((N : ℝ) / q.1) := by
              rw [Real.sqrt_sq hq1pos.le]
        _ = Real.sqrt ((q.1 : ℝ) ^ 2 * ((N : ℝ) / q.1)) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt ((N : ℝ) * q.1) := by congr 1; field_simp
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hcube : (q.1 : ℝ) ^ 3 < (N : ℝ) := by
        have hsq2 : (q.1 : ℝ) ^ 2 < (q.2 : ℝ) ^ 2 := by nlinarith
        have h2 : (q.1 : ℝ) ^ 2 < (N : ℝ) / q.1 := lt_trans hsq2 hq2sq
        have h3 : (q.1 : ℝ) ^ 2 * q.1 < (N : ℝ) := (lt_div_iff₀ hq1pos).mp h2
        have he : (q.1 : ℝ) ^ 2 * q.1 = (q.1 : ℝ) ^ 3 := by ring
        linarith
      have hcubeR : (q.1 : ℝ) ^ (3 : ℝ) < (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hcube
      have hlt3 := (Real.lt_rpow_inv_iff_of_pos (x := (q.1 : ℝ)) (y := (N : ℝ))
        (z := (3 : ℝ)) hq1pos.le hNpos.le (by norm_num)).mpr hcubeR
      have hinv : (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
      rwa [hinv] at hlt3
    have h3 : Real.sqrt ((N : ℝ) * q.1) <
        Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by
      apply Real.sqrt_lt_sqrt (by positivity)
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hq1_lt) hNpos
    have h4 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
        ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [pow_two]
      have e1 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      rw [e1, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; norm_num
    have h5 : Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [h4, Real.sqrt_sq (by positivity)]
    linarith
  have hprod_le_N : ((q.1 * q.2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hle : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact le_trans hprod_lt.le hle
  have hprod_le_Nnat : q.1 * q.2 ≤ N := by exact_mod_cast hprod_le_N
  have hprod_ge : (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
    have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
    rw [hcast]
    have hprod : (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
      mul_le_mul hκ1 hqge (by positivity) (le_trans (by positivity) hκ1)
    have heq : (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 = (N : ℝ) ^ (kappa1 + sigma1) := by
      rw [← Real.rpow_add hNpos]
    have hexp : (199 / 500 : ℝ) ≤ kappa1 + sigma1 := by norm_num [kappa1, sigma1]
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    exact le_trans hpow (le_trans (le_of_eq heq.symm) hprod)
  have hlog : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤
      Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by
    have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
    have hpq0 : (0 : ℝ) < (q.1 : ℝ) * (q.2 : ℝ) := mul_pos hq1pos hq2pos
    have hlt23 : (q.1 : ℝ) * (q.2 : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← hcast]; exact hprod_lt
    have hloglt : Real.log ((q.1 : ℝ) * (q.2 : ℝ)) < (2 / 3) * Real.log (N : ℝ) := by
      have h := Real.log_lt_log hpq0 hlt23
      rwa [Real.log_rpow hNpos ((2 : ℝ) / 3)] at h
    rw [Real.log_div hNpos.ne' hpq0.ne']
    linarith
  exact ⟨hP1, hP2, hc1, hc2, hlt, hsqrt, hκ1, hplt, hqge, hprod_le_Nnat,
    hprod_lt, hprod_ge, hlog⟩

theorem poly_le_etaTheta_c_q7v4t9 (η : ℝ) (hη : 0 < η) (C : ℝ) (hC : 0 ≤ C)
    {a b : ℝ} (ha : a < 1) (hb : 0 ≤ b) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      C * ((N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b) ≤ η * Θ N := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine ⟨0, fun N _ => ?_⟩
    have hθ : 0 ≤ Θ N := by
      unfold Θ; have := CN_pos N
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
      positivity
    simp only [zero_mul]
    exact mul_nonneg hη.le hθ
  · obtain ⟨N0, hN0⟩ := poly_le_etaTheta_q7v4t9 (η := η / C) (by positivity) (a := a) (b := b) ha hb
    refine ⟨N0, fun N hN => ?_⟩
    have h := hN0 N hN
    have h2 := mul_le_mul_of_nonneg_left h hCpos.le
    have e : C * (η / C * Θ N) = η * Θ N := by field_simp [hCpos.ne']
    calc C * ((N : ℝ) ^ a * (Real.log (N : ℝ)) ^ b)
        ≤ C * (η / C * Θ N) := h2
      _ = η * Θ N := e

theorem card_refsubset_q7v4t9 {N : ℕ} (hN : 2 ≤ N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ q ∈ P, q ∈ refinedPairs N) :
    (P.card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hsub : P ⊆ (Finset.range (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1)) ×ˢ
      (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)) := by
    intro q hq
    have hp := refpair_props_q7v4t9 hN (hP q hq)
    rcases hp with ⟨hq1P, hq2P, -, -, -, hsqrt, -, hplt, -, hprodN, -, -, -⟩
    have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq1P.pos
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : (N : ℝ) ^ sigma1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sigma1])
      linarith
    have hq1lt : q.1 < ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq1_lt.le)) (Nat.lt_floor_add_one _)
    have hq2_lt : (q.2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv : (N : ℝ) / (q.1 : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hq1pos]
        have hq1ge : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1P.one_lt.le
        nlinarith
      have hs := Real.sqrt_le_sqrt hdiv
      have hsqN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      exact lt_of_lt_of_le hsqrt (by rwa [hsqN] at hs)
    have hq2lt : q.2 < ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq2_lt.le)) (Nat.lt_floor_add_one _)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq1lt, Finset.mem_range.mpr hq2lt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have h1 : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have h2 : ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have hmul : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
      ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
      4 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
    calc _ ≤ (2 * (N : ℝ) ^ (1 / 3 : ℝ)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hcardR : (P.card : ℝ) ≤
      ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
        ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [hpow] at hmul
  exact le_trans hcardR hmul

theorem sum_inv_sq_pq_q7v4t9 {N : ℕ} (hN : 4096 ≤ N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ q ∈ P, q ∈ refinedPairs N) :
    ∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) ≤
      4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa1 := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  set a : ℕ := ⌈(N : ℝ) ^ kappa1⌉₊ with ha
  have hceil : (N : ℝ) ^ kappa1 ≤ (a : ℝ) := Nat.le_ceil _
  have ha2 : 2 ≤ a := by
    have hpow : (2 : ℝ) ≤ (N : ℝ) ^ kappa1 := by
      have h2 : (2 : ℝ) ^ (12 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ)) h2
        (by norm_num : (0 : ℝ) ≤ (1 / 12 : ℝ))
      have e : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) = (2 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hk : kappa1 = (1 / 12 : ℝ) := by norm_num [kappa1]
      rw [e] at h
      simpa [hk] using h
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hpow hceil
    exact_mod_cast this
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
  have hXpos : (0 : ℝ) < (N : ℝ) ^ kappa1 := Real.rpow_pos_of_pos hNpos _
  have htail : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) ≤
      2 / (N : ℝ) ^ kappa1 := by
    have h := LeanLab.ChenExplicit.sum_inv_sq_le a (N + 1) ha2
    have hden : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hge : (N : ℝ) ^ kappa1 / 2 ≤ (a : ℝ) - 1 := by
      have h1 : (a : ℝ) - 1 ≥ (a : ℝ) / 2 := by linarith
      linarith
    have h1 : 1 / ((a : ℝ) - 1) ≤ 2 / (N : ℝ) ^ kappa1 := by
      rw [div_le_div_iff₀ hden hXpos]
      nlinarith
    exact le_trans h h1
  have hharm : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) ≤
      1 + Real.log (N : ℝ) := by
    have hsub : Finset.Ico a (N + 1) ⊆ Finset.Icc 1 N := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (sw349_harmonic_le_a7m4 N)
  have hsubset : P ⊆ Finset.Ico a (N + 1) ×ˢ Finset.Ico a (N + 1) := by
    intro q hq
    obtain ⟨hp, hqp, -, -, hlt, -, hκ, -, -, hprodN, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hP q hq)
    have hq1a : a ≤ q.1 := Nat.ceil_le.mpr hκ
    have hq2a : a ≤ q.2 := le_trans hq1a hlt.le
    have hq1N : q.1 ≤ N := by
      have hq2ge : 1 ≤ q.2 := hqp.one_lt.le
      calc q.1 = q.1 * 1 := (Nat.mul_one q.1).symm
        _ ≤ q.1 * q.2 := Nat.mul_le_mul_left q.1 hq2ge
        _ ≤ N := hprodN
    have hq2N : q.2 ≤ N := by
      have hq1ge : 1 ≤ q.1 := hp.one_lt.le
      calc q.2 = 1 * q.2 := (Nat.one_mul q.2).symm
        _ ≤ q.1 * q.2 := Nat.mul_le_mul_right q.2 hq1ge
        _ ≤ N := hprodN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hq1a, by omega⟩, Finset.mem_Ico.mpr ⟨hq2a, by omega⟩⟩
  have hprod1 : (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) ≤
      (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_le_sum; intro x hx
    apply Finset.sum_le_sum; intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have : 1 ≤ x := by have := (Finset.mem_Ico.mp hx).1; omega
      positivity
    have hy0 : (y : ℝ) ≠ 0 := by
      have : 1 ≤ y := by have := (Finset.mem_Ico.mp hy).1; omega
      positivity
    have heq : (1 : ℝ) / ((x : ℝ) ^ 2 * (y : ℝ)) =
        (1 : ℝ) / ((x : ℝ) * (x : ℝ)) * (1 / (y : ℝ)) := by
      rw [pow_two]; field_simp
    exact le_of_eq heq
  refine hprod1.trans ?_
  calc (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ))
      ≤ (2 / (N : ℝ) ^ kappa1) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul htail hharm (by positivity) (by positivity)
    _ ≤ 4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa1 := by
        rw [div_mul_eq_mul_div]
        have hpos : 0 < (N : ℝ) ^ kappa1 := hXpos
        gcongr <;> norm_num

theorem pair_switch_size_q7v4t9 {N p q : ℕ} (hN : 2 ≤ N)
    (hp : (N : ℝ) ^ kappa1 ≤ (p : ℝ)) (hq : (N : ℝ) ^ sigma1 ≤ (q : ℝ))
    (hpq : p < q) :
    (N : ℝ) < (p : ℝ) * (q : ℝ) * (q : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hp
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hq
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hprod_eq : (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 * ((N : ℝ) ^ sigma1) ^ 2 =
      (N : ℝ) ^ (kappa1 + 3 * sigma1) := by
    have hsq : ((N : ℝ) ^ sigma1) ^ 2 = (N : ℝ) ^ (sigma1 + sigma1) := by
      rw [pow_two, ← Real.rpow_add hNpos]
    calc (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 * ((N : ℝ) ^ sigma1) ^ 2
        = ((N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1) * (N : ℝ) ^ (sigma1 + sigma1) := by
            rw [hsq]
      _ = (N : ℝ) ^ (kappa1 + sigma1) * (N : ℝ) ^ (sigma1 + sigma1) := by
            rw [← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ (kappa1 + sigma1 + (sigma1 + sigma1)) := by
            rw [← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ (kappa1 + 3 * sigma1) := by congr 1; ring
  have hlt : (N : ℝ) < (N : ℝ) ^ (kappa1 + 3 * sigma1) := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (N : ℝ) ^ (kappa1 + 3 * sigma1) :=
          Real.rpow_lt_rpow_of_exponent_lt hN1r (by norm_num [kappa1, sigma1])
  have h1 : (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 ≤ (p : ℝ) * (q : ℝ) :=
    mul_le_mul hp hq (by positivity) (by positivity)
  have h2 : (N : ℝ) ^ kappa1 * (N : ℝ) ^ sigma1 * ((N : ℝ) ^ sigma1) ^ 2 ≤
      (p : ℝ) * (q : ℝ) * (q : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ sigma1) ^ 2)
    have hq2le : ((N : ℝ) ^ sigma1) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
    have hpq0 : (0 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by positivity
    exact le_trans this (mul_le_mul_of_nonneg_left hq2le hpq0)
  rw [hprod_eq] at h2
  linarith

theorem pair_exc_sum_high_q7v4t9 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)
        ≤ (η / 4) * Θ N := by
  obtain ⟨N1, h1⟩ := poly_le_etaTheta_c_q7v4t9 (η := η / 8) (by positivity) (C := 16)
    (by norm_num) (a := (5 / 6 : ℝ)) (by norm_num) (b := 1) (by norm_num)
  obtain ⟨N2, h2⟩ := poly_le_etaTheta_c_q7v4t9 (η := η / 8) (by positivity) (C := 8)
    (by norm_num) (a := 1 - kappa1) (by norm_num [kappa1]) (b := 1) (by norm_num)
  refine ⟨max (max N1 N2) 4096, fun N hN hEven => ?_⟩
  set P : Finset (ℕ × ℕ) :=
    (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) with hPdef
  have hN4096 : 4096 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 16 ≤ N by omega)
    have hl16 : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) h16
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [hlog16] at hl16; linarith
  have hEsum : ∑ q ∈ P,
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)
      ≤ ∑ q ∈ P, (2 + Real.log (N : ℝ) / Real.log 2 +
          (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hPsub q hq)
    have hb := pair_exc_le_a7m4 N q.1 q.2 hq1P hq2P (by omega : 1 ≤ N)
    have hb' : (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
        (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)
        ≤ 2 + Real.log N / Real.log 2 +
          (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) := by
      simpa [pow_two, mul_assoc] using hb
    exact hb' 
  have hsum_split : ∑ q ∈ P, (2 + Real.log (N : ℝ) / Real.log 2 +
      (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)))
      = ((P.card : ℝ) * (2 + Real.log (N : ℝ) / Real.log 2)) +
        (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hcard := card_refsubset_q7v4t9 hN2 hPsub
  have hsq := sum_inv_sq_pq_q7v4t9 hN4096 hPsub
  have hc0 : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hfirst : ((P.card : ℝ) * (2 + Real.log (N : ℝ) / Real.log 2)) ≤
      16 * ((N : ℝ) ^ (5 / 6 : ℝ) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
    have hlogb : 2 + Real.log (N : ℝ) / Real.log 2 ≤ 4 * Real.log (N : ℝ) := by
      have hdiv : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ hl2pos]
        nlinarith [hLpos]
      linarith
    have hnonneg : 0 ≤ 2 + Real.log (N : ℝ) / Real.log 2 := by
      have : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hLpos.le hl2pos.le
      linarith
    calc ((P.card : ℝ) * (2 + Real.log (N : ℝ) / Real.log 2))
        ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 + Real.log (N : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_right hcard hnonneg
      _ ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (4 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogb (by positivity)
      _ = 16 * ((N : ℝ) ^ (5 / 6 : ℝ) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
  have hsecond : (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) ≤
      8 * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
    have hNpow : (N : ℝ) / (N : ℝ) ^ kappa1 = (N : ℝ) ^ (1 - kappa1) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
    have hlogb : (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hLpos]
      linarith
    calc (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)))
        ≤ (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa1) :=
          mul_le_mul_of_nonneg_left hsq hNpos.le
      _ = 4 * ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) *
            ((N : ℝ) / (N : ℝ) ^ kappa1 * Real.log (N : ℝ)) := by
          field_simp [hLpos.ne']
      _ = 4 * ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) *
            ((N : ℝ) ^ (1 - kappa1) * Real.log (N : ℝ)) := by rw [hNpow]
      _ ≤ 8 * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          have hno : 0 ≤ (N : ℝ) ^ (1 - kappa1) * Real.log (N : ℝ) := by positivity
          nlinarith
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hb1 := h1 N hN1'
  have hb2 := h2 N hN2'
  have hth1 : Θ N = CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2 := rfl
  calc ∑ q ∈ P, (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)
      ≤ ∑ q ∈ P, (2 + Real.log (N : ℝ) / Real.log 2 +
          (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) := hEsum
    _ = ((P.card : ℝ) * (2 + Real.log (N : ℝ) / Real.log 2)) +
        (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) := hsum_split
    _ ≤ 16 * ((N : ℝ) ^ (5 / 6 : ℝ) * (Real.log (N : ℝ)) ^ (1 : ℝ)) +
        8 * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ (1 : ℝ)) :=
        add_le_add hfirst hsecond
    _ ≤ (η / 8) * Θ N + (η / 8) * Θ N := add_le_add hb1 hb2
    _ = (η / 4) * Θ N := by ring

theorem pair_high_switch_q7v4t9 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)
          + (η / 4) * Θ N := by
  obtain ⟨Ne, hNe⟩ := pair_exc_sum_high_q7v4t9 η hη
  refine ⟨max Ne 2, fun N hEven hN => ?_⟩
  set P : Finset (ℕ × ℕ) :=
    (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) with hPdef
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hNe' := hNe N (le_of_max_le_left hN) hEven
  have hpoint : ∀ q ∈ P,
      (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) := by
    intro q hq
    have hqref : q ∈ refinedPairs N := (Finset.mem_filter.mp hq).1
    obtain ⟨hq1P, hq2P, -, -, hlt, -, hκ, -, hσ, -, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 hqref
    have hsz := pair_switch_size_q7v4t9 hN2 hκ hσ hlt
    have hle := sw_pair_le_a7m4 N q.1 q.2 q.2 hq1P hq2P hsz
      (by exact_mod_cast hq2P.pos.le)
    exact hle
  have hsum := Finset.sum_le_sum hpoint
  calc ∑ q ∈ P, (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ)
      ≤ ∑ q ∈ P, ((((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)) := hsum
    _ = (∑ q ∈ P, (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        ∑ q ∈ P, (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) :=
        Finset.sum_add_distrib
    _ ≤ _ + (η / 4) * Θ N := by linarith
theorem sws_sieve_instance_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (z : ℝ) (hE : Even N) :
    ∃ s : BoundingSieve,
      s.support = Finset.range (N + 1) ∧
      s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p) ∧
      (∀ n : ℕ, s.weights n =
        ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            N - x.1.1 * x.1.2 * x.2 = n)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (Ppair)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) ∧
      s.totalMass = (∑ q ∈ Ppair,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = Task363.localDensity N z := by
  classical
  set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hP
  have hsq : Squarefree P := sws_PS_squarefree_a7m4 N z
  have hpf : P.primeFactors = Wu41.PS N 0 z := sws_PS_primeFactors_a7m4 N z
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (Ppair)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  let w : ℕ → ℝ := fun n =>
    (Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T) : ℝ)
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  refine ⟨BoundingSieve.mk (Finset.range (N + 1)) P hsq w (fun _ => by positivity)
    (∑ q ∈ Ppair,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) nu hnu_mult ?_ ?_,
    rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro p hp hpd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩
    rw [hpf] at hmem
    have hp3 := sws_PS_three_le_a7m4 N z hE hmem
    rw [hnu, Nat.totient_prime hp]
    have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  · intro p hp hpd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩
    rw [hpf] at hmem
    have hp3 := sws_PS_three_le_a7m4 N z hE hmem
    rw [hnu, Nat.totient_prime hp]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < p - 1))]
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    linarith
  · intro n
    rfl
  · intro p hp
    show nu p = 1 / ((p : ℝ) - 1)
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  · intro d _
    show nu d = 1 / (d.totient : ℝ)
    rw [hnu]
  · show (∏ p ∈ P.primeFactors, (1 - nu p)) = Task363.localDensity N z
    rw [Task363.localDensity, hpf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
theorem sws_siftedSum_eq_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (z : ℝ) (s : BoundingSieve)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_P : s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (Ppair)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) :
    s.siftedSum =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2))
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (Ppair)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (Ppair)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hM : ∀ x ∈ T, N - x.1.1 * x.1.2 * x.2 ≤ N := fun x _ => Nat.sub_le _ _
  have h := sum_fiber_ite_a7m4 T (fun x : (ℕ × ℕ) × ℕ => N - x.1.1 * x.1.2 * x.2) N
    (fun n => Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) n) hM
  have hsift : s.siftedSum = ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime s.prodPrimes n then s.weights n else 0) := by
    rw [BoundingSieve.siftedSum, hs_sup]
  rw [hsift]
  have hcongr : ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime s.prodPrimes n then s.weights n else 0)
    = ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) n then
        ((Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [hs_P, hs_w n]
  rw [hcongr]
  exact h
theorem sws_multSum_eq_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (z : ℝ) (d : ℕ) (s : BoundingSieve)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (Ppair)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) :
    s.multSum d =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          d ∣ N - x.1.1 * x.1.2 * x.2)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (Ppair)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (Ppair)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hM : ∀ x ∈ T, N - x.1.1 * x.1.2 * x.2 ≤ N := fun x _ => Nat.sub_le _ _
  have h := sum_fiber_ite_a7m4 T (fun x : (ℕ × ℕ) × ℕ => N - x.1.1 * x.1.2 * x.2) N
    (fun n => d ∣ n) hM
  have hmulti : s.multSum d = ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then s.weights n else 0) := by
    rw [BoundingSieve.multSum, hs_sup]
  rw [hmulti]
  have hcongr : ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then s.weights n else 0)
    = ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then
        ((Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [hs_w n]
  rw [hcongr]
  exact h
theorem sws_T_filter_card_eq_sum_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        p (N - x.1.1 * x.1.2 * x.2))
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (Ppair)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) =
      ∑ q ∈ Ppair,
        (Finset.card (Finset.filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m))
          (Finset.range (N + 1)))) := by
  classical
  let A := Ppair
  let B := Finset.filter Nat.Prime (Finset.range (N + 1))
  have h1 : Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        p (N - x.1.1 * x.1.2 * x.2))
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product A B)))
      = ∑ x ∈ Finset.product A B,
          (if x.1.1 * x.1.2 * x.2 ≤ N ∧ p (N - x.1.1 * x.1.2 * x.2) then (1 : ℕ) else 0) := by
    rw [Finset.filter_filter, Finset.card_filter]
  rw [h1]
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_filter]
  have h2 : Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m))
        (Finset.range (N + 1)))
      = ∑ m ∈ Finset.range (N + 1),
          (if m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m) then (1 : ℕ) else 0) := by
    rw [Finset.card_filter]
  rw [h2]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Prime
  · by_cases h : q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m)
    · simp [hm, h]
    · simp [hm, h]
  · have : ¬ (m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m)) := fun hh => hm hh.1
    simp [hm, this]
theorem sws_switchedCount_le_card_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (z : ℝ) :
    (∑ q ∈ Ppair, (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) ≤
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2))
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product Ppair
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
      + ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product Ppair
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product Ppair (Finset.filter Nat.Prime (Finset.range (N + 1))))
  let A : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => (N - x.1.1 * x.1.2 * x.2).Prime) T
  let B : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
      Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2)) T
  let C : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T
  have hTdec := sws_T_filter_card_eq_sum_P_q7v4t9 N Ppair (fun n : ℕ => n.Prime)
  have hsw : (∑ q ∈ Ppair, (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) =
      (A.card : ℝ) := by
    rw [← Nat.cast_sum, ← hTdec]
  have hsub : A ⊆ B ∪ C := by
    intro x hx
    have hxA : x ∈ T ∧ (N - x.1.1 * x.1.2 * x.2).Prime := by simpa [A] using hx
    by_cases hlt : ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z
    · exact Finset.mem_union_right _ (by simp [C, hxA.1, hlt])
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hxA.1, ?_⟩
      push Not at hlt
      exact sws_coprime_of_prime_ge_a7m4 N z hxA.2 hlt
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le B C)
  have hcast : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard
  rw [hsw]
  exact hcast

theorem sws_rem_sum_le_P_q7v4t9 (N : ℕ) (Ppair : Finset (ℕ × ℕ)) (z : ℝ) (s : BoundingSieve) (B : ℝ)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_P : s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (Ppair)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ))
    (hs_X : s.totalMass = (∑ q ∈ Ppair,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)))
    (hs_nu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ))
    (hQ : z ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) :
    ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d|
      ≤ (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B⌉₊).filter
        (fun d => Squarefree d ∧ d.Coprime N),
      |(∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ Ppair,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|) := by
  classical
  let Df : Finset ℕ := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2)
  have hterm : ∀ d ∈ Df, |s.rem d| =
      |(∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ Ppair,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hddiv : d ∈ s.prodPrimes.divisors := hdmem.1
    have hnu_d := hs_nu d hddiv
    have hmult := sws_multSum_eq_P_q7v4t9 N Ppair z d s hs_sup hs_w
    have hTdec := sws_T_filter_card_eq_sum_P_q7v4t9 N Ppair (fun n : ℕ => d ∣ n)
    have hmult_sum : s.multSum d =
        ∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ) := by
      rw [hmult, ← Nat.cast_sum]
      exact_mod_cast hTdec
    have hremdef : s.rem d = s.multSum d - s.nu d * s.totalMass := rfl
    rw [hremdef, hmult_sum, hnu_d, hs_X]
    congr 1
    ring
  have hsubset : Df ⊆ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
      (fun d => Squarefree d ∧ d.Coprime N) := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hddiv : d ∈ s.prodPrimes.divisors := hdmem.1
    have hdlt : (d : ℝ) < z ^ 2 := hdmem.2
    have hdvd : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hddiv).1
    have hdvdP : d ∣ ∏ p ∈ Wu41.PS N 0 z, p := by rwa [hs_P] at hdvd
    have hsq : Squarefree d := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hddiv
    have hcop : d.Coprime N := sws_coprime_of_dvd_PS_a7m4 N z hdvdP
    have hdltQ : (d : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B := by rw [← hQ]; exact hdlt
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.mpr hdltQ, hsq, hcop⟩
  calc ∑ d ∈ Df, |s.rem d|
      = ∑ d ∈ Df, |(∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ Ppair,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| := Finset.sum_congr rfl hterm
    _ ≤ ∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun d => Squarefree d ∧ d.Coprime N),
        |(∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ Ppair,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => abs_nonneg _)
    _ = (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B⌉₊).filter
        (fun d => Squarefree d ∧ d.Coprime N),
      |(∑ q ∈ Ppair,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ Ppair,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|) := rfl
theorem sum_recip_refsubset_q7v4t9 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤ C := by
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1) atTop atTop := (tendsto_rpow_atTop (by norm_num [kappa1])).comp tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      (8 : ℝ) ≤ (N : ℝ) ^ kappa1 ∧
        max (2 * Real.log 2 / kappa1) (8 / kappa1) ≤ Real.log (N : ℝ) ∧ 2 ≤ N := by
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop 8),
      hlogn.eventually (Filter.eventually_ge_atTop (max (2 * Real.log 2 / kappa1) (8 / kappa1))),
      Filter.eventually_ge_atTop (2 : ℕ)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEv
  set Cb : ℝ := Real.log (2 / kappa1) + 1 with hCb
  have hCbpos : 0 < Cb := by
    rw [hCb]
    have harg : (1 : ℝ) < 2 / kappa1 := by norm_num [kappa1]
    have := Real.log_pos harg
    linarith
  refine ⟨Cb ^ 2, by positivity, N0, fun N hN P hP => ?_⟩
  obtain ⟨hNpow, hlogNbig, hN2⟩ := hN0 N hN
  have hN2' : 2 ≤ N := hN2
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hk2 : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  set y : ℝ := (N : ℝ) ^ kappa1 / 2 with hydef
  have hy2 : 2 ≤ y := by
    rw [hydef, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hyN : y ≤ (N : ℝ) := by
    rw [hydef, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hpowle : (N : ℝ) ^ kappa1 ≤ (N : ℝ) := by
      calc (N : ℝ) ^ kappa1 ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
              (by norm_num [kappa1])
        _ = (N : ℝ) := Real.rpow_one _
    linarith
  have hlogy : Real.log y = kappa1 * Real.log (N : ℝ) - Real.log 2 := by
    rw [hydef, Real.log_div (Real.rpow_pos_of_pos hN0r _).ne' (by norm_num),
      Real.log_rpow hN0r kappa1]
  have hlogy_ge : (kappa1 / 2) * Real.log (N : ℝ) ≤ Real.log y := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hbig : Real.log 2 ≤ (kappa1 / 2) * Real.log (N : ℝ) := by
      have h1 : 2 * Real.log 2 / kappa1 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogNbig
      have h2 : Real.log 2 ≤ (kappa1 / 2) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hk2.le
        field_simp at this
        linarith
      exact h2
    nlinarith
  have hlogy_pos : 0 < Real.log y := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have hlogy_ge4 : (4 : ℝ) ≤ Real.log y := by
    have h1 : 8 / kappa1 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogNbig
    have h2 : (4 : ℝ) ≤ (kappa1 / 2) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ kappa1 / 2)
      field_simp at this
      linarith
    linarith
  set Pset : Finset ℕ := (Finset.Ioc ⌊y⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime with hPset
  have hMB := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyN
  have hsumP : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ≤ Cb := by
    have hle := (abs_le.mp hMB).2
    have hlogratio : Real.log (Real.log (N : ℝ)) - Real.log (Real.log y) =
        Real.log (Real.log (N : ℝ) / Real.log y) := by
      rw [Real.log_div hlogNpos.ne' hlogy_pos.ne']
    have hratio : Real.log (N : ℝ) / Real.log y ≤ 2 / kappa1 := by
      rw [div_le_div_iff₀ hlogy_pos (by norm_num [kappa1])]
      nlinarith [hlogy_ge]
    have hlogratio_le : Real.log (Real.log (N : ℝ) / Real.log y) ≤ Real.log (2 / kappa1) := by
      apply Real.log_le_log
      · apply div_pos hlogNpos hlogy_pos
      · exact hratio
    have h4 : 4 / Real.log y ≤ 1 := by
      rw [div_le_one hlogy_pos]
      exact hlogy_ge4
    rw [hCb]
    have hrewrite : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p := rfl
    rw [hrewrite]
    linarith [hle, hlogratio, hlogratio_le, h4]
  -- membership of both coordinates in Pset
  have hsub : ∀ q ∈ P, q.1 ∈ Pset ∧ q.2 ∈ Pset := by
    intro q hq
    obtain ⟨hpp, hqp, -, -, hpqlt, -, hκ, -, -, hprodN, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2' (hP q hq)
    have hpq_ltN : (q.1 : ℝ) * (q.2 : ℝ) ≤ (N : ℝ) := by
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
      rw [← hcast]; exact_mod_cast hprodN
    have hq1le : (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
      have hq2ge : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqp.one_le
      nlinarith [show (0 : ℝ) < (q.1 : ℝ) by exact_mod_cast hpp.pos]
    have hq2le : (q.2 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
      have hq1ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hpp.two_le
      have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hqp.pos
      nlinarith
    have hq1N : (q.1 : ℝ) ≤ (N : ℝ) := le_trans hq1le hpq_ltN
    have hq2N : (q.2 : ℝ) ≤ (N : ℝ) := le_trans hq2le hpq_ltN
    have hyeq : (N : ℝ) ^ kappa1 = 2 * y := by rw [hydef]; ring
    have hq1geR : (N : ℝ) ^ kappa1 ≤ (q.1 : ℝ) := hκ
    have hq1_gt_y : y < (q.1 : ℝ) := by
      rw [hyeq] at hq1geR
      nlinarith [show (0 : ℝ) < y by linarith]
    have hq1_gt_floor : ⌊y⌋₊ < q.1 := by
      have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have h1 : (⌊y⌋₊ : ℝ) < (q.1 : ℝ) := lt_of_le_of_lt hle hq1_gt_y
      exact_mod_cast h1
    have hq1_le_floorN : q.1 ≤ ⌊(N : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]; exact_mod_cast hq1N
    have hq2_gt_y : y < (q.2 : ℝ) := by
      have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hpqlt
      linarith
    have hq2_gt_floor : ⌊y⌋₊ < q.2 := by
      have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have h1 : (⌊y⌋₊ : ℝ) < (q.2 : ℝ) := lt_of_le_of_lt hle hq2_gt_y
      exact_mod_cast h1
    have hq2_le_floorN : q.2 ≤ ⌊(N : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]; exact_mod_cast hq2N
    refine ⟨?_, ?_⟩
    · rw [hPset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq1_gt_floor, hq1_le_floorN⟩, hpp⟩
    · rw [hPset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq2_gt_floor, hq2_le_floorN⟩, hqp⟩
  -- sum over pairs of reciprocal products at most square of full prime sum
  have hpair_le : ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
      (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    let f : ℕ × ℕ → ℝ := fun x => (1 : ℝ) / (x.1 : ℝ) * (1 : ℝ) / (x.2 : ℝ)
    have hterm : ∀ q ∈ P,
        (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) = f q := by
      intro q hq
      have hq1 : (q.1 : ℝ) ≠ 0 := by
        have := (refpair_props_q7v4t9 hN2' (hP q hq)).1.pos
        exact_mod_cast (show q.1 ≠ 0 by omega)
      have hq2 : (q.2 : ℝ) ≠ 0 := by
        have := (refpair_props_q7v4t9 hN2' (hP q hq)).2.1.pos
        exact_mod_cast (show q.2 ≠ 0 by omega)
      dsimp [f]
      field_simp
    rw [Finset.sum_congr rfl hterm]
    let S := P
    have hsumimg : ∑ q ∈ S, f q = ∑ x ∈ S.image id, f x := by
      symm
      exact Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)
    rw [hsumimg]
    have hsubimg : S.image id ⊆ Pset ×ˢ Pset := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr (hsub q hq)
    have h1 : ∑ q ∈ S, f q ≤ ∑ x ∈ Pset ×ˢ Pset, f x := by
      rw [hsumimg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubimg
        (fun x _ _ => by
          rw [show f x = (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) by dsimp [f]; ring]
          positivity)
    have h2 : ∑ x ∈ Pset ×ˢ Pset, f x = (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := by
      rw [Finset.sum_product, sq]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      dsimp [f]; ring
    linarith [h1, h2]
  have hSnonneg : 0 ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by apply Finset.sum_nonneg; intro p _; positivity
  have hSle : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ≤ Cb := hsumP
  calc ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
      ≤ (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := hpair_le
    _ ≤ Cb ^ 2 := by nlinarith [hSnonneg, hSle, hCbpos]
theorem X_bound_P_q7v4t9 (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ (1 + δ) * (N : ℝ) *
            (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
              Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    (LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_real LeanLab.PNTPort.psi_explicit_strong)
  have hlogn : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      max 6 (max (6 / δ) (3 * Real.log (max X0 2))) ≤ Real.log (N : ℝ) ∧ 2 ≤ N := by
    filter_upwards [hlogn.eventually (Filter.eventually_ge_atTop
        (max 6 (max (6 / δ) (3 * Real.log (max X0 2))))),
      Filter.eventually_ge_atTop (2 : ℕ)] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEv
  refine ⟨N0, fun N hN hEven P hP => ?_⟩
  obtain ⟨hlogNbig, hN2⟩ := hN0 N hN
  have hN2' : 2 ≤ N := hN2
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  simp only [max_le_iff] at hlogNbig
  obtain ⟨hL6, h6, hX0big⟩ := hlogNbig
  have hX0pos : 0 < max X0 2 := by have : (2 : ℝ) ≤ max X0 2 := le_max_right _ _; linarith
  have hsumle : ∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
      ≤ ∑ q ∈ P,
        (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by
    apply Finset.sum_le_sum
    intro q hq
    set X : ℝ := (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) with hXdef
    obtain ⟨hpp, hqp, -, -, hpqlt, hsqrt, -, -, -, -, -, -, hlogthird⟩ :=
      refpair_props_q7v4t9 hN2' (hP q hq)
    have hp0 : (0 : ℝ) < q.1 := by exact_mod_cast hpp.pos
    have hq0 : (0 : ℝ) < q.2 := by exact_mod_cast hqp.pos
    have hXpos : 0 < X := by rw [hXdef]; positivity
    have hlogX : Real.log X = Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := rfl
    have hlogX_ge : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log X := by rw [hXdef]; exact hlogthird
    have hlogX_big : (2 : ℝ) ≤ Real.log X := by
      have h2 : (2 : ℝ) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by linarith
      linarith [hlogX_ge, h2]
    have hXgeX0 : X0 ≤ X := by
      have hlogX0 : Real.log (max X0 2) ≤ Real.log X := by
        have h3 : Real.log (max X0 2) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by
          have := hX0big
          have h1 : Real.log (max X0 2) = (1/3) * (3 * Real.log (max X0 2)) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hX0big (by norm_num)
        linarith [h3, hlogX_ge]
      have hmaxpos : 0 < max X0 2 := hX0pos
      have hmaxle : max X0 2 ≤ X := (Real.log_le_log_iff hmaxpos hXpos).mp hlogX0
      exact le_trans (le_max_left _ _) hmaxle
    have hcard : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card =
        Nat.primeCounting (N / (q.1 * q.2)) := sws_card_range_prime_a7m4 _
    have hfloor : ⌊X⌋₊ = N / (q.1 * q.2) := by
      rw [hXdef]
      have hcast : (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_div_eq_div]
    have hpi := hX0 X hXgeX0
    rw [hfloor] at hpi
    have hcardR : (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) =
        (Nat.primeCounting (N / (q.1 * q.2)) : ℝ) := by exact_mod_cast hcard
    have hτ : X / Real.log X + 2 * X / Real.log X ^ 2 ≤ (1 + δ) * X / Real.log X := by
      have hlogXpos : 0 < Real.log X := by linarith [hlogX_big]
      have h2 : 2 / Real.log X ≤ δ := by
        rw [div_le_iff₀ hlogXpos]
        have hL3 : (2 : ℝ) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by linarith
        have h1 : δ * ((1 / 3 : ℝ) * Real.log (N : ℝ)) ≤ δ * Real.log X := mul_le_mul_of_nonneg_left hlogX_ge hδ.le
        have h6' : 6 ≤ δ * Real.log (N : ℝ) := by
          have := (div_le_iff₀ hδ).mp h6
          linarith
        have h3 : δ * ((1 / 3 : ℝ) * Real.log (N : ℝ)) =
            (δ * Real.log (N : ℝ)) * (1 / 3) := by ring
        nlinarith
      have e : 2 * X / Real.log X ^ 2 = (X / Real.log X) * (2 / Real.log X) := by field_simp [hlogXpos.ne']
      rw [e]
      have hXlog_nonneg : 0 ≤ X / Real.log X := div_nonneg hXpos.le hlogXpos.le
      have hmul2 := mul_le_mul_of_nonneg_left h2 hXlog_nonneg
      have hrew : (1 + δ) * X / Real.log X = X / Real.log X + X / Real.log X * δ := by field_simp [hlogXpos.ne']
      linarith [hmul2, hrew]
    have hsummand : (1 + δ) * X / Real.log X =
        (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log X)) := by
      rw [hXdef]
      have hpq0 : (0 : ℝ) < (q.1 : ℝ) * (q.2 : ℝ) := mul_pos hp0 hq0
      have hlogXpos : 0 < Real.log X := by linarith [hlogX_big]
      field_simp [hpq0.ne', hlogXpos.ne']
    calc (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
        = (Nat.primeCounting (N / (q.1 * q.2)) : ℝ) := hcardR
      _ ≤ X / Real.log X + 2 * X / Real.log X ^ 2 := hpi
      _ ≤ (1 + δ) * X / Real.log X := hτ
      _ = (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log X)) := hsummand
      _ = (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by rw [← hlogX]
  calc ∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
      ≤ ∑ q ∈ P,
          (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := hsumle
    _ = (1 + δ) * (N : ℝ) *
          (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by
        rw [Finset.mul_sum]

theorem switchedSum_nonneg_P_q7v4t9 {N : ℕ} (hN : 2 ≤ N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ q ∈ P, q ∈ refinedPairs N) :
    0 ≤ ∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
      Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) := by
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  apply Finset.sum_nonneg
  intro q hq
  obtain ⟨hpp, hqp, -, -, -, -, -, hplt, -, -, -, -, hlog⟩ :=
    refpair_props_q7v4t9 hN (hP q hq)
  have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hpp.pos
  have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hqp.pos
  have hlogpos : 0 < Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by
    have hposN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlt : (q.1 : ℝ) * (q.2 : ℝ) < (N : ℝ) := by
      have hprod : q.1 * q.2 ≤ N := by
        obtain ⟨-, -, -, -, -, -, -, -, -, hpN, -, -, -⟩ := refpair_props_q7v4t9 hN (hP q hq)
        exact hpN
      have hltQ : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) := by
        have hposN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hlt23 : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, h23, -, -⟩ := refpair_props_q7v4t9 hN (hP q hq)
          exact h23
        have h1 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        exact lt_of_lt_of_le hlt23 h1
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
      rwa [hcast] at hltQ
    exact Real.log_pos (one_lt_div (mul_pos hq1pos hq2pos) |>.mpr hlt)
  exact one_div_nonneg.mpr (mul_pos (mul_pos hq1pos hq2pos) hlogpos).le

theorem switchedSum_le_P_q7v4t9 :
    ∃ C2 : ℝ, 0 < C2 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) ≤ C2 / Real.log (N : ℝ) := by
  obtain ⟨Cb, hCbpos, N0, hN0⟩ := sum_recip_refsubset_q7v4t9
  refine ⟨3 * Cb, by positivity, max N0 2, fun N hN P hP => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hpoint : ∀ q ∈ P,
      1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))
        ≤ (3 / Real.log (N : ℝ)) * (1 / ((q.1 : ℝ) * (q.2 : ℝ))) := by
    intro q hq
    obtain ⟨hpp, hqp, -, -, -, -, -, -, -, -, -, -, hlogthird⟩ :=
      refpair_props_q7v4t9 hN2 (hP q hq)
    have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hpp.pos
    have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hqp.pos
    have hlogpos : 0 < Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by
      have hpos : 0 < (1 / 3 : ℝ) * Real.log (N : ℝ) := by positivity
      linarith
    have hkey : Real.log (N : ℝ) ≤
        3 * Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by linarith
    rw [div_mul_eq_mul_div, one_div, one_div]
    field_simp [mul_pos hq1pos hq2pos |>.ne', hLpos.ne', hlogpos.ne']
    nlinarith
  calc (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))))
      ≤ ∑ q ∈ P, (3 / Real.log (N : ℝ)) * (1 / ((q.1 : ℝ) * (q.2 : ℝ))) :=
        Finset.sum_le_sum hpoint
    _ = (3 / Real.log (N : ℝ)) *
          ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (3 / Real.log (N : ℝ)) * Cb :=
        mul_le_mul_of_nonneg_left (hN0 N hN0' P hP) (by positivity)
    _ = (3 * Cb) / Real.log (N : ℝ) := by ring

theorem switchedMain_nonneg_P_q7v4t9 {N : ℕ} (hN : 2 ≤ N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ q ∈ P, q ∈ refinedPairs N) :
    0 ≤ 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
      (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
        Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hCN := (CN_pos N).le
  have hS := switchedSum_nonneg_P_q7v4t9 hN hP
  positivity

theorem switchedMain_le_P_q7v4t9 :
    ∃ K0 : ℝ, 0 < K0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
          (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) ≤ K0 * Θ N := by
  obtain ⟨C2, hC2, N0, hN0⟩ := switchedSum_le_P_q7v4t9
  refine ⟨8 * C2, by positivity, max N0 2, fun N hN hEven P hP => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hs := hN0 N hN0' P hP
  have hCN := (CN_pos N).le
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hmul : 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))))
      ≤ 8 * CN N * (N : ℝ) / Real.log (N : ℝ) * (C2 / Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have heq : 8 * CN N * (N : ℝ) / Real.log (N : ℝ) * (C2 / Real.log (N : ℝ))
      = (8 * C2) * Θ N := by
    unfold Θ
    field_simp [hLpos.ne']
  rwa [heq] at hmul

theorem exception_bound_P_q7v4t9 (η : ℝ) (hη : 0 < η) (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) <
              Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B))
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product P
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
        ≤ (η / 4) * Θ N := by
  obtain ⟨Cb, hCbpos, NC, hNC⟩ := sum_recip_refsubset_q7v4t9
  obtain ⟨Nz, hNz⟩ := sws_z_bounds_a7m4 B hB
  obtain ⟨N1, h1⟩ := poly_le_etaTheta_c_q7v4t9 (η := η / 8) (by positivity) (C := Cb)
    hCbpos.le (a := (1 / 2 : ℝ)) (by norm_num) (b := 0) (by norm_num)
  obtain ⟨N2, h2⟩ := poly_le_etaTheta_c_q7v4t9 (η := η / 8) (by positivity) (C := 4)
    (by norm_num) (a := (5 / 6 : ℝ)) (by norm_num) (b := 0) (by norm_num)
  refine ⟨max (max (max NC Nz) (max N1 N2)) 4096, fun N hN hEven P hP => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNC', hNz'⟩, ⟨hN1', hN2'⟩⟩, hN4096⟩ := hN
  have hN2n : 2 ≤ N := by omega
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  obtain ⟨hz2, -, -, -, hzsq, -, -, hQpos, hzpos⟩ := hNz N hNz'
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  have hz_le : z ≤ Real.sqrt (N : ℝ) := by
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h14 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by rw [hl4]; linarith
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      exact le_trans h14 (Real.log_le_log (by norm_num) h4)
    have hpow1 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
    have hQle : Q ≤ (N : ℝ) := by
      rw [hQdef]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos B)]
      have hsqrtN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
                (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      nlinarith
    have hzsqle : z ^ 2 ≤ N := by rw [hzsq, hQdef]; exact hQle
    have hsqrt_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have hznonneg : 0 ≤ z := Real.sqrt_nonneg _
    have hsnn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    rw [← hsqrt_sq] at hzsqle
    exact (pow_le_pow_iff_left₀ (n := 2) hznonneg hsnn (by norm_num)).mp hzsqle
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product P (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hTdec := sws_T_filter_card_eq_sum_P_q7v4t9 N P (fun n : ℕ => ((n : ℝ) < z))
  have hleft : ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T)) : ℝ)
      = ∑ q ∈ P,
          ((Finset.card (Finset.filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
              ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
            (Finset.range (N + 1)))) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hTdec
  change ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T)) : ℝ) ≤ (η / 4) * Θ N
  rw [hleft]
  have hper : ∀ q ∈ P,
      ((Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)))) : ℝ)
      ≤ z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1 := by
    intro q hq
    obtain ⟨hpp, hqp, -, -, -, -, -, -, -, hpN, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2n (hP q hq)
    let d : ℕ := q.1 * q.2
    have hd0 : 0 < d := Nat.mul_pos hpp.pos hqp.pos
    have hsub : Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)) ⊆
        (Finset.range (N + 1)).filter
          (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z) := by
      intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
    have hcard := Finset.card_le_card hsub
    have hbound := sws_card_lt_bound_a7m4 N d hd0 hzpos.le
    have hcast : ((Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)))) : ℝ)
        ≤ (((Finset.card ((Finset.range (N + 1)).filter
          (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z))) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hdeq : z / ((d : ℕ) : ℝ) = z / ((q.1 : ℝ) * (q.2 : ℝ)) := by dsimp [d]; push_cast; ring
    linarith [hcast, hbound, hdeq]
  have hsumle := Finset.sum_le_sum hper
  have hsumform : ∑ q ∈ P, (z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1)
      = z * (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) + ((P.card : ℝ) * 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [mul_one] at hsumform
  have hrecip := hNC N hNC' P hP
  have hrecsum : 0 ≤ ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    apply Finset.sum_nonneg; intro q _; positivity
  have hcardP := card_refsubset_q7v4t9 hN2n hP
  have hzrec : z * (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
      Cb * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hzNF : z ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow] using hz_le
    calc z * ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Cb :=
          mul_le_mul hzNF hrecip hrecsum (Real.rpow_nonneg hNpos.le _)
      _ = Cb * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hb1 := h1 N hN1'
  have hb2 := h2 N hN2'
  have hc1 : Cb * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (η / 8) * Θ N := by
    simpa using hb1
  have hc2 : 4 * (N : ℝ) ^ (5 / 6 : ℝ) ≤ (η / 8) * Θ N := by
    simpa using hb2
  calc ∑ q ∈ P,
          ((Finset.card (Finset.filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
              ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
            (Finset.range (N + 1)))) : ℝ)
      ≤ ∑ q ∈ P, (z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1) := hsumle
    _ = z * (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) + (P.card : ℝ) := hsumform
    _ ≤ Cb * (N : ℝ) ^ (1 / 2 : ℝ) + 4 * (N : ℝ) ^ (5 / 6 : ℝ) :=
        add_le_add hzrec hcardP
    _ ≤ (η / 8) * Θ N + (η / 8) * Θ N := add_le_add hc1 hc2
    _ = (η / 4) * Θ N := by ring
set_option maxHeartbeats 2000000 in
theorem main_bound_P_q7v4t9 (C : ℝ) (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
          (∑ q ∈ P,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
            * Task363.localDensity N (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B))
            * (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve 2 +
                C * (Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ^ (-(1 / 3 : ℝ)))
          ≤ 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
              (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
                Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + η * Θ N := by
  intro η hη B hB
  obtain ⟨K0, hK0pos, NK0, hK0le⟩ := switchedMain_le_P_q7v4t9
  obtain ⟨C2, hC2pos, NC2, hC2le⟩ := switchedSum_le_P_q7v4t9
  set δ : ℝ := min 1 (η / (32 * (K0 + 1))) with hδdef
  have hK1pos : 0 < K0 + 1 := by linarith
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : δ ≤ η / (32 * (K0 + 1)) := min_le_right _ _
  set εv : ℝ := min 1 (η / (8 * (K0 + 1))) with hεvdef
  have hεvpos : 0 < εv := lt_min (by norm_num) (by positivity)
  have hεv1 : εv ≤ 1 := min_le_left _ _
  have hεvη : εv ≤ η / (8 * (K0 + 1)) := min_le_right _ _
  obtain ⟨NX, hNX⟩ := X_bound_P_q7v4t9 δ hδpos
  obtain ⟨NV, hNV⟩ := sws_V_bound_a7m4 B hB εv hεvpos
  obtain ⟨NV1, hNV1⟩ := sws_V_bound_a7m4 B hB 1 (by norm_num)
  obtain ⟨Nz, hNz⟩ := sws_z_bounds_a7m4 B hB
  obtain ⟨NE, hNE⟩ := sws_logQ_neg_third_le_a7m4 B
    (18 * C2 * Real.exp (-eulerMascheroniConstant) * C) (η / 2) hB (by positivity) (by positivity)
  refine ⟨max 2 (max NK0 (max NC2 (max NX (max NV (max NV1 (max Nz NE)))))), ?_⟩
  intro N hEven hN P hP
  simp only [max_le_iff] at hN
  obtain ⟨hNge2, hNK0', hNC2', hNX', hNV', hNV1', hNz', hNE'⟩ := hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hThetaPos : 0 < Θ N := Θ_pos hNge2
  set Ssum : ℝ := ∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
    Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) with hSsumdef
  set MainP : ℝ := 8 * CN N * (N : ℝ) / Real.log (N : ℝ) * Ssum with hMainPdef
  have hSsum_nonneg : 0 ≤ Ssum := by
    rw [hSsumdef]
    exact switchedSum_nonneg_P_q7v4t9 hNge2 hP
  have hMainP_nonneg : 0 ≤ MainP := by
    rw [hMainPdef]
    exact switchedMain_nonneg_P_q7v4t9 hNge2 hP
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  have hXle := hNX N hNX' hEven P hP
  have hVle := hNV N hNV' hEven
  have hVle1 := hNV1 N hNV1' hEven
  have hK0b := hK0le N hNK0' hEven P hP
  have hC2b := hC2le N hNC2' P hP
  have hEpos : 0 < Real.exp eulerMascheroniConstant := Real.exp_pos _
  have hCNpos : 0 < CN N := CN_pos N
  have hVnonneg : 0 ≤ Task363.localDensity N z := (Task363.localDensity_pos hEven z).le
  have hBsum_nonneg : 0 ≤ ∑ q ∈ P,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) := by
    apply Finset.sum_nonneg; intro q _; positivity
  -- first piece: main term
  have hfirst : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * Real.exp eulerMascheroniConstant
      ≤ MainP + (η / 8) * Θ N := by
    have hprod1 : (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * Task363.localDensity N z * Real.exp eulerMascheroniConstant
        = (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * (Task363.localDensity N z * Real.exp eulerMascheroniConstant) := by ring
    rw [hprod1]
    have hstep : (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * (Task363.localDensity N z * Real.exp eulerMascheroniConstant)
        ≤ ((1 + δ) * (N : ℝ) * Ssum) * ((8 + εv) * CN N / Real.log (N : ℝ)) := by
      have hVnn : 0 ≤ Task363.localDensity N z * Real.exp eulerMascheroniConstant := mul_nonneg hVnonneg hEpos.le
      have hXnn : 0 ≤ (1 + δ) * (N : ℝ) * Ssum := mul_nonneg (mul_nonneg (by linarith [hδpos]) hN0r.le) (hSsum_nonneg)
      exact mul_le_mul hXle hVle hVnn hXnn
    have hfactor : ((1 + δ) * (N : ℝ) * Ssum) * ((8 + εv) * CN N / Real.log (N : ℝ))
        ≤ ((1 + δ) * (8 + εv) / 8) * MainP := by
      rw [hMainPdef]
      have hEq : ((1 + δ) * (N : ℝ) * Ssum) * ((8 + εv) * CN N / Real.log (N : ℝ))
          = ((1 + δ) * (8 + εv) / 8) * (8 * CN N * (N : ℝ) / Real.log (N : ℝ) * Ssum) := by
        ring
      rw [hEq]
    have hfac : (1 + δ) * (8 + εv) / 8 ≤ 1 + η / (8 * (K0 + 1)) := by
      have hK1 : 0 < K0 + 1 := by linarith
      have hpos : 0 < η / (8 * (K0 + 1)) := by exact div_pos hη (by nlinarith [hK1])
      have hcross : δ * εv ≤ δ := by nlinarith [hεv1, hδpos]
      have h1 : (1 + δ) * (8 + εv) = 8 + 8 * δ + εv + δ * εv := by ring
      have h2 : 8 * δ + εv + δ * εv ≤ 9 * δ + εv := by linarith [hcross]
      have h3 : 9 * δ + εv ≤ 9 * (η / (32 * (K0 + 1))) + η / (8 * (K0 + 1)) := by nlinarith [hδη, hεvη]
      have h4 : 9 * (η / (32 * (K0 + 1))) + η / (8 * (K0 + 1)) =
          (13 / 32) * (η / (K0 + 1)) := by
        field_simp [hK1.ne'] <;> ring
      have h5 : (13 / 32 : ℝ) * (η / (K0 + 1)) ≤ η / (K0 + 1) := by nlinarith [show (0 : ℝ) ≤ η / (K0 + 1) by exact div_nonneg hη.le (by linarith [hK1pos])]
      have h6 : η / (K0 + 1) = 8 * (η / (8 * (K0 + 1))) := by field_simp [hK1.ne'] <;> ring
      rw [h1]
      have h7 : 8 + (8 * δ + εv + δ * εv) ≤ 8 + η / (K0 + 1) := by linarith
      have h8 : 8 * (1 + η / (8 * (K0 + 1))) = 8 + η / (K0 + 1) := by field_simp [hK1.ne'] <;> ring
      rw [← h8] at h7
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hstep2 : ((1 + δ) * (8 + εv) / 8) * MainP
        ≤ (1 + η / (8 * (K0 + 1))) * MainP :=
      mul_le_mul_of_nonneg_right hfac (by have := hMainP_nonneg; exact this)
    have hstep3 : (1 + η / (8 * (K0 + 1))) * MainP
        ≤ MainP + (η / 8) * Θ N := by
      have hsm_nonneg : 0 ≤ MainP := hMainP_nonneg
      have h1 : (1 + η / (8 * (K0 + 1))) * MainP
          = MainP + η / (8 * (K0 + 1)) * MainP := by ring
      rw [h1]
      have h2 : η / (8 * (K0 + 1)) * MainP ≤ η / (8 * (K0 + 1)) * (K0 * Θ N) := mul_le_mul_of_nonneg_left hK0b (by positivity)
      have h3 : η / (8 * (K0 + 1)) * (K0 * Θ N) ≤ (η / 8) * Θ N := by
        have hK1 : 0 < K0 + 1 := by linarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hThetaPos]
      linarith
    linarith [hstep, hfactor, hstep2, hstep3]
  -- error piece
  have herror : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      ≤ (η / 2) * Θ N := by
    have hX2 : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ 2 * (N : ℝ) * Ssum := by
      have h1 := hXle
      have h2 : (1 + δ) * (N : ℝ) * Ssum ≤ 2 * (N : ℝ) * Ssum := by
        have hsws := hSsum_nonneg
        nlinarith [hN0r, hsws, hδ1]
      linarith
    have hX3 : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ 2 * (N : ℝ) * (C2 / Real.log (N : ℝ)) := by
      have := hC2b
      have hLpos := hLpos
      have h1 : 2 * (N : ℝ) * Ssum ≤ 2 * (N : ℝ) * (C2 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have hVbound : Task363.localDensity N z ≤
        9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ) := by
      have hposE : (0 : ℝ) < Real.exp (-eulerMascheroniConstant) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right hVle1 hposE.le
      have he : Real.exp eulerMascheroniConstant * Real.exp (-eulerMascheroniConstant) = 1 := by rw [← Real.exp_add]; norm_num
      have hEq : Task363.localDensity N z * Real.exp eulerMascheroniConstant *
          Real.exp (-eulerMascheroniConstant) = Task363.localDensity N z := by
        rw [mul_assoc, he, mul_one]
      have hEq2 : (8 + 1) * CN N / Real.log (N : ℝ) * Real.exp (-eulerMascheroniConstant) =
          9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ) := by ring
      linarith [hm, hEq, hEq2]
    have hXV : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z
        ≤ 18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N := by
      have h1 := mul_le_mul hX3 hVbound hVnonneg (by positivity)
      have hEq : (2 * (N : ℝ) * (C2 / Real.log (N : ℝ))) *
          (9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ))
          = 18 * C2 * Real.exp (-eulerMascheroniConstant) *
              (CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by
        field_simp [hLpos.ne'] <;> ring
      rw [hEq] at h1
      rw [show Θ N = CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2 from rfl]
      exact h1
    have hEsmall := hNE N hNE'
    have hEq3 : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        = ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by ring
    rw [hEq3]
    have h1 : ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        ≤ (18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N) *
            (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_right hXV (by positivity)
    have h2 : (18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N) *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        = (18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
            (Real.log Q) ^ (-(1 / 3 : ℝ))) * Θ N := by ring
    rw [h2] at h1
    have h3 : 18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
          (Real.log Q) ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
      simpa [hQdef] using hEsmall
    calc ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        ≤ (18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
            (Real.log Q) ^ (-(1 / 3 : ℝ))) * Θ N := h1
      _ ≤ (η / 2) * Θ N := mul_le_mul_of_nonneg_right h3 hThetaPos.le
  -- combine
  have hFs := LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two
  calc (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve 2 +
              C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      = (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * Real.exp eulerMascheroniConstant
        + (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by
        rw [hFs]; ring
    _ ≤ (MainP + (η / 8) * Θ N) + (η / 2) * Θ N := add_le_add hfirst herror
    _ ≤ MainP + η * Θ N := by nlinarith [hThetaPos]



theorem Xq_ge_q7v4t9 {N : ℕ} (hN : 4096 ≤ N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ q ∈ P, q ∈ refinedPairs N)
    {q : ℕ × ℕ} (hq : q ∈ P) :
    (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((N / (q.1 * q.2) : ℕ) : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hpp, hqp, -, -, -, -, -, -, -, -, hprod_lt, -, -⟩ :=
    refpair_props_q7v4t9 hN2 (hP q hq)
  have hrpos : 0 < q.1 * q.2 := Nat.mul_pos hpp.pos hqp.pos
  have hrRpos : (0 : ℝ) < (q.1 * q.2 : ℕ) := by exact_mod_cast hrpos
  have hprod_ltR : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := hprod_lt
  have hN13_lt : (N : ℝ) ^ (1 / 3 : ℝ) < (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hrRpos]
    have hmul : (N : ℝ) ^ (1 / 3 : ℝ) * ((q.1 * q.2 : ℕ) : ℝ) <
        (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
      mul_lt_mul_of_pos_left hprod_ltR (Real.rpow_pos_of_pos hNpos _)
    have heq : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rwa [heq] at hmul
  have hN14_ge : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h8 : (8 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 4096 ≤ N by omega)
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (4 : ℕ)) h8
      (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    have e : ((8 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (8 : ℝ) := by
      rw [← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [e] at h
  have hN12_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have h2 : (2 : ℝ) ^ (12 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 4096 ≤ N by omega)
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ)) h2
      (by norm_num : (0 : ℝ) ≤ (1 / 12 : ℝ))
    have e : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) = (2 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [e] at h
  have hN13_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≥ (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
    have hsplit : (N : ℝ) ^ (1 / 3 : ℝ) =
        (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    rw [hsplit]
    have hmul : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
        (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN12_ge2 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
      linarith
    linarith
  have hfloor : ((N / (q.1 * q.2) : ℕ) : ℝ) =
      ((⌊(N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
    rw [Nat.floor_div_eq_div]
  have hlt_floor := Nat.lt_floor_add_one ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ))
  have hlt_nat : (N : ℝ) ^ (1 / 4 : ℝ) < ((N / (q.1 * q.2) : ℕ) : ℝ) := by
    rw [hfloor]
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) :=
      le_of_lt (lt_of_le_of_lt hN13_ge hN13_lt)
    linarith [hlt_floor]
  exact le_of_lt hlt_nat

theorem U_aggregate_P_q7v4t9 {N : ℕ} (hN : 4096 ≤ N)
    (Pair : Finset (ℕ × ℕ)) (hPair : ∀ q ∈ Pair, q ∈ refinedPairs N) (e : ℕ)
    (p : Σ d : ℕ, DirichletCharacter ℂ d) :
    (∑ q ∈ Pair,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0)
      = ∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then
              (if r ∈ Pair.image (fun q : ℕ × ℕ => q.1 * q.2)
                then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0 := by
  classical
  have hN2 : 2 ≤ N := by omega
  set P : Finset (ℕ × ℕ) := Pair with hP
  set prod : ℕ × ℕ → ℕ := fun q => q.1 * q.2 with hprod
  have hinj : Set.InjOn prod (P : Set (ℕ × ℕ)) := by
    intro q hq q' hq' heq
    obtain ⟨hq1P, hq2P, -, -, hlt, -, -, -, -, -, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hPair q (by simpa [hP] using hq))
    obtain ⟨hq'1P, hq'2P, -, -, hlt', -, -, -, -, -, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hPair q' (by simpa [hP] using hq'))
    have h := sw349_mul_prime_unique_a7m4 hq1P hq2P hq'1P hq'2P hlt hlt' heq
    exact Prod.ext h.1 h.2
  set S : Finset ℕ := P.image prod with hS
  set Fpre : ℕ → ℂ := fun r =>
    if Nat.Coprime r e then
      p.2 ((r : ℕ) : ZMod p.1) *
        ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime,
          if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
    else 0 with hFpre
  have hL : (∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0) = ∑ r ∈ S, Fpre r := by
    rw [hS, Finset.sum_image hinj]
  have hsubS : S ⊆ Finset.Ioc 1 N := by
    intro r hr
    rw [hS, Finset.mem_image] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, hprodle, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hPair q (by simpa [hP] using hq))
    have hgt1 : 1 < q.1 * q.2 := by
      have h4 : 2 * 2 ≤ q.1 * q.2 := Nat.mul_le_mul hq1P.two_le hq2P.two_le
      omega
    exact Finset.mem_Ioc.mpr ⟨hgt1, hprodle⟩
  set G : ℕ → ℂ := fun r =>
    ∑ m ∈ Finset.Ioc 0 N,
      if r * m ≤ N then
        (if Nat.Coprime r e then
          (if r ∈ S then (1 : ℂ) else 0) else 0) *
        (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
        p.2 (((r * m : ℕ)) : ZMod p.1)
      else 0 with hG
  have hR1 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, G r := by
    symm
    apply Finset.sum_subset hsubS
    intro r hrI hrS
    rw [hG]
    beta_reduce
    apply Finset.sum_eq_zero
    intro m _
    have hrnot : r ∉ S := hrS
    simp [hrnot]
  have hRG : ∀ r ∈ S, G r = Fpre r := by
    intro r hrS
    have hrI : r ∈ Finset.Ioc 1 N := hsubS hrS
    have hrpos : 0 < r := by
      have := (Finset.mem_Ioc.mp hrI).1
      omega
    rw [hG, hFpre]
    beta_reduce
    by_cases hrc : Nat.Coprime r e
    ·
      have hpm : ∀ m : ℕ, p.2 (((r * m : ℕ)) : ZMod p.1) =
          p.2 ((r : ℕ) : ZMod p.1) * p.2 ((m : ℕ) : ZMod p.1) := by
        intro m
        rw [← map_mul]
        congr 1
        push_cast <;> ring
      have hinner : (∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then (if r ∈ S then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0) =
          p.2 ((r : ℕ) : ZMod p.1) *
            ∑ m ∈ Finset.Ioc 0 N,
              if m.Prime ∧ r * m ≤ N then
                (if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        have hS1 : (if r ∈ S then (1 : ℂ) else 0) = 1 := if_pos hrS
        by_cases hcut : r * m ≤ N
        · rw [if_pos hcut, if_pos hrc, hS1, one_mul, hpm m]
          by_cases hmp : m.Prime
          · by_cases hmc : Nat.Coprime m e
            · rw [if_pos ⟨hmp, hmc⟩, if_pos ⟨hmp, hcut⟩, if_pos hmc]
              ring
            · rw [if_neg (fun h => hmc h.2), if_pos ⟨hmp, hcut⟩, if_neg hmc]
              ring
          · rw [if_neg (fun h => hmp h.1), if_neg (fun h => hmp h.1)]
            ring
        · rw [if_neg hcut, if_neg (fun h => hcut h.2)]
          ring
      rw [hinner, sw349_sum_Ioc_prime_a7m4 hrpos
        (fun m => if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)]
      rw [if_pos hrc]
    · rw [if_neg hrc, if_neg hrc]
      apply Finset.sum_eq_zero
      intro m _
      simp [hrc]
  have hR2 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, Fpre r := by
    rw [hR1]
    exact Finset.sum_congr rfl hRG
  have hRHS : (∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then
          (if Nat.Coprime r e then
            (if r ∈ S then (1 : ℂ) else 0) else 0) *
          (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
          p.2 (((r * m : ℕ)) : ZMod p.1)
        else 0) = ∑ r ∈ Finset.Ioc 1 N, G r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hG]
  rw [hL, ← hR2, ← hRHS]


set_option maxHeartbeats 12000000 in
theorem nonprincipal_P_q7v4t9 :
    ∃ C : ℝ, 0 < C ∧ ∃ N1 : ℕ, ∀ {N D : ℕ} {Pair : Finset (ℕ × ℕ)},
      N1 ≤ N → 4096 ≤ N → 2 ≤ D → D ≤ N →
      ((D : ℝ) ^ 2 ≤ 4 * (N : ℝ)) →
      ((D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (20 : ℝ)) →
      (∀ q ∈ Pair, q ∈ refinedPairs N) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ Pair, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  classical
  obtain ⟨Cb, hCb, hbil⟩ := sw349_bilinear_prim_le_a7m4
  obtain ⟨c0, hc0, K0, Npi, hpi⟩ := sw349_piChi_le_a7m4
  obtain ⟨Ctot, hCtot, hsumtot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  obtain ⟨Xlog, hXlog1, hXlog⟩ := sw349_log40_le_sqrt_a7m4
  obtain ⟨Xpow, hXpow1, hXpow⟩ := sw349_log16_le_rpow_a7m4
  obtain ⟨Xdec, hXdec1, hXdec⟩ := sw349_log_pow_exp_decay_a7m4 (d := c0 / 2) (by positivity) 17
  obtain ⟨Xpi, hXpi⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
      (Filter.eventually_ge_atTop Npi))
  set Kp : ℝ := max K0 0 with hKp
  set Ctp : ℝ := max Ctot 0 with hCtp
  set Cbp : ℝ := max Cb 0 with hCbp
  set Cfin : ℝ := 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 with hCfin
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hCtp0 : 0 ≤ Ctp := le_max_right _ _
  have hCbp0 : 0 ≤ Cbp := le_max_right _ _
  have hKpK : K0 ≤ Kp := le_max_left _ _
  have hCtpC : Ctot ≤ Ctp := le_max_left _ _
  have hCbpC : Cb ≤ Cbp := le_max_left _ _
  have hCfinpos : 0 < Cfin := by rw [hCfin]; positivity
  obtain ⟨Crec, hCrec, Nrec, hNrec⟩ := sum_recip_refsubset_q7v4t9
  let N1 : ℕ := max (max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096) Nrec
  have hCtp_pos : 0 < Ctp := lt_of_lt_of_le hCtot (le_max_left _ _)
  have hCbp_pos : 0 < Cbp := lt_of_lt_of_le hCb (le_max_left _ _)
  refine ⟨2 * Ctp * Cbp * (262144 + 2) + 2 * Ctp * Kp * Crec + 16 * Ctp, by positivity, N1, ?_⟩
  intro N D Pair hN1 hN4096 hD2 hDN hD2N hDle hPair
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD1 : 1 ≤ D := by omega
  have hlogN4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_a7m4 hN4096
  set L : ℝ := Real.log (N : ℝ) with hL
  have hL4 : (4 : ℝ) ≤ L := hlogN4
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogD_le : Real.log (D : ℝ) ≤ L := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    apply Real.log_le_log hDpos
    exact_mod_cast hDN
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hD1
  -- thresholds hold
  have hN1' : max (max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096) Nrec ≤ N := by
    dsimp only [N1] at hN1
    exact hN1
  simp only [max_le_iff] at hN1'
  obtain ⟨⟨⟨⟨hNA1, hNA2⟩, ⟨hNA3, hNA4⟩⟩, -⟩, hNNrec⟩ := hN1'
  have hNgeXlog : max Xlog 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xlog 1) ≤ N := hNA1
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXlog' : Xlog ≤ (N : ℝ) := le_trans (le_max_left _ _) hNgeXlog
  have hlog40 : L ^ 40 ≤ Real.sqrt (N : ℝ) := by
    have := hXlog (N : ℝ) hNgeXlog'
    simpa [hL] using this
  have hNgeXpow : max Xpow 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpow 1) ≤ N := hNA2
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog16 : L ^ 16 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have := hXpow (N : ℝ) (le_trans (le_max_left _ _) hNgeXpow)
    simpa [hL] using this
  have hNgeXdec : Xdec ≤ (N : ℝ) := by
    have hceil : Nat.ceil Xdec ≤ N := hNA3
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXpi : max Xpi 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpi 1) ≤ N := hNA4
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hdec17 : L ^ 17 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 := by
    have := hXdec (N : ℝ) hNgeXdec
    simpa [hL] using this
  have hNpi_le : Npi ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hXpi (N : ℝ) (le_trans (le_max_left _ _) hNgeXpi)
  set P : Finset (ℕ × ℕ) := Pair with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := by
    intro q hq; rw [hPdef] at hq; exact hPair q hq
  set U0 : ℝ := L ^ 9 / 262144 with hU0def
  have hU0_ge1 : (1 : ℝ) ≤ U0 := by
    rw [hU0def]
    have h4pow : (4 : ℝ) ^ 9 = 262144 := by norm_num
    have hL9 : (4 : ℝ) ^ 9 ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL4 9
    have hL9' : (262144 : ℝ) ≤ L ^ 9 := by rwa [h4pow] at hL9
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 262144)]
    linarith
  have hU0_nonneg : 0 ≤ U0 := by linarith
  set U : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun e p =>
    ∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0 with hUdef
  have hreduce :
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖ := by
    have hstep1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdI := Finset.mem_filter.mp hd
      have hdIcc := Finset.mem_Icc.mp hdI.1
      have hcop : d.Coprime N := hdI.2
      have hd1 : 1 ≤ d := hdIcc.1
      haveI : NeZero d := ⟨by omega⟩
      apply mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      have hpt : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
          ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ =
            ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        intro χ hχ
        have hp0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
        have hfac : (∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            χ ((N : ZMod d)⁻¹) *
              ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d) := by
          rw [Finset.mul_sum]
        have hNinv_norm : ‖χ ((N : ZMod d)⁻¹)‖ = 1 := by
          have hNu : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).2 hcop.symm
          have hNinvu : IsUnit ((N : ZMod d)⁻¹) := by
            obtain ⟨u, hu⟩ := hNu
            refine ⟨u⁻¹, ?_⟩
            rw [← hu]
            simp
          have h := χ.unit_norm_eq_one hNinvu.unit
          rwa [hNinvu.unit_spec] at h
        have hsum_eq : (∑ q ∈ P,
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩ := by
          simp only [hUdef]
          apply Finset.sum_congr rfl
          intro q _
          exact sw349_char_sum_eq_prim_sum_a7m4 χ q
        rw [hfac, hsum_eq, norm_mul, hNinv_norm, one_mul]
      have hFnn : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d, 0 ≤ ‖U (d / p.1) p‖ :=
        fun p => norm_nonneg _
      have hreg := LeanLab.PNTPort.BV.sum_erase_le_primSigma (q := d) (Q := D)
        hdIcc.2 (fun p : Σ d : ℕ, DirichletCharacter ℂ d => ‖U (d / p.1) p‖) hFnn
      have hsum_eq : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
          = ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        letI : DecidableEq (DirichletCharacter ℂ d) := fun a b => Classical.propDecidable (a = b)
        apply Finset.sum_congr rfl
        intro χ hχ
        exact hpt χ (Finset.mem_erase.mp hχ).1
      have hreg' : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)
          ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => 2 ≤ p.1 ∧ p.1 ∣ d), ‖U (d / p.1) p‖ := by
        refine (sw349_sum_erase_univ_congr_inst_a7m4 (1 : DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b)) _
            (fun χ : DirichletCharacter ℂ d =>
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)).trans_le hreg
      exact hsum_eq.trans_le hreg'
    refine hstep1.trans ?_
    have hstep2 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
              ‖U (d / p.1) p‖)
        ≤ ∑ d ∈ Finset.Icc 1 D,
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 := by
      have hle1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖)
          ≤ ∑ d ∈ Finset.Icc 1 D,
              (1 / (d.totient : ℝ)) *
                ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                    (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                  ‖U (d / p.1) p‖ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (Finset.sum_nonneg (fun p _ => norm_nonneg _)))
      refine hle1.trans ?_
      · apply Finset.sum_le_sum
        intro d hd
        have hset : (LeanLab.PNTPort.BV.primSigma D).filter
            (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1 ∧ p.1 ∣ d) =
            ((LeanLab.PNTPort.BV.primSigma D).filter
              (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1)).filter
              (fun p => p.1 ∣ d) := by
          ext p
          simp only [Finset.mem_filter, and_assoc]
        rw [Finset.mul_sum, hset, Finset.sum_filter]
    refine hstep2.trans ?_
    have hswap : (∑ d ∈ Finset.Icc 1 D,
          ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0)
        = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            ∑ d ∈ Finset.Icc 1 D,
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 :=
      Finset.sum_comm
    rw [hswap]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p.1 := by omega
    have hsh := sw349_dvd_sum_shift_a7m4 (D := D) (p := p.1) hp1 (fun e => ‖U e p‖)
      (fun e => norm_nonneg _)
    exact hsh
  refine hreduce.trans ?_
  set PA : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1) with hPA
  set Pbig : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => U0 < (p.1 : ℝ)) with hPbig
  set Psmall : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => ¬ U0 < (p.1 : ℝ)) with hPsmall
  have hswapE : (∑ p ∈ PA,
        (1 / (p.1.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
      = ∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) *
            ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
    calc (∑ p ∈ PA,
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
        = ∑ p ∈ PA, ∑ e ∈ Finset.Icc 1 D,
            (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
        _ = ∑ e ∈ Finset.Icc 1 D, ∑ p ∈ PA,
              (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) :=
            Finset.sum_comm
        _ = ∑ e ∈ Finset.Icc 1 D,
              (1 / (e.totient : ℝ)) *
                ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
  rw [hswapE]

  have hsplitE : ∀ e : ℕ,
      (∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖) =
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
          (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    intro e
    have h := Finset.sum_filter_add_sum_filter_not PA
      (fun p : Σ d : ℕ, DirichletCharacter ℂ d => U0 < (p.1 : ℝ))
      (fun p => (1 / (p.1.totient : ℝ)) * ‖U e p‖)
    simpa [hPbig, hPsmall] using h.symm
  have hsplit_sum : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      = (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
        (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    simp_rw [hsplitE]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_add]
  rw [hsplit_sum]
  have hPbig_eq : Pbig = (LeanLab.PNTPort.BV.primSigma D).filter
      (fun p => U0 < (p.1 : ℝ)) := by
    ext p
    simp only [hPbig, hPA, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, h2⟩, hgt⟩; exact ⟨hp, hgt⟩
    · rintro ⟨hp, hgt⟩
      have h1r : (1 : ℝ) < (p.1 : ℝ) := lt_of_le_of_lt hU0_ge1 hgt
      have h1 : 1 < p.1 := by exact_mod_cast h1r
      exact ⟨⟨hp, by omega⟩, hgt⟩
  have hLarge_core :
      (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
    have hinner_e : ∀ e : ℕ,
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Cb * L ^ 3 * ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
      intro e
      let Ae : ℕ → ℂ := fun r =>
        if Nat.Coprime r e then
          (if r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) then (1 : ℂ) else 0)
        else 0
      let Be : ℕ → ℂ := fun m =>
        if m ≤ N ∧ m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0
      have hA1 : ∀ r : ℕ, ‖Ae r‖ ≤ 1 := by
        intro r; dsimp only [Ae]; split_ifs <;> simp
      have hB1 : ∀ m : ℕ, ‖Be m‖ ≤ 1 := by
        intro m; dsimp only [Be]; split_ifs <;> simp
      have hAsup : ∀ r : ℕ, Ae r ≠ 0 →
          (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
        intro r hr
        dsimp only [Ae] at hr
        by_cases hc : Nat.Coprime r e
        · rw [if_pos hc] at hr
          have hrS : r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) := by
            by_contra h; rw [if_neg h] at hr; exact hr rfl
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hrS
          obtain ⟨hp1, hp2, -, -, hltq, -, -, -, -, hprodle, hprod_lt, hprod_ge, -⟩ :=
            refpair_props_q7v4t9 hN2 (hPsub q hq)
          exact ⟨hprod_ge, hprod_lt⟩
        · rw [if_neg hc] at hr; exact (hr rfl).elim
      have hBsup : ∀ m : ℕ, Be m ≠ 0 → 1 ≤ m ∧ m ≤ N := by
        intro m hm
        dsimp only [Be] at hm
        by_cases h : m ≤ N ∧ m.Prime ∧ Nat.Coprime m e
        · exact ⟨le_trans (by norm_num : (1 : ℕ) ≤ 2) h.2.1.two_le, h.1⟩
        · rw [if_neg h] at hm; exact (hm rfl).elim
      have hbe := hbil (N := N) (D := D) (U := U0) (Bexp := 20)
        (A := Ae) (B := Be) hN4096 hD1 hD2N hU0_ge1
        (by norm_num : (0 : ℝ) < 20) hDle hA1 hB1 hAsup hBsup
      have hUeq : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d,
          ‖U e p‖ = ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
            if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
        intro p
        simp only [hUdef]
        rw [U_aggregate_P_q7v4t9 hN4096 Pair hPair e p]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro m hm
        have hmle : m ≤ N := (Finset.mem_Ioc.mp hm).2
        dsimp only [Ae, Be]
        simp only [hmle, true_and]
        rw [hPdef]
      rw [hPbig_eq]
      calc (∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
            (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
              (1 / (p.1.totient : ℝ)) *
                ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
                  if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
              apply Finset.sum_congr rfl
              intro p _; rw [hUeq p]
        _ ≤ Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
              simpa [hL] using hbe
    calc (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) *
            (Cb * L ^ 3 * ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply Finset.sum_le_sum; intro e _
            exact mul_le_mul_of_nonneg_left (hinner_e e)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) *
            (Cb * L ^ 3 * ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            rw [Finset.sum_mul]
      _ ≤ (Ctot * (1 + L)) *
            (Cb * L ^ 3 * ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle := hsumtot D
            have hlogD_le' : 1 + Real.log (D : ℝ) ≤ 1 + L := by linarith
            exact le_trans hle (mul_le_mul_of_nonneg_left hlogD_le' hCtot.le)
      _ = Ctot * (1 + L) * Cb * L ^ 3 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by ring
  have hLarge : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ 2 * Ctp * Cbp * (262144 + 2) * ((N : ℝ) / L ^ 5) := by
    refine hLarge_core.trans ?_
    have hCtot_le : Ctot ≤ Ctp := le_max_left _ _
    have hCb_le : Cb ≤ Cbp := le_max_left _ _
    have h1L : 1 + L ≤ 2 * L := by linarith
    have hNp1 : (N : ℝ) / U0 = 262144 * ((N : ℝ) / L ^ 9) := by
      rw [hU0def]; field_simp
    have hN56 : (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) / L ^ 9 := by
      have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
        rw [← Real.rpow_add hNpos]; norm_num
      rw [hNpow]
      have hL9le : L ^ 9 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
        have h1 : L ^ 9 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 16)
        exact le_trans h1 hlog16
      exact div_le_div_of_nonneg_left hNpos.le (by positivity) hL9le
    have hbase : (N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20 ≤
        262146 * ((N : ℝ) / L ^ 9) := by
      have hNL : (N : ℝ) / L ^ 20 ≤ (N : ℝ) / L ^ 9 := by
        apply div_le_div_of_nonneg_left hNpos.le (by positivity)
        exact pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 20)
      rw [hNp1]
      linarith [hN56, hNL]
    have hpow9 : L ^ 4 * ((N : ℝ) / L ^ 9) = (N : ℝ) / L ^ 5 := by
      field_simp
    calc Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)
        ≤ Ctp * (2 * L) * Cbp * L ^ 3 * (262146 * ((N : ℝ) / L ^ 9)) := by
            apply mul_le_mul
            · apply mul_le_mul
              · apply mul_le_mul
                · apply mul_le_mul hCtot_le h1L (by linarith) hCtp0
                · exact hCb_le
                · exact hCb.le
                · positivity
              · exact le_rfl
              · positivity
              · positivity
            · exact hbase
            · positivity
            · positivity
      _ = 2 * Ctp * Cbp * 262146 * ((N : ℝ) / L ^ 5) := by
            rw [show Ctp * (2 * L) * Cbp * L ^ 3 * (262146 * ((N : ℝ) / L ^ 9)) =
              (2 * Ctp * Cbp * 262146) * (L ^ 4 * ((N : ℝ) / L ^ 9)) by ring]
            rw [hpow9]
      _ = 2 * Ctp * Cbp * (262144 + 2) * ((N : ℝ) / L ^ 5) := by ring
  have hPsmall_weight : (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) ≤ U0 := by
    let Q0 : ℕ := ⌊U0⌋₊
    have hQ0 : (Q0 : ℝ) ≤ U0 := Nat.floor_le hU0_nonneg
    have hsub : Psmall ⊆ LeanLab.PNTPort.BV.primSigma Q0 := by
      intro p hp
      have hpA : p ∈ PA := (Finset.mem_filter.mp hp).1
      have hpA' := Finset.mem_filter.mp hpA
      have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
      have hpnot : ¬ U0 < (p.1 : ℝ) := (Finset.mem_filter.mp hp).2
      have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
      have hp_le_floor : p.1 ≤ Q0 := Nat.le_floor hpU
      unfold LeanLab.PNTPort.BV.primSigma at hpIn ⊢
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpIn).1).1, hp_le_floor⟩,
        (Finset.mem_sigma.mp hpIn).2⟩
    have hsumQ := LeanLab.PNTPort.BV.sum_inv_totient_primSigma_le Q0
      (fun _ => True) (by norm_num : (0 : ℝ) ≤ 1)
    have hsumQ' : (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 : ℝ) / (p.1.totient : ℝ)) ≤
        (Q0 : ℝ) := by
      have h := hsumQ
      have hset : (LeanLab.PNTPort.BV.primSigma Q0).filter (fun _ => True) =
          LeanLab.PNTPort.BV.primSigma Q0 := by ext p; simp
      rw [hset] at h
      simpa using h
    calc (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)))
        ≤ ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 / (p.1.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ ≤ (Q0 : ℝ) := hsumQ'
      _ ≤ U0 := hQ0
  have hcardP : (P.card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) :=
    card_refsubset_q7v4t9 hN2 hPsub
  have hrecP : (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤ Crec :=
    hNrec N hNNrec P hPsub
  have hN14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : (2 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by
      norm_num; exact_mod_cast (show 16 ≤ N by omega)
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)) h2
      (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    have e : ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (2 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [e] at h
  have hsmallpoint : ∀ p ∈ Psmall, ∀ e : ℕ, 1 ≤ e → e ≤ N →
      ‖U e p‖ ≤ Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
        4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) := by
    intro p hpP e he1 heN
    have hpP' := Finset.mem_filter.mp hpP
    have hpA : p ∈ PA := hpP'.1
    have hpnot : ¬ U0 < (p.1 : ℝ) := hpP'.2
    have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
    have hpA' := Finset.mem_filter.mp hpA
    have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
    have hp2 : 2 ≤ p.1 := hpA'.2
    have hp1 : 1 ≤ p.1 := by omega
    haveI : NeZero p.1 := ⟨by omega⟩
    have hpPrim : p.2.IsPrimitive := by
      unfold LeanLab.PNTPort.BV.primSigma at hpIn
      have hmem := (Finset.mem_sigma.mp hpIn).2
      exact (Finset.mem_filter.mp hmem).2
    have hpne1 : p.2 ≠ 1 := by
      intro h1
      have hcond : p.2.conductor = p.1 := (DirichletCharacter.isPrimitive_def p.2).mp hpPrim
      have hc1 : p.2.conductor = 1 := by rw [h1, DirichletCharacter.conductor_one]
      omega
    have hq_bound : ∀ q ∈ P,
        ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by
      intro q hq
      set r : ℕ := q.1 * q.2 with hr
      obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, -, -⟩ := refpair_props_q7v4t9 hN2 (hPsub q hq)
      have hrpos : 0 < r := by rw [hr]; exact Nat.mul_pos hq1P.pos hq2P.pos
      set Xr : ℝ := (N : ℝ) / ((r : ℕ) : ℝ) with hXr
      have hfloor : ⌊Xr⌋₊ = N / r := by rw [hXr]; exact Nat.floor_div_eq_div N r
      have hXge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Xr := by
        have h1 : ((N / (q.1 * q.2) : ℕ) : ℝ) ≤ Xr := by
          rw [hXr, hr]; exact Nat.cast_div_le
        exact le_trans (Xq_ge_q7v4t9 hN4096 hPsub hq) h1
      have hX2 : 2 ≤ Xr := le_trans hN14_ge2 hXge
      have hXpi : Npi ≤ Xr := le_trans hNpi_le hXge
      have hLhalf : L / 4 ≤ Real.log Xr := by
        have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
        have hlog := Real.log_le_log hpos hXge
        rw [Real.log_rpow hNpos (1 / 4 : ℝ)] at hlog
        have : (1 / 4 : ℝ) * L = L / 4 := by ring
        linarith
      have hlog_pow : (p.1 : ℝ) ≤ Real.log Xr ^ (9 : ℝ) := by
        have hpow9 : (L / 4) ^ 9 ≤ (Real.log Xr) ^ 9 := by
          apply pow_le_pow_left₀ (by positivity); exact hLhalf
        have hUeq : (L / 4) ^ 9 = U0 := by rw [hU0def, div_pow]; norm_num
        have hle : (p.1 : ℝ) ≤ (L / 4) ^ 9 := by rw [hUeq]; exact hpU
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans hle hpow9
      set Tq : Finset ℕ := (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime with hTq
      set Fq : ℂ := ∑ m ∈ Tq, p.2 ((m : ℕ) : ZMod p.1) with hFq
      have hFq_eq_pi : Fq =
          ∑ n ∈ (Finset.range (⌊Xr⌋₊ + 1)).filter Nat.Prime, p.2 (n : ZMod p.1) := by
        rw [hFq, hTq, hfloor]
      have hpiq := hpi Xr hXpi p.1 hp1 p.2 hpne1 hlog_pow
      have hpiq' : ‖Fq‖ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
        have h1 : ‖Fq‖ ≤ K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) := by
          rw [hFq_eq_pi]; exact hpiq
        have hsqrt_le : Real.sqrt (L / 4) ≤ Real.sqrt (Real.log Xr) :=
          Real.sqrt_le_sqrt hLhalf
        have hsqrt_eq : Real.sqrt (L / 4) = Real.sqrt L / 2 := by
          rw [show L / 4 = L * (1 / 4) by ring, Real.sqrt_mul hLpos.le]; norm_num; ring
        have hexp_le : Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
          apply Real.exp_le_exp.mpr
          have hs := mul_le_mul_of_nonneg_left (hsqrt_eq ▸ hsqrt_le) hc0.le
          linarith
        have hXr0 : 0 ≤ Xr := le_trans (by norm_num : (0 : ℝ) ≤ 2) hX2
        have he0 : 0 ≤ Real.exp (-c0 * Real.sqrt (Real.log Xr)) := (Real.exp_pos _).le
        have hKle : K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
          have h2 := mul_le_mul_of_nonneg_right hKpK hXr0
          have h3 := mul_le_mul_of_nonneg_right h2 he0
          have h4 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hKp0 hXr0)
          nlinarith [h3, h4]
        exact le_trans h1 hKle
      have hsplit_sum : (∑ m ∈ Tq,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) =
          Fq - ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) := by
        rw [hFq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : Nat.Coprime m e <;> simp [hc]
      have hbadnorm : ‖∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)‖ ≤
          (e.primeFactors.card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc (∑ m ∈ Tq, ‖if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖)
            ≤ ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum; intro m _
              by_cases hc : ¬ Nat.Coprime m e
              · rw [if_pos hc, if_pos hc]; exact DirichletCharacter.norm_le_one p.2 _
              · rw [if_neg hc, if_neg hc]; simp
          _ = ((Tq.filter (fun m => ¬ Nat.Coprime m e)).card : ℝ) := by
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                Nat.cast_zero]
          _ ≤ (e.primeFactors.card : ℝ) := by
              have hsub : Tq.filter (fun m => ¬ Nat.Coprime m e) ⊆ e.primeFactors := by
                intro m hm
                rw [Finset.mem_filter] at hm
                have hmP : m.Prime := (Finset.mem_filter.mp hm.1).2
                have hnc : ¬ Nat.Coprime m e := hm.2
                have hmd : m ∣ e := by
                  by_contra h
                  exact hnc ((Nat.Prime.coprime_iff_not_dvd hmP).mpr h)
                exact Nat.mem_primeFactors.mpr ⟨hmP, hmd, by omega⟩
              exact_mod_cast Finset.card_le_card hsub
      have hinner_le : ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by
        rw [hsplit_sum]
        have htri := norm_sub_le Fq
          (∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0))
        exact htri.trans (add_le_add hpiq' hbadnorm)
      calc ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          = ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by rw [hTq]
        _ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := hinner_le
        _ = Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by rw [hXr, hr]
    have hU_le : ‖U e p‖ ≤
        ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by
      simp only [hUdef]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q _
      by_cases hc : Nat.Coprime (q.1 * q.2) e
      · rw [if_pos hc]
        refine (norm_mul _ _).le.trans ?_
        have h1 : ‖p.2 ((q.1 * q.2 : ℕ) : ZMod p.1)‖ ≤ 1 := DirichletCharacter.norm_le_one p.2 _
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [if_neg hc, norm_zero]; exact norm_nonneg _
    have hsum_q : ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
        Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
          ((P.card : ℝ) * (L / Real.log 2)) := by
      have h1 : ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ))
          = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _; ring
      have hXsum : (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) ≤ (N : ℝ) * Crec := by
        have hqle : ∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) ≤
            (N : ℝ) * ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro q _; rw [Nat.cast_mul, one_div, div_eq_mul_inv]
        exact hqle.trans (mul_le_mul_of_nonneg_left hrecP hNpos.le)
      have hcard_e : (e.primeFactors.card : ℝ) ≤ L / Real.log 2 := by
        have h := sw349_card_primeFactors_le_log_a7m4 e he1
        have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
        have hloge : Real.log (e : ℝ) ≤ L := by
          rw [hL]; apply Real.log_le_log hepos; exact_mod_cast heN
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc (e.primeFactors.card : ℝ) ≤ Real.log (e : ℝ) / Real.log 2 := h
          _ ≤ L / Real.log 2 := div_le_div_of_nonneg_right hloge hl2.le
      calc ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          ≤ ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
                Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ)) :=
              Finset.sum_le_sum hq_bound
        _ = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := h1
        _ ≤ Kp * Real.exp (-(c0 / 2) * Real.sqrt L) * ((N : ℝ) * Crec) +
            (P.card : ℝ) * (L / Real.log 2) := by
              apply add_le_add
              · apply mul_le_mul_of_nonneg_left hXsum (by positivity)
              · apply mul_le_mul_of_nonneg_left hcard_e (by positivity)
        _ = Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
            (P.card : ℝ) * (L / Real.log 2) := by ring
    have h1le : Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
          ((P.card : ℝ) * (L / Real.log 2)) ≤
        Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
          4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := mul_le_mul_of_nonneg_right hcardP (div_nonneg hLpos.le hl2.le)
      linarith
    exact hU_le.trans (hsum_q.trans h1le)
  have hSmall : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ (2 * Ctp * Kp * Crec + 16 * Ctp) * ((N : ℝ) / L ^ 5) := by
    set Bsmall : ℝ := Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) +
        4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) with hBsmall
    have hBsmall_nonneg : 0 ≤ Bsmall := by rw [hBsmall]; positivity
    have hinner_bound : ∀ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
        ≤ (1 / (e.totient : ℝ)) * (U0 * Bsmall) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heN : e ≤ N := le_trans (Finset.mem_Icc.mp he).2 hDN
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      calc ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
          ≤ ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * Bsmall := by
            apply Finset.sum_le_sum; intro p hp
            exact mul_le_mul_of_nonneg_left (hsmallpoint p hp e he1 heN)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) * Bsmall := by rw [← Finset.sum_mul]
        _ ≤ U0 * Bsmall := mul_le_mul_of_nonneg_right hPsmall_weight hBsmall_nonneg
    have hsum_small_le : (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Ctot * (1 + L) * (U0 * Bsmall) := by
      calc (∑ e ∈ Finset.Icc 1 D,
            (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * (U0 * Bsmall) :=
            Finset.sum_le_sum hinner_bound
        _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) * (U0 * Bsmall) := by
            rw [Finset.sum_mul]
        _ ≤ (Ctot * (1 + Real.log (D : ℝ))) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right (hsumtot D) (by positivity)
        _ ≤ (Ctot * (1 + L)) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (D : ℝ) ≤ 1 + L) hCtot.le
    refine hsum_small_le.trans ?_
    have hCtot_le : Ctot ≤ Ctp := le_max_left _ _
    have hU0_le : U0 ≤ L ^ 9 := by
      rw [hU0def]
      exact div_le_self (by positivity) (by norm_num)
    have h1L : 1 + L ≤ 2 * L := by linarith
    have htermA : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * Crec *
          Real.exp (-(c0 / 2) * Real.sqrt L))) ≤
        2 * Ctp * Kp * Crec * ((N : ℝ) / L ^ 5) := by
      have hL_exp : L ^ 10 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 / L ^ 5 := by
        have hLpos5 : 0 < L ^ 5 := by positivity
        rw [le_div_iff₀ hLpos5]
        have hmul : (L ^ 10 * Real.exp (-(c0 / 2) * Real.sqrt L)) * L ^ 5 =
            L ^ 15 * Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
        rw [hmul]
        have hpow : L ^ 15 ≤ L ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
        exact le_trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hdec17
      have hL10 : L ^ 10 = L * L ^ 9 := by ring
      have hcoef : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * Crec *
            Real.exp (-(c0 / 2) * Real.sqrt L))) =
          Ctot * (1 + L) * U0 * Kp * (N : ℝ) * Crec *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
      rw [hcoef]
      have hnon : 0 ≤ Ctot * Kp * Crec * (N : ℝ) := by
        have hCtot0 : 0 ≤ Ctot := hCtot.le
        positivity
      calc Ctot * (1 + L) * U0 * Kp * (N : ℝ) * Crec *
            Real.exp (-(c0 / 2) * Real.sqrt L)
          ≤ Ctp * (2 * L) * L ^ 9 * Kp * (N : ℝ) * Crec *
              Real.exp (-(c0 / 2) * Real.sqrt L) := by
              have h1 : Ctot * (1 + L) ≤ Ctp * (2 * L) := by
                apply mul_le_mul hCtot_le h1L (by linarith) hCtp0
              have h2 : U0 ≤ L ^ 9 := hU0_le
              have h3 : 0 ≤ Kp * (N : ℝ) * Crec * Real.exp (-(c0 / 2) * Real.sqrt L) := by positivity
              have hA : Ctot * (1 + L) * U0 ≤ Ctp * (2 * L) * L ^ 9 := by
                exact mul_le_mul h1 h2 (by positivity) (by positivity)
              have h4 := mul_le_mul_of_nonneg_right hA h3
              -- rearrange
              have e1 : Ctot * (1 + L) * U0 * Kp * (N : ℝ) * Crec *
                    Real.exp (-(c0 / 2) * Real.sqrt L) =
                  (Ctot * (1 + L) * U0) * (Kp * (N : ℝ) * Crec *
                    Real.exp (-(c0 / 2) * Real.sqrt L)) := by ring
              have e2 : Ctp * (2 * L) * L ^ 9 * Kp * (N : ℝ) * Crec *
                    Real.exp (-(c0 / 2) * Real.sqrt L) =
                  (Ctp * (2 * L) * L ^ 9) * (Kp * (N : ℝ) * Crec *
                    Real.exp (-(c0 / 2) * Real.sqrt L)) := by ring
              rw [e1, e2]; exact h4
        _ = 2 * Ctp * Kp * Crec * ((N : ℝ) * (L ^ 10 *
              Real.exp (-(c0 / 2) * Real.sqrt L))) := by ring
        _ ≤ 2 * Ctp * Kp * Crec * ((N : ℝ) * (1 / L ^ 5)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hL_exp hNpos.le
        _ = 2 * Ctp * Kp * Crec * ((N : ℝ) / L ^ 5) := by ring
    have htermB : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
          (L / Real.log 2))) ≤ 16 * Ctp * ((N : ℝ) / L ^ 5) := by
      have hl2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hl2pos : 0 < Real.log 2 := by linarith
      have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
        rw [← Real.rpow_add hNpos]; norm_num
      have hL11 : L ^ 11 ≤ (N : ℝ) ^ (1 / 6 : ℝ) / L ^ 5 := by
        have h1 : L ^ 11 = L ^ 16 / L ^ 5 := by field_simp
        rw [h1, div_le_div_iff₀ (by positivity : (0:ℝ) < L ^ 5) (by positivity : (0:ℝ) < L ^ 5)]
        have hL5pos : 0 < L ^ 5 := by positivity
        calc L ^ 16 * L ^ 5 ≤ (N : ℝ) ^ (1 / 6 : ℝ) * L ^ 5 :=
              mul_le_mul_of_nonneg_right hlog16 hL5pos.le
          _ = (N : ℝ) ^ (1 / 6 : ℝ) * L ^ 5 := rfl
      have hcoef : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L / Real.log 2))) =
          (4 * Ctot / Real.log 2) * (1 + L) * U0 * (N : ℝ) ^ (5 / 6 : ℝ) * L := by ring
      rw [hcoef]
      have hL2 : (1 + L) * U0 ≤ 2 * L * L ^ 9 := by
        apply mul_le_mul h1L hU0_le (by positivity) (by positivity)
      have hL10 : L * L ^ 9 = L ^ 10 := by ring
      have h1 : (1 + L) * U0 * L ≤ 2 * L ^ 11 := by
        calc (1 + L) * U0 * L ≤ (2 * L * L ^ 9) * L := by
              apply mul_le_mul_of_nonneg_right hL2 hLpos.le
          _ = 2 * L ^ 11 := by ring
      have h2 : (4 * Ctot / Real.log 2) * ((N : ℝ) ^ (5 / 6 : ℝ) *
            ((1 + L) * U0 * L)) ≤
          (4 * Ctot / Real.log 2) * ((N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left h1 (by positivity)
      have heq : (4 * Ctot / Real.log 2) * (1 + L) * U0 * (N : ℝ) ^ (5 / 6 : ℝ) * L =
          (4 * Ctot / Real.log 2) * ((N : ℝ) ^ (5 / 6 : ℝ) * ((1 + L) * U0 * L)) := by ring
      rw [heq]
      have h3 : (N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11) ≤ 2 * ((N : ℝ) / L ^ 5) := by
        rw [hNpow]
        calc (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) * (2 * L ^ 11)
            = (N : ℝ) * (2 * (L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ))) := by
                simp only [div_eq_mul_inv]; ring
          _ ≤ (N : ℝ) * (2 * (1 / L ^ 5)) := by
              apply mul_le_mul_of_nonneg_left _ hNpos.le
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (N : ℝ) ^ (1 / 6 : ℝ))
                (by positivity : (0:ℝ) < L ^ 5)]
              have hL5pos : 0 < L ^ 5 := by positivity
              calc L ^ 11 * L ^ 5 ≤ ((N : ℝ) ^ (1 / 6 : ℝ) / L ^ 5) * L ^ 5 :=
                    mul_le_mul_of_nonneg_right hL11 hL5pos.le
                _ = 1 * (N : ℝ) ^ (1 / 6 : ℝ) := by
                    rw [div_mul_cancel₀ _ hL5pos.ne']; ring
          _ = 2 * ((N : ℝ) / L ^ 5) := by ring
      have h4 : (4 * Ctot / Real.log 2) * ((N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11)) ≤
          (4 * Ctot / Real.log 2) * (2 * ((N : ℝ) / L ^ 5)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : (4 * Ctot / Real.log 2) * (2 * ((N : ℝ) / L ^ 5)) ≤
          16 * Ctp * ((N : ℝ) / L ^ 5) := by
        have hc : (4 * Ctot / Real.log 2) * 2 ≤ 16 * Ctp := by
          have hCtot_le : Ctot ≤ Ctp := hCtot_le
          have h1 : Ctot / Real.log 2 ≤ 2 * Ctot := by
            rw [div_le_iff₀ hl2pos]; nlinarith [hLpos]
          have h2 : 4 * Ctot / Real.log 2 = 4 * (Ctot / Real.log 2) := by ring
          rw [h2]; nlinarith [h1, hCtot.le, hCtp0]
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (N : ℝ) / L ^ 5)
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      linarith [h2, h4, h5]
    calc Ctot * (1 + L) * (U0 * Bsmall)
        = Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * Crec *
            Real.exp (-(c0 / 2) * Real.sqrt L))) +
          Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2))) := by
            rw [hBsmall]; ring
      _ ≤ 2 * Ctp * Kp * Crec * ((N : ℝ) / L ^ 5) + 16 * Ctp * ((N : ℝ) / L ^ 5) :=
            add_le_add htermA htermB
      _ = (2 * Ctp * Kp * Crec + 16 * Ctp) * ((N : ℝ) / L ^ 5) := by ring
  calc (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
        (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ 2 * Ctp * Cbp * (262144 + 2) * ((N : ℝ) / L ^ 5) +
          (2 * Ctp * Kp * Crec + 16 * Ctp) * ((N : ℝ) / L ^ 5) := add_le_add hLarge hSmall
    _ = (2 * Ctp * Cbp * (262144 + 2) + 2 * Ctp * Kp * Crec + 16 * Ctp) *
          ((N : ℝ) / L ^ 5) := by ring
    _ = (2 * Ctp * Cbp * (262144 + 2) + 2 * Ctp * Kp * Crec + 16 * Ctp) *
          (N : ℝ) / L ^ 5 := by ring

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
