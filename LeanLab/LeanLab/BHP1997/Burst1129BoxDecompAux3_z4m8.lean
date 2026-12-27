/-
Helper module for BHP1997 Burst1129BoxReduceSplit, tag _z4m8.
-/
import LeanLab.BHP1997.Burst1129BoxDecompAux2_z4m8

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
open scoped BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 40000000

/-- Core proof of kept52_box_decomp for BHP1997 Burst1129BoxReduceSplit, tag _z4m8. -/
theorem kept52_box_decomp_core_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (H1 : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊c₂ * F⌋₊ + 1)).filter
                (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F), ‖a n‖ ^ 2 / n) :
    ∀ A : ℝ, 0 < A → ∃ D B c₁ c₂ : ℝ, ∃ K : ℝ → ℝ, ∃ C₀ : ℝ, 0 ≤ D ∧ 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧ b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧ b ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∃ (J : Finset ℕ) (β₁ β₂ : ℕ → ℝ) (eL eM eN : ℕ → ℕ → ℂ) (E : ℝ → ℂ),
        (J.card : ℝ) ≤ Real.log x ^ D ∧
        (∀ j ∈ J, upperPairRegion ε (β₁ j) (β₂ j) ∧
          Thm4.CoeffBound (eL j) B ∧ Thm4.CoeffBound (eM j) B ∧ Thm4.CoeffBound (eN j) B ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₁ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₂ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) ∧
        (∀ t ∈ S,
          (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ j ∈ J, Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + E t) ∧
        ∑ t ∈ S, ‖E t‖ ^ 2 ≤ C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hKnonneg, hKs, hKp⟩ := h5_uniform_both_z4m8 hε hε8 H5
  obtain ⟨CH, hCH⟩ := H1 (1 / 2) 3 (by norm_num) (by norm_num)
  set M0 : ℝ := max 1000 ((400 * (A + 20)) ^ 2) with hM0def
  set X0 : ℝ := Real.exp M0 with hX0def
  set Cen : ℝ := 10 ^ 20 with hCendef
  set Ccoef : ℝ := max (2 * CH * Cen) 0 with hCcoefdef
  set C0 : ℝ := max X0 Ccoef with hC0def
  refine ⟨4 * A + 100, 1, 1 / 2, 3, K, C0, ?_, ?_, ?_, ?_⟩
  · linarith
  · norm_num
  · norm_num
  · intro x hx q hq hqQ a b hab hlen hrange S hS hsp
    have hX0x : X0 ≤ x := le_trans (le_max_left _ _) hx
    have hM0le : M0 ≤ Real.log x := by
      have h1 : Real.log X0 ≤ Real.log x := Real.log_le_log (Real.exp_pos M0) hX0x
      have h2 : Real.log X0 = M0 := Real.log_exp M0
      linarith
    have hL1000 : 1000 ≤ Real.log x := le_trans (le_max_left _ _) hM0le
    have hLbig : (400 * (A + 20)) ^ 2 ≤ Real.log x :=
      le_trans (le_max_right _ _) hM0le
    have hLpos : 0 < Real.log x := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos M0) hX0x
    have hx1 : 1 < x := by
      rw [← Real.exp_log hx0]
      have h1 : Real.exp 0 < Real.exp (Real.log x) := Real.exp_lt_exp.mpr (by linarith)
      simpa using h1
    have hx3 : 3 ≤ x := by
      rw [← Real.exp_log hx0]
      have h1 : (1 : ℝ) + Real.log x ≤ Real.exp (Real.log x) := by
        linarith [Real.add_one_le_exp (Real.log x)]
      linarith
    set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
    have hexp_pos : 0 < (11 : ℝ) / 20 + ε := by norm_num; linarith
    have hexp_le1 : (11 : ℝ) / 20 + ε ≤ 1 := by norm_num at hε8 ⊢; linarith
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
    have hYgt : 1 < Y := by rw [hYdef]; exact Real.one_lt_rpow hx1 hexp_pos
    have hYle : Y ≤ x := by
      rw [hYdef]
      calc x ^ (11 / 20 + ε) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1.le hexp_le1
        _ = x := Real.rpow_one x
    have hlogYeq : Real.log Y = (11 / 20 + ε) * Real.log x := by
      rw [hYdef, Real.log_rpow hx0]
    have hlogYge500 : (500 : ℝ) ≤ Real.log Y := by
      rw [hlogYeq]
      nlinarith [hLpos, hexp_pos]
    have hY243 : (3 : ℝ) ^ (5 : ℕ) ≤ Y := by
      rw [show Y = Real.exp (Real.log Y) from (Real.exp_log hYpos).symm]
      calc (3 : ℝ) ^ (5 : ℕ) = 243 := by norm_num
        _ ≤ 1 + Real.log Y := by linarith
        _ ≤ Real.exp (Real.log Y) := by linarith [Real.add_one_le_exp (Real.log Y)]
    have h2Yx : 2 * Y ≤ x := by
      have h := two_mul_rpow_le_self_z4m8 hε hε8 hx3 (by linarith : 3 ≤ Real.log x)
      simpa [hYdef] using h
    set δ : ℝ := Real.log x ^ (-(A + 20)) with hδdef
    obtain ⟨hδpos, hδ10, hδlower, hδupper, hδinv⟩ := delta_props_z4m8 hL1000 hA hδdef
    have hδ100 : δ ≤ 1 / 100 := delta_le_hundredth_z4m8 hL1000 hA hδdef
    have hlog1δpos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
    have hratio_ge2 : 2 ≤ Real.log Y / Real.log (1 + δ) := by
      rw [le_div_iff₀ hlog1δpos]
      have h1 : Real.log (1 + δ) ≤ δ := hδupper
      have h2 : 2 * Real.log (1 + δ) ≤ 2 * δ := by linarith
      have h3 : 2 * δ ≤ 2 / 100 := by linarith
      linarith
    set N : ℕ := ⌊Real.log Y / Real.log (1 + δ)⌋₊ with hNdef
    obtain ⟨hNpos, hNle2R, hρle_two, hρle_1add⟩ :=
      grid_N_props_z4m8 hYgt hδpos hδ10 hNdef hratio_ge2
    have hNupper : (N : ℝ) ≤ 2 * Real.log x / δ := by
      apply grid_N_upper_z4m8 hYgt hLpos hδpos hδ10 hNdef
      rw [hlogYeq]
      nlinarith [hLpos, hexp_le1]
    set ρ : ℝ := Y ^ ((1 : ℝ) / (N : ℝ)) with hρdef
    have hρpos_gt := rho_pos_gt_one_z4m8 hYgt hNpos
    have hρpos : 0 < ρ := hρpos_gt.1
    have hρgt : 1 < ρ := hρpos_gt.2
    have hρle103 : ρ ≤ 103 / 100 := by linarith
    have hρsq : ρ ^ 2 < 3 := by
      have hpow : ρ ^ (2 : ℕ) ≤ (103 / 100) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hρpos.le hρle103 2
      norm_num at hpow ⊢
      linarith
    have hρcube : ρ ^ 3 < 2 := by
      have hpow : ρ ^ (3 : ℕ) ≤ (103 / 100) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hρpos.le hρle103 3
      norm_num at hpow ⊢
      linarith
    have hinvδ : 1 / δ ≤ Y ^ (upperC1 ε / 2) :=
      inv_delta_le_Y_pow_c1_half_z4m8 hε hε8 hx1 rfl hYdef hA hδdef hL1000 hLbig
    have hPminQuarter : 1 / δ ≤ Y ^ upperC1 ε / 4 :=
      inv_delta_le_Pmin_quarter_z4m8 hε hε8 hx1 rfl hYdef hA hδdef hL1000 hLbig
    have hc1pos : 0 < upperC1 ε := upperC1_pos_z4m8 hε hε8
    have hc4lehalf : upperC4 ε ≤ 1 / 2 := upperC4_le_half_z4m8 hε hε8
    have hNposnat : 0 < N := hNpos
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    let cell : ℕ → Finset ℕ := fun j =>
      (Finset.range (⌊Y ^ (((j : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ)))
    have hcell_sub : ∀ j < N, ∀ p ∈ cell j,
        p.Prime ∧ Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ)) := by
      intro j hj p hp
      exact (Finset.mem_filter.mp hp).2
    have hcell_cov : ∀ p : ℕ, p.Prime → 2 ≤ p → (p : ℝ) ≤ Y → ∃ j < N, p ∈ cell j := by
      intro p hp hp2 hpY
      let j : ℕ := ⌈(Real.log (p : ℝ) / Real.log Y) * (N : ℝ)⌉₊ - 1
      have hspec := cellIdx_props_z4m8 hYgt hNpos hp hpY
      have hprops : j < N ∧ (j : ℝ) / (N : ℝ) < Real.log (p : ℝ) / Real.log Y ∧
          Real.log (p : ℝ) / Real.log Y ≤ ((j : ℝ) + 1) / (N : ℝ) ∧
          p ∈ (Finset.range (⌊Y ^ (((j : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) ∧
              (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ))) := hspec
      refine ⟨j, hprops.1, ?_⟩
      simpa [cell] using hprops.2.2.2
    let prod4 : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2
    let goodCell : ℕ → Prop := fun j =>
      j < N ∧ upperC1 ε ≤ (j : ℝ) / (N : ℝ) ∧
        ((j : ℝ) + 1) / (N : ℝ) < upperC4 ε
    let safe3 : ℕ → ℕ → ℕ → Prop := fun j1 j2 j3 =>
      ∀ c1 c2 c3 : ℤ,
        (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
        ∀ k : ℝ,
          (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
            k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
            k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
            k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
            k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
          21 / (N : ℝ) <
            |(c1 : ℝ) * ((j1 : ℝ) / (N : ℝ)) + (c2 : ℝ) * ((j2 : ℝ) / (N : ℝ)) +
                (c3 : ℝ) * ((j3 : ℝ) / (N : ℝ)) - k|
    let activeBox : ℕ → ℕ → ℕ → Prop := fun j1 j2 j3 =>
      goodCell j1 ∧ goodCell j2 ∧ goodCell j3 ∧ j3 < j2 ∧ j2 < j1 ∧
        safe3 j1 j2 j3 ∧
        upperPrimeCovered ε ((j1 : ℝ) / (N : ℝ)) ((j2 : ℝ) / (N : ℝ))
          ((j3 : ℝ) / (N : ℝ))
    let dec1 : ℕ → ℕ := fun j => (Nat.unpair j).1
    let dec2 : ℕ → ℕ := fun j => (Nat.unpair (Nat.unpair j).2).1
    let dec3 : ℕ → ℕ := fun j => (Nat.unpair (Nat.unpair j).2).2
    let code3 : ℕ → ℕ → ℕ → ℕ := fun j1 j2 j3 => Nat.pair j1 (Nat.pair j2 j3)
    have hdec_code : ∀ j1 j2 j3,
        dec1 (code3 j1 j2 j3) = j1 ∧ dec2 (code3 j1 j2 j3) = j2 ∧
          dec3 (code3 j1 j2 j3) = j3 := by
      intro j1 j2 j3
      simp [dec1, dec2, dec3, code3]
    have hcode_dec : ∀ j, code3 (dec1 j) (dec2 j) (dec3 j) = j := by
      intro j
      have h1 : Nat.pair (Nat.unpair j).1 (Nat.unpair j).2 = j := Nat.pair_unpair j
      have h2 : Nat.pair (Nat.unpair (Nat.unpair j).2).1
          (Nat.unpair (Nat.unpair j).2).2 = (Nat.unpair j).2 := Nat.pair_unpair _
      simpa [dec1, dec2, dec3, code3, h2] using h1
    let MJ : ℕ := N * N * N * N + 1
    have hcode_lt_MJ : ∀ j1 j2 j3, j1 < N → j2 < N → j3 < N →
        code3 j1 j2 j3 < MJ := by
      intro j1 j2 j3 h1 h2 h3
      have hpair23 : Nat.pair j2 j3 < N * N := by
        have hp := Nat.pair_lt_max_add_one_sq j2 j3
        have hmax : max j2 j3 + 1 ≤ N := by omega
        have hsq : (max j2 j3 + 1) ^ 2 ≤ N * N := by
          have := Nat.pow_le_pow_left hmax 2
          simpa [sq] using this
        exact lt_of_lt_of_le hp hsq
      have hN1 : 1 ≤ N := Nat.succ_le_of_lt hNpos
      have hNleNN : N ≤ N * N := by nlinarith
      have hmax1 : max j1 (Nat.pair j2 j3) + 1 ≤ N * N := by
        have hlt : max j1 (Nat.pair j2 j3) < N * N := by
          apply max_lt
          · exact lt_of_lt_of_le h1 hNleNN
          · exact hpair23
        omega
      have hp := Nat.pair_lt_max_add_one_sq j1 (Nat.pair j2 j3)
      have hsq : (max j1 (Nat.pair j2 j3) + 1) ^ 2 ≤ (N * N) * (N * N) := by
        have := Nat.pow_le_pow_left hmax1 2
        simpa [sq] using this
      have hlt := lt_of_lt_of_le hp hsq
      have heq : (N * N) * (N * N) = N * N * N * N := by ring
      rw [heq] at hlt
      simp [MJ]
      exact Nat.le_of_lt hlt
    let J : Finset ℕ := (Finset.range MJ).filter
      (fun j => activeBox (dec1 j) (dec2 j) (dec3 j))
    have hJ_sub : ∀ j ∈ J, j < MJ ∧ activeBox (dec1 j) (dec2 j) (dec3 j) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjR, hact⟩
      exact ⟨Finset.mem_range.mp hjR, hact⟩
    let QrBox : ℕ → ℕ → ℕ → Finset ℕ := fun j1 j2 j3 =>
      let P123 : ℝ := Y ^ ((j1 : ℝ) / (N : ℝ)) * Y ^ ((j2 : ℝ) / (N : ℝ)) *
        Y ^ ((j3 : ℝ) / (N : ℝ))
      (Finset.Icc 1 (⌊2 * Y / P123⌋₊)).filter
        (fun n : ℕ => Y / (ρ ^ 3 * P123) < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / P123 ∧
          ∀ p ∈ n.primeFactors, Y ^ ((j3 : ℝ) / (N : ℝ)) ≤ (p : ℝ))
    let RectBox : ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun j1 j2 j3 =>
      cell j1 ×ˢ (cell j2 ×ˢ (cell j3 ×ˢ QrBox j1 j2 j3))
    let DataTy := ℝ × ℝ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ)
    let Pdata : ℕ → ℕ → ℕ → DataTy → Prop := fun j1 j2 j3 data =>
      upperPairRegion ε data.1 data.2.1 ∧
      Thm4.CoeffBound data.2.2.1 1 ∧ Thm4.CoeffBound data.2.2.2.1 1 ∧
      Thm4.CoeffBound data.2.2.2.2 1 ∧
      (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖Thm4.dirPoly data.2.2.2.1 (1 / 2) 3 (Y ^ data.1)
            (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
          K A' * (Y ^ data.1) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
      (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖Thm4.dirPoly data.2.2.2.2 (1 / 2) 3 (Y ^ data.2.1)
            (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
          K A' * (Y ^ data.2.1) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
      (∀ t : ℝ,
        Thm4.dirPoly data.2.2.1 (1 / 2) 3 (Y ^ (1 - data.1 - data.2.1))
            (1 : DirichletCharacter ℂ q) (Thm4.half t) *
          Thm4.dirPoly data.2.2.2.1 (1 / 2) 3 (Y ^ data.1)
            (1 : DirichletCharacter ℂ q) (Thm4.half t) *
          Thm4.dirPoly data.2.2.2.2 (1 / 2) 3 (Y ^ data.2.1)
            (1 : DirichletCharacter ℂ q) (Thm4.half t) =
        ∑ p1 ∈ cell j1, ∑ p2 ∈ cell j2, ∑ p3 ∈ cell j3, ∑ n4 ∈ QrBox j1 j2 j3,
          (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
            ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t)
    have hPackage : ∀ j1 j2 j3, activeBox j1 j2 j3 →
        ∃ data : DataTy, Pdata j1 j2 j3 data := by
      intro j1 j2 j3 hact
      rcases hact with ⟨hg1, hg2, hg3, h32, h21, hsf, hcov⟩
      have hres := active_box_data_exists_z4m8 hε hε8 hx3 hq hqQ hNpos hYdef hYgt
        hρdef hρpos hρle103 hKs hKp hg1.1 hg2.1 hg3.1 ⟨hg1.2.1, le_of_lt hg1.2.2⟩ ⟨hg2.2.1, le_of_lt hg2.2.2⟩ ⟨hg3.2.1, le_of_lt hg3.2.2⟩
        h32 h21 hsf hcov
      obtain ⟨β1, β2, eL, eM, eN, hreg, hcl, hcm, hcn, hmM, hmN, hprod⟩ := hres
      refine ⟨(β1, β2, eL, eM, eN), ?_⟩
      refine ⟨hreg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hcl
      · exact hcm
      · exact hcn
      · exact hmM
      · exact hmN
      · intro t
        simpa [cell, QrBox] using hprod t
    let selData : ℕ → DataTy := fun j =>
      if h : j ∈ J then
        Classical.choose (hPackage (dec1 j) (dec2 j) (dec3 j) (hJ_sub j h).2)
      else (1 / 5, 3 / 20, fun _ => 0, fun _ => 0, fun _ => 0)
    have hsel_spec : ∀ j ∈ J, Pdata (dec1 j) (dec2 j) (dec3 j) (selData j) := by
      intro j hj
      simp only [selData]
      rw [dif_pos hj]
      exact Classical.choose_spec (hPackage (dec1 j) (dec2 j) (dec3 j) (hJ_sub j hj).2)
    let bet1 : ℕ → ℝ := fun j => (selData j).1
    let bet2 : ℕ → ℝ := fun j => (selData j).2.1
    let eLf : ℕ → ℕ → ℂ := fun j => (selData j).2.2.1
    let eMf : ℕ → ℕ → ℂ := fun j => (selData j).2.2.2.1
    let eNf : ℕ → ℕ → ℂ := fun j => (selData j).2.2.2.2
    have hbox_spec : ∀ j ∈ J,
        upperPairRegion ε (bet1 j) (bet2 j) ∧
        Thm4.CoeffBound (eLf j) 1 ∧ Thm4.CoeffBound (eMf j) 1 ∧
        Thm4.CoeffBound (eNf j) 1 ∧
        (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
          Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
          ‖Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
            K A' * (Y ^ bet1 j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
        (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
          Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
          ‖Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
            K A' * (Y ^ bet2 j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
        (∀ t : ℝ,
          Thm4.dirPoly (eLf j) (1 / 2) 3 (Y ^ (1 - bet1 j - bet2 j))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) =
          ∑ p1 ∈ cell (dec1 j), ∑ p2 ∈ cell (dec2 j), ∑ p3 ∈ cell (dec3 j),
            ∑ n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j),
              (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
                ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t) := by
      intro j hj
      have h := hsel_spec j hj
      simpa [Pdata, bet1, bet2, eLf, eMf, eNf] using h
    let boxCoeff : ℕ → ℕ → ℂ := fun j n =>
      if activeBox (dec1 j) (dec2 j) (dec3 j) then
        ((((RectBox (dec1 j) (dec2 j) (dec3 j)).filter
            (fun t => prod4 t = n)).card : ℕ) : ℂ)
      else 0
    let keptCoeff : ℕ → ℂ := fun n =>
      if n ∈ rightInterval ε x then (upperKept ε Y n : ℂ) else 0
    let aR : ℝ := a
    let bR : ℝ := b
    let a : ℕ → ℂ := fun n => keptCoeff n - ∑ j ∈ J, boxCoeff j n
    let Efun : ℝ → ℂ := fun t =>
      Thm4.dirPoly a (1 / 2) 3 Y (1 : DirichletCharacter ℂ q) (Thm4.half t)
    have hdir_lin : ∀ t : ℝ, Efun t =
        Thm4.dirPoly keptCoeff (1 / 2) 3 Y (1 : DirichletCharacter ℂ q) (Thm4.half t) -
          ∑ j ∈ J, Thm4.dirPoly (boxCoeff j) (1 / 2) 3 Y
            (1 : DirichletCharacter ℂ q) (Thm4.half t) := by
      intro t
      simp only [Efun, a]
      rw [dirPoly_sub_z4m8]
      congr 1
      exact dirPoly_finset_sum_z4m8 J boxCoeff (1 : DirichletCharacter ℂ q)
        (Thm4.half t) (1 / 2) 3 Y
    have hdir_kept : ∀ t : ℝ,
        Thm4.dirPoly keptCoeff (1 / 2) 3 Y (1 : DirichletCharacter ℂ q) (Thm4.half t) =
          ∑ m ∈ rightInterval ε x,
            (upperKept ε Y m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      intro t
      unfold Thm4.dirPoly Thm4.half
      set W : Finset ℕ :=
        (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => (1 / 2 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 3 * Y) with hWdef
      have hrightW : rightInterval ε x ⊆ W := by
        intro m hm
        have hmb := rightInterval_bounds_z4m8 hx0 hm
        rcases hmb with ⟨hm1, hm2, hm3⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
        · nlinarith [hYpos]
        · nlinarith [hYpos]
      have hfilterW : W.filter (fun n => n ∈ rightInterval ε x) = rightInterval ε x := by
        ext m
        constructor
        · intro hm
          exact (Finset.mem_filter.mp hm).2
        · intro hm
          exact Finset.mem_filter.mpr ⟨hrightW hm, hm⟩
      have hstep : (∑ n ∈ W, keptCoeff n * (1 : DirichletCharacter ℂ q) (n : ZMod q) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ n ∈ W, if n ∈ rightInterval ε x then
            (upperKept ε Y n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [keptCoeff]
        by_cases h : n ∈ rightInterval ε x <;> simp [h]
      rw [hstep]
      rw [← Finset.sum_filter]
      rw [hfilterW]
    have hBoxWindow : ∀ j1 j2 j3,
        ∀ a ∈ cell j1, ∀ b ∈ cell j2, ∀ c ∈ cell j3, ∀ d ∈ QrBox j1 j2 j3,
          (1 / 2 : ℝ) * Y < ((a * b * c * d : ℕ) : ℝ) ∧
            ((a * b * c * d : ℕ) : ℝ) < 3 * Y := by
      intro j1 j2 j3 a ha b hb c hc d hd
      set P1 : ℝ := Y ^ ((j1 : ℝ) / (N : ℝ)) with hP1def
      set P2 : ℝ := Y ^ ((j2 : ℝ) / (N : ℝ)) with hP2def
      set P3 : ℝ := Y ^ ((j3 : ℝ) / (N : ℝ)) with hP3def
      have hP1pos : 0 < P1 := Real.rpow_pos_of_pos hYpos _
      have hP2pos : 0 < P2 := Real.rpow_pos_of_pos hYpos _
      have hP3pos : 0 < P3 := Real.rpow_pos_of_pos hYpos _
      have hP123pos : 0 < P1 * P2 * P3 := by positivity
      have hca := (Finset.mem_filter.mp ha).2
      have hcb := (Finset.mem_filter.mp hb).2
      have hcc := (Finset.mem_filter.mp hc).2
      have hcd := (Finset.mem_filter.mp hd).2
      have hPhi1 : Y ^ (((j1 : ℝ) + 1) / (N : ℝ)) = P1 * ρ := by
        rw [hP1def, hρdef]
        have heq : ((j1 : ℝ) + 1) / (N : ℝ) = (j1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hPhi2 : Y ^ (((j2 : ℝ) + 1) / (N : ℝ)) = P2 * ρ := by
        rw [hP2def, hρdef]
        have heq : ((j2 : ℝ) + 1) / (N : ℝ) = (j2 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hPhi3 : Y ^ (((j3 : ℝ) + 1) / (N : ℝ)) = P3 * ρ := by
        rw [hP3def, hρdef]
        have heq : ((j3 : ℝ) + 1) / (N : ℝ) = (j3 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have ha_pos : 0 < (a : ℝ) := lt_trans hP1pos hca.2.1
      have hb_pos : 0 < (b : ℝ) := lt_trans hP2pos hcb.2.1
      have hc_pos : 0 < (c : ℝ) := lt_trans hP3pos hcc.2.1
      have ha_hi : (a : ℝ) ≤ P1 * ρ := by rw [← hPhi1]; exact hca.2.2
      have hb_hi : (b : ℝ) ≤ P2 * ρ := by rw [← hPhi2]; exact hcb.2.2
      have hc_hi : (c : ℝ) ≤ P3 * ρ := by rw [← hPhi3]; exact hcc.2.2
      have hQlo : Y / (ρ ^ 3 * (P1 * P2 * P3)) < (d : ℝ) := by
        simpa [QrBox] using hcd.1
      have hQhi : (d : ℝ) ≤ 2 * Y / (P1 * P2 * P3) := by
        simpa [QrBox] using hcd.2.1
      have hd_pos : 0 < (d : ℝ) := by
        have hLposQ : 0 < Y / (ρ ^ 3 * (P1 * P2 * P3)) := by positivity
        linarith
      have hlow : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
          (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) := by
        have h1 : P1 * P2 < (a : ℝ) * (b : ℝ) := by
          have x1 : P1 * P2 < (a : ℝ) * P2 := mul_lt_mul_of_pos_right hca.2.1 hP2pos
          have x2 : (a : ℝ) * P2 < (a : ℝ) * (b : ℝ) := mul_lt_mul_of_pos_left hcb.2.1 ha_pos
          exact lt_trans x1 x2
        have h2 : P1 * P2 * P3 < (a : ℝ) * (b : ℝ) * (c : ℝ) := by
          have x1 : P1 * P2 * P3 < (a : ℝ) * (b : ℝ) * P3 :=
            mul_lt_mul_of_pos_right h1 hP3pos
          have x2 : (a : ℝ) * (b : ℝ) * P3 < (a : ℝ) * (b : ℝ) * (c : ℝ) :=
            mul_lt_mul_of_pos_left hcc.2.1 (mul_pos ha_pos hb_pos)
          exact lt_trans x1 x2
        have hLposQ : 0 < Y / (ρ ^ 3 * (P1 * P2 * P3)) := by positivity
        have x1 : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
            (a : ℝ) * (b : ℝ) * (c : ℝ) * (Y / (ρ ^ 3 * (P1 * P2 * P3))) :=
          mul_lt_mul_of_pos_right h2 hLposQ
        have x2 : (a : ℝ) * (b : ℝ) * (c : ℝ) * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
            (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) :=
          mul_lt_mul_of_pos_left hQlo (by positivity)
        exact lt_trans x1 x2
      have hlow_eq : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) = Y / ρ ^ 3 := by
        field_simp [hP1pos.ne', hP2pos.ne', hP3pos.ne', hρpos.ne']
      have hhalf : (1 / 2 : ℝ) < 1 / ρ ^ 3 := by
        rw [lt_div_iff₀ (pow_pos hρpos 3)]
        have hρ3pos : 0 < ρ ^ 3 := pow_pos hρpos 3
        nlinarith [hρcube]
      have hlow_half : (1 / 2 : ℝ) * Y < Y / ρ ^ 3 := by
        have h1 : Y * (1 / 2) < Y * (1 / ρ ^ 3) :=
          mul_lt_mul_of_pos_left hhalf hYpos
        have h2 : Y / ρ ^ 3 = Y * (1 / ρ ^ 3) := by field_simp [hρpos.ne']
        nlinarith
      have hup : (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) ≤ 2 * ρ ^ 3 * Y := by
        have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (P1 * ρ) * (P2 * ρ) * (P3 * ρ) := by
          have x1 : (a : ℝ) * (b : ℝ) ≤ (P1 * ρ) * (b : ℝ) :=
            mul_le_mul_of_nonneg_right ha_hi hb_pos.le
          have x2 : (P1 * ρ) * (b : ℝ) ≤ (P1 * ρ) * (P2 * ρ) :=
            mul_le_mul_of_nonneg_left hb_hi (by positivity)
          have x3 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (P1 * ρ) * (P2 * ρ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans x1 x2) hc_pos.le
          have x4 : (P1 * ρ) * (P2 * ρ) * (c : ℝ) ≤
              (P1 * ρ) * (P2 * ρ) * (P3 * ρ) :=
            mul_le_mul_of_nonneg_left hc_hi (by positivity)
          exact le_trans x3 x4
        have h2 : (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) ≤
            ((P1 * ρ) * (P2 * ρ) * (P3 * ρ)) * (2 * Y / (P1 * P2 * P3)) :=
          mul_le_mul h1 hQhi hd_pos.le (by positivity)
        have heq : ((P1 * ρ) * (P2 * ρ) * (P3 * ρ)) * (2 * Y / (P1 * P2 * P3)) =
            2 * ρ ^ 3 * Y := by
          field_simp [hP1pos.ne', hP2pos.ne', hP3pos.ne']
          try ring
        linarith
      have h2ρ3lt3 : 2 * ρ ^ 3 < 3 := by
        have hp : ρ ^ (3 : ℕ) ≤ (103 / 100) ^ (3 : ℕ) :=
          pow_le_pow_left₀ hρpos.le hρle103 3
        norm_num at hp ⊢
        linarith
      constructor
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        rw [hlow_eq] at hlow
        linarith
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        have h3 : 2 * ρ ^ 3 * Y < 3 * Y := mul_lt_mul_of_pos_right h2ρ3lt3 hYpos
        linarith [hup, h3]

    have hdir_box_eq : ∀ j ∈ J, ∀ t : ℝ,
        Thm4.dirPoly (boxCoeff j) (1 / 2) 3 Y (1 : DirichletCharacter ℂ q) (Thm4.half t) =
          Thm4.dirPoly (eLf j) (1 / 2) 3 (Y ^ (1 - bet1 j - bet2 j))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) := by
      intro j hj t
      have hact : activeBox (dec1 j) (dec2 j) (dec3 j) := (hJ_sub j hj).2
      have hbc : ∀ n : ℕ, boxCoeff j n =
          ((((RectBox (dec1 j) (dec2 j) (dec3 j)).filter
              (fun t => prod4 t = n)).card : ℕ) : ℂ) := by
        intro n
        simp only [boxCoeff]
        rw [if_pos hact]
      have hfun : boxCoeff j = fun n : ℕ =>
          ∑ a ∈ cell (dec1 j), ∑ b ∈ cell (dec2 j), ∑ c ∈ cell (dec3 j),
            ∑ d ∈ QrBox (dec1 j) (dec2 j) (dec3 j),
              if a * b * c * d = n then (1 : ℂ) else 0 := by
        funext n
        rw [hbc n]
        exact fiber_card_eq_fold_z4m8 (cell (dec1 j)) (cell (dec2 j))
          (cell (dec3 j)) (QrBox (dec1 j) (dec2 j) (dec3 j)) n
      rw [hfun]
      rw [dirPoly_fiber_sum_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
        (cell (dec1 j)) (cell (dec2 j)) (cell (dec3 j))
        (QrBox (dec1 j) (dec2 j) (dec3 j)) (F := Y) hYpos
        (hBoxWindow (dec1 j) (dec2 j) (dec3 j))]
      have hspec := hbox_spec j hj
      exact (hspec.2.2.2.2.2.2 t).symm
    have hid : ∀ t ∈ S,
        (∑ m ∈ rightInterval ε x, (upperKept ε Y m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ j ∈ J, Thm4.dirPoly (eLf j) (1 / 2) 3 (Y ^ (1 - bet1 j - bet2 j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + Efun t := by
      intro t ht
      rw [hdir_lin t, hdir_kept t]
      have hsum : (∑ j ∈ J, Thm4.dirPoly (boxCoeff j) (1 / 2) 3 Y
            (1 : DirichletCharacter ℂ q) (Thm4.half t)) =
          ∑ j ∈ J, Thm4.dirPoly (eLf j) (1 / 2) 3 (Y ^ (1 - bet1 j - bet2 j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hdir_box_eq j hj t
      rw [hsum]
      ring
    have hcard : (J.card : ℝ) ≤ Real.log x ^ (4 * A + 100) := by
      have hJle : J.card ≤ MJ := by
        have := Finset.card_le_card (Finset.filter_subset
          (fun j => activeBox (dec1 j) (dec2 j) (dec3 j)) (Finset.range MJ))
        simpa using this
      have hcast : (J.card : ℝ) ≤ (MJ : ℝ) := by exact_mod_cast hJle
      have hNleL : (N : ℝ) ≤ 2 * Real.log x ^ (A + 21) := by
        have h := hNupper
        have h1 : 2 * Real.log x / δ = 2 * (Real.log x / δ) := by ring
        rw [h1] at h
        have h2 : Real.log x / δ = Real.log x * (1 / δ) := by field_simp [hδpos.ne']
        rw [h2, hδinv] at h
        have hp : Real.log x * Real.log x ^ (A + 20) = Real.log x ^ (A + 21) := by
          calc Real.log x * Real.log x ^ (A + 20)
              = Real.log x ^ (1 : ℝ) * Real.log x ^ (A + 20) := by rw [Real.rpow_one]
            _ = Real.log x ^ (1 + (A + 20)) := (Real.rpow_add hLpos (1 : ℝ) (A + 20)).symm
            _ = Real.log x ^ (A + 21) := by congr 1; ring
        rw [hp] at h
        linarith
      have hN4 : (N : ℝ) ^ 4 ≤ 16 * Real.log x ^ (4 * A + 84) := by
        have h1 : (N : ℝ) ^ 4 ≤ (2 * Real.log x ^ (A + 21)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hNleL 4
        have hp4 : (Real.log x ^ (A + 21)) ^ (4 : ℕ) =
            Real.log x ^ (4 * A + 84) := by
          rw [← Real.rpow_natCast (Real.log x ^ (A + 21)) 4,
            ← Real.rpow_mul hLpos.le]
          congr 1
          ring
        have h2 : (2 * Real.log x ^ (A + 21)) ^ 4 =
            16 * Real.log x ^ (4 * A + 84) := by
          rw [mul_pow, hp4]
          norm_num
        linarith
      have hMJcast : (MJ : ℝ) = (N : ℝ) ^ 4 + 1 := by
        simp only [MJ]
        push_cast
        ring
      have hX1 : (1 : ℝ) ≤ Real.log x ^ (4 * A + 84) :=
        Real.one_le_rpow (by linarith) (by linarith)
      have hL16 : (17 : ℝ) ≤ Real.log x ^ (16 : ℕ) := by
        have h1 : (17 : ℝ) ≤ 1000 := by norm_num
        have h2 : (1000 : ℝ) ≤ Real.log x := hL1000
        have h3 : Real.log x ^ (1 : ℕ) ≤ Real.log x ^ (16 : ℕ) :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : Real.log x ^ (1 : ℕ) = Real.log x := pow_one _
        linarith
      have hL16r : Real.log x ^ (16 : ℕ) = Real.log x ^ (16 : ℝ) :=
        (Real.rpow_natCast (Real.log x) 16).symm
      have hX17 : (16 * Real.log x ^ (4 * A + 84) + 1) ≤
          Real.log x ^ (4 * A + 100) := by
        have h1 : 16 * Real.log x ^ (4 * A + 84) + 1 ≤
            17 * Real.log x ^ (4 * A + 84) := by nlinarith
        have h2 : 17 * Real.log x ^ (4 * A + 84) ≤
            Real.log x ^ (16 : ℕ) * Real.log x ^ (4 * A + 84) :=
          mul_le_mul_of_nonneg_right hL16 (by
            have := Real.one_le_rpow (by linarith : (1:ℝ) ≤ Real.log x) (by linarith : (0:ℝ) ≤ 4*A+84)
            positivity)
        have h3 : Real.log x ^ (16 : ℕ) * Real.log x ^ (4 * A + 84) =
            Real.log x ^ (4 * A + 100) := by
          rw [hL16r, ← Real.rpow_add hLpos]
          congr 1
          ring
        linarith
      have hMJle : (MJ : ℝ) ≤ Real.log x ^ (4 * A + 100) := by
        rw [hMJcast]
        have hN4' : (N : ℝ) ^ 4 + 1 ≤ 16 * Real.log x ^ (4 * A + 84) + 1 :=
          add_le_add hN4 le_rfl
        exact le_trans hN4' hX17
      exact le_trans hcast hMJle
    let R : Finset ℕ := Finset.range (⌊2 * Y⌋₊ + 1)
    have hR_sub : ∀ j < N, cell j ⊆ R := by
      intro j hj p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpRng, hpr, hplo, hphi⟩ := hp
      rw [Finset.mem_range] at hpRng ⊢
      have hjle : ((j : ℝ) + 1) / (N : ℝ) ≤ 1 := by
        have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
        rw [div_le_one hNposR]
        exact this
      have hpowle : Y ^ (((j : ℝ) + 1) / (N : ℝ)) ≤ Y := by
        calc Y ^ (((j : ℝ) + 1) / (N : ℝ)) ≤ Y ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hYgt.le hjle
          _ = Y := Real.rpow_one Y
      have hple : (p : ℝ) ≤ Y := le_trans hphi hpowle
      have hple2 : (p : ℝ) ≤ 2 * Y := by linarith [hYpos]
      have hle_floor : p ≤ ⌊2 * Y⌋₊ := Nat.le_floor hple2
      omega
    let KC : ℕ → ℕ → ℕ → ℕ → Prop := fun p1 p2 p3 n4 =>
      p1.Prime ∧ Y ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < Y ^ upperC4 ε ∧
      p2.Prime ∧ Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) ∧
      p3.Prime ∧ Y ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
      p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
      upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log Y)
        (Real.log (p2 : ℝ) / Real.log Y) (Real.log (p3 : ℝ) / Real.log Y)
    have hkeep_exp : ∀ n : ℕ, keptCoeff n =
        ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          if KC p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 = n
          then ((upperRough n4 p3 : ℝ) : ℂ) else 0 := by
      intro n
      have h := sum_rightInterval_upperKept_tuple_sum_z4m8 (ε := ε) (x := x) hx0
        (fun m => if m = n then (1 : ℂ) else 0)
      simp only [← hYdef] at h
      have hL : (∑ m ∈ rightInterval ε x, (upperKept ε Y m : ℂ) *
          (if m = n then (1 : ℂ) else 0)) = keptCoeff n := by
        by_cases hn : n ∈ rightInterval ε x
        · rw [Finset.sum_eq_single n]
          · simp [keptCoeff, hn]
          · intro m hm hmn; simp [hmn]
          · intro hnot; exact absurd hn hnot
        · have hzero : ∀ m ∈ rightInterval ε x,
              (upperKept ε Y m : ℂ) * (if m = n then (1 : ℂ) else 0) = 0 := by
            intro m hm
            have hmn : m ≠ n := fun hh => hn (hh ▸ hm)
            simp [hmn]
          rw [Finset.sum_eq_zero hzero]
          simp [keptCoeff, hn]
      rw [hL] at h
      rw [h]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
        Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
      simp only [KC]
      by_cases hK : (p1.Prime ∧ Y ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < Y ^ upperC4 ε ∧
        p2.Prime ∧ Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) ∧
        p3.Prime ∧ Y ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
        p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
        upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log Y)
          (Real.log (p2 : ℝ) / Real.log Y) (Real.log (p3 : ℝ) / Real.log Y))
      · by_cases hp : p1 * p2 * p3 * n4 = n <;> simp [hK, hp]
      · by_cases hp : p1 * p2 * p3 * n4 = n <;> simp [hK, hp]
    let BP : ℕ → ℕ → ℕ → ℕ → Prop := fun p1 p2 p3 n4 =>
      ∃ j ∈ J, p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
        n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j)
    have hbox_single : ∀ j ∈ J, ∀ n : ℕ,
        boxCoeff j n =
          ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            if (p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
                n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ p1 * p2 * p3 * n4 = n)
            then (1 : ℂ) else 0 := by
      intro j hj n
      have hact : activeBox (dec1 j) (dec2 j) (dec3 j) := (hJ_sub j hj).2
      simp only [activeBox] at hact
      obtain ⟨hg1, hg2, hg3, h32, h21, hsf, hcov⟩ := hact
      simp only [goodCell] at hg1 hg2 hg3
      have hN1 : dec1 j < N := hg1.1
      have hN2 : dec2 j < N := hg2.1
      have hN3 : dec3 j < N := hg3.1
      have hcellR1 : cell (dec1 j) ⊆ R := hR_sub (dec1 j) hN1
      have hcellR2 : cell (dec2 j) ⊆ R := hR_sub (dec2 j) hN2
      have hcellR3 : cell (dec3 j) ⊆ R := hR_sub (dec3 j) hN3
      have hQrR : QrBox (dec1 j) (dec2 j) (dec3 j) ⊆ R := by
        intro n4 hn4
        simp only [QrBox] at hn4
        rw [Finset.mem_filter] at hn4
        obtain ⟨hIcc, hrest⟩ := hn4
        rw [Finset.mem_Icc] at hIcc
        have hP1 : (1 : ℝ) ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hP2 : (1 : ℝ) ≤ Y ^ ((dec2 j : ℝ) / (N : ℝ)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hP3 : (1 : ℝ) ≤ Y ^ ((dec3 j : ℝ) / (N : ℝ)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hPpos1 : (0 : ℝ) < Y ^ ((dec1 j : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
        have hPpos2 : (0 : ℝ) < Y ^ ((dec2 j : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
        have hPpos3 : (0 : ℝ) < Y ^ ((dec3 j : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
        have h12ge : (1 : ℝ) ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) := by
          have hh := mul_le_mul hP1 hP2 (by norm_num : (0 : ℝ) ≤ 1)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) hP1)
          simpa using hh
        have hPge : (1 : ℝ) ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) *
            Y ^ ((dec3 j : ℝ) / (N : ℝ)) := by
          have hpos : (0 : ℝ) ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) := by positivity
          have hh := mul_le_mul h12ge hP3 (by norm_num : (0 : ℝ) ≤ 1) hpos
          simpa using hh
        have hup : (n4 : ℝ) ≤ 2 * Y / (Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) *
            Y ^ ((dec3 j : ℝ) / (N : ℝ))) := hrest.2.1
        have hden_pos : (0 : ℝ) < Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) *
            Y ^ ((dec3 j : ℝ) / (N : ℝ)) := by positivity
        have h2 : (n4 : ℝ) ≤ 2 * Y := by
          have := (le_div_iff₀ hden_pos).mp hup
          have hYpos' : (0 : ℝ) < Y := hYpos
          have hden_ge : Y ^ ((dec1 j : ℝ) / (N : ℝ)) * Y ^ ((dec2 j : ℝ) / (N : ℝ)) *
              Y ^ ((dec3 j : ℝ) / (N : ℝ)) ≥ 1 := hPge
          nlinarith
        rw [Finset.mem_range]
        have hle_floor : n4 ≤ ⌊2 * Y⌋₊ := Nat.le_floor h2
        omega
      have hact2 : activeBox (dec1 j) (dec2 j) (dec3 j) := (hJ_sub j hj).2
      have hcard : boxCoeff j n =
          ((((RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n)).card : ℕ) : ℂ) := by
        simp only [boxCoeff, if_pos hact2]
      rw [hcard]
      have hc1 : ((((RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n)).card : ℕ) : ℂ)
          = ∑ t ∈ (RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n), (1 : ℂ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
      rw [hc1, Finset.sum_filter]
      simp only [RectBox, Finset.sum_product, prod4]
      have hex := sum_cell4_extend_z4m8 hcellR1 hcellR2 hcellR3 hQrR
        (fun a b c d => if a * b * c * d = n then (1 : ℂ) else 0)
      rw [hex]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases hmem : a ∈ cell (dec1 j) ∧ b ∈ cell (dec2 j) ∧ c ∈ cell (dec3 j) ∧
          d ∈ QrBox (dec1 j) (dec2 j) (dec3 j)
      · by_cases hpq : a * b * c * d = n <;> simp [hmem, hpq]
      · have hfalse : ¬ (a ∈ cell (dec1 j) ∧ b ∈ cell (dec2 j) ∧ c ∈ cell (dec3 j) ∧
            d ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ a * b * c * d = n) := by
          intro h; exact hmem ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        simp only [hmem, hfalse, if_false]
    have hbox_uniq : ∀ p1 p2 p3, ∀ j ∈ J, ∀ j' ∈ J,
        p1 ∈ cell (dec1 j) → p2 ∈ cell (dec2 j) → p3 ∈ cell (dec3 j) →
        p1 ∈ cell (dec1 j') → p2 ∈ cell (dec2 j') → p3 ∈ cell (dec3 j') → j = j' := by
      intro p1 p2 p3 j hj j' hj' hp1 hp2 hp3 hq1 hq2 hq3
      have e1 : dec1 j = dec1 j' := by
        refine cell_mem_unique_z4m8 (p := p1) hYgt hNpos ?_ ?_
        · simpa only [cell] using hp1
        · simpa only [cell] using hq1
      have e2 : dec2 j = dec2 j' := by
        refine cell_mem_unique_z4m8 (p := p2) hYgt hNpos ?_ ?_
        · simpa only [cell] using hp2
        · simpa only [cell] using hq2
      have e3 : dec3 j = dec3 j' := by
        refine cell_mem_unique_z4m8 (p := p3) hYgt hNpos ?_ ?_
        · simpa only [cell] using hp3
        · simpa only [cell] using hq3
      calc j = code3 (dec1 j) (dec2 j) (dec3 j) := (hcode_dec j).symm
        _ = code3 (dec1 j') (dec2 j') (dec3 j') := by rw [e1, e2, e3]
        _ = j' := hcode_dec j'
    have hbox_exp : ∀ n : ℕ, (∑ j ∈ J, boxCoeff j n) =
        ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          if BP p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 = n then (1 : ℂ) else 0 := by
      intro n
      have h1 : (∑ j ∈ J, boxCoeff j n) =
          ∑ j ∈ J, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            if (p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
                n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ p1 * p2 * p3 * n4 = n)
            then (1 : ℂ) else 0 :=
        Finset.sum_congr rfl fun j hj => hbox_single j hj n
      rw [h1]
      have hswap : (∑ j ∈ J, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            if (p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
                n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ p1 * p2 * p3 * n4 = n)
            then (1 : ℂ) else 0)
          = ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            ∑ j ∈ J,
            if (p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
                n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ p1 * p2 * p3 * n4 = n)
            then (1 : ℂ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p3 _ => ?_
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
        Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
      have hinner : (∑ j ∈ J,
            if (p1 ∈ cell (dec1 j) ∧ p2 ∈ cell (dec2 j) ∧ p3 ∈ cell (dec3 j) ∧
                n4 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) ∧ p1 * p2 * p3 * n4 = n)
            then (1 : ℂ) else 0)
          = if BP p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 = n then (1 : ℂ) else 0 := by
        by_cases hp : p1 * p2 * p3 * n4 = n
        · by_cases hB : BP p1 p2 p3 n4
          · have hBkeep := hB
            obtain ⟨j0, hj0J, hm1, hm2, hm3, hm4⟩ := hB
            rw [if_pos ⟨hBkeep, hp⟩]
            rw [Finset.sum_eq_single j0]
            · rw [if_pos ⟨hm1, hm2, hm3, hm4, hp⟩]
            · intro j hj hne
              refine if_neg ?_
              rintro ⟨h1, h2, h3, h4, h5⟩
              exact hne (hbox_uniq p1 p2 p3 j hj j0 hj0J h1 h2 h3 hm1 hm2 hm3)
            · intro hnot; exact absurd hj0J hnot
          · rw [if_neg (fun h => hB h.1)]
            refine Finset.sum_eq_zero fun j hj => if_neg ?_
            rintro ⟨h1, h2, h3, h4, h5⟩
            exact hB ⟨j, hj, h1, h2, h3, h4⟩
        · rw [if_neg (fun h => hp h.2)]
          refine Finset.sum_eq_zero fun j hj => if_neg ?_
          rintro ⟨-, -, -, -, h5⟩
          exact hp h5
      rw [hinner]
    have ha_exp : ∀ n : ℕ, a n =
        ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          if p1 * p2 * p3 * n4 = n then
            ((if KC p1 p2 p3 n4 then ((upperRough n4 p3 : ℝ) : ℂ) else 0) -
             (if BP p1 p2 p3 n4 then (1 : ℂ) else 0))
          else 0 := by
      intro n
      simp only [a]
      rw [hkeep_exp n, hbox_exp n, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p3 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n4 _ => ?_
      by_cases hp : p1 * p2 * p3 * n4 = n <;>
        by_cases hK : KC p1 p2 p3 n4 <;>
        by_cases hB : BP p1 p2 p3 n4 <;> simp [hp, hK, hB]
    let admCells : Finset ℕ := (Finset.range N).filter
      (fun j => (1 / δ : ℝ) ≤ Y ^ ((j : ℝ) / (N : ℝ)))
    let admTri : Finset ((ℕ × ℕ) × ℕ) := (admCells ×ˢ admCells) ×ˢ admCells
    let Qset : ℕ → Finset ℕ := fun j =>
      Finset.Icc ⌊Y ^ ((j : ℝ) / (N : ℝ))⌋₊ ⌊Y ^ ((j : ℝ) / (N : ℝ)) * ρ⌋₊
    let jlo : ℕ := ⌈(N : ℝ) * upperC1 ε⌉₊ - 1
    let jhi : ℕ := ⌈(N : ℝ) * upperC4 ε⌉₊ - 1
    let badCellSet : Finset ((ℕ × ℕ) × ℕ) := admTri.filter fun jj =>
      jj.1.1 = jlo ∨ jj.1.1 = jhi ∨ jj.1.2 = jlo ∨ jj.1.2 = jhi ∨
      jj.2 = jlo ∨ jj.2 = jhi ∨ jj.2 = jj.1.2 ∨ jj.1.2 = jj.1.1 ∨
        ¬ safe3 jj.1.1 jj.1.2 jj.2
    let Type1 : ℕ → ℕ → ℕ → ℕ → Prop := fun p1 p2 p3 n4 =>
      ∃ jj ∈ badCellSet, p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2
    let Type2 : ℕ → ℕ → ℕ → ℕ → Prop := fun p1 p2 p3 n4 =>
      ∃ jj ∈ admTri, p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
        ∃ q ∈ Qset jj.2, q ∣ n4
    have hρlt : ρ < 1 + 3 * δ := by
      have hle := grid_rho_le_z4m8 hYgt hδpos hNpos hNle2R
      have h2 : (1 + δ) ^ 2 < 1 + 3 * δ := by nlinarith [hδpos, hδ10]
      linarith
    have hρ3le : ρ ^ 3 ≤ 1 + 10 * δ := by
      have h1 : ρ ^ 3 ≤ (1 + 3 * δ) ^ 3 := pow_le_pow_left₀ hρpos.le hρle_1add 3
      have hexp : (1 + 3 * δ) ^ 3 = 1 + 9 * δ + 27 * δ ^ 2 + 27 * δ ^ 3 := by ring
      have hδ2 : δ ^ 2 ≤ δ / 10 := by nlinarith [hδpos, hδ10]
      have hδ3 : δ ^ 3 ≤ δ / 100 := by
        have hsq : δ ^ 3 = δ * δ ^ 2 := by ring
        have h1' := mul_le_mul_of_nonneg_left hδ2 hδpos.le
        have h2' : δ * (δ / 10) ≤ δ / 100 := by nlinarith [hδpos, hδ10]
        linarith [h1', h2', hsq]
      have hsmall : 27 * δ ^ 2 + 27 * δ ^ 3 ≤ δ := by nlinarith [hδ2, hδ3]
      linarith [hexp, h1, hsmall]
    have hcell_harm : ∀ j ∈ admCells, ∑ p ∈ cell j, (1 : ℝ) / (p : ℝ) ≤ 6 * δ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hjR, hjbig⟩ := hj
      have hjN : j < N := Finset.mem_range.mp hjR
      set P : ℝ := Y ^ ((j : ℝ) / (N : ℝ)) with hPdef
      have hPpos : 0 < P := Real.rpow_pos_of_pos hYpos _
      have hPnext : Y ^ (((j : ℝ) + 1) / (N : ℝ)) = P * ρ := by
        rw [hPdef, hρdef]
        have heq : ((j : ℝ) + 1) / (N : ℝ) = (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hFG : P ≤ (1 + 3 * δ) * P := by nlinarith [hPpos, hδpos]
      have hS : ∀ p ∈ cell j, P ≤ (p : ℝ) ∧ (p : ℝ) < (1 + 3 * δ) * P := by
        intro p hp
        have hc := hcell_sub j hjN p hp
        constructor
        · linarith [hc.2.1]
        · have hple : (p : ℝ) ≤ P * ρ := by rw [← hPnext]; exact hc.2.2
          have hlt : P * ρ < (1 + 3 * δ) * P := by
            have := mul_lt_mul_of_pos_left hρlt hPpos
            linarith
          linarith
      exact cell_sum_le_z4m8 (G := (1 + 3 * δ) * P) hPpos hFG le_rfl hjbig hδpos (cell j) hS
    have hQ_harm : ∀ j ∈ admCells, ∑ q ∈ Qset j, (1 : ℝ) / (q : ℝ) ≤ 12 * δ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hjR, hjbig⟩ := hj
      exact Qset_harm_le_12_z4m8 (P := Y ^ ((j : ℝ) / (N : ℝ))) (ρ := ρ) (δ := δ)
        (Real.rpow_pos_of_pos hYpos _) hδpos hρgt hρle_1add hδ10 hjbig
    have hcell_adm_of_prime : ∀ j < N, ∀ p ∈ cell j,
        Y ^ upperC1 ε ≤ (p : ℝ) → j ∈ admCells := by
      intro j hjN p hp hpA
      have hc := hcell_sub j hjN p hp
      have hPnext : Y ^ (((j : ℝ) + 1) / (N : ℝ)) = Y ^ ((j : ℝ) / (N : ℝ)) * ρ := by
        rw [hρdef]
        have heq : ((j : ℝ) + 1) / (N : ℝ) = (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hPpos : 0 < Y ^ ((j : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
      have hPge : Y ^ upperC1 ε ≤ Y ^ ((j : ℝ) / (N : ℝ)) * ρ := by
        rw [← hPnext]; exact le_trans hpA hc.2.2
      have hρ2 : ρ ≤ 2 := by linarith [hρle103]
      have hP2 : Y ^ upperC1 ε ≤ Y ^ ((j : ℝ) / (N : ℝ)) * 2 :=
        le_trans hPge (mul_le_mul_of_nonneg_left hρ2 hPpos.le)
      have hA4 : (4 / δ : ℝ) ≤ Y ^ upperC1 ε := by
        have h4 := mul_le_mul_of_nonneg_left hPminQuarter (by norm_num : (0 : ℝ) ≤ 4)
        have h4' : (4 : ℝ) * (1 / δ) ≤ Y ^ upperC1 ε := by
          have e : (4 : ℝ) * (Y ^ upperC1 ε / 4) = Y ^ upperC1 ε := by ring
          linarith [h4, e]
        have e2 : (4 : ℝ) * (1 / δ) = 4 / δ := by ring
        linarith [h4', e2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, by linarith⟩
    have hgood_or_special : ∀ j < N, ∀ p ∈ cell j,
        Y ^ upperC1 ε ≤ (p : ℝ) → (p : ℝ) < Y ^ upperC4 ε →
        goodCell j ∨ j = jlo ∨ j = jhi := by
      intro j hjN p hp hA hB
      have hc := hcell_sub j hjN p hp
      have hlogYpos : 0 < Real.log Y := Real.log_pos hYgt
      have hp0 : 0 < (p : ℝ) := by
        have := hc.1.two_le
        exact_mod_cast (show 0 < p by omega)
      have hβuy : Real.log (p : ℝ) / Real.log Y ≤ ((j : ℝ) + 1) / (N : ℝ) := by
        have h := Real.log_le_log hp0 hc.2.2
        rw [Real.log_rpow hYpos] at h
        calc Real.log (p : ℝ) / Real.log Y ≤ ((((j : ℝ) + 1) / (N : ℝ)) * Real.log Y) /
              Real.log Y := div_le_div_of_nonneg_right h hlogYpos.le
          _ = ((j : ℝ) + 1) / (N : ℝ) := by field_simp [hlogYpos.ne']
      have hβly : Real.log (p : ℝ) / Real.log Y < upperC4 ε := by
        have h := Real.log_lt_log hp0 hB
        rw [Real.log_rpow hYpos] at h
        calc Real.log (p : ℝ) / Real.log Y < (upperC4 ε * Real.log Y) / Real.log Y :=
              div_lt_div_of_pos_right h hlogYpos
          _ = upperC4 ε := by field_simp [hlogYpos.ne']
      have hβhy : upperC1 ε ≤ Real.log (p : ℝ) / Real.log Y := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hA
        rw [Real.log_rpow hYpos] at h
        calc upperC1 ε = (upperC1 ε * Real.log Y) / Real.log Y := by field_simp [hlogYpos.ne']
          _ ≤ Real.log (p : ℝ) / Real.log Y := div_le_div_of_nonneg_right h hlogYpos.le
      by_cases hg : goodCell j
      · exact Or.inl hg
      · have hnotand : ¬ (j < N ∧ upperC1 ε ≤ (j : ℝ) / (N : ℝ) ∧
            ((j : ℝ) + 1) / (N : ℝ) < upperC4 ε) := by
          simpa only [goodCell] using hg
        have hfail : ¬ (upperC1 ε ≤ (j : ℝ) / (N : ℝ)) ∨
            ¬ (((j : ℝ) + 1) / (N : ℝ) < upperC4 ε) := by
          by_contra hcon
          push_neg at hcon
          exact hnotand ⟨hjN, hcon.1, hcon.2⟩
        rcases hfail with hlow | hhigh
        · right; left
          have hlt : (j : ℝ) / (N : ℝ) < upperC1 ε := lt_of_not_ge hlow
          have hx_lt : (j : ℝ) < (N : ℝ) * upperC1 ε := by
            rw [div_lt_iff₀ hNposR] at hlt
            linarith
          have hceil_le : ⌈(N : ℝ) * upperC1 ε⌉₊ ≤ j + 1 := by
            apply Nat.ceil_le.mpr
            have h1 : upperC1 ε ≤ ((j : ℝ) + 1) / (N : ℝ) := le_trans hβhy hβuy
            have h2 : (N : ℝ) * upperC1 ε ≤ (j : ℝ) + 1 := by
              have hm := mul_le_mul_of_nonneg_left h1 hNposR.le
              have heq : (N : ℝ) * (((j : ℝ) + 1) / (N : ℝ)) = (j : ℝ) + 1 := by
                field_simp [hNposR.ne']
              linarith [hm, heq]
            push_cast
            linarith
          have hceil_gt : j < ⌈(N : ℝ) * upperC1 ε⌉₊ := by
            have hle_ceil : (N : ℝ) * upperC1 ε ≤ (⌈(N : ℝ) * upperC1 ε⌉₊ : ℝ) := Nat.le_ceil _
            have : (j : ℝ) < (⌈(N : ℝ) * upperC1 ε⌉₊ : ℝ) := lt_of_lt_of_le hx_lt hle_ceil
            exact_mod_cast this
          have hcpos : 0 < ⌈(N : ℝ) * upperC1 ε⌉₊ := by
            have hxpos : 0 < (N : ℝ) * upperC1 ε := mul_pos hNposR hc1pos
            exact Nat.ceil_pos.mpr hxpos
          have : j = jlo := by
            unfold jlo
            omega
          exact this
        · right; right
          have hge : upperC4 ε ≤ ((j : ℝ) + 1) / (N : ℝ) := le_of_not_gt hhigh
          have hβlj : (j : ℝ) / (N : ℝ) < Real.log (p : ℝ) / Real.log Y := by
            have h := Real.log_lt_log (Real.rpow_pos_of_pos hYpos _) hc.2.1
            rw [Real.log_rpow hYpos] at h
            calc (j : ℝ) / (N : ℝ) = (((j : ℝ) / (N : ℝ)) * Real.log Y) / Real.log Y := by
                  field_simp [hlogYpos.ne']
              _ < Real.log (p : ℝ) / Real.log Y := div_lt_div_of_pos_right h hlogYpos
          have hx_lt : (j : ℝ) < (N : ℝ) * upperC4 ε := by
            have h := le_trans hβlj.le hβly.le
            have hlt2 : (j : ℝ) / (N : ℝ) < upperC4 ε := lt_of_lt_of_le hβlj hβly.le
            rw [div_lt_iff₀ hNposR] at hlt2
            linarith
          have hceil_le : ⌈(N : ℝ) * upperC4 ε⌉₊ ≤ j + 1 := by
            apply Nat.ceil_le.mpr
            have h2 : (N : ℝ) * upperC4 ε ≤ (j : ℝ) + 1 := by
              have hm := mul_le_mul_of_nonneg_left hge hNposR.le
              have heq : (N : ℝ) * (((j : ℝ) + 1) / (N : ℝ)) = (j : ℝ) + 1 := by
                field_simp [hNposR.ne']
              linarith [hm, heq]
            push_cast
            linarith
          have hceil_gt : j < ⌈(N : ℝ) * upperC4 ε⌉₊ := by
            have hle_ceil : (N : ℝ) * upperC4 ε ≤ (⌈(N : ℝ) * upperC4 ε⌉₊ : ℝ) := Nat.le_ceil _
            have : (j : ℝ) < (⌈(N : ℝ) * upperC4 ε⌉₊ : ℝ) := lt_of_lt_of_le hx_lt hle_ceil
            exact_mod_cast this
          have hc4pos : 0 < upperC4 ε := by
            unfold upperC4
            norm_num at hε8 ⊢
            linarith
          have hcpos : 0 < ⌈(N : ℝ) * upperC4 ε⌉₊ := by
            have hxpos : 0 < (N : ℝ) * upperC4 ε := mul_pos hNposR hc4pos
            exact Nat.ceil_pos.mpr hxpos
          have : j = jhi := by
            unfold jhi
            omega
          exact this
    have hBP_KC : ∀ p1 p2 p3 n4, p1 * p2 * p3 * n4 ∈ rightInterval ε x →
        BP p1 p2 p3 n4 → KC p1 p2 p3 n4 := by
      intro p1 p2 p3 n4 hprod hB
      obtain ⟨j, hjJ, hm1, hm2, hm3, hm4⟩ := hB
      have hact := (hJ_sub j hjJ).2
      simp only [activeBox] at hact
      obtain ⟨hg1, hg2, hg3, h32, h21, hsf, hcov⟩ := hact
      simp only [goodCell] at hg1 hg2 hg3
      have c1 := hcell_sub (dec1 j) hg1.1 p1 hm1
      have c2 := hcell_sub (dec2 j) hg2.1 p2 hm2
      have c3 := hcell_sub (dec3 j) hg3.1 p3 hm3
      have hpowadd : ∀ a b : ℕ, Y ^ (((a : ℝ) + 1) / (N : ℝ)) =
          Y ^ ((a : ℝ) / (N : ℝ)) * ρ := by
        intro a b
        rw [hρdef]
        have heq : ((a : ℝ) + 1) / (N : ℝ) = (a : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have ha1 : Y ^ upperC1 ε ≤ (p1 : ℝ) := by
        have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hYgt.le hg1.2.1
        linarith [c1.2.1]
      have ha2 : Y ^ upperC1 ε ≤ (p2 : ℝ) := by
        have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec2 j : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hYgt.le hg2.2.1
        linarith [c2.2.1]
      have ha3 : Y ^ upperC1 ε ≤ (p3 : ℝ) := by
        have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec3 j : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hYgt.le hg3.2.1
        linarith [c3.2.1]
      have hb1 : (p1 : ℝ) < Y ^ upperC4 ε := by
        have h1 : Y ^ (((dec1 j : ℝ) + 1) / (N : ℝ)) < Y ^ upperC4 ε :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) hg1.2.2
        linarith [c1.2.2]
      have hb2 : (p2 : ℝ) < Y ^ upperC4 ε := by
        have h1 : Y ^ (((dec2 j : ℝ) + 1) / (N : ℝ)) < Y ^ upperC4 ε :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) hg2.2.2
        linarith [c2.2.2]
      have hb3 : (p3 : ℝ) < Y ^ upperC4 ε := by
        have h1 : Y ^ (((dec3 j : ℝ) + 1) / (N : ℝ)) < Y ^ upperC4 ε :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) hg3.2.2
        linarith [c3.2.2]
      have hp3p2 : (p3 : ℝ) < (p2 : ℝ) := by
        have hle : Y ^ (((dec3 j : ℝ) + 1) / (N : ℝ)) ≤ Y ^ ((dec2 j : ℝ) / (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hYgt.le
          apply div_le_div_of_nonneg_right _ hNposR.le
          have : dec3 j + 1 ≤ dec2 j := by omega
          exact_mod_cast this
        have hlt : Y ^ ((dec2 j : ℝ) / (N : ℝ)) < (p2 : ℝ) := c2.2.1
        linarith [c3.2.2, hle, hlt]
      have hp2p1 : (p2 : ℝ) < (p1 : ℝ) := by
        have hle : Y ^ (((dec2 j : ℝ) + 1) / (N : ℝ)) ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hYgt.le
          apply div_le_div_of_nonneg_right _ hNposR.le
          have : dec2 j + 1 ≤ dec1 j := by omega
          exact_mod_cast this
        have hlt : Y ^ ((dec1 j : ℝ) / (N : ℝ)) < (p1 : ℝ) := c1.2.1
        linarith [c2.2.2, hle, hlt]
      have hlogYpos : 0 < Real.log Y := Real.log_pos hYgt
      have hp0 : 0 < (p1 : ℝ) := by
        have := c1.1.two_le; exact_mod_cast (show 0 < p1 by omega)
      have hbeta_cl : ∀ p : ℕ, 0 < (p : ℝ) → Y ^ ((dec1 j : ℝ) / (N : ℝ)) < (p : ℝ) ->
          Y ^ ((dec1 j : ℝ) / (N : ℝ)) * ρ = Y ^ (((dec1 j : ℝ) + 1) / (N : ℝ)) := fun _ _ _ => (hpowadd (dec1 j) 0).symm
      have hβ1lo : (dec1 j : ℝ) / (N : ℝ) < Real.log (p1 : ℝ) / Real.log Y :=
        (log_div_lt_rpow_iff_z4m8 hYgt hp0).mpr c1.2.1
      have hβ1hi : Real.log (p1 : ℝ) / Real.log Y ≤ ((dec1 j : ℝ) + 1) / (N : ℝ) :=
        (log_div_le_rpow_iff_z4m8 hYgt hp0).mpr c1.2.2
      have hβ2lo : (dec2 j : ℝ) / (N : ℝ) < Real.log (p2 : ℝ) / Real.log Y :=
        (log_div_lt_rpow_iff_z4m8 hYgt (by have := c2.1.two_le; exact_mod_cast (show 0 < p2 by omega))).mpr c2.2.1
      have hβ2hi : Real.log (p2 : ℝ) / Real.log Y ≤ ((dec2 j : ℝ) + 1) / (N : ℝ) :=
        (log_div_le_rpow_iff_z4m8 hYgt (by have := c2.1.two_le; exact_mod_cast (show 0 < p2 by omega))).mpr c2.2.2
      have hβ3lo : (dec3 j : ℝ) / (N : ℝ) < Real.log (p3 : ℝ) / Real.log Y :=
        (log_div_lt_rpow_iff_z4m8 hYgt (by have := c3.1.two_le; exact_mod_cast (show 0 < p3 by omega))).mpr c3.2.1
      have hβ3hi : Real.log (p3 : ℝ) / Real.log Y ≤ ((dec3 j : ℝ) + 1) / (N : ℝ) :=
        (log_div_le_rpow_iff_z4m8 hYgt (by have := c3.1.two_le; exact_mod_cast (show 0 < p3 by omega))).mpr c3.2.2
      have hβ1abs : |Real.log (p1 : ℝ) / Real.log Y - (dec1 j : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have h2 : ((dec1 j : ℝ) + 1) / (N : ℝ) - (dec1 j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          field_simp [hNposR.ne']; ring
        linarith
      have hβ2abs : |Real.log (p2 : ℝ) / Real.log Y - (dec2 j : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have h2 : ((dec2 j : ℝ) + 1) / (N : ℝ) - (dec2 j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          field_simp [hNposR.ne']; ring
        linarith
      have hβ3abs : |Real.log (p3 : ℝ) / Real.log Y - (dec3 j : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have h2 : ((dec3 j : ℝ) + 1) / (N : ℝ) - (dec3 j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          field_simp [hNposR.ne']; ring
        linarith
      have hsafe' : ∀ c1 c2 c3 : ℤ,
          (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
          ∀ k : ℝ,
            (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
              k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
              k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
              k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
              k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
            21 * (1 / (N : ℝ)) <
              |(c1 : ℝ) * ((dec1 j : ℝ) / (N : ℝ)) + (c2 : ℝ) * ((dec2 j : ℝ) / (N : ℝ)) +
                  (c3 : ℝ) * ((dec3 j : ℝ) / (N : ℝ)) - k| := by
        intro c1 c2 c3 hc k hk
        have h := hsf c1 c2 c3 hc k hk
        have heq : 21 * (1 / (N : ℝ)) = 21 / (N : ℝ) := by ring
        rwa [heq]
      have hcovβ : upperPrimeCovered ε
          (Real.log (p1 : ℝ) / Real.log Y) (Real.log (p2 : ℝ) / Real.log Y)
          (Real.log (p3 : ℝ) / Real.log Y) :=
        (upperPrimeCovered_const_z4m8 (h := 1 / (N : ℝ)) (lo1 := (dec1 j : ℝ) / (N : ℝ))
          (lo2 := (dec2 j : ℝ) / (N : ℝ)) (lo3 := (dec3 j : ℝ) / (N : ℝ))
          (β1 := Real.log (p1 : ℝ) / Real.log Y) (β2 := Real.log (p2 : ℝ) / Real.log Y)
          (β3 := Real.log (p3 : ℝ) / Real.log Y) (by positivity)
          hβ1abs hβ2abs hβ3abs hsafe').mpr hcov
      exact ⟨c1.1, ha1, hb1, c2.1, ha2, hp2p1, c3.1, ha3, hp3p2, hprod, hcovβ⟩
    have hclass : ∀ p1 p2 p3 n4, p1 * p2 * p3 * n4 ∈ rightInterval ε x →
        ((if KC p1 p2 p3 n4 then ((upperRough n4 p3 : ℝ) : ℂ) else 0) -
         (if BP p1 p2 p3 n4 then (1 : ℂ) else 0)) ≠ 0 →
        Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4 := by
      intro p1 p2 p3 n4 hprod hval
      have hrough01 : upperRough n4 p3 = 0 ∨ upperRough n4 p3 = 1 := by
        unfold upperRough
        split_ifs <;> simp
      by_cases hK : KC p1 p2 p3 n4
      · by_cases hB : BP p1 p2 p3 n4
        · -- Type 2: psi-cut through an active box
          rw [if_pos hK, if_pos hB] at hval
          have hrough0 : upperRough n4 p3 = 0 := by
            rcases hrough01 with h0 | h1
            · exact h0
            · rw [h1] at hval; norm_num at hval
          obtain ⟨j, hjJ, hm1, hm2, hm3, hm4⟩ := hB
          have hact := (hJ_sub j hjJ).2
          simp only [activeBox] at hact
          obtain ⟨hg1, hg2, hg3, h32, h21, hsf, hcov⟩ := hact
          simp only [goodCell] at hg1 hg2 hg3
          have hA4 : (4 / δ : ℝ) ≤ Y ^ upperC1 ε := by
            have h4 := mul_le_mul_of_nonneg_left hPminQuarter (by norm_num : (0 : ℝ) ≤ 4)
            have h4' : (4 : ℝ) * (1 / δ) ≤ Y ^ upperC1 ε := by
              have e : (4 : ℝ) * (Y ^ upperC1 ε / 4) = Y ^ upperC1 ε := by ring
              linarith [h4, e]
            have e2 : (4 : ℝ) * (1 / δ) = 4 / δ := by ring
            linarith [h4', e2]
          have hpow_ge : ∀ a : ℕ, upperC1 ε ≤ (a : ℝ) / (N : ℝ) →
              (1 / δ : ℝ) ≤ Y ^ ((a : ℝ) / (N : ℝ)) := by
            intro a ha
            have h1 : Y ^ upperC1 ε ≤ Y ^ ((a : ℝ) / (N : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hYgt.le ha
            have h4le : 4 / δ ≤ Y ^ ((a : ℝ) / (N : ℝ)) := le_trans hA4 h1
            have hinvδpos : (0 : ℝ) < 1 / δ := by positivity
            linarith
          have ha1 : dec1 j ∈ admCells :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg1.1, hpow_ge _ hg1.2.1⟩
          have ha2 : dec2 j ∈ admCells :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg2.1, hpow_ge _ hg2.2.1⟩
          have ha3 : dec3 j ∈ admCells :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg3.1, hpow_ge _ hg3.2.1⟩
          have hjjadm : (((dec1 j, dec2 j), dec3 j) : (ℕ × ℕ) × ℕ) ∈ admTri := by
            simp only [admTri, Finset.mem_product]
            exact ⟨⟨ha1, ha2⟩, ha3⟩
          have hQr := hm4
          simp only [QrBox] at hQr
          rw [Finset.mem_filter] at hQr
          obtain ⟨hIcc, hrest⟩ := hQr
          have hallQ : ∀ q ∈ n4.primeFactors, Y ^ ((dec3 j : ℝ) / (N : ℝ)) ≤ (q : ℝ) := hrest.2.2
          have hexq : ∃ q ∈ n4.primeFactors, (q : ℝ) < (p3 : ℝ) := by
            unfold upperRough at hrough0
            by_cases hall : ∀ p ∈ n4.primeFactors, p3 ≤ (p : ℝ)
            · rw [if_pos hall] at hrough0; norm_num at hrough0
            · push_neg at hall; exact hall
          obtain ⟨q, hqmem, hqlt⟩ := hexq
          have hqdvd : q ∣ n4 := (Nat.mem_primeFactors.mp hqmem).2.1
          have hj3N : dec3 j < N := hg3.1
          have hp3cell := hcell_sub (dec3 j) hj3N p3 hm3
          have hPnext : Y ^ ((dec3 j : ℝ) / (N : ℝ)) * ρ =
              Y ^ (((dec3 j : ℝ) + 1) / (N : ℝ)) := by
            rw [hρdef]
            have heq : ((dec3 j : ℝ) + 1) / (N : ℝ) = (dec3 j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
              rw [add_div]
            rw [heq, Real.rpow_add hYpos]
          have hq_hi : (q : ℝ) ≤ Y ^ ((dec3 j : ℝ) / (N : ℝ)) * ρ := by
            rw [hPnext]; exact le_trans hqlt.le hp3cell.2.2
          have hq_lo : Y ^ ((dec3 j : ℝ) / (N : ℝ)) ≤ (q : ℝ) := hallQ q hqmem
          have hqQ : q ∈ Qset (dec3 j) := by
            simp only [Qset, Finset.mem_Icc]
            constructor
            · have hfloor : (⌊Y ^ ((dec3 j : ℝ) / (N : ℝ))⌋₊ : ℝ) ≤ Y ^ ((dec3 j : ℝ) / (N : ℝ)) :=
                Nat.floor_le (Real.rpow_nonneg hYpos.le _)
              have : (⌊Y ^ ((dec3 j : ℝ) / (N : ℝ))⌋₊ : ℝ) ≤ (q : ℝ) := le_trans hfloor hq_lo
              exact_mod_cast this
            · exact Nat.le_floor hq_hi
          refine Or.inr ⟨((dec1 j, dec2 j), dec3 j), hjjadm, hm1, hm2, hm3, q, hqQ, hqdvd⟩
        · -- Type 1: kept tuple outside active boxes
          have hrough1 : upperRough n4 p3 = 1 := by
            rw [if_pos hK, if_neg hB, sub_zero] at hval
            rcases hrough01 with h0 | h1
            · rw [h0] at hval; simp at hval
            · exact h1
          simp only [KC] at hK
          obtain ⟨hp1, hA1, hBB1, hp2, hA2, hBB2, hp3, hA3, hBB3, hprodK, hcov⟩ := hK
          have hY1le : Y ^ upperC4 ε < Y := by
            calc Y ^ upperC4 ε ≤ Y ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hYgt.le hc4lehalf
              _ < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hYgt (by norm_num)
              _ = Y := Real.rpow_one Y
          have hp1Y : (p1 : ℝ) ≤ Y := by linarith [hBB1, hY1le]
          have hp2Y : (p2 : ℝ) ≤ Y := by linarith [hBB2, hBB1, hY1le]
          have hp3Y : (p3 : ℝ) ≤ Y := by linarith [hBB3, hBB2, hBB1, hY1le]
          set j1 : ℕ := ⌈(Real.log (p1 : ℝ) / Real.log Y) * (N : ℝ)⌉₊ - 1 with hj1def
          set j2 : ℕ := ⌈(Real.log (p2 : ℝ) / Real.log Y) * (N : ℝ)⌉₊ - 1 with hj2def
          set j3 : ℕ := ⌈(Real.log (p3 : ℝ) / Real.log Y) * (N : ℝ)⌉₊ - 1 with hj3def
          have hj1p := cellIdx_props_z4m8 hYgt hNpos hp1 hp1Y
          have hj2p := cellIdx_props_z4m8 hYgt hNpos hp2 hp2Y
          have hj3p := cellIdx_props_z4m8 hYgt hNpos hp3 hp3Y
          simp only [← hj1def] at hj1p
          simp only [← hj2def] at hj2p
          simp only [← hj3def] at hj3p
          obtain ⟨hj1N, hj1lo, hj1hi, hj1mem⟩ := hj1p
          obtain ⟨hj2N, hj2lo, hj2hi, hj2mem⟩ := hj2p
          obtain ⟨hj3N, hj3lo, hj3hi, hj3mem⟩ := hj3p
          have hmem1 : p1 ∈ cell j1 := by simpa only [cell] using hj1mem
          have hmem2 : p2 ∈ cell j2 := by simpa only [cell] using hj2mem
          have hmem3 : p3 ∈ cell j3 := by simpa only [cell] using hj3mem
          have hadm1 : j1 ∈ admCells := hcell_adm_of_prime j1 hj1N p1 hmem1 hA1
          have hadm2 : j2 ∈ admCells := hcell_adm_of_prime j2 hj2N p2 hmem2 hA2
          have hadm3 : j3 ∈ admCells := hcell_adm_of_prime j3 hj3N p3 hmem3 hA3
          have hjjadm : ((j1, j2), j3) ∈ admTri := by
            simp only [admTri, Finset.mem_product]
            exact ⟨⟨hadm1, hadm2⟩, hadm3⟩
          have hlogYpos : 0 < Real.log Y := Real.log_pos hYgt
          have hβ3lt2 : Real.log (p3 : ℝ) / Real.log Y < Real.log (p2 : ℝ) / Real.log Y := by
            have hp3r : 0 < (p3 : ℝ) := by
              have := hp3.two_le; exact_mod_cast (show 0 < p3 by omega)
            have h := Real.log_lt_log hp3r hBB3
            exact div_lt_div_of_pos_right h hlogYpos
          have hβ2lt1 : Real.log (p2 : ℝ) / Real.log Y < Real.log (p1 : ℝ) / Real.log Y := by
            have hp2r : 0 < (p2 : ℝ) := by
              have := hp2.two_le; exact_mod_cast (show 0 < p2 by omega)
            have h := Real.log_lt_log hp2r hBB2
            exact div_lt_div_of_pos_right h hlogYpos
          have hj32le : j3 ≤ j2 := by
            by_contra hgt
            have hgt' : j2 + 1 ≤ j3 := by omega
            have hexp : ((j2 : ℝ) + 1) / (N : ℝ) ≤ (j3 : ℝ) / (N : ℝ) := by
              apply div_le_div_of_nonneg_right _ hNposR.le
              exact_mod_cast hgt'
            have hj3 : (j3 : ℝ) / (N : ℝ) < Real.log (p3 : ℝ) / Real.log Y := hj3lo
            have hj2 : Real.log (p2 : ℝ) / Real.log Y ≤ ((j2 : ℝ) + 1) / (N : ℝ) := hj2hi
            linarith
          have hj21le : j2 ≤ j1 := by
            by_contra hgt
            have hgt' : j1 + 1 ≤ j2 := by omega
            have hexp : ((j1 : ℝ) + 1) / (N : ℝ) ≤ (j2 : ℝ) / (N : ℝ) := by
              apply div_le_div_of_nonneg_right _ hNposR.le
              exact_mod_cast hgt'
            have hj2 : (j2 : ℝ) / (N : ℝ) < Real.log (p2 : ℝ) / Real.log Y := hj2lo
            have hj1 : Real.log (p1 : ℝ) / Real.log Y ≤ ((j1 : ℝ) + 1) / (N : ℝ) := hj1hi
            linarith
          have hjjbad : ((j1, j2), j3) ∈ badCellSet := by
            simp only [badCellSet, Finset.mem_filter]
            refine ⟨hjjadm, ?_⟩
            by_cases hsp : (j1 = jlo ∨ j1 = jhi ∨ j2 = jlo ∨ j2 = jhi ∨
                j3 = jlo ∨ j3 = jhi ∨ j3 = j2 ∨ j2 = j1)
            · rcases hsp with h | h | h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
            · have hnotsp1 : j1 ≠ jlo ∧ j1 ≠ jhi := by
                constructor
                · intro h; exact hsp (Or.inl h)
                · intro h; exact hsp (Or.inr (Or.inl h))
              have hnotsp2 : j2 ≠ jlo ∧ j2 ≠ jhi := by
                constructor
                · intro h; exact hsp (Or.inr (Or.inr (Or.inl h)))
                · intro h; exact hsp (Or.inr (Or.inr (Or.inr (Or.inl h))))
              have hnotsp3 : j3 ≠ jlo ∧ j3 ≠ jhi := by
                constructor
                · intro h; exact hsp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · intro h; exact hsp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              have hnotsame : j3 ≠ j2 ∧ j2 ≠ j1 := by
                constructor
                · intro h; exact hsp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                · intro h; exact hsp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
              have hg1 : goodCell j1 := by
                rcases hgood_or_special j1 hj1N p1 hmem1 hA1 hBB1 with h | h | h
                · exact h
                · exact absurd h hnotsp1.1
                · exact absurd h hnotsp1.2
              have hg2 : goodCell j2 := by
                rcases hgood_or_special j2 hj2N p2 hmem2 hA2 (lt_trans hBB2 hBB1) with h | h | h
                · exact h
                · exact absurd h hnotsp2.1
                · exact absurd h hnotsp2.2
              have hg3 : goodCell j3 := by
                rcases hgood_or_special j3 hj3N p3 hmem3 hA3 (lt_trans hBB3 (lt_trans hBB2 hBB1)) with h | h | h
                · exact h
                · exact absurd h hnotsp3.1
                · exact absurd h hnotsp3.2
              by_cases hsf : safe3 j1 j2 j3
              · -- contradiction with not BP
                exfalso
                simp only [goodCell] at hg1 hg2 hg3
                have h32' : j3 < j2 := lt_of_le_of_ne hj32le hnotsame.1
                have h21' : j2 < j1 := lt_of_le_of_ne hj21le hnotsame.2
                have hβ1lo : (j1 : ℝ) / (N : ℝ) < Real.log (p1 : ℝ) / Real.log Y := hj1lo
                have hβ1hi : Real.log (p1 : ℝ) / Real.log Y ≤ ((j1 : ℝ) + 1) / (N : ℝ) := hj1hi
                have hβ2lo : (j2 : ℝ) / (N : ℝ) < Real.log (p2 : ℝ) / Real.log Y := hj2lo
                have hβ2hi : Real.log (p2 : ℝ) / Real.log Y ≤ ((j2 : ℝ) + 1) / (N : ℝ) := hj2hi
                have hβ3lo : (j3 : ℝ) / (N : ℝ) < Real.log (p3 : ℝ) / Real.log Y := hj3lo
                have hβ3hi : Real.log (p3 : ℝ) / Real.log Y ≤ ((j3 : ℝ) + 1) / (N : ℝ) := hj3hi
                have hβ1abs : |Real.log (p1 : ℝ) / Real.log Y - (j1 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
                  rw [abs_of_nonneg (by linarith)]
                  have h2 : ((j1 : ℝ) + 1) / (N : ℝ) - (j1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                    field_simp [hNposR.ne']; ring
                  linarith
                have hβ2abs : |Real.log (p2 : ℝ) / Real.log Y - (j2 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
                  rw [abs_of_nonneg (by linarith)]
                  have h2 : ((j2 : ℝ) + 1) / (N : ℝ) - (j2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                    field_simp [hNposR.ne']; ring
                  linarith
                have hβ3abs : |Real.log (p3 : ℝ) / Real.log Y - (j3 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
                  rw [abs_of_nonneg (by linarith)]
                  have h2 : ((j3 : ℝ) + 1) / (N : ℝ) - (j3 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                    field_simp [hNposR.ne']; ring
                  linarith
                have hsafe' : ∀ c1 c2 c3 : ℤ,
                    (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
                    ∀ k : ℝ,
                      (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
                        k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
                        k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
                        k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
                        k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
                      21 * (1 / (N : ℝ)) <
                        |(c1 : ℝ) * ((j1 : ℝ) / (N : ℝ)) + (c2 : ℝ) * ((j2 : ℝ) / (N : ℝ)) +
                            (c3 : ℝ) * ((j3 : ℝ) / (N : ℝ)) - k| := by
                  intro c1 c2 c3 hc k hk
                  have h := hsf c1 c2 c3 hc k hk
                  have heq : 21 * (1 / (N : ℝ)) = 21 / (N : ℝ) := by ring
                  rwa [heq]
                have hcovcorner : upperPrimeCovered ε ((j1 : ℝ) / (N : ℝ))
                    ((j2 : ℝ) / (N : ℝ)) ((j3 : ℝ) / (N : ℝ)) :=
                  (upperPrimeCovered_const_z4m8 (h := 1 / (N : ℝ)) (lo1 := (j1 : ℝ) / (N : ℝ))
                    (lo2 := (j2 : ℝ) / (N : ℝ)) (lo3 := (j3 : ℝ) / (N : ℝ))
                    (β1 := Real.log (p1 : ℝ) / Real.log Y) (β2 := Real.log (p2 : ℝ) / Real.log Y)
                    (β3 := Real.log (p3 : ℝ) / Real.log Y) (by positivity)
                    hβ1abs hβ2abs hβ3abs hsafe').mp hcov
                have hact' : activeBox j1 j2 j3 :=
                  ⟨hg1, hg2, hg3, h32', h21', hsf, hcovcorner⟩
                set jcode : ℕ := code3 j1 j2 j3 with hjcodem
                have hjcodeJ : jcode ∈ J := by
                  simp only [J, Finset.mem_filter]
                  refine ⟨Finset.mem_range.mpr ?_, ?_⟩
                  · rw [hjcodem]; exact hcode_lt_MJ j1 j2 j3 hj1N hj2N hj3N
                  · rw [hjcodem]
                    have hdd := hdec_code j1 j2 j3
                    rw [hdd.1, hdd.2.1, hdd.2.2]
                    exact hact'
                have hP1 : (0 : ℝ) < Y ^ ((j1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
                have hP2 : (0 : ℝ) < Y ^ ((j2 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
                have hP3 : (0 : ℝ) < Y ^ ((j3 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hYpos _
                set P123 : ℝ := Y ^ ((j1 : ℝ) / (N : ℝ)) * Y ^ ((j2 : ℝ) / (N : ℝ)) *
                  Y ^ ((j3 : ℝ) / (N : ℝ)) with hP123def
                have hP123pos : 0 < P123 := by positivity
                have hcell1 := hcell_sub j1 hj1N p1 hmem1
                have hcell2 := hcell_sub j2 hj2N p2 hmem2
                have hcell3 := hcell_sub j3 hj3N p3 hmem3
                have hprodR := rightInterval_bounds_z4m8 hx0 hprodK
                have hn4pos : 0 < n4 := by
                  rcases Nat.eq_zero_or_pos n4 with h0 | h0
                  · subst n4
                    simp only [mul_zero, Nat.cast_zero] at hprodR
                    linarith [hprodR.1]
                  · exact h0
                have hprod_cast : ((p1 * p2 * p3 * n4 : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (n4 : ℝ) := by
                  push_cast; ring
                have hp123_pos : 0 < (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
                  have h1 : (0 : ℝ) < p1 := by have := hp1.two_le; exact_mod_cast (show 0 < p1 by omega)
                  have h2 : (0 : ℝ) < p2 := by have := hp2.two_le; exact_mod_cast (show 0 < p2 by omega)
                  have h3 : (0 : ℝ) < p3 := by have := hp3.two_le; exact_mod_cast (show 0 < p3 by omega)
                  positivity
                have hp123_gt : P123 < (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
                  have h1 : P123 < (p1 : ℝ) * Y ^ ((j2 : ℝ) / (N : ℝ)) * Y ^ ((j3 : ℝ) / (N : ℝ)) := by
                    have := mul_lt_mul_of_pos_right hcell1.2.1 hP2
                    have := mul_lt_mul_of_pos_right this hP3
                    simpa [P123, mul_assoc] using this
                  have h2 : (p1 : ℝ) * Y ^ ((j2 : ℝ) / (N : ℝ)) * Y ^ ((j3 : ℝ) / (N : ℝ)) <
                      (p1 : ℝ) * (p2 : ℝ) * Y ^ ((j3 : ℝ) / (N : ℝ)) := by
                    have h1' : (0 : ℝ) < p1 := by have := hp1.two_le; exact_mod_cast (show 0 < p1 by omega)
                    have := mul_lt_mul_of_pos_left hcell2.2.1 h1'
                    exact mul_lt_mul_of_pos_right this hP3 |> fun hh => by linarith
                  have h3 : (p1 : ℝ) * (p2 : ℝ) * Y ^ ((j3 : ℝ) / (N : ℝ)) <
                      (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
                    have h12 : (0 : ℝ) < p1 * p2 := by
                      have h1' : (0 : ℝ) < p1 := by have := hp1.two_le; exact_mod_cast (show 0 < p1 by omega)
                      have h2' : (0 : ℝ) < p2 := by have := hp2.two_le; exact_mod_cast (show 0 < p2 by omega)
                      positivity
                    exact mul_lt_mul_of_pos_left hcell3.2.1 h12
                  linarith
                have hp123_le : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ P123 * ρ ^ 3 := by
                  have h1 : (p1 : ℝ) ≤ Y ^ ((j1 : ℝ) / (N : ℝ)) * ρ := by
                    have := hcell1.2.2
                    rw [show Y ^ (((j1 : ℝ) + 1) / (N : ℝ)) =
                      Y ^ ((j1 : ℝ) / (N : ℝ)) * ρ from by
                        rw [hρdef]
                        have heq : ((j1 : ℝ) + 1) / (N : ℝ) = (j1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
                        rw [heq, Real.rpow_add hYpos]] at this
                    exact this
                  have h2 : (p2 : ℝ) ≤ Y ^ ((j2 : ℝ) / (N : ℝ)) * ρ := by
                    have := hcell2.2.2
                    rw [show Y ^ (((j2 : ℝ) + 1) / (N : ℝ)) =
                      Y ^ ((j2 : ℝ) / (N : ℝ)) * ρ from by
                        rw [hρdef]
                        have heq : ((j2 : ℝ) + 1) / (N : ℝ) = (j2 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
                        rw [heq, Real.rpow_add hYpos]] at this
                    exact this
                  have h3 : (p3 : ℝ) ≤ Y ^ ((j3 : ℝ) / (N : ℝ)) * ρ := by
                    have := hcell3.2.2
                    rw [show Y ^ (((j3 : ℝ) + 1) / (N : ℝ)) =
                      Y ^ ((j3 : ℝ) / (N : ℝ)) * ρ from by
                        rw [hρdef]
                        have heq : ((j3 : ℝ) + 1) / (N : ℝ) = (j3 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by rw [add_div]
                        rw [heq, Real.rpow_add hYpos]] at this
                    exact this
                  have hpos1 : (0 : ℝ) < Y ^ ((j1 : ℝ) / (N : ℝ)) := hP1
                  have hpos2 : (0 : ℝ) < Y ^ ((j2 : ℝ) / (N : ℝ)) := hP2
                  have hpos3 : (0 : ℝ) < Y ^ ((j3 : ℝ) / (N : ℝ)) := hP3
                  have h12 : (0 : ℝ) ≤ p3 := by
                    have := hp3.two_le; exact_mod_cast (show 0 ≤ p3 by omega)
                  calc (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤
                        (Y ^ ((j1 : ℝ) / (N : ℝ)) * ρ) * (Y ^ ((j2 : ℝ) / (N : ℝ)) * ρ) *
                          (Y ^ ((j3 : ℝ) / (N : ℝ)) * ρ) := by
                          apply mul_le_mul
                          · exact mul_le_mul h1 h2 (by have := hp2.two_le; positivity) (by positivity)
                          · exact h3
                          · have := hp3.two_le; positivity
                          · positivity
                    _ = P123 * ρ ^ 3 := by rw [hP123def]; ring
                have hn4_lo : Y / (ρ ^ 3 * P123) < (n4 : ℝ) := by
                  have hlt : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (n4 : ℝ) > Y := by
                    rw [← hprod_cast]; exact hprodR.1
                  have h1 : Y < (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (n4 : ℝ) := hlt
                  have h2 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ P123 * ρ ^ 3 := hp123_le
                  have hposn : (0 : ℝ) < (n4 : ℝ) := by exact_mod_cast hn4pos
                  have h3 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (n4 : ℝ) ≤ P123 * ρ ^ 3 * (n4 : ℝ) :=
                    mul_le_mul_of_nonneg_right h2 hposn.le
                  have h4 : Y < P123 * ρ ^ 3 * (n4 : ℝ) := lt_of_lt_of_le h1 h3
                  have h5 : (0 : ℝ) < ρ ^ 3 * P123 := by positivity
                  rw [div_lt_iff₀ h5]
                  nlinarith [h4]
                have hn4_hi : (n4 : ℝ) ≤ 2 * Y / P123 := by
                  have hle : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (n4 : ℝ) ≤ 2 * Y := by
                    rw [← hprod_cast]; exact hprodR.2.1
                  have hgt : P123 < (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := hp123_gt
                  rw [le_div_iff₀ hP123pos]
                  nlinarith
                have hprim4 : ∀ q ∈ n4.primeFactors, Y ^ ((j3 : ℝ) / (N : ℝ)) ≤ (q : ℝ) := by
                  have hall : ∀ p ∈ n4.primeFactors, p3 ≤ (p : ℝ) := by
                    unfold upperRough at hrough1
                    by_cases hh : ∀ p ∈ n4.primeFactors, p3 ≤ (p : ℝ)
                    · exact hh
                    · rw [if_neg hh] at hrough1; norm_num at hrough1
                  intro q hq
                  have h1 := hall q hq
                  linarith [hcell3.2.1]
                have hn4Qr : n4 ∈ QrBox j1 j2 j3 := by
                  simp only [QrBox]
                  rw [Finset.mem_filter]
                  constructor
                  · rw [Finset.mem_Icc]
                    refine ⟨hn4pos, ?_⟩
                    exact Nat.le_floor (by rw [← hP123def]; exact hn4_hi)
                  · refine ⟨?_, ?_, hprim4⟩
                    · rw [← hP123def]; exact hn4_lo
                    · rw [← hP123def]; exact hn4_hi
                have hmemRect : (p1, p2, p3, n4) ∈ RectBox j1 j2 j3 := by
                  simp only [RectBox, Finset.mem_product]
                  exact ⟨hmem1, hmem2, hmem3, hn4Qr⟩
                have hBP' : BP p1 p2 p3 n4 := by
                  refine ⟨jcode, hjcodeJ, ?_, ?_, ?_, ?_⟩
                  · rw [hjcodem]
                    have hdd := hdec_code j1 j2 j3
                    rw [hdd.1]; exact hmem1
                  · rw [hjcodem]
                    have hdd := hdec_code j1 j2 j3
                    rw [hdd.2.1]; exact hmem2
                  · rw [hjcodem]
                    have hdd := hdec_code j1 j2 j3
                    rw [hdd.2.2]; exact hmem3
                  · rw [hjcodem]
                    have hdd := hdec_code j1 j2 j3
                    rw [hdd.1, hdd.2.1, hdd.2.2]; exact hn4Qr
                exact hB hBP'
              · -- safe3 fails
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsf)))))))
          exact Or.inl ⟨((j1, j2), j3), hjjbad, hmem1, hmem2, hmem3⟩
      · -- hK false impossible
        by_cases hB : BP p1 p2 p3 n4
        · exfalso
          exact hK (hBP_KC p1 p2 p3 n4 hprod hB)
        · exfalso
          apply hval
          rw [if_neg hK, if_neg hB]
          ring
    have hRectProd : ∀ j1 j2 j3,
        ∀ a ∈ cell j1, ∀ b ∈ cell j2, ∀ c ∈ cell j3, ∀ d ∈ QrBox j1 j2 j3,
          Y / ρ ^ 3 < ((a * b * c * d : ℕ) : ℝ) ∧
            ((a * b * c * d : ℕ) : ℝ) ≤ 2 * ρ ^ 3 * Y := by
      intro j1 j2 j3 a ha b hb c hc d hd
      set P1 : ℝ := Y ^ ((j1 : ℝ) / (N : ℝ)) with hP1def
      set P2 : ℝ := Y ^ ((j2 : ℝ) / (N : ℝ)) with hP2def
      set P3 : ℝ := Y ^ ((j3 : ℝ) / (N : ℝ)) with hP3def
      have hP1pos : 0 < P1 := Real.rpow_pos_of_pos hYpos _
      have hP2pos : 0 < P2 := Real.rpow_pos_of_pos hYpos _
      have hP3pos : 0 < P3 := Real.rpow_pos_of_pos hYpos _
      have hP123pos : 0 < P1 * P2 * P3 := by positivity
      have hca := (Finset.mem_filter.mp ha).2
      have hcb := (Finset.mem_filter.mp hb).2
      have hcc := (Finset.mem_filter.mp hc).2
      have hcd := (Finset.mem_filter.mp hd).2
      have hPhi1 : Y ^ (((j1 : ℝ) + 1) / (N : ℝ)) = P1 * ρ := by
        rw [hP1def, hρdef]
        have heq : ((j1 : ℝ) + 1) / (N : ℝ) = (j1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hPhi2 : Y ^ (((j2 : ℝ) + 1) / (N : ℝ)) = P2 * ρ := by
        rw [hP2def, hρdef]
        have heq : ((j2 : ℝ) + 1) / (N : ℝ) = (j2 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have hPhi3 : Y ^ (((j3 : ℝ) + 1) / (N : ℝ)) = P3 * ρ := by
        rw [hP3def, hρdef]
        have heq : ((j3 : ℝ) + 1) / (N : ℝ) = (j3 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [add_div]
        rw [heq, Real.rpow_add hYpos]
      have ha_pos : 0 < (a : ℝ) := lt_trans hP1pos hca.2.1
      have hb_pos : 0 < (b : ℝ) := lt_trans hP2pos hcb.2.1
      have hc_pos : 0 < (c : ℝ) := lt_trans hP3pos hcc.2.1
      have ha_hi : (a : ℝ) ≤ P1 * ρ := by rw [← hPhi1]; exact hca.2.2
      have hb_hi : (b : ℝ) ≤ P2 * ρ := by rw [← hPhi2]; exact hcb.2.2
      have hc_hi : (c : ℝ) ≤ P3 * ρ := by rw [← hPhi3]; exact hcc.2.2
      have hQlo : Y / (ρ ^ 3 * (P1 * P2 * P3)) < (d : ℝ) := by
        simpa [QrBox] using hcd.1
      have hQhi : (d : ℝ) ≤ 2 * Y / (P1 * P2 * P3) := by
        simpa [QrBox] using hcd.2.1
      have hd_pos : 0 < (d : ℝ) := by
        have hLposQ : 0 < Y / (ρ ^ 3 * (P1 * P2 * P3)) := by positivity
        linarith
      have hlow : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
          (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) := by
        have h1 : P1 * P2 < (a : ℝ) * (b : ℝ) := by
          have x1 : P1 * P2 < (a : ℝ) * P2 := mul_lt_mul_of_pos_right hca.2.1 hP2pos
          have x2 : (a : ℝ) * P2 < (a : ℝ) * (b : ℝ) := mul_lt_mul_of_pos_left hcb.2.1 ha_pos
          exact lt_trans x1 x2
        have h2 : P1 * P2 * P3 < (a : ℝ) * (b : ℝ) * (c : ℝ) := by
          have x1 : P1 * P2 * P3 < (a : ℝ) * (b : ℝ) * P3 :=
            mul_lt_mul_of_pos_right h1 hP3pos
          have x2 : (a : ℝ) * (b : ℝ) * P3 < (a : ℝ) * (b : ℝ) * (c : ℝ) :=
            mul_lt_mul_of_pos_left hcc.2.1 (mul_pos ha_pos hb_pos)
          exact lt_trans x1 x2
        have hLposQ : 0 < Y / (ρ ^ 3 * (P1 * P2 * P3)) := by positivity
        have x1 : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
            (a : ℝ) * (b : ℝ) * (c : ℝ) * (Y / (ρ ^ 3 * (P1 * P2 * P3))) :=
          mul_lt_mul_of_pos_right h2 hLposQ
        have x2 : (a : ℝ) * (b : ℝ) * (c : ℝ) * (Y / (ρ ^ 3 * (P1 * P2 * P3))) <
            (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) :=
          mul_lt_mul_of_pos_left hQlo (by positivity)
        exact lt_trans x1 x2
      have hlow_eq : P1 * P2 * P3 * (Y / (ρ ^ 3 * (P1 * P2 * P3))) = Y / ρ ^ 3 := by
        field_simp [hP1pos.ne', hP2pos.ne', hP3pos.ne', hρpos.ne']
      have hhalf : (1 / 2 : ℝ) < 1 / ρ ^ 3 := by
        rw [lt_div_iff₀ (pow_pos hρpos 3)]
        have hρ3pos : 0 < ρ ^ 3 := pow_pos hρpos 3
        nlinarith [hρcube]
      have hlow_half : (1 / 2 : ℝ) * Y < Y / ρ ^ 3 := by
        have h1 : Y * (1 / 2) < Y * (1 / ρ ^ 3) :=
          mul_lt_mul_of_pos_left hhalf hYpos
        have h2 : Y / ρ ^ 3 = Y * (1 / ρ ^ 3) := by field_simp [hρpos.ne']
        nlinarith
      have hup : (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) ≤ 2 * ρ ^ 3 * Y := by
        have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (P1 * ρ) * (P2 * ρ) * (P3 * ρ) := by
          have x1 : (a : ℝ) * (b : ℝ) ≤ (P1 * ρ) * (b : ℝ) :=
            mul_le_mul_of_nonneg_right ha_hi hb_pos.le
          have x2 : (P1 * ρ) * (b : ℝ) ≤ (P1 * ρ) * (P2 * ρ) :=
            mul_le_mul_of_nonneg_left hb_hi (by positivity)
          have x3 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (P1 * ρ) * (P2 * ρ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans x1 x2) hc_pos.le
          have x4 : (P1 * ρ) * (P2 * ρ) * (c : ℝ) ≤
              (P1 * ρ) * (P2 * ρ) * (P3 * ρ) :=
            mul_le_mul_of_nonneg_left hc_hi (by positivity)
          exact le_trans x3 x4
        have h2 : (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) ≤
            ((P1 * ρ) * (P2 * ρ) * (P3 * ρ)) * (2 * Y / (P1 * P2 * P3)) :=
          mul_le_mul h1 hQhi hd_pos.le (by positivity)
        have heq : ((P1 * ρ) * (P2 * ρ) * (P3 * ρ)) * (2 * Y / (P1 * P2 * P3)) =
            2 * ρ ^ 3 * Y := by
          field_simp [hP1pos.ne', hP2pos.ne', hP3pos.ne']
          try ring
        linarith
      constructor
      · rw [hlow_eq] at hlow
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        exact hlow
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        exact hup

    have hρ3ge1 : (1 : ℝ) ≤ ρ ^ 3 := by
      have h := pow_le_pow_right₀ hρgt.le (show (1 : ℕ) ≤ 3 by norm_num)
      exact le_trans hρgt.le (by simpa using h)
    have ha_witness : ∀ n, a n ≠ 0 → ∃ p1 p2 p3 n4, p1 ∈ R ∧ p2 ∈ R ∧ p3 ∈ R ∧ n4 ∈ R ∧
        p1 * p2 * p3 * n4 = n ∧
        ((if KC p1 p2 p3 n4 then ((upperRough n4 p3 : ℝ) : ℂ) else 0) -
         (if BP p1 p2 p3 n4 then (1 : ℂ) else 0)) ≠ 0 := by
      intro n han
      by_contra hno
      apply han
      rw [ha_exp n]
      refine Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 =>
        Finset.sum_eq_zero fun p3 hp3 => Finset.sum_eq_zero fun n4 hn4 => ?_
      by_cases hp : p1 * p2 * p3 * n4 = n
      · have hc0 : ((if KC p1 p2 p3 n4 then ((upperRough n4 p3 : ℝ) : ℂ) else 0) -
            (if BP p1 p2 p3 n4 then (1 : ℂ) else 0)) = 0 := by
          by_contra hc
          exact hno ⟨p1, p2, p3, n4, hp1, hp2, hp3, hn4, hp, hc⟩
        rw [if_pos hp, hc0]
      · rw [if_neg hp]
    have hsupport : ∀ n, a n ≠ 0 → Y / ρ ^ 3 < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ρ ^ 3 * Y := by
      intro n han
      by_cases hnR : n ∈ rightInterval ε x
      · have hb := rightInterval_bounds_z4m8 hx0 hnR
        constructor
        · have hlt1 : (1 : ℝ) < ρ ^ 3 := by
            have h := pow_le_pow_right₀ hρgt.le (show (1 : ℕ) ≤ 3 by norm_num)
            have h2 : ρ ≤ ρ ^ 3 := by simpa using h
            linarith
          have : Y / ρ ^ 3 < Y := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ρ ^ 3)]
            nlinarith [hYpos]
          linarith [hb.1]
        · nlinarith [hb.2.1, hρ3ge1, hYpos]
      · obtain ⟨p1, p2, p3, n4, hp1, hp2, hp3, hn4, hprod, hc⟩ := ha_witness n han
        have hKCf : ¬ KC p1 p2 p3 n4 := by
          intro hK
          simp only [KC] at hK
          rcases hK with ⟨-, -, -, -, -, -, -, -, -, hprodR, -⟩
          exact hnR (hprod ▸ hprodR)
        have hBPt : BP p1 p2 p3 n4 := by
          by_contra hB
          apply hc
          rw [if_neg hKCf, if_neg hB]
          ring
        obtain ⟨j, hjJ, ht1, ht2, ht3, ht4⟩ := hBPt
        have hP := hRectProd (dec1 j) (dec2 j) (dec3 j) p1 ht1 p2 ht2 p3 ht3 n4 ht4
        rw [hprod] at hP
        exact hP
    have hkept_norm_le : ∀ n, ‖keptCoeff n‖ ≤ 729 := by
      intro n
      by_cases hnR : n ∈ rightInterval ε x
      · have hb := rightInterval_bounds_z4m8 hx0 hnR
        have hn0 : n ≠ 0 := by omega
        have hnle : (n : ℝ) ≤ 3 * Y := by linarith [hb.2.1, hYpos]
        let U : Finset (ℕ × ℕ × ℕ × ℕ) := R ×ˢ (R ×ˢ (R ×ˢ R))
        have hkeep := hkeep_exp n
        have hconv : (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            (if KC p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 = n
             then ((upperRough n4 p3 : ℝ) : ℂ) else 0))
            = ∑ T ∈ U, (if KC T.1 T.2.1 T.2.2.1 T.2.2.2 ∧
                T.1 * T.2.1 * T.2.2.1 * T.2.2.2 = n
                then ((upperRough T.2.2.2 T.2.2.1 : ℝ) : ℂ) else 0) := by
          have hc0 := sum_nested4_eq_product_complex_z4m8 (M := ⌊2 * Y⌋₊)
            (fun p1 p2 p3 n4 => if KC p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 = n
              then ((upperRough n4 p3 : ℝ) : ℂ) else 0)
          simpa only [U, R] using hc0
        rw [hkeep, hconv]
        let Tset : Finset (ℕ × ℕ × ℕ × ℕ) := U.filter (fun T =>
          KC T.1 T.2.1 T.2.2.1 T.2.2.2 ∧ T.1 * T.2.1 * T.2.2.1 * T.2.2.2 = n)
        have hsumfilt : (∑ T ∈ U, (if KC T.1 T.2.1 T.2.2.1 T.2.2.2 ∧
              T.1 * T.2.1 * T.2.2.1 * T.2.2.2 = n
              then ((upperRough T.2.2.2 T.2.2.1 : ℝ) : ℂ) else 0))
            = ∑ T ∈ Tset, ((upperRough T.2.2.2 T.2.2.1 : ℝ) : ℂ) := by
          rw [Finset.sum_filter]
        rw [hsumfilt]
        have hcardT : Tset.card ≤ 729 := by
          refine fiber_card_le_729_z4m8 hε hε8 hY243 hn0 hnle Tset ?_
          intro t ht
          rw [Finset.mem_filter] at ht
          obtain ⟨htU, hKCt, hprodt⟩ := ht
          simp only [KC] at hKCt
          rcases hKCt with ⟨hp1, hA1, -, hp2, hA2, -, hp3, hA3, -, -, -⟩
          exact ⟨hp1, hp2, hp3, hA1, hA2, hA3, hprodt⟩
        calc ‖∑ T ∈ Tset, ((upperRough T.2.2.2 T.2.2.1 : ℝ) : ℂ)‖
            ≤ ∑ T ∈ Tset, ‖((upperRough T.2.2.2 T.2.2.1 : ℝ) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ T ∈ Tset, (1 : ℝ) := by
              refine Finset.sum_le_sum fun T _ => ?_
              rw [Complex.norm_real]
              unfold upperRough
              split_ifs <;> norm_num [abs_of_nonneg]
          _ = (Tset.card : ℝ) := by simp
          _ ≤ 729 := by exact_mod_cast hcardT
      · have h0 : keptCoeff n = 0 := by simp only [keptCoeff, if_neg hnR]
        rw [h0]
        norm_num
    have hRect_mem_parts : ∀ j ∈ J, ∀ t ∈ RectBox (dec1 j) (dec2 j) (dec3 j),
        t.1 ∈ cell (dec1 j) ∧ t.2.1 ∈ cell (dec2 j) ∧ t.2.2.1 ∈ cell (dec3 j) ∧
          t.2.2.2 ∈ QrBox (dec1 j) (dec2 j) (dec3 j) := by
      intro j hj t ht
      simpa only [RectBox, Finset.mem_product] using ht
    have hRect_pos : ∀ j1 j2 j3, ∀ t ∈ RectBox j1 j2 j3, 0 < prod4 t := by
      intro j1 j2 j3 t ht
      simp only [RectBox, Finset.mem_product, prod4] at ht ⊢
      obtain ⟨h1, h2, h3, h4⟩ := ht
      have hp1 : 0 < t.1 := by
        have := (Finset.mem_filter.mp h1).2.1.two_le; omega
      have hp2 : 0 < t.2.1 := by
        have := (Finset.mem_filter.mp h2).2.1.two_le; omega
      have hp3 : 0 < t.2.2.1 := by
        have := (Finset.mem_filter.mp h3).2.1.two_le; omega
      have hn4 : 0 < t.2.2.2 := by
        have hIcc := (Finset.mem_filter.mp h4).1
        have := (Finset.mem_Icc.mp hIcc).1
        omega
      positivity
    have hbox_sum_le : ∀ n, ‖∑ j ∈ J, boxCoeff j n‖ ≤ 729 := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        have hzero : ∀ j ∈ J, boxCoeff j 0 = 0 := by
          intro j hj
          have hact2 : activeBox (dec1 j) (dec2 j) (dec3 j) := (hJ_sub j hj).2
          have hcard0 : ((RectBox (dec1 j) (dec2 j) (dec3 j)).filter
              (fun t => prod4 t = 0)).card = 0 := by
            rw [Finset.card_filter_eq_zero_iff]
            intro t ht hprod
            have := hRect_pos (dec1 j) (dec2 j) (dec3 j) t ht
            omega
          simp only [boxCoeff, if_pos hact2, hcard0, Nat.cast_zero]
        rw [Finset.sum_eq_zero (fun j hj => hzero j hj)]
        norm_num
      · let Tbig : Finset (ℕ × ℕ × ℕ × ℕ) := J.biUnion (fun j =>
            (RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n))
        have hdisj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
            Disjoint ((RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n))
              ((RectBox (dec1 j') (dec2 j') (dec3 j')).filter (fun t => prod4 t = n)) := by
          intro j hj j' hj' hne
          rw [Finset.disjoint_left]
          intro t ht ht'
          rw [Finset.mem_filter] at ht ht'
          obtain ⟨htR, -⟩ := ht
          obtain ⟨htR', -⟩ := ht'
          have hparts := hRect_mem_parts j hj t htR
          have hparts' := hRect_mem_parts j' hj' t htR'
          have e1 : dec1 j = dec1 j' := by
            refine cell_mem_unique_z4m8 (p := t.1) hYgt hNpos ?_ ?_
            · simpa only [cell] using hparts.1
            · simpa only [cell] using hparts'.1
          have e2 : dec2 j = dec2 j' := by
            refine cell_mem_unique_z4m8 (p := t.2.1) hYgt hNpos ?_ ?_
            · simpa only [cell] using hparts.2.1
            · simpa only [cell] using hparts'.2.1
          have e3 : dec3 j = dec3 j' := by
            refine cell_mem_unique_z4m8 (p := t.2.2.1) hYgt hNpos ?_ ?_
            · simpa only [cell] using hparts.2.2.1
            · simpa only [cell] using hparts'.2.2.1
          exact hne (calc j = code3 (dec1 j) (dec2 j) (dec3 j) := (hcode_dec j).symm
            _ = code3 (dec1 j') (dec2 j') (dec3 j') := by rw [e1, e2, e3]
            _ = j' := hcode_dec j')
        have hTbigcard : Tbig.card = ∑ j ∈ J,
            ((RectBox (dec1 j) (dec2 j) (dec3 j)).filter (fun t => prod4 t = n)).card := by
          simp only [Tbig]
          rw [Finset.card_biUnion]
          intro j hj j' hj' hne
          exact hdisj j hj j' hj' hne
        have hsum_eq : (∑ j ∈ J, boxCoeff j n) = (Tbig.card : ℂ) := by
          have hc : ∀ j ∈ J, boxCoeff j n =
              ((((RectBox (dec1 j) (dec2 j) (dec3 j)).filter
                (fun t => prod4 t = n)).card : ℕ) : ℂ) := by
            intro j hj
            simp only [boxCoeff, if_pos ((hJ_sub j hj).2)]
          rw [Finset.sum_congr rfl hc, hTbigcard, Nat.cast_sum]
        have hboxcard_le : Tbig.card ≤ 729 := by
          by_cases hne : Tbig.Nonempty
          · obtain ⟨t0, ht0⟩ := hne
            have hnle : (n : ℝ) ≤ 3 * Y := by
              simp only [Tbig, Finset.mem_biUnion] at ht0
              obtain ⟨j0, hj0, ht0f⟩ := ht0
              rw [Finset.mem_filter] at ht0f
              obtain ⟨ht0R, ht0prod⟩ := ht0f
              have hp := hRect_mem_parts j0 hj0 t0 ht0R
              have hwin := hBoxWindow (dec1 j0) (dec2 j0) (dec3 j0)
                t0.1 hp.1 t0.2.1 hp.2.1 t0.2.2.1 hp.2.2.1 t0.2.2.2 hp.2.2.2
              have hcast : ((prod4 t0 : ℕ) : ℝ) < 3 * Y := hwin.2
              rw [ht0prod] at hcast
              exact le_of_lt hcast
            refine fiber_card_le_729_z4m8 hε hε8 hY243 hn0 hnle Tbig ?_
            intro t ht
            simp only [Tbig, Finset.mem_biUnion] at ht
            obtain ⟨j, hj, htf⟩ := ht
            rw [Finset.mem_filter] at htf
            obtain ⟨htR, htprod⟩ := htf
            have hp := hRect_mem_parts j hj t htR
            have hact := (hJ_sub j hj).2
            simp only [activeBox] at hact
            obtain ⟨hg1, hg2, hg3, -⟩ := hact
            simp only [goodCell] at hg1 hg2 hg3
            have hm1 := hcell_sub (dec1 j) hg1.1 t.1 hp.1
            have hm2 := hcell_sub (dec2 j) hg2.1 t.2.1 hp.2.1
            have hm3 := hcell_sub (dec3 j) hg3.1 t.2.2.1 hp.2.2.1
            have hA1 : Y ^ upperC1 ε ≤ (t.1 : ℝ) := by
              have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec1 j : ℝ) / (N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hYgt.le hg1.2.1
              linarith [hm1.2.1]
            have hA2 : Y ^ upperC1 ε ≤ (t.2.1 : ℝ) := by
              have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec2 j : ℝ) / (N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hYgt.le hg2.2.1
              linarith [hm2.2.1]
            have hA3 : Y ^ upperC1 ε ≤ (t.2.2.1 : ℝ) := by
              have h1 : Y ^ upperC1 ε ≤ Y ^ ((dec3 j : ℝ) / (N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hYgt.le hg3.2.1
              linarith [hm3.2.1]
            exact ⟨hm1.1, hm2.1, hm3.1, hA1, hA2, hA3, htprod⟩
          · have hempty : Tbig = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            rw [hempty]
            simp
        rw [hsum_eq, Complex.norm_natCast]
        have : (Tbig.card : ℝ) ≤ 729 := by exact_mod_cast hboxcard_le
        exact this
    have ha_span : ∀ n, ‖a n‖ ≤ 1458 := by
      intro n
      have h1 := hkept_norm_le n
      have h2 := hbox_sum_le n
      calc ‖a n‖ = ‖keptCoeff n - ∑ j ∈ J, boxCoeff j n‖ := by simp only [a]
        _ ≤ ‖keptCoeff n‖ + ‖∑ j ∈ J, boxCoeff j n‖ := norm_sub_le _ _
        _ ≤ 729 + 729 := add_le_add h1 h2
        _ = 1458 := by norm_num
    have hbadcard : (badCellSet.card : ℝ) ≤ 2000000 * (N : ℝ) ^ 2 := by
      obtain ⟨forms, hfcard, hfsub, hfcov⟩ := bounded_forms_exists_z4m8
      let all3 : Finset ((ℕ × ℕ) × ℕ) :=
        (Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N
      let Klist : ℝ → Prop := fun k =>
        k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)
      let unsafeSet : Finset ((ℕ × ℕ) × ℕ) := all3.filter (fun p =>
        ∃ c ∈ forms, ∃ k : ℝ, Klist k ∧
          |(c.1.1 : ℝ) * (p.1.1 : ℝ) + (c.1.2 : ℝ) * (p.1.2 : ℝ) +
              (c.2 : ℝ) * (p.2 : ℝ) - k * (N : ℝ)| ≤ 21)
      have hunsafe : (unsafeSet.card : ℝ) ≤ 1500000 * (N : ℝ) ^ 2 := by
        refine plane_bad_card_aux_z4m8 (N := N) (ε := ε) unsafeSet forms hfcard ?_ hfsub ?_
        · intro c h1 h2 h3 hne
          exact hfcov c h1 h2 h3 hne
        · intro p hp
          simp only [unsafeSet, all3, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨h1N, h2N⟩, h3N⟩, c, hcforms, k, hklist, hband⟩
          have hcprop := hfsub c hcforms
          exact ⟨h1N, h2N, h3N, c, hcprop, k, hklist, hband⟩
      let linBand : ℤ → ℤ → ℤ → ℝ → Finset ((ℕ × ℕ) × ℕ) := fun a b c k =>
        all3.filter (fun p => |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) +
            (c : ℝ) * (p.2 : ℝ) - k * (N : ℝ)| ≤ 21)
      have hlin_card : ∀ a b c : ℤ, (a, b, c) ≠ (0, 0, 0) → ∀ k : ℝ,
          ((linBand a b c k).card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        intro a b c habc k
        have h := linear_form_triple_card_le_z4m8 (N := N) a b c habc k
        simpa only [linBand, all3] using h
      set B1 : Finset ((ℕ × ℕ) × ℕ) := linBand 1 0 0 ((jlo : ℝ) / (N : ℝ))
      set B2 : Finset ((ℕ × ℕ) × ℕ) := linBand 1 0 0 ((jhi : ℝ) / (N : ℝ))
      set B3 : Finset ((ℕ × ℕ) × ℕ) := linBand 0 1 0 ((jlo : ℝ) / (N : ℝ))
      set B4 : Finset ((ℕ × ℕ) × ℕ) := linBand 0 1 0 ((jhi : ℝ) / (N : ℝ))
      set B5 : Finset ((ℕ × ℕ) × ℕ) := linBand 0 0 1 ((jlo : ℝ) / (N : ℝ))
      set B6 : Finset ((ℕ × ℕ) × ℕ) := linBand 0 0 1 ((jhi : ℝ) / (N : ℝ))
      set B7 : Finset ((ℕ × ℕ) × ℕ) := linBand 0 (-1) 1 0
      set B8 : Finset ((ℕ × ℕ) × ℕ) := linBand (-1) 1 0 0
      have hB1c : (B1.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B1] using hlin_card 1 0 0 (by norm_num) ((jlo : ℝ) / (N : ℝ))
      have hB2c : (B2.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B2] using hlin_card 1 0 0 (by norm_num) ((jhi : ℝ) / (N : ℝ))
      have hB3c : (B3.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B3] using hlin_card 0 1 0 (by norm_num) ((jlo : ℝ) / (N : ℝ))
      have hB4c : (B4.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B4] using hlin_card 0 1 0 (by norm_num) ((jhi : ℝ) / (N : ℝ))
      have hB5c : (B5.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B5] using hlin_card 0 0 1 (by norm_num) ((jlo : ℝ) / (N : ℝ))
      have hB6c : (B6.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B6] using hlin_card 0 0 1 (by norm_num) ((jhi : ℝ) / (N : ℝ))
      have hB7c : (B7.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B7] using hlin_card 0 (-1) 1 (by norm_num) (0 : ℝ)
      have hB8c : (B8.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        simpa only [B8] using hlin_card (-1) 1 0 (by norm_num) (0 : ℝ)
      let bandFn : ℕ → Finset ((ℕ × ℕ) × ℕ) := fun i =>
        if i = 0 then B1 else if i = 1 then B2 else if i = 2 then B3 else
        if i = 3 then B4 else if i = 4 then B5 else if i = 5 then B6 else
        if i = 6 then B7 else B8
      have hband_card : ∀ i ∈ Finset.range 8,
          ((bandFn i).card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
        intro i hi
        rw [Finset.mem_range] at hi
        interval_cases i
        · have hb : bandFn 0 = B1 := by simp [bandFn]
          rw [hb]; exact hB1c
        · have hb : bandFn 1 = B2 := by simp [bandFn]
          rw [hb]; exact hB2c
        · have hb : bandFn 2 = B3 := by simp [bandFn]
          rw [hb]; exact hB3c
        · have hb : bandFn 3 = B4 := by simp [bandFn]
          rw [hb]; exact hB4c
        · have hb : bandFn 4 = B5 := by simp [bandFn]
          rw [hb]; exact hB5c
        · have hb : bandFn 5 = B6 := by simp [bandFn]
          rw [hb]; exact hB6c
        · have hb : bandFn 6 = B7 := by simp [bandFn]
          rw [hb]; exact hB7c
        · have hb : bandFn 7 = B8 := by simp [bandFn]
          rw [hb]; exact hB8c
      have hsub_bad : badCellSet ⊆ unsafeSet ∪ ((Finset.range 8).biUnion bandFn) := by
        intro jj hjj
        rw [Finset.mem_union]
        simp only [badCellSet, admTri, admCells, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hjj
        obtain ⟨⟨⟨⟨hj1N, hj1adm⟩, ⟨hj2N, hj2adm⟩⟩, ⟨hj3N, hj3adm⟩⟩, hcond⟩ := hjj
        have hall3 : jj ∈ all3 := by
          simp only [all3, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨hj1N, hj2N⟩, hj3N⟩
        have hNne : (N : ℝ) ≠ 0 := hNposR.ne'
        rcases hcond with h | h | h | h | h | h | h | h | hsfail
        · -- j1 = jlo
          right
          rw [Finset.mem_biUnion]
          refine ⟨0, by simp, ?_⟩
          have hb : bandFn 0 = B1 := by simp [bandFn]
          rw [hb]
          simp only [B1, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((1 : ℤ) : ℝ) * ((jlo : ℕ) : ℝ) + ((0 : ℤ) : ℝ) * (jj.1.2 : ℝ) +
              ((0 : ℤ) : ℝ) * (jj.2 : ℝ) - ((jlo : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j1 = jhi
          right
          rw [Finset.mem_biUnion]
          refine ⟨1, by simp, ?_⟩
          have hb : bandFn 1 = B2 := by simp [bandFn]
          rw [hb]
          simp only [B2, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((1 : ℤ) : ℝ) * ((jhi : ℕ) : ℝ) + ((0 : ℤ) : ℝ) * (jj.1.2 : ℝ) +
              ((0 : ℤ) : ℝ) * (jj.2 : ℝ) - ((jhi : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j2 = jlo
          right
          rw [Finset.mem_biUnion]
          refine ⟨2, by simp, ?_⟩
          have hb : bandFn 2 = B3 := by simp [bandFn]
          rw [hb]
          simp only [B3, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((0 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((1 : ℤ) : ℝ) * ((jlo : ℕ) : ℝ) +
              ((0 : ℤ) : ℝ) * (jj.2 : ℝ) - ((jlo : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j2 = jhi
          right
          rw [Finset.mem_biUnion]
          refine ⟨3, by simp, ?_⟩
          have hb : bandFn 3 = B4 := by simp [bandFn]
          rw [hb]
          simp only [B4, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((0 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((1 : ℤ) : ℝ) * ((jhi : ℕ) : ℝ) +
              ((0 : ℤ) : ℝ) * (jj.2 : ℝ) - ((jhi : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j3 = jlo
          right
          rw [Finset.mem_biUnion]
          refine ⟨4, by simp, ?_⟩
          have hb : bandFn 4 = B5 := by simp [bandFn]
          rw [hb]
          simp only [B5, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((0 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((0 : ℤ) : ℝ) * (jj.1.2 : ℝ) +
              ((1 : ℤ) : ℝ) * ((jlo : ℕ) : ℝ) - ((jlo : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j3 = jhi
          right
          rw [Finset.mem_biUnion]
          refine ⟨5, by simp, ?_⟩
          have hb : bandFn 5 = B6 := by simp [bandFn]
          rw [hb]
          simp only [B6, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((0 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((0 : ℤ) : ℝ) * (jj.1.2 : ℝ) +
              ((1 : ℤ) : ℝ) * ((jhi : ℕ) : ℝ) - ((jhi : ℝ) / (N : ℝ)) * (N : ℝ) = 0 := by
            field_simp [hNne] <;> ring
          rw [hcalc]; norm_num
        · -- j3 = j2
          right
          rw [Finset.mem_biUnion]
          refine ⟨6, by simp, ?_⟩
          have hb : bandFn 6 = B7 := by simp [bandFn]
          rw [hb]
          simp only [B7, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((0 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((-1 : ℤ) : ℝ) * (jj.1.2 : ℝ) +
              ((1 : ℤ) : ℝ) * (jj.1.2 : ℝ) - (0 : ℝ) * (N : ℝ) = 0 := by push_cast; ring
          rw [hcalc]; norm_num
        · -- j2 = j1
          right
          rw [Finset.mem_biUnion]
          refine ⟨7, by simp, ?_⟩
          have hb : bandFn 7 = B8 := by simp [bandFn]
          rw [hb]
          simp only [B8, linBand, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          rw [h]
          have hcalc : ((-1 : ℤ) : ℝ) * (jj.1.1 : ℝ) + ((1 : ℤ) : ℝ) * (jj.1.1 : ℝ) +
              ((0 : ℤ) : ℝ) * (jj.2 : ℝ) - (0 : ℝ) * (N : ℝ) = 0 := by push_cast; ring
          rw [hcalc]; norm_num
        · -- not safe3: unsafe
          left
          simp only [unsafeSet, Finset.mem_filter]
          refine ⟨hall3, ?_⟩
          simp only [safe3] at hsfail
          push_neg at hsfail
          obtain ⟨c1b, c2b, c3b, hcbounds, kb, hklist, hnot⟩ := hsfail
          have hle : |(c1b : ℝ) * ((jj.1.1 : ℝ) / (N : ℝ)) +
              (c2b : ℝ) * ((jj.1.2 : ℝ) / (N : ℝ)) +
              (c3b : ℝ) * ((jj.2 : ℝ) / (N : ℝ)) - kb| ≤ 21 / (N : ℝ) := hnot
          have hcin : (((c1b, c2b), c3b) : (ℤ × ℤ) × ℤ) ∈ forms := by
            have hne : ((c1b, c2b), c3b) ≠ ((0, 0), 0) := by
              intro h
              exact hcbounds.2.2.2 (by simpa using congrArg (fun p : (ℤ × ℤ) × ℤ => (p.1.1, p.1.2, p.2)) h)
            refine hfcov ((c1b, c2b), c3b) hcbounds.1 hcbounds.2.1 hcbounds.2.2.1 hne
          refine ⟨((c1b, c2b), c3b), hcin, kb, hklist, ?_⟩
          have hnum_eq : (c1b : ℝ) * (jj.1.1 : ℝ) + (c2b : ℝ) * (jj.1.2 : ℝ) +
              (c3b : ℝ) * (jj.2 : ℝ) - kb * (N : ℝ) =
              ((c1b : ℝ) * ((jj.1.1 : ℝ) / (N : ℝ)) +
                (c2b : ℝ) * ((jj.1.2 : ℝ) / (N : ℝ)) +
                (c3b : ℝ) * ((jj.2 : ℝ) / (N : ℝ)) - kb) * (N : ℝ) := by
            field_simp [hNne] <;> ring
          rw [hnum_eq, abs_mul, abs_of_pos hNposR]
          have hm := mul_le_mul_of_nonneg_right hle hNposR.le
          have he : 21 / (N : ℝ) * (N : ℝ) = 21 := by field_simp
          linarith
      have hcard_union : (badCellSet.card : ℝ) ≤ (unsafeSet.card : ℝ) +
          (((Finset.range 8).biUnion bandFn).card : ℝ) := by
        have h1 := Finset.card_le_card hsub_bad
        have h2 := Finset.card_union_le unsafeSet ((Finset.range 8).biUnion bandFn)
        have hcast : (badCellSet.card : ℝ) ≤
            ((unsafeSet ∪ ((Finset.range 8).biUnion bandFn)).card : ℝ) := by exact_mod_cast h1
        have hcast2 : ((unsafeSet ∪ ((Finset.range 8).biUnion bandFn)).card : ℝ) ≤
            (unsafeSet.card : ℝ) + (((Finset.range 8).biUnion bandFn).card : ℝ) := by
          exact_mod_cast h2
        linarith
      have hcard_bi : (((Finset.range 8).biUnion bandFn).card : ℝ) ≤
          ∑ i ∈ Finset.range 8, ((bandFn i).card : ℝ) := by
        have h := Finset.card_biUnion_le (s := Finset.range 8) (t := bandFn)
        exact_mod_cast h
      have hsum_bi : ∑ i ∈ Finset.range 8, ((bandFn i).card : ℝ) ≤
          8 * (44 * (N : ℝ) ^ 2) := by
        have h := Finset.sum_le_sum hband_card
        calc ∑ i ∈ Finset.range 8, ((bandFn i).card : ℝ) ≤
              ∑ _i ∈ Finset.range 8, (44 * (N : ℝ) ^ 2) := h
          _ = 8 * (44 * (N : ℝ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              norm_num
      linarith
    have hcellmass1_le : ∀ jj ∈ badCellSet,
        (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2, ∑ p3 ∈ cell jj.2, ∑ n4 ∈ R,
          if p1 * p2 * p3 * n4 ∈ rightInterval ε x
          then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) ≤ 648 * δ ^ 3 := by
      intro jj hj
      simp only [badCellSet, Finset.mem_filter] at hj
      obtain ⟨hjjadm, -⟩ := hj
      simp only [admTri, Finset.mem_product] at hjjadm
      obtain ⟨⟨ha1, ha2⟩, ha3⟩ := hjjadm
      have hH1 := hcell_harm jj.1.1 ha1
      have hH2 := hcell_harm jj.1.2 ha2
      have hH3 := hcell_harm jj.2 ha3
      have hp1 : ∀ p ∈ cell jj.1.1, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hp2 : ∀ p ∈ cell jj.1.2, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hp3 : ∀ p ∈ cell jj.2, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hm := tupleMass_cell3_le_z4m8 (ε := ε) (x := x) hx0
        (M := ⌊2 * Y⌋₊) (by simp only [hYdef])
        (S1 := cell jj.1.1) (S2 := cell jj.1.2) (S3 := cell jj.2)
        hp1 hp2 hp3 hH1 hH2 hH3
        (by nlinarith [hδpos]) (by nlinarith [hδpos]) (by nlinarith [hδpos])
      have hring : 3 * (6 * δ) * (6 * δ) * (6 * δ) = 648 * δ ^ 3 := by ring
      have hm' : (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2, ∑ p3 ∈ cell jj.2,
          ∑ n4 ∈ R, if p1 * p2 * p3 * n4 ∈ rightInterval ε x
          then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) ≤
          3 * (6 * δ) * (6 * δ) * (6 * δ) := hm
      rw [hring] at hm'
      exact hm'
    have hcellmass2_le : ∀ jj ∈ admTri,
        (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2, ∑ p3 ∈ cell jj.2, ∑ n4 ∈ R,
          if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
              ∃ q ∈ Qset jj.2, q ∣ n4
          then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) ≤ 7776 * δ ^ 4 := by
      intro jj hj
      simp only [admTri, Finset.mem_product] at hj
      obtain ⟨⟨ha1, ha2⟩, ha3⟩ := hj
      have hH1 := hcell_harm jj.1.1 ha1
      have hH2 := hcell_harm jj.1.2 ha2
      have hH3 := hcell_harm jj.2 ha3
      have hHQ := hQ_harm jj.2 ha3
      have hp1 : ∀ p ∈ cell jj.1.1, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hp2 : ∀ p ∈ cell jj.1.2, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hp3 : ∀ p ∈ cell jj.2, 0 < p := by
        intro p hp; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      have hQpos : ∀ q ∈ Qset jj.2, 0 < q := by
        intro q hq
        simp only [Qset, Finset.mem_Icc] at hq
        have hadmbig := (Finset.mem_filter.mp ha3).2
        have hinv10 : (10 : ℝ) ≤ 1 / δ := by
          rw [le_div_iff₀ hδpos]
          nlinarith [hδ10]
        have hP10 : (10 : ℝ) ≤ Y ^ ((jj.2 : ℝ) / (N : ℝ)) := le_trans hinv10 hadmbig
        have hfloor : 10 ≤ ⌊Y ^ ((jj.2 : ℝ) / (N : ℝ))⌋₊ :=
          Nat.le_floor (by exact_mod_cast hP10)
        have hq1 : ⌊Y ^ ((jj.2 : ℝ) / (N : ℝ))⌋₊ ≤ q := hq.1
        omega
      have hm := tupleMass_psi4_le_z4m8 (ε := ε) (x := x) hx0
        (M := ⌊2 * Y⌋₊) (by simp only [hYdef])
        (S1 := cell jj.1.1) (S2 := cell jj.1.2) (S3 := cell jj.2) (Q := Qset jj.2)
        hp1 hp2 hp3 hQpos hH1 hH2 hH3 hHQ
        (by nlinarith [hδpos]) (by nlinarith [hδpos]) (by nlinarith [hδpos])
        (by nlinarith [hδpos])
      have hring : 3 * (6 * δ) * (6 * δ) * (6 * δ) * (12 * δ) = 7776 * δ ^ 4 := by ring
      have hm' : (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2, ∑ p3 ∈ cell jj.2,
          ∑ n4 ∈ R, if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
              ∃ q ∈ Qset jj.2, q ∣ n4
          then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) ≤
          3 * (6 * δ) * (6 * δ) * (6 * δ) * (12 * δ) := hm
      rw [hring] at hm'
      exact hm'
    let M1 : ℝ := ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
      if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0
    let M2 : ℝ := ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
      if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0
    have hswap4 : ∀ (C : Finset ((ℕ × ℕ) × ℕ))
        (F : ℕ → ℕ → ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ℝ),
        (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R, ∑ jj ∈ C, F p1 p2 p3 n4 jj)
          = ∑ jj ∈ C, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R, F p1 p2 p3 n4 jj := by
      intro C F
      have h1 : ∀ p1 p2 p3, (∑ n4 ∈ R, ∑ jj ∈ C, F p1 p2 p3 n4 jj)
          = ∑ jj ∈ C, ∑ n4 ∈ R, F p1 p2 p3 n4 jj := fun _ _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ p1 p2, (∑ p3 ∈ R, ∑ jj ∈ C, ∑ n4 ∈ R, F p1 p2 p3 n4 jj)
          = ∑ jj ∈ C, ∑ p3 ∈ R, ∑ n4 ∈ R, F p1 p2 p3 n4 jj := fun _ _ => Finset.sum_comm
      simp_rw [h2]
      have h3 : ∀ p1, (∑ p2 ∈ R, ∑ jj ∈ C, ∑ p3 ∈ R, ∑ n4 ∈ R, F p1 p2 p3 n4 jj)
          = ∑ jj ∈ C, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R, F p1 p2 p3 n4 jj := fun _ => Finset.sum_comm
      simp_rw [h3]
      exact Finset.sum_comm
    have hM1_le : M1 ≤ 648 * δ ^ 3 * (badCellSet.card : ℝ) := by
      have hpw : ∀ p1 p2 p3 n4,
          (if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
           then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ ∑ jj ∈ badCellSet,
              (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                  p1 * p2 * p3 * n4 ∈ rightInterval ε x
               then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
        intro p1 p2 p3 n4
        by_cases hc : Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
        · rw [if_pos hc]
          obtain ⟨⟨jj0, hjj0, hm1, hm2, hm3⟩, hR⟩ := hc
          have hnonneg : ∀ jj ∈ badCellSet,
              0 ≤ (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                  p1 * p2 * p3 * n4 ∈ rightInterval ε x
               then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
            intro jj _; split_ifs <;> positivity
          have hsingle := Finset.single_le_sum hnonneg hjj0
          rwa [if_pos ⟨hm1, hm2, hm3, hR⟩] at hsingle
        · rw [if_neg hc]
          exact Finset.sum_nonneg fun jj _ => by split_ifs <;> positivity
      have hsum1 : M1 ≤ ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          ∑ jj ∈ badCellSet,
            (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
          Finset.sum_le_sum fun p3 _ => Finset.sum_le_sum fun n4 _ => hpw p1 p2 p3 n4
      refine le_trans hsum1 ?_
      have hsw := hswap4 badCellSet (fun p1 p2 p3 n4 jj =>
        if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
            p1 * p2 * p3 * n4 ∈ rightInterval ε x
        then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      rw [hsw]
      calc ∑ jj ∈ badCellSet, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ ∑ jj ∈ badCellSet, (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2,
              ∑ p3 ∈ cell jj.2, ∑ n4 ∈ R,
              if p1 * p2 * p3 * n4 ∈ rightInterval ε x
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun jj hj => ?_
            simp only [badCellSet, Finset.mem_filter] at hj
            obtain ⟨hjjadm, -⟩ := hj
            simp only [admTri, admCells, Finset.mem_product, Finset.mem_filter,
              Finset.mem_range] at hjjadm
            obtain ⟨⟨⟨hj1N, -⟩, ⟨hj2N, -⟩⟩, ⟨hj3N, -⟩⟩ := hjjadm
            have hR1 : cell jj.1.1 ⊆ R := hR_sub jj.1.1 hj1N
            have hR2 : cell jj.1.2 ⊆ R := hR_sub jj.1.2 hj2N
            have hR3 : cell jj.2 ⊆ R := hR_sub jj.2 hj3N
            let f1 : ℕ → ℕ → ℕ → ℕ → ℝ := fun p1 p2 p3 n4 =>
              if p1 * p2 * p3 * n4 ∈ rightInterval ε x
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0
            have hext := sum_cell3_extend_real_z4m8 hR1 hR2 hR3 f1
            have hcomb : (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
                if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                    p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
                = ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
                    if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2
                    then f1 p1 p2 p3 n4 else 0 := by
              refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
                Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
              by_cases hmem : p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 <;>
                by_cases hR : p1 * p2 * p3 * n4 ∈ rightInterval ε x <;>
                simp [hmem, hR, f1]
            rw [hext, hcomb]
          _ ≤ ∑ jj ∈ badCellSet, (648 * δ ^ 3) := Finset.sum_le_sum hcellmass1_le
          _ = 648 * δ ^ 3 * (badCellSet.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
    have hM2_le : M2 ≤ 7776 * δ ^ 4 * ((N : ℝ) ^ 3) := by
      have hpw : ∀ p1 p2 p3 n4,
          (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
           then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ ∑ jj ∈ admTri,
              (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                  p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
                  ∃ q ∈ Qset jj.2, q ∣ n4
               then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
        intro p1 p2 p3 n4
        by_cases hc : Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
        · rw [if_pos hc]
          obtain ⟨⟨jj0, hjj0, hm1, hm2, hm3, q0, hqQ, hqdvd⟩, hR⟩ := hc
          have hnonneg : ∀ jj ∈ admTri,
              0 ≤ (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                  p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4
               then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
            intro jj _; split_ifs <;> positivity
          have hsingle := Finset.single_le_sum hnonneg hjj0
          rwa [if_pos ⟨hm1, hm2, hm3, hR, q0, hqQ, hqdvd⟩] at hsingle
        · rw [if_neg hc]
          exact Finset.sum_nonneg fun jj _ => by split_ifs <;> positivity
      have hsum1 : M2 ≤ ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          ∑ jj ∈ admTri,
            (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
          Finset.sum_le_sum fun p3 _ => Finset.sum_le_sum fun n4 _ => hpw p1 p2 p3 n4
      refine le_trans hsum1 ?_
      have hsw := hswap4 admTri (fun p1 p2 p3 n4 jj =>
        if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
            p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4
        then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      rw [hsw]
      calc ∑ jj ∈ admTri, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            (if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ ∑ jj ∈ admTri, (∑ p1 ∈ cell jj.1.1, ∑ p2 ∈ cell jj.1.2,
              ∑ p3 ∈ cell jj.2, ∑ n4 ∈ R,
              if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun jj hj => ?_
            simp only [admTri, admCells, Finset.mem_product, Finset.mem_filter,
              Finset.mem_range] at hj
            obtain ⟨⟨⟨hj1N, -⟩, ⟨hj2N, -⟩⟩, ⟨hj3N, -⟩⟩ := hj
            have hR1 : cell jj.1.1 ⊆ R := hR_sub jj.1.1 hj1N
            have hR2 : cell jj.1.2 ⊆ R := hR_sub jj.1.2 hj2N
            have hR3 : cell jj.2 ⊆ R := hR_sub jj.2 hj3N
            let f2 : ℕ → ℕ → ℕ → ℕ → ℝ := fun p1 p2 p3 n4 =>
              if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
                  ∃ q ∈ Qset jj.2, q ∣ n4
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0
            have hext := sum_cell3_extend_real_z4m8 hR1 hR2 hR3 f2
            have hcomb : (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
                if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 ∧
                    (p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4)
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
                = ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
                    if p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2
                    then f2 p1 p2 p3 n4 else 0 := by
              refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
                Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
              by_cases hmem : p1 ∈ cell jj.1.1 ∧ p2 ∈ cell jj.1.2 ∧ p3 ∈ cell jj.2 <;>
                by_cases hR : p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Qset jj.2, q ∣ n4 <;>
                simp [hmem, hR, f2]
            rw [hext, hcomb]
          _ ≤ ∑ jj ∈ admTri, (7776 * δ ^ 4) := Finset.sum_le_sum hcellmass2_le
          _ = 7776 * δ ^ 4 * (admTri.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
          _ ≤ 7776 * δ ^ 4 * ((N : ℝ) ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hc : ((admCells.card : ℕ) : ℝ) ≤ (N : ℝ) := by
                have h1 := Finset.card_filter_le (Finset.range N)
                  (fun j => (1 / δ : ℝ) ≤ Y ^ ((j : ℝ) / (N : ℝ)))
                rw [Finset.card_range] at h1
                exact_mod_cast h1
              have hcard : (admTri.card : ℝ) = ((admCells.card : ℕ) : ℝ) *
                  ((admCells.card : ℕ) : ℝ) * ((admCells.card : ℕ) : ℝ) := by
                simp only [admTri, Finset.card_product]
                push_cast
                ring
              rw [hcard]
              have hc0 : (0 : ℝ) ≤ ((admCells.card : ℕ) : ℝ) := Nat.cast_nonneg _
              have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
              have h2 : ((admCells.card : ℕ) : ℝ) * ((admCells.card : ℕ) : ℝ) ≤
                  (N : ℝ) * (N : ℝ) := mul_le_mul hc hc hc0 hN0
              have h3 : ((admCells.card : ℕ) : ℝ) * ((admCells.card : ℕ) : ℝ) *
                  ((admCells.card : ℕ) : ℝ) ≤ ((N : ℝ) * (N : ℝ)) * (N : ℝ) :=
                mul_le_mul h2 hc hc0 (by positivity)
              calc ((admCells.card : ℕ) : ℝ) * ((admCells.card : ℕ) : ℝ) *
                    ((admCells.card : ℕ) : ℝ) ≤ ((N : ℝ) * (N : ℝ)) * (N : ℝ) := h3
                _ = (N : ℝ) ^ 3 := by ring
    let Sbad : Finset ℕ := (Finset.range (⌊3 * Y⌋₊ + 1)).filter (fun n => a n ≠ 0)
    let Slow : Finset ℕ := Sbad.filter (fun n => (n : ℝ) ≤ Y)
    let R1 : Finset ℕ := Sbad.filter (fun n => ¬ ((n : ℝ) ≤ Y))
    let Smid : Finset ℕ := R1.filter (fun n => (n : ℝ) ≤ 2 * Y)
    let Shigh : Finset ℕ := R1.filter (fun n => ¬ ((n : ℝ) ≤ 2 * Y))
    have hPbig : (1 / δ : ℝ) ≤ Y := by
      have hc1q := upperC1_le_quarter_z4m8 hε hε8
      have hYc1le : Y ^ upperC1 ε ≤ Y := by
        calc Y ^ upperC1 ε ≤ Y ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hYgt.le (by linarith)
          _ = Y := Real.rpow_one Y
      linarith [hPminQuarter, hYc1le]
    have hSlow_le : (∑ n ∈ Slow, (1 : ℝ) / (n : ℝ)) ≤ 12 * δ := by
      refine strip_low_harm_le_z4m8 hYpos hδpos hρgt hρ3le hδ10 hPbig Slow ?_
      intro n hn
      simp only [Slow, Finset.mem_filter] at hn
      obtain ⟨hnS, hnle⟩ := hn
      have hnS' := (Finset.mem_filter.mp hnS).2
      exact ⟨(hsupport n hnS').1, hnle⟩
    have hShigh_le : (∑ n ∈ Shigh, (1 : ℝ) / (n : ℝ)) ≤ 11 * δ := by
      refine strip_high_harm_le_z4m8 (by linarith : (1 : ℝ) ≤ Y) hδpos hρgt hρ3le hPbig Shigh ?_
      intro n hn
      simp only [Shigh, R1, Finset.mem_filter] at hn
      obtain ⟨⟨hnS, hnnotle⟩, hnnot2⟩ := hn
      have hnS' := (Finset.mem_filter.mp hnS).2
      have hsup := hsupport n hnS'
      have hgt : 2 * Y < (n : ℝ) := by
        have : ¬ ((n : ℝ) ≤ 2 * Y) := hnnot2
        linarith
      exact ⟨hgt, hsup.2⟩
    have hSmid_R : ∀ n ∈ Smid, n ∈ rightInterval ε x := by
      intro n hn
      simp only [Smid, R1, Finset.mem_filter] at hn
      obtain ⟨⟨hnS, hnnotle⟩, hnle2⟩ := hn
      have hYlt : Y < (n : ℝ) := by
        have : ¬ ((n : ℝ) ≤ Y) := hnnotle
        linarith
      rw [show rightInterval ε x =
        Finset.Ioc ⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ ⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ from rfl]
      rw [← hYdef]
      rw [Finset.mem_Ioc]
      constructor
      · have hfloor : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYpos.le
        have : (⌊Y⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor hYlt
        exact_mod_cast this
      · exact Nat.le_floor hnle2
    have hSmid_pt : ∀ n ∈ Smid, (1 : ℝ) / (n : ℝ) ≤
        ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
          if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧
              p1 * p2 * p3 * n4 = n
          then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0 := by
      intro n hn
      simp only [Smid, R1, Finset.mem_filter] at hn
      obtain ⟨⟨hnS, hnnotle⟩, hnle2⟩ := hn
      have han : a n ≠ 0 := (Finset.mem_filter.mp hnS).2
      have hnSmid : n ∈ Smid := by
        simp only [Smid, R1, Finset.mem_filter]
        exact ⟨⟨hnS, hnnotle⟩, hnle2⟩
      have hnR : n ∈ rightInterval ε x := hSmid_R n hnSmid
      obtain ⟨p1, p2, p3, n4, hp1, hp2, hp3, hn4, hprod, hc⟩ := ha_witness n han
      have hcls := hclass p1 p2 p3 n4 (by rw [hprod]; exact hnR) hc
      let T : ℕ → ℕ → ℕ → ℕ → ℝ := fun a1 b c d =>
        if (Type1 a1 b c d ∨ Type2 a1 b c d) ∧ a1 * b * c * d = n
        then (1 : ℝ) / (((a1 * b * c * d : ℕ)) : ℝ) else 0
      change (1 : ℝ) / (n : ℝ) ≤ ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R, T p1 p2 p3 n4
      have hnonneg : ∀ x y z w : ℕ, 0 ≤ T x y z w := by
        intro x y z w
        simp only [T]
        split_ifs
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · norm_num
      have hterm : T p1 p2 p3 n4 = 1 / (n : ℝ) := by
        simp only [T]
        rw [if_pos ⟨hcls, hprod⟩]
        rw [hprod]
      have s1 : T p1 p2 p3 n4 ≤ ∑ x ∈ R, T p1 p2 p3 x :=
        Finset.single_le_sum (f := T p1 p2 p3) (fun x _ => hnonneg p1 p2 p3 x) hn4
      have s2 : (∑ x ∈ R, T p1 p2 p3 x) ≤ ∑ y ∈ R, ∑ x ∈ R, T p1 p2 y x :=
        Finset.single_le_sum (f := fun y => ∑ x ∈ R, T p1 p2 y x)
          (fun y _ => Finset.sum_nonneg fun x _ => hnonneg p1 p2 y x) hp3
      have s3 : (∑ y ∈ R, ∑ x ∈ R, T p1 p2 y x) ≤
          ∑ z ∈ R, ∑ y ∈ R, ∑ x ∈ R, T p1 z y x :=
        Finset.single_le_sum (f := fun z => ∑ y ∈ R, ∑ x ∈ R, T p1 z y x)
          (fun z _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hnonneg p1 z y x) hp2
      have s4 : (∑ z ∈ R, ∑ y ∈ R, ∑ x ∈ R, T p1 z y x) ≤
          ∑ w ∈ R, ∑ z ∈ R, ∑ y ∈ R, ∑ x ∈ R, T w z y x :=
        Finset.single_le_sum (f := fun w => ∑ z ∈ R, ∑ y ∈ R, ∑ x ∈ R, T w z y x)
          (fun w _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y _ =>
            Finset.sum_nonneg fun x _ => hnonneg w z y x) hp1
      calc 1 / (n : ℝ) = T p1 p2 p3 n4 := hterm.symm
        _ ≤ ∑ w ∈ R, ∑ z ∈ R, ∑ y ∈ R, ∑ x ∈ R, T w z y x :=
            le_trans s1 (le_trans s2 (le_trans s3 s4))
    have hswapS : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ n ∈ Smid, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R, F n p1 p2 p3 n4)
          = ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
              ∑ n ∈ Smid, F n p1 p2 p3 n4 := by
      intro F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p3 _ => ?_
      rw [Finset.sum_comm]
    have hSmid_le : (∑ n ∈ Smid, (1 : ℝ) / (n : ℝ)) ≤ M1 + M2 := by
      have hsum0 : (∑ n ∈ Smid, (1 : ℝ) / (n : ℝ)) ≤
          ∑ n ∈ Smid, ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
            then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0 :=
        Finset.sum_le_sum hSmid_pt
      refine le_trans hsum0 ?_
      have hsw := hswapS (fun n p1 p2 p3 n4 =>
        if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
        then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      rw [hsw]
      have hpt : ∀ p1 p2 p3 n4,
          (∑ n ∈ Smid,
            if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
            then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ (if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) +
            (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
             then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
        intro p1 p2 p3 n4
        have hterm_nonneg : 0 ≤ (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) :=
          div_nonneg zero_le_one (Nat.cast_nonneg _)
        by_cases hTy : Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4
        · by_cases hR : p1 * p2 * p3 * n4 ∈ rightInterval ε x
          · have hinner : (∑ n ∈ Smid,
                if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
                ≤ (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) := by
              have hrew : ∀ n ∈ Smid,
                  (if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧
                      p1 * p2 * p3 * n4 = n
                   then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) =
                  (if p1 * p2 * p3 * n4 = n
                   then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
                intro n hn
                by_cases hpn : p1 * p2 * p3 * n4 = n <;> simp [hTy, hpn]
              rw [Finset.sum_congr rfl hrew]
              by_cases hmem : p1 * p2 * p3 * n4 ∈ Smid
              · rw [Finset.sum_eq_single (p1 * p2 * p3 * n4)]
                · rw [if_pos rfl]
                · intro n hn hne
                  rw [if_neg (by intro h; exact hne h.symm)]
                · intro hnot; exact absurd hmem hnot
              · rw [Finset.sum_eq_zero]
                · exact hterm_nonneg
                · intro n hn
                  rw [if_neg]
                  intro h; exact hmem (h ▸ hn)
            have hrhs : (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) ≤
                (if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                 then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) +
                (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                 then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
              rcases hTy with h1 | h2
              · rw [if_pos ⟨h1, hR⟩]
                have hnn2 : 0 ≤ (if Type2 p1 p2 p3 n4 ∧
                    p1 * p2 * p3 * n4 ∈ rightInterval ε x
                    then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
                  split_ifs
                  · exact hterm_nonneg
                  · norm_num
                linarith
              · have hpos2 : (if Type2 p1 p2 p3 n4 ∧
                    p1 * p2 * p3 * n4 ∈ rightInterval ε x
                    then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) =
                    (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) :=
                  if_pos ⟨h2, hR⟩
                rw [hpos2]
                have hnn1 : 0 ≤ (if Type1 p1 p2 p3 n4 ∧
                    p1 * p2 * p3 * n4 ∈ rightInterval ε x
                    then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) := by
                  split_ifs
                  · exact hterm_nonneg
                  · norm_num
                linarith
            linarith
          · have hzero : (∑ n ∈ Smid,
                if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧
                    p1 * p2 * p3 * n4 = n
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro n hn
              have hnR := hSmid_R n hn
              have hne : ¬ (p1 * p2 * p3 * n4 = n) := by
                intro h; apply hR; rw [h]; exact hnR
              rw [if_neg]
              intro h; exact hne h.2
            have hz1 : (if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 :=
              if_neg (fun h => hR h.2)
            have hz2 : (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 :=
              if_neg (fun h => hR h.2)
            rw [hzero, hz1, hz2]
            norm_num
        · have hzero : (∑ n ∈ Smid,
              if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro n hn
            rw [if_neg]
            intro h; exact hTy h.1
          have hz1 : (if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 :=
            if_neg (fun h => hTy (Or.inl h.1))
          have hz2 : (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) = 0 :=
            if_neg (fun h => hTy (Or.inr h.1))
          rw [hzero, hz1, hz2]
          norm_num
      have hsumRHS : (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
            ∑ n ∈ Smid,
              if (Type1 p1 p2 p3 n4 ∨ Type2 p1 p2 p3 n4) ∧ p1 * p2 * p3 * n4 = n
              then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
          ≤ ∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
              ((if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) +
               (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
          Finset.sum_le_sum fun p3 _ => Finset.sum_le_sum fun n4 _ => hpt p1 p2 p3 n4
      refine le_trans hsumRHS ?_
      have hM1M2 : (∑ p1 ∈ R, ∑ p2 ∈ R, ∑ p3 ∈ R, ∑ n4 ∈ R,
              ((if Type1 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0) +
               (if Type2 p1 p2 p3 n4 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x
                then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0))) = M1 + M2 := by
        simp only [M1, M2]
        simp_rw [Finset.sum_add_distrib]
      rw [hM1M2]
    have hpart : (∑ n ∈ Sbad, (1 : ℝ) / (n : ℝ)) =
        (∑ n ∈ Slow, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ Smid, (1 : ℝ) / (n : ℝ)) +
          (∑ n ∈ Shigh, (1 : ℝ) / (n : ℝ)) := by
      have h1 : (∑ n ∈ Sbad.filter (fun n : ℕ => (n : ℝ) ≤ Y), (1 : ℝ) / (n : ℝ)) +
          (∑ n ∈ Sbad.filter (fun n : ℕ => ¬ ((n : ℝ) ≤ Y)), (1 : ℝ) / (n : ℝ)) =
          ∑ n ∈ Sbad, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_filter_add_sum_filter_not Sbad (fun n : ℕ => (n : ℝ) ≤ Y)
          (fun n : ℕ => (1 : ℝ) / (n : ℝ))
      have h2 : (∑ n ∈ R1.filter (fun n : ℕ => (n : ℝ) ≤ 2 * Y), (1 : ℝ) / (n : ℝ)) +
          (∑ n ∈ R1.filter (fun n : ℕ => ¬ ((n : ℝ) ≤ 2 * Y)), (1 : ℝ) / (n : ℝ)) =
          ∑ n ∈ R1, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_filter_add_sum_filter_not R1 (fun n : ℕ => (n : ℝ) ≤ 2 * Y)
          (fun n : ℕ => (1 : ℝ) / (n : ℝ))
      rw [← h1, ← h2]
      simp only [Slow, R1, Smid, Shigh]
      ring
    have hN_bound2 : (N : ℝ) ^ 2 ≤ 4 * (Real.log x) ^ 2 / δ ^ 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ 2 * Real.log x / δ := by positivity
      have h2 : (N : ℝ) * (N : ℝ) ≤ (2 * Real.log x / δ) * (2 * Real.log x / δ) :=
        mul_le_mul hNupper hNupper hN0 hQ0
      have heq : (2 * Real.log x / δ) * (2 * Real.log x / δ) =
          4 * (Real.log x) ^ 2 / δ ^ 2 := by
        field_simp [hδpos.ne']; ring
      calc (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := by ring
        _ ≤ 4 * (Real.log x) ^ 2 / δ ^ 2 := le_trans h2 (le_of_eq heq)
    have hN_bound3 : (N : ℝ) ^ 3 ≤ 8 * (Real.log x) ^ 3 / δ ^ 3 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ 2 * Real.log x / δ := by positivity
      have h2 : (N : ℝ) * (N : ℝ) ≤ (2 * Real.log x / δ) * (2 * Real.log x / δ) :=
        mul_le_mul hNupper hNupper hN0 hQ0
      have h3 : (N : ℝ) * (N : ℝ) * (N : ℝ) ≤
          ((2 * Real.log x / δ) * (2 * Real.log x / δ)) * (2 * Real.log x / δ) :=
        mul_le_mul h2 hNupper hN0 (by positivity)
      have heq : ((2 * Real.log x / δ) * (2 * Real.log x / δ)) * (2 * Real.log x / δ) =
          8 * (Real.log x) ^ 3 / δ ^ 3 := by
        field_simp [hδpos.ne']; ring
      calc (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) * (N : ℝ) := by ring
        _ ≤ 8 * (Real.log x) ^ 3 / δ ^ 3 := le_trans h3 (le_of_eq heq)
    have hL3ge1 : (1 : ℝ) ≤ (Real.log x) ^ 3 := by
      have h1 : (1 : ℝ) ≤ Real.log x := by linarith [hL1000]
      exact one_le_pow₀ h1
    have hM1_bound : M1 ≤ 6 * 10 ^ 9 * δ * (Real.log x) ^ 3 := by
      have h1 : M1 ≤ 648 * δ ^ 3 * (2000000 * (N : ℝ) ^ 2) :=
        le_trans hM1_le (mul_le_mul_of_nonneg_left hbadcard (by nlinarith [hδpos]))
      have h2 : 648 * δ ^ 3 * (2000000 * (N : ℝ) ^ 2) ≤
          648 * δ ^ 3 * (2000000 * (4 * (Real.log x) ^ 2 / δ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [hδpos])
        exact mul_le_mul_of_nonneg_left hN_bound2 (by norm_num)
      have heq : 648 * δ ^ 3 * (2000000 * (4 * (Real.log x) ^ 2 / δ ^ 2)) =
          (648 * 2000000 * 4 : ℝ) * δ * (Real.log x) ^ 2 := by
        field_simp [hδpos.ne']
      have hL1 : (1 : ℝ) ≤ Real.log x := by linarith [hL1000]
      have hLpow : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 :=
        pow_le_pow_right₀ hL1 (by norm_num)
      calc M1 ≤ 648 * δ ^ 3 * (2000000 * (N : ℝ) ^ 2) := h1
        _ ≤ (648 * 2000000 * 4 : ℝ) * δ * (Real.log x) ^ 2 := by
            rw [← heq]; exact h2
        _ ≤ (648 * 2000000 * 4 : ℝ) * δ * (Real.log x) ^ 3 := by
            apply mul_le_mul_of_nonneg_left hLpow
            nlinarith [hδpos]
        _ ≤ 6 * 10 ^ 9 * δ * (Real.log x) ^ 3 := by
            have hc : (648 * 2000000 * 4 : ℝ) ≤ 6 * 10 ^ 9 := by norm_num
            have hd : (648 * 2000000 * 4 : ℝ) * δ ≤ 6 * 10 ^ 9 * δ :=
              mul_le_mul_of_nonneg_right hc hδpos.le
            have hl : (0 : ℝ) ≤ (Real.log x) ^ 3 := by positivity
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hd hl
    have hM2_bound : M2 ≤ 6 * 10 ^ 9 * δ * (Real.log x) ^ 3 := by
      calc M2 ≤ 7776 * δ ^ 4 * ((N : ℝ) ^ 3) := hM2_le
        _ ≤ 7776 * δ ^ 4 * (8 * (Real.log x) ^ 3 / δ ^ 3) :=
            mul_le_mul_of_nonneg_left hN_bound3 (by nlinarith [hδpos])
        _ = (62208 : ℝ) * δ * (Real.log x) ^ 3 := by
            field_simp [hδpos.ne']; ring
        _ ≤ 6 * 10 ^ 9 * δ * (Real.log x) ^ 3 := by
            have hc : (62208 : ℝ) ≤ 6 * 10 ^ 9 := by norm_num
            have hd : (62208 : ℝ) * δ ≤ 6 * 10 ^ 9 * δ :=
              mul_le_mul_of_nonneg_right hc hδpos.le
            have hl : (0 : ℝ) ≤ (Real.log x) ^ 3 := by positivity
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hd hl
    have hSbad_mass : (∑ n ∈ Sbad, (1 : ℝ) / (n : ℝ)) ≤
        2 * 10 ^ 10 * δ * (Real.log x) ^ 3 := by
      rw [hpart]
      have h12 : (∑ n ∈ Slow, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ Smid, (1 : ℝ) / (n : ℝ)) ≤
          12 * δ + (6 * 10 ^ 9 * δ * (Real.log x) ^ 3 + 6 * 10 ^ 9 * δ * (Real.log x) ^ 3) := by
        have := hSmid_le
        linarith [hSlow_le, hSmid_le, hM1_bound, hM2_bound]
      have htot : (∑ n ∈ Slow, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ Smid, (1 : ℝ) / (n : ℝ)) +
          (∑ n ∈ Shigh, (1 : ℝ) / (n : ℝ)) ≤
          12 * δ + (6 * 10 ^ 9 * δ * (Real.log x) ^ 3 + 6 * 10 ^ 9 * δ * (Real.log x) ^ 3) +
            11 * δ := by
        linarith [h12, hShigh_le]
      have hδnn : (0 : ℝ) ≤ δ := hδpos.le
      have hL3nn : (0 : ℝ) ≤ (Real.log x) ^ 3 := by positivity
      have hδle : δ ≤ δ * (Real.log x) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (Real.log x) ^ 3 := hL3ge1
        have h := mul_le_mul_of_nonneg_left h1 hδpos.le
        simpa using h
      linarith [htot, hδle, hL3ge1, hδnn]
    have hW3_eq : (∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => (1 / 2 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 3 * Y),
          ‖a n‖ ^ 2 / (n : ℝ)) = ∑ n ∈ Sbad, ‖a n‖ ^ 2 / (n : ℝ) := by
      have hρ3lt15 : ρ ^ 3 < 3 / 2 := by
        have hp : ρ ^ (3 : ℕ) ≤ (103 / 100) ^ (3 : ℕ) :=
          pow_le_pow_left₀ hρpos.le hρle103 3
        norm_num at hp ⊢
        linarith
      have hsub : Sbad ⊆ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => (1 / 2 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 3 * Y) := by
        intro n hn
        simp only [Sbad, Finset.mem_filter] at hn
        obtain ⟨hnrange, han⟩ := hn
        have hsup := hsupport n han
        have hlo : (1 / 2 : ℝ) * Y < (n : ℝ) := by
          have h1 : (1 / 2 : ℝ) * Y < Y / ρ ^ 3 := by
            rw [lt_div_iff₀ (pow_pos hρpos 3)]
            have h2 : (1 / 2 : ℝ) * Y * ρ ^ 3 < (1 / 2 : ℝ) * Y * 2 :=
              mul_lt_mul_of_pos_left hρcube (by positivity)
            have h3 : (1 / 2 : ℝ) * Y * 2 = Y := by ring
            linarith
          linarith [hsup.1]
        have hhi : (n : ℝ) < 3 * Y := by
          have hlt1 : 2 * ρ ^ 3 < 2 * (3 / 2) :=
            mul_lt_mul_of_pos_left hρ3lt15 (by norm_num)
          have hmul : 2 * ρ ^ 3 * Y < 2 * (3 / 2) * Y :=
            mul_lt_mul_of_pos_right hlt1 hYpos
          have heq : 2 * (3 / 2) * Y = 3 * Y := by ring
          linarith [hsup.2]
        exact Finset.mem_filter.mpr ⟨hnrange, hlo, hhi⟩
      refine (Finset.sum_subset hsub ?_).symm
      intro x hxW hxS
      have hxrange : x ∈ Finset.range (⌊3 * Y⌋₊ + 1) := (Finset.mem_filter.mp hxW).1
      have hax : a x = 0 := by
        by_contra hne
        exact hxS (Finset.mem_filter.mpr ⟨hxrange, hne⟩)
      simp [hax]
    have hW3_energy : (∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => (1 / 2 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 3 * Y),
          ‖a n‖ ^ 2 / (n : ℝ)) ≤ (10 : ℝ) ^ 20 * δ * (Real.log x) ^ 3 := by
      rw [hW3_eq]
      calc ∑ n ∈ Sbad, ‖a n‖ ^ 2 / (n : ℝ) ≤
            ∑ n ∈ Sbad, (1458 : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have han := (Finset.mem_filter.mp hn).2
            have hsup := hsupport n han
            have hYdivpos : 0 < Y / ρ ^ 3 := by positivity
            have hnpos : 0 < (n : ℝ) := lt_trans hYdivpos hsup.1
            have hb := ha_span n
            have hsq : ‖a n‖ ^ 2 ≤ (1458 : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (norm_nonneg (a n)) hb 2
              simpa using h1
            calc ‖a n‖ ^ 2 / (n : ℝ) ≤ (1458 : ℝ) ^ 2 / (n : ℝ) :=
                  div_le_div_of_nonneg_right hsq hnpos.le
              _ = (1458 : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ)) := by ring
        _ = (1458 : ℝ) ^ 2 * (∑ n ∈ Sbad, (1 : ℝ) / (n : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (1458 : ℝ) ^ 2 * (2 * 10 ^ 10 * δ * (Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_left hSbad_mass (by norm_num)
        _ ≤ (10 : ℝ) ^ 20 * δ * (Real.log x) ^ 3 := by
            have hnn : 0 ≤ δ * (Real.log x) ^ 3 := by positivity
            have hcoef : (1458 : ℝ) ^ 2 * (2 * 10 ^ 10) ≤ (10 : ℝ) ^ 20 := by norm_num
            have := mul_le_mul_of_nonneg_right hcoef hnn
            simpa only [mul_assoc] using this
    have hCHbound : ∀ x' T F : ℝ, ∀ q' : ℕ,
        2 ≤ x' → 1 ≤ q' → (q' : ℝ) ≤ x' → 2 ≤ T → T ≤ x' → 1 ≤ F → F ≤ x' →
        ∀ S' : Finset ℝ, (∀ t ∈ S', |t| ≤ T) →
          (∀ t ∈ S', ∀ t' ∈ S', t ≠ t' → 1 ≤ |t - t'|) →
        ∀ a' : ℕ → ℂ,
          ∑ t ∈ S', ‖Thm4.dirPoly a' (1 / 2) 3 F (1 : DirichletCharacter ℂ q')
              (Thm4.half t)‖ ^ 2 ≤
            CH * Real.log x' * ((q' : ℝ) * T + F) *
              ∑ n ∈ (Finset.range (⌊3 * F⌋₊ + 1)).filter
                  (fun n : ℕ => (1 / 2) * F < n ∧ (n : ℝ) < 3 * F), ‖a' n‖ ^ 2 / n :=
      hCH
    have hsieveQ_pos : 1 ≤ sieveQ ε x := by
      have harg : ((x ^ ((11 : ℝ) / 20 + ε)) ^
            ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 =
          Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) / 2 := by
        have hbase : (x ^ ((11 : ℝ) / 20 + ε)) = Y := hYdef.symm
        have hrhs : Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) =
            (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) := by
          have he : (2 * (1 / 16 - 1 / 10 ^ 5)) / 2 =
              ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2 : ℝ) := by ring
          rw [he, Real.rpow_mul hYpos.le]
        simp only [hbase, hrhs]
      have hYpow2 : (2 : ℝ) ≤ Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) := by
        have hlog2 : Real.log 2 ≤ Real.log Y * ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2) := by
          have hc : (1 / 16 - 1 / 10 ^ 5 : ℝ) ≥ 1 / 32 := by norm_num
          have hL2 : Real.log 2 ≤ 1 := by
            have := Real.log_two_lt_d9
            linarith
          have hmul : Real.log Y * ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2) =
              Real.log Y * (1 / 16 - 1 / 10 ^ 5) := by ring
          rw [hmul]
          have hprod : (500 : ℝ) * (1 / 32 : ℝ) ≤ Real.log Y * (1 / 16 - 1 / 10 ^ 5) :=
            mul_le_mul hlogYge500 hc (by norm_num) (by linarith)
          linarith
        rw [Real.rpow_def_of_pos hYpos]
        calc (2 : ℝ) = Real.exp (Real.log 2) :=
              (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
          _ ≤ Real.exp (Real.log Y * ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2)) :=
              Real.exp_le_exp.mpr hlog2
      have hQ1 : 1 ≤ sieveQ ε x := by
        unfold sieveQ
        apply Nat.le_floor
        rw [harg]
        linarith
      exact hQ1
    have hsieveQ_Y : 2 * (sieveQ ε x : ℝ) ≤ Y := by
      have h := two_mul_sieveQ_le_Y_z4m8 hx0 (by linarith [hYgt])
      have hcast : ((2 * sieveQ ε x : ℕ) : ℝ) = 2 * (sieveQ ε x : ℝ) := by push_cast; ring
      rw [← hcast]; exact_mod_cast h
    have hqx : (q : ℝ) ≤ x := by
      have hqQ' : q ≤ sieveQ ε x := hqQ
      have h1 : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ'
      have h2 : 2 * (sieveQ ε x : ℝ) ≤ Y := hsieveQ_Y
      have h3 : Y ≤ x := hYle
      linarith
    have hlen' : bR - aR ≤ Y / ((q : ℝ) * (sieveQ ε x : ℝ)) := by
      simpa only [hYdef] using hlen
    have hqT : (q : ℝ) * max 2 ((bR - aR) / 2) ≤ Y := by
      have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hQ1R : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hsieveQ_pos
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqQpos : (0 : ℝ) < (q : ℝ) * (sieveQ ε x : ℝ) := by positivity
      have hlen2 : (bR - aR) / 2 ≤ Y / (2 * ((q : ℝ) * (sieveQ ε x : ℝ))) := by
        have h1 : (bR - aR) / 2 ≤ Y / ((q : ℝ) * (sieveQ ε x : ℝ)) / 2 := by
          linarith [hlen']
        calc (bR - aR) / 2 ≤ Y / ((q : ℝ) * (sieveQ ε x : ℝ)) / 2 := h1
          _ = Y / (2 * ((q : ℝ) * (sieveQ ε x : ℝ))) := by field_simp [hqQpos.ne'] <;> ring
      have hmul := mul_le_mul_of_nonneg_left hlen2 hqR
      have heq : (q : ℝ) * (Y / (2 * ((q : ℝ) * (sieveQ ε x : ℝ)))) =
          Y / (2 * (sieveQ ε x : ℝ)) := by
        have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by linarith [hQ1R]
        field_simp [hqpos.ne', hQpos.ne'] <;> ring
      have hhalf : Y / (2 * (sieveQ ε x : ℝ)) ≤ Y := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (sieveQ ε x : ℝ))]
        exact le_mul_of_one_le_right hYpos.le (by linarith [hQ1R])
      have hb1 : (q : ℝ) * ((bR - aR) / 2) ≤ Y := by
        rw [← heq] at hhalf
        linarith [hmul, hhalf]
      have hq2 : (q : ℝ) * 2 ≤ Y := by
        have hqR' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
        have hmul2 := mul_le_mul_of_nonneg_right hqR' (by norm_num : (0 : ℝ) ≤ 2)
        linarith [hsieveQ_Y, hmul2]
      rcases le_total (2 : ℝ) ((bR - aR) / 2) with hcmp | hcmp
      · rw [max_eq_right hcmp]
        exact hb1
      · rw [max_eq_left hcmp]
        linarith [hq2]
    have hSat : ∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| ∧ |t| ≤ Y := by
      intro t ht
      have htS := hS t ht
      rcases hrange with ⟨haT, hbY⟩ | ⟨hanY, hbT⟩
      · have htpos_lo : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t := by linarith [htS.1, haT]
        have htpos : 0 ≤ t := le_trans (Real.exp_pos _).le htpos_lo
        constructor
        · rwa [abs_of_nonneg htpos]
        · have h1 : t ≤ Y := le_trans htS.2 hbY
          rwa [abs_of_nonneg htpos]
      · have htneg_hi : t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := le_trans htS.2 hbT
        have htneg : t ≤ 0 := by
          have hpos : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
          linarith
        constructor
        · have : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ -t := by linarith
          rwa [abs_of_nonpos htneg]
        · have : -t ≤ Y := by linarith [htS.1, hanY]
          rwa [abs_of_nonpos htneg]
    have hE_le : (∑ t ∈ S, ‖Efun t‖ ^ 2) ≤ C0 * Y * (Real.log x) ^ (-A) := by
      let Mval : ℝ := (10 : ℝ) ^ 20 * δ * (Real.log x) ^ 3
      have hMval0 : 0 ≤ Mval := by
        simp only [Mval]
        positivity
      have hF1 : (1 : ℝ) ≤ Y := by linarith [hYgt]
      have hx2 : 2 ≤ x := by linarith [hx3]
      have hbound := h1_shift_bound_half3_z4m8 (CH := CH) (hCH := hCHbound) (ε := ε) hε8
        (x := x) (a := aR) (b := bR) (F := Y) (M := Mval) (q := q) (S := S)
        hx2 hq hqx hF1 hYle hS hab hsp hlen' hsieveQ_pos a hMval0
        (by simpa only [Mval] using hW3_energy)
      have hTbound : (q : ℝ) * max 2 ((bR - aR) / 2) + Y ≤ 2 * Y := by
        linarith [hqT]
      have hstep1 : (∑ t ∈ S, ‖Efun t‖ ^ 2) ≤
          max CH 0 * Real.log x * ((q : ℝ) * max 2 ((bR - aR) / 2) + Y) * Mval := by
        simpa only [Efun] using hbound
      have hLpos2 : 0 < Real.log x := hLpos
      have hmaxnonneg : 0 ≤ max CH 0 := le_max_right _ _
      have hfacnonneg : 0 ≤ max CH 0 * Real.log x * Mval := by
        have h1 : 0 ≤ max CH 0 * Real.log x := mul_nonneg hmaxnonneg hLpos2.le
        exact mul_nonneg h1 hMval0
      have hstep2 : max CH 0 * Real.log x * ((q : ℝ) * max 2 ((bR - aR) / 2) + Y) * Mval ≤
          max CH 0 * Real.log x * (2 * Y) * Mval := by
        have h1 : max CH 0 * Real.log x ≥ 0 := mul_nonneg hmaxnonneg hLpos2.le
        have hmul := mul_le_mul_of_nonneg_right hTbound h1
        have hmul2 := mul_le_mul_of_nonneg_right hmul hMval0
        linarith [hmul, hmul2]
      have hδL : δ * (Real.log x) ^ 4 = (Real.log x) ^ (-(A + 16)) := by
        rw [hδdef, ← Real.rpow_natCast (Real.log x) 4, ← Real.rpow_add hLpos]
        congr 1
        ring
      have hpowle : (Real.log x) ^ (-(A + 16)) ≤ (Real.log x) ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hL1000] : (1 : ℝ) ≤ Real.log x)
          (by linarith)
      have hstep3 : max CH 0 * Real.log x * (2 * Y) * Mval ≤
          C0 * Y * (Real.log x) ^ (-A) := by
        have heq : max CH 0 * Real.log x * (2 * Y) * Mval =
            (2 * max CH 0 * (10 : ℝ) ^ 20) * Y * (δ * (Real.log x) ^ 4) := by
          simp only [Mval]
          ring
        rw [heq, hδL]
        have hCcoefle : 2 * max CH 0 * (10 : ℝ) ^ 20 ≤ C0 := by
          have h1 : 2 * max CH 0 * (10 : ℝ) ^ 20 ≤ max (2 * CH * Cen) 0 := by
            by_cases hCHn : 0 ≤ CH
            · have hCenval : Cen = 10 ^ 20 := hCendef
              have h2 : 0 ≤ 2 * CH * Cen := by
                rw [hCenval]
                exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCHn)
                  (by positivity : (0 : ℝ) ≤ 10 ^ 20)
              rw [max_eq_left hCHn, max_eq_left h2, hCenval]
            · have hCHneg : CH < 0 := lt_of_not_ge hCHn
              have hCHle : CH ≤ 0 := le_of_lt hCHneg
              rw [max_eq_right hCHle]
              have hCenval : Cen = 10 ^ 20 := hCendef
              have h2 : 2 * CH * Cen ≤ 0 := by
                have hCenpos : (0 : ℝ) ≤ Cen := by rw [hCenval]; positivity
                have hCHle2 : 2 * CH ≤ 0 := by linarith
                exact mul_nonpos_of_nonpos_of_nonneg hCHle2 hCenpos
              rw [max_eq_right h2]
              norm_num
          have h2 : max (2 * CH * Cen) 0 ≤ C0 := by
            have : Ccoef = max (2 * CH * Cen) 0 := hCcoefdef
            rw [← this]
            have hC0 : C0 = max X0 Ccoef := hC0def
            rw [hC0]
            exact le_max_right _ _
          exact le_trans h1 h2
        have hYnon : 0 ≤ Y * (Real.log x) ^ (-A) := by
          have := Real.rpow_pos_of_pos hLpos (-A)
          positivity
        have hle := mul_le_mul_of_nonneg_right hCcoefle hYnon
        calc (2 * max CH 0 * (10 : ℝ) ^ 20) * Y * (Real.log x) ^ (-(A + 16))
            ≤ (2 * max CH 0 * (10 : ℝ) ^ 20) * Y * (Real.log x) ^ (-A) := by
                apply mul_le_mul_of_nonneg_left hpowle
                have hmax0 : 0 ≤ max CH 0 := le_max_right CH 0
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmax0) (by positivity)) hYpos.le
          _ = (2 * max CH 0 * (10 : ℝ) ^ 20) * (Y * (Real.log x) ^ (-A)) := by ring
          _ ≤ C0 * (Y * (Real.log x) ^ (-A)) := hle
          _ = C0 * Y * (Real.log x) ^ (-A) := by ring
      linarith [hstep1, hstep2, hstep3]
    have hboxr : ∀ j ∈ J,
        upperPairRegion ε (bet1 j) (bet2 j) ∧
        Thm4.CoeffBound (eLf j) 1 ∧ Thm4.CoeffBound (eMf j) 1 ∧
        Thm4.CoeffBound (eNf j) 1 ∧
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly (eMf j) (1 / 2) 3 (Y ^ bet1 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
            K A' * (Y ^ bet1 j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly (eNf j) (1 / 2) 3 (Y ^ bet2 j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
            K A' * (Y ^ bet2 j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by
      intro j hj
      obtain ⟨hreg, hcl, hcm, hcn, hmM, hmN, hprod⟩ := hbox_spec j hj
      refine ⟨hreg, hcl, hcm, hcn, ?_, ?_⟩
      · intro A' hA' t ht
        obtain ⟨htlo, hthi⟩ := hSat t ht
        exact hmM A' hA' t htlo (by simpa only [hYdef] using hthi)
      · intro A' hA' t ht
        obtain ⟨htlo, hthi⟩ := hSat t ht
        exact hmN A' hA' t htlo (by simpa only [hYdef] using hthi)
    refine ⟨J, bet1, bet2, eLf, eMf, eNf, Efun, hcard, hboxr, hid, hE_le⟩

end LeanLab.BHP1997.DecompC165d
