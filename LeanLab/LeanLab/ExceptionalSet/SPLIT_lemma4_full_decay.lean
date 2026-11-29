import LeanLab.ExceptionalSet.ErdosTuranProof

/-!
P0082 page 359, Lemma 4, with the full range of smaller exponents.
The count uses Theorem 2 on page 354 at c one half and C half of gamma minus one.
The Fourier estimate is Kuipers and Niederreiter, page 112 display 2.33.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

open Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF. Class MEDIUM. P0082 page 359 Lemma 4.
The interval count keeps every positive decay exponent strictly below the one supplied by
Theorem 2 on page 354 at `c = 1/2` and `C = (γ - 1)/2`.
CONDITIONAL ON this instance of Theorem 2. -/
theorem lemma4_full_decay (γ η A : ℝ) (hγ1 : 1 < γ) (hγ2 : γ < 3 / 2) (hη : 0 < η)
    (hT : ∀ M : ℕ, 1 ≤ M → ∀ β : ℝ,
      F γ (2 * M) ^ (-(1 / 2 : ℝ)) ≤ |β| → |β| ≤ F γ M ^ ((γ - 1) / 2) →
      ‖expSumF γ β M‖ ≤ A * M * Real.exp (-η * Real.log M ^ (3 - 2 * γ))) :
    ∀ κ : ℝ, 0 < κ → κ < η → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ α : ℝ, F γ N ^ (-(1 / 2 : ℝ)) < |α| → |α| ≤ 1 →
      ∀ z₁ z₂ : ℝ, 0 ≤ z₂ → z₂ < z₁ → z₁ ≤ 1 →
        |(((Finset.Ioc (N / 2) N).filter (fun n : ℕ =>
            z₂ ≤ Int.fract (α * F γ n) ∧ Int.fract (α * F γ n) < z₁)).card : ℝ)
          - (z₁ - z₂) * N / 2| ≤ B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro κ hκ hκη
  let p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  let d := η - κ
  have hd : 0 < d := sub_pos.mpr hκη
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let K : ℝ := 1 + Real.log 2 + κ / d
  have hK : 0 < K := by dsimp [K]; positivity
  let D : ℝ := |A| * Real.exp (η * Real.log 2 ^ p) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨T, hTreg⟩ := DQLemma4.regime_dq4 γ η ((γ - 1) / 8)
    hγ1 hγ2 hη (by linarith)
  refine ⟨7 + 2 * D * K, by positivity, max 16 T, ?_⟩
  intro N hN α hαlow hαhigh z₁ z₂ hz₂ hzz hz₁
  have h16 : 16 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hN1, hηN, hηF⟩ := hTreg N ((le_max_right _ _).trans hN)
  let M : ℕ := (N + 1) / 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMN : M ≤ N := by dsimp [M]; omega
  have hN2M : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show N ≤ 2 * M by dsimp [M]; omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  let L := Real.log (N : ℝ) ^ p
  have hL : 0 ≤ L := Real.rpow_nonneg hlogN _
  have hshift : L ≤ Real.log (M : ℝ) ^ p + Real.log 2 ^ p := by
    have hlog := Real.log_le_log hNpos hN2M
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hMpos.ne'] at hlog
    exact (Real.rpow_le_rpow hlogN hlog hp.le).trans
      (by simpa only [add_comm] using Real.rpow_add_le_add_rpow hlog2 hlogM hp.le hp1)
  have hshiftExp : Real.exp (-η * Real.log (M : ℝ) ^ p) ≤
      Real.exp (η * Real.log 2 ^ p) * Real.exp (-η * L) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  let G := Real.exp (κ * L)
  let E := Real.exp (-κ * L)
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hE : 0 < E := Real.exp_pos _
  have hGE : G * E = 1 := by simp [G, E, ← Real.exp_add]
  have hGη : G ≤ Real.exp (η * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκη.le hL)
  have hunitη : 1 ≤ (N : ℝ) * Real.exp (-η * L) := by
    calc
      (1 : ℝ) = Real.exp (η * L) * Real.exp (-η * L) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hηN (Real.exp_pos _).le
  have hunitκ : 1 ≤ (N : ℝ) * E := by
    rw [← hGE]
    exact mul_le_mul_of_nonneg_right (hGη.trans hηN) hE.le
  let H := Nat.ceil G
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by linarith)
  have hGH : G ≤ (H : ℝ) := Nat.le_ceil _
  have hHG : (H : ℝ) ≤ 2 * G := by
    have hc : (H : ℝ) < G + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hHF : (H : ℝ) ≤ F γ N ^ ((γ - 1) / 8) :=
    hHG.trans ((mul_le_mul_of_nonneg_left hGη (by norm_num)).trans hηF)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let s : Finset ℕ := Ioc (N / 2) N
  have hcard : s.card = N - N / 2 := Nat.card_Ioc _ _
  have hcardN : (s.card : ℝ) ≤ N := by exact_mod_cast (show s.card ≤ N by omega)
  have hcard0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hcardRound : |(s.card : ℝ) - N / 2| ≤ 1 / 2 := by
    have hc : N ≤ 2 * s.card ∧ 2 * s.card ≤ N + 1 := by omega
    have h₁ : (N : ℝ) ≤ 2 * (s.card : ℝ) := by exact_mod_cast hc.1
    have h₂ : 2 * (s.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hc.2
    rw [abs_le]
    constructor <;> linarith
  have hfreq : ∀ h ∈ Icc 1 H,
      ‖∑ n ∈ s, eC ((h : ℝ) * (α * F γ n))‖ ≤ D * N * Real.exp (-η * L) := by
    intro h hh
    obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
    have hhR : (h : ℝ) ≤ H := by exact_mod_cast hhH
    obtain ⟨hlo, hhi⟩ := Decomp547a.upper_half_frequency_range γ α hγ1 hγ2 N h h16
      hh1 hαlow hαhigh (hhR.trans hHF)
    have hsum := hT M hM1 ((h : ℝ) * α) hlo hhi
    have hsum' := Decomp547a.upper_half_sum_norm_le γ ((h : ℝ) * α) N
    simp only [mul_assoc] at hsum'
    have hMR : (M : ℝ) ≤ N := by exact_mod_cast hMN
    calc
      _ ≤ ‖expSumF γ ((h : ℝ) * α) M‖ + 1 := hsum'
      _ ≤ A * M * Real.exp (-η * Real.log (M : ℝ) ^ p) + 1 := add_le_add hsum le_rfl
      _ ≤ |A| * N * (Real.exp (η * Real.log 2 ^ p) * Real.exp (-η * L)) +
          N * Real.exp (-η * L) := by
        refine add_le_add ?_ hunitη
        exact mul_le_mul (mul_le_mul (le_abs_self A) hMR hMpos.le (abs_nonneg A))
          hshiftExp (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp [D]; ring
  have hlogH : Real.log (H : ℝ) ≤ Real.log 2 + κ * L := by
    calc
      _ ≤ Real.log (2 * G) := Real.log_le_log hHpos hHG
      _ = _ := by rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne']; simp
  have hweight :
      (∑ h ∈ Icc 1 H, 1 / (h : ℝ)) ≤ K * Real.exp (d * L) := by
    have hharm := harmonic_le_one_add_log H
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] at hharm ⊢
    have hexp := Real.one_le_exp (show 0 ≤ d * L by positivity)
    have hlin : d * L ≤ Real.exp (d * L) := by linarith [Real.add_one_le_exp (d * L)]
    have hlin' : κ * L ≤ κ / d * Real.exp (d * L) := by
      calc
        _ = (κ / d) * (d * L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin (by positivity)
    calc
      _ ≤ 1 + Real.log (H : ℝ) := hharm
      _ ≤ (1 + Real.log 2) + κ * L := by linarith
      _ ≤ (1 + Real.log 2) * Real.exp (d * L) + κ / d * Real.exp (d * L) :=
        add_le_add (le_mul_of_one_le_right (by positivity) hexp) hlin'
      _ = _ := by dsimp [K]; ring
  have hFourier :
      (∑ h ∈ Icc 1 H, (1 / (h : ℝ) - 1 / ((H : ℝ) + 1)) *
        ‖∑ n ∈ s, eC ((h : ℝ) * (α * F γ n))‖) ≤ D * K * N * E := by
    calc
      _ ≤ ∑ h ∈ Icc 1 H, D * N * Real.exp (-η * L) * (1 / (h : ℝ)) := by
        refine sum_le_sum fun h hh => ?_
        have hn : 0 ≤ ‖∑ n ∈ s, eC ((h : ℝ) * (α * F γ n))‖ := norm_nonneg _
        have hw : 0 ≤ (1 : ℝ) / (h : ℝ) := by positivity
        have hc : (1 : ℝ) / h - 1 / ((H : ℝ) + 1) ≤ 1 / h := by
          exact sub_le_self _ (by positivity)
        rw [mul_comm (D * N * Real.exp (-η * L))]
        exact mul_le_mul hc (hfreq h hh) hn hw
      _ = D * N * Real.exp (-η * L) * ∑ h ∈ Icc 1 H, 1 / (h : ℝ) :=
        (mul_sum ..).symm
      _ ≤ D * N * Real.exp (-η * L) * (K * Real.exp (d * L)) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by
        calc
          _ = D * K * N * (Real.exp (-η * L) * Real.exp (d * L)) := by ring
          _ = _ := by rw [← Real.exp_add, show -η * L + d * L = -κ * L by dsimp [d]; ring]
  have hcutoff : 6 * (s.card : ℝ) / ((H : ℝ) + 1) ≤ 6 * N * E := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6 * (N : ℝ) := by linarith
      _ = 6 * N * E * G := by rw [mul_assoc, mul_comm E G, hGE, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hround : |(z₁ - z₂) * (s.card : ℝ) - (z₁ - z₂) * N / 2| ≤ N * E := by
    rw [show (z₁ - z₂) * (s.card : ℝ) - (z₁ - z₂) * N / 2 =
      (z₁ - z₂) * ((s.card : ℝ) - N / 2) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hzz.le)]
    have hz : z₁ - z₂ ≤ 1 := by linarith
    calc
      _ ≤ 1 * (1 / 2) := mul_le_mul hz hcardRound (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  have hET := DQLemma4.erdosTuranDQ4_proved s (fun n => α * F γ n) z₂ z₁ hz₂ hzz.le hz₁ H hH
  have hπ : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have htotal : 4 / Real.pi *
      (∑ h ∈ Icc 1 H, (1 / (h : ℝ) - 1 / ((H : ℝ) + 1)) *
        ‖∑ n ∈ s, eC ((h : ℝ) * (α * F γ n))‖) ≤ 2 * (D * K * N * E) :=
    (mul_le_mul_of_nonneg_left hFourier (by positivity)).trans
      (mul_le_mul_of_nonneg_right hπ (by positivity))
  calc
    _ ≤ |(((s.filter (fun n : ℕ => z₂ ≤ Int.fract (α * F γ n) ∧
        Int.fract (α * F γ n) < z₁)).card : ℝ)) - (z₁ - z₂) * s.card| +
        |(z₁ - z₂) * (s.card : ℝ) - (z₁ - z₂) * N / 2| :=
      abs_sub_le _ ((z₁ - z₂) * (s.card : ℝ)) _
    _ ≤ 6 * N * E + 2 * (D * K * N * E) + N * E :=
      add_le_add (hET.trans (add_le_add hcutoff htotal)) hround
    _ = _ := by change _ = (7 + 2 * D * K) * N * E; ring

end LeanLab.ExceptionalSet.U1539
