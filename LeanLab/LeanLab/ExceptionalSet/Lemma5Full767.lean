import LeanLab.ExceptionalSet.Lemma4Consequences767
import LeanLab.ExceptionalSet.Audit1129Main
import LeanLab.ExceptionalSet.BrudernPerelliExplicit

/-!
P0082 pages 359 to 362, the positive envelopes in displays 14 and 15
and their first moments on the complete half interval in Lemma 5.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task767

open Real Finset Filter
open BrudernPerelli1998 (F)
open U1539 (nu calE)
open Supply465

/-- P0082 page 362 display 19. The far divisor tail sums over the full
half interval with a negative power of X for either adjacent shift. -/
private theorem far_divisor_tail_full :
    ∃ B : ℝ, 0 < B ∧ ∀ (γ δ : ℝ), 1 < γ → 0 < δ → δ ≤ 1 / 100 →
      ∀ N : ℕ, 16 ≤ N → 2 ≤ F γ N ^ (1 / 3 : ℝ) →
        ∀ r : ℕ, (r : ℝ) ≤ F γ N ^ (6 * δ) → ∀ j : ℤ, (j = 0 ∨ j = 1) →
          (r : ℝ) * ∑ n ∈ Ioc (N / 2) N,
            4 * (6 + 2 * Real.log (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ)) *
              (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 /
                (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ) ≤
            B * N * (1 + Real.log (F γ N)) * F γ N ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨D, hD, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 16 (by norm_num)
  refine ⟨128 * D ^ 2, by positivity, fun γ δ hγ hδ hδsmall N hN hXthird r hr j hj => ?_⟩
  let X := F γ N
  let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let H := 1 + Real.log X
  have hX0 : 0 < X := Real.exp_pos _
  have hX : 1 ≤ X := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hY : 1 ≤ Y := Nat.le_floor (by dsimp [Y, X]; linarith)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYhalf : X ^ (1 / 3 : ℝ) / 2 ≤ (Y : ℝ) := by
    have hf := Nat.lt_floor_add_one (X ^ (1 / 3 : ℝ))
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    dsimp [Y] at hY1 ⊢
    linarith
  have hYX : (Y : ℝ) ≤ X := by
    refine (Nat.floor_le (Real.rpow_pos_of_pos hX0 _).le).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlogY : 6 + 2 * Real.log (Y : ℝ) ≤ 8 * H := by
    have := Real.log_le_log hY0 hYX
    dsimp [H]
    linarith
  have hpoint (n : ℕ) (hn : n ∈ Ioc (N / 2) N) :
      (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) ≤
          128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := by
    let m := nu γ n + j
    have hn3 : 3 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hnN := (mem_Ioc.mp hn).2
    have hFle : F γ n ≤ X := BrudernPerelli1998.F_mono (by linarith) (by omega) hnN
    have hFlo : (n : ℝ) ≤ F γ n := Audit1129Main.F_ge_self hγ.le hn3
    have hnu0 : (1 : ℤ) ≤ nu γ n := by
      apply Int.le_floor.mpr
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      simpa only [Int.cast_one] using this.trans hFlo
    have hnuhi : (nu γ n : ℝ) ≤ F γ n := Int.floor_le _
    have hj0 : (0 : ℤ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    have hjR : (j : ℝ) ≤ 1 := by rcases hj with rfl | rfl <;> norm_num
    have hm : 0 < m := by dsimp [m]; omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmNat : 1 ≤ m.natAbs := by have := Int.natAbs_pos.mpr hm.ne'; omega
    have hmX : (m.natAbs : ℝ) ≤ 2 * X := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hmR]
      dsimp [m]
      push_cast
      linarith
    have hτm : (m.natAbs.divisors.card : ℝ) ≤
        D * (m.natAbs : ℝ) ^ (1 / 16 : ℝ) := by simpa [one_div] using hτ m.natAbs hmNat
    have hds := pow_le_pow_left₀ (Nat.cast_nonneg m.natAbs.divisors.card) hτm 2
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg m.natAbs)] at hds
    norm_num only [show (1 / 16 : ℝ) * 2 = 1 / 8 by norm_num] at hds
    have hpow : (m.natAbs : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ (2 * X) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hmX (by norm_num)
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have ht : (m.natAbs.divisors.card : ℝ) ^ 2 ≤ 2 * D ^ 2 * X ^ (1 / 8 : ℝ) := by
      refine hds.trans ?_
      calc
        _ ≤ D ^ 2 * (2 * X ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = _ := by ring
    have hnum : 4 * (6 + 2 * Real.log (Y : ℝ)) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 ≤
        (4 * (8 * H)) * (2 * D ^ 2 * X ^ (1 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogY (by norm_num)) ht (sq_nonneg _) (by positivity)
    have hquot := (div_le_div_of_nonneg_right hnum hY0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < X ^ (1 / 3 : ℝ) / 2) hYhalf)
    calc
      _ ≤ X ^ (6 * δ) * ((4 * (8 * H)) * (2 * D ^ 2 * X ^ (1 / 8 : ℝ)) /
          (X ^ (1 / 3 : ℝ) / 2)) :=
        mul_le_mul hr hquot (by positivity) (Real.rpow_pos_of_pos hX0 _).le
      _ = (128 * D ^ 2 * H) * (X ^ (6 * δ) * X ^ (1 / 8 : ℝ) / X ^ (1 / 3 : ℝ)) := by ring
      _ = (128 * D ^ 2 * H) * X ^ (6 * δ + 1 / 8 - 1 / 3 : ℝ) := by
        rw [Real.rpow_sub hX0, Real.rpow_add hX0]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have hcard : ((Ioc (N / 2) N).card : ℝ) ≤ N := by simp [Nat.card_Ioc]
  calc
    _ = ∑ n ∈ Ioc (N / 2) N, (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) := by rw [mul_sum]
    _ ≤ ∑ _n ∈ Ioc (N / 2) N, 128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := sum_le_sum hpoint
    _ = ((Ioc (N / 2) N).card : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- P0082 pages 360 to 362 Lemma 5, with the explicit positive divisor
envelopes of page 359 displays 14 and 15. The full half interval sum
has the saving E to the minus one half for each adjacent shift. -/
theorem lemma5_divisor_error_full (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ Ioc (N / 2) N,
                divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) ≤
                  B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨κ₀, C, hκ₀, hC, hprog⟩ := divisibility_count_upper γ h1 h2
  obtain ⟨K, hK, hfinite⟩ := gammaOne_mean_log
  obtain ⟨A, hA, hφ⟩ := totient_ratio_log
  obtain ⟨B, hB, hfar⟩ := far_divisor_tail_full
  refine ⟨1 / 100, by norm_num, fun δ hδ hδsmall =>
    ⟨κ₀, hκ₀, fun κ hκ hκcap => ?_⟩⟩
  obtain ⟨D, hD, hτ⟩ := gammaTwo_divisor_envelope δ hδ
  obtain ⟨Nr, hranges⟩ := gammaTwo_ranges γ δ h1 hδ hδsmall.le
  obtain ⟨N1, hpar1⟩ := gammaOne_parameters γ δ κ h1 h2 hδ hκ
  obtain ⟨N2, hpar2⟩ := gammaTwo_near_parameters γ δ κ h1 h2 hδ hκ
  obtain ⟨N3, hpar3⟩ := gammaTwo_far_parameters γ κ h1 h2 hκ
  let K₂ := A ^ 2 * (4 * D + 1) * C
  refine ⟨2 * K * C + (2 * K₂ + B), by dsimp [K₂]; positivity,
    eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ), eventually_atTop.mpr ⟨Nr, hranges⟩,
    eventually_atTop.mpr ⟨N1, hpar1⟩, eventually_atTop.mpr ⟨N2, hpar2⟩,
    eventually_atTop.mpr ⟨N3, hpar3⟩] with N hN hR hN1 hN2 hN3
  intro r hr hrP j hj
  obtain ⟨hP, hthird, hPY, hYsqrt, hYX⟩ := hR
  let s := Ioc (N / 2) N
  let X := F γ N
  let P := X ^ (6 * δ)
  let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let E := calE γ κ N
  let m (n : ℕ) := nu γ n + j
  let Q := (Ioc ⌊P⌋₊ Y).filter (fun q => r ∣ q)
  have hX : 1 ≤ X := Real.one_le_exp (Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _)
  have hY : 1 ≤ Y := Nat.le_floor (by dsimp [Y, X]; linarith)
  have hE : 0 < E := Real.exp_pos _
  have hp (d : ℕ) (hd : 1 ≤ d) (hdY : d ≤ Y) :
      ((s.filter (fun n => (d : ℤ) ∣ m n)).card : ℝ) ≤ C * ((N : ℝ) / d + N / E) :=
    hprog κ hκ hκcap N (by omega) d hd
      ((by exact_mod_cast hdY : (d : ℝ) ≤ Y).trans hYsqrt.le) j
  have hOne : ∑ n ∈ s, gammaOne r P (m n) ≤ 2 * K * C * N * E ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ K * C * N * (1 + Real.log P) ^ 3 * (P ^ (-(1 / 2 : ℝ)) + 1 / E) :=
        hfinite s m r P E C N hr (by dsimp [P, X]; linarith) hE hC.le
          (fun d hd hdP => hp d hd (hdP.trans hPY))
      _ = K * C * N * ((1 + Real.log P) ^ 3 * (P ^ (-(1 / 2 : ℝ)) + 1 / E)) := by ring
      _ ≤ (K * C * N) * (2 * E ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hN1 (by positivity)
      _ = _ := by ring
  have htau (q : ℕ) (hq : q ∈ Ioc ⌊P⌋₊ Y) : (q.divisors.card : ℝ) ≤ D * P ^ (1 / 2 : ℝ) :=
    hτ X hX q (by have := (mem_Ioc.mp hq).1; omega)
      ((by exact_mod_cast (mem_Ioc.mp hq).2 : (q : ℝ) ≤ Y).trans hYX)
  have hnear :
      (r : ℝ) * ∑ q ∈ Q, ∑ n ∈ s,
        1 / ((q.totient : ℝ) * ((q / Int.gcd (m n) q).totient : ℝ)) ≤
          2 * K₂ * N * E ^ (-(1 / 2 : ℝ)) := by
    have h := near_gammaTwo_window_log s m r Y X P E C A D N hr hX hP hPY hYX hE
      hC.le hA.le hD.le hφ htau hp
    calc
      _ ≤ K₂ * N * (1 + Real.log X) ^ 4 * (P ^ (-(1 / 2 : ℝ)) + 1 / E) := h
      _ = K₂ * N * ((1 + Real.log X) ^ 4 * (P ^ (-(1 / 2 : ℝ)) + 1 / E)) := by ring
      _ ≤ (K₂ * N) * (2 * E ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hN2 (by dsimp [K₂]; positivity)
      _ = _ := by ring
  let tail (n : ℕ) := 4 * (6 + 2 * Real.log Y) * ((m n).natAbs.divisors.card : ℝ) ^ 2 / Y
  have htail : (r : ℝ) * ∑ n ∈ s, tail n ≤ B * N * E ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ B * N * (1 + Real.log X) * X ^ (-(1 / 8 : ℝ)) :=
        hfar γ δ h1 hδ hδsmall.le N hN hthird r hrP j hj
      _ = (B * N) * ((1 + Real.log X) * X ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN3 (by positivity)
  have hsplit (n : ℕ) (hn : n ∈ s) :
      gammaTwo r P (m n) ≤ (r : ℝ) * (∑ q ∈ Q,
          1 / ((q.totient : ℝ) * ((q / Int.gcd (m n) q).totient : ℝ))) +
        (r : ℝ) * tail n := by
    have hn3 : 3 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hFn : (n : ℝ) ≤ F γ n := Audit1129Main.F_ge_self h1.le hn3
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnu : (1 : ℤ) ≤ nu γ n := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_one] using hn1.trans hFn
    have hj0 : (0 : ℤ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    exact gammaTwo_split_bound r P (by dsimp [P, X]; positivity) (m n)
      (by dsimp [m]; omega) Y hY
  have hTwo : ∑ n ∈ s, gammaTwo r P (m n) ≤
      (2 * K₂ + B) * N * E ^ (-(1 / 2 : ℝ)) := by
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_comm (s := s) (t := Q)]
    calc
      _ ≤ 2 * K₂ * N * E ^ (-(1 / 2 : ℝ)) + B * N * E ^ (-(1 / 2 : ℝ)) :=
        add_le_add hnear htail
      _ = _ := by ring
  change (∑ n ∈ s, (gammaOne r P (m n) + gammaTwo r P (m n))) ≤ _
  rw [sum_add_distrib]
  calc
    _ ≤ 2 * K * C * N * E ^ (-(1 / 2 : ℝ)) +
        (2 * K₂ + B) * N * E ^ (-(1 / 2 : ℝ)) := add_le_add hOne hTwo
    _ = _ := by ring

/-- P0082 page 360 Lemma 5. The two errors bounded by displays 14 and 15
have the claimed first moments at the two adjacent integers. -/
theorem lemma5_full_of_envelope (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ A : ℝ, 0 ≤ A → ∀ Γ₁ Γ₂ : ℤ → ℝ,
              (∀ n ∈ Ioc (N / 2) N, ∀ j : ℤ, (j = 0 ∨ j = 1) →
                |Γ₁ (nu γ n + j)| ≤ A * gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j) ∧
                |Γ₂ (nu γ n + j)| ≤ A * gammaTwo r (F γ N ^ (6 * δ)) (nu γ n + j)) →
              (∑ n ∈ Ioc (N / 2) N, (|Γ₁ (nu γ n)| + |Γ₁ (nu γ n + 1)|)) ≤
                A * B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) ∧
              (∑ n ∈ Ioc (N / 2) N, (|Γ₂ (nu γ n)| + |Γ₂ (nu γ n + 1)|)) ≤
                A * B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := lemma5_divisor_error_full γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hd hd₀ => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hd hd₀
  refine ⟨κ₀, hκ₀, fun κ hk hk₀ => ?_⟩
  obtain ⟨B, hB, N₀, hbound⟩ := hκ κ hk hk₀
  refine ⟨2 * B, by positivity, N₀, fun N hN r hr hrP A hA Γ₁ Γ₂ hΓ => ?_⟩
  let s := Ioc (N / 2) N
  let P := F γ N ^ (6 * δ)
  have hsum (Γ : ℤ → ℝ)
      (hΓ' : ∀ n ∈ s, ∀ j : ℤ, (j = 0 ∨ j = 1) →
        |Γ (nu γ n + j)| ≤ A * divisorError r P (nu γ n + j)) :
      ∑ n ∈ s, (|Γ (nu γ n)| + |Γ (nu γ n + 1)|) ≤
        A * (2 * B) * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    have h (j : ℤ) (hj : j = 0 ∨ j = 1) :
        ∑ n ∈ s, |Γ (nu γ n + j)| ≤ A * (B * N * calE γ κ N ^ (-(1 / 2 : ℝ))) := by
      calc
        _ ≤ ∑ n ∈ s, A * divisorError r P (nu γ n + j) :=
          sum_le_sum (fun n hn => hΓ' n hn j hj)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hbound N hN r hr hrP j hj) hA
    have h0 := h 0 (Or.inl rfl)
    simp only [add_zero] at h0
    rw [sum_add_distrib]
    calc
      _ ≤ A * (B * N * calE γ κ N ^ (-(1 / 2 : ℝ))) +
          A * (B * N * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
          add_le_add h0 (h 1 (Or.inr rfl))
      _ = _ := by ring
  constructor
  · apply hsum
    intro n hn j hj
    refine (hΓ n hn j hj).1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    change gammaOne r P _ ≤ gammaOne r P _ + gammaTwo r P _
    apply le_add_of_nonneg_right
    unfold gammaTwo
    apply mul_nonneg (Nat.cast_nonneg _)
    exact tsum_nonneg fun q => by split_ifs <;> positivity
  · apply hsum
    intro n hn j hj
    refine (hΓ n hn j hj).2.trans (mul_le_mul_of_nonneg_left ?_ hA)
    change gammaTwo r P _ ≤ gammaOne r P _ + gammaTwo r P _
    apply le_add_of_nonneg_left
    unfold gammaOne
    apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.exp_pos _).le _))
    exact sum_nonneg fun q _ => by positivity

/-- P0082 page 363 before display 20. The first moment from Lemma 5 bounds
the number of indices with either error above E to the negative one ninth
at either adjacent integer. -/
theorem lemma5_full_exception_count (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ A : ℝ, 0 ≤ A → ∀ Γ₁ Γ₂ : ℤ → ℝ,
              (∀ n ∈ Ioc (N / 2) N, ∀ j : ℤ, (j = 0 ∨ j = 1) →
                |Γ₁ (nu γ n + j)| ≤ A * gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j) ∧
                |Γ₂ (nu γ n + j)| ≤ A * gammaTwo r (F γ N ^ (6 * δ)) (nu γ n + j)) →
              let T := calE γ κ N ^ (-(1 / 9 : ℝ))
              (((Ioc (N / 2) N).filter (fun n =>
                  T < |Γ₁ (nu γ n)| ∨ T < |Γ₁ (nu γ n + 1)| ∨
                  T < |Γ₂ (nu γ n)| ∨ T < |Γ₂ (nu γ n + 1)|)).card : ℝ) ≤
                A * B * N * calE γ κ N ^ (-(7 / 18 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := lemma5_full_of_envelope γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hd hd₀ => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hd hd₀
  refine ⟨κ₀, hκ₀, fun κ hk hk₀ => ?_⟩
  obtain ⟨B, hB, N₀, hbound⟩ := hκ κ hk hk₀
  refine ⟨2 * B, by positivity, N₀, fun N hN r hr hrP A hA Γ₁ Γ₂ hΓ => ?_⟩
  let s := Ioc (N / 2) N
  let E := calE γ κ N
  let T := E ^ (-(1 / 9 : ℝ))
  let t := s.filter fun n => T < |Γ₁ (nu γ n)| ∨ T < |Γ₁ (nu γ n + 1)| ∨
    T < |Γ₂ (nu γ n)| ∨ T < |Γ₂ (nu γ n + 1)|
  let score (n : ℕ) := (|Γ₁ (nu γ n)| + |Γ₁ (nu γ n + 1)|) +
    (|Γ₂ (nu γ n)| + |Γ₂ (nu γ n + 1)|)
  have hE : 0 < E := Real.exp_pos _
  have hT : 0 < T := Real.rpow_pos_of_pos hE _
  have hlow : (t.card : ℝ) * T ≤ ∑ n ∈ t, score n := by
    rw [← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro n hn
    dsimp [score]
    rcases (mem_filter.mp hn).2 with h | h | h | h <;>
      linarith [abs_nonneg (Γ₁ (nu γ n)), abs_nonneg (Γ₁ (nu γ n + 1)),
        abs_nonneg (Γ₂ (nu γ n)), abs_nonneg (Γ₂ (nu γ n + 1))]
  have hsum : ∑ n ∈ t, score n ≤ ∑ n ∈ s, score n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by dsimp [score]; positivity)
  obtain ⟨hΓ₁, hΓ₂⟩ := hbound N hN r hr hrP A hA Γ₁ Γ₂ hΓ
  have hmean : ∑ n ∈ s, score n ≤ A * (2 * B) * N * E ^ (-(1 / 2 : ℝ)) := by
    dsimp only [score]
    rw [sum_add_distrib]
    calc
      _ ≤ A * B * N * E ^ (-(1 / 2 : ℝ)) + A * B * N * E ^ (-(1 / 2 : ℝ)) :=
        add_le_add hΓ₁ hΓ₂
      _ = _ := by ring
  change (t.card : ℝ) ≤ A * (2 * B) * N * E ^ (-(7 / 18 : ℝ))
  calc
    _ ≤ (A * (2 * B) * N * E ^ (-(1 / 2 : ℝ))) / T :=
      (le_div_iff₀ hT).mpr (hlow.trans (hsum.trans hmean))
    _ = _ := by
      dsimp only [T]
      rw [mul_div_assoc, ← Real.rpow_sub hE]
      congr 1
      norm_num

#print axioms far_divisor_tail_full
#print axioms lemma5_full_exception_count

end LeanLab.ExceptionalSet.Task767
