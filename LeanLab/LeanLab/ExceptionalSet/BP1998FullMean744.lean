import LeanLab.ExceptionalSet.BP1998Inputs744
import LeanLab.ExceptionalSet.Audit1129Main

/-!
P0082 pages 360 to 362 Lemma 5 on the full half interval.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/
namespace LeanLab.ExceptionalSet.BP1998FullMean744

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F F_mono)
open LeanLab.ExceptionalSet.U1539 (nu calE)
open LeanLab.ExceptionalSet.DecompJ200 (window)
open LeanLab.ExceptionalSet.Supply465

/-- P0082 page 360 display 16. The upper count holds for every smaller
positive rate of exponential saving. -/
private theorem full_half_progression_le (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ N : ℕ, 2 ≤ N → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) →
        ∀ j : ℤ, (((Ioc (N / 2) N).filter (fun n => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
          C * ((N : ℝ) / d + N / calE γ κ N) := by
  obtain ⟨κ₀, B, hκ₀, hB, hcount⟩ := BP1998Inputs744.floor_progression_discrepancy γ h1 h2
  refine ⟨κ₀, B + 1, hκ₀, by positivity, fun κ _ hκle N hN d hd hdX j => ?_⟩
  have hdisc := (abs_le.mp (hcount N hN d hd hdX (-j))).2
  simp only [sub_neg_eq_add] at hdisc
  have hlog : 0 ≤ Real.log (N : ℝ) ^ (3 - 2 * γ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hE : calE γ κ N ≤ calE γ κ₀ N :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκle hlog)
  have hEpos : 0 < calE γ κ N := Real.exp_pos _
  have hscale := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) N) hEpos hE) hB
  have hmain : (N : ℝ) / (2 * d) ≤ (N : ℝ) / d := by
    refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
    · exact_mod_cast (show 0 < d by omega)
    · linarith [Nat.cast_nonneg (α := ℝ) d]
  have hpn : 0 ≤ (N : ℝ) / d := by positivity
  have hep : 0 ≤ (N : ℝ) / calE γ κ N := div_nonneg (Nat.cast_nonneg _) hEpos.le
  calc
    _ ≤ (N : ℝ) / (2 * d) + B * (N / calE γ κ₀ N) := by
      rw [mul_div_assoc] at hdisc
      linarith only [hdisc]
    _ ≤ (N : ℝ) / d + B * (N / calE γ κ N) := add_le_add hmain hscale
    _ ≤ _ := by nlinarith only [mul_nonneg hB hpn, hep]

/-- For an index in the full half interval, the floor value is in its
own floor window. This permits the same pointwise far estimate as in
P0082 page 362 display 19. -/
private theorem mem_own_window (γ : ℝ) (hγ : 1 < γ) (N n : ℕ) (hN : 16 ≤ N)
    (hn : n ∈ Ioc (N / 2) N) : n ∈ window γ n := by
  have hn3 : 3 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hF := Audit1129Main.F_ge_self hγ.le hn3
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, Int.floor_le _⟩
  change F γ n / 2 < (⌊F γ n⌋ : ℝ)
  linarith [Int.lt_floor_add_one (F γ n)]

/-- P0082 page 362 display 19. The far divisor envelope has the same
power saving throughout the full half interval. -/
private theorem far_gammaTwo_full_half_le :
    ∃ B : ℝ, 0 < B ∧ ∀ (γ δ : ℝ), 1 < γ → 0 < δ → δ ≤ 1 / 100 →
      ∀ N : ℕ, 16 ≤ N → 2 ≤ F γ N ^ (1 / 3 : ℝ) →
        ∀ r : ℕ, (r : ℝ) ≤ F γ N ^ (6 * δ) → ∀ j : ℤ, (j = 0 ∨ j = 1) →
          (r : ℝ) * ∑ n ∈ Ioc (N / 2) N,
            4 * (6 + 2 * Real.log (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ)) *
              (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 /
                (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ) ≤
            B * N * (1 + Real.log (F γ N)) * F γ N ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨D, hD, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 16 (by norm_num)
  have hτ16 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ D * (k : ℝ) ^ (1 / 16 : ℝ) := by simpa using hτ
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
  have hCY : 0 ≤ 6 + 2 * Real.log (Y : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hY : (1 : ℝ) ≤ Y)
    linarith
  have hlogY : 6 + 2 * Real.log (Y : ℝ) ≤ 8 * H := by
    have := Real.log_le_log hY0 hYX
    dsimp [H]
    linarith
  have hpoint (n : ℕ) (hn : n ∈ Ioc (N / 2) N) :
      (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) ≤
          128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := by
    have hnN := mem_Ioc.mp hn
    have hFn : 1 ≤ F γ n := Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
    have hFle := F_mono (by linarith : 0 < γ) (show 1 ≤ n by omega) hnN.2
    have ht := (window_divisor_sq_le γ n n (mem_own_window γ hγ N n hN hn) j hj hFn D hD.le hτ16).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hFle (by norm_num))
        (by positivity : 0 ≤ 2 * D ^ 2))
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
  have hcard : ((Ioc (N / 2) N).card : ℝ) ≤ N := by
    exact_mod_cast (Nat.card_Ioc (N / 2) N).le.trans (Nat.sub_le N (N / 2))
  calc
    _ = ∑ n ∈ Ioc (N / 2) N, (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) := by rw [mul_sum]
    _ ≤ ∑ _n ∈ Ioc (N / 2) N, 128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := sum_le_sum hpoint
    _ = ((Ioc (N / 2) N).card : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- P0082 pages 360 and 361 Lemma 5. The positive envelope for Gamma 1
has small first moment over the full half interval for each adjacent shift. -/
theorem gamma_one_full_half (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ Ioc (N / 2) N, gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j) ≤
                C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hmean⟩ := gammaOne_mean_log
  obtain ⟨κ₀, A, hκ₀, hA, hp⟩ := full_half_progression_le γ h1 h2
  refine ⟨1 / 100, by norm_num, fun δ hδ hδsmall => ?_⟩
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨Ns, hs⟩ := gammaOne_parameters γ δ κ h1 h2 hδ hκ
  refine ⟨2 * K * A, by positivity, max 2 Ns, fun N hN r hr _ j _ => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNs : Ns ≤ N := (le_max_right _ _).trans hN
  have hF : 1 ≤ F γ N := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hprog : ∀ d : ℕ, 1 ≤ d → d ≤ ⌊F γ N ^ (6 * δ)⌋₊ →
      (((Ioc (N / 2) N).filter (fun n => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
        A * ((N : ℝ) / d + N / calE γ κ N) := by
    intro d hd hdP
    have hdR : (d : ℝ) ≤ F γ N ^ (6 * δ) :=
      (by exact_mod_cast hdP : (d : ℝ) ≤ ⌊F γ N ^ (6 * δ)⌋₊).trans (Nat.floor_le (by linarith))
    have hdX : F γ N ^ (6 * δ) ≤ F γ N ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hF (by linarith)
    exact hp κ hκ hκsmall N hN2 d hd (hdR.trans hdX) j
  have hm := hmean (Ioc (N / 2) N) (fun n => nu γ n + j) r (F γ N ^ (6 * δ))
    (calE γ κ N) A N hr hP hE hA.le hprog
  calc
    _ ≤ K * A * N * (1 + Real.log (F γ N ^ (6 * δ))) ^ 3 *
        ((F γ N ^ (6 * δ)) ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N) := hm
    _ = (K * A * N) * ((1 + Real.log (F γ N ^ (6 * δ))) ^ 3 *
        ((F γ N ^ (6 * δ)) ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N)) := by ring
    _ ≤ (K * A * N) * (2 * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hs N hNs) (by positivity)
    _ = _ := by ring

/-- P0082 pages 361 and 362 Lemma 5. The positive envelope for Gamma 2
has small first moment over the full half interval for each adjacent shift. -/
theorem gamma_two_full_half (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ Ioc (N / 2) N, gammaTwo r (F γ N ^ (6 * δ)) (nu γ n + j) ≤
                C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  classical
  unfold gammaTwo
  obtain ⟨A, hA, hφ⟩ := totient_ratio_log
  obtain ⟨B, hB, hfar⟩ := far_gammaTwo_full_half_le
  obtain ⟨κ₀, C, hκ₀, hC, hprog⟩ := full_half_progression_le γ h1 h2
  refine ⟨1 / 100, by norm_num, fun δ hδ hδsmall => ?_⟩
  obtain ⟨D, hD, hτ⟩ := gammaTwo_divisor_envelope δ hδ
  obtain ⟨Nr, hranges⟩ := gammaTwo_ranges γ δ h1 hδ hδsmall.le
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨Nn, hnearparam⟩ := gammaTwo_near_parameters γ δ κ h1 h2 hδ hκ
  obtain ⟨Nf, hfarparam⟩ := gammaTwo_far_parameters γ κ h1 h2 hκ
  refine ⟨2 * A ^ 2 * (4 * D + 1) * C + B, by positivity,
    max 16 (max Nr (max Nn Nf)), fun N hN r hr hrP j hj => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNr : Nr ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNn : Nn ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNf : Nf ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨hP, hthird, hPY, hYsqrt, hYX⟩ := hranges N hNr
  let X := F γ N
  let P := X ^ (6 * δ)
  let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let t := (Ioc ⌊P⌋₊ Y).filter (fun q => r ∣ q)
  let K := A ^ 2 * (4 * D + 1) * C
  have hX0 : 0 < X := Real.exp_pos _
  have hX : 1 ≤ X := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hY : 1 ≤ Y := Nat.le_floor (by dsimp [Y, X]; linarith)
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hp : ∀ d : ℕ, 1 ≤ d → d ≤ Y →
      (((Ioc (N / 2) N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
        C * ((N : ℝ) / d + N / calE γ κ N) := by
    intro d hd hdY
    exact hprog κ hκ hκsmall N (by omega) d hd
      ((by exact_mod_cast hdY : (d : ℝ) ≤ Y).trans hYsqrt.le) j
  have htau : ∀ q ∈ Ioc ⌊P⌋₊ Y, (q.divisors.card : ℝ) ≤ D * P ^ (1 / 2 : ℝ) := by
    intro q hq
    have hqI := mem_Ioc.mp hq
    exact hτ X hX q (by have := hqI.1; omega)
      ((by exact_mod_cast hqI.2 : (q : ℝ) ≤ Y).trans hYX)
  have hnear := near_gammaTwo_window_log (Ioc (N / 2) N) (fun n => nu γ n + j)
    r Y X P (calE γ κ N) C A D N hr hX hP hPY hYX hE hC.le hA.le hD.le hφ htau hp
  have hnear' : (r : ℝ) * ∑ q ∈ t, ∑ n ∈ Ioc (N / 2) N,
      1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ)) ≤
      2 * K * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ K * N * ((1 + Real.log X) ^ 4 * (P ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N)) := by
        convert hnear using 1
        dsimp [K]
        ring
      _ ≤ K * N * (2 * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hnearparam N hNn) (by dsimp [K]; positivity)
      _ = _ := by ring
  have hfar' : (r : ℝ) * ∑ n ∈ Ioc (N / 2) N,
      4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y ≤
        B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ B * N * (1 + Real.log X) * X ^ (-(1 / 8 : ℝ)) :=
        hfar γ δ h1 hδ hδsmall.le N hN16 hthird r hrP j hj
      _ = (B * N) * ((1 + Real.log X) * X ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfarparam N hNf) (by positivity)
  have hsplit (n : ℕ) (hn : n ∈ Ioc (N / 2) N) := by
    have hlo := (mem_filter.mp (mem_own_window γ h1 N n hN16 hn)).2.1
    have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    have hm : nu γ n + j ≠ 0 := by
      intro hm
      have hmR : (nu γ n : ℝ) + (j : ℝ) = 0 := by exact_mod_cast hm
      have hFn : 0 < F γ n := Real.exp_pos _
      linarith
    exact gammaTwo_split_bound r P (by positivity) (nu γ n + j) hm Y hY
  calc
    _ ≤ ∑ n ∈ Ioc (N / 2) N,
        ((r : ℝ) * (∑ q ∈ t, 1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ))) +
          (r : ℝ) * (4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y)) :=
      sum_le_sum hsplit
    _ = (r : ℝ) * (∑ q ∈ t, ∑ n ∈ Ioc (N / 2) N,
          1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ))) +
        (r : ℝ) * (∑ n ∈ Ioc (N / 2) N,
          4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    _ ≤ 2 * K * N * calE γ κ N ^ (-(1 / 2 : ℝ)) + B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) :=
      add_le_add hnear' hfar'
    _ = _ := by dsimp [K]; ring
/-- P0082 page 360 Lemma 5. Either divisor envelope from displays 14 and 15
controls the first moment of both neighboring values on the full half interval. -/
theorem lemma5_full_half (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ (k : Bool) (Γ : ℤ → ℂ) (A : ℝ), 0 ≤ A →
              (∀ n ∈ Ioc (N / 2) N, ∀ j : ℤ, (j = 0 ∨ j = 1) →
                ‖Γ (nu γ n + j)‖ ≤ A * (if k then gammaTwo r (F γ N ^ (6 * δ)) (nu γ n + j)
                  else gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j))) →
              (∑ n ∈ Ioc (N / 2) N, (‖Γ (nu γ n)‖ + ‖Γ (nu γ n + 1)‖)) ≤
                A * C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨d₁, hd₁, h₁⟩ := gamma_one_full_half γ h1 h2
  obtain ⟨d₂, hd₂, h₂⟩ := gamma_two_full_half γ h1 h2
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun δ hδ hδle => ?_⟩
  obtain ⟨k₁, hk₁, h₁⟩ := h₁ δ hδ (hδle.trans_le (min_le_left _ _))
  obtain ⟨k₂, hk₂, h₂⟩ := h₂ δ hδ (hδle.trans_le (min_le_right _ _))
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ hκle => ?_⟩
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := h₁ κ hκ (hκle.trans (min_le_left _ _))
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := h₂ κ hκ (hκle.trans (min_le_right _ _))
  refine ⟨2 * max C₁ C₂, by positivity, max N₁ N₂, ?_⟩
  intro N hN r hr hrP k Γ A hA hΓ
  let g := fun m => if k then gammaTwo r (F γ N ^ (6 * δ)) m else gammaOne r (F γ N ^ (6 * δ)) m
  have hb (j : ℤ) (hj : j = 0 ∨ j = 1) :
      (∑ n ∈ Ioc (N / 2) N, g (nu γ n + j)) ≤
        max C₁ C₂ * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    have hcoef (x : ℝ) (hx : x ≤ max C₁ C₂) : x * N * calE γ κ N ^ (-(1 / 2 : ℝ)) ≤
        max C₁ C₂ * N * calE γ κ N ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Real.exp_pos _).le _)
    cases k
    · exact (h₁ N (by omega) r hr hrP j hj).trans (hcoef C₁ (le_max_left _ _))
    · exact (h₂ N (by omega) r hr hrP j hj).trans (hcoef C₂ (le_max_right _ _))
  calc
    _ ≤ ∑ n ∈ Ioc (N / 2) N, (A * g (nu γ n) + A * g (nu γ n + 1)) :=
      sum_le_sum (fun n hn => add_le_add
        (by simpa only [add_zero] using hΓ n hn 0 (Or.inl rfl)) (hΓ n hn 1 (Or.inr rfl)))
    _ = A * (∑ n ∈ Ioc (N / 2) N, g (nu γ n)) +
        A * (∑ n ∈ Ioc (N / 2) N, g (nu γ n + 1)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ A * (max C₁ C₂ * N * calE γ κ N ^ (-(1 / 2 : ℝ))) +
        A * (max C₁ C₂ * N * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (by simpa only [add_zero] using hb 0 (Or.inl rfl)) hA)
        (mul_le_mul_of_nonneg_left (hb 1 (Or.inr rfl)) hA)
    _ = _ := by ring

#print axioms full_half_progression_le
#print axioms mem_own_window
#print axioms far_gammaTwo_full_half_le

end LeanLab.ExceptionalSet.BP1998FullMean744
