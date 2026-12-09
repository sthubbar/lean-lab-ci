/-
AI wrote the Lean code. CLOUD S1 ROUTE BURST burst-20261127, step p4.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, pages 5 to 8, the per h display of
page 8 and its sum over h. Route step of `Route1127EndpointS1.endpoint_lambda_sum139`.

The paper bounds each von Mangoldt sum for one frequency h, page 8 first display, and then
sums over 1 ≤ |h| ≤ H. This file states the per h step as one LEAF with a bound uniform in
h, of size y n^(3γ-3) / log^8 n, which is the target y n^(γ-1) / log^4 n divided by the
number n^(2-2γ) log^4 n of frequencies, and proves `endpoint_lambda_sum139` from it.
Binary Goldbach is open.

FREE-gh-copilot task4835 proves the required saving for |h| at most n^(1-γ).
The remaining high frequency estimate is open. The page 8 budget is proved insufficient
for direct comparison with that estimate, even on admissible integer frequencies.
-/
import LeanLab.Song2020.Route1127EndpointS1

namespace LeanLab.Song2020.Route1127EndpointLambda

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139

noncomputable section

/-- Scalar comparison for the page 8 monomials when the frequency has a power margin. -/
private theorem monomial_le_endpoint_target139 (γ N y k a b c η : ℝ)
    (hN : 1 < N) (hy : N ^ songExponent γ < y)
    (hk : 0 ≤ k) (hkN : k ≤ N ^ (1 - γ)) (hb : b ≤ 1) (hc : 0 ≤ c)
    (hη : 0 < η)
    (he : a + songExponent γ * b + (1 - γ) * c ≤
      songExponent γ + 3 * γ - 3 - η) :
    N ^ a * y ^ b * k ^ c ≤
      ((8 / η) ^ 4) ^ 2 * (y * N ^ (3 * γ - 3) / Real.log N ^ 8) := by
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hN0 _).trans hy
  have hY : y ^ (b - 1) ≤ N ^ (songExponent γ * (b - 1)) := by
    rw [Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hy.le (by linarith)
  have hK : k ^ c ≤ N ^ ((1 - γ) * c) := by
    rw [Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow hk hkN hc
  have hsplit : y ^ b = y * y ^ (b - 1) := by
    conv_rhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have hpow : N ^ a * y ^ b * k ^ c ≤ y * N ^ (3 * γ - 3 - η) := by
    rw [hsplit]
    calc N ^ a * (y * y ^ (b - 1)) * k ^ c
        ≤ N ^ a * (y * N ^ (songExponent γ * (b - 1))) *
            N ^ ((1 - γ) * c) := by gcongr
      _ = y * N ^ (a + songExponent γ * (b - 1) + (1 - γ) * c) := by
        rw [Real.rpow_add hN0, Real.rpow_add hN0]
        ring
      _ ≤ y * N ^ (3 * γ - 3 - η) := by
        apply mul_le_mul_of_nonneg_left _ hy0.le
        exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have habs := Repair591Margin.log_power_absorption591 N (η / 2) hN (by positivity)
  have habs2 := mul_le_mul habs habs (by positivity) (by positivity)
  have hsq : N ^ (-(η / 2)) * N ^ (-(η / 2)) = N ^ (-η) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  rw [hsq] at habs2
  have hconst : 4 / (η / 2) = 8 / η := by ring
  rw [hconst] at habs2
  calc N ^ a * y ^ b * k ^ c ≤ y * N ^ (3 * γ - 3 - η) := hpow
    _ = (y * N ^ (3 * γ - 3)) * N ^ (-η) := by
      rw [mul_assoc, ← Real.rpow_add hN0]
      congr 2
    _ ≤ (y * N ^ (3 * γ - 3)) *
        (((8 / η) ^ 4 / Real.log N ^ 4) * ((8 / η) ^ 4 / Real.log N ^ 4)) :=
      mul_le_mul_of_nonneg_left habs2 (by positivity)
    _ = _ := by ring

/-- Page 8, first display, with a restricted frequency range.
All ten monomials have a positive power gap when k is at most N to the 1 minus gamma. -/
theorem perH_le_endpoint_target_small_h139 (γ N y k : ℝ)
   (hγ : 44 / 45 < γ) (hγ1 : γ < 1) (hN : 1 < N)
   (hy : N ^ songExponent γ < y) (hk : 1 ≤ k) (hkN : k ≤ N ^ (1 - γ)) :
   N ^ ((1 - γ) / 100) * perH γ N y k ≤
     (10 * (((8 / ((1 - γ) / 100)) ^ 4) ^ 2)) *
       (y * N ^ (3 * γ - 3) / Real.log N ^ 8) := by
 have hN0 : 0 < N := by linarith
 have hy0 : 0 < y := (Real.rpow_pos_of_pos hN0 _).trans hy
 have hk0 : 0 < k := by linarith
 set η : ℝ := (1 - γ) / 100 with hηdef
 have hη : 0 < η := by rw [hηdef]; linarith
 set A : ℝ := ((8 / η) ^ 4) ^ 2 with hA
 set T : ℝ := y * N ^ (3 * γ - 3) / Real.log N ^ 8 with hT
 have hm (a b c : ℝ) (hb : b ≤ 1) (hc : 0 ≤ c)
     (he : a + songExponent γ * b + (1 - γ) * c + 2 * η ≤
       songExponent γ + 3 * γ - 3) :
     N ^ η * (N ^ a * y ^ b * k ^ c) ≤ A * T := by
   calc N ^ η * (N ^ a * y ^ b * k ^ c)
       = N ^ (a + η) * y ^ b * k ^ c := by rw [Real.rpow_add hN0]; ring
     _ ≤ A * T :=
       monomial_le_endpoint_target139 γ N y k (a + η) b c η hN hy hk0.le hkN
         hb hc hη (by linarith)
 have h1 : N ^ η * (N ^ (1 - γ / 4) * k ^ (-(1 : ℝ) / 4)) ≤ A * T := by
   have hneg : k ^ (-(1 : ℝ) / 4) ≤ 1 := by
     calc k ^ (-(1 : ℝ) / 4) ≤ (1 : ℝ) ^ (-(1 : ℝ) / 4) :=
         Real.rpow_le_rpow_of_nonpos zero_lt_one hk (by norm_num)
       _ = 1 := Real.one_rpow _
   have h := hm (1 - γ / 4) 0 0 (by norm_num) (by norm_num) (by
     rw [hηdef]; unfold songExponent; linarith)
   simp only [Real.rpow_zero, mul_one] at h
   refine le_trans ?_ h
   exact mul_le_mul_of_nonneg_left
     (mul_le_of_le_one_right (by positivity) hneg) (by positivity)
 have h2 := hm (3 / 4) (1 / 8) 0 (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 simp only [Real.rpow_zero, mul_one] at h2
 have h3 := hm (γ / 2 - 1) 1 (1 / 2) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 simp only [Real.rpow_one] at h3
 have h4 := hm ((γ + 2) / 6) (1 / 3) (1 / 6) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h5 := hm (γ / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h6 := hm (γ / 8 + 1 / 2) (1 / 4) (1 / 8) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h7 := hm ((γ + 6) / 10) (1 / 5) (1 / 10) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h8 := hm (γ / 10 + 2 / 5) (2 / 5) (1 / 10) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h9 := hm (3 * γ / 10) (3 / 5) (3 / 10) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 have h10 := hm (3 * γ / 14 + 2 / 7) (3 / 7) (3 / 14) (by norm_num) (by norm_num) (by
   rw [hηdef]; unfold songExponent; linarith)
 change N ^ η * perH γ N y k ≤ (10 * A) * T
 unfold perH
 simp only [mul_add]
 linarith

/-- Page 8, restricted frequencies only. This does not assert the full endpoint leaf. -/
theorem endpoint_lambda_small_h139 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
   ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
     (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
     ∀ α : ℝ, ∀ h : ℤ, h ≠ 0 → |(h : ℝ)| ≤ (n : ℝ) ^ (1 - γ) → ∀ t : ℝ,
       ‖lambdaSum γ n y α h t‖ ≤
         C * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) := by
 have hε : 0 < (1 - γ) / 100 := by linarith
 obtain ⟨C, hC, N₀, hbound⟩ :=
   lambda_sum_per_h γ hγ hγ1 ((1 - γ) / 100) hε
 refine ⟨C * (10 * (((8 / ((1 - γ) / 100)) ^ 4) ^ 2)), by positivity,
   max 3 N₀, ?_⟩
 intro n hn y hy hy3 α h hh hk t
 have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
 have hk1 : 1 ≤ |(h : ℝ)| := by exact_mod_cast Int.one_le_abs hh
 have hb := hbound n (by omega) y hy hy3 α h hh t
 calc ‖lambdaSum γ n y α h t‖ ≤
     C * (n : ℝ) ^ ((1 - γ) / 100) * perH γ (n : ℝ) y |(h : ℝ)| := hb
   _ = C * ((n : ℝ) ^ ((1 - γ) / 100) * perH γ (n : ℝ) y |(h : ℝ)|) := by ring
   _ ≤ C * ((10 * (((8 / ((1 - γ) / 100)) ^ 4) ^ 2)) *
       (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8)) :=
     mul_le_mul_of_nonneg_left
       (perH_le_endpoint_target_small_h139 γ n y |(h : ℝ)| hγ hγ1 (by linarith)
         hy hk1 hk) hC
   _ = _ := by ring

/-- Page 8, last monomial. At the endpoint its power of N exactly matches the target.
This is a lower bound for the available budget, not for the exponential sum. -/
theorem critical_term_le_perH139 (γ N y k : ℝ) (hN : 0 < N)
    (hy : N ^ songExponent γ ≤ y) (hk : N ^ (2 - 2 * γ) ≤ k) :
    N ^ (songExponent γ + 3 * γ - 3) ≤ perH γ N y k := by
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hN _).trans_le hy
  have hk0 : 0 < k := (Real.rpow_pos_of_pos hN _).trans_le hk
  calc
    N ^ (songExponent γ + 3 * γ - 3) =
      N ^ (3 * γ / 14 + 2 / 7) * (N ^ songExponent γ) ^ ((3 : ℝ) / 7) *
        (N ^ (2 - 2 * γ)) ^ ((3 : ℝ) / 14) := by
          rw [← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le,
            ← Real.rpow_add hN, ← Real.rpow_add hN]
          congr 1
          unfold songExponent
          ring
    _ ≤ N ^ (3 * γ / 14 + 2 / 7) * y ^ ((3 : ℝ) / 7) * k ^ ((3 : ℝ) / 14) := by
      gcongr
    _ ≤ perH γ N y k := le_perH_of γ N y k _ hN hy0 hk0 (by
      right; right; right; right; right; right; right; right; right; exact le_rfl)

/-- The page 8 budget cannot by itself yield the requested logarithmic endpoint saving.
The witnesses obey the actual window and integer frequency restrictions of the leaf.
This does not refute the bound for lambdaSum. -/
theorem perH_not_uniform_endpoint_target139 (γ δ C : ℝ) (N₀ : ℕ)
    (hγ : 44 / 45 < γ) (_hγ1 : γ < 1) (hδ : 0 < δ) :
    ∃ n : ℕ, N₀ ≤ n ∧ ∃ y : ℝ,
      (n : ℝ) ^ songExponent γ < y ∧
      y < (n : ℝ) ^ (songExponent γ + δ) ∧ y ≤ (n : ℝ) / 3 ∧
      ∃ h : ℤ, h ≠ 0 ∧
        |h| ≤ (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℤ) ∧
        C * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) <
          perH γ n y |(h : ℝ)| := by
  have hθ : 0 < 1 - songExponent γ := by unfold songExponent; linarith
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog8 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 8)
      Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (8 : ℕ))).comp hlog
  have hgood : ∀ᶠ n : ℕ in Filter.atTop,
      N₀ ≤ n ∧ 3 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧
      6 < (n : ℝ) ^ (1 - songExponent γ) ∧ 2 < (n : ℝ) ^ δ ∧
      2 * C < Real.log (n : ℝ) ^ 8 := by
    filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 3,
      hlog.eventually_ge_atTop 1,
      ((_root_.tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 6,
      ((_root_.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2,
      hlog8.eventually_gt_atTop (2 * C)] with n hn hn3 hL hW hD hC
    exact ⟨hn, hn3, hL, hW, hD, hC⟩
  obtain ⟨n, hn, hn3, hL, hW, hD, hC⟩ := hgood.exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hP : 0 < (n : ℝ) ^ songExponent γ := Real.rpow_pos_of_pos hn0 _
  set y : ℝ := 2 * (n : ℝ) ^ songExponent γ with hydef
  have hy : (n : ℝ) ^ songExponent γ < y := by rw [hydef]; linarith
  have hyδ : y < (n : ℝ) ^ (songExponent γ + δ) := by
    rw [hydef, Real.rpow_add hn0]
    nlinarith
  have hy3 : y ≤ (n : ℝ) / 3 := by
    have he : (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (1 - songExponent γ) = n := by
      rw [← Real.rpow_add hn0]
      norm_num
    have hw := mul_lt_mul_of_pos_left hW hP
    rw [he] at hw
    rw [hydef]
    linarith
  set H : ℕ := ⌈(n : ℝ) ^ (2 - 2 * γ)⌉₊ with hHdef
  have hHlow : (n : ℝ) ^ (2 - 2 * γ) ≤ (H : ℝ) := Nat.le_ceil _
  have hHpos : 0 < H := by
    have hp := Real.rpow_pos_of_pos hn0 (2 - 2 * γ)
    have : (0 : ℝ) < H := hp.trans_le hHlow
    exact_mod_cast this
  have hHup : H ≤ ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ := by
    apply Nat.ceil_mono
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hcrit := critical_term_le_perH139 γ n y H hn0 hy.le hHlow
  have hden : 0 < Real.log (n : ℝ) ^ 8 := by positivity
  have hratio : 2 * C / Real.log (n : ℝ) ^ 8 < 1 := (div_lt_one hden).mpr hC
  have he : C * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) =
      (2 * C / Real.log (n : ℝ) ^ 8) * (n : ℝ) ^ (songExponent γ + 3 * γ - 3) := by
    rw [hydef, show songExponent γ + 3 * γ - 3 = songExponent γ + (3 * γ - 3) by ring,
      Real.rpow_add hn0]
    ring
  refine ⟨n, hn, y, hy, hyδ, hy3, (H : ℤ), by exact_mod_cast hHpos.ne', ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ H)]
    exact_mod_cast hHup
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg H)]
    rw [he]
    have hlt : (2 * C / Real.log (n : ℝ) ^ 8) *
        (n : ℝ) ^ (songExponent γ + 3 * γ - 3) <
        (n : ℝ) ^ (songExponent γ + 3 * γ - 3) := by
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hn0 _)
    exact hlt.trans_le hcrit

/-- Arithmetic input for the endpoint leaf: the fourth power of the logarithm is eventually
below any fixed positive power of n. -/
private theorem log_pow_four_le_rpow139 (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ η := by
  have ho := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < η / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hn := tendsto_natCast_atTop_atTop.eventually (ho.and (Filter.eventually_ge_atTop 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hn
  refine ⟨N, fun n hn' => ?_⟩
  obtain ⟨hb, h1⟩ := hN n hn'
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
    abs_of_nonneg (Real.rpow_nonneg hn0 _), one_mul] at hb
  calc Real.log (n : ℝ) ^ 4 ≤ ((n : ℝ) ^ (η / 4)) ^ 4 := by gcongr
    _ = (n : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num

/-- The endpoint window is short: on the target width range the window is at most n over 12. -/
private theorem endpoint_width139 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (songExponent γ + δ) ≤ (n : ℝ) / 12 := by
  have hs1 : songExponent γ < 1 := (songExponent_mem hγ hγ1).2
  refine ⟨(1 - songExponent γ) / 2, by linarith, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((_root_.tendsto_rpow_atTop (show (0 : ℝ) < (1 - songExponent γ) / 2 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (12 : ℝ))
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : (n : ℝ) ^ (songExponent γ + (1 - songExponent γ) / 2) *
      (n : ℝ) ^ ((1 - songExponent γ) / 2) = n := by
    rw [← Real.rpow_add hn0,
      show songExponent γ + (1 - songExponent γ) / 2 + (1 - songExponent γ) / 2 = 1 by ring,
      Real.rpow_one]
  have hbig : (12 : ℝ) ≤ (n : ℝ) ^ ((1 - songExponent γ) / 2) := hN n (by omega)
  linarith [mul_le_mul_of_nonneg_left hbig
    (Real.rpow_nonneg hn0.le (songExponent γ + (1 - songExponent γ) / 2))]

/-- LEAF: Song 2020 page 8, first display, the per h bound for the von Mangoldt sums of
pages 5 to 7, on the endpoint range, uniformly for 1 ≤ |h| ≤ ⌈n^(2-2γ) log^4 n⌉ and every
initial segment, of size y n^(3γ-3) / log^8 n. Class HARD. The printed per h bound carries
n^ε, QUESTION Q139c; at h = 1 its leading terms n^(1-γ/2) and n^(1-γ/4) are below this
size by the powers (20 - 17γ)/8 and (20 - 19γ)/8 of n when y is n^songExponent. -/
theorem endpoint_lambda_uniform139 :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
        y ≤ (n : ℝ) / 3 → ∀ α : ℝ, ∀ h : ℤ, h ≠ 0 →
          |h| ≤ (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℤ) → ∀ t : ℝ,
            ‖lambdaSum γ n y α h t‖ ≤
              C * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, Nw, hw⟩ := endpoint_width139 γ hγ hγ1
  obtain ⟨C, hC, N, hLambda⟩ :=
    LeanLab.Song2020.Route773Discrepancy.lambda_uniform773 γ hγ hγ1
  obtain ⟨NL, hL⟩ := log_pow_four_le_rpow139 ((1 - γ) / 10) (by linarith)
  refine ⟨δ, hδ, C, max 2 (max Nw (max N NL)), ?_⟩
  intro n hn y hy hyδ hy3 α h hh hfreq t
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hy12 : y ≤ (n : ℝ) / 12 := hyδ.le.trans (hw n (by omega))
  let X : ℝ := (n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4
  have hlog4 : Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ ((1 - γ) / 10) := hL n (by omega)
  have hX : X ≤ (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
    calc X ≤ (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ ((1 - γ) / 10) :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
          rw [← Real.rpow_add hn0,
            show 2 - 2 * γ + (1 - γ) / 10 = 21 / 10 * (1 - γ) by ring]
  have hceil : (⌈X⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (21 / 10 * (1 - γ)) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X by dsimp [X]; positivity)
    have := Real.one_le_rpow hn1.le (show 0 ≤ 21 / 10 * (1 - γ) by linarith)
    linarith
  have hfreqR : |(h : ℝ)| ≤ (⌈X⌉₊ : ℝ) := by
    dsimp [X]
    exact_mod_cast hfreq
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog8 : Real.log (n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 - γ) / 3) := by
    calc Real.log (n : ℝ) ^ 8 = (Real.log (n : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ ((1 - γ) / 10)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ ((1 - γ) / 10 * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      _ ≤ (n : ℝ) ^ ((1 - γ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  refine (hLambda n (by omega) y hy hy12 α h hh (hfreqR.trans hceil) t).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply (le_div_iff₀ (pow_pos hlog 8)).mpr
  calc y * (n : ℝ) ^ (-(10 / 3) * (1 - γ)) * Real.log (n : ℝ) ^ 8
      = (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ))) * Real.log (n : ℝ) ^ 8 := by ring
    _ ≤ (y * (n : ℝ) ^ (-(10 / 3) * (1 - γ))) * (n : ℝ) ^ ((1 - γ) / 3) :=
        mul_le_mul_of_nonneg_left hlog8 (mul_nonneg hy0.le (Real.rpow_nonneg hn0.le _))
    _ = y * (n : ℝ) ^ (3 * γ - 3) := by
        rw [mul_assoc, ← Real.rpow_add hn0,
          show -(10 / 3 : ℝ) * (1 - γ) + (1 - γ) / 3 = 3 * γ - 3 by ring]

/-- CONDITIONAL ON `endpoint_lambda_uniform139`. The exact statement of
`Route1127EndpointS1.endpoint_lambda_sum139`: the constant bound summed over the 2H
frequencies, with H at most 2 n^(2-2γ) log^4 n. -/
theorem endpoint_lambda_sum139_of_leaf :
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
  obtain ⟨δ, hδ, C, N₀, hU⟩ := endpoint_lambda_uniform139 γ hγ hγ1
  refine ⟨δ, hδ, 4 * |C|, max 3 N₀, ?_⟩
  intro n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hne
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos hn0 _) hy
  set X := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4 with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by linarith))
      (one_le_pow₀ hL1)
  set H := ⌈X⌉₊ with hH
  have hHle : (H : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    rw [← hH] at this; linarith
  set b : ℝ := |C| * (y * (n : ℝ) ^ (3 * γ - 3) / L ^ 8) with hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨fun _ => b, fun h h0 hh t => ?_, ?_⟩
  · exact (hU n (le_trans (le_max_right _ _) hn) y hy hyδ hy3 α h h0 hh t).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hexp : (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3) = (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hL8 : L ^ 8 = L ^ 4 * L ^ 4 := by ring
    calc (H : ℝ) * (b + b) ≤ (2 * X) * (b + b) := mul_le_mul_of_nonneg_right hHle (by linarith)
      _ = 4 * |C| * (y * ((n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3)) / L ^ 4) := by
          rw [hX, hb, hL8]; field_simp; ring
      _ = 4 * |C| * (y * (n : ℝ) ^ (γ - 1) / L ^ 4) := by rw [hexp]

end

end LeanLab.Song2020.Route1127EndpointLambda

#print axioms LeanLab.Song2020.Route1127EndpointLambda.endpoint_lambda_uniform139
#print axioms LeanLab.Song2020.Route1127EndpointLambda.endpoint_lambda_sum139_of_leaf
#print axioms LeanLab.Song2020.Route1127EndpointLambda.perH_le_endpoint_target_small_h139
#print axioms LeanLab.Song2020.Route1127EndpointLambda.endpoint_lambda_small_h139
#print axioms LeanLab.Song2020.Route1127EndpointLambda.critical_term_le_perH139
#print axioms LeanLab.Song2020.Route1127EndpointLambda.perH_not_uniform_endpoint_target139
