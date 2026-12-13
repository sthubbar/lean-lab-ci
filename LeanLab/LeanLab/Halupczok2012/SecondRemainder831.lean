import LeanLab.Halupczok2012.CharacterWindow831
import LeanLab.Halupczok2012.RamanujanTail831
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

/-!
The full interval major arc remainder in Perelli and Pintz 1993 page 46 display 11.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.SecondRemainder831

open Finset MeasureTheory Split398aMajor Decomp398a
open LeanLab.PNTPort.Vinogradov
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF. Perelli and Pintz 1993 page 46 display 11 and Vaughan 1981 page 29 Lemma 3.1.
Class MEDIUM. The full interval major arc remainder has arbitrary logarithmic saving,
with a linear loss in the scaled frequency. -/
theorem second_model_log_bound (D F : ℝ) (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Real.exp 4 ≤ (n : ℝ) → ∀ q a : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log n ^ D → a.Coprime q → ∀ η : ℝ,
      ‖secondR (n : ℝ) q a η‖ ≤ K * (n : ℝ) * Real.log n ^ (-F) *
        (1 + 2 * Real.pi * |η| * n) := by
  obtain ⟨c, hc, K, hK, hM⟩ := major_arc_of_SW LeanLab.PNTPort.PsiChi.siegelWalfisz D hD
  obtain ⟨K1, hK1, h1⟩ := LeanLab.PNTPort.BV.log_rpow_le_sqrt F
  obtain ⟨K2, hK2, h2⟩ := LeanLab.PNTPort.BV.exp_neg_sqrt_log_le
    (c / Real.sqrt 2) (by positivity) (F + D)
  obtain ⟨K3, hK3, h3⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (F + 2) 1 one_pos
  refine ⟨7 * K1 + K * K2 + D / Real.log 2 * K3, by positivity, ?_⟩
  intro n hn q a hq hqD ha η
  let l := Real.log (n : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 4 ≤ l := (Real.le_log_iff_exp_le hn0).mpr hn
  have hl0 : 0 < l := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqlog : Real.log q ≤ D * l := by
    have h := Real.log_le_log hq0 hqD
    rw [Real.log_rpow hl0] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hl0).trans (by linarith)) hD.le)
  have hwin : kRange 0 (n : ℝ) = Icc 1 n := by
    ext k
    rw [Fourier398.window_mem, mem_Icc, zero_add]
    exact_mod_cast (show (0 < k ∧ k ≤ n) ↔ (1 ≤ k ∧ k ≤ n) by omega)
  have hcop : IsCoprime (a : ℤ) (q : ℤ) := by exact_mod_cast ha.isCoprime
  have hex : Real.exp (-c * Real.sqrt (l / 2)) = Real.exp (-(c / Real.sqrt 2) * Real.sqrt l) := by
    congr 1
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsqrt : Real.sqrt (n : ℝ) ≤ K1 * n * l ^ (-F) := by
    have hg : l ^ F ≤ K1 * Real.sqrt (n : ℝ) := h1 n hn2
    rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl0 F)]
    calc
      _ ≤ Real.sqrt (n : ℝ) * (K1 * Real.sqrt (n : ℝ)) := by gcongr
      _ = K1 * (n : ℝ) := by
        rw [← mul_assoc, mul_comm (Real.sqrt (n : ℝ)) K1, mul_assoc, ← pow_two, Real.sq_sqrt hn0.le]
  have he : (q : ℝ) * Real.exp (-c * Real.sqrt (l / 2)) ≤ K2 * l ^ (-F) := by
    rw [hex]
    calc
      _ ≤ l ^ D * (K2 * l ^ (-(F + D))) := by
        gcongr
        simpa only [Real.rpow_neg hl0.le, ← div_eq_mul_inv] using h2 n hn2
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hl0, show D + -(F + D) = -F by ring]
  have hlpow : l ^ 2 ≤ K3 * n * l ^ (-F) := by
    have hg : l ^ (F + 2) ≤ K3 * n := by simpa only [Real.rpow_one] using h3 n hn2
    calc
      _ = l ^ (F + 2) * l ^ (-F) := by
        rw [← Real.rpow_add hl0, show F + 2 + -F = (2 : ℝ) by ring, Real.rpow_two]
      _ ≤ _ := by gcongr
  have hb : Real.log q / Real.log 2 * l ≤ (D / Real.log 2 * K3) * n * l ^ (-F) := by
    calc
      _ ≤ (D * l) / Real.log 2 * l := by gcongr
      _ = (D / Real.log 2) * l ^ 2 := by ring
      _ ≤ (D / Real.log 2) * (K3 * n * l ^ (-F)) := by gcongr
      _ = _ := by ring
  have hm := hM n hn q hq hqD a hcop η
  simp only [secondR, secondPoly, secondT, hwin, V, phase, Int.cast_natCast] at hm ⊢
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ 7 * (K1 * n * l ^ (-F)) + K * n * (K2 * l ^ (-F)) +
        (D / Real.log 2 * K3) * n * l ^ (-F) := by
      apply add_le_add (add_le_add (by gcongr) ?_) hb
      calc
        _ = K * n * ((q : ℝ) * Real.exp (-c * Real.sqrt (l / 2))) := by ring
        _ ≤ _ := by gcongr
    _ = _ := by ring

/-- LEAF. Perelli and Pintz 1993 page 46 display 11. Class MEDIUM.
The second remainder on the shifted arc has arbitrary log saving at the shorter
scale, obtained from the full interval estimate at the integer floor. -/
theorem second_remainder_sup (ε A H : ℝ) (hε : 0 < ε) (hA : 0 < A) (hH : 0 < H) :
    ∃ K N0 : ℝ, 0 ≤ K ∧ ∀ N Y : ℝ, ∀ q a : ℕ, ∀ η : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → q ∈ majorQ N ε A → a ∈ redRes q →
      η ∈ xiArc N Y ε A q → ‖secondR Y q a η‖ ≤ K * Y * Real.log N ^ (-H) := by
  let B := bigB ε A
  let F := H + 2 * B
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨K, hK, hM⟩ := second_model_log_bound (2 * B) F (by positivity)
  refine ⟨K * (2 : ℝ) ^ F * (1 + 2 * Real.pi), Real.exp 24, by positivity, ?_⟩
  intro N Y q a η hN hY hYN hq ha hη
  let L := Real.log N
  let n := ⌊Y⌋₊
  let l := Real.log (n : ℝ)
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num)).trans hN
  have hL : 24 ≤ L := (Real.le_log_iff_exp_le hN0).mpr hN
  have hL0 : 0 < L := by linarith
  have hpow : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hY
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hN0 _).trans_le hpow
  have hlogY : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hpow
    rwa [Real.log_rpow hN0] at h
  have hY2 : 2 ≤ Y := by
    apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) hY0).mp
    linarith [Real.log_two_lt_d9]
  have hnY : (n : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hhalf : Y / 2 ≤ (n : ℝ) := by linarith [Nat.lt_floor_add_one Y]
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : L / 2 ≤ l := by
    have h := Real.log_le_log (by positivity : 0 < Y / 2) hhalf
    rw [Real.log_div hY0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith [Real.log_two_lt_d9]
  have hl0 : 0 < l := by linarith
  have hn4 : Real.exp 4 ≤ (n : ℝ) := (Real.le_log_iff_exp_le hn0).mp (by linarith)
  have hq1 := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hqL : (q : ℝ) ≤ L ^ B := (Nat.le_floor_iff (Real.rpow_nonneg hL0.le _)).mp (mem_Icc.mp hq).2
  have hql : (q : ℝ) ≤ l ^ (2 * B) := hqL.trans (calc
      _ ≤ (l ^ (2 : ℝ)) ^ B := Real.rpow_le_rpow hL0.le (by
        rw [Real.rpow_two]
        nlinarith [mul_nonneg hl0.le (show 0 ≤ l - 2 by linarith)]) hB.le
      _ = _ := by rw [← Real.rpow_mul hl0.le])
  have hW : kRange 0 Y = kRange 0 (n : ℝ) := by
    ext m
    simp only [Fourier398.window_mem, zero_add]
    have hm : (m : ℝ) ≤ (n : ℝ) ↔ m ≤ n := by exact_mod_cast Iff.rfl
    rw [hm, Nat.le_floor_iff hY0.le]
  have hR : secondR Y q a η = secondR (n : ℝ) q a η := by
    simp only [secondR, secondPoly, secondT, hW]
  rw [hR]
  have hη' : |η| * ((q : ℝ) * Y) ≤ L ^ (2 * B) :=
    (le_div_iff₀ (mul_pos hq0 hY0)).mp (abs_lt.mpr hη).le
  have hηY : |η| * (n : ℝ) ≤ L ^ (2 * B) := hη'.trans' (by gcongr; nlinarith)
  have hb : 1 + 2 * Real.pi * |η| * (n : ℝ) ≤ (1 + 2 * Real.pi) * L ^ (2 * B) := by
    have he := Real.one_le_rpow (show 1 ≤ L by linarith) (by positivity : 0 ≤ 2 * B)
    have hh := mul_le_mul_of_nonneg_left hηY (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [he, hh]
  have hf : l ^ (-F) ≤ (2 : ℝ) ^ F * L ^ (-F) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L / 2) hl (neg_nonpos.mpr hF.le)).trans_eq ?_
    rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  refine (hM n hn4 q a hq1 hql (mem_filter.mp ha).2 η).trans ?_
  calc
    _ ≤ K * Y * ((2 : ℝ) ^ F * L ^ (-F)) * ((1 + 2 * Real.pi) * L ^ (2 * B)) := by gcongr
    _ = _ := by
      have he : L ^ (-F) * L ^ (2 * B) = L ^ (-H) := by
        rw [← Real.rpow_add hL0, show -F + 2 * B = -H by dsimp [F]; ring]
      rw [← he]
      ring

/-- LEAF. Perelli and Pintz 1993 page 46 display 11. Class EASY.
The second model remainder has the requested mean square on each shifted arc. -/
theorem second_remainder_mean_square : A8Stmt := by
  intro ε A C hε hA hC
  let B := bigB ε A
  let L := Real.log
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  obtain ⟨K, N0, hK, hsup⟩ := second_remainder_sup ε A (B + C / 2) hε hA (by positivity)
  refine ⟨2 * K ^ 2, max N0 (Real.exp 1), ?_⟩
  intro N Y q a hN hY hYN hq ha
  have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hL1 : 1 ≤ L N := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hNe)).mpr hNe
  have hL0 : 0 < L N := by linarith
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos ((Real.exp_pos _).trans_le hNe) _).trans_le hY
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hq0 : (0 : ℝ) < q := by linarith
  let W := arcWidth N Y ε A q
  let M := K * Y * (L N) ^ (-(B + C / 2))
  have hW : 0 < W := by
    dsimp [W, arcWidth, L]
    exact div_pos (Real.rpow_pos_of_pos hL0 _) (mul_pos hq0 hY0)
  have hR : Continuous (secondR Y q a) := by
    unfold secondR secondPoly secondT phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hi : IntegrableOn (fun η => ‖secondR Y q a η‖ ^ 2) (Set.Ioo (-W) W) :=
    (hR.norm.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => M ^ 2) (Set.Ioo (-W) W) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  calc
    _ ≤ ∫ η in Set.Ioo (-W) W, M ^ 2 := by
      apply setIntegral_mono_on hi hc measurableSet_Ioo
      intro η hη
      exact pow_le_pow_left₀ (norm_nonneg _) (hsup N Y q a η hN0 hY hYN hq ha hη) 2
    _ = (2 * W) * M ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith : -W ≤ W), smul_eq_mul]
      ring
    _ ≤ (2 * ((L N) ^ (2 * B) / Y)) * M ^ 2 := by
      have : W ≤ (L N) ^ (2 * B) / Y := by
        dsimp [W, arcWidth, B, L]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hY0 (by nlinarith)
      gcongr
    _ = _ := by
      have he : (L N) ^ (2 * B) * ((L N) ^ (-(B + C / 2))) ^ 2 = (L N) ^ (-C) := by
        rw [← Real.rpow_two ((L N) ^ (-(B + C / 2))),
          ← Real.rpow_mul hL0.le (-(B + C / 2)) (2 : ℝ), ← Real.rpow_add hL0]
        congr 1
        ring
      calc
        _ = (2 * K ^ 2 * Y) * ((L N) ^ (2 * B) * ((L N) ^ (-(B + C / 2))) ^ 2) := by
          dsimp [M]
          field_simp
        _ = _ := by rw [he]

/-- LEAF. Perelli and Pintz 1993 page 44 display 4. Class EASY.
The major arc energy estimate follows from short interval Siegel Walfisz and the
proved main term, Ramanujan tail, second remainder and Cauchy Schwarz estimates. -/
theorem major_energy_of_short_sw (hsw : ShortSW) : type_of% @Decomp398a.major_energy :=
  a10_assembly (a2_split a1_arcs_disjoint) (SingularSeries831.a4_sigma1 a3_T_integral)
    RamanujanTail831.a5_tail_mean_square (CharacterWindow831.a7_first_remainder hsw)
    second_remainder_mean_square a9_cauchy_schwarz

end LeanLab.Halupczok2012.SecondRemainder831
