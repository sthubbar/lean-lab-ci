import LeanLab.KumchevLiu2007.SPLIT_P13_termB
import LeanLab.KumchevLiu2007.Recut880_SPLIT_block_square_prime_vonMangoldt_ene
import LeanLab.KumchevLiu2007.EndpointThreshold768
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

/-!
Kumchev and Liu, page 5 hypothesis A2.2 and page 15.
The narrow dyadic range uses Liu and Zhan, Lemma 5.1.
The complementary range is covered by the existing Siegel Walfisz proof.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.P13

open Task556a BlockSplit628 Real Complex MeasureTheory Filter
open scoped BigOperators Topology

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on the short
dyadic estimate of Liu and Zhan, pages 388 and 389, Lemma 5.1.
The wide dyadic range uses the proved Siegel Walfisz estimate.
This is the upper range prime step with the original conclusion. -/
theorem prime_primitive_energy_upper_of_short_dyadic (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6)
    (hShort : type_of% (Recut880.leaf_liu_zhan_short_primitive_dyadic_mean B hB)) :
    type_of% (leaf_prime_primitive_energy_upper B ε hB hεlo hεhi) := by
  apply prime_primitive_energy_upper_of_dyadic B ε hB (by linarith) hεhi
  obtain ⟨KS, yS, hKS, hshort⟩ := hShort
  obtain ⟨KW, yW, _, hwide⟩ := Recut880.leaf_wide_dyadic_mean B hB
  refine ⟨max KS KW, max (max yS yW) 2, hKS.trans_le (le_max_left _ _), ?_⟩
  intro y hy u hu huY q hq hqY χ hχ
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (4 * B) := Real.rpow_nonneg hlog.le _
  by_cases hw : y / Real.log y ^ (4 * B + 1) ≤ u
  · have hyW := (le_max_right yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    refine (hwide y hyW u hw huY q hq hqY χ).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hpow
  · have hyS := (le_max_left yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    rw [Recut880.leaf_primitive_coefficient hq χ hχ]
    refine (hshort y hyS hy2 u hu huY (lt_of_not_ge hw) q hq hqY χ hχ).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hpow

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on
`Recut880.leaf_liu_zhan_short_primitive_dyadic_mean`. This version uses
that cited leaf to assemble the exact upper range prime step. -/
theorem prime_primitive_energy_upper_from_short_dyadic (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
    type_of% (leaf_prime_primitive_energy_upper B ε hB hεlo hεhi) := by
  exact prime_primitive_energy_upper_of_short_dyadic B ε hB hεlo hεhi
    (Recut880.leaf_liu_zhan_short_primitive_dyadic_mean B hB)

/-- P0088 page 5 hypothesis A2.2 and page 15. In the upper epsilon range
the prime bound for B at most one half follows from the upper sieve.
The argument applies to every character in the stated conductor range. -/
theorem prime_primitive_energy_upper_of_small_log_power (B ε : ℝ)
    (hB : 0 < B) (hBsmall : B ≤ 1 / 2) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
    type_of% (leaf_prime_primitive_energy_upper B ε hB hεlo hεhi) := by
  classical
  let η : ℝ := 7 / 15
  have hη : 0 < η := by norm_num [η]
  have hsieveEvent := (tendsto_rpow_atTop hη).eventually Task768.uniform_sifted_interval
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    (hsieveEvent.and (eventually_ge_atTop (4096 : ℝ)))
  refine ⟨3240000, X0, by norm_num, ?_⟩
  intro X hX W _ _ q _ _ χ _ u hu huW
  obtain ⟨hsieve, hXlarge⟩ := hX0 X hX
  let Y := windowY X ε
  let R := Real.sqrt Y
  let L := Real.log X
  let P := L ^ B
  let U := u / R
  let w := blockSquarePrimeWeight X B ε
  let f : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let c := squareCharacterCoefficient χ w f
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans hX1
  have hε : 0 < ε := by linarith
  have hθ : (0 : ℝ) < 7 / 12 + ε / 2 := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX1.le hθ.le
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hR : 0 < R := Real.sqrt_pos.mpr hYpos
  have hL : 0 < L := Real.log_pos hX1
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hlog12 : 12 * Real.log 2 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hXlarge
    rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.log_pow] at h
    simpa [L] using h
  have hL1 : 1 ≤ L := by linarith [Real.log_two_gt_d9]
  have hP4 : P ^ 4 ≤ L ^ 2 := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hUY : Y ^ (1 / 10 : ℝ) ≤ U := calc
    _ = Y ^ (3 / 5 : ℝ) / R := by
      rw [show R = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow Y, ← Real.rpow_sub hYpos]
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hu hR.le
  have hU1 : 1 ≤ U := (Real.one_le_rpow hY (by norm_num)).trans hUY
  have hZ : (X ^ η) ^ (1 / 8 : ℝ) ≤ U := by
    refine le_trans ?_ hUY
    change (X ^ η) ^ (1 / 8 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 10 : ℝ)
    rw [← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by dsimp [η]; linarith)
  have huPos : 0 < u := (Real.rpow_pos_of_pos hYpos _).trans_le hu
  have hu0 : 0 ≤ u := huPos.le
  have hf (m : ℕ) (hm : m ∈ squareWindow Y) : ‖f m‖ ≤ 6 / L := by
    have hmlo : R / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
    have hmlog := Real.log_le_log (div_pos hR (by norm_num : (0 : ℝ) < 2)) hmlo
    rw [Real.log_div hR.ne' (by norm_num), show Real.log R = Real.log Y / 2 from
      Real.log_sqrt hYpos.le, show Real.log Y = (7 / 12 + ε / 2) * L from
        Real.log_rpow hXpos _] at hmlog
    have hbound : L / 6 ≤ Real.log (m : ℝ) := by
      nlinarith only [hmlog, hlog12, hL, mul_nonneg hε.le hL.le]
    unfold f
    rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith))]
    calc
      _ ≤ 1 / (L / 6) := one_div_le_one_div_of_le (by positivity) hbound
      _ = _ := by ring
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 ≤
      (600 * U / L) ^ 2 := by
    let S := (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
    let A : Finset ℕ := S.filter (fun m : ℕ => m.Prime ∧ Task506b.z0 X B ε ≤ (m : ℝ))
    have htpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
    have hroot : R / 2 ≤ Real.sqrt t := by
      have := Real.sqrt_le_sqrt ht.1
      rwa [Real.sqrt_div hYpos.le, show Real.sqrt 4 = 2 by norm_num] at this
    have hA : A ⊆ (Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt t + U⌋₊).filter Nat.Prime := by
      intro m hm
      obtain ⟨hmS, hmPrime, _⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp hmS
      have hmRoot : Real.sqrt t ≤ (m : ℝ) :=
        (Real.sqrt_le_left (Nat.cast_nonneg m)).mpr hmlo.le
      have hmul : ((m : ℝ) - Real.sqrt t) * R ≤ u := calc
        _ ≤ ((m : ℝ) - Real.sqrt t) * ((m : ℝ) + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmRoot)
        _ = (m : ℝ) ^ 2 - t := by nlinarith only [Real.sq_sqrt htpos.le]
        _ ≤ _ := by linarith
      have hupper : (m : ℝ) ≤ Real.sqrt t + U := by
        have := (le_div_iff₀ hR).mpr hmul
        change (m : ℝ) - Real.sqrt t ≤ U at this
        linarith
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hmRoot, Nat.le_floor hupper⟩, hmPrime⟩
    have hcount : (A.card : ℝ) ≤ 560 * U / L := by
      have h := (hsieve (Real.sqrt t) U (Real.sqrt_pos.mpr htpos) hZ).2
      rw [Real.log_rpow hXpos] at h
      calc
        _ ≤ 257 * U / (η * L) := (Nat.cast_le.mpr (Finset.card_le_card hA)).trans h
        _ = (257 / η) * U / L := by field_simp [hη.ne', hL.ne']
        _ ≤ _ := by gcongr; norm_num [η]
    have hwSum : ‖∑ m ∈ S, w m * χ m‖ ≤ 560 * U / L := by
      have hsum : (∑ m ∈ S, w m * χ m) = ∑ m ∈ A, χ m := by
        conv_rhs =>
          rw [show A = S.filter (fun m : ℕ => m.Prime ∧ Task506b.z0 X B ε ≤ (m : ℝ)) from rfl,
            Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m.Prime ∧ Task506b.z0 X B ε ≤ (m : ℝ) <;>
          simp [w, blockSquarePrimeWeight, hm]
      rw [hsum]
      exact (by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
          norm_sum_le_of_le A (fun m _ => DirichletCharacter.norm_le_one χ m) :
          ‖∑ m ∈ A, χ m‖ ≤ (A.card : ℝ)).trans hcount
    have hmodelSum : ‖∑ m ∈ S, if χ = 1 then f m else 0‖ ≤ 18 * U / L := by
      have hterms (m : ℕ) (hm : m ∈ S) : ‖(if χ = 1 then f m else 0)‖ ≤ 6 / L := by
        split_ifs
        · exact hf m (Finset.mem_filter.mp hm).1
        · simpa using (show 0 ≤ 6 / L by positivity)
      have hsum := norm_sum_le_of_le S hterms
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (S.card : ℝ) ≤ 3 * U := by
        have h := card_squares_window (R / 2) t (2 * u) (by positivity)
          (by positivity) S (fun m hm => by
            obtain ⟨hmWindow, hmLo, hmHi⟩ := Finset.mem_filter.mp hm
            exact ⟨(Finset.mem_filter.mp hmWindow).2.1, hmLo.le, by linarith⟩)
        have he : 2 * u / (2 * (R / 2)) = 2 * U := by dsimp [U]; ring
        rw [he] at h
        linarith
      calc
        _ ≤ _ := hsum
        _ ≤ (3 * U) * (6 / L) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    change ‖∑ m ∈ S, c m‖ ^ 2 ≤ _
    simp only [c, squareCharacterCoefficient, Finset.sum_sub_distrib]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hUL : 0 ≤ U / L := by positivity
    refine (norm_sub_le (∑ m ∈ S, w m * χ m) (∑ m ∈ S, if χ = 1 then f m else 0)).trans
      ((add_le_add hwSum hmodelSum).trans ?_)
    calc
      _ = 578 * (U / L) := by ring
      _ ≤ 600 * (U / L) := mul_le_mul_of_nonneg_right (by norm_num) hUL
      _ = _ := by ring
  have hIntegral := intervalIntegral.integral_mono_on
    (by linarith : Y / 4 ≤ Y) (additiveSquareEnergy_integrable Y u c)
    (intervalIntegrable_const (c := (600 * U / L) ^ 2)) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  have hYU : Y * U ^ 2 = u ^ 2 := by
    rw [← Real.sq_sqrt hYpos.le]
    change R ^ 2 * U ^ 2 = u ^ 2
    rw [← mul_pow, show R * U = u by dsimp [U]; field_simp [hR.ne']]
  have hu2 : u ^ 2 ≤ 9 * W ^ 2 := by
    have h := pow_le_pow_left₀ hu0 huW 2
    nlinarith only [h]
  have hscale : 1 / L ^ 2 ≤ P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hP _) hP4
  change additiveSquareEnergy Y u c ≤ _
  calc
    _ ≤ (Y - Y / 4) * (600 * U / L) ^ 2 := hIntegral
    _ ≤ Y * (600 * U / L) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 360000 * (Y * U ^ 2) * (1 / L ^ 2) := by ring
    _ ≤ 360000 * (9 * W ^ 2) * P ^ (-4 : ℤ) := by rw [hYU]; gcongr
    _ = _ := by ring

end LeanLab.KumchevLiu2007.P13
