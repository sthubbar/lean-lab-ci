import LeanLab.Halupczok2012.TwistedWindow831
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Perelli1996.Bad1122

/-!
The finite character expansion used in Perelli and Pintz 1993 page 46 display 12.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.CharacterWindow831

open Finset Split398aMajor Decomp398a
open LeanLab.Perelli1996.Bad1122
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF. Perelli and Pintz 1993 page 46 display 12. Class MEDIUM.
The additive remainder on a finite window equals the sum of the twisted remainders with
Gauss coefficients and the term from nonunits. -/
theorem character_window_expansion (W : Finset ℕ) (q a : ℕ) [NeZero q]
    (ha : a.Coprime q) (η : ℝ) :
    (∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * ((a : ℝ) / q + η))) -
        ((μ q : ℂ) / (q.totient : ℂ)) * ∑ n ∈ W, phase ((n : ℝ) * η) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          (∑ n ∈ W, ((Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ) * phase ((n : ℝ) * η)) +
        ∑ n ∈ W, if IsUnit (n : ZMod q) then 0 else
          (Λ n : ℂ) * phase ((n : ℝ) * ((a : ℝ) / q + η)) := by
  have ha' := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hc (n : ℕ) : ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod q) =
      if IsUnit (n : ZMod q) then (q.totient : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) else 0 := by
    split_ifs with hn
    · exact coeff_unit ha' hn
    · exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hn, mul_zero]
  have hδ : (∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * deltaChi χ) = (μ q : ℂ) := by
    rw [sum_eq_single 1]
    · simp [deltaChi, MulChar.one_apply ha', gaussSum_one']
    · intro χ _ hχ
      simp [deltaChi, hχ]
    · simp
  have hp (x : ℝ) : phase x = LeanLab.Perelli1996.Kernel.e x := by
    unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Perelli1996.Kernel.e
    push_cast
    ring_nf
  have he (n : ℕ) : phase ((n : ℝ) * ((a : ℝ) / q + η)) =
      ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) * phase ((n : ℝ) * η) := by
    simpa only [hp, Int.cast_natCast] using e_split q (a : ℤ) n η
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have hh (χ : DirichletCharacter ℂ q) :
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
        (((Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ) * phase ((n : ℝ) * η)) =
      (Λ n : ℂ) * phase ((n : ℝ) * η) *
        (χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod q)) -
        phase ((n : ℝ) * η) * (χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * deltaChi χ) := by ring
  simp_rw [hh]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, hc, hδ, he]
  split_ifs <;> field_simp <;> ring


open Finset Filter Split398aMajor Decomp398a
open LeanLab.Perelli1996.Bad1122
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF. Perelli and Pintz 1993 page 46 display 12. Class MEDIUM.
The short interval Siegel Walfisz estimate implies the first major arc remainder bound. -/
theorem a7_first_remainder (hSW : ShortSW) : A7Stmt := by
  intro ε A C hε hA hC
  let B := bigB ε A
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  obtain ⟨K, N0, hK, htw⟩ := twisted_window_phase hSW ε B (C + B) hε hB (by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    (log_rpow_le_eventually (C + 2) (show (0 : ℝ) < 7 / 12 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨K * (1 + 4 * Real.pi) + 4 * B, max (max N0 N1) (Real.exp 1), ?_⟩
  intro N Y q a η hN hlow hYN hq ha hη
  have hN0 : N0 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1' : N1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN2 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  let L := Real.log N
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith)).mpr hNe
  have hLp : 0 < L := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN2 (by linarith)).trans hlow
  have hY : 0 < Y := by linarith
  have hq1 := (mem_Icc.mp hq).1
  have hqL : (q : ℝ) ≤ L ^ B := (Nat.le_floor_iff (Real.rpow_nonneg hLp.le _)).mp (mem_Icc.mp hq).2
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have : NeZero q := ⟨by omega⟩
  have ha' := (mem_filter.mp ha).2
  let W := kRange (N - Y) Y
  let D := fun χ : DirichletCharacter ℂ q =>
    ∑ n ∈ W, ((Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ) * phase ((n : ℝ) * η)
  let E := K * Y * L ^ (-(C + B)) * (1 + 4 * Real.pi * Y * |η|)
  have hθ : Y * |η| ≤ L ^ (2 * B) := by
    have hη' := (abs_lt.mpr hη).le
    change |η| ≤ L ^ (2 * B) / ((q : ℝ) * Y) at hη'
    have hh := (le_div_iff₀ (mul_pos hq0 hY)).mp hη'
    calc
      _ ≤ (q : ℝ) * (Y * |η|) := le_mul_of_one_le_left (by positivity) hq'
      _ ≤ _ := by convert hh using 1; ring
  have hscale : 1 + 4 * Real.pi * Y * |η| ≤ (1 + 4 * Real.pi) * L ^ (2 * B) := by
    have h1 := Real.one_le_rpow hL (by positivity : 0 ≤ 2 * B)
    nlinarith [mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 4 * Real.pi)]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD (χ : DirichletCharacter ℂ q) : ‖D χ‖ ≤ E :=
    htw N Y q χ η hN0 hlow hYN hq1 hqL
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hGauss (χ : DirichletCharacter ℂ q) : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ L ^ B := by
    calc
      _ ≤ Real.sqrt q := gaussSum_norm_le χ⁻¹
      _ ≤ q := Real.sqrt_le_iff.mpr ⟨hq0.le, by nlinarith [sq_nonneg ((q : ℝ) - 1)]⟩
      _ ≤ _ := hqL
  have hchar : ‖(1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * D χ‖ ≤ L ^ B * E := by
    have hcnt : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      exact_mod_cast (Nat.card_eq_fintype_card (α := DirichletCharacter ℂ q)).symm.trans
        (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      _ ≤ (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * D χ‖ := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ (1 / (q.totient : ℝ)) * ∑ _χ : DirichletCharacter ℂ q, L ^ B * E := by
        gcongr with χ _
        rw [norm_mul, norm_mul]
        calc
          _ ≤ 1 * L ^ B * E := by
            gcongr
            · exact χ.norm_le_one _
            · exact hGauss χ
            · exact hD χ
          _ = _ := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hcnt]; field_simp
  have hce : L ^ B * E ≤ K * (1 + 4 * Real.pi) * (Y * L ^ (2 * B - C)) := by
    calc
      _ ≤ L ^ B * (K * Y * L ^ (-(C + B)) * ((1 + 4 * Real.pi) * L ^ (2 * B))) := by
        dsimp [E]; gcongr
      _ = _ := by
        have he : L ^ B * L ^ (-(C + B)) * L ^ (2 * B) = L ^ (2 * B - C) := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          ring
        rw [← he]
        ring
  have hn : ‖∑ n ∈ W, if IsUnit (n : ZMod q) then 0 else
      (Λ n : ℂ) * phase ((n : ℝ) * ((a : ℝ) / q + η))‖ ≤ 4 * B * (Y * L ^ (2 * B - C)) := by
    have hln : Real.log ((⌊N⌋₊ : ℝ) + 1) ≤ 2 * L := by
      have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ 2 * N := by linarith [Nat.floor_le (show 0 ≤ N by linarith)]
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : N ≠ 0)] at h3
      exact h3.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hlq : Real.log q ≤ B * L := by
      have hh := Real.log_le_log hq0 hqL
      rw [Real.log_rpow hLp] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hLp).trans (by linarith)) hB.le)
    have hsmall : L ^ 2 ≤ Y * L ^ (2 * B - C) := by
      have h0 : L ^ (C + 2) ≤ N ^ (7 / 12 : ℝ) := by simpa [L] using hN1 N hN1'
      have h1 : L ^ (C + 2) ≤ Y :=
        h0.trans ((Real.rpow_le_rpow_of_exponent_le hN2 (by linarith)).trans hlow)
      calc
        _ = L ^ (C + 2) * L ^ (-C) := by rw [← Real.rpow_add hLp, show C + 2 + -C = (2 : ℝ) by ring, Real.rpow_two]
        _ ≤ Y * L ^ (-C) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLp.le _)
        _ ≤ _ := by gcongr; linarith
    calc
      _ ≤ ∑ n ∈ W, if IsUnit (n : ZMod q) then 0 else Λ n := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        split_ifs <;> simp [Split398aMinor.norm_phase, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ n ∈ range (⌊N⌋₊ + 1), if IsUnit (n : ZMod q) then 0 else Λ n := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by split_ifs <;> positivity)
        intro n hn
        rw [mem_range, Nat.lt_succ_iff]
        apply Nat.le_floor
        have := (Fourier398.window_mem _ _ _).mp hn |>.2
        linarith
      _ ≤ 2 * Real.log q * Real.log ((⌊N⌋₊ : ℝ) + 1) := nonunit_vonMangoldt_le _ _
      _ ≤ 2 * (B * L) * (2 * L) := by
        have hn0 : 0 ≤ Real.log ((⌊N⌋₊ : ℝ) + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊N⌋₊ : ℝ) from Nat.cast_nonneg _])
        gcongr
      _ = 4 * B * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  unfold firstR firstPoly firstT
  rw [character_window_expansion W q a ha' η]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ K * (1 + 4 * Real.pi) * (Y * L ^ (2 * B - C)) + 4 * B * (Y * L ^ (2 * B - C)) :=
      add_le_add (hchar.trans hce) hn
    _ = _ := by change _ = (K * (1 + 4 * Real.pi) + 4 * B) * Y * L ^ (2 * B - C); ring

end LeanLab.Halupczok2012.CharacterWindow831
