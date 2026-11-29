import LeanLab.ExceptionalSet.SPLIT_leaf_prime_product_mv_short731
import LeanLab.ExceptionalSet.PrimeProductExpansion731
import LeanLab.ExceptionalSet.PrimeProductEuler731
import LeanLab.ExceptionalSet.PrimeProductWindow731

/-!
Brüdern and Perelli 1998, page 363, case ii b.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Real Finset Filter Topology
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (NoExceptionalReal exp_neg_le_inv singularSeries)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open Lemma3MVSplit (mvWtilde)
open Lemma2MVSplit (Lemma2NoExcSmallDelta)

set_option maxHeartbeats 500000 in
/-- P0082 page 363 displays 20 and 21. The selected prime product case
follows from the finite exceptional arc remainder, the short sums of
Lemma 4.3 in the exceptional case and the ordinary major arc expansion.
CONDITIONAL ON those three inputs. -/
theorem prime_product_selected_of_estimates731
    (hArc : type_of% @Lemma3MV617Integral.mv_64_tilde_remainder)
    (hShort : type_of% @leaf_prime_product_mv_short_sums731)
    (hOrd : Lemma2NoExcSmallDelta) :
    type_of% @Decomp559b.leaf_prime_product_selected := by
  intro γ hγ _ a ha
  obtain ⟨b₀, hb₀, hW⟩ := prime_product_mv_density_of_short731 hShort
  let b : ℝ := min a b₀
  have hb : 0 < b := lt_min ha hb₀
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := hW b hb (min_le_right _ _)
  obtain ⟨C, hC, hA⟩ := prime_product_mv_remainder_of_steps731 hArc excWeight_hasSum731 b hb
  obtain ⟨cO, K, hcO, hK, δo, hδo, hOrd⟩ := hOrd b hb
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  let H := C * (B + B ^ 2 * b) * b
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (min (min δo (s * cO / (48 * K))) (s * cW / (96 * H))),
    lt_min (lt_min (by norm_num) hδw) (lt_min (lt_min hδo (by positivity)) (by positivity)), ?_⟩
  intro δ hδ hd
  simp only [lt_min_iff] at hd
  obtain ⟨⟨hd100, hdw⟩, ⟨⟨hdo, hdoerr⟩, hdwerr⟩⟩ := hd
  obtain ⟨XA, hA⟩ := hA δ hδ hd100
  obtain ⟨XW, hW⟩ := hW δ hδ hdw
  obtain ⟨XO, hOrd⟩ := hOrd δ hδ hdo
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  let X₀ := max (max XA XW) (max (max XO XT) 2)
  refine ⟨1, one_pos, fun κ _ _ => ⟨s / 8, C, by positivity, hC, ?_⟩⟩
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF.eventually_ge_atTop X₀)
  refine ⟨N₀, fun N hN r hr hrP hsel j hj n hn hev hm hg hex => ?_⟩
  set X := F γ N
  set P := X ^ (6 * δ)
  have hthresholds := hN₀ N hN
  simp only [X₀, max_le_iff] at hthresholds
  obtain ⟨⟨hXA, hXW⟩, ⟨⟨hXO, hXT⟩, hX2⟩⟩ := hthresholds
  have hX1 : 1 < X := by linarith
  have hX : 0 < X := by linarith
  have hP1 : 1 < P := Real.one_lt_rpow hX1 (by positivity)
  have hPlog : 0 < Real.log P := Real.log_pos hP1
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
  set m := nu γ n + j
  have hmhalf : X / 2 < (m : ℝ) := by
    have hwin : X / 2 < (nu γ n : ℝ) := (Finset.mem_filter.mp hn).2.1
    rcases hj with h | h <;> rw [show m = nu γ n + j from rfl, h] <;> push_cast <;> linarith
  have hm0 : (0 : ℤ) < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm1 : 1 ≤ m := by omega
  let M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  have hφ : 0 < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m.toNat)
  have hM : 1 ≤ M := by
    change 1 ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ)
    rw [one_le_div hφ]
    exact_mod_cast Nat.totient_le m.toNat
  have hD : 0 ≤ divisorError r P m := Supply465.divisorError_nonneg r P m (Real.rpow_nonneg hX.le _)
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hexp (t : ℝ) (ht : 0 < t) : Real.exp (-(t / (6 * δ))) ≤ 6 * δ / t := by
    simpa only [one_div_div] using exp_neg_le_inv (show 0 < t / (6 * δ) by positivity)
  rcases restrict_selected_zero731 hP1 (min_le_left a b₀) hrne hsel with hO | hA'
  · have hmk : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0.le
    have hmR : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hmk
    have hmN : 1 ≤ m.toNat := by omega
    have hmNX : (m.toNat : ℝ) ≤ X := by
      rwa [hmR]
    have hE := hOrd X hXO hO m.toNat hmN hmNX
    have hlogEq : cO * Real.log X / Real.log P = cO / (6 * δ) := by
      rw [show P = X ^ (6 * δ) from rfl, Real.log_rpow hX]
      field_simp [(Real.log_pos hX1).ne', hδ.ne']
    rw [hlogEq] at hE
    have hKexp : K * Real.exp (-(cO / (6 * δ))) ≤ s / 8 := by
      refine (mul_le_mul_of_nonneg_left (hexp cO hcO) hK.le).trans ?_
      have h := (lt_div_iff₀ (by positivity : 0 < 48 * K)).mp hdoerr
      rw [← mul_div_assoc, div_le_iff₀ hcO]
      nlinarith
    have hE' : K * M * X * Real.exp (-(cO / (6 * δ))) ≤ X * M * s / 8 := by
      calc
        _ = (K * Real.exp (-(cO / (6 * δ)))) * (X * M) := by ring
        _ ≤ (s / 8) * (X * M) := mul_le_mul_of_nonneg_right hKexp (by positivity)
        _ = _ := by ring
    have hcoeff := (Complex.abs_re_le_norm
      (R1 P X (m.toNat : ℤ) - (((m.toNat : ℝ) * singularSeries m.toNat : ℝ) : ℂ))).trans
      (hE.trans hE')
    have hmain : singularSeries m.toNat = singSeries m := by
      rw [← Lemma3MV617Integral.singSeries_natCast, hmk]
    rw [Complex.sub_re, Complex.ofReal_re, hmk, hmR, hmain] at hcoeff
    have hneg := (abs_le.mp hcoeff).1
    have hM' : s / 8 * X ≤ X * M * s / 8 := by
      have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 8 * X by positivity)
      nlinarith
    have hCD : 0 ≤ C * X * divisorError r P m := by positivity
    have hU : 0 ≤ X * M * s / 8 := by positivity
    linarith only [hmS, hneg, hM', hCD, hU]
  · obtain ⟨hrz, χ, β, hpr, hsq, hne, hb0, hbcut, hb1, hz, hselb⟩ := hA'
    have hA := hA X hXA hX1 r hr hrne hrP hselb hrz χ β hpr hsq hne hb0 hbcut hb1 hz m hm1 hm hev hg
    have hW := hW X hXW hX1 r hr hrne hrP hselb hrz χ β hpr hsq hne hb0 hbcut hb1 hz
    set W := mvWtilde β P X χ
    let u := (1 - β) * Real.log P
    let e := Real.exp (-(cW / (6 * δ)))
    have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hb1.le) hPlog.le
    have hub : u ≤ b := by
      apply (le_div_iff₀ hPlog).mp
      linarith
    have he : 0 ≤ e := (Real.exp_pos _).le
    have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hWterms := Lemma3MVSplit.w_terms_le W B X u e b hB.le hX.le hu hub he he1 hW
    have hue : u * e ≤ b * (6 * δ / cW) :=
      mul_le_mul hub (hexp cW hcW) he hb.le
    have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hdwerr
      rw [← mul_div_assoc, div_le_iff₀ hcW]
      nlinarith
    have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
      calc
        _ ≤ C * M * ((B + B ^ 2 * b) * X * (u * e)) :=
          mul_le_mul_of_nonneg_left hWterms (by positivity)
        _ = (C * M * (B + B ^ 2 * b) * X) * (u * e) := by ring
        _ ≤ (C * M * (B + B ^ 2 * b) * X) * (b * (6 * δ / cW)) :=
          mul_le_mul_of_nonneg_left hue (by positivity)
        _ = (X * M) * (H * (6 * δ / cW)) := by dsimp [H]; ring
        _ ≤ (X * M) * (s / 16) := mul_le_mul_of_nonneg_left hHsmall (by positivity)
        _ = _ := by ring
    have hTerr : C * (X ^ (1 + δ) / P) ≤ X * M * s / 16 := by
      refine (hT X hXT hX).trans ?_
      have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 16 * X by positivity)
      nlinarith
    have h21 := DQDisplay21P0082.display21_third χ m hm0.ne' hev hex
    have hI := DQDisplay21P0082.Itilde_abs_le β P hb1.le m (by omega)
    have hIprod : |Itilde β P m * twistedSing χ m| ≤ (m : ℝ) * singSeries m / 3 := by
      rw [abs_mul]
      calc
        _ ≤ (m : ℝ) * (singSeries m / 3) :=
          mul_le_mul hI h21 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hA' : |(R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)| ≤
        C * X * divisorError r P m + X * M * s / 8 := by
      exact hA.trans ((add_le_add (add_le_add le_rfl hTerr) hWerr).trans_eq (by ring))
    exact DQCaseIIbP0082.combine_ii_b s C X M _ _ _ _ _ hs hX.le hM hA' hIprod hmS le_rfl

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
