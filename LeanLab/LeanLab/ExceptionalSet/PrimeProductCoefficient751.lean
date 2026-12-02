import LeanLab.ExceptionalSet.PrimeProductShortSums751
import LeanLab.ExceptionalSet.PrimeProductEuler731
import LeanLab.ExceptionalSet.PrimeProductExpansion731
import LeanLab.ExceptionalSet.PrimeProductRemainder731
import LeanLab.ExceptionalSet.PrimeProductWindow731
import LeanLab.ExceptionalSet.Wire1122Lemma55
import LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher

/-!
Brüdern and Perelli 1998, page 363, case ii b and displays 20 and 21.
The fixed strip controls the error against the two-thirds main-term margin.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PrimeProduct751

open Real Finset
open LeanLab.ExceptionalSet.U1539 (R1)
open LeanLab.ExceptionalSet.UpJ200
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (exp_neg_le_inv singularSeries)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731

set_option maxHeartbeats 500000 in
/-- P0082 page 363, displays 20 and 21. For an even frequency in
`(X/2, X]` sharing a factor with the selected conductor, a prime
greater than three dividing the conductor but not the frequency
gives a positive multiple of `X` after adding the explicit divisor error. -/
theorem coefficient_lower_fixed_strip (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) → SelectedRealZero a (X ^ (6 * δ)) r →
          ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
            (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
            c * X ≤ (R1 (X ^ (6 * δ)) X m).re + A * X * divisorError r (X ^ (6 * δ)) m := by
  obtain ⟨b₀, hb₀, hW⟩ := fixed_strip_fourier_remainder
  let b : ℝ := min a b₀
  have hb : 0 < b := lt_min ha hb₀
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := hW b hb (min_le_right _ _)
  have h55 := LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
  obtain ⟨C, hC, hA⟩ := prime_product_mv_remainder_of_steps731
    (mv_64_tilde_remainder_proved731 h55) excWeight_hasSum731 b hb
  have hOrd := Lemma2MVSplit.lemma2NoExcSmallDelta_of_walls h55 AbsentSelected732.absent_gallagher_43
  obtain ⟨cO, K, hcO, hK, δo, hδo, hOrd⟩ := hOrd b hb
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  let H := C * (B + B ^ 2)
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
  refine ⟨s / 8, C, by positivity, hC,
    max (max XA XW) (max (max XO XT) 16), ?_⟩
  intro X hXmin r hr hrP hsel m hmhalf hm hev hg hex
  set P := X ^ (6 * δ)
  obtain ⟨⟨hXA, hXW⟩, ⟨⟨hXO, hXT⟩, hX16⟩⟩ := by
    simpa only [max_le_iff] using hXmin
  have hX1 : 1 < X := by linarith
  have hX : 0 < X := by linarith
  have hP1 : 1 < P := Real.one_lt_rpow hX1 (by positivity)
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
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
    have hW := hW X hXW hX16 r hr hrne hrP hselb hrz χ β hpr hb0 hbcut hb1 hz
    set W := mvWtilde β P X χ
    let e := Real.exp (-(cW / (6 * δ)))
    have he : 0 ≤ e := (Real.exp_pos _).le
    have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hWterms : W * Real.sqrt X + W ^ 2 ≤ (B + B ^ 2) * X * e := by
      simpa only [one_mul, mul_one] using
        Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
          (by simpa only [one_mul] using hW)
    have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hdwerr
      rw [← mul_div_assoc, div_le_iff₀ hcW]
      nlinarith
    have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
      calc
        _ ≤ C * M * ((B + B ^ 2) * X * e) :=
          mul_le_mul_of_nonneg_left hWterms (by positivity)
        _ = (X * M) * (H * e) := by dsimp [H]; ring
        _ ≤ (X * M) * (H * (6 * δ / cW)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp cW hcW) hH.le) (by positivity)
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

end LeanLab.ExceptionalSet.PrimeProduct751
