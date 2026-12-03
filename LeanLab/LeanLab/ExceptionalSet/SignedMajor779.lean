import LeanLab.ExceptionalSet.CoprimeSelected750
import LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (R1)
open Decomp527a (divisorError)
open DQLeafCoprimeSelected (singSeries)
open DQLeafAbsentSelected (exp_neg_le_inv)
open DQDisplay21P0082 (Itilde twistedSing)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731 (ordinary_truncation_small731 prime_product_mv_remainder_of_steps731
  excWeight_hasSum731)

/-- P0082 pages 363 and 364, displays 20 and 21. A fixed lower margin
for the signed main term gives a positive multiple of X. The empty
Euler product is allowed. The truncation and short sum bounds come from
the proof of PrimeProduct750.caseIIb_major_lower_task750. AI wrote the Lean code. Goldbach is open. -/
theorem major_lower_of_signed_half (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
              1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
              ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
                -((m : ℝ) * singSeries m / 2) ≤ Itilde β P m * twistedSing χ m →
                c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := PrimeProduct750.selected_mvW_decay_task750 a ha
  obtain ⟨C, hC, hA⟩ := prime_product_mv_remainder_of_steps731
    LeanLab.ExceptionalSet.MVSealedTwins1129.mv_64_tilde_remainder_twin excWeight_hasSum731 a ha
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  let H := C * (B + B ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (s * cW / (96 * H)),
    lt_min (lt_min (by norm_num) hδw) (by positivity), ?_⟩
  intro δ hδ hd
  obtain ⟨⟨hd100, hdw⟩, hdwerr⟩ := by simpa only [lt_min_iff] using hd
  obtain ⟨XA, hA⟩ := hA δ hδ hd100
  obtain ⟨XW, hW⟩ := hW δ hδ hdw
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  refine ⟨s / 8, C, max (max XA XW) XT, by positivity, hC, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel hrz χ β hpr hsq hne hb0 hbcut hb1 hz m hmhalf hm hev hg hmargin
  have hX : 0 < X := by linarith
  have hXA : XA ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX₀
  have hXW : XW ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX₀
  have hXT : XT ≤ X := (le_max_right _ _).trans hX₀
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
  let _ : NeZero r := hrz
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
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hA := hA X hXA hX₁ r hr hrne hrP hsel hrz χ β hpr hsq hne hb0 hbcut hb1 hz m hm1 hm hev hg
  have hW := hW X hXW hX₁ r hrz hrP hsel χ β hpr hb0 hbcut hb1 hz
  let W := mvWtilde β P X χ
  let e := Real.exp (-cW / (6 * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcW.le) (by positivity))
  have hWterms := Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
    (by simpa only [one_mul] using hW)
  have hesmall : e ≤ 6 * δ / cW := by
    simpa only [e, neg_div, one_div_div] using exp_neg_le_inv (show 0 < cW / (6 * δ) by positivity)
  have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hdwerr
    rw [← mul_div_assoc, div_le_iff₀ hcW]
    nlinarith
  -- The polynomial truncation and the short sum remainder each use the same budget.
  have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
    calc
      _ ≤ C * M * ((B + B ^ 2 * 1) * X * (1 * e)) :=
        mul_le_mul_of_nonneg_left hWterms (by positivity)
      _ = X * M * (H * e) := by dsimp [H]; ring
      _ ≤ X * M * (H * (6 * δ / cW)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesmall hH.le) (by positivity)
      _ ≤ X * M * (s / 16) := mul_le_mul_of_nonneg_left hHsmall (by positivity)
      _ = _ := by ring
  have hTerr : C * (X ^ (1 + δ) / P) ≤ X * M * s / 16 := by
    refine (hT X hXT hX).trans ?_
    have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 16 * X by positivity)
    nlinarith
  have herr : |(R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)| ≤
      C * X * divisorError r P m + X * M * s / 8 :=
    hA.trans ((add_le_add (add_le_add le_rfl hTerr) hWerr).trans_eq (by ring))
  have hlo := (abs_le.mp herr).1
  have hXM := mul_le_mul_of_nonneg_left hM (mul_nonneg hs.le hX.le)
  linarith only [hlo, hmS, hXM, hmargin]

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
