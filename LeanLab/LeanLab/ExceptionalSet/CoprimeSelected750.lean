import LeanLab.ExceptionalSet.PrimeProductSelected750
import LeanLab.ExceptionalSet.BPLemma3From71
import LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3
import LeanLab.ExceptionalSet.UpJ200.Decomp527a
import LeanLab.ExceptionalSet.DivisorErrorSupply722

/-!
Brüdern and Perelli 1998, page 363, case ii a.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

open Real Finset Filter Topology
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError selected_totient_small652)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open DQLeafAbsentSelected (exp_neg_le_inv)
open DQLeafCoprimeSelected (singSeries combine_ii_a)
open DQDisplay21P0082 (Itilde twistedSing)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731 (ordinary_truncation_small731)

/-- P0082 page 363 case ii a. The absolute short sum saving also
suffices when the even frequency is coprime to the selected conductor.
The conductor ratio is small at large cutoffs. -/
theorem caseIIa_major_lower_task750 (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → r ≠ 1 → Int.gcd m r = 1 →
              c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := selected_mvW_decay_task750 a ha
  obtain ⟨C, hC, hArc⟩ := BPLemma3From71.expansion_with_mv_error_proved a ha
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  obtain ⟨Pᵣ, _, hRatio⟩ := selected_totient_small652 a (s / (8 * (C + 1))) ha (by positivity)
  let H := C * (B + B ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (s * cW / (96 * H)),
    lt_min (lt_min (by norm_num) hδw) (by positivity), ?_⟩
  intro δ hδ hδs
  obtain ⟨⟨hδ100, hδW⟩, hδH⟩ := by simpa only [lt_min_iff] using hδs
  have hθ : 0 < 6 * δ := by positivity
  obtain ⟨P₀, hArc⟩ := hArc (6 * δ) hθ (by linarith)
  obtain ⟨XW, hW⟩ := hW δ hδ hδW
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  obtain ⟨XP, hXP⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hθ).eventually_ge_atTop (max P₀ Pᵣ))
  refine ⟨s / 4, C, max (max XW XT) XP, by positivity, hC, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel m hmhalf hm hev hrne hg
  have hX : 0 < X := by linarith
  have hXP' : XP ≤ X := (le_max_right _ _).trans hX₀
  obtain ⟨hP₀, hPᵣ⟩ := max_le_iff.mp (hXP X hXP')
  have hXW : XW ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX₀
  have hXT : XT ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX₀
  obtain ⟨hrz, χ, β, hpr, hsq, hne, hb0, hbcut, hb1, hz, _⟩ :=
    Or.resolve_left hsel (fun h => hrne h.1)
  let _ : NeZero r := hrz
  have hm0 : (0 : ℤ) < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm1 : 1 ≤ m := by omega
  let M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  let ρ := (r : ℝ) / (r.totient : ℝ) ^ 2
  have hφ : 0 < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m.toNat)
  have hM : 1 ≤ M := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le m.toNat)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hA := hArc X hX hP₀ r hr hrne hrP hsel hrz χ β hpr hsq hne hbcut hb1 hz m hm1 hm hev
  rw [show (6 * δ) / 6 = δ by ring] at hA
  let W := mvWtilde β P X χ
  let e := Real.exp (-cW / (6 * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcW.le) (by positivity))
  have hWnorm := hW X hXW hX₁ r hrz hrP hsel χ β hpr hb0 hbcut hb1 hz
  have hWterms := Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
    (by simpa only [one_mul] using hWnorm)
  have hesmall : e ≤ 6 * δ / cW := by
    simpa only [e, neg_div, one_div_div] using exp_neg_le_inv (show 0 < cW / (6 * δ) by positivity)
  have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hδH
    rw [← mul_div_assoc, div_le_iff₀ hcW]
    nlinarith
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
  have hK : ‖χ (m : ZMod r)‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ (m : ZMod r)) 2
  have hCross : C * X * ‖χ (m : ZMod r)‖ ^ 2 * r / (r.totient : ℝ) ^ 2 * M ≤ C * X * M * ρ := by
    calc
      _ = C * X * M * ρ * ‖χ (m : ZMod r)‖ ^ 2 := by dsimp [ρ]; ring
      _ ≤ C * X * M * ρ * 1 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := mul_one _
  have hI := DQDisplay21P0082.Itilde_abs_le β P hb1.le m hm0.le
  have hSing := CaseIIaFromLemma3.twistedSing_abs_le_coprime hr χ m hm1 hg
  have hTwist : |Itilde β P m * twistedSing χ m| ≤ X * M * ρ := by
    rw [abs_mul]
    calc
      _ ≤ (m : ℝ) * (ρ * M) := mul_le_mul hI hSing (abs_nonneg _) (by positivity)
      _ ≤ X * (ρ * M) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  have hsmall : (C + 1) * X * M * ρ ≤ X * M * s / 8 := by
    have ht := (hRatio P hPᵣ r hsel).resolve_left hrne
    change ρ ≤ s / (8 * (C + 1)) at ht
    calc
      _ ≤ (C + 1) * X * M * (s / (8 * (C + 1))) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  have hbound : |(R1 P X m).re - (m : ℝ) * singSeries m| ≤
      C * X * divisorError r P m + (C + 1) * X * M * ρ + X * M * s / 8 := by
    have hsplit : (R1 P X m).re - (m : ℝ) * singSeries m =
        ((R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)) +
          Itilde β P m * twistedSing χ m := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hA, hWerr, hTerr, hCross, hTwist])
  exact combine_ii_a s C X M _ _ _ _ _ hs hX.le hM hbound hmS hsmall le_rfl

/-- P0082 page 363 case ii a. The window specialization supplies the
type of the existing selected coprime declaration. -/
theorem leaf_coprime_selected_task750 : type_of% @Decomp559b.leaf_coprime_selected := by
  intro γ h1 _ a ha
  obtain ⟨δ₀, hδ₀, hcase⟩ := caseIIa_major_lower_task750 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨c, A, X₀, hc, hA, hbound⟩ := hcase δ hδ hδsmall
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨1, one_pos, fun _ _ _ => ⟨c, A, hc, hA, N₀, ?_⟩⟩
  intro N hN r hr hrP hsel j hj n hn hev hm hrne hg
  obtain ⟨hX₀, hX₂⟩ := max_le_iff.mp (hN₀ N hN)
  have hfloor := (Finset.mem_filter.mp hn).2.1
  have hmlo : F γ N / 2 < ((nu γ n + j : ℤ) : ℝ) := by
    rcases hj with rfl | rfl
    · simpa only [add_zero] using hfloor
    · push_cast
      linarith
  exact hbound (F γ N) hX₀ (by linarith) r hr hrP hsel _ hmlo hm hev hrne hg

/-- P0082 page 363 case ii a and page 359 displays 14 and 15.
The coprime divisor envelope tends uniformly to zero in the upper half
window. It can be absorbed into the positive main term. -/
theorem caseIIa_window_lower_task750 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let X := F γ N
        let P := X ^ (6 * δ)
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → r ≠ 1 → Int.gcd m r = 1 →
            c * X ≤ (R1 P X m).re := by
  obtain ⟨δ₁, hδ₁, hcase⟩ := caseIIa_major_lower_task750 a ha
  refine ⟨min δ₁ (1 / 100), lt_min hδ₁ (by norm_num), fun δ hδ hδs => ?_⟩
  obtain ⟨hδcase, hδerror⟩ := lt_min_iff.mp hδs
  obtain ⟨c, A, X₀, hc, hA, hbound⟩ := hcase δ hδ hδcase
  obtain ⟨ND, hD⟩ := Decomp559b.leaf_even_divisor_error_vanishes_of_leaves γ h1 h2
    (c / (2 * A)) (by positivity) δ hδ hδerror
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨NX, hNX⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨c / 2, by positivity, max ND NX, ?_⟩
  intro N hN X P r hr hrP hsel m hmlo hmhi hev hrne hg
  obtain ⟨hND, hNX'⟩ := max_le_iff.mp hN
  obtain ⟨hX₀, hX₂⟩ := max_le_iff.mp (hNX N hNX')
  change X₀ ≤ X at hX₀
  change 2 ≤ X at hX₂
  have hXone : 1 < X := by linarith
  have hX : 0 ≤ X := by linarith
  have hb := hbound X hX₀ hXone r hr hrP hsel m hmlo hmhi hev hrne hg
  have hDsmall := hD N hND r hr hrP m hmlo hmhi hg
  have herror : A * X * divisorError r P m ≤ c / 2 * X := by
    calc
      _ ≤ A * X * (c / (2 * A)) :=
        mul_le_mul_of_nonneg_left hDsmall (mul_nonneg hA.le hX)
      _ = _ := by field_simp
  linarith only [hb, herror]
/-- P0082 page 363 cases ii a to ii c. A selected conductor with gcd
below one twenty-fourth of the conductor gives a fixed positive lower
bound up to the explicit divisor envelope. -/
theorem selected_small_gcd_major_lower_task750 (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m →
              (Int.gcd m r : ℝ) < (r : ℝ) / 24 →
              c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨δ₁, hδ₁, ha'⟩ := caseIIa_major_lower_task750 a ha
  obtain ⟨δ₂, hδ₂, hb⟩ := caseIIb_major_lower_task750 a ha
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδs => ?_⟩
  obtain ⟨hδa, hδb⟩ := lt_min_iff.mp hδs
  obtain ⟨ca, Aa, Xa, hca, hAa, ha'⟩ := ha' δ hδ hδa
  obtain ⟨cb, Ab, Xb, hcb, hAb, hb⟩ := hb δ hδ hδb
  refine ⟨min ca cb, max Aa Ab, max Xa Xb, lt_min hca hcb, lt_max_of_lt_left hAa, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel m hmlo hmhi hev hg
  obtain ⟨hXa, hXb⟩ := max_le_iff.mp hX₀
  have hX : 0 ≤ X := by linarith
  have hP : 0 ≤ P := Real.rpow_nonneg hX _
  have hD : 0 ≤ divisorError r P m := Decomp527a.divisorError_nonneg r P m hP
  have hlift {c A : ℝ} (hc : min ca cb ≤ c) (hA : A ≤ max Aa Ab)
      (hbound : c * X ≤ (R1 P X m).re + A * X * divisorError r P m) :
      min ca cb * X ≤ (R1 P X m).re + max Aa Ab * X * divisorError r P m := by
    refine (mul_le_mul_of_nonneg_right hc hX).trans (hbound.trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hX) hD)
  have hrne : r ≠ 1 := by
    intro he
    subst r
    norm_num at hg
  by_cases hg1 : Int.gcd m r = 1
  · exact hlift (min_le_left _ _) (le_max_left _ _)
      (ha' X hXa hX₁ r hr hrP hsel m hmlo hmhi hev hrne hg1)
  have hgpos : 0 < Int.gcd m r := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_pos_of_pos_right m.natAbs (by omega : 0 < r)
  have hg2 : 1 < Int.gcd m r := by omega
  obtain ⟨hrz, χ, hpr, hsq, hne⟩ := (Decomp559b.selected_shape a P r hsel).resolve_left hrne
  let _ : NeZero r := hrz
  obtain ⟨k, u, hru, hk, hu, hsqf⟩ := Decomp527a.real_primitive_conductor r χ hpr hsq hne
  have hp : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m := by
    by_contra hnone
    exact (not_le_of_gt hg) (Decomp527a.empty_product_large_gcd r k u m hru hk hu hsqf hnone)
  exact hlift (min_le_right _ _) (le_max_right _ _)
    (hb X hXb hX₁ r hr hrP hsel m hmlo hmhi hev hg2 hp)

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct750
