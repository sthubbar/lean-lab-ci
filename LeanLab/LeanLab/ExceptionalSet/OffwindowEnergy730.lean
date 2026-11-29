import LeanLab.ExceptionalSet.MiddleDamping730
import LeanLab.ExceptionalSet.EvenWindowEnergy730
import LeanLab.ExceptionalSet.NegativeArcEnergy730
import LeanLab.ExceptionalSet.OffwindowOddEnergy730
import LeanLab.ExceptionalSet.OffwindowHighTail730

/-!
The off window coefficient energy from the initial Hardy Littlewood mean square.
Bhowmik and Grimmelt page 13 display 3.8 remains an explicit arithmetic input.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open OfwHighMiddle (offwindow_middle_error_of_initial_energy)
open OfwHighTail (model_middle_energy)
open OfwModelNegative (offwindow_negative_model_energy)

private lemma generating_square_negative_coeff (X : ℝ) (M : ℕ) (n : ℤ) (hn : n < 0) :
    fourierCoeff (fun t => FX X M t ^ 2) n = 0 := by
  have hfun : (fun t => FX X M t ^ 2) = (fun t : AddCircle (1 : ℝ) =>
      ∑ a ∈ range (M + 1) ×ˢ range (M + 1),
        (aF X a.1 * aF X a.2) * fourier ((a.1 : ℤ) + (a.2 : ℤ)) t) := by
    ext t
    exact trig_sq (aF X) M t
  rw [hfun, fourierCoeff_sum_monomial]
  apply sum_eq_zero
  intro a _
  have hne : n ≠ (a.1 : ℤ) + (a.2 : ℤ) := by omega
  simp [hne]

set_option maxHeartbeats 1200000 in
/-- The full off window energy follows from the initial segment mean square in
Bhowmik and Grimmelt page 13 display 3.8 and the cut model coefficients in Pintz
and Althöfer page 8 display 4.14. -/
theorem arc_energy_offwindow_of_initial_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ)
    (henergy : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ range (N + 1),
        (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2)
        ≤ C * (N : ℝ) ^ (3 / 2 + 2 * Θ + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if n ∈ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then 0
        else ‖fourierCoeff
          (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨CN, hCN, XN, eN⟩ := offwindow_negative_model_energy Θ hΘ1 hΘ2 hZF ε hε hsublinear
  obtain ⟨CS, hCS, XS, eS⟩ := offwindow_odd_energy Θ hΘ1 hΘ2 hZF ε hε hsublinear
  obtain ⟨CE, hCE, XE, eE⟩ := offwindow_middle_error_of_initial_energy Θ ε hsublinear henergy
  obtain ⟨CM, hCM, XM, eM⟩ := model_middle_energy ε hε
  obtain ⟨CT, hCT, XT, eT⟩ := offwindow_high_tail_energy Θ hΘ1 hΘ2 hZF ε hε hsublinear
  refine ⟨CN + CS + (2 * CE + 2 * CM) + CT, by positivity, XN + XS + XE + XM + XT + 1, fun X hX => ?_⟩
  let S := ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let G : AddCircle (1 : ℝ) → ℂ := fun t => FX X (X ^ 2) t ^ 2
  let V := Vfun X X.sqrt X.sqrt
  let c := fourierCoeff (G - V)
  let D := fun n : ℤ => ‖c n‖ ^ 2
  let P := fun n : ℤ => (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)
  let mask (Q : ℤ → Prop) [DecidablePred Q] := fun n : ℤ => if Q n then D n else 0
  let low := mask (fun n => n < 0)
  let short := mask (fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S)
  let mid := mask P
  let tail := mask (fun n => ((X ^ 2 : ℕ) : ℤ) < n)
  let p := 3 / 2 + 2 * Θ + ε
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXX : (X : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by exact_mod_cast Nat.le_self_pow two_ne_zero X
  have hG : MemLp G 2 haarAddCircle := memLp_FX_sq (X : ℝ) (X ^ 2)
  have hV : MemLp V 2 haarAddCircle := memLp_Vfun hXpos _ _
  have hD := hG.sub hV
  have hDsum := (hasSum_sq_fourierCoeff (hD.toLp (G - V))).summable
  rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp hD)] at hDsum
  have hs (Q : ℤ → Prop) [DecidablePred Q] : Summable (mask Q) :=
    Summable.of_nonneg_of_le (fun n => by dsimp only [mask, D]; split_ifs <;> positivity)
      (fun n => by dsimp only [mask]; split_ifs <;> first | exact le_rfl | exact sq_nonneg _) hDsum
  have hc (n : ℤ) : c n = fourierCoeff G n - fourierCoeff V n := by
    have hneg : fourierCoeff (-V) = -fourierCoeff V := by
      ext k
      simpa only [neg_smul, one_smul, Pi.neg_apply] using fourierCoeff.const_smul (T := (1 : ℝ)) V (-1) k
    change fourierCoeff (G - V) n = _
    rw [sub_eq_add_neg G V, fourierCoeff.add (hG.integrable one_le_two) (hV.integrable one_le_two).neg,
      hneg, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  let R := fun n : ℤ => ((RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let M := fun n : ℤ => ((((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
    Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  have hcpos (n : ℤ) (hn0 : 0 ≤ n) (hn : n ≤ ((X ^ 2 : ℕ) : ℤ)) :
      c n = R n - fourierCoeff V n := by
    rw [hc]
    congr 1
    have hn' : n.toNat ≤ X ^ 2 := by omega
    conv_lhs => rw [← Int.toNat_of_nonneg hn0]
    exact fourierCoeff_FX_sq (X : ℝ) (X ^ 2) n.toNat hn'
  have hlow : (∑' n, low n) ≤ CN * (X : ℝ) ^ p := by
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (eN X (by omega))
    by_cases hn : n < 0
    · have hg : fourierCoeff G n = 0 := generating_square_negative_coeff (X : ℝ) (X ^ 2) n hn
      simp only [low, mask, D, hn, ite_true, hc, hg, zero_sub, norm_neg, V]
    · simp only [low, mask, ite_eq_right hn]
  have hshort : (∑' n, short n) ≤ CS * (X : ℝ) ^ p := by
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (eS X (by omega))
    change short n = if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S then
      ‖R n - fourierCoeff V n‖ ^ 2 else 0
    by_cases hn : 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S
    · simp only [short, mask, D, ite_eq_left hn, hcpos n hn.1 (hn.2.1.trans hXX)]
    · simp only [short, mask, ite_eq_right hn]
  have hmid : (∑' n, mid n) ≤ (2 * CE + 2 * CM) * (X : ℝ) ^ p := by
    let A := fun n : ℤ => if P n then ‖R n - M n‖ ^ 2 else 0
    let B := fun n : ℤ => if P n then ‖M n - fourierCoeff V n‖ ^ 2 else 0
    have hfinit (f : ℤ → ℝ) : Summable (fun n => if P n then f n else 0) :=
      summable_of_ne_finset_zero (s := Ioc (X : ℤ) (((X ^ 2 : ℕ) : ℤ)))
        (fun n hn => ite_eq_right (fun h => hn (mem_Ioc.mpr h)))
    have hab (n : ℤ) : mid n ≤ 2 * A n + 2 * B n := by
      by_cases hn : P n
      · simp only [mid, mask, D, A, B, ite_eq_left hn, hcpos n (by dsimp [P] at hn; omega) hn.2]
        have ht := norm_sub_le_norm_sub_add_norm_sub (R n) (M n) (fourierCoeff V n)
        refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
        simpa only [mul_add] using (add_sq_le (a := ‖R n - M n‖) (b := ‖M n - fourierCoeff V n‖))
      · simp only [mid, mask, A, B, ite_eq_right hn, mul_zero, add_zero, le_refl]
    have hsum := (hs P).tsum_le_tsum hab ((hfinit _).mul_left 2 |>.add ((hfinit _).mul_left 2))
    rw [((hfinit _).mul_left 2).tsum_add ((hfinit _).mul_left 2), tsum_mul_left, tsum_mul_left] at hsum
    have he : (∑' n, A n) ≤ CE * (X : ℝ) ^ p := by
      refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (eE X (by omega))
      change A n = (if P n then ((RΛ n.toNat -
        (if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
        Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0)
      by_cases hn : P n
      · simp only [A, R, M, ite_eq_left hn]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        congr 1
        ring
      · simp only [A, ite_eq_right hn]
    have hXp : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hpow := Real.rpow_le_rpow_of_exponent_le hXp (show (5 / 2 + ε : ℝ) ≤ p by dsimp [p]; linarith)
    have hm : (∑' n, B n) ≤ CM * (X : ℝ) ^ p :=
      (eM X (by omega)).trans (mul_le_mul_of_nonneg_left hpow hCM)
    exact hsum.trans (by linarith)
  have htail : (∑' n, tail n) ≤ CT * (X : ℝ) ^ p := eT X (by omega)
  have hS (n : ℤ) (hn : n ∈ S) : 0 ≤ n ∧ n ≤ (X : ℤ) := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    have hkX := mem_range.mp (mem_filter.mp hk).1
    omega
  have hpart (n : ℤ) : (if n ∈ S then 0 else D n) = low n + short n + mid n + tail n := by
    by_cases hn : n ∈ S
    · obtain ⟨h0, hXn⟩ := hS n hn
      have hnS : ¬(0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S) := fun h => h.2.2 hn
      have hnmid : ¬((X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) := fun h => (not_lt.mpr hXn) h.1
      simp only [low, short, mid, tail, mask, P, ite_eq_left hn, ite_eq_right (not_lt.mpr h0),
        ite_eq_right hnS, ite_eq_right hnmid, ite_eq_right (not_lt.mpr (hXn.trans hXX)), add_zero]
    · rw [ite_eq_right hn]
      dsimp only [low, short, mid, tail, mask, P]
      by_cases h0 : n < 0
      · have hnX : ¬(X : ℤ) < n := by omega
        have hshort0 : ¬(0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S) := fun h => (not_le.mpr h0) h.1
        have hmid0 : ¬((X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) := fun h => hnX h.1
        have ht0 : ¬((X ^ 2 : ℕ) : ℤ) < n := by omega
        simp only [ite_eq_left h0, ite_eq_right hshort0, ite_eq_right hmid0, ite_eq_right ht0, add_zero]
      · have hn0 : 0 ≤ n := not_lt.mp h0
        by_cases hnX : n ≤ (X : ℤ)
        · have hmid0 : ¬((X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) := fun h => (not_lt.mpr hnX) h.1
          have ht0 : ¬((X ^ 2 : ℕ) : ℤ) < n := not_lt.mpr (hnX.trans hXX)
          have hshort1 : 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S := ⟨hn0, hnX, hn⟩
          simp only [ite_eq_right h0, ite_eq_left hshort1, ite_eq_right hmid0, ite_eq_right ht0,
            zero_add, add_zero]
        · have hXn : (X : ℤ) < n := lt_of_not_ge hnX
          have hshort0 : ¬(0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ S) := fun h => hnX h.2.1
          by_cases hn2 : n ≤ ((X ^ 2 : ℕ) : ℤ)
          · have hmid1 : (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) := ⟨hXn, hn2⟩
            simp only [ite_eq_right h0, ite_eq_right hshort0, ite_eq_left hmid1,
              ite_eq_right (not_lt.mpr hn2), zero_add, add_zero]
          · have hmid0 : ¬((X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) := fun h => hn2 h.2
            simp only [ite_eq_right h0, ite_eq_right hshort0, ite_eq_right hmid0,
              ite_eq_left (lt_of_not_ge hn2), zero_add]
  change (∑' n, if n ∈ S then 0 else D n) ≤ _
  rw [tsum_congr hpart, ((hs _).add (hs _) |>.add (hs _)).tsum_add (hs _),
    ((hs _).add (hs _)).tsum_add (hs _), (hs _).tsum_add (hs _)]
  linarith

/-- The two frequency bounds give the integrated cut model energy by Parseval.
The initial mean square in Bhowmik and Grimmelt page 13 display 3.8 remains explicit. -/
theorem arc_energy_total_of_initial_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ)
    (henergy : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ range (N + 1),
        (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2)
        ≤ C * (N : ℝ) ^ (3 / 2 + 2 * Θ + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∫ t, ‖FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t‖ ^ 2
        ∂haarAddCircle) ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨Cw, hCw, Xw, hw⟩ := arc_energy_even_window_of_initial_energy Θ hΘ1 hΘ2 hZF ε hε hsublinear henergy
  obtain ⟨Co, hCo, Xo, ho⟩ := arc_energy_offwindow_of_initial_energy Θ hΘ1 hΘ2 hZF ε hε hsublinear henergy
  refine ⟨Cw + Co, add_nonneg hCw hCo, Xw + Xo + 1, fun X hX => ?_⟩
  calc
    _ ≤ _ := leaf_arc_energy_spectral Θ hΘ1 hΘ2 hZF ε hε hsublinear X (by omega)
    _ ≤ Cw * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) + Co * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
      add_le_add (hw X (by omega)) (ho X (by omega))
    _ = _ := (add_mul ..).symm

end LeanLab.ExceptionalSet.BG2026.Decomp522a

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.arc_energy_offwindow_of_initial_energy
#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.arc_energy_total_of_initial_energy
