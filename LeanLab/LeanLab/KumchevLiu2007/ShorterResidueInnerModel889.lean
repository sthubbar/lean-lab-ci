/-
Kumchev and Liu 2007, P0088 page 7 display 27.
The inner model is unchanged by shortening a block once its arcs
still contain the inner arcs with the same rational labels.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_H_residue_below_theta_leaves
import LeanLab.KumchevLiu2007.Eq33RouteF
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task889

open Filter Task556a BlockSplit628

/-- The residue length cap with theta margin one twelfth is eventually at
most the height of the window divided by the fourth power of the cutoff. -/
private theorem shorter_residue_discounted_window (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      windowY X ε ^ (3 / 4 : ℝ) ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Eq33RouteF.log_rpow_le_eventually (4 * B) ((7 / 12 + ε / 2) * (1 / 4)) 1
      (by positivity) one_pos] with X hX hpow
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX0 := zero_lt_one.trans hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL := Real.log_pos hX
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP4 : P ^ 4 ≤ Y ^ (1 / 4 : ℝ) := by
    have he : P ^ 4 = Real.log X ^ (4 * B) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL.le, mul_comm]
      norm_num
    rw [he]
    change Real.log X ^ (4 * B) ≤ (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    simpa only [one_mul] using hpow
  change Y ^ (3 / 4 : ℝ) ≤ Y * P ^ (-4 : ℤ)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
  calc
    _ ≤ Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hP4 (Real.rpow_nonneg hY.le _)
    _ = Y := by rw [← Real.rpow_add hY, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Display 27 on the shorter residue. Compare the inner smooth model with
its value at the reference length Y divided by the fourth power of P. -/
theorem shorter_residue_inner_model_tail (B ε : ℝ) (hB : 0 < B)
    (hεlo : 11 / 24 ≤ ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H < windowY X ε ^ (3 / 4 : ℝ) →
      ∀ n : ℕ,
        ‖termA X (windowY X ε) H (Real.log X ^ B) n -
          series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  have hε : 0 < ε := by linarith
  obtain ⟨C, S, hC, hterm⟩ := Task768e.leaf_termA_low_theta B hB ε hε hεhi
    (1 / 12) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteF.log_rpow_le_eventually (2 * B) (1 - ε) (1 / 4)
      (by linarith) (by norm_num))
  obtain ⟨U, hU⟩ := eventually_atTop.mp (shorter_residue_discounted_window B ε hε)
  have hmin : (2 : ℝ) ≤ max (max S T) (max U 3) :=
    (by norm_num : (2 : ℝ) ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, max (max S T) (max U 3), hC, hmin, ?_⟩
  intro X H hX hHlo hHhi n
  have hXS : S ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXT : T ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXU : U ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let Href := Y * P ^ (-4 : ℤ)
  have hXpos : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by positivity)
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr
    (Real.exp_one_lt_three.le.trans hX3)
  have hL : 0 < L := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := by linarith
  have hPpow (k : ℕ) : P ^ k = L ^ ((k : ℝ) * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hL.le, mul_comm]
  have hsmall : 4 * P ^ 2 ≤ H := by
    have ht := hT X hXT
    rw [hPpow, Nat.cast_ofNat]
    linarith
  have hdisc : P ^ (-4 : ℤ) = (P ^ (4 : ℕ))⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hHref : H ≤ Href := hHhi.le.trans (hU X hXU)
  have hK : 4 * P ^ 6 * P ^ (-4 : ℤ) ≤ H := by
    have heq : 4 * P ^ 6 * P ^ (-4 : ℤ) = 4 * P ^ 2 := by
      rw [hdisc]
      field_simp
    rwa [heq]
  have hKY : 4 * P ^ 6 ≤ Y :=
    (mul_le_mul_iff_left₀ (zpow_pos hP _)).mp (hK.trans hHref)
  obtain ⟨hd, hw, h0⟩ := BlockSplit628.widths_small hP1 le_rfl hKY hK hHref
  obtain ⟨hdr, hwr, h0r⟩ :=
    BlockSplit628.widths_small hP1 le_rfl hKY (hK.trans hHref) (le_refl Href)
  have hsame : termA X Y H P n = termA X Y Href P n := by
    rw [BlockSplit628.termA_eq_general X Y H P n hP1 hd hw h0,
      BlockSplit628.termA_eq_general X Y Href P n hP1 hdr hwr h0r]
  have hRefLo : Y ^ (2 / 3 + (1 / 12 : ℝ)) * P ^ (-4 : ℤ) ≤ Href := by
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hP.le _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (2 / 3 + 1 / 12 : ℝ) ≤ 1)
  have hRefHi : Href < X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) := by
    apply mul_lt_mul_of_pos_right _ (zpow_pos hP _)
    exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  change ‖termA X Y H P n - _‖ ≤ _
  rw [hsame]
  exact hterm X Href hXS hRefLo hRefHi le_rfl n

/-- The inner model part of the major arc mean square saves three times A
on the shorter residue with theta margin one twelfth. -/
theorem shorter_residue_inner_model_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧
        ∀ X H : ℝ, X0 ≤ X → X ^ (1 - ε) < H → H < windowY X ε ^ (3 / 4 : ℝ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termA X (windowY X ε) H (Real.log X ^ B) n -
              series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine ⟨6 * A, by linarith, ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨D, S, hD, _hS, hmodel⟩ := shorter_residue_inner_model_tail B ε
    (by linarith) hεlo hεhi
  refine ⟨2 * D ^ 2, max S 3, by positivity, (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_right _ _), ?_⟩
  intro X H hX hHlo hHhi
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let e (n : ℕ) := termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)
  have hY : 0 ≤ Y := Real.rpow_nonneg hXpos.le _
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr
    (Real.exp_one_lt_three.le.trans hX3)
  have hL : 0 < L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hH1 : 1 ≤ H :=
    (Real.one_le_rpow (by linarith) (by linarith : 0 ≤ 1 - ε)).trans hHlo.le
  have hcard : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hXpos.le]
    exact Task506aTask271a.interval_card_le hXpos.le hH1
  have hpower : (P ^ (-(1 / 4 : ℝ))) ^ 2 = L ^ (-B / 2) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast (Real.rpow_nonneg hL.le B), ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hpoint (n : ℕ) : ‖e n‖ ^ 2 ≤ D ^ 2 * Y / L ^ (3 * A) := by
    have h := hmodel X H ((le_max_left _ _).trans hX) hHlo hHhi n
    calc
      _ ≤ (D * Real.sqrt Y * P ^ (-(1 / 4 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = D ^ 2 * Y * L ^ (-B / 2) := by rw [mul_pow, mul_pow, Real.sq_sqrt hY, hpower]
      _ ≤ D ^ 2 * Y * L ^ (-(3 * A)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
      _ = _ := by rw [Real.rpow_neg hL.le, div_eq_mul_inv]
  change (∑ n ∈ intervalNumbers X H, ‖e n‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ _n ∈ intervalNumbers X H, D ^ 2 * Y / L ^ (3 * A) :=
      Finset.sum_le_sum (fun n _ => hpoint n)
    _ = ((intervalNumbers X H).card : ℝ) * (D ^ 2 * Y / L ^ (3 * A)) := by simp
    _ ≤ (2 * H) * (D ^ 2 * Y / L ^ (3 * A)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- Display 28 in the shorter residue reduces the sealed major mean square
to a joint mean-square estimate for the three remaining integrals. -/
theorem shorter_residue_major_mean_square_of_other_terms (A : ℝ) (hA : 2 ≤ A)
    (hrest : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          let Y := windowY X ε
          let P := Real.log X ^ B
          (∑ n ∈ intervalNumbers X H, ‖termB X Y H P n + termC X Y H P n + termD X Y H P n‖ ^ 2) ≤
            C * H * Y / Real.log X ^ (3 * A)) :
    type_of% (Task768r.leaf_low_H_residue_major_mean_square A hA) := by
  obtain ⟨Ba, hBa, ha⟩ := shorter_residue_inner_model_mean_square A hA
  obtain ⟨Br, hBr, hr⟩ := hrest
  refine ⟨max Ba Br, hBa.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨Ca, Xa, hCa, _, ha⟩ := ha B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η, hη, Cr, Xr, hCr, _, hr⟩ := hr B ((le_max_right _ _).trans hB) ε hεlo hεhi
  have hε : 0 < ε := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (shorter_residue_discounted_window B ε hε)
  refine ⟨min η (1 / 12), lt_min hη (by norm_num), 2 * Ca + 2 * Cr,
    max (max Xa Xr) (max T 3), by positivity,
    (by norm_num : (2 : ℝ) ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hHX hHY h718 hshort hθ
  have hXa : Xa ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXr : Xr ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXt : T ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hH34 : H < Y ^ (3 / 4 : ℝ) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_right η (1 / 12)]))
  have hHr : H < Y ^ (2 / 3 + η) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_left η (1 / 12)]))
  have hBpos : 0 < B := hBa.trans_le ((le_max_left _ _).trans hB)
  have hHpos : 0 < H := (Real.rpow_pos_of_pos (by linarith : 0 < X) _).trans hlo
  have hHdisc : H ≤ Y * P ^ (-4 : ℤ) := hH34.le.trans (hT X hXt)
  let f (n : ℕ) := termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)
  let g (n : ℕ) := termB X Y H P n + termC X Y H P n + termD X Y H P n
  have ha' := ha X H hXa hlo hH34
  have hr' := hr X H hXr hlo hHX hHY h718 hshort hHr
  have hEq (n : ℕ) : majorError X Y H P n = f n + g n := by
    dsimp only [f, g]
    simpa only [add_assoc] using Task768e.major_error_decomposition_pos hX3 hBpos hHpos hHdisc n
  show (∑ n ∈ intervalNumbers X H, ‖majorError X Y H P n‖ ^ 2) ≤ _
  simp_rw [hEq]
  have hbound := Task506aTask129b.mean_square_add (intervalNumbers X H) f g
  refine hbound.trans ?_
  calc
    _ ≤ 2 * (Ca * H * Y / Real.log X ^ (3 * A)) + 2 * (Cr * H * Y / Real.log X ^ (3 * A)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha' (by norm_num)) (mul_le_mul_of_nonneg_left hr' (by norm_num))
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task889
