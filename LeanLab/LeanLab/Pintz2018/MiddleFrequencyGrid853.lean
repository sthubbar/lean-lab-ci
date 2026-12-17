import LeanLab.Pintz2018.MiddleFrequencyCorners853
import LeanLab.Pintz2018.MiddleFrequencyCurvature853

/-!
# From checked rectangles to the Pintz middle frequency comparison

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open Set MiddleFrequencyArithmetic847

private theorem gridPoint_le {a b : ℤ} : gridPoint a ≤ gridPoint b ↔ a ≤ b := by
  unfold gridPoint
  rw [div_le_div_iff_of_pos_right (show (0 : ℝ) < (grid : ℝ) by norm_num [grid])]
  exact_mod_cast (Iff.rfl : a ≤ b ↔ a ≤ b)

private theorem chord_weight {l r x : ℝ} (hx : x ∈ Icc l r) :
    ∃ s ∈ Icc (0 : ℝ) 1, (1-s)*l+s*r = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have hxl : x = l := le_antisymm (hx.2.trans heq.ge) hx.1
    exact ⟨0, by norm_num, by simp [hxl]⟩
  · have hd := sub_pos.mpr hlt
    refine ⟨(x-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hx.2 _)⟩, ?_⟩
    field_simp
    ring

/-- A checked rectangle proves positivity of the regularized transform on its full real domain. -/
theorem deflated_positive_of_checkBox (kx kt l₀ r₀ b₀ t₀ : ℤ) (fuel : ℕ)
    (hcheck : checkBox kx kt fuel l₀ r₀ b₀ t₀ = true)
    (hl₀ : -640 ≤ l₀) (hr₀ : r₀ ≤ 6656) (hb₀ : 768 ≤ b₀) (ht₀ : t₀ ≤ 4096)
    (E : ℝ) (hE₀ : 0 ≤ E)
    (hE : ∀ x ∈ Icc (gridPoint l₀) (gridPoint r₀), ∀ v ∈ Icc (0 : ℝ) 2,
      Real.exp (-x*v) ≤ E)
    (hkx : E * (1024/5103) ≤ (kx : ℝ)/4) (hkt : E * (2816/6075) ≤ (kt : ℝ)/4)
    (x y : ℝ) (hx : x ∈ Icc (gridPoint l₀) (gridPoint r₀))
    (hy : y ∈ Icc (gridPoint b₀) (gridPoint t₀)) : 0 < deflatedTransform x y := by
  let P (l r b t : ℤ) := l₀ ≤ l → r ≤ r₀ → b₀ ≤ b → t ≤ t₀ →
    ∀ u ∈ Icc (gridPoint l) (gridPoint r), ∀ v ∈ Icc (gridPoint b) (gridPoint t),
      0 < deflatedTransform u v
  have corners (l r b t : ℤ) (hc : checkCorners kx kt l r b t = true) : P l r b t := by
    intro hl hr hb ht u hu v hv
    have hLR := hu.1.trans hu.2
    have hBT := hv.1.trans hv.2
    have hlr := gridPoint_le.mp hLR
    have hbt := gridPoint_le.mp hBT
    have hL : l ∈ Icc (-640 : ℤ) 6656 := ⟨hl₀.trans hl, hlr.trans (hr.trans hr₀)⟩
    have hR : r ∈ Icc (-640 : ℤ) 6656 := ⟨hL.1.trans hlr, hr.trans hr₀⟩
    have hB : b ∈ Icc (768 : ℤ) 4096 := ⟨hb₀.trans hb, hbt.trans (ht.trans ht₀)⟩
    have hT : t ∈ Icc (768 : ℤ) 4096 := ⟨hB.1.trans hbt, ht.trans ht₀⟩
    have hwide (q : ℝ) (hq : q ∈ Icc (gridPoint l) (gridPoint r)) :
        q ∈ Icc (gridPoint l₀) (gridPoint r₀) :=
      ⟨(gridPoint_le.mpr hl).trans hq.1, hq.2.trans (gridPoint_le.mpr hr)⟩
    obtain ⟨s, hs, hs_eq⟩ := chord_weight hu
    obtain ⟨w, hw, hw_eq⟩ := chord_weight hv
    let X := ((kx : ℝ)/4) * (gridPoint r - gridPoint l)^2 / 8
    let T := ((kt : ℝ)/4) * (gridPoint t - gridPoint b)^2 / 8
    have hXloss : (E * (1024/5103)) * (gridPoint r - gridPoint l)^2 / 8 ≤ X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkx (sq_nonneg _)) (by norm_num)
    have hTloss : (E * (2816/6075)) * (gridPoint t - gridPoint b)^2 / 8 ≤ T :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkt (sq_nonneg _)) (by norm_num)
    have hxLocal := deflated_real_chord (t := v) hLR hs hE₀
      (fun q hq => hE q (hwide q hq))
    rw [hs_eq] at hxLocal
    have htLocal (q : ℝ) (hq : q ∈ Icc (gridPoint l) (gridPoint r)) :=
      deflated_frequency_chord hBT hw (hE q (hwide q hq))
    have htLow := htLocal (gridPoint l) ⟨le_rfl, hLR⟩
    have htHigh := htLocal (gridPoint r) ⟨hLR, le_rfl⟩
    rw [hw_eq] at htLow htHigh
    have hLoss := (enclose_fraction (R := ℝ)
      (kx*(r-l)*(r-l) + kt*(t-b)*(t-b)) (32*grid*grid) (by norm_num [grid])).2
    apply checkCorners_positive (R := ℝ) kx kt l r b t hc s w X T
      (deflatedTransform (gridPoint l) v) (deflatedTransform (gridPoint r) v)
      (deflatedTransform (gridPoint l) (gridPoint b)) (deflatedTransform (gridPoint l) (gridPoint t))
      (deflatedTransform (gridPoint r) (gridPoint b)) (deflatedTransform (gridPoint r) (gridPoint t))
      (deflatedTransform u v) hs hw
      (htLow.trans (add_le_add le_rfl hTloss)) (htHigh.trans (add_le_add le_rfl hTloss))
      (hxLocal.trans (add_le_add le_rfl hXloss))
      (cornerEnclosure_sound l b hL hB).1 (cornerEnclosure_sound l t hL hT).1
      (cornerEnclosure_sound r b hR hB).1 (cornerEnclosure_sound r t hR hT).1
    have hEq : X + T =
        ((kx*(r-l)*(r-l) + kt*(t-b)*(t-b) : ℤ) : ℝ) / ((32*grid*grid : ℤ) : ℝ) := by
      simp [X, T, gridPoint, grid]
      ring
    rwa [hEq]
  have split_x (l r b t : ℤ) (hlo : P l ((l+r)/2) b t) (hhi : P ((l+r)/2) r b t) :
      P l r b t := by
    intro hl hr hb ht u hu v hv
    have hlr := gridPoint_le.mp (hu.1.trans hu.2)
    have hml : l ≤ (l+r)/2 := by omega
    have hmr : (l+r)/2 ≤ r := by omega
    rcases le_total u (gridPoint ((l+r)/2)) with h | h
    · exact hlo hl (hmr.trans hr) hb ht u ⟨hu.1, h⟩ v hv
    · exact hhi (hl.trans hml) hr hb ht u ⟨h, hu.2⟩ v hv
  have split_t (l r b t : ℤ) (hlo : P l r b ((b+t)/2)) (hhi : P l r ((b+t)/2) t) :
      P l r b t := by
    intro hl hr hb ht u hu v hv
    have hbt := gridPoint_le.mp (hv.1.trans hv.2)
    have hmb : b ≤ (b+t)/2 := by omega
    have hmt : (b+t)/2 ≤ t := by omega
    rcases le_total v (gridPoint ((b+t)/2)) with h | h
    · exact hlo hl hr hb (hmt.trans ht) u hu v ⟨hv.1, h⟩
    · exact hhi hl hr (hb.trans hmb) ht u hu v ⟨h, hv.2⟩
  exact checkBox_induction kx kt P corners split_x split_t fuel l₀ r₀ b₀ t₀ hcheck
    le_rfl le_rfl le_rfl le_rfl x hx y hy

/-- The left certificate covers all real coordinates from minus five quarters to zero. -/
theorem deflated_left_positive {x t : ℝ} (hx : x ∈ Icc (-(5/4 : ℝ)) 0)
    (ht : t ∈ Icc (3/2 : ℝ) 8) : 0 < deflatedTransform x t := by
  exact deflated_positive_of_checkBox 12 28 (-640) 0 768 4096 24 left_boxes
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 13 (by norm_num)
    (fun z hz v hv => left_exp_bound (by
      simpa only [show gridPoint (-640) = -(5/4 : ℝ) by norm_num [gridPoint, grid]] using hz.1) hv)
    (by norm_num) (by norm_num) x t (by
      simpa only [show gridPoint (-640) = -(5/4 : ℝ) by norm_num [gridPoint, grid],
        show gridPoint 0 = (0 : ℝ) by simp [gridPoint]] using hx)
    (by
      simpa only [show gridPoint 768 = (3/2 : ℝ) by norm_num [gridPoint, grid],
        show gridPoint 4096 = (8 : ℝ) by norm_num [gridPoint, grid]] using ht)

/-- The right certificate covers all real coordinates from zero to thirteen. -/
theorem deflated_right_positive {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 13)
    (ht : t ∈ Icc (3/2 : ℝ) 8) : 0 < deflatedTransform x t := by
  refine deflated_positive_of_checkBox 1 2 0 6656 768 4096 24 right_boxes
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num) ?_
    (by norm_num) (by norm_num) x t (by
      simpa only [show gridPoint 0 = (0 : ℝ) by simp [gridPoint],
        show gridPoint 6656 = (13 : ℝ) by norm_num [gridPoint, grid]] using hx)
    (by
      simpa only [show gridPoint 768 = (3/2 : ℝ) by norm_num [gridPoint, grid],
        show gridPoint 4096 = (8 : ℝ) by norm_num [gridPoint, grid]] using ht)
  intro z hz v hv
  have hz₀ : 0 ≤ z := by simpa [gridPoint] using hz.1
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz₀) hv.1)

private theorem V_abs_frequency (x t : ℝ) : V x |t| = V x t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, V_neg_frequency]

private theorem frequency_mem_grid (t : ℝ) (h₁ : Real.pi / 2 < |t|) (h₂ : |t| < 8) :
    |t| ∈ Set.Icc (3 / 2 : ℝ) 8 :=
  ⟨by linarith [Real.pi_gt_three], h₂.le⟩

/-- The checked middle-frequency box gives the normalized comparison through zero. -/
theorem middle_frequency_compare (x y t : ℝ) (hx : x ∈ Icc (-(5 / 4 : ℝ)) 0)
    (hy : y ∈ Icc (0 : ℝ) 13) (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    V x t / GR x ≤ V y t / GR y := by
  have ht := frequency_mem_grid t ht1 ht8
  have hleft := mul_nonpos_of_nonpos_of_nonneg hx.2 (deflated_left_positive hx ht).le
  have hright := mul_nonneg hy.1 (deflated_right_positive hy ht).le
  rw [mul_deflatedTransform, V_abs_frequency, V_abs_frequency] at hleft hright
  calc
    _ ≤ V 0 t / GR 0 := by
      apply (div_le_div_iff₀ (GR_pos x) (GR_pos 0)).mpr
      rw [GR_zero]
      linarith only [hleft]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (GR_pos 0) (GR_pos y)).mpr
      rw [GR_zero]
      linarith only [hright]

end LeanLab.Pintz2018.MiddleFrequency853
