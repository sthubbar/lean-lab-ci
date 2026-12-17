import LeanLab.LanguascoPintzZaccagnini2007.JutilaLeftLine864
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

namespace LeanLab.LPZ2007

open Complex Filter Set
open scoped Topology

noncomputable section

/-- The principal contour on a finite rectangle in Jutila page 53.
The cutoff difference removes the Gamma pole. The pole of the principal
L function is the only point that contributes to the rectangle integral.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_principal_rectangle864 (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re)
    (A B a b H : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : -1 < a)
    (hap : a < -s.re) (hb : 0 < b) (hH : |s.im| < H) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
    RectangleIntegral' F ((a : ℂ) - (H : ℂ) * I) ((b : ℂ) + (H : ℂ) * I) =
      residue F (-s) := by
  intro F
  let p := -s
  let z := (a : ℂ) - (H : ℂ) * I
  let w := (b : ℂ) + (H : ℂ) * I
  have hH₀ : 0 < H := (abs_nonneg _).trans_lt hH
  have ha₀ : a < 0 := hap.trans_le (neg_nonpos.mpr hs)
  have hab : a ≤ b := ha₀.le.trans hb.le
  have hHH : -H ≤ H := by linarith
  have hzre : z.re = a := by simp [z, mul_re]
  have hwre : w.re = b := by simp [w, mul_re]
  have hzim : z.im = -H := by simp [z, mul_im]
  have hwim : w.im = H := by simp [w, mul_im]
  have hRe : z.re ≤ w.re := by simpa only [hzre, hwre] using hab
  have hIm : z.im ≤ w.im := by simpa only [hzim, hwim] using hHH
  have hpre : p.re = -s.re := by simp [p]
  have hpim : p.im = -s.im := by simp [p]
  have hpRect : Rectangle z w ∈ 𝓝 p := by
    simp only [rectangle_mem_nhds_iff, hzre, hwre, hzim, hwim, uIoo_of_le hab,
      uIoo_of_le hHH, mem_reProdIm, mem_Ioo, hpre, hpim]
    obtain ⟨hl, hu⟩ := abs_lt.mp hH
    exact ⟨⟨hap, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h0Rect : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    simp only [rectangle_mem_nhds_iff, hzre, hwre, hzim, hwim, uIoo_of_le hab,
      uIoo_of_le hHH, mem_reProdIm, mem_Ioo, zero_re, zero_im]
    exact ⟨⟨ha₀, hb⟩, ⟨by linarith, hH₀⟩⟩
  let _ : NeZero (A : ℂ) := ⟨ofReal_ne_zero.mpr hA.ne'⟩
  let _ : NeZero (B : ℂ) := ⟨ofReal_ne_zero.mpr hB.ne'⟩
  let r (v : ℂ) := (B : ℂ) ^ v - (A : ℂ) ^ v
  have hr : Differentiable ℂ r :=
    (differentiable_const_cpow_of_neZero _).sub (differentiable_const_cpow_of_neZero _)
  obtain ⟨g, hg, hge, -⟩ := jutila_gamma_zero_regular864 r hr.differentiableOn (by simp [r])
  let G (v : ℂ) := DirichletCharacter.LFunctionTrivChar₁ q (1 + s + v) * g v
  have hG : DifferentiableOn ℂ G {v : ℂ | -1 < v.re} :=
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).comp
      (by fun_prop : Differentiable ℂ (fun v : ℂ => 1 + s + v))).differentiableOn.mul hg
  have hGmul (v : ℂ) (hv : v ≠ p) (h0 : v ≠ 0) : G v = (v - p) * F v := by
    have hne : 1 + s + v ≠ 1 := by dsimp [p] at hv; intro h; apply hv; linear_combination h
    dsimp [G, F, DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hne, hge v h0]
    dsimp [r, p]
    ring
  have hpU : p ∈ {v : ℂ | -1 < v.re} := by change -1 < p.re; rw [hpre]; linarith
  have hGU := (hG.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hpU)).continuousAt
  have hp0 : ∀ᶠ v in 𝓝[≠] p, v ≠ 0 := by
    by_cases h : p = 0
    · rw [h]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  have hres : residue F p = G p := by
    apply residue_eq_of_tendsto
    refine hGU.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hp0] with v hv hv₀
    exact hGmul v hv hv₀
  have hrect : Rectangle z w ⊆ {v : ℂ | -1 < v.re} := by
    intro v hv
    have hx := (mem_reProdIm.mp hv).1
    rw [hzre, hwre, uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  let Fhat (v : ℂ) := G v / (v - p)
  have hbdr : Set.EqOn F Fhat (RectangleBorder z w) := by
    intro v hv
    have hvp : v ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hpRect (h ▸ hv)
    have hv₀ : v ≠ 0 := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds h0Rect (h ▸ hv)
    change F v = G v / (v - p)
    rw [hGmul v hvp hv₀, mul_comm (v - p), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hvp)]
  rw [RectangleIntegral'_congr hbdr, show residue F (-s) = G p from hres]
  apply ResidueTheoremOnRectangleWithSimplePole hRe hIm hpRect
    ((Complex.differentiableOn_dslope hpRect).mpr (hG.mono hrect))
  intro v hv
  have hvp : v ≠ p := hv.2
  change G v / (v - p) - G p / (v - p) = dslope G p v
  rw [dslope_of_ne G hvp, slope_def_field, sub_div]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_principal_rectangle864
