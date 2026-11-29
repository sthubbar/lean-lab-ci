import LeanLab.ExceptionalSet.WeightedArc736
import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

/-!
Montgomery and Vaughan 1975, page 364.
Display 6.10 for the two exceptional character integrals.
https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset
open LeanLab.ExceptionalSet.U1539 (eC norm_eC)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (T)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde)

/-- A single Fourier phase at an integer frequency has period one. -/
private theorem eC_mul_periodic (k : ℤ) : Function.Periodic (fun x : ℝ => eC (x * k)) 1 := by
  intro x
  have he : eC (k : ℝ) = 1 := by
    unfold eC
    push_cast
    simpa only [mul_comm (k : ℂ)] using Complex.exp_int_mul_two_pi_mul_I k
  simp only
  rw [add_mul, one_mul, ← eC_add, he, mul_one]

/-- The signed exceptional character main term has the same reciprocal bound as the kernel. -/
private theorem norm_Ttilde_le (β P X x : ℝ) (hβ : β ≤ 1) (hx : x ≠ 0) (hhalf : |x| ≤ 1 / 2) :
    ‖Ttilde β P X x‖ ≤ 1 / (2 * |x|) := by
  let a := ⌊P⌋₊ + 1
  let L := ⌊X⌋₊ - ⌊P⌋₊
  have hset : Ioc ⌊P⌋₊ ⌊X⌋₊ = Ico a (⌊X⌋₊ + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico, a]
    omega
  unfold Ttilde
  rw [norm_neg, hset, Finset.sum_Ico_eq_sum_range]
  have hlength : ⌊X⌋₊ + 1 - a = L := by dsimp [a, L]; omega
  rw [hlength]
  simp only [← Complex.real_smul]
  exact norm_weighted_geometric_le β hβ a L (by dsimp [a]; omega) x hx hhalf

/-- The difference between the arc and full-period integrals for two power weights. -/
private theorem Ttilde_product_arc_error (β₁ β₂ P X d : ℝ) (n : ℕ)
    (h₁ : β₁ ≤ 1) (h₂ : β₂ ≤ 1) (hd : 0 < d) (hhalf : d ≤ 1 / 2) :
    ‖(∫ x in (-d)..d, Ttilde β₁ P X x * Ttilde β₂ P X x * eC (-(x * n))) -
       ∫ x in (0 : ℝ)..1, Ttilde β₁ P X x * Ttilde β₂ P X x * eC (-(x * n))‖ ≤ 1 / (2 * d) := by
  have hcont (β : ℝ) : Continuous (fun x => Ttilde β P X x) := by
    unfold Ttilde
    apply Continuous.neg
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (cont_eC (k : ℝ)))
  have hperiod (β : ℝ) : Function.Periodic (fun x => Ttilde β P X x) 1 := by
    intro x
    change -(∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (((k : ℝ) ^ (β - 1) : ℝ) : ℂ) *
      eC ((x + 1) * k)) = -(∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
        (((k : ℝ) ^ (β - 1) : ℝ) : ℂ) * eC (x * k))
    apply congrArg Neg.neg
    refine sum_congr rfl (fun k _ => ?_)
    rw [show eC ((x + 1) * k) = eC (x * k) by
      exact_mod_cast eC_mul_periodic (k : ℤ) x]
  have he : Function.Periodic (fun x : ℝ => eC (-(x * n))) 1 := by
    simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using eC_mul_periodic (-(n : ℤ))
  refine norm_arc_sub_period_le _ ((hcont β₁).mul (hcont β₂) |>.mul
    (by exact cont_eC (-(n : ℝ)) |>.congr (fun x => by rw [mul_neg])))
    ((hperiod β₁).mul (hperiod β₂) |>.mul he) hd hhalf ?_
  intro x hdx hx
  have hx0 : x ≠ 0 := by intro he; simp [he] at hdx; linarith
  change ‖Ttilde β₁ P X x * Ttilde β₂ P X x * eC (-(x * n))‖ ≤ _
  simp only [norm_mul, norm_eC, mul_one]
  calc
    _ ≤ (1 / (2 * |x|)) * (1 / (2 * |x|)) :=
      mul_le_mul (norm_Ttilde_le β₁ P X x h₁ hx0 hx) (norm_Ttilde_le β₂ P X x h₂ hx0 hx)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [one_div_mul_one_div]
      congr 1
      calc
        (2 * |x|) * (2 * |x|) = 4 * |x| ^ 2 := by ring
        _ = _ := by rw [sq_abs]

/-- The major-arc half width is at most one half for the cutoffs of display 6.10. -/
private theorem mv_arc_width (θ X : ℝ) (hθ : 0 < θ) (hθSmall : θ < 6 / 100)
    (hX : 4 ≤ X) (q : ℕ) (hq : 1 ≤ q) :
    0 < X ^ θ / ((q : ℝ) * X) ∧ X ^ θ / ((q : ℝ) * X) ≤ 1 / 2 := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hqX : X ≤ (q : ℝ) * X := by nlinarith
  refine ⟨by positivity, (div_le_div_of_nonneg_left (by positivity) hX0 hqX).trans ?_⟩
  rw [div_le_iff₀ hX0]
  have hs := Real.rpow_le_rpow_of_exponent_le hX1 (show θ ≤ 1 / 2 by linarith)
  rw [← Real.sqrt_eq_rpow] at hs
  have hsq : Real.sqrt X ≤ X / 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X - 4 by linarith)]
  linarith

/-- The arc integral of the square with the exceptional character weight. -/
theorem mv_610_tilde_sq_exact : type_of% @mv_610_tilde_sq := by
  refine ⟨1 / 2, by norm_num, fun θ hθ hθSmall => ⟨4, fun X hX β hβ q hq _ n _ _ => ?_⟩⟩
  let d := X ^ θ / ((q : ℝ) * X)
  obtain ⟨hd, hhalf⟩ := mv_arc_width θ X hθ hθSmall hX q hq
  unfold arcTt ItildeInt
  simp only [pow_two]
  refine (Ttilde_product_arc_error β β (X ^ θ) X d n hβ hβ hd hhalf).trans (le_of_eq ?_)
  have hx : 0 < X := by linarith
  dsimp [d]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx θ), ne_of_gt hx,
    (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℝ) ≠ 0)]

/-- The mixed arc integral with the ordinary and exceptional character weights. -/
theorem mv_610_tilde_cross_exact : type_of% @mv_610_tilde_cross := by
  refine ⟨1 / 2, by norm_num, fun θ hθ hθSmall => ⟨4, fun X hX β hβ q hq _ n _ _ => ?_⟩⟩
  let d := X ^ θ / ((q : ℝ) * X)
  obtain ⟨hd, hhalf⟩ := mv_arc_width θ X hθ hθSmall hX q hq
  have h1 (x : ℝ) : T (X ^ θ) X x = -Ttilde 1 (X ^ θ) X x := by
    simp [Ttilde, T_eq]
  unfold arcTTt Jtilde
  simp_rw [h1, neg_mul, intervalIntegral.integral_neg]
  have hneg (a b : ℂ) : ‖-a - -b‖ = ‖a - b‖ := by
    rw [show -a - -b = -(a - b) by abel, norm_neg]
  rw [hneg]
  refine (Ttilde_product_arc_error 1 β (X ^ θ) X d n le_rfl hβ hd hhalf).trans (le_of_eq ?_)
  have hx : 0 < X := by linarith
  dsimp [d]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx θ), ne_of_gt hx,
    (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℝ) ≠ 0)]

#print axioms eC_mul_periodic
#print axioms norm_Ttilde_le
#print axioms Ttilde_product_arc_error
#print axioms mv_arc_width

end LeanLab.ExceptionalSet.Task736
