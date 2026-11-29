import LeanLab.ExceptionalSet.WeightedArc737
import LeanLab.ExceptionalSet.CentralArc737
import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

/-! Both exceptional arc integrals in Montgomery and Vaughan page 364 display 6.10 tilde.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset U1539 UpJ200.Lemma2MV UpJ200.Lemma2MVSplit UpJ200.Lemma3MVSplit
open UpJ200.Lemma3MV617Integral

/-- Both completions in display 6.10 tilde hold with a common constant and a common cutoff. -/
theorem exceptional_arc_bounds : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTt β (X ^ θ) X q n - ItildeInt β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) ∧
        ‖arcTTt β (X ^ θ) X q n - Jtilde β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  refine ⟨1, one_pos, fun θ _ hθ => ⟨4, fun X hX β hβ q hq _ n _ _ => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hr : 0 < r := by dsimp [r, P]; positivity
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hP2 : P ^ 2 ≤ X := by
    calc P ^ 2 = X ^ (θ * 2) := (Real.rpow_mul_natCast hX0.le θ 2).symm
         _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
         _ = X := Real.rpow_one _
  have hhalf : r ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos (by linarith) hX0)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hqR hX0.le, sq_nonneg (P - 2)]
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  let W (b : ℝ) (x : ℝ) := ∑ m ∈ S, (((m : ℝ) ^ (b - 1) : ℝ) : ℂ) * eC (x * m)
  let E (x : ℝ) := eC (-(x * n))
  have period_e (k : ℤ) : Function.Periodic (fun x : ℝ => eC (x * k)) 1 := by
    intro x
    simp only [add_mul, one_mul, ← arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> push_cast <;> ring
    rw [hk, mul_one]
  have cW (b : ℝ) : Continuous (W b) :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (arc611_cont_eC _)
  have pW (b : ℝ) : Function.Periodic (W b) 1 := by
    intro x
    apply sum_congr rfl
    intro m _
    rw [show eC ((x + 1) * (m : ℝ)) = eC (x * m) by simpa using period_e (m : ℤ) x]
  have pE : Function.Periodic E 1 := by
    simpa [E] using period_e (-(n : ℤ))
  have cE : Continuous E := by simpa [E] using arc611_cont_eC (-(n : ℝ))
  have eunit (x : ℝ) : ‖E x‖ = 1 := by
    dsimp [E, eC]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((-(x * n) : ℝ) : ℂ)) =
        ((2 * Real.pi * -(x * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have bound (b d : ℝ) (hb : b ≤ 1) (hd : d ≤ 1) :
      ‖(∫ x in (-r)..r, W b x * W d x * E x) -
        ∫ x in (0 : ℝ)..1, W b x * W d x * E x‖ ≤ 1 * q * (X / P) := by
    have h := central_arc_error (fun x => W b x * W d x * E x)
      (((cW b).mul (cW d)).mul cE) (((pW b).mul (pW d)).mul pE) (fun x hx hx' => by
        rw [norm_mul, eunit, mul_one, norm_mul]
        have hh := mul_le_mul (weighted_arc_bound ⌊P⌋₊ ⌊X⌋₊ b x hb hx hx')
          (weighted_arc_bound ⌊P⌋₊ ⌊X⌋₊ d x hd hx hx') (norm_nonneg _) (by positivity)
        refine hh.trans_eq ?_
        rw [zpow_neg, zpow_two, ← sq, div_pow, mul_pow, sq_abs]
        ring) r hr hhalf
    refine h.trans ?_
    have hinv : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
    rw [hinv, one_mul]
    linarith [inv_pos.mpr hr, hinv]
  have ttilde (x : ℝ) : Ttilde β P X x = -W β x := rfl
  have tone (x : ℝ) : T P X x = W 1 x := by simp [T, W, S]
  constructor
  · simpa only [arcTt, ItildeInt, ttilde, sq, neg_mul_neg, r, E, P] using bound β β hβ hβ
  · change ‖arcTTt β P X q n - Jtilde β P X n‖ ≤ 1 * q * (X / P)
    simp only [arcTTt, Jtilde, ttilde, tone, mul_neg, neg_mul, intervalIntegral.integral_neg,
      neg_sub_neg]
    rw [norm_sub_rev]
    exact bound 1 β le_rfl hβ

end LeanLab.ExceptionalSet.Task737
