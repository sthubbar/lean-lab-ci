/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TernaryFourier

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The normalized Fourier inversion used in Green and Tao, page 161,
display 5.2, with the negative exponent convention for the transform. -/
theorem normalized_fourier_inversion {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) :
    f x = ∑ ξ, normalizedDFT f ξ * ZMod.stdAddChar (x * ξ) := by
  have h := congrFun (ZMod.dft_dft f) (-x)
  simp only [neg_neg, smul_eq_mul] at h
  have hc : (N : ℂ) ≠ 0 := NeZero.ne _
  calc
    _ = (N : ℂ)⁻¹ * ZMod.dft (ZMod.dft f) (-x) := by rw [h]; field_simp
    _ = _ := by
      rw [ZMod.dft_apply, mul_sum]
      apply sum_congr rfl
      intro ξ _
      simp only [mul_neg, neg_neg, smul_eq_mul, normalizedDFT]
      rw [mul_comm ξ x]; ring

/-- The Fourier identity for the three term progression count, Green and Tao,
page 164, before display 5.16. The middle frequency is minus twice the outer frequency. -/
theorem progression_count_fourier {N : ℕ} [NeZero N] (f g h : ZMod N → ℂ) :
    (N : ℂ)⁻¹ ^ 2 * ∑ p : ZMod N × ZMod N, f (p.1-p.2) * g p.1 * h (p.1+p.2) =
      ∑ ξ, normalizedDFT f ξ * normalizedDFT h ξ * normalizedDFT g (-(2*ξ)) := by
  have reindex (b : ZMod N) :
      (∑ d, f (b-d) * g b * h (b+d)) =
        g b * ∑ y, f y * h (2*b-y) := by
    rw [mul_sum]
    apply Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.addRight b))
    intro d
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, add_comm (-d) b, ← sub_eq_add_neg]
    rw [show 2*b-(b-d) = b+d by ring]
    ring
  have dot (ξ : ZMod N) : (N : ℂ)⁻¹ * ∑ b, g b * ZMod.stdAddChar (2*b*ξ) =
      normalizedDFT g (-(2*ξ)) := by
    simp only [normalizedDFT, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg]
    congr 1
    apply sum_congr rfl
    intro b _
    rw [show 2*b*ξ = b*(2*ξ) by ring,mul_comm]
  calc
    _ = (N : ℂ)⁻¹ * ∑ b, g b * cyclicConv f h (2*b) := by
      rw [Fintype.sum_prod_type]
      simp_rw [reindex]
      unfold cyclicConv
      simp only [sq, mul_assoc, mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro y _
      ring
    _ = (N : ℂ)⁻¹ * ∑ b, ∑ ξ, (normalizedDFT f ξ * normalizedDFT h ξ) *
        (g b * ZMod.stdAddChar (2*b*ξ)) := by
      congr 1
      apply sum_congr rfl
      intro b _
      rw [normalized_fourier_inversion (cyclicConv f h),mul_sum]
      apply sum_congr rfl
      intro ξ _
      rw [normalizedDFT_conv]; ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro ξ _
      rw [← mul_sum,← dot]; ring

/-- Green and Tao, page 164, display 5.16 at exponent five halves.
A uniformly small Fourier perturbation changes the progression count by at
most nine times the moment bound times the square root of twice the error. -/
theorem progression_spectrum_error {G : Type*} [Fintype G] (σ : G ≃ G) (F V : G → ℂ)
    {e K : ℝ} (he : 0 ≤ e) (hK : ∑ x, ‖F x‖^((5:ℝ)/2) ≤ K)
    (hV : ∀ x, ‖V x‖ ≤ ‖F x‖) (hd : ∀ x, ‖F x - V x‖ ≤ e) :
    ‖∑ x, F x ^ 2 * F (σ x) - ∑ x, V x ^ 2 * V (σ x)‖ ≤
      9 * Real.sqrt (2*e) * K := by
  let A := fun x => ‖F x‖
  let s := Real.sqrt (2*e)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff (x) : ‖F x - V x‖ ≤ s * Real.sqrt (A x) := by
    have hb : ‖F x - V x‖ ≤ 2 * A x := (norm_sub_le _ _).trans (by dsimp [A]; linarith [hV x])
    have hprod := mul_le_mul (hd x) hb (norm_nonneg _) he
    have hroot := Real.sq_sqrt (show 0 ≤ 2*e by positivity)
    have hroot' := Real.sq_sqrt (norm_nonneg (F x))
    have heq : (s * Real.sqrt (A x))^2 = 2*e*A x := by
      rw [mul_pow,hroot',show s^2 = 2*e from hroot]
    nlinarith [mul_nonneg hs (Real.sqrt_nonneg (A x))]
  let q := (5:ℝ)/2
  let B := fun x => A x^q + A x^q + A (σ x)^q
  have hpoint (x) : ‖F x^2 * F (σ x) - V x^2 * V (σ x)‖ ≤ 3*s*B x := by
    let y := σ x
    have h1 : Real.sqrt (A x) * A x * A y ≤ B x :=
      ternary_moment_product _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    have h2 : Real.sqrt (A y) * A x * A x ≤ B x := by
      dsimp [B,y,q]
      linarith [ternary_moment_product (A (σ x)) (A x) (A x) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)]
    have hv2 : ‖V x‖^2 ≤ A x^2 := pow_le_pow_left₀ (norm_nonneg _) (hV x) _
    have hp : ‖F x + V x‖ ≤ 2*A x := (norm_add_le _ _).trans (by dsimp [A]; linarith [hV x])
    change ‖F x^2*F y-V x^2*V y‖ ≤ _
    rw [show F x^2*F y-V x^2*V y = (F x-V x)*(F x+V x)*F y + V x^2*(F y-V y) by ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (s*Real.sqrt (A x))*(2*A x)*A y + (A x)^2*(s*Real.sqrt (A y)) := by
        simp only [norm_mul,norm_pow]
        gcongr
        · exact hdiff x
        · exact hdiff y
      _ = 2*s*(Real.sqrt (A x)*A x*A y) + s*(Real.sqrt (A y)*A x*A x) := by ring
      _ ≤ 2*s*B x + s*B x := by gcongr
      _ = _ := by ring
  rw [← sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ x, 3*s*B x := sum_le_sum fun x _ => hpoint x
    _ = 3*s*(∑ x, A x^q + ∑ x, A x^q + ∑ x, A (σ x)^q) := by
      rw [← mul_sum]; simp only [B,sum_add_distrib]
    _ ≤ 3*s*(K+K+K) := by
      rw [show ∑ x, A (σ x)^q = ∑ x, A x^q from Equiv.sum_comp σ (fun x => A x^q)]
      gcongr
    _ = _ := by dsimp [s]; ring

/-- Green and Tao, page 163, after display 5.11. Smoothing a majorant twice
costs its uniform Fourier error times the squared Fourier energy of the
smoothing function. The latter equals its normalized second moment. -/
theorem double_smoothing_uniform_bound {N : ℕ} [NeZero N] (ν ψ : ZMod N → ℂ) {η : ℝ}
    (hν : ∀ ξ, ‖normalizedDFT ν ξ - (if ξ = 0 then 1 else 0)‖ ≤ η)
    (hψ : normalizedDFT ψ 0 = 1) (x : ZMod N) :
    ‖cyclicConv (cyclicConv ν ψ) ψ x - 1‖ ≤ η * ((N : ℝ)⁻¹ * ∑ y, ‖ψ y‖^2) := by
  classical
  let E := fun ξ : ZMod N => (if ξ = 0 then (1 : ℂ) else 0)
  have hprincipal : ∑ ξ, E ξ * (normalizedDFT ψ ξ)^2 * ZMod.stdAddChar (x*ξ) = 1 := by
    simp [E,ite_mul,hψ]
  have hexp : cyclicConv (cyclicConv ν ψ) ψ x - 1 =
      ∑ ξ, (normalizedDFT ν ξ - E ξ) * (normalizedDFT ψ ξ)^2 * ZMod.stdAddChar (x*ξ) := by
    rw [normalized_fourier_inversion (cyclicConv (cyclicConv ν ψ) ψ),← hprincipal,← sum_sub_distrib]
    apply sum_congr rfl
    intro ξ _
    simp only [normalizedDFT_conv]
    ring
  rw [hexp]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ ξ, η * ‖normalizedDFT ψ ξ‖^2 := by
      apply sum_le_sum
      intro ξ _
      rw [norm_mul,norm_mul,norm_pow,show ‖ZMod.stdAddChar (x*ξ)‖ = 1 from (ZMod.toCircle _).norm_coe,mul_one]
      exact mul_le_mul_of_nonneg_right (hν ξ) (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum,normalized_parseval ψ]
      have hN : (N : ℝ) ≠ 0 := NeZero.ne _
      field_simp

/-- The principal normalized coefficient is the mean. Green and Tao, page 162,
displays 5.4 and 5.5. -/
theorem principal_coefficient_mean {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    normalizedDFT (fun x => (f x : ℂ)) 0 = (((N:ℝ)⁻¹ * ∑ x, f x : ℝ) : ℂ) := by
  simp [normalizedDFT,ZMod.dft_apply]

/-- The positive double convolution used in Green and Tao, pages 162 and
163. It preserves the mean, the Fourier multiplier is squared, and a Fourier
uniform majorant bounds the resulting function pointwise. -/
theorem dense_model_from_smoothing {N : ℕ} [NeZero N] (f ν ψ : ZMod N → ℝ) {η : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ ν x) (hp : ∀ x, 0 ≤ ψ x)
    (hpmean : (N:ℝ)⁻¹ * ∑ x, ψ x = 1)
    (hν : ∀ ξ, ‖normalizedDFT (fun x => (ν x : ℂ)) ξ - (if ξ = 0 then 1 else 0)‖ ≤ η)
    (he : η * ((N:ℝ)⁻¹ * ∑ x, (ψ x)^2) ≤ 1) :
    ∃ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 2) ∧ (∑ x, g x = ∑ x, f x) ∧
      ∀ ξ, normalizedDFT (fun x => (g x : ℂ)) ξ =
        normalizedDFT (fun x => (f x : ℂ)) ξ * normalizedDFT (fun x => (ψ x : ℂ)) ξ ^ 2 := by
  let S (u : ZMod N → ℝ) (x : ZMod N) := (N:ℝ)⁻¹ * ∑ y, u y * ψ (x-y)
  have hcast (u : ZMod N → ℝ) : (fun x => (S u x : ℂ)) =
      cyclicConv (fun x => (u x : ℂ)) (fun x => (ψ x : ℂ)) := by
    funext x
    simp [S,cyclicConv]
  have hnon (u : ZMod N → ℝ) (hu : ∀ x, 0 ≤ u x) (x) : 0 ≤ S u x :=
    mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (hu y) (hp _))
  have hmono {u v : ZMod N → ℝ} (huv : ∀ x, u x ≤ v x) (x) : S u x ≤ S v x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (huv y) (hp _)) (by positivity)
  have hψ : normalizedDFT (fun x => (ψ x : ℂ)) 0 = 1 := by rw [principal_coefficient_mean,hpmean]; norm_num
  have hmult (u : ZMod N → ℝ) (ξ : ZMod N) :
      normalizedDFT (fun x => (S (S u) x : ℂ)) ξ =
        normalizedDFT (fun x => (u x : ℂ)) ξ * normalizedDFT (fun x => (ψ x : ℂ)) ξ ^ 2 := by
    rw [hcast,hcast,normalizedDFT_conv,normalizedDFT_conv]; ring
  refine ⟨S (S f),fun x => ⟨hnon _ (hnon _ fun y => (hf y).1) _,?_⟩,?_,hmult _⟩
  · have H := double_smoothing_uniform_bound _ _ hν hψ x
    rw [← hcast,← hcast] at H
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at H
    have htop := le_trans (le_abs_self _) (H.trans he)
    linarith [hmono (hmono (fun y => (hf y).2)) x]
  · have hh := hmult f 0
    rw [hψ,one_pow,mul_one,principal_coefficient_mean,principal_coefficient_mean,
      Complex.ofReal_inj] at hh
    exact mul_left_cancel₀ (inv_ne_zero (NeZero.ne (N:ℝ))) hh

end LeanLab.Teravainen2016
