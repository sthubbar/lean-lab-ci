import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
Finite localization bounds for the fourth moment in Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Finset MeasureTheory Set
open scoped BigOperators

/-- P0088 page 15 and Montgomery LNM 227 page 99 Theorem 12.2.
If the localized kernels have sum at most L at every frequency,
the fourth power of their weighted sum costs three powers of L
and the weighted sum of fourth powers. -/
theorem localized_sum_pow_four_le {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {L : ℝ} (hL : ∑ i ∈ S, w i ≤ L) :
    (∑ i ∈ S, w i * a i) ^ 4 ≤ L ^ 3 * ∑ i ∈ S, w i * a i ^ 4 := by
  let W := ∑ i ∈ S, w i
  let V := ∑ i ∈ S, w i * a i ^ 2
  let U := ∑ i ∈ S, w i * a i ^ 4
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hV : 0 ≤ V := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  have h1 : (∑ i ∈ S, w i * a i) ^ 2 ≤ W * V :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun i => w i * a i) (g := fun i => w i * a i ^ 2)
      hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i hi => by ring_nf; rfl)
  have h2 : V ^ 2 ≤ W * U :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun i => w i * a i ^ 2) (g := fun i => w i * a i ^ 4)
      hw (fun i hi => mul_nonneg (hw i hi) (by positivity)) (fun i hi => by ring_nf; rfl)
  calc
    _ = ((∑ i ∈ S, w i * a i) ^ 2) ^ 2 := by ring
    _ ≤ (W * V) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = W ^ 2 * V ^ 2 := mul_pow W V 2
    _ ≤ W ^ 2 * (W * U) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = W ^ 3 * U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hL 3) hU

/-- P0088 page 15, the frequency-localized zero contribution.
When each nonnegative kernel has integral at most K and their sum is
at most L pointwise, the integral of the fourth power is at most
K times the cube of L times the finite fourth-power mass. -/
theorem localized_fourth_integral_le {ι : Type*} (S : Finset ι)
    {D : Set ℝ} (hD : MeasurableSet D) (w : ι → ℝ → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ S, ∀ t ∈ D, 0 ≤ w i t)
    {K L : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ t ∈ D, ∑ i ∈ S, w i t ≤ L)
    (hwI : ∀ i ∈ S, IntegrableOn (w i) D)
    (hwInt : ∀ i ∈ S, (∫ t in D, w i t) ≤ K)
    {F : ℝ → ℂ} (hFI : IntegrableOn (fun t => ‖F t‖ ^ 4) D)
    (hpoint : ∀ t ∈ D, ‖F t‖ ≤ ∑ i ∈ S, w i t * a i) :
    (∫ t in D, ‖F t‖ ^ 4) ≤ (L ^ 3 * K) * ∑ i ∈ S, a i ^ 4 := by
  have hi (i : ι) (hi : i ∈ S) : IntegrableOn (fun t => w i t * a i ^ 4) D :=
    (hwI i hi).mul_const _
  have hsumI : IntegrableOn (fun t => L ^ 3 * ∑ i ∈ S, w i t * a i ^ 4) D :=
    (integrable_finsetSum S hi).const_mul _
  calc
    _ ≤ ∫ t in D, L ^ 3 * ∑ i ∈ S, w i t * a i ^ 4 := by
      apply setIntegral_mono_on hFI hsumI hD
      intro t ht
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpoint t ht) 4).trans
        (localized_sum_pow_four_le S (fun i => w i t) a (fun i hi => hw i hi t ht)
          (hlocal t ht))
    _ = L ^ 3 * ∑ i ∈ S, (∫ t in D, w i t) * a i ^ 4 := by
      rw [integral_const_mul, integral_finsetSum S hi]
      simp_rw [integral_mul_const]
    _ ≤ L ^ 3 * ∑ i ∈ S, K * a i ^ 4 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hwInt i hi) (by positivity)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]


/-- P0088 page 15, the kernel used to localize the zero ordinates.
The full sum of inverse square shell weights up to any integer is at most three. -/
theorem inverse_square_shell_sum_le (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 + (n : ℝ) ^ 2)⁻¹) ≤ 3 := by
  have h (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), (1 + (k : ℝ) ^ 2)⁻¹) ≤
        (3 : ℝ) - 2 / ((n + 1 : ℕ) : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hstep : (1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          2 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1 : ℕ)) := by
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n + 1 by omega)
        push_cast
        push_cast at hn'
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n : ℝ) + 1 by positivity)]
      have he :
          (3 : ℝ) - 2 / (n + 1 : ℕ) +
            2 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1 : ℕ)) =
          3 - 2 / (n.succ + 1 : ℕ) := by
        push_cast
        have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp
        ring
      exact (add_le_add ih hstep).trans_eq he
  cases N with
  | zero => simp
  | succ n => exact (h n).trans (sub_le_self _ (by positivity))

/-- P0088 page 15, the localized zero contribution. If each closed
unit interval contains at most H ordinates, counted by indices, then
the translated inverse square kernels sum to at most six H. -/
theorem ordinate_localization_weight_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hcount : ∀ x : ℝ,
      ((S.filter (fun i => x ≤ γ i ∧ γ i ≤ x + 1)).card : ℝ) ≤ H) (t : ℝ) :
    (∑ i ∈ S, (1 + (t - γ i) ^ 2)⁻¹) ≤ 6 * H := by
  classical
  let J (i : ι) : ℕ := ⌊|t - γ i|⌋₊
  let N := S.sup J + 1
  have hmaps (i : ι) (hi : i ∈ S) : J i ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := J) hi))
  have hfiber (n : ℕ) : ((S.filter (fun i => J i = n)).card : ℝ) ≤ 2 * H := by
    let A := S.filter (fun i => t - n - 1 ≤ γ i ∧ γ i ≤ t - n - 1 + 1)
    let B := S.filter (fun i => t + n ≤ γ i ∧ γ i ≤ t + n + 1)
    have hsub : S.filter (fun i => J i = n) ⊆ A ∪ B := by
      intro i hi
      obtain ⟨hi, hJ⟩ := Finset.mem_filter.mp hi
      have hlow : (n : ℝ) ≤ |t - γ i| := hJ ▸ Nat.floor_le (abs_nonneg (t - γ i))
      have hhigh : |t - γ i| < (n : ℝ) + 1 :=
        hJ ▸ Nat.lt_floor_add_one (|t - γ i|)
      rcases le_total (γ i) t with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlow hhigh
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, by constructor <;> linarith⟩))
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlow hhigh
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, by constructor <;> linarith⟩))
    have hc : ((S.filter (fun i => J i = n)).card : ℝ) ≤ (A.card : ℝ) + B.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    nlinarith [hcount (t - n - 1), hcount (t + n)]
  have hterm (n : ℕ) (i : ι) (hi : i ∈ S.filter (fun i => J i = n)) :
      (1 + (t - γ i) ^ 2)⁻¹ ≤ (1 + (n : ℝ) ^ 2)⁻¹ := by
    have hJ := (Finset.mem_filter.mp hi).2
    have hlo : (n : ℝ) ≤ |t - γ i| := hJ ▸ Nat.floor_le (abs_nonneg (t - γ i))
    apply inv_anti₀ (by positivity)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg n) hlo 2
    rw [sq_abs] at hp
    linarith
  calc
    _ = ∑ n ∈ Finset.range N, ∑ i ∈ S.filter (fun i => J i = n),
        (1 + (t - γ i) ^ 2)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ Finset.range N, (2 * H) * (1 + (n : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        _ ≤ ∑ _ ∈ S.filter (fun i => J i = n), (1 + (n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum (hterm n)
        _ = ((S.filter (fun i => J i = n)).card : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hfiber n) (by positivity)
    _ = (2 * H) * ∑ n ∈ Finset.range N, (1 + (n : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (2 * H) * 3 := mul_le_mul_of_nonneg_left (inverse_square_shell_sum_le N) (by positivity)
    _ = _ := by ring

/-- P0088 page 15, the localized fourth-moment reduction for a finite
family of zero ordinates. A closed unit interval count of H and the
inverse square kernel majorant suffice to reduce the integral to
the fourth powers of the zero amplitudes. -/
theorem inverse_square_localized_fourth_integral_le {ι : Type*} (S : Finset ι)
    {D : Set ℝ} (hD : MeasurableSet D) (γ a : ι → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hcount : ∀ x : ℝ,
      ((S.filter (fun i => x ≤ γ i ∧ γ i ≤ x + 1)).card : ℝ) ≤ H)
    {F : ℝ → ℂ} (hFI : IntegrableOn (fun t => ‖F t‖ ^ 4) D)
    (hpoint : ∀ t ∈ D, ‖F t‖ ≤ ∑ i ∈ S, (1 + (t - γ i) ^ 2)⁻¹ * a i) :
    (∫ t in D, ‖F t‖ ^ 4) ≤ ((6 * H) ^ 3 * Real.pi) * ∑ i ∈ S, a i ^ 4 := by
  let w (i : ι) (t : ℝ) := (1 + (t - γ i) ^ 2)⁻¹
  have hI (i : ι) : Integrable (w i) := by
    simpa only [w, sub_eq_add_neg] using integrable_inv_one_add_sq.comp_add_right (-γ i)
  have hInt (i : ι) : (∫ t, w i t) = Real.pi := by
    change (∫ t : ℝ, (1 + (t + -γ i) ^ 2)⁻¹) = Real.pi
    rw [integral_add_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) (-γ i),
      integral_univ_inv_one_add_sq]
  refine localized_fourth_integral_le S hD w a (fun i _ t _ => by dsimp [w]; positivity)
    (by positivity) (fun t _ => ordinate_localization_weight_le S γ hH hcount t)
    (fun i _ => (hI i).integrableOn) (fun i _ => ?_) hFI hpoint
  rw [← hInt i]
  exact setIntegral_le_integral (hI i) (Filter.Eventually.of_forall (fun t => by dsimp [w]; positivity))

end LeanLab.KumchevLiu2007.Task913
