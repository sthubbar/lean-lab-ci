import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136bSigmaZero
import LeanLab.Halupczok2012.U1495PPS

/-!
Halupczok 2013 pages 334 and 335, Conjecture 1.1 for the Goldbach equation.
The source is https://doi.org/10.5802/jtnb.839.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Finset
open scoped Classical

/-- Halupczok page 334 Conjecture 1.1 continued on page 335.
This is the Goldbach equation with the displayed hypotheses.
Each reduced residue can be chosen independently for each even r and modulus q.
The singular series and interval convention are those on pages 331, 332 and 335. -/
def Conjecture11Goldbach : Prop :=
  ∃ θ θ₁ θ₂ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < θ₁ ∧ θ₁ < 1 ∧ 0 < θ₂ ∧ θ₂ < 1 ∧
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
      ∀ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < c₄ →
        ∃ C X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X₁ X₂ R Y Q : ℝ,
          X₀ ≤ R → X₀ ≤ Y → c₁ * X₁ ^ θ₁ ≤ R → R ≤ X₁ →
          c₂ * X₂ ^ θ₂ ≤ Y → Y ≤ X₂ → R ≤ c₃ * Y ^ θ →
          1 ≤ Q → Q ≤ c₄ * Y * X₂ ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
          ∀ a : ℕ → ℕ → ℤ,
            (∀ r ∈ (kRange X₁ R).filter Even, ∀ q ∈ Icc 1 ⌊Q⌋₊,
              Int.gcd (a r q) q = 1 ∧ Int.gcd (a r q - r) q = 1) →
            (∑ r ∈ (kRange X₁ R).filter Even, ∑ q ∈ Icc 1 ⌊Q⌋₊,
              |binSumAP X₂ Y q (a r q) r - Sqa r q (a r q) * Y|) ≤
              C * R * Y * Real.log Y ^ (-A)

/-- Halupczok pages 334 and 335, the displayed geometry of Conjecture 1.1.
The literal Goldbach bound fails on disjoint scales. Take X₁ and R equal to
one fixed large integer and then send X₂ and Y to infinity together.
The term with r equal to twice X₁ and q equal to one has an empty prime
sum and a nonzero main term. -/
theorem not_conjecture11Goldbach : ¬ Conjecture11Goldbach := by
  intro h
  obtain ⟨θ, θ₁, θ₂, hθ, _hθ', _hθ₁, hθ₁', _hθ₂, hθ₂', hBound⟩ := h
  obtain ⟨B, _, hB⟩ := hBound 1 (by norm_num)
  obtain ⟨C, X₀, hX₀, hC⟩ := hB 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let m := ⌈X₀⌉₊
  let r := 2 * m
  have hm : X₀ ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ (m : ℝ) := hX₀.trans hm
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hr : r ∈ (kRange (m : ℝ) (m : ℝ)).filter Even := by
    refine mem_filter.mpr ⟨(Fourier398.window_mem _ _ _).mpr ?_, even_two_mul m⟩
    dsimp only [r]
    push_cast
    constructor <;> linarith
  have hS : 0 < |Sqa r 1 0| := by
    apply abs_pos.mpr
    intro hz
    have hbad := Decomp598Theorem6LeavesKawadaS136bSigmaZero.sqa_zero_cases m 1 0 le_rfl hz
    simp at hbad
  let d := |Sqa r 1 0|
  obtain ⟨Q₀, hQ₀⟩ := pps_Q_one_eventually B
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hθ).eventually_ge_atTop (m : ℝ))
  let Y := max (max Q₀ R₀) (max (2 * m : ℝ) (Real.exp (|C| * m / d + 1)))
  have hYQ : Q₀ ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hYR : R₀ ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
  have hYm : (2 * m : ℝ) ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYe : Real.exp (|C| * m / d + 1) ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have hY0 : X₀ ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have hpow₁ : (m : ℝ) ^ θ₁ ≤ m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1 hθ₁'.le
  have hpow₂ : Y ^ θ₂ ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 hθ₂'.le
  have hQset : Icc 1 ⌊(1 : ℝ)⌋₊ = ({1} : Finset ℕ) := by norm_num
  have hres : ∀ r ∈ (kRange (m : ℝ) (m : ℝ)).filter Even, ∀ q ∈ Icc 1 ⌊(1 : ℝ)⌋₊,
      Int.gcd (0 : ℤ) q = 1 ∧ Int.gcd (0 - r) q = 1 := by
    intro r _ q hq
    rw [hQset, mem_singleton] at hq
    simp [hq]
  have hestimate := hC m Y m Y 1 hm hY0 (by simpa using hpow₁) le_rfl
    (by simpa using hpow₂) le_rfl (by simpa using hR₀ Y hYR) le_rfl
    (by simpa using hQ₀ Y hYQ) (fun _ _ => 0) hres
  rw [hQset] at hestimate
  simp only [sum_singleton] at hestimate
  have hsmall := (single_le_sum (f := fun r => |binSumAP Y Y 1 0 r - Sqa r 1 0 * Y|)
    (fun _ _ => abs_nonneg _) hr).trans hestimate
  have hzero : binSumAP Y Y 1 0 r = 0 := by
    apply sum_eq_zero
    intro p hp
    have hpr := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have hpY := (mem_filter.mp hp).2.2.2.1
    have hrY : (r : ℝ) ≤ Y := by simpa [r] using hYm
    exact (not_lt_of_ge ((Nat.cast_le.mpr hpr).trans hrY) hpY).elim
  rw [hzero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hYpos.le,
    Real.rpow_neg hL.le, Real.rpow_one] at hsmall
  have hlogbound : |C| * (m : ℝ) / d + 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le hYpos).2 hYe
  have hclt : C * (m : ℝ) < d * Real.log Y := by
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hCabs := mul_le_mul_of_nonneg_right (le_abs_self C) hm0
    have hd : 0 < d := hS
    have hlt : |C| * (m : ℝ) / d < Real.log Y := by linarith
    have := (div_lt_iff₀ hd).mp hlt
    nlinarith
  have himp : C * (m : ℝ) / Real.log Y < d := (div_lt_iff₀ hL).2 hclt
  have hcontr := mul_lt_mul_of_pos_right himp hYpos
  rw [div_mul_eq_mul_div, div_eq_mul_inv] at hcontr
  exact (not_lt_of_ge hsmall) (by simpa only [d] using hcontr)


/-- Halupczok page 335, the prime sum for the difference equation in
Conjecture 1.1. The first prime is in the same half open window. -/
noncomputable def twinSumAP (X₂ Y : ℝ) (q : ℕ) (a : ℤ) (r : ℕ) : ℝ :=
  ∑ p ∈ (kRange X₂ Y).filter (fun p =>
    p.Prime ∧ r ≤ p ∧ (p - r).Prime ∧ (p : ℤ) ≡ a [ZMOD q]),
    Real.log p * Real.log ((p - r : ℕ) : ℝ)

/-- Halupczok pages 334 and 335, the difference equation variant of
Conjecture 1.1 with the same length comparison and singular series. -/
def Conjecture11Twin : Prop :=
  ∃ θ θ₁ θ₂ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < θ₁ ∧ θ₁ < 1 ∧ 0 < θ₂ ∧ θ₂ < 1 ∧
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
      ∀ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < c₄ →
        ∃ C X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X₁ X₂ R Y Q : ℝ,
          X₀ ≤ R → X₀ ≤ Y → c₁ * X₁ ^ θ₁ ≤ R → R ≤ X₁ →
          c₂ * X₂ ^ θ₂ ≤ Y → Y ≤ X₂ → R ≤ c₃ * Y ^ θ →
          1 ≤ Q → Q ≤ c₄ * Y * X₂ ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
          ∀ a : ℕ → ℕ → ℤ,
            (∀ r ∈ (kRange X₁ R).filter Even, ∀ q ∈ Icc 1 ⌊Q⌋₊,
              Int.gcd (a r q) q = 1 ∧ Int.gcd (a r q - r) q = 1) →
            (∑ r ∈ (kRange X₁ R).filter Even, ∑ q ∈ Icc 1 ⌊Q⌋₊,
              |twinSumAP X₂ Y q (a r q) r - Sqa r q (a r q) * Y|) ≤
              C * R * Y * Real.log Y ^ (-A)


/-- Halupczok page 335. The difference equation has an empty prime sum
whenever the left term cannot exceed the prescribed difference. -/
theorem twinSumAP_eq_zero_of_end_le {X₂ Y : ℝ} {q r : ℕ} {a : ℤ}
    (h : X₂ + Y ≤ (r : ℝ)) : twinSumAP X₂ Y q a r = 0 := by
  unfold twinSumAP
  apply sum_eq_zero
  intro p hp
  obtain ⟨hwin, _, hrp, hprime, _⟩ := mem_filter.mp hp
  have hp' := (Fourier398.window_mem _ _ _).mp hwin
  have hpr : p ≤ r := Nat.cast_le.mp (hp'.2.trans h)
  rw [Nat.sub_eq_zero_of_le hpr] at hprime
  exact (Nat.not_prime_zero hprime).elim

end LeanLab.Halupczok2012
