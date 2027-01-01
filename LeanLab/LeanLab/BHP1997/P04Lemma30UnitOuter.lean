/-
P0069 pages 43 to 45. Lemma 30 at the outer coefficient supported at one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04TruncatedDivisors
import LeanLab.BHP1997.SieveConditionsC165
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset Filter MeasureTheory DecompC165b

set_option maxHeartbeats 800000

/-- P0069 page 45. The G1 truncation for an outer coefficient supported at
one satisfies display 5.1 with the empty exceptional set.
CONDITIONAL on Lemma 9. -/
theorem p04_lemma30_unit_outer_G1 (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
            ((∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
              (fun d : ℕ => d ∣ m ∧ (d : ℝ) ≤ x ^ (ε / 2)),
              (ArithmeticFunction.moebius d : ℝ) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨B, C₀, hB, hC₀, hM⟩ := p04_weighted_truncated_divisors h9
  let α : ℝ := 11 / 20 + ε
  let δ : ℝ := 1 / 16 - 1 / 10 ^ 5
  let H := C₀ * (2 : ℝ) ^ B
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by dsimp [α]; norm_num at hε8 ⊢; linarith
  have hδ : 0 < δ := by norm_num [δ]
  have hgap : 0 < α * δ - ε := by
    dsimp [α, δ]
    norm_num at hε8 ⊢
    linarith
  have hO := (isLittleO_log_rpow_rpow_atTop (B + A) hgap).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hY16 := (tendsto_rpow_atTop hα).eventually_ge_atTop (16 : ℝ)
  have hYδ4 := ((tendsto_rpow_atTop hδ).comp (tendsto_rpow_atTop hα)).eventually_ge_atTop (4 : ℝ)
  have hlarge : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 1 ≤ Real.log x ∧ 16 ≤ x ^ α ∧ 4 ≤ (x ^ α) ^ δ ∧
        ‖Real.log x ^ (B + A)‖ ≤ (1 / 4) * ‖x ^ (α * δ - ε)‖ := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hY16, hYδ4, hO] with x hx₀ hL hY hYδ hsmall
    exact ⟨hx₀, hL, hY, hYδ, hsmall⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp hlarge
  refine ⟨max X H, fun x hx q hq hqQ => ?_⟩
  obtain ⟨hx2, hL, hY16, hYδ, hsmall⟩ := hX x ((le_max_left _ _).trans hx)
  let _ : NeZero q := ⟨by omega⟩
  let L := Real.log x
  let Y := x ^ α
  let γ := x ^ (ε / 2)
  let Q : ℝ := sieveQ ε x
  let P := Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
  let D := P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
  let T := Y / ((q : ℝ) * Q)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY1 : 1 ≤ Y := by change 16 ≤ Y at hY16; linarith
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hYx : Y ≤ x := by
    change x ^ α ≤ x
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hα1
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq1
  have hqQ' : (q : ℝ) ≤ Q := by
    change (q : ℝ) ≤ (sieveQ ε x : ℝ)
    exact_mod_cast hqQ
  have hQ1 : 1 ≤ Q := hq1.trans hqQ'
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  have hqQ0 : 0 < (q : ℝ) * Q := mul_pos hq0 hQ0
  have hT0 : 0 < T := div_pos hY0 hqQ0
  have hQeq : Q = (⌊Y ^ δ / 2⌋₊ : ℝ) := by
    change (⌊(Y ^ (2 * δ)) ^ (1 / 2 : ℝ) / 2⌋₊ : ℝ) = _
    rw [← Real.rpow_mul hY0.le, show (2 * δ) * (1 / 2) = δ by ring]
  have hQup : Q ≤ Y ^ (1 / 16 : ℝ) := by
    rw [hQeq]
    calc
      _ ≤ Y ^ δ / 2 := Nat.floor_le (by positivity)
      _ ≤ Y ^ δ := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [δ])
  have hQlo : Y ^ δ / 4 ≤ Q := by
    rw [hQeq]
    have ht := Nat.lt_floor_add_one (Y ^ δ / 2)
    change 4 ≤ Y ^ δ at hYδ
    linarith
  have hQQ : (q : ℝ) * Q ≤ Y ^ (1 / 4 : ℝ) := calc
    _ ≤ Q ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hqQ' hQ0.le
    _ ≤ (Y ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hQ0.le hQup 2
    _ = Y ^ (1 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hTlo : Y ^ (3 / 4 : ℝ) ≤ T := by
    apply (le_div_iff₀ hqQ0).mpr
    calc
      _ ≤ Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hQQ (by positivity)
      _ = Y := by rw [← Real.rpow_add hY0]; norm_num
  have hsqrt : (4 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hY16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simpa only [he] using h
  have hsT : Y ^ (1 / 2 : ℝ) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hTlo
  have hT2 : 2 ≤ T := (by norm_num : (2 : ℝ) ≤ 4).trans (hsqrt.trans hsT)
  have hTY : T ≤ Y := div_le_self hY0.le (one_le_mul_of_one_le_of_one_le hq1 hQ1)
  have hYT : 2 * Y ≤ T ^ 2 := calc
    _ ≤ Y * Y ^ (1 / 2 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hsqrt hY0.le]
    _ = (Y ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le,
        show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hY0, Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hTlo 2
  have hqT : (q : ℝ) ≤ T := hqQ'.trans (hQup.trans
    ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)).trans hsT))
  have hγs : γ ≤ Y ^ (1 / 2 : ℝ) := by
    dsimp [γ, Y]
    rw [← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [α]; linarith)
  have hγY : 2 * γ ≤ Y := calc
    _ ≤ 2 * Y ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ (Y ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hY0.le (1 / 2))]
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hd (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ (d : ℝ) ≤ γ := by
    obtain ⟨hdP, hdγ⟩ := Finset.mem_filter.mp hd
    exact ⟨Nat.pos_of_mem_divisors hdP, hdγ⟩
  have hcard : (D.card : ℝ) ≤ γ := calc
    _ ≤ ((Finset.Icc 1 ⌊γ⌋₊).card : ℝ) := by
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro d hd'
      exact Finset.mem_Icc.mpr ⟨(hd d hd').1, Nat.le_floor (hd d hd').2⟩
    _ = (⌊γ⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by dsimp [γ]; positivity)
  have hlog₂ : 1 ≤ Real.log (2 * x) := hL.trans
    (Real.log_le_log hx0 (by linarith))
  have h2xl : Real.log (2 * x) ^ B ≤ (2 : ℝ) ^ B * L ^ B := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL0.le]
    apply Real.rpow_le_rpow (by linarith) _ hB
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := hM (q := q) (x := 2 * x) (Y := Y) (T := T) hlog₂ hT2 hTY
    (by linarith) hYT hqT D (fun d => (ArithmeticFunction.moebius d : ℝ))
    (fun d hd' => ⟨(hd d hd').1, by linarith [(hd d hd').2], by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))⟩)
  have hpower : γ ^ 2 * L ^ B ≤ Q * L ^ (-A) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hsmall
    have hcut : γ ^ 2 * L ^ (B + A) ≤ Y ^ δ / 4 := by
      calc
        _ = x ^ ε * L ^ (B + A) := by
          dsimp only [γ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
        _ ≤ x ^ ε * ((1 / 4) * x ^ (α * δ - ε)) :=
          mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hx0.le _)
        _ = _ := by
          dsimp only [Y]
          rw [← Real.rpow_mul hx0.le, ← mul_assoc, mul_comm (x ^ ε) (1 / 4 : ℝ),
            mul_assoc, ← Real.rpow_add hx0, show ε + (α * δ - ε) = α * δ by ring]
          ring
    calc
      _ = (γ ^ 2 * L ^ (B + A)) * L ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hL0, show B + A + -A = B by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcut.trans hQlo) (Real.rpow_nonneg hL0.le _)
  have hcoef : ∀ m : ℕ, D.filter (· ∣ m) =
      P.divisors.filter (fun d : ℕ => d ∣ m ∧ (d : ℝ) ≤ γ) := by
    intro m
    simp [D, Finset.filter_filter, and_comm]
  have hbalance : ((q : ℝ) / T) * Q = Y / T ^ 2 := by
    have he : T * ((q : ℝ) * Q) = Y := div_mul_cancel₀ _ hqQ0.ne'
    field_simp
    rw [← he]
    ring
  have hfinal : C₀ * (D.card : ℝ) ^ 2 * ((q : ℝ) / T) * Real.log (2 * x) ^ B ≤
      max X H * (Y / T ^ 2) * L ^ (-A) := by
    calc
      _ ≤ C₀ * γ ^ 2 * ((q : ℝ) / T) * ((2 : ℝ) ^ B * L ^ B) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC₀.le)
          (by positivity)) h2xl (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = H * (((q : ℝ) / T) * (γ ^ 2 * L ^ B)) := by dsimp [H]; ring
      _ ≤ H * (((q : ℝ) / T) * (Q * L ^ (-A))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower (by positivity)) (by
          dsimp [H]; positivity)
      _ = H * (Y / T ^ 2) * L ^ (-A) := by rw [← mul_assoc ((q : ℝ) / T), hbalance]; ring
      _ ≤ _ := by gcongr; exact le_max_right X H
  simp_rw [hcoef] at hm
  convert hm.trans hfinal using 1
  simp only [rightInterval, P, γ, Y, α, T, Q]
  apply Finset.sum_congr
  · ext χ
    simp
  · intro χ _
    apply intervalIntegral.integral_congr
    intro t _
    congr 3

end LeanLab.BHP1997.DecompC165d
