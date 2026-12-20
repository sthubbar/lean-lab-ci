import LeanLab.Perelli1996.Decomp289a
import LeanLab.Perelli1996.CharacterWindow784
import LeanLab.Perelli1996.CharacterDyadic784
import LeanLab.Perelli1996.CharacterDyadicAssembly
import LeanLab.Perelli1996.CharacterGood784

/-!
The short interval character estimates used in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.GoodCharacterBlocks
open Finset Real
open LeanLab.PNTPort
open LeanLab.DERZ1997.Decomp1529a (LZeros LZeros_finite LMult)
open LeanLab.Perelli1996.Char1122
open scoped ArithmeticFunction.vonMangoldt

open scoped Classical

/-- Perelli and Pintz 1993 page 48 equation 22, used in Perelli 1996 page 485.
A single height controls the explicit formulas for all characters of every
modulus. The principal formula includes the height and the nonprincipal
formula uses the open height interval. -/
theorem common_window_formula :
    ∃ C T₀ : ℝ, 0 < C ∧ 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ Z : Finset ℂ,
        (∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          (if χ = 1 then |ρ.im| ≤ U else |ρ.im| < U)) ∧
        ∀ a b M : ℕ, T + 1 ≤ (a : ℝ) → a ≤ b → b < M →
          ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
              M (b - a) b +
            ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
            C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) := by
  classical
  obtain ⟨P, T₀, hP, hT₀, hprincipal⟩ := CharacterWindow784.principal_window_formula_sharp
  obtain ⟨D, hD, hnonprincipal⟩ := Decomp289a.nonprincipal_window_formula
  refine ⟨P + D + 2, T₀, by positivity, hT₀, ?_⟩
  intro T hT
  obtain ⟨U, hU, hprincipal⟩ := hprincipal T hT
  have hT5 := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hU2 : 2 ≤ U := by linarith [hU.1]
  refine ⟨U, hU, ?_⟩
  intro q _ χ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hb1 (a b : ℕ) (ha : T + 1 ≤ (a : ℝ)) (hab : a ≤ b) : (1 : ℝ) ≤ b := by
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hlogs (b : ℕ) (hb : (1 : ℝ) ≤ b) :
      Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b * U) := by
    have hb0 : (0 : ℝ) < b := by linarith
    exact Real.log_le_log (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hlog0 (b : ℕ) (hb : (1 : ℝ) ≤ b) : 0 ≤ Real.log ((q : ℝ) * b) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hb)
  by_cases hχ : χ = 1
  · subst χ
    let hf := LZeros_finite (1 : DirichletCharacter ℂ q) U
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro ρ
      simp only [Set.Finite.mem_toFinset, LZeros, Set.mem_ofPred_eq, ite_true]
    · intro a b M ha hab hbM
      have hb := hb1 a b ha hab
      have hmain := hprincipal q a b M ha hab hbM hf
      have hlog := hlogs b hb
      have hlogpos := hlog0 b hb
      simp only [LMult, ite_true] at hmain ⊢
      refine hmain.trans ?_
      have hquot : 0 ≤ (b : ℝ) / T := by positivity
      have hmono : Real.log ((q : ℝ) * b) ^ 2 ≤ Real.log ((q : ℝ) * b * U) ^ 2 :=
        pow_le_pow_left₀ hlogpos hlog 2
      have hmono' : Real.log ((q : ℝ) * b) ^ 2 ≤ (1 + Real.log ((q : ℝ) * b * U)) ^ 2 :=
        pow_le_pow_left₀ hlogpos (by linarith) 2
      calc
        _ = P * ((b : ℝ) / T * Real.log ((q : ℝ) * b) ^ 2 + Real.log ((q : ℝ) * b) ^ 2) := by ring
        _ ≤ P * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmono hquot) hmono') hP.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨Z, hZ, hf⟩ := hnonprincipal q χ hχ U hU2
    refine ⟨Z, by simpa only [hχ, ite_false] using hZ, ?_⟩
    intro a b M ha hab hbM
    have ha2 : 2 ≤ a := by
      exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
    have hh := hf a b ha2 hab
    have hcut :
        Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) M (b - a) b =
        Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) (b + 1) (b - a) b := by
      unfold LeanLab.PNTPort.Gallagher.win
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega
    simp only [hχ, ite_false, sub_zero, hcut]
    refine hh.trans ?_
    let x := Real.log ((q : ℝ) * b * U)
    have hb := hb1 a b ha hab
    have hb0 : (0 : ℝ) < b := by linarith
    have hx : 0 ≤ x := (hlog0 b hb).trans (hlogs b hb)
    have hlogq : Real.log q ≤ x :=
      (Real.log_le_log hq0 (le_mul_of_one_le_right hq0.le hb)).trans (hlogs b hb)
    have hlogb : Real.log b ≤ x :=
      (Real.log_le_log hb0 (le_mul_of_one_le_left hb0.le hq1)).trans (hlogs b hb)
    have hlogq0 := Real.log_nonneg hq1
    have hlogb0 := Real.log_nonneg hb
    have hr : Real.log q + Real.log b ≤ (1 + x) ^ 2 := by
      nlinarith only [hlogq, hlogb, sq_nonneg x]
    have hprod : Real.log q / Real.log 2 * Real.log b ≤ 2 * (1 + x) ^ 2 := by
      have h2 : 1 / Real.log 2 ≤ 2 :=
        (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
          (by linarith [Real.log_two_gt_d9])
      calc
        _ = (1 / Real.log 2) * (Real.log q * Real.log b) := by ring
        _ ≤ 2 * (x * x) :=
          mul_le_mul h2 (mul_le_mul hlogq hlogb hlogb0 hx) (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith only [hx]
    have hbT : (b : ℝ) / U ≤ (b : ℝ) / T :=
      div_le_div_of_nonneg_left hb0.le hT0 hU.1
    have hquot : (b : ℝ) / U * x ^ 2 ≤ (b : ℝ) / T * x ^ 2 :=
      mul_le_mul_of_nonneg_right hbT (sq_nonneg x)
    change D * ((b : ℝ) / U * x ^ 2 + Real.log q + Real.log b) +
      Real.log q / Real.log 2 * Real.log b ≤
        (P + D + 2) * ((b : ℝ) / T * x ^ 2 + (1 + x) ^ 2)
    have hterm : 0 ≤ (b : ℝ) / T * x ^ 2 := by positivity
    have hstep : (b : ℝ) / U * x ^ 2 + Real.log q + Real.log b ≤
        (b : ℝ) / T * x ^ 2 + (1 + x) ^ 2 := by linarith only [hquot, hr]
    nlinarith only [mul_le_mul_of_nonneg_left hstep hD.le, hprod,
      mul_nonneg hP.le (add_nonneg hterm (sq_nonneg (1 + x))), hterm]

/-- Page 485 equation 25. On a dyadic interval the squared good-character
windows are bounded by the zero variance and the truncation error.
CONDITIONAL ON the density estimate in equation 21. -/
theorem good_window_block_bound (C d c ε B : ℝ) (hC : 0 < C) (hd : 0 < d)
    (hc : 1 ≤ c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3) (hB : 5 * (d + 6) ≤ B)
    (hDensity : DensityInput C d) :
    ∃ K T₀ : ℝ, 0 < K ∧ 5 ≤ T₀ ∧ ∀ N : ℝ, Real.exp 2 ≤ N →
      ∀ (q : ℕ) [NeZero q] (L a b M : ℕ),
        N ^ (99 / 100 : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ c * N → (a : ℝ) ≤ N ^ 2 →
        T₀ ≤ min (a : ℝ) N / 2 → 12 * c ≤ (L : ℝ) → 6 * (L : ℝ) ≤ a →
        (q : ℝ) ≤ a → (q : ℝ) ≤ ((a : ℝ) / (3 * L)) ^ 3 →
        (q : ℝ) * (6 * (a : ℝ) / L) ≤ (a : ℝ) ^ (5 / 6 - ε / 5) →
        a ≤ b → b ≤ 2 * a → b + L ≤ M →
        (∑ n ∈ Ico a b, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q, if goodCharacter B ε N χ then
            ‖Gallagher.win (fun k => (Λ k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0))
              M L (n + L)‖ ^ 2 else 0) ≤
          K * ((L : ℝ) ^ 2 * a * Real.log N ^ (-B) + (q : ℝ) * a * Real.log N ^ (4 : ℕ)) := by
  refine CharacterDyadicAssembly.good_window_block_bound_of_zero_estimates C d c ε B
    hC hd hc hε hε' hB hDensity common_window_formula
    (CharacterDyadic784.sampled_zero_variance_all_bands (B + 3) d (ε / 5) C
      (by linarith) hd.le (by positivity) (by linarith) hC.le)
  · intro q _ χ N ρ hg hz hβ hβ'
    exact ⟨(CharacterGood784.goodCharacter_inv_iff χ B ε N).2 hg,
      LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hz hβ hβ'⟩
  · intro q _ χ N X
    exact CharacterGood784.good_zero_gap_on_dyadic_range

end LeanLab.Perelli1996.GoodCharacterBlocks