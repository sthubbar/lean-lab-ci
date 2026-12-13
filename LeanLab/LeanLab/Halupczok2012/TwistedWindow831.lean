import LeanLab.Halupczok2012.LongSW831
import LeanLab.Halupczok2012.Abel831

/-!
The phased short-window discrepancy in Perelli and Pintz 1993 page 46 display 12.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.CharacterWindow831

open Finset Filter Split398aMajor Decomp398a
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF. Perelli and Pintz 1993 page 46 display 12. Class MEDIUM.
The short interval Siegel Walfisz estimate and partial summation bound the phased twisted
error on the first window uniformly in the modulus. -/
theorem twisted_window_phase (hSW : ShortSW) :
    ∀ ε D A : ℝ, 0 < ε → 0 < D → 0 < A → ∃ K N0 : ℝ, 0 ≤ K ∧
    ∀ N Y : ℝ, ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ η : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ D →
      ‖∑ n ∈ kRange (N - Y) Y,
        ((Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ) * phase ((n : ℝ) * η)‖ ≤
        K * Y * Real.log N ^ (-A) * (1 + 4 * Real.pi * Y * |η|) := by
  intro ε D A hε hD hA
  obtain ⟨K, N0, hK⟩ := LongSW831.short_siegel_walfisz_subwindow hSW ε D A hε hD hA
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    (log_rpow_le_eventually A (show (0 : ℝ) < 7 / 12 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨2 * (max K 0 + 1), max (max N0 N1) (Real.exp 1), by positivity, ?_⟩
  intro N Y q χ η hN hlow hYN hq hqN
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : N0 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1' : N1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN2 (by linarith)).trans hlow
  have hL : 0 < Real.log N := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  let E : ℝ := Y * Real.log N ^ (-A)
  have hE : 1 ≤ E := by
    dsimp [E]
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _), one_mul]
    have hlog : Real.log N ^ A ≤ N ^ (7 / 12 : ℝ) := by simpa using hN1 N hN1'
    exact hlog.trans ((Real.rpow_le_rpow_of_exponent_le hN2 (by linarith)).trans hlow)
  let g := fun n : ℕ => (Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ
  have hδ : ‖deltaChi χ‖ ≤ 1 := by unfold deltaChi; split <;> simp
  have hwindow (H : ℝ) (hH : 0 ≤ H) (hHN : H ≤ N) :
      kRange (N - H) H = Ico (⌊N - H⌋₊ + 1) (⌊N⌋₊ + 1) := by
    ext n
    rw [Fourier398.window_mem, mem_Ico, ← Nat.lt_iff_add_one_le, Nat.lt_succ_iff,
      Nat.floor_lt (by linarith), Nat.le_floor_iff (by linarith)]
    rw [sub_add_cancel]
  have htail (H : ℝ) (hH : 0 ≤ H) (hHY : H ≤ Y) :
      ‖∑ n ∈ kRange (N - H) H, g n‖ ≤ (max K 0 + 1) * E := by
    let W := kRange (N - H) H
    have hr : |(W.card : ℝ) - H| ≤ 1 := by
      have hHN : H ≤ N := hHY.trans hYN
      unfold W
      rw [hwindow H hH hHN, Nat.card_Ico, Nat.add_sub_add_right,
        Nat.cast_sub (Nat.floor_le_floor (by linarith))]
      have h1 := Nat.floor_le (show 0 ≤ N - H by linarith)
      have h2 := Nat.lt_floor_add_one (N - H)
      have h3 := Nat.floor_le (show 0 ≤ N by linarith)
      have h4 := Nat.lt_floor_add_one N
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have he : (∑ n ∈ W, g n) =
        ((∑ n ∈ W, (Λ n : ℂ) * χ (n : ZMod q)) - deltaChi χ * (H : ℂ)) +
          deltaChi χ * ((H : ℂ) - (W.card : ℂ)) := by
      simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    have hnorm : ‖deltaChi χ * ((H : ℂ) - (W.card : ℂ))‖ ≤ 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_mul hδ hr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [he]
    calc
      _ ≤ K * Y * Real.log N ^ (-A) + 1 := (norm_add_le _ _).trans
        (add_le_add (hK N Y H q χ hN0 hlow hYN hH hHY hq hqN) hnorm)
      _ ≤ max K 0 * E + E := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hE
      _ = _ := by ring
  let m := ⌊N - Y⌋₊ + 1
  let U := ⌊N⌋₊ + 1
  let n := U - m
  have hmu : m ≤ U := Nat.succ_le_succ (Nat.floor_le_floor (by linarith))
  have hn : m + n = U := Nat.add_sub_of_le hmu
  have hW : kRange (N - Y) Y = Ico m U := hwindow Y (by linarith) hYN
  have hcard : (n : ℝ) ≤ 2 * Y := by
    have hh := card_kRange_le (X := N - Y) (show 0 ≤ Y by linarith)
    rw [hW, Nat.card_Ico] at hh
    dsimp [n]
    linarith
  have hprefix (j : ℕ) (hj : j ≤ n) :
      ‖∑ k ∈ range j, g (m + k)‖ ≤ 2 * (max K 0 + 1) * E := by
    by_cases hj0 : j = 0
    · simp [hj0]
      positivity
    let v := m + j - 1
    have hv1 : N - Y ≤ (v : ℝ) := by
      have hf := Nat.lt_floor_add_one (N - Y)
      have hv : m ≤ v := by dsimp [v]; omega
      exact hf.le.trans (by exact_mod_cast hv)
    have hv2 : (v : ℝ) ≤ N := by
      have hv : v ≤ ⌊N⌋₊ := by dsimp [v, U] at *; omega
      exact (by exact_mod_cast hv : (v : ℝ) ≤ ⌊N⌋₊).trans (Nat.floor_le (by linarith))
    have htailW : kRange (N - (N - v)) (N - v) = Ico (m + j) U := by
      rw [hwindow (N - v) (by linarith) (sub_le_self _ (Nat.cast_nonneg v))]
      have hvR : N - (N - (v : ℝ)) = v := by ring
      rw [hvR, Nat.floor_natCast]
      congr 1
      dsimp [v]
      omega
    have hsum : (∑ k ∈ range j, g (m + k)) =
        (∑ k ∈ kRange (N - Y) Y, g k) - (∑ k ∈ kRange (N - (N - v)) (N - v), g k) := by
      rw [hW, htailW, ← sum_Ico_consecutive g (Nat.le_add_right m j) (by omega : m + j ≤ U),
        add_sub_cancel_right, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hsum]
    have h₁ := htail Y (by linarith) le_rfl
    have h₂ := htail (N - v) (by linarith) (by linarith)
    calc
      _ ≤ (max K 0 + 1) * E + (max K 0 + 1) * E := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
      _ = _ := by ring
  have hphase := Abel831.finite_abel_phase g m n (2 * (max K 0 + 1) * E) η (by positivity) hprefix
  have hEq : (∑ k ∈ kRange (N - Y) Y, g k * phase ((k : ℝ) * η)) =
      ∑ k ∈ range n, g (m + k) * phase (((m + k : ℕ) : ℝ) * η) := by
    rw [hW, sum_Ico_eq_sum_range]
  change ‖∑ k ∈ kRange (N - Y) Y, g k * phase ((k : ℝ) * η)‖ ≤ _
  rw [hEq]
  refine hphase.trans ?_
  change 2 * (max K 0 + 1) * E * (1 + 2 * Real.pi * (n : ℝ) * |η|) ≤ _
  have he : 2 * (max K 0 + 1) * Y * Real.log N ^ (-A) = 2 * (max K 0 + 1) * E := by dsimp [E]; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg η)) (sub_nonneg.mpr hcard)]

end LeanLab.Halupczok2012.CharacterWindow831
