/-
A test of the bounded-coefficient route to display 5.1 on page 43.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace LeanLab.BHP1997

open Complex MeasureTheory

/-- If the logarithmic frequencies are all within one of a fixed centre,
nonnegative coefficients give a lower bound throughout the unit height range. -/
private theorem lemma34_phase_sum_lower (S : Finset ℕ) (b freq : ℕ → ℝ) (c : ℝ)
    (hb : ∀ n ∈ S, 0 ≤ b n) (hfreq : ∀ n ∈ S, |freq n - c| ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    (∑ n ∈ S, b n) / 2 ≤
      ‖∑ n ∈ S, (b n : ℂ) * Complex.exp ((-(t * freq n) : ℝ) * I)‖ := by
  let rotation := Complex.exp ((t * c : ℝ) * I)
  let F := ∑ n ∈ S, (b n : ℂ) * Complex.exp ((-(t * freq n) : ℝ) * I)
  have hrot : ‖rotation‖ = 1 := norm_exp_ofReal_mul_I _
  have hsum : (rotation * F).re =
      ∑ n ∈ S, b n * Real.cos (t * (c - freq n)) := by
    unfold F
    rw [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    change (rotation * ((b n : ℂ) * _)).re = _
    dsimp only [rotation]
    rw [mul_left_comm, ← Complex.exp_add]
    have hadd : ((t * c : ℝ) : ℂ) * I + ((-(t * freq n) : ℝ) : ℂ) * I =
        ((t * (c - freq n) : ℝ) : ℂ) * I := by push_cast; ring
    rw [hadd, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ n ∈ S, b n * (1 / 2) := by rw [← Finset.sum_mul]; ring
    _ ≤ (rotation * F).re := by
      rw [hsum]
      apply Finset.sum_le_sum
      intro n hn
      have hu : |t * (c - freq n)| ≤ 1 := by
        rw [abs_mul, abs_sub_comm c]
        simpa using mul_le_mul ht (hfreq n hn) (abs_nonneg _) zero_le_one
      have hu2 : (t * (c - freq n)) ^ 2 ≤ 1 := by
        have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
        simpa [sq_abs] using hs
      have hc := Real.one_sub_sq_div_two_le_cos (x := t * (c - freq n))
      exact mul_le_mul_of_nonneg_left (by linarith only [hc, hu2]) (hb n hn)
    _ ≤ ‖rotation * F‖ := Complex.re_le_norm _
    _ = ‖F‖ := by rw [norm_mul, hrot, one_mul]

/-- A modulus three progression of bounded coefficients gives weighted
nonprincipal energy at least Y divided by 144 times H squared.
This tests the assertion that a coefficient bound alone supplies the
logarithmic saving in display 5.1. -/
theorem lemma34_bounded_coefficient_energy_lower (N : ℕ) (hN : 0 < N)
    {H : ℝ} (hH : 1 ≤ H) :
    let Y : ℝ := 3 * N
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ ∃ a : ℕ → ℝ, (∀ n, |a n| * Real.sqrt n ≤ 1) ∧
      Y / (144 * H ^ 2) ≤ ∫ t in (-1 : ℝ)..1,
        ‖∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (a m : ℂ) * χ (m : ZMod 3) *
          Complex.exp ((-(t * Real.log m) : ℝ) * I)‖ ^ 2 / (H ^ 2 + t ^ 2) := by
  classical
  dsimp only
  let Y : ℝ := 3 * N
  let χ : DirichletCharacter ℂ 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    intro heq
    have hq : quadraticChar (ZMod 3) 2 = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
    have ha : χ (2 : ZMod 3) = -1 := by simp [χ, MulChar.ringHomComp_apply, hq]
    have hu : IsUnit (2 : ZMod 3) :=
      (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
    rw [heq, MulChar.one_apply hu] at ha
    norm_num at ha
  let e : ℕ ↪ ℕ := ⟨fun k => 3 * (N + k) + 1, by
    intro i j h
    change 3 * (N + i) + 1 = 3 * (N + j) + 1 at h
    omega⟩
  let S := (Finset.range N).map e
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hS (m : ℕ) (hm : m ∈ S) : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y ∧ (m : ZMod 3) = 1 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hm
    have hk' := Finset.mem_range.mp hk
    change Y < ((3 * (N + k) + 1 : ℕ) : ℝ) ∧
      ((3 * (N + k) + 1 : ℕ) : ℝ) ≤ 2 * Y ∧ ((3 * (N + k) + 1 : ℕ) : ZMod 3) = 1
    push_cast
    have hkR : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk'
    dsimp [Y]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith, by simp [show (3 : ZMod 3) = 0 by decide]⟩
  let b : ℝ := (Real.sqrt (2 * Y))⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let a (m : ℕ) : ℝ := if m ∈ S then b else 0
  refine ⟨χ, hχ, a, fun n => ?_, ?_⟩
  · by_cases hn : n ∈ S
    · have hsq : Real.sqrt n ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt (hS n hn).2.1
      simp only [a, ite_eq_left hn, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hsq hb).trans_eq
        (inv_mul_cancel₀ (Real.sqrt_pos_of_pos (by positivity : 0 < 2 * Y)).ne')
    · simp [a, hn]
  let J : Finset ℕ := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  have hSJ : S ⊆ J := by
    intro m hm
    have h := hS m hm
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hY.le).mpr h.1,
      (Nat.le_floor_iff (by positivity)).mpr h.2.1⟩
  let F (t : ℝ) : ℂ := ∑ m ∈ S, (b : ℂ) * Complex.exp ((-(t * Real.log m) : ℝ) * I)
  have hF (t : ℝ) :
      (∑ m ∈ J, (a m : ℂ) * χ (m : ZMod 3) * Complex.exp ((-(t * Real.log m) : ℝ) * I)) =
        F t := by
    rw [← Finset.sum_subset hSJ]
    · apply Finset.sum_congr rfl
      intro m hm
      simp [a, hm, (hS m hm).2.2]
    · intro m _ hm
      simp [a, hm]
  change Y / (144 * H ^ 2) ≤ ∫ t in (-1 : ℝ)..1,
      ‖∑ m ∈ J, (a m : ℂ) * χ (m : ZMod 3) * Complex.exp ((-(t * Real.log m) : ℝ) * I)‖ ^ 2 /
        (H ^ 2 + t ^ 2)
  simp only [hF]
  have hHs : 0 < H ^ 2 := by positivity
  have hden (t : ℝ) : 0 < H ^ 2 + t ^ 2 := by positivity
  have hcont : Continuous (fun t : ℝ => ‖F t‖ ^ 2 / (H ^ 2 + t ^ 2)) := by
    unfold F
    fun_prop (disch := exact fun t => (hden t).ne')
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      Y / (288 * H ^ 2) ≤ ‖F t‖ ^ 2 / (H ^ 2 + t ^ 2) := by
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    have hfreq (m : ℕ) (hm : m ∈ S) : |Real.log m - Real.log Y| ≤ 1 := by
      have hlow : Real.log Y ≤ Real.log m := Real.log_le_log hY (hS m hm).1.le
      have hu : Real.log m ≤ Real.log (2 * Y) :=
        Real.log_le_log (hY.trans (hS m hm).1) (hS m hm).2.1
      rw [Real.log_mul (by norm_num) hY.ne'] at hu
      have hl2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith only [h]
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
    have hsum := lemma34_phase_sum_lower S (fun _ => b) (fun m => Real.log m)
      (Real.log Y) (fun _ _ => hb) hfreq ht1
    have hmass : (N : ℝ) * b / 2 ≤ ‖F t‖ := by simpa [F, S, nsmul_eq_mul] using hsum
    have hb2 : b ^ 2 = (2 * Y)⁻¹ := by
      dsimp [b]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hbound : Y / 72 ≤ ‖F t‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hmass 2)
      rw [div_pow, mul_pow, hb2]
      dsimp [Y]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
      ring
    have ht2 : t ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht1 2
    have hH1 : (1 : ℝ) ≤ H ^ 2 := by nlinarith
    calc
      _ ≤ (Y / 72) / (2 * H ^ 2) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg hY.le hHs.le]
      _ ≤ (Y / 72) / (H ^ 2 + t ^ 2) := by
        exact div_le_div_of_nonneg_left (by positivity) (hden t) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hbound (hden t).le
  have bound := intervalIntegral.integral_mono_on (μ := volume) (show (-1 : ℝ) ≤ 1 by norm_num)
    intervalIntegrable_const (hcont.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at bound
  linarith only [bound, show Y / (144 * H ^ 2) = (1 - (-1)) * (Y / (288 * H ^ 2)) by ring]

/-- Bounded coefficients alone cannot yield even one logarithmic saving
in the display 5.1 energy. At modulus three the permitted exceptional set
is eventually empty. The chosen weights have critical-line normalization. -/
theorem lemma34_bounded_coefficients_no_log_saving :
    ¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let Y : ℝ := 3 * N
      ∀ a : ℕ → ℝ, (∀ n, |a n| * Real.sqrt n ≤ 1) →
        ∃ E : Finset (DirichletCharacter ℂ 3), (E.card : ℝ) ≤ C / Real.log Y ∧
          ∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → χ ∉ E →
            (∫ t in (-1 : ℝ)..1,
              ‖∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (a m : ℂ) * χ (m : ZMod 3) *
                Complex.exp ((-(t * Real.log m) : ℝ) * I)‖ ^ 2 / (1 + t ^ 2)) ≤
              C * Y / Real.log Y := by
  intro ⟨C, N₀, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (N₀ : ℝ) (Real.exp (144 * max 1 C)))
  let Y : ℝ := 3 * N
  have hN₀ : N₀ ≤ N := by exact_mod_cast ((le_max_left _ _).trans_lt hN).le
  have hE := (le_max_right (N₀ : ℝ) _).trans_lt hN
  have hN1 : 0 < N := by exact_mod_cast (Real.exp_pos _).trans hE
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hL : 144 * max 1 C < Real.log Y := by
    apply (Real.lt_log_iff_exp_lt hY0).mpr
    exact hE.trans_le (by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hLC : C < Real.log Y := by
    linarith [le_max_left (1 : ℝ) C, le_max_right (1 : ℝ) C]
  have hL0 : 0 < Real.log Y := by linarith [le_max_left (1 : ℝ) C]
  obtain ⟨χ, hχ, a, ha, hlower⟩ :=
    lemma34_bounded_coefficient_energy_lower N hN1 (H := 1) le_rfl
  obtain ⟨E, hcard, hbound⟩ := h N hN₀ a ha
  have hzero : E.card = 0 := by
    have hc : (E.card : ℝ) < 1 := hcard.trans_lt ((div_lt_one hL0).mpr hLC)
    have hc' : E.card < 1 := by exact_mod_cast hc
    omega
  have hnot : χ ∉ E := by simp [Finset.card_eq_zero.mp hzero]
  simp only [one_pow, mul_one] at hlower
  have hineq : Y / 144 ≤ C * Y / Real.log Y := hlower.trans (hbound χ hχ hnot)
  have hsmall : C * Y / Real.log Y < Y / 144 := by
    apply (div_lt_div_iff₀ hL0 (by norm_num)).mpr
    have hc : 144 * C < Real.log Y := by linarith [le_max_right (1 : ℝ) C]
    nlinarith only [mul_lt_mul_of_pos_right hc hY0]
  exact hsmall.not_ge hineq

end LeanLab.BHP1997
