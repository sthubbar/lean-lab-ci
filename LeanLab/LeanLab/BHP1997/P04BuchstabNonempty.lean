/-
P0069 pages 49 and 50. Nonvacuity of the Buchstab prime ranges.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122Lemma34Split51
import Mathlib.NumberTheory.Bertrand

namespace LeanLab.BHP1997.DecompC165d
open Classical DecompC165b Finset Filter

/-- Auxiliary to P0069 pages 49 and 50. A prime range containing the
interval from L to four times L has a nonzero Buchstab summand in
the right window when that window is longer than the square of
four times L. -/
theorem p04_buchstab_range_has_term {L U Y : ℝ} (hL : 1 ≤ L)
    (hLU : 4 * L < U) (hYL : (4 * L) ^ 2 ≤ Y) :
    ∃ p m : ℕ, m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ∧
      p ∈ m.primeFactors ∧ L ≤ (p : ℝ) ∧ (p : ℝ) < U ∧ upperRough (m / p) p = 1 := by
  let n := ⌈L⌉₊
  have hn : L ≤ (n : ℝ) := Nat.le_ceil _
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hn
    linarith
  have hnup : (n : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.bertrand n hn0
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpL : L ≤ (p : ℝ) := hn.trans (by exact_mod_cast hnp.le)
  have hp4 : (p : ℝ) ≤ 4 * L := by
    have h : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpn
    linarith
  have hY0 : 0 ≤ Y := (sq_nonneg _).trans hYL
  have hpY : (p : ℝ) ^ 2 ≤ Y := (pow_le_pow_left₀ hp0.le hp4 2).trans hYL
  let k := ⌊Y / (p : ℝ)⌋₊
  have hdiv : 0 ≤ Y / (p : ℝ) := div_nonneg hY0 hp0.le
  have hpk : p ≤ k := Nat.le_floor ((le_div_iff₀ hp0).mpr (by simpa [pow_two] using hpY))
  obtain ⟨r, hr, hkr, hrk⟩ := Nat.bertrand k (by omega)
  have hrlo : Y / (p : ℝ) < (r : ℝ) := (Nat.floor_lt hdiv).mp hkr
  have hrup : (r : ℝ) ≤ 2 * (Y / (p : ℝ)) := by
    have h : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hrk
    exact h.trans (by gcongr; exact Nat.floor_le hdiv)
  have hpr : p ≤ r := hpk.trans hkr.le
  refine ⟨p, p * r, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, hpL, hp4.trans_lt hLU, ?_⟩
  · apply (Nat.floor_lt hY0).mpr
    push_cast
    rw [mul_comm (p : ℝ)]
    exact (div_lt_iff₀ hp0).mp hrlo
  · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr
    push_cast
    rw [mul_comm (p : ℝ)]
    apply (le_div_iff₀ hp0).mp
    simpa only [mul_div_assoc] using hrup
  · exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, Nat.mul_ne_zero hp.ne_zero hr.ne_zero⟩
  · rw [Nat.mul_div_cancel_left _ hp.pos, upperRough, hr.primeFactors]
    simp only [Finset.mem_singleton, forall_eq]
    exact ite_eq_left (by exact_mod_cast hpr)

/-- The early and late prime ranges in the proof of Lemma 34 each have
a nonzero summand for all sufficiently large x. P0069 pages 49 and 50. -/
theorem p04_buchstab_ranges_have_terms {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ᶠ x : ℝ in atTop,
      let Y := x ^ (11 / 20 + ε)
      let hasTerm := fun L U : ℝ => ∃ p m : ℕ, m ∈ rightInterval ε x ∧
        p ∈ m.primeFactors ∧ L ≤ (p : ℝ) ∧ (p : ℝ) < U ∧ upperRough (m / p) p = 1
      hasTerm (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (Y ^ ε) ∧
        hasTerm (Y ^ ε) (Y ^ upperC1 ε) := by
  let α : ℝ := 11 / 20 + ε
  let c := α * ε / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < upperC1 ε - ε := by norm_num [upperC1] at hε8 ⊢; linarith
  have hC' : upperC1 ε ≤ 1 / 2 := by norm_num [upperC1]; linarith
  obtain ⟨X, hX⟩ := l34s_w_le hc
  have hxC := (tendsto_rpow_atTop hc).eventually_ge_atTop (8 : ℝ)
  have hYc := ((tendsto_rpow_atTop hC).comp (tendsto_rpow_atTop hα)).eventually_ge_atTop (8 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop X, hxC, hYc]
    with x hx1 hxX hx8 hY8
  let Y := x ^ α
  let w := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let z := Y ^ ε
  let y := Y ^ upperC1 ε
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 hα.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hw := hX x hxX
  have hw1 : 1 ≤ w := Real.one_le_exp_iff.mpr
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hz1 : 1 ≤ z := Real.one_le_rpow hY1 hε.le
  have hz_eq : (x ^ c) ^ 2 = z := by
    dsimp [z, Y, c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hwz : 4 * w < z := by
    rw [← hz_eq]
    have h₁ := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ := mul_le_mul_of_nonneg_right hx8 (Real.rpow_nonneg hx0.le c)
    nlinarith
  have hzy : 4 * z < y := by
    have hz0 : 0 < z := zero_lt_one.trans_le hz1
    have hY8' : 8 ≤ Y ^ (upperC1 ε - ε) := hY8
    have hy_eq : z * Y ^ (upperC1 ε - ε) = y := by
      dsimp [z, y]
      rw [← Real.rpow_add hY0]
      congr 1
      ring
    rw [← hy_eq]
    exact mul_lt_mul_of_pos_right (show (4 : ℝ) < Y ^ (upperC1 ε - ε) by linarith) hz0
      |>.trans_eq (mul_comm _ _)
  have hyr : y ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 hC'
  have hy2 : y ^ 2 ≤ Y := calc
    _ ≤ (Y ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hyr 2
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hz2 : (4 * z) ^ 2 ≤ Y :=
    (pow_le_pow_left₀ (by positivity) hzy.le 2).trans hy2
  have hw2 : (4 * w) ^ 2 ≤ Y :=
    (pow_le_pow_left₀ (by positivity) hwz.le 2).trans
      ((pow_le_pow_left₀ (zero_lt_one.trans_le hz1).le (by linarith) 2).trans hz2)
  exact ⟨p04_buchstab_range_has_term hw1 hwz hw2, p04_buchstab_range_has_term hz1 hzy hz2⟩

/-- Auxiliary to the Buchstab terms on P0069 page 49. The rough quotient
factor need not be constant on the multiples of a fixed prime in a
single right window. -/
theorem p04_buchstab_quotient_varies :
    ¬ ∃ c : ℝ, ∀ m ∈ Finset.Ioc (8 : ℕ) 16, 3 ∣ m → upperRough (m / 3) 3 = c := by
  rintro ⟨c, hc⟩
  have h₁ := hc 12 (by decide) (by decide)
  have h₂ := hc 15 (by decide) (by decide)
  have hp₁ : (4 : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  have hp₂ : (5 : ℕ).primeFactors = {5} := Nat.prime_five.primeFactors
  norm_num [upperRough, hp₁] at h₁
  norm_num [upperRough, hp₂] at h₂
  linarith

end LeanLab.BHP1997.DecompC165d
