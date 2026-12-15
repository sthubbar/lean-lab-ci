/-
Gallagher 1970 pages 333 and 335, the local density lemma and Theorem 6.
Pintz 2018 page 32, displays 10.2 and 10.3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.GallagherTall839

namespace LeanLab.LPZ2007

open Finset Real

open Classical in
/-- The tall exceptional box has bounded total analytic order for fixed H.
The local density lemma bounds each order and the square density estimate
bounds the number of distinct triples. -/
theorem eq25_tall_order_mass_gallagher839 {H : ℝ} (hH : 1 ≤ H) :
    ∃ M X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ s, z ∈ EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))) →
        (∑ z ∈ s, analyticOrderNatAt (Lfun z.2.1) z.2.2) ≤ M := by
  obtain ⟨M, Xd, hdistinct⟩ := eq25_tall_count_gallagher839 (zero_le_one.trans hH)
  obtain ⟨C, _, hlocal⟩ := LeanLab.Linnik.Decomp1532b.primitive_local_zero_order_sum
  obtain ⟨Xb, hb⟩ := Decomp407a.bounded_moduli_empty H 2 1
  let B := max Xb (exp (8 * (H + 2)))
  refine ⟨M * ⌈C * ((H + 2) / 2)⌉₊, max 4 (max Xd ⌈B⌉₊), ?_⟩
  intro X hX s hS
  have hbig := (le_max_right 4 _).trans hX
  have hXd := (le_max_left Xd _).trans hbig
  have hXB : B ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Xd _).trans hbig)
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast (le_max_left 4 _).trans hX
  have hX1 : 1 ≤ (X : ℝ) := by linarith
  have hX0 : 0 < (X : ℝ) := by linarith
  have hlog : 0 < log (X : ℝ) := log_pos (by linarith)
  have hloglarge : 8 * (H + 2) ≤ log (X : ℝ) := by
    have hex := (le_max_right Xb (exp (8 * (H + 2)))).trans hXB
    simpa only [log_exp] using log_le_log (exp_pos _) hex
  let T := √(X : ℝ)
  have hT : 2 ≤ T := by
    have hroot : √(4 : ℝ) = 2 := by norm_num
    rw [← hroot]
    exact sqrt_le_sqrt hX4
  have hlogT : log T = (1 / 2 : ℝ) * log (X : ℝ) := by
    dsimp [T]
    rw [sqrt_eq_rpow, log_rpow hX0]
  let r := (H + 2) / log (X : ℝ)
  have hr : 1 / log T ≤ r := by
    have htwo : 1 / log T = 2 / log (X : ℝ) := by
      rw [hlogT, div_mul_eq_div_div, one_div_div, div_one]
    rw [htwo]
    exact div_le_div_of_nonneg_right (by linarith) hlog.le
  have hr8 : r ≤ 1 / 8 := by
    exact (div_le_iff₀ hlog).mpr (by linarith)
  have hP : (X : ℝ) ^ (0.41 : ℝ) ≤ T := by
    rw [show T = (X : ℝ) ^ (1 / 2 : ℝ) by exact sqrt_eq_rpow _]
    exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hord (z) (hz : z ∈ s) : analyticOrderNatAt (Lfun z.2.1) z.2.2 ≤ ⌈C * ((H + 2) / 2)⌉₊ := by
    obtain ⟨q, χ, ρ⟩ := z
    obtain ⟨hq, hqP, hprim, hzero, hnear, him⟩ := hS _ hz
    change 1 ≤ q at hq
    have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have hnon (hχ : χ = 1) : 2 ≤ |ρ.im| := by
      by_contra! hsmall
      have hq1 : q = 1 := by
        rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one] at hprim
        exact hprim.symm
      have hbox : (⟨q, χ, ρ⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈ EZero X H 2 1 :=
        ⟨hq, by change (q : ℝ) ≤ 1; exact_mod_cast hq1.le, hprim, hzero, hnear, hsmall.le⟩
      rw [hb X 1 ((le_max_left Xb _).trans hXB) le_rfl] at hbox
      exact hbox.elim
    have hfun : Lfun χ = χ.LFunction := by
      funext z
      simp [Lfun, NeZero.ne q]
    have hroot : χ.LFunction ρ = 0 := by simpa only [hfun] using hzero
    have hright := ZeroFamily373.primitive_zero_re_lt_one hq χ hprim hzero
    have hdist : ‖ρ - (1 + Complex.I * ρ.im)‖ ≤ r := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, zero_mul,
        mul_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.one_im,
        Complex.mul_im, one_mul, zero_add, sub_self, abs_zero]
      rw [abs_of_nonpos (by linarith : ρ.re - 1 ≤ 0)]
      have hj : H / log (X : ℝ) ≤ r := div_le_div_of_nonneg_right (by linarith) hlog.le
      linarith only [hnear, hj]
    have hbound := hlocal T hT q (hqP.trans hP) χ hprim ρ.im r him hnon hr hr8 {ρ}
      (by intro z hz; simpa only [mem_singleton.mp hz] using And.intro hroot hdist)
    have hscale : r * log T = (H + 2) / 2 := by
      rw [hlogT]
      dsimp [r]
      field_simp [hlog.ne']
    have hR : (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ C * ((H + 2) / 2) := by
      simpa only [sum_singleton, mul_assoc, hscale] using hbound
    change analyticOrderNatAt (Lfun χ) ρ ≤ _
    rw [hfun]
    exact_mod_cast hR.trans (Nat.le_ceil _)
  have hfinite := ZeroFamily373.EZero_finite X H T ((X : ℝ) ^ (0.41 : ℝ))
  have hcard : s.card ≤ M := by
    refine le_trans ?_ (hdistinct X hXd)
    rw [Set.ncard_eq_toFinset_card _ hfinite]
    exact card_le_card fun z hz => hfinite.mem_toFinset.mpr (hS z hz)
  calc
    _ ≤ ∑ _z ∈ s, ⌈C * ((H + 2) / 2)⌉₊ := sum_le_sum hord
    _ = s.card * ⌈C * ((H + 2) / 2)⌉₊ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end LeanLab.LPZ2007
