/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562

namespace LeanLab.Song2020.Lemma3Normalization786

open LeanLab.Song2020.State1562

noncomputable section

/-- Song page 3, Lemma 3, the singular series display. The local factor
equals the factored form in Rakhmonov, Rahmonov and Rakhmonov 2026, page 73,
when all three coefficients are one. -/
theorem singFactor_eq_factored786 (n : ℕ) (p : Nat.Primes) :
    singFactor n p =
      (1 + 1 / ((p : ℝ) - 1) ^ 3) *
        (if (p : ℕ) ∣ n then 1 - 1 / ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 3) else 1) := by
  by_cases hd : (p : ℕ) ∣ n
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hmul : 0 ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) :=
      mul_nonneg hsub.le (sub_nonneg.mpr hp)
    have hpoly : (0 : ℝ) < (p : ℝ) ^ 2 - 3 * (p : ℝ) + 3 := by nlinarith
    simp only [singFactor, hd, ite_true]
    set x := (p : ℝ) - 1
    set D := (p : ℝ) ^ 2 - 3 * (p : ℝ) + 3
    have hD : D = x ^ 2 - x + 1 := by dsimp [D, x]; ring
    field_simp [show x ≠ 0 from hsub.ne', show D ≠ 0 from hpoly.ne']
    rw [hD]
    ring
  · simp [singFactor, hd]

/-- Song page 3, Lemma 3. The singular series for odd n is bounded by
the fixed product with no prime divisors. -/
theorem singular3_le_at_one786 (n : ℕ) (hn : Odd n) :
    singular3 n ≤ singular3 1 := by
  have hpos (m : ℕ) (hm : Odd m) (p : Nat.Primes) : 0 < singFactor m p :=
    (lowerFactor_pos139 p).trans_le (lowerFactor_le_singFactor139 m hm p)
  have hlog (m : ℕ) : Summable (fun p : Nat.Primes => Real.log (singFactor m p)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singFactor_sub_one139 m)
  have hle (p : Nat.Primes) : singFactor n p ≤ singFactor 1 p := by
    have hndvd : ¬ (p : ℕ) ∣ 1 := Nat.dvd_one.not.mpr p.property.ne_one
    unfold singFactor
    rw [ite_eq_right hndvd]
    split_ifs
    · have hpr : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
      have hp : 0 ≤ (p : ℝ) - 1 := by linarith
      have hinv2 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      have hinv3 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 3 := by positivity
      linarith
    · rfl
  unfold singular3
  rw [← Real.rexp_tsum_eq_tprod (hpos n hn) (hlog n),
      ← Real.rexp_tsum_eq_tprod (hpos 1 (by decide)) (hlog 1)]
  exact Real.exp_le_exp.mpr
    ((hlog n).tsum_le_tsum (fun p => Real.log_le_log (hpos n hn p) (hle p)) (hlog 1))

/-- Song page 3, Lemma 3. Replacing log of n over three by log n in the
cubic denominator changes the main term by a fourth-logarithm error.
Compare Rakhmonov, Rahmonov and Rakhmonov 2026, pages 87 and 92. -/
theorem mainTerm_centered_log_error786 (n : ℕ) (hn : Odd n) (hn9 : 9 ≤ n) (y : ℝ) :
    |singular3 n * (3 * y ^ 2 / Real.log ((n : ℝ) / 3) ^ 3) - mainTerm n y| ≤
      (72 * Real.log 3 * singular3 1) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  let L := Real.log (n : ℝ)
  let J := Real.log ((n : ℝ) / 3)
  let c := Real.log 3
  have h9R : (9 : ℝ) ≤ n := by exact_mod_cast hn9
  have hnpos : (0 : ℝ) < n := by linarith
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hL2 : 2 * c ≤ L := by
    change 2 * Real.log 3 ≤ Real.log (n : ℝ)
    have he : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← he]
    exact Real.log_le_log (by norm_num) h9R
  have hJ : J = L - c := Real.log_div hnpos.ne' (by norm_num)
  have hL0 : 0 < L := by linarith
  have hJ0 : 0 < J := by linarith
  have hJle : J ≤ L := by linarith
  have hJ2 : L / 2 ≤ J := by linarith
  have hdiff : 0 ≤ 1 / J ^ 3 - 1 / L ^ 3 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hJ0.le hJle _))
  have hrecip : 1 / J ^ 3 - 1 / L ^ 3 ≤ 24 * c / L ^ 4 := by
    have hnum : c * (L ^ 2 + L * J + J ^ 2) ≤ 3 * c * L ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hJle hL0.le
      have h₂ := pow_le_pow_left₀ hJ0.le hJle 2
      have ha : L ^ 2 + L * J + J ^ 2 ≤ 3 * L ^ 2 := by linarith
      calc
        _ ≤ c * (3 * L ^ 2) := mul_le_mul_of_nonneg_left ha hc.le
        _ = _ := by ring
    have hden : L ^ 6 / 8 ≤ J ^ 3 * L ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ L / 2) hJ2 3
      calc
        _ = (L / 2) ^ 3 * L ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    calc
      _ = c * (L ^ 2 + L * J + J ^ 2) / (J ^ 3 * L ^ 3) := by
        have hc' : c = L - J := by linarith
        rw [hc']
        field_simp
        ring
      _ ≤ 3 * c * L ^ 2 / (L ^ 6 / 8) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by
        field_simp
        ring
  obtain ⟨K, hK, hsmall⟩ := singular_lower
  have hs0 := hK.trans_le (hsmall n hn)
  have he : singular3 n * (3 * y ^ 2 / J ^ 3) - mainTerm n y =
      (3 * singular3 n * y ^ 2) * (1 / J ^ 3 - 1 / L ^ 3) := by
    change singular3 n * (3 * y ^ 2 / J ^ 3) - singular3 n * (3 * y ^ 2 / L ^ 3) = _
    ring
  change |singular3 n * (3 * y ^ 2 / J ^ 3) - mainTerm n y| ≤ _
  rw [he, abs_of_nonneg (mul_nonneg (by positivity) hdiff)]
  calc
    _ ≤ (3 * singular3 n * y ^ 2) * (24 * c / L ^ 4) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = (72 * c * singular3 n) * (y ^ 2 / L ^ 4) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (singular3_le_at_one786 n hn) (by positivity)

end

end LeanLab.Song2020.Lemma3Normalization786
