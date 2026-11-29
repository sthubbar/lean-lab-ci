import LeanLab.ExceptionalSet.TotientLower737

/-! A convergent majorant for both divisor sums on page 359 of P0082.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset

/-- A positive power of the denominator makes the common divisor envelope uniformly summable. -/
theorem divisor_weighted_bound (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ M r : ℕ, 1 ≤ M → 1 ≤ r → M.Coprime r →
      ∀ S : Finset ℕ, (∀ q ∈ S, 1 ≤ q ∧ r ∣ q) →
        (r : ℝ) * ∑ q ∈ S, (q : ℝ) ^ (1 - s) /
          ((q.totient : ℝ) * ((q / M.gcd q).totient : ℝ)) ≤ C * M.divisors.card := by
  classical
  obtain ⟨A, hA, hφ⟩ := totient_lower (s / 4) (by positivity)
  let t := -1 - s / 2
  let Z := ∑' j : ℕ, (j : ℝ) ^ t
  have hZ : Summable (fun j : ℕ => (j : ℝ) ^ t) :=
    Real.summable_nat_rpow.mpr (by dsimp [t]; linarith)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨A ^ 2 * Z + 1, by positivity, fun M r hM hr hcop S hS => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have point (q : ℕ) (hq : q ∈ S) :
      (q : ℝ) ^ (1 - s) / ((q.totient : ℝ) * ((q / M.gcd q).totient : ℝ)) ≤
        A ^ 2 * ((M.gcd q : ℝ) * (q : ℝ) ^ t) := by
    have hq1 := (hS q hq).1
    let g := M.gcd q
    let l := q / g
    have hlg : l * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right M q)
    have hl : 1 ≤ l := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, Nat.zero_mul] at hlg
      omega
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hlgR : (l : ℝ) * g = q := by exact_mod_cast hlg
    have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hφl : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.mpr hl
    have ratio (n : ℕ) (hn : 1 ≤ n) :
        (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ (s / 4) := by
      apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hn : (0 : ℝ) < n.totient)).mpr
      calc (n : ℝ) ≤ _ := hφ n hn
           _ = _ := by ring
    have hlq : (l : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q g
    have hprod := mul_le_mul (ratio q hq1) ((ratio l hl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg l) hlq (by positivity)) hA))
      (by positivity) (by positivity)
    have hpow : (q : ℝ) ^ (s / 4) * (q : ℝ) ^ (s / 4) *
        (q : ℝ) ^ (-1 - s) = (q : ℝ) ^ t := by
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1
      dsimp [t]
      ring
    change (q : ℝ) ^ (1 - s) / ((q.totient : ℝ) * l.totient) ≤ _
    calc _ = ((q : ℝ) / q.totient * ((l : ℝ) / l.totient)) *
          ((g : ℝ) * (q : ℝ) ^ (-1 - s)) := by
            rw [show (1 : ℝ) - s = 2 + (-1 - s) by ring, Real.rpow_add hq0, Real.rpow_two]
            field_simp
            linear_combination -hlgR
         _ ≤ (A * (q : ℝ) ^ (s / 4) * (A * (q : ℝ) ^ (s / 4))) *
           ((g : ℝ) * (q : ℝ) ^ (-1 - s)) := mul_le_mul_of_nonneg_right hprod (by positivity)
         _ = _ := by rw [← hpow]; dsimp [g]; ring
  have hgroup := Feed1122DivisorEnvelope.sum_gcd_mul_le M r hM hcop S
    (fun q hq => (hS q hq).2) (fun q => (q : ℝ) ^ t) (fun _ => by positivity)
  have inner (d : ℕ) (hd : d ∈ M.divisors) :
      (d : ℝ) * ∑ q ∈ S.filter (fun q => d * r ∣ q), (q : ℝ) ^ t ≤ Z / r := by
    let a := d * r
    let V := S.filter fun q => a ∣ q
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have ha1 : 1 ≤ a := Nat.mul_pos hd1 hr
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have ha0 : (0 : ℝ) < a := by linarith
    have factor (q : ℕ) (hq : q ∈ V) : a * (q / a) = q :=
      Nat.mul_div_cancel' (mem_filter.mp hq).2
    have inj : Set.InjOn (fun q : ℕ => q / a) (V : Set ℕ) := by
      intro u hu v hv he
      exact (factor u hu).symm.trans ((congrArg (a * ·) he).trans (factor v hv))
    have hsum : ∑ q ∈ V, (q : ℝ) ^ t =
        (a : ℝ) ^ t * ∑ j ∈ V.image (fun q => q / a), (j : ℝ) ^ t := by
      rw [sum_image inj, mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [← Real.mul_rpow ha0.le (Nat.cast_nonneg _), ← Nat.cast_mul, factor q hq]
    have hzle := hZ.sum_le_tsum (V.image fun q => q / a) (fun _ _ => by positivity)
    have haexp : (a : ℝ) ^ t ≤ (a : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le haR
      dsimp [t]
      linarith
    change (d : ℝ) * (∑ q ∈ V, (q : ℝ) ^ t) ≤ _
    rw [hsum]
    calc _ ≤ (d : ℝ) * ((a : ℝ)⁻¹ * Z) :=
              mul_le_mul_of_nonneg_left (mul_le_mul haexp hzle (sum_nonneg fun _ _ => by positivity)
                (by positivity)) (by positivity)
         _ = _ := by dsimp [a]; push_cast; field_simp
  have hsum : ∑ q ∈ S, (M.gcd q : ℝ) * (q : ℝ) ^ t ≤ (M.divisors.card : ℝ) * (Z / r) :=
    hgroup.trans ((sum_le_sum inner).trans_eq (by simp [nsmul_eq_mul]))
  calc _ ≤ (r : ℝ) * (A ^ 2 * ∑ q ∈ S, (M.gcd q : ℝ) * (q : ℝ) ^ t) := by
            apply mul_le_mul_of_nonneg_left _ hr0.le
            rw [mul_sum]
            exact sum_le_sum point
       _ ≤ (r : ℝ) * (A ^ 2 * ((M.divisors.card : ℝ) * (Z / r))) := by gcongr
       _ = (A ^ 2 * Z) * (M.divisors.card : ℝ) := by field_simp
       _ ≤ _ := by gcongr; linarith

end LeanLab.ExceptionalSet.Task737
