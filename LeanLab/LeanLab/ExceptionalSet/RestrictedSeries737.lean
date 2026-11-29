import LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082
import LeanLab.HeathBrown1985.SingularSeries

/-! The Euler factors away from the exceptional conductor in P0015 page 365.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open LeanLab.HeathBrown1985 UpJ200.DQDisplay21P0082

/-- Removing the primes of the conductor from the series removes their Euler factors. -/
theorem restricted_singular_series (n r : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => if k.Coprime r then gm n k else 0)
      (∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor n p) := by
  classical
  let f (k : ℕ) := if k.Coprime r then gm n k else 0
  have hs : Summable (fun k => ‖f k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_abs_gm n hn)
    intro k
    simp only [f, Real.norm_eq_abs]
    split_ifs <;> simp
  have hf (a b : ℕ) (h : a.Coprime b) : f (a * b) = f a * f b := by
    simp only [f, Nat.coprime_mul_iff_left, gm_mul n h]
    split_ifs <;> simp_all
  have h := EulerProduct.eulerProduct_hasProd_mulIndicator (f := f)
    (by simp [f, gm_one]) (fun h => hf _ _ h) hs (by simp [f, gm_zero])
  have hp : HasProd (fun p : Nat.Primes => ∑' e : ℕ, f ((p : ℕ) ^ e)) (∑' k, f k) :=
    hasProd_subtype_iff_mulIndicator.mpr h
  have he (p : Nat.Primes) : (∑' e : ℕ, f ((p : ℕ) ^ e)) =
      if (p : ℕ) ∣ r then 1 else singFactor n p := by
    by_cases hd : (p : ℕ) ∣ r
    · rw [ite_eq_left hd]
      have hx (e : ℕ) : f ((p : ℕ) ^ e) = if e = 0 then 1 else 0 := by
        cases e with
        | zero => simp [f, gm_one]
        | succ e =>
          have hc : ¬ (p : ℕ).Coprime r := fun h => (p.property.coprime_iff_not_dvd.mp h) hd
          simp [f, Nat.coprime_pow_left_iff e.succ_pos, hc]
      simp_rw [hx]
      simp
    · rw [ite_eq_right hd]
      have hx (e : ℕ) : f ((p : ℕ) ^ e) = gm n ((p : ℕ) ^ e) :=
        ite_eq_left ((p.property.coprime_iff_not_dvd.mpr hd).pow_left e)
      simp_rw [hx]
      rw [gm_prime_pow_tsum n p p.property]
      by_cases hd' : (p : ℕ) ∣ n
      · simp [singFactor, Int.natCast_dvd_natCast, hd', vloc_dvd p.property hd']
      · simp [singFactor, Int.natCast_dvd_natCast, hd', vloc_not_dvd p.property hd']
        ring
  simpa only [← funext he, hp.tprod_eq] using hs.of_norm.hasSum

end LeanLab.ExceptionalSet.Task737
