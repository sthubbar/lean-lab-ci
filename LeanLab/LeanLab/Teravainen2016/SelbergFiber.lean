import LeanLab.Teravainen2016.SelbergCollapse
import LeanLab.Teravainen2016.G1TailExpansion

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016

/-- Both divisor support facts used in the y sum hold at every sieve level. -/
theorem sieve_divisor_support_all {w : ℕ} {z : ℝ} {d : ℕ} (hd : d ∣ envelopingPrimeProduct w z) :
    Squarefree d ∧ ∀ p ∈ d.primeFactors, w < p := by
  have hs : Squarefree (envelopingPrimeProduct w z) := squarefree_prod_primes _ (fun p hp => (mem_filter.mp hp).2.1)
  exact ⟨hs.squarefree_of_dvd hd,fun p hp => efs_prime_gt (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd)⟩


/-- The lcm fiber identity from the Selberg calculation on page 16, with
the necessary upper bound on m. -/
theorem lcm_fiber_within_level {w : ℕ} {z : ℝ} {d m : ℕ}
    (hm : m ∣ envelopingPrimeProduct w z) (hdm : d ∣ m) (hmz : (m:ℝ) ≤ z) :
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ (Nat.lcm d δ:ℝ) ≤ z ∧ Nat.lcm d δ = m} =
      (fun e : ℕ => (m/d)*e) '' {e | e ∣ d} := by
  have hms := (sieve_divisor_support_all hm).1
  have hm0 := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero (envelopingPrimeProduct_ne_zero w z))
  have hd0 := Nat.pos_of_dvd_of_pos hdm hm0
  let k := m/d
  have hdk : k*d=m := Nat.div_mul_cancel hdm
  have hk : 0<k := Nat.pos_of_mul_pos_right (by rwa [hdk] : 0 < k*d)
  have hkd : k.Coprime d := Nat.coprime_of_squarefree_mul (hdk.symm ▸ hms)
  ext δ
  constructor
  · rintro ⟨_,_,_,he⟩
    refine ⟨Nat.gcd d δ, Nat.gcd_dvd_left _ _,?_⟩
    have hg := Nat.gcd_mul_lcm d δ
    rw [he,← hdk] at hg
    change k*Nat.gcd d δ = δ
    exact Nat.eq_of_mul_eq_mul_left hd0 (by nlinarith only [hg])
  · rintro ⟨e,he,rfl⟩
    change e ∣ d at he
    have he0 := Nat.pos_of_dvd_of_pos he hd0
    have hke : k*e ∣ m := hdk ▸ Nat.mul_dvd_mul_left k he
    have hL : Nat.lcm d (k*e) = m := by
      apply Nat.dvd_antisymm (Nat.lcm_dvd hdm hke)
      rw [← hdk]
      exact hkd.mul_dvd_of_dvd_of_dvd ((dvd_mul_right k e).trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
    exact ⟨Nat.mul_pos hk he0,Nat.le_floor ((show ((k*e:ℕ):ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm0 hke).trans hmz),
      (show ((Nat.lcm d (k*e):ℕ):ℝ) ≤ z by rw [hL]; exact hmz),hL⟩

#print axioms sieve_divisor_support_all
#print axioms lcm_fiber_within_level
end LeanLab.Teravainen2016
