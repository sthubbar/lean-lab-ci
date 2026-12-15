/-
Khalfalah and Pintz 2006 page 141, display 78 and Table 1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.RomanovPeriod780

namespace LeanLab.LPZ2007

open Finset

/-- The bounded prime table from Algorithm J selects exactly the small
prime factors of the Mersenne number at each positive period. -/
theorem romanov_algorithmJ_table839 (P e : ℕ) (he : 0 < e) :
    ((Ioc 2 P).filter fun p => p.Prime ∧ xi p ∣ e) =
      (2 ^ e - 1).primeFactors.filter (fun p => 2 < p ∧ p ≤ P) := by
  have hM : 2 ^ e - 1 ≠ 0 := by
    have hpow := Nat.one_lt_pow he.ne' (by decide : 1 < 2)
    omega
  ext p
  simp only [mem_filter, mem_Ioc, Nat.mem_primeFactors]
  rw [romanov_period_divides780]
  simp [hM, and_assoc, and_left_comm, and_comm]

/-- The finite search returns the first positive exponent with residue one.
It returns top when the order exceeds the cutoff. -/
theorem romanov_algorithmJ_first_return839 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (E : ℕ) :
    ((Icc 1 E).filter (fun e => (2 : ZMod p) ^ e = 1)).min =
      if xi p ≤ E then (xi p : WithTop ℕ) else ⊤ := by
  let S := (Icc 1 E).filter (fun e => (2 : ZMod p) ^ e = 1)
  change S.min = _
  have hpSqf : OddSqf p := ⟨hp.odd_of_ne_two hp2.ne', hp.squarefree⟩
  have hpos := (Lemma61Port.xi_spec_sqf hpSqf).1
  have hlo (e : ℕ) (he : e ∈ S) : xi p ≤ e := by
    obtain ⟨hE, hpow⟩ := mem_filter.mp he
    exact Nat.le_of_dvd (mem_Icc.mp hE).1 (orderOf_dvd_of_pow_eq_one hpow)
  split_ifs with h
  · have hm : xi p ∈ S := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpos, h⟩, pow_orderOf_eq_one (2 : ZMod p)⟩
    exact le_antisymm (min_le hm) (Finset.le_min fun e he => WithTop.coe_le_coe.mpr (hlo e he))
  · apply Finset.min_eq_top.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact h ((hlo e he).trans (mem_Icc.mp (mem_filter.mp he).1).2)

end LeanLab.LPZ2007
