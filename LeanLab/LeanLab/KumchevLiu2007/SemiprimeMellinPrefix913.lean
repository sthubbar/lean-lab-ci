import LeanLab.KumchevLiu2007.SPLIT_SPLIT_leaf_block_square_semiprime_primitive_energy_leaf_block_square_semiprime_primitive_energy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Ordered prime intervals for the semiprime contribution of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Task556a BlockSplit628 Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15, the semiprime term in the model. The prefix sum over
distinct products is an ordered sum over the smaller prime and a single
prime interval for the larger prime. -/
theorem distinctSemiprimePrefix_eq_primeWindows (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 0 < k)
    (hY : 0 < windowY X ε) :
    let M := Real.sqrt (windowY X ε)
    let L := ⌈M / 2⌉₊
    let U := min (⌈M⌉₊ - 1) (k - 1)
    (∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
      (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
      =
    ∑ p ∈ Task506b.primeWindow X B ε, χ p *
      (∑ r ∈ (Finset.Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime, χ r) := by
  classical
  intro M L U
  let S := (squareWindow (windowY X ε)).filter (fun m => m < k)
  let P := Task506b.primeWindow X B ε
  let R (p : ℕ) := (Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime
  have hM0 : 0 < M := Real.sqrt_pos.mpr hY
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hU0 : 0 < ⌈M⌉₊ := Nat.ceil_pos.mpr hM0
  have hYeq : Task506b.Y X ε = windowY X ε := rfl
  have hS (m : ℕ) : m ∈ S ↔ L ≤ m ∧ m ≤ U := by
    change m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k) ↔ _
    simp only [squareWindow, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, hlo, hhi⟩, hk'⟩
      have hlo' := Nat.ceil_le.mpr hlo
      have hhi' : m < ⌈M⌉₊ := Nat.lt_ceil.mpr hhi
      exact ⟨hlo', le_min (by omega) (by omega)⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨ha, hb⟩ := le_min_iff.mp hhi
      have hhi' : (m : ℝ) < M := Nat.lt_ceil.mp (by omega)
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hhi'.le), Nat.ceil_le.mp hlo, hhi'⟩,
        by omega⟩
  have hR (p r : ℕ) (hp : 0 < p) :
      r ∈ R p ↔ p < r ∧ p * r ∈ S ∧ r.Prime := by
    have hlo : (L - 1) / p < r ↔ L ≤ p * r := by
      rw [Nat.div_lt_iff_lt_mul hp, mul_comm r p, ← Nat.add_one_le_iff]
      have hL' : L - 1 + 1 = L := by omega
      rw [hL']
    have hhi : r ≤ U / p ↔ p * r ≤ U := by
      rw [Nat.le_div_iff_mul_le hp, mul_comm r p]
    change r ∈ (Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime ↔ _
    rw [hS]
    simp only [mem_filter, mem_Ioc, max_lt_iff, hlo, hhi]
    tauto
  change (∑ m ∈ S,
    (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
    = ∑ p ∈ P, χ p * ∑ r ∈ R p, χ r
  have hcoeff (m : ℕ) : (if IsSquare m then 0 else
      blockSquareSemiprimeWeight X B ε m) * χ m =
      if m ∈ Task506b.semiprimes X B ε ∧ ¬ IsSquare m then χ m else 0 := by
    by_cases hm : m ∈ Task506b.semiprimes X B ε <;>
      by_cases hs : IsSquare m <;> simp [hm, hs, blockSquareSemiprimeWeight]
  simp_rw [hcoeff, ← Finset.sum_filter, Finset.mul_sum]
  symm
  rw [Finset.sum_sigma' P R (fun p r => χ (p : ZMod q) * χ (r : ZMod q))]
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · rintro ⟨p, r⟩ hx
    obtain ⟨hpw, hrw⟩ := Finset.mem_sigma.mp hx
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    obtain ⟨hpr, hs, hr⟩ := (hR p r hp.pos).mp hrw
    have hns : ¬ IsSquare (p * r) := fun hs' =>
      hpr.ne ((semiprime_isSquare_iff hp hr).mp hs')
    have hsem : p * r ∈ Task506b.semiprimes X B ε := by
      obtain ⟨hsw, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hfin, hlo, hhi⟩ := Finset.mem_filter.mp hsw
      unfold Task506b.semiprimes
      rw [hYeq]
      exact Finset.mem_filter.mpr ⟨hfin, hlo, hhi, p, hpw, r, hr, hpr.le, rfl⟩
    exact Finset.mem_filter.mpr ⟨hs, hsem, hns⟩
  · rintro ⟨p, r⟩ hx ⟨p', r'⟩ hy he
    obtain ⟨hpw, hrw⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hpw', hrw'⟩ := Finset.mem_sigma.mp hy
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    have hp' : p'.Prime := (Finset.mem_filter.mp hpw').2.1
    obtain ⟨hpr, _, hr⟩ := (hR p r hp.pos).mp hrw
    obtain ⟨hpr', _, hr'⟩ := (hR p' r' hp'.pos).mp hrw'
    change p * r = p' * r' at he
    have hpd : p ∣ p' * r' := he ▸ dvd_mul_right p r
    rcases hp.dvd_mul.mp hpd with hpdl | hpdr
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hp').mp hpdl
      subst p'
      have her := Nat.eq_of_mul_eq_mul_left hp.pos he
      subst r'
      rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hr').mp hpdr
      subst r'
      rw [mul_comm p' p] at he
      have her := Nat.eq_of_mul_eq_mul_left hp.pos he
      omega
  · intro m hm
    obtain ⟨hs, hsem, hns⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, _, _, p, hpw, r, hr, hpr, hprod⟩ := Finset.mem_filter.mp hsem
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    have hstrict : p < r := hpr.lt_of_ne fun heq =>
      hns (hprod ▸ (semiprime_isSquare_iff hp hr).mpr heq)
    refine ⟨⟨p, r⟩, Finset.mem_sigma.mpr ⟨hpw, (hR p r hp.pos).mpr ?_⟩, hprod.symm⟩
    exact ⟨hstrict, hprod ▸ hs, hr⟩
  · rintro ⟨p, r⟩ _
    simp only [Nat.cast_mul, map_mul]

end LeanLab.KumchevLiu2007.Task913
