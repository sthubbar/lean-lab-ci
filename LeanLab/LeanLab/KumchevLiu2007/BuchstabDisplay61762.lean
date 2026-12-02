/-
P0088 page 18 display 61 with the cutoff convention of page 4 display 10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 18 display 61. For a prime divisor p of m, the cofactor is
p rough exactly when p is the least prime divisor. -/
theorem rough_cofactor_eq_minFac762 (m p : ℕ) (hp : p.Prime) (hpm : p ∣ m) :
    roughWeight (p : ℝ) (m / p) = if p = m.minFac then 1 else 0 := by
  have hm1 : m ≠ 1 := fun h => hp.not_dvd_one (h ▸ hpm)
  have hr := Nat.minFac_prime hm1
  by_cases h : p = m.minFac
  · rw [ite_eq_left h, roughWeight]
    refine ite_eq_left (fun q hq hqd => ?_)
    have hqm : q ∣ m := hqd.trans (Nat.div_dvd_of_dvd hpm)
    rw [h]
    exact_mod_cast Nat.minFac_le_of_dvd hq.two_le hqm
  · rw [ite_eq_right h]
    have hdiv : m.minFac ∣ m / p := by
      have hprod : m.minFac ∣ p * (m / p) := by
        rw [Nat.mul_div_cancel' hpm]
        exact Nat.minFac_dvd m
      rcases hr.dvd_mul.mp hprod with h₁ | h₂
      · exact (h ((Nat.prime_dvd_prime_iff_eq hr hp).mp h₁).symm).elim
      · exact h₂
    have hlt : m.minFac < p := lt_of_le_of_ne (Nat.minFac_le_of_dvd hp.two_le hpm) (Ne.symm h)
    exact roughWeight_eq_zero_of_small_prime hr hdiv (by exact_mod_cast hlt)

/-- P0088 page 18 display 61 with the endpoint convention of display 10.
Increasing the rough cutoff from w to z removes the integers whose least
prime lies from w inclusive to z exclusive. -/
theorem buchstab_display61_strict762 (w z : ℝ) (hwz : w ≤ z) (m : ℕ) (hm0 : m ≠ 0) :
    roughWeight z m = roughWeight w m -
      ∑ p ∈ m.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        roughWeight (p : ℝ) (m / p) := by
  classical
  rcases eq_or_ne m 1 with rfl | hm1
  · have hone (v : ℝ) : roughWeight v 1 = 1 := by
      unfold roughWeight
      exact ite_eq_left (fun p hp hd => (hp.not_dvd_one hd).elim)
    simp [hone]
  have hrp := Nat.minFac_prime hm1
  have hrd := Nat.minFac_dvd m
  let R : ℝ := m.minFac
  have hR (v : ℝ) : roughWeight v m = if v ≤ R then 1 else 0 := by
    unfold roughWeight
    have hiff : (∀ p : ℕ, p.Prime → p ∣ m → v ≤ (p : ℝ)) ↔ v ≤ R := by
      constructor
      · exact fun h => h m.minFac hrp hrd
      · intro h p hp hpd
        refine h.trans ?_
        dsimp only [R]
        exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpd
    rw [propext hiff]
  let S := m.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hS : m.minFac ∈ S ↔ w ≤ R ∧ R < z := by
    simp [S, R, Nat.mem_primeFactors, hrp, hrd, hm0]
  have hsum : (∑ p ∈ S, roughWeight (p : ℝ) (m / p)) =
      if m.minFac ∈ S then (1 : ℂ) else 0 := by
    calc
      _ = ∑ p ∈ S, if p = m.minFac then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
        exact rough_cofactor_eq_minFac762 m p hpp hpd
      _ = _ := by simp
  change roughWeight z m = roughWeight w m - ∑ p ∈ S, roughWeight (p : ℝ) (m / p)
  rw [hR, hR, hsum]
  by_cases hz : z ≤ R
  · simp [hz, hwz.trans hz, hS, not_lt_of_ge hz]
  · by_cases hw : w ≤ R
    · simp [hz, hw, hS, lt_of_not_ge hz]
    · simp [hz, hw, hS]

/-- P0088 page 18 display 61. With the strict rough indicator of display 10,
the printed endpoint convention fails for m equal to two, w equal to two
and z equal to three. -/
theorem buchstab_display61_printed_endpoint_fails762 :
    roughWeight 3 2 ≠ roughWeight 2 2 -
      ∑ p ∈ (2 : ℕ).primeFactors.filter (fun p : ℕ => (2 : ℝ) < p ∧ (p : ℝ) ≤ 3),
        roughWeight (p : ℝ) (2 / p) := by
  have hEmpty : (2 : ℕ).primeFactors.filter (fun p : ℕ => (2 : ℝ) < p ∧ (p : ℝ) ≤ 3) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hpN, hpL, _⟩ := Finset.mem_filter.mp hp
    have hpd := Nat.dvd_of_mem_primeFactors hpN
    have hp₂ : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hpd
    exact (not_lt_of_ge hp₂) hpL
  rw [hEmpty, Finset.sum_empty, sub_zero, roughWeight_eq_one_of_le_two 2 (by norm_num),
    roughWeight_eq_zero_of_small_prime Nat.prime_two (dvd_refl 2) (by norm_num)]
  norm_num

/-- P0088 page 12, the initial condition in Lemma 3.6.
Below the square of the rough cutoff, the Buchstab density in the main
sum is the reciprocal logarithm. -/
theorem buchstab_initial_density762 (w : ℝ → ℝ)
    (hbase : ∀ t : ℝ, 1 < t → t ≤ 2 → w t = t⁻¹)
    (z m : ℝ) (hz : 2 ≤ z) (hzm : z < m) (hm : m ≤ z ^ 2) :
    w (Real.log m / Real.log z) / Real.log z = (Real.log m)⁻¹ := by
  have hz0 : 0 < z := by linarith
  have hm0 : 0 < m := hz0.trans hzm
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  have hlo : 1 < Real.log m / Real.log z := by
    rw [lt_div_iff₀ hlz, one_mul]
    exact Real.log_lt_log hz0 hzm
  have hhi : Real.log m / Real.log z ≤ 2 := by
    rw [div_le_iff₀ hlz]
    have h := Real.log_le_log hm0 hm
    rwa [Real.log_pow] at h
  rw [hbase _ hlo hhi]
  field_simp

end LeanLab.KumchevLiu2007.BlockSplit628
