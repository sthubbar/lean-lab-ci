/-
Cai 2002 pages 601 and 602 displays 4.1 to 4.7. Finite specialization
of the Rosser sieve to the reciprocal totient density.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp118
import LeanLab.Cai2002.RosserDimension781
import LeanLab.Cai2002.RosserLower781

open Finset Real
open LeanLab.AlmostPrimeSums.Decomp1527b
noncomputable section
namespace LeanLab.Cai2002

/-- The Cai sequence in an exact q-divisible slice obeys both finite
Rosser estimates using the reciprocal totient density. Cai pages 600 to 602,
displays 4.1 to 4.7. The upper range extends through ratio five. -/
theorem cai_finite_jr781 :
    ∃ Eupper Elower : ℝ, 0 < Eupper ∧ 0 < Elower ∧ ∀ (N : ℕ), Even N → 2 ≤ z1 N →
      ∀ (q : ℕ) (D : ℝ),
        let S := (caiSequence118 N).filter (fun a => q ∣ a)
        let P := LeanLab.ChenExplicit.primesBelowIn
          {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N)
        let PP := ∏ p ∈ P, p
        let V := ∏ p ∈ P, (1 - caiDensity118 p)
        let R := ∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < D),
          |((S.filter (fun n : ℕ => d ∣ n)).card : ℝ) -
            (S.card : ℝ) * caiDensity118 d|
        let s := log D / log (z1 N)
        (z1 N ≤ D → D ≤ (z1 N) ^ 5 → ((Asift N 0.95 q).card : ℝ) ≤
          (sieveUpper306 s + Eupper * log D ^ (-(1 / 3 : ℝ))) * (S.card : ℝ) * V + R) ∧
        ((z1 N) ^ 2 ≤ D →
          (sieveLower306 s - Elower * log D ^ (-(1 / 3 : ℝ))) * (S.card : ℝ) * V - R ≤
            ((Asift N 0.95 q).card : ℝ)) := by
  classical
  obtain ⟨K, hK, hden⟩ := cai_reciprocal_totient_dimension781
  obtain ⟨Eupper, hEupper, hUpper⟩ := jr_upper K hK
  obtain ⟨Elower, hElower, hLower⟩ := cai_jr_lower_global781 K hK
  refine ⟨Eupper, Elower, hEupper, hElower, ?_⟩
  intro N he hz q D
  let S := (caiSequence118 N).filter (fun a => q ∣ a)
  let P := LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N)
  let PP : ℕ := ∏ p ∈ P, p
  have hpP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p.Coprime N := by
    simp only [P, LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
    exact hp.2
  have hPP : PP.primeFactors = P := Nat.primeFactors_prod fun p hp => (hpP p hp).1
  have hOdd (p : ℕ) (hp : p ∈ P) : 2 < p := by
    have hs : p ≠ 2 := by
      intro h
      subst p
      exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num) (dvd_refl 2)
        (even_iff_two_dvd.mp he)) (hpP 2 hp).2
    have := (hpP p hp).1.two_le
    omega
  let A : BoundingSieve :=
    { support := S
      prodPrimes := PP
      prodPrimes_squarefree := squarefree_primesBelowIn306 (fun _ hp => hp.1) _
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := S.card
      nu := caiDensity118
      nu_mult := caiDensity118_multiplicative
      nu_pos_of_prime := by
        intro p hp hd
        change 0 < 1 / (Nat.totient p : ℝ)
        exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos))
      nu_lt_one_of_prime := by
        intro p hp hd
        have hm : p ∈ PP.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hp, hd, (squarefree_primesBelowIn306
            (P := {p : ℕ | p.Prime ∧ p.Coprime N}) (fun _ hp => hp.1) (z1 N)).ne_zero⟩
        rw [hPP] at hm
        exact (caiDensity118_prime N p he hp (hpP p hm).2).2 }
  have hcut : ∀ p ∈ A.prodPrimes.primeFactors, (p : ℝ) < z1 N := by
    change ∀ p ∈ PP.primeFactors, (p : ℝ) < z1 N
    rw [hPP]
    exact fun p hp => (mem_primesBelowIn306 (fun _ h => h.1) hp).2
  have hlinear : LinearDensity A K := by
    intro y x hy hyx
    change (∏ p ∈ PP.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) < x),
      (1 - caiDensity118 p)⁻¹) ≤ _
    rw [hPP]
    refine le_trans (le_of_eq ?_)
      (hden P (fun p hp => ⟨(hpP p hp).1, hOdd p hp⟩) y x hy hyx)
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := (hpP p (mem_filter.mp hp).1).1
    change (1 - 1 / (Nat.totient p : ℝ))⁻¹ = _
    rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_lt.le, Nat.cast_one]
  have hsift : A.siftedSum = ((Asift N 0.95 q).card : ℝ) := by
    change (∑ a ∈ S, if PP.Coprime a then (1 : ℝ) else 0) = _
    simp only [← Finset.sum_filter, Nat.coprime_comm (n := PP), Finset.sum_const, nsmul_eq_mul,
      mul_one]
    exact_mod_cast cai_sifted_q_card306 N q
  have hrem (d : ℕ) : A.rem d =
      ((S.filter (fun n : ℕ => d ∣ n)).card : ℝ) - (S.card : ℝ) * caiDensity118 d := by
    change (∑ n ∈ S, if d ∣ n then (1 : ℝ) else 0) - caiDensity118 d * (S.card : ℝ) = _
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_comm (caiDensity118 d)]
  refine ⟨?_, ?_⟩
  · intro hD hDz
    let u := log D / log (z1 N)
    have hlz := log_pos (show 1 < z1 N by linarith)
    have hu1 : 1 ≤ u :=
      (le_div_iff₀ hlz).mpr (by simpa only [one_mul] using log_le_log (by linarith) hD)
    have hu5 : u ≤ 5 := by
      apply (div_le_iff₀ hlz).mpr
      simpa only [log_pow, Nat.cast_ofNat] using log_le_log (show 0 < D by linarith) hDz
    have hF : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u = sieveUpper306 u :=
      (jr1965F_eq_Fsieve759 hu1 hu5).symm.trans (cai_jr_profiles781 u (by linarith)).1
    have hb := hUpper A (z1 N) D hz hD hDz hcut hlinear (Nat.cast_nonneg _)
    rw [hsift, hF] at hb
    simp only [hrem] at hb
    dsimp only [A] at hb
    rw [hPP] at hb
    simpa only [P, PP, S, mul_assoc, mul_left_comm, mul_comm] using hb
  · intro hD
    have hb := hLower A (z1 N) D hz hD hcut hlinear (Nat.cast_nonneg _)
    rw [hsift] at hb
    simp only [hrem] at hb
    dsimp only [A] at hb
    rw [hPP] at hb
    simpa only [P, PP, S, mul_assoc, mul_left_comm, mul_comm] using hb

end LeanLab.Cai2002
