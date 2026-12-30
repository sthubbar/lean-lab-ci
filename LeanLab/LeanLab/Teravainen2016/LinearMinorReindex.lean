/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, page 43, display 10.13.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06LinearMinor

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- Reindex the prime phase by the product in display 10.13.
The interval endpoints retain the exact affine shift. -/
theorem linArcPrimeIndices_sum_eq_product_phase {K b : ℤ} (hK : 0 < K)
    (X ℓ d : ℕ) (ξ : ℝ) :
    (∑ n ∈ linArcPrimeIndices K b X ℓ d, eC (ξ * n)) =
      eC (-(ξ / (K : ℝ)) * ((b : ℝ) - 1)) *
        ∑ t ∈ (Ico (K * (X : ℤ) + b - 1) (K * (2 * (X : ℤ)) + b - 1)).filter
          (fun t : ℤ => K ∣ t - (b - 1) ∧ (d : ℤ) ∣ t + 1 ∧
            ∃ p : ℕ, p.Prime ∧ t = (ℓ : ℤ) * p),
          eC ((ξ / (K : ℝ)) * (t : ℝ)) := by
  let f : ℕ ↪ ℤ := ⟨fun n => K * (n : ℤ) + b - 1, by
    intro n m he
    have hmul : K * (n : ℤ) = K * (m : ℤ) := by dsimp at he; linarith
    exact_mod_cast mul_left_cancel₀ hK.ne' hmul⟩
  have hf (n : ℕ) : f n = K * (n : ℤ) + b - 1 := rfl
  have hmap : (linArcPrimeIndices K b X ℓ d).map f =
      (Ico (K * (X : ℤ) + b - 1) (K * (2 * (X : ℤ)) + b - 1)).filter
        (fun t : ℤ => K ∣ t - (b - 1) ∧ (d : ℤ) ∣ t + 1 ∧
          ∃ p : ℕ, p.Prime ∧ t = (ℓ : ℤ) * p) := by
    ext t
    simp only [linArcPrimeIndices, win, mem_map, mem_filter, mem_Ico]
    constructor
    · rintro ⟨n, ⟨⟨hlo, hhi⟩, ⟨p, hp, hprod⟩, hdiv⟩, rfl⟩
      rw [hf]
      have hlo' : (X : ℤ) ≤ n := by exact_mod_cast hlo
      have hhi' : (n : ℤ) < 2 * (X : ℤ) := by exact_mod_cast hhi
      refine ⟨⟨?_, ?_⟩, ⟨(n : ℤ), by ring⟩, ?_, p, hp, ?_⟩
      · linarith only [mul_le_mul_of_nonneg_left hlo' hK.le]
      · linarith only [mul_lt_mul_of_pos_left hhi' hK]
      · convert hdiv using 1
        ring
      · linarith only [hprod]
    · rintro ⟨⟨hlo, hhi⟩, ⟨q, hq⟩, hdiv, p, hp, hprod⟩
      have hqlo : (X : ℤ) ≤ q := by
        apply (mul_le_mul_iff_right₀ hK).mp
        linarith only [hlo, hq, mul_comm (X : ℤ) K, mul_comm q K]
      have hqhi : q < 2 * (X : ℤ) := by
        apply (mul_lt_mul_iff_right₀ hK).mp
        linarith only [hhi, hq, mul_comm (2 * (X : ℤ)) K, mul_comm q K]
      have hqn : (q.toNat : ℤ) = q := Int.toNat_of_nonneg ((Int.natCast_nonneg X).trans hqlo)
      have ht : f q.toNat = t := by rw [hf, hqn]; linarith only [hq]
      refine ⟨q.toNat, ⟨⟨?_, ?_⟩, ⟨p, hp, ?_⟩, ?_⟩, ht⟩
      · exact_mod_cast (show (X : ℤ) ≤ (q.toNat : ℤ) by rwa [hqn])
      · exact_mod_cast (show (q.toNat : ℤ) < 2 * (X : ℤ) by rwa [hqn])
      · rw [hf, hqn] at ht
        rw [hqn]
        linarith only [ht, hprod]
      · rw [hf, hqn] at ht
        rw [hqn, show K * q + b = t + 1 by linarith only [ht]]
        exact hdiv
  rw [← hmap, sum_map, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← efs_eC_add, hf]
  congr 1
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast
  field_simp
  ring

/-- Dividing the affine product congruence by its common divisor
gives a reduced residue for the smaller modulus. -/
theorem linear_product_reduced_residue {K c t : ℤ} (hK : 0 < K)
    (ht : K ∣ t - c) :
    let δ : ℤ := Int.gcd c K
    δ ∣ t ∧ (t / δ ≡ c / δ [ZMOD K / δ]) ∧ IsCoprime (c / δ) (K / δ) := by
  intro δ
  have hδc : δ ∣ c := Int.gcd_dvd_left _ _
  have hδK : δ ∣ K := Int.gcd_dvd_right _ _
  have hδt : δ ∣ t := by
    simpa using dvd_add (hδK.trans ht) hδc
  have hδne : δ ≠ 0 := by
    change (Int.gcd c K : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_right c hK.ne').ne'
  have hmod : c ≡ t [ZMOD K] := Int.modEq_of_dvd ht
  refine ⟨hδt, Int.ModEq.mul_left_cancel' hδne ?_, ?_⟩
  · simpa only [Int.mul_ediv_cancel_of_dvd hδt, Int.mul_ediv_cancel_of_dvd hδc,
      Int.mul_ediv_cancel_of_dvd hδK] using hmod.symm
  · exact Int.isCoprime_iff_gcd_eq_one.mpr
      (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right hK.ne')

/-- The product gcd can be extracted from the two factors in order. -/
theorem linear_product_gcd_split (K k r : ℕ) (hK : 0 < K) :
    let a := k.gcd K
    (k * r).gcd K = a * r.gcd (K / a) := by
  intro a
  have ha : 0 < a := Nat.gcd_pos_of_pos_right k hK
  have hk : a * (k / a) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hK' : a * (K / a) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : (k / a).Coprime (K / a) := Nat.coprime_div_gcd_div_gcd ha
  calc
    (k * r).gcd K = (a * ((k / a) * r)).gcd (a * (K / a)) := by rw [← mul_assoc, hk, hK']
    _ = a * ((k / a) * r).gcd (K / a) := Nat.gcd_mul_left _ _ _
    _ = a * r.gcd (K / a) := by rw [hcop.gcd_mul_left_cancel r]

/-- A single nonzero reduced sieve residue works for all divisors of a
common multiple that is coprime to the affine modulus. -/
theorem linear_product_uniform_sieve_residue {K c D : ℤ} (hK : 0 < K) (hD : 0 < D)
    (hcop : IsCoprime K D) :
    let δ : ℤ := Int.gcd c K
    ∃ r : ℤ, r ≠ 0 ∧ ∀ d : ℤ, d ∣ D →
      IsCoprime r d ∧ ∀ t : ℤ, K ∣ t - c →
        ((d ∣ t + 1) ↔ t / δ ≡ r [ZMOD d]) := by
  intro δ
  have hδD : IsCoprime δ D :=
    hcop.of_isCoprime_of_dvd_left (Int.gcd_dvd_right _ _)
  obtain ⟨u, v, hbez⟩ := hδD
  let k : ℤ := |u| + 1
  let r : ℤ := -u + k * D
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hr : 0 < r := by
    have hb := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ D by omega) hk
    dsimp [r, k] at *
    linarith only [hb, le_abs_self u]
  have hrD : IsCoprime r D := by
    refine ⟨-δ, v + δ * k, ?_⟩
    dsimp only [r]
    linear_combination hbez
  refine ⟨r, hr.ne', fun d hd => ⟨hrD.of_isCoprime_of_dvd_right hd, ?_⟩⟩
  intro t ht
  let s := t / δ
  have hδt : δ ∣ t := (linear_product_reduced_residue hK ht).1
  have hs : δ * s = t := Int.mul_ediv_cancel_of_dvd hδt
  have hshift : r ≡ -u [ZMOD d] := by
    apply Int.modEq_of_dvd
    have hdiv : d ∣ k * D := dvd_mul_of_dvd_right hd k
    simpa only [r, sub_add_cancel_left] using dvd_neg.mpr hdiv
  change (d ∣ t + 1) ↔ s ≡ r [ZMOD d]
  rw [show (s ≡ r [ZMOD d]) ↔ s ≡ -u [ZMOD d] from
        ⟨fun h => h.trans hshift, fun h => h.trans hshift.symm⟩]
  have hmod : (s ≡ -u [ZMOD d]) ↔ d ∣ s + u := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
  rw [hmod]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨u * w + v * (D / d) * s, ?_⟩
    have hDd := Int.mul_ediv_cancel_of_dvd hd
    calc
      s + u = u * (t + 1) + v * D * s := by
        rw [← hs]
        linear_combination -s * hbez
      _ = _ := by linear_combination u * hw - v * s * hDd
  · rintro ⟨w, hw⟩
    refine ⟨δ * w + v * (D / d), ?_⟩
    have hDd := Int.mul_ediv_cancel_of_dvd hd
    calc
      t + 1 = δ * (s + u) + v * D := by
        rw [← hs]
        linear_combination -hbez
      _ = _ := by linear_combination δ * hw - v * hDd

/-- All moduli in the linear sieve sum admit the same reduced residue
after the affine product gcd is divided out. -/
theorem linArcModuli_uniform_reduced_residue {K : ℤ} (hK : 0 < K) (b : ℤ) (X : ℕ) (ρ : ℝ) :
    let δ : ℤ := Int.gcd (b - 1) K
    ∃ r : ℤ, r ≠ 0 ∧ ∀ d ∈ linArcModuli K X ρ,
      IsCoprime r (d : ℤ) ∧ ∀ t : ℤ, K ∣ t - (b - 1) →
        (((d : ℤ) ∣ t + 1) ↔ t / δ ≡ r [ZMOD (d : ℤ)]) := by
  intro δ
  let S := linArcModuli K X ρ
  let D : ℤ := ∏ d ∈ S, (d : ℤ)
  have hD : 0 < D := by
    refine prod_pos fun d hd => ?_
    obtain ⟨_, ps, heq, _, hp, _⟩ := (mem_filter.mp hd).2.1
    have hdpos : 0 < d := heq ▸ List.prod_pos (fun p hp' => (hp p hp').1.pos)
    exact_mod_cast hdpos
  have hcop : IsCoprime K D :=
    IsCoprime.prod_right fun d hd => (mem_filter.mp hd).2.2.symm
  obtain ⟨r, hr, H⟩ := linear_product_uniform_sieve_residue (c := b - 1) hK hD hcop
  exact ⟨r, hr, fun d hd => H d (dvd_prod_of_mem (fun i : ℕ => (i : ℤ)) hd)⟩

#print axioms linArcPrimeIndices_sum_eq_product_phase
#print axioms linear_product_reduced_residue
#print axioms linear_product_gcd_split
#print axioms linear_product_uniform_sieve_residue
#print axioms linArcModuli_uniform_reduced_residue

end LeanLab.Teravainen2016.P06
