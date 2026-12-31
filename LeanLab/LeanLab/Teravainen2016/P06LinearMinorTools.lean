/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, pages 43 to 44.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.LinearMinorReindex

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- Expand the prime-index sum in the shifted product window of display 10.13. -/
theorem linArcPrimeIndices_sum_eq_product {K b : ℤ} {X ℓ d : ℕ}
    (hK : 0 < K) (hℓ : 0 < ℓ) (u : ℤ → ℂ) :
    (∑ n ∈ linArcPrimeIndices K b X ℓ d, u (K * (n : ℤ) + b - 1)) =
      ∑ p ∈ (range ((K * (2 * (X : ℤ)) + b - 1).toNat + 1)).filter
        (fun p : ℕ => p.Prime ∧
          K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
          (ℓ : ℤ) * p < K * (2 * (X : ℤ)) + b - 1 ∧
          (ℓ : ℤ) * p ≡ b - 1 [ZMOD K] ∧
          (ℓ : ℤ) * p ≡ -1 [ZMOD (d : ℤ)]), u ((ℓ : ℤ) * p) := by
  classical
  let f (n : ℕ) := ((K * (n : ℤ) + b - 1) / (ℓ : ℤ)).toNat
  have hℓZ : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hf {n p : ℕ} (he : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) : f n = p := by
    dsimp only [f]
    rw [show K * (n : ℤ) + b - 1 = (ℓ : ℤ) * p by linarith only [he],
      Int.mul_ediv_cancel_left _ hℓZ.ne', Int.toNat_natCast]
  apply Finset.sum_nbij f
  · intro n hn
    obtain ⟨hn, ⟨p, hp, he⟩, hd⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    have hL : (X : ℤ) ≤ n := by exact_mod_cast hlo
    have hU : (n : ℤ) < 2 * (X : ℤ) := by exact_mod_cast hhi
    have hUpper : (ℓ : ℤ) * p < K * (2 * (X : ℤ)) + b - 1 := by
      linarith only [he, mul_lt_mul_of_pos_left hU hK]
    have hp_le : (p : ℤ) ≤ (ℓ : ℤ) * p := by
      have h1 : (1 : ℤ) ≤ ℓ := hℓZ
      simpa using mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg p)
    rw [hf he]
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hp, ?_, hUpper, ?_, ?_⟩
    · have := hp_le.trans_lt hUpper
      omega
    · linarith only [he, mul_le_mul_of_nonneg_left hL hK.le]
    · exact (Int.modEq_of_dvd ⟨n, by linarith only [he]⟩).symm
    · apply (Int.modEq_of_dvd ?_).symm
      convert hd using 1
      linarith only [he]
  · intro n hn m hm hnm
    obtain ⟨_, ⟨p, _, hp⟩, _⟩ := mem_filter.mp hn
    obtain ⟨_, ⟨q, _, hq⟩, _⟩ := mem_filter.mp hm
    rw [hf hp, hf hq] at hnm
    subst q
    have he : K * (n : ℤ) = K * (m : ℤ) := by linarith only [hp, hq]
    exact Int.ofNat.inj (mul_left_cancel₀ hK.ne' he)
  · intro p hp
    obtain ⟨_, hp, hL, hU, hmod, hd⟩ := mem_filter.mp hp
    obtain ⟨v, hv⟩ := hmod.symm.dvd
    have hLv : (X : ℤ) ≤ v := by
      apply le_of_mul_le_mul_left _ hK
      linarith only [hv, hL]
    have hUv : v < 2 * (X : ℤ) := by
      apply lt_of_mul_lt_mul_left _ hK.le
      linarith only [hv, hU]
    have hnV : (v.toNat : ℤ) = v := Int.toNat_of_nonneg ((Int.natCast_nonneg X).trans hLv)
    have he : K * (v.toNat : ℤ) + b = (ℓ : ℤ) * p + 1 := by
      rw [hnV]
      linarith only [hv]
    refine ⟨v.toNat, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ⟨p, hp, he⟩, ?_⟩, hf he⟩
    · exact_mod_cast hnV.symm ▸ hLv
    · exact_mod_cast hnV.symm ▸ hUv
    · convert hd.symm.dvd using 1
      linarith only [he]
  · intro n hn
    obtain ⟨_, ⟨p, _, he⟩, _⟩ := mem_filter.mp hn
    rw [hf he, show K * (n : ℤ) + b - 1 = (ℓ : ℤ) * p by linarith only [he]]

/-- The prime is large enough that both scale congruence filters follow from the product. -/
theorem linArcPrime_scale_conditions {K b : ℤ} {X ℓ d p n : ℕ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 1 < X) (hn : X ≤ n)
    (hℓ : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10))
    (hp : p.Prime) (hprod : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1)
    (hd : (d : ℤ) ∣ K * (n : ℤ) + b) :
    (K : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (p : ℝ) ∧
      Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ ℓ.Coprime d := by
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hXpos : (0 : ℝ) < X := by positivity
  have hnorm : (K : ℝ) * X ≤ (ℓ : ℝ) * p := by
    have hZn : (X : ℤ) ≤ n := by exact_mod_cast hn
    have hz : K * (X : ℤ) ≤ (ℓ : ℤ) * p := by
      linarith only [hprod, hb, mul_le_mul_of_nonneg_left hZn hK.le]
    exact_mod_cast hz
  have hpbound : (K : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (p : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hXpos ((9 : ℝ) / 10))
    calc
      (K : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((9 : ℝ) / 10) =
          (K : ℝ) * X := by
        rw [mul_assoc, ← Real.rpow_add hXpos, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num,
          Real.rpow_one]
      _ ≤ (ℓ : ℝ) * p := hnorm
      _ ≤ (p : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [mul_comm (ℓ : ℝ)]
        exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
  have hKp : K < (p : ℤ) := by
    have hlt : (K : ℝ) < (p : ℝ) :=
      (lt_mul_of_one_lt_right hKr (Real.one_lt_rpow hXr (by norm_num : (0 : ℝ) < 1 / 10))).trans_le hpbound
    exact_mod_cast hlt
  have hpK : p.Coprime K.natAbs :=
    Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.mpr hK.ne')
      (by exact_mod_cast (Int.natAbs_of_nonneg hK.le).symm ▸ hKp) hp
  refine ⟨hpbound, ?_, ?_⟩
  · calc
      Int.gcd (ℓ : ℤ) K = Int.gcd ((ℓ : ℤ) * p) K := by
        simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using
          (hpK.gcd_mul_right_cancel ℓ).symm
      _ = Int.gcd (b - 1) K := by
        rw [show (ℓ : ℤ) * p = K * (n : ℤ) + (b - 1) by linarith only [hprod]]
        exact Int.gcd_mul_left_add_left K (b - 1) (n : ℤ)
  · obtain ⟨v, hv⟩ := hd
    have hg : Int.gcd ((ℓ : ℤ) * p) (d : ℤ) = 1 := by
      rw [show (ℓ : ℤ) * p = (d : ℤ) * v + -1 by linarith only [hprod, hv]]
      simp
    have hg' : (ℓ * p).Coprime d := by
      simpa only [Nat.Coprime, Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using hg
    exact hg'.coprime_mul_right

/-- Display 10.13 with exact endpoints and with the redundant scale congruences removed. -/
theorem linArcPrime_eq_shifted_products {K b : ℤ} {X d : ℕ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 1 < X) (ξ : ℝ) (g : ℕ → ℂ) :
    linArcPrime K b X (fun n => eC (ξ * n)) g d =
      eC (ξ / (K : ℝ) * (1 - (b : ℝ))) *
        ∑ ℓ ∈ Ioc 0 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊, g ℓ *
          ∑ p ∈ (range ((K * (2 * (X : ℤ)) + b - 1).toNat + 1)).filter
            (fun p : ℕ => p.Prime ∧
              K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
              (ℓ : ℤ) * p < K * (2 * (X : ℤ)) + b - 1 ∧
              (ℓ : ℤ) * p ≡ b - 1 [ZMOD K] ∧
              (ℓ : ℤ) * p ≡ -1 [ZMOD (d : ℤ)]),
            eC (ξ / (K : ℝ) * (((ℓ : ℤ) * p : ℤ) : ℝ)) := by
  classical
  let H := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
  let I := Ioc 0 H
  let S := linArcScales K b X d
  let P (ℓ : ℕ) := linArcPrimeIndices K b X ℓ d
  have hsub : S ⊆ I := by
    intro ℓ hℓ
    obtain ⟨hpos, hle⟩ := mem_Icc.mp (mem_filter.mp hℓ).1
    exact mem_Ioc.mpr ⟨hpos, hle⟩
  have hfiber (ℓ : ℕ) (hℓ : ℓ ∈ I) (hn : ℓ ∉ S) : P ℓ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n h
    obtain ⟨hwin, ⟨p, hp, he⟩, hd⟩ := mem_filter.mp h
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hℓ
    have hℓR : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hc := linArcPrime_scale_conditions hK hb hX (mem_Ico.mp hwin).1 hℓR hp he hd
    exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hc.2⟩)
  have hphase (n : ℕ) : eC (ξ * n) = eC (ξ / (K : ℝ) * (1 - (b : ℝ))) *
      eC (ξ / (K : ℝ) * ((K * (n : ℤ) + b - 1 : ℤ) : ℝ)) := by
    rw [← efs_eC_add]
    congr 1
    push_cast
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
    ring
  unfold linArcPrime
  change (∑ ℓ ∈ S, g ℓ * ∑ n ∈ P ℓ, eC (ξ * n)) = _
  rw [sum_subset hsub (fun ℓ hℓ hnot => by simp [hfiber ℓ hℓ hnot])]
  simp_rw [hphase, ← mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun ℓ hℓ => ?_
  dsimp only [P]
  rw [linArcPrimeIndices_sum_eq_product hK (mem_Ioc.mp hℓ).1
    (fun z => eC (ξ / (K : ℝ) * (z : ℝ)))]
  ring

/-- Reindex the weighted divisor convolution on the full hyperbolic range. -/
theorem weighted_divisor_convolution_eq (H : ℕ) (a b F : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 H, F n * ∑ km ∈ n.divisorsAntidiagonal, a km.1 * b km.2) =
      ∑ k ∈ Ioc 0 H, ∑ m ∈ Ioc 0 (H / k), F (k * m) * (a k * b m) := by
  classical
  let I := Ioc 0 H
  have hexpand :
      (∑ n ∈ I, F n * ∑ km ∈ n.divisorsAntidiagonal, a km.1 * b km.2) =
        ∑ km ∈ I ×ˢ I, ∑ n ∈ I,
          if km.1 * km.2 = n then F n * (a km.1 * b km.2) else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn₀, hnH⟩ := mem_Ioc.mp hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn₀.ne' hnH, mul_sum, sum_filter]
  rw [hexpand, sum_product]
  simp_rw [sum_ite_eq]
  refine sum_congr rfl fun k hk => ?_
  have hk₀ := (mem_Ioc.mp hk).1
  rw [← sum_filter]
  congr 1
  ext m
  simp only [I, mem_filter, mem_Ioc]
  rw [Nat.le_div_iff_mul_le hk₀, mul_comm m k]
  constructor
  · rintro ⟨⟨hm, _⟩, _, hp⟩
    exact ⟨hm, hp⟩
  · rintro ⟨hm, hp⟩
    exact ⟨⟨hm, (Nat.le_mul_of_pos_left _ hk₀).trans hp⟩, Nat.mul_pos hk₀ hm, hp⟩


/-- Choose the convolution coefficients uniformly across the sieve moduli in display 10.13. -/
theorem linArcPrime_convType_expand_uniform {K b : ℤ} {X : ℕ} {σ : ℝ} {g : ℕ → ℂ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 1 < X) (ξ : ℝ) (hg : ConvType X σ g) :
    let H := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
    let S (d ℓ : ℕ) := (range ((K * (2 * (X : ℤ)) + b - 1).toNat + 1)).filter
      (fun p : ℕ => p.Prime ∧
        K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
        (ℓ : ℤ) * p < K * (2 * (X : ℤ)) + b - 1 ∧
        (ℓ : ℤ) * p ≡ b - 1 [ZMOD K] ∧
        (ℓ : ℤ) * p ≡ -1 [ZMOD (d : ℤ)])
    ∃ a c : ℕ → ℂ,
      (∀ k, ‖a k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      (∀ k, ‖c k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      ∀ d : ℕ, linArcPrime K b X (fun n => eC (ξ * n)) g d =
        eC (ξ / (K : ℝ) * (1 - (b : ℝ))) *
          ∑ k ∈ Ioc 0 H, ∑ m ∈ Ioc 0 (H / k),
            if (X : ℝ) ^ (1 / σ) ≤ k ∧ (k : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ) then
              (∑ p ∈ S d (k * m), eC (ξ / (K : ℝ) * (((k * m : ℕ) : ℤ) * p : ℤ))) *
                (a k * c m)
            else 0 := by
  classical
  dsimp only
  obtain ⟨a, c, ha, hc, hg⟩ := hg
  refine ⟨a, c, ha, hc, fun d => ?_⟩
  let A (k : ℕ) :=
    if (X : ℝ) ^ (1 / σ) ≤ k ∧ (k : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ) then a k else 0
  have hconv (ℓ : ℕ) : g ℓ = ∑ km ∈ ℓ.divisorsAntidiagonal, A km.1 * c km.2 := by
    rw [hg, sum_filter]
    refine sum_congr rfl fun km _ => ?_
    dsimp only [A]
    split_ifs <;> simp
  rw [linArcPrime_eq_shifted_products hK hb hX]
  congr 1
  conv_lhs =>
    arg 2
    intro ℓ
    rw [mul_comm, hconv]
  rw [weighted_divisor_convolution_eq]
  refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
  dsimp only [A]
  split_ifs <;> simp

/-- Open the convolution and preserve the exact hyperbolic cutoff in display 10.13. -/
theorem linArcPrime_convType_expand {K b : ℤ} {X d : ℕ} {σ : ℝ} {g : ℕ → ℂ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 1 < X) (ξ : ℝ) (hg : ConvType X σ g) :
    let H := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
    let S (ℓ : ℕ) := (range ((K * (2 * (X : ℤ)) + b - 1).toNat + 1)).filter
      (fun p : ℕ => p.Prime ∧
        K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
        (ℓ : ℤ) * p < K * (2 * (X : ℤ)) + b - 1 ∧
        (ℓ : ℤ) * p ≡ b - 1 [ZMOD K] ∧
        (ℓ : ℤ) * p ≡ -1 [ZMOD (d : ℤ)])
    ∃ a c : ℕ → ℂ,
      (∀ k, ‖a k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      (∀ k, ‖c k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      linArcPrime K b X (fun n => eC (ξ * n)) g d =
        eC (ξ / (K : ℝ) * (1 - (b : ℝ))) *
          ∑ k ∈ Ioc 0 H, ∑ m ∈ Ioc 0 (H / k),
            if (X : ℝ) ^ (1 / σ) ≤ k ∧ (k : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ) then
              (∑ p ∈ S (k * m), eC (ξ / (K : ℝ) * (((k * m : ℕ) : ℤ) * p : ℤ))) *
                (a k * c m)
            else 0 := by
  obtain ⟨a, c, ha, hc, h⟩ := linArcPrime_convType_expand_uniform hK hb hX ξ hg
  exact ⟨a, c, ha, hc, h d⟩

/-- Regroup a prime factor and a convolution coefficient, with the cutoff still enforced. -/
theorem weighted_prime_product_eq_grouped (R H : ℕ) (c F : ℕ → ℂ) (pOK : ℕ → Prop) :
    (∑ m ∈ Ioc 0 R, ∑ p ∈ Ioc 0 (R / m),
      if m ≤ H ∧ p.Prime ∧ pOK p then F (m * p) * c m else 0) =
        ∑ r ∈ Ioc 0 R, F r *
          ∑ p ∈ r.primeFactors.filter (fun p => r / p ≤ H ∧ pOK p), c (r / p) := by
  classical
  let A (m : ℕ) := if m ≤ H then c m else 0
  let B (p : ℕ) : ℂ := if p.Prime ∧ pOK p then 1 else 0
  have hpairs (r : ℕ) (hr : 0 < r) :
      (∑ mp ∈ r.divisorsAntidiagonal, A mp.1 * B mp.2) =
        ∑ p ∈ r.primeFactors.filter (fun p => r / p ≤ H ∧ pOK p), c (r / p) := by
    let S := r.divisorsAntidiagonal.filter (fun mp : ℕ × ℕ =>
      mp.1 ≤ H ∧ mp.2.Prime ∧ pOK mp.2)
    have hS : (∑ mp ∈ r.divisorsAntidiagonal, A mp.1 * B mp.2) = ∑ mp ∈ S, c mp.1 := by
      rw [sum_filter]
      refine sum_congr rfl fun mp _ => ?_
      by_cases hm : mp.1 ≤ H <;> by_cases hp : mp.2.Prime ∧ pOK mp.2 <;> simp [A, B, hm, hp]
    rw [hS]
    apply Finset.sum_nbij' Prod.snd (fun p => (r / p, p))
    · intro mp hmp
      obtain ⟨hmp, hH, hp, hOK⟩ := mem_filter.mp hmp
      have he := (Nat.mem_divisorsAntidiagonal.mp hmp).1
      have hd : mp.2 ∣ r := ⟨mp.1, by rw [← he, mul_comm]⟩
      have he' : r / mp.2 = mp.1 := by rw [← he, Nat.mul_div_cancel _ hp.pos]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hr.ne'⟩, he' ▸ hH, hOK⟩
    · intro p hp
      obtain ⟨hp, hH, hOK⟩ := mem_filter.mp hp
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd, hr.ne'⟩,
        hH, hp, hOK⟩
    · intro mp hmp
      obtain ⟨hmp, _, hp, _⟩ := mem_filter.mp hmp
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hmp
      simp only [← hprod, Nat.mul_div_cancel _ hp.pos]
    · intro p _
      rfl
    · intro mp hmp
      obtain ⟨hmp, _, hp, _⟩ := mem_filter.mp hmp
      rw [← (Nat.mem_divisorsAntidiagonal.mp hmp).1, Nat.mul_div_cancel _ hp.pos]
  calc
    _ = ∑ m ∈ Ioc 0 R, ∑ p ∈ Ioc 0 (R / m), F (m * p) * (A m * B p) := by
      refine sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
      by_cases hm : m ≤ H <;> by_cases hp : p.Prime ∧ pOK p <;> simp [A, B, hm, hp]
    _ = _ := by
      rw [← weighted_divisor_convolution_eq]
      exact sum_congr rfl fun r hr => congrArg (F r * ·) (hpairs r (mem_Ioc.mp hr).1)


/-- The bilinear form after display 10.13, with the original convolution cutoff inside the cofactor sum. -/
theorem linArcPrime_eq_grouped_bilinear {K b : ℤ} {X : ℕ} {σ : ℝ} {g : ℕ → ℂ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 1 < X) (ξ : ℝ) (hg : ConvType X σ g) :
    let H := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
    let U := K * (2 * (X : ℤ)) + b - 1
    let R := U.toNat
    ∃ a c : ℕ → ℂ,
      (∀ k, ‖a k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      (∀ k, ‖c k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
      ∀ d : ℕ,
      let F (k r : ℕ) : ℂ :=
        if K * (X : ℤ) + b - 1 ≤ (k : ℤ) * r ∧ (k : ℤ) * r < U ∧
          (k : ℤ) * r ≡ b - 1 [ZMOD K] ∧ (k : ℤ) * r ≡ -1 [ZMOD (d : ℤ)]
          then eC (ξ / (K : ℝ) * ((k : ℤ) * r : ℤ)) else 0
      linArcPrime K b X (fun n => eC (ξ * n)) g d =
        eC (ξ / (K : ℝ) * (1 - (b : ℝ))) *
          ∑ k ∈ Ioc 0 H,
            if (X : ℝ) ^ (1 / σ) ≤ k ∧ (k : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ) then
              a k * (∑ r ∈ Ioc 0 R, F k r *
                ∑ p ∈ r.primeFactors.filter (fun p => r / p ≤ H / k), c (r / p))
            else 0 := by
  classical
  intro H U R
  obtain ⟨a, c, ha, hc, he⟩ := linArcPrime_convType_expand_uniform hK hb hX ξ hg
  refine ⟨a, c, ha, hc, ?_⟩
  intro d F
  let P (k r : ℕ) : Prop := K * (X : ℤ) + b - 1 ≤ (k : ℤ) * r ∧ (k : ℤ) * r < U ∧
    (k : ℤ) * r ≡ b - 1 [ZMOD K] ∧ (k : ℤ) * r ≡ -1 [ZMOD (d : ℤ)]
  have hF (k r : ℕ) : F k r =
      if P k r then eC (ξ / (K : ℝ) * ((k : ℤ) * r : ℤ)) else 0 := rfl
  have hXU : (X : ℤ) ≤ U := by
    dsimp only [U]
    have hK₁ : 1 ≤ K := hK
    have hp := mul_le_mul_of_nonneg_right hK₁ (show 0 ≤ 2 * (X : ℤ) by positivity)
    linarith only [hp, hb, Int.natCast_nonneg X]
  have hUR : (R : ℤ) = U := Int.toNat_of_nonneg ((Int.natCast_nonneg X).trans hXU)
  have hHR : H ≤ R := by
    have hHX : H ≤ X := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX.le)
        (by norm_num : (9 : ℝ) / 10 ≤ 1)).trans (le_of_eq (Real.rpow_one _)))
    exact hHX.trans (by exact_mod_cast (hUR.symm ▸ hXU))
  rw [he d]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk₀ := (mem_Ioc.mp hk).1
  by_cases hkS : (X : ℝ) ^ (1 / σ) ≤ k ∧ (k : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)
  · simp only [ite_eq_left hkS]
    let G (k m : ℕ) := ∑ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ P k (m * p)),
      eC (ξ / (K : ℝ) * (((k * m : ℕ) : ℤ) * p : ℤ))
    have hrow (m : ℕ) (hm : 0 < m) :
        G k m * c m = ∑ p ∈ Ioc 0 (R / m), if p.Prime then F k (m * p) * c m else 0 := by
      have hsets :
          (range (R + 1)).filter (fun p => p.Prime ∧ P k (m * p)) =
            (Ioc 0 (R / m)).filter (fun p => p.Prime ∧ P k (m * p)) := by
        refine Finset.ext fun p => ?_
        simp only [mem_filter, mem_range, mem_Ioc]
        constructor
        · rintro ⟨_, hp, hP⟩
          have hk₁ : (1 : ℤ) ≤ k := by exact_mod_cast hk₀
          have hmp' : ((m * p : ℕ) : ℤ) ≤ (k : ℤ) * (m * p : ℕ) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁
              (show (0 : ℤ) ≤ ((m * p : ℕ) : ℤ) by positivity)
          have hmp : m * p ≤ R := by
            exact_mod_cast hmp'.trans (hUR.symm ▸ hP.2.1.le)
          exact ⟨⟨hp.pos, (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hmp)⟩, hp, hP⟩
        · rintro ⟨⟨_, hpR⟩, hp, hP⟩
          exact ⟨Nat.lt_succ_of_le (hpR.trans (Nat.div_le_self _ _)), hp, hP⟩
      dsimp only [G]
      rw [sum_mul, hsets, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime <;> by_cases hP : P k (m * p)
      all_goals simp only [hF, hp, hP, and_true, true_and, false_and, ite_true, ite_false]
      · congr 3
        push_cast
        ring
      all_goals simp
    have hsum :
        (∑ m ∈ Ioc 0 (H / k), G k m * c m) = ∑ r ∈ Ioc 0 R, F k r *
          ∑ p ∈ r.primeFactors.filter (fun p => r / p ≤ H / k), c (r / p) := by
      calc
        _ = ∑ m ∈ Ioc 0 (H / k), ∑ p ∈ Ioc 0 (R / m),
            if p.Prime then F k (m * p) * c m else 0 :=
          sum_congr rfl fun m hm => hrow m (mem_Ioc.mp hm).1
        _ = ∑ m ∈ Ioc 0 R, ∑ p ∈ Ioc 0 (R / m),
            if m ≤ H / k ∧ p.Prime ∧ True then F k (m * p) * c m else 0 := by
          have hI : (Ioc 0 R).filter (fun m => m ≤ H / k) = Ioc 0 (H / k) := by
            ext m
            simp only [mem_filter, mem_Ioc]
            have h := (Nat.div_le_self H k).trans hHR
            omega
          rw [← hI, sum_filter]
          refine sum_congr rfl fun m _ => ?_
          by_cases hm : m ≤ H / k <;> simp [hm]
        _ = _ := by simpa only [and_true] using weighted_prime_product_eq_grouped R (H / k) c (F k) (fun _ => True)
    rw [← hsum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hG : G k m =
        ∑ p ∈ (range (R + 1)).filter (fun p : ℕ => p.Prime ∧
          K * (X : ℤ) + b - 1 ≤ ((k * m : ℕ) : ℤ) * p ∧ ((k * m : ℕ) : ℤ) * p < U ∧
          ((k * m : ℕ) : ℤ) * p ≡ b - 1 [ZMOD K] ∧
          ((k * m : ℕ) : ℤ) * p ≡ -1 [ZMOD (d : ℤ)]),
          eC (ξ / (K : ℝ) * (((k * m : ℕ) : ℤ) * p : ℤ)) := by
      simp only [G, P, Nat.cast_mul, mul_assoc]
    rw [hG]
    ring
  · simp only [ite_eq_right hkS, sum_const_zero]

/-- The regrouped prime factor coefficients in Section 10.5 retain a divisor-square bound. -/
theorem linArcPrime_grouped_coeff_bound {X : ℝ} {r : ℕ}
    (hX : 1 < X) (hr : 0 < r) (hrX : (r : ℝ) < X ^ (2 : ℕ))
    (c w : ℕ → ℂ)
    (hc : ∀ m, ‖c m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m)
    (hw : ∀ m, ‖w m‖ ≤ 1) :
    ‖∑ p ∈ r.primeFactors.filter (fun p : ℕ => X ^ ((1 : ℝ) / 10) ≤ (p : ℝ)),
      c (r / p) * w (r / p)‖ ≤ 19 * (((Nat.divisors r).card : ℝ) ^ 2 * Real.log r) := by
  classical
  let S := r.primeFactors.filter (fun p : ℕ => X ^ ((1 : ℝ) / 10) ≤ (p : ℝ))
  let D := ((Nat.divisors r).card : ℝ) ^ 2 * Real.log r
  have hbase : 1 ≤ X ^ ((1 : ℝ) / 10) := Real.one_le_rpow hX.le (by norm_num)
  have hprod : (∏ p ∈ S, (p : ℝ)) ≤ (r : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hr ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r))
  have hcard : S.card ≤ 19 := by
    by_contra! h
    have hlow : (X ^ ((1 : ℝ) / 10)) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact prod_le_prod₀ (fun _ _ => zero_le_one.trans hbase) (fun _ hp => (mem_filter.mp hp).2)
    have hEq : (X ^ ((1 : ℝ) / 10)) ^ (20 : ℕ) = X ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X), ← Real.rpow_natCast]
      congr 1
      norm_num
    exact hrX.not_ge (hEq ▸ (pow_le_pow_right₀ hbase (show 20 ≤ S.card by omega)).trans
      (hlow.trans hprod))
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (Real.log_nonneg hr₁)
  have hterm (p : ℕ) (hp : p ∈ S) : ‖c (r / p) * w (r / p)‖ ≤ D := by
    have hpM := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    have hdiv : r / p ∣ r := Nat.div_dvd_of_dvd hpM.2.1
    have hm : 0 < r / p := Nat.pos_of_dvd_of_pos hdiv hr
    have hmr : (0 : ℝ) < (r / p : ℕ) := by exact_mod_cast hm
    have hlog : Real.log (r / p : ℕ) ≤ Real.log r :=
      Real.log_le_log hmr (by exact_mod_cast Nat.div_le_self r p)
    have hτ : ((Nat.divisors (r / p)).card : ℝ) ≤ (Nat.divisors r).card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hr.ne' hdiv)
    calc
      _ ≤ ‖c (r / p)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hw _)
      _ ≤ ((Nat.divisors (r / p)).card : ℝ) ^ 2 * Real.log (r / p : ℕ) := hc _
      _ ≤ D := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2) hlog
        (Real.log_nonneg (by exact_mod_cast hm)) (sq_nonneg _)
  calc
    _ ≤ ∑ p ∈ S, ‖c (r / p) * w (r / p)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, D := sum_le_sum hterm
    _ = (S.card : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD

/-- Split the common divisor from the two factors before applying the reduced residue condition. -/
theorem linArcPrime_split_product_gcd (K k r : ℕ) (hK : 0 < K) :
    let δ := (k * r).gcd K
    let a := k.gcd K
    let b := r.gcd (K / a)
    a ∣ k ∧ b ∣ r ∧ δ = a * b ∧
      k * r = δ * ((k / a) * (r / b)) ∧ ((k / a) * (r / b)).Coprime (K / δ) := by
  dsimp only
  let a := k.gcd K
  let b := r.gcd (K / a)
  have ha : 0 < a := Nat.gcd_pos_of_pos_right k hK
  have hak : a * (k / a) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k K)
  have hb : 0 < b := Nat.gcd_pos_of_pos_right r
    (Nat.div_pos (Nat.gcd_le_right k hK) ha)
  have hbr : b * (r / b) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r (K / a))
  have hδ : (k * r).gcd K = a * b := linear_product_gcd_split K k r hK
  have hprod : k * r = (a * b) * ((k / a) * (r / b)) := by
    calc
      _ = (a * (k / a)) * (b * (r / b)) := by rw [hak, hbr]
      _ = _ := by ac_rfl
  have hquot : (k * r) / ((k * r).gcd K) = (k / a) * (r / b) := by
    rw [hδ, hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb)]
  exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_left _ _, hδ, hδ.symm ▸ hprod,
    hquot ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (k * r) hK)⟩

/-- Summing a uniform dyadic block estimate costs at most four times the logarithm of the scale. -/
theorem sum_le_of_dyadic_bounds (S : Finset ℕ) {X : ℕ} (hX : 2 ≤ X)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ X) (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ j, 2 ^ j ≤ X →
      ∑ n ∈ S.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)), f n ≤ B) :
    ∑ n ∈ S, f n ≤ 4 * Real.log X * B := by
  classical
  let J := range (X.log2 + 1)
  have hX₀ : X ≠ 0 := by omega
  have hmap (n : ℕ) (hn : n ∈ S) : n.log2 ∈ J := by
    refine mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 hX₀).mpr ?_))
    exact (Nat.log2_self_le (hS n hn).1.ne').trans (hS n hn).2
  have hcount : (J.card : ℝ) ≤ 4 * Real.log X := by
    have htwo : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogX : 1 / 2 ≤ Real.log X :=
      htwo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    have hp : (2 : ℝ) ^ X.log2 ≤ X := by exact_mod_cast Nat.log2_self_le hX₀
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    dsimp only [J]
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith only [hlogX, hl, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg X.log2)]
  calc
    (∑ n ∈ S, f n) = ∑ j ∈ J, ∑ n ∈ S.filter (fun n => n.log2 = j), f n :=
      (sum_fiberwise_of_maps_to hmap f).symm
    _ ≤ ∑ _j ∈ J, B := by
      refine sum_le_sum fun j hj => ?_
      have hEq : S.filter (fun n => n.log2 = j) =
          S.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
        ext n
        simp only [mem_filter]
        exact and_congr_right fun hn => Nat.log2_eq_iff (hS n hn).1.ne'
      rw [hEq]
      exact hblock j ((Nat.le_log2 hX₀).mp (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = (J.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hB

/-- The absolute-mass bound on the prime term before any minor arc cancellation. -/
theorem linArcPrime_absolute_mass (K b : ℤ) (X d : ℕ) (ξ : ℝ) (g : ℕ → ℂ) :
    ‖linArcPrime K b X (fun n => eC (ξ * n)) g d‖ ≤
      ∑ ℓ ∈ linArcScales K b X d, ‖g ℓ‖ * (linArcPrimeIndices K b X ℓ d).card := by
  unfold linArcPrime
  refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp_rw [eC_norm]
  rw [sum_const, nsmul_eq_mul, mul_one]


/-- A uniform phase replacement costs at most the replacement error times the prime mass. -/
theorem linArcPrime_perturbation_bound (K b : ℤ) (X d : ℕ) (u v g : ℕ → ℂ) {E : ℝ}
    (h : ∀ n ∈ win X, ‖u n - v n‖ ≤ E) :
    ‖linArcPrime K b X u g d - linArcPrime K b X v g d‖ ≤
      E * ∑ ℓ ∈ linArcScales K b X d, ‖g ℓ‖ * (linArcPrimeIndices K b X ℓ d).card := by
  classical
  unfold linArcPrime
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => ?_)
  rw [← mul_sub, norm_mul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ linArcPrimeIndices K b X ℓ d, E :=
      sum_le_sum fun n hn => h n (mem_filter.mp hn).1
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]


/-- CONDITIONAL on a uniform bound for the difference between the two product phases. -/
theorem linArcPrime_product_phase_perturbation {K b : ℤ} {X d : ℕ} (hK : 0 < K)
    (hb : 1 ≤ b) (hbK : b ≤ K) (ξ η : ℝ) (g : ℕ → ℂ) {E : ℝ}
    (hE : ∀ z : ℝ, 0 ≤ z → z ≤ 3 * (K : ℝ) * X → ‖eC (ξ * z) - eC (η * z)‖ ≤ E) :
    |‖linArcPrime K b X (fun n => eC ((K : ℝ) * ξ * n)) g d‖ -
      ‖linArcPrime K b X (fun n => eC ((K : ℝ) * η * n)) g d‖| ≤
      E * ∑ ℓ ∈ linArcScales K b X d, ‖g ℓ‖ * (linArcPrimeIndices K b X ℓ d).card := by
  let c := eC ((η - ξ) * ((b : ℝ) - 1))
  let u (n : ℕ) := eC ((K : ℝ) * ξ * n)
  let v (n : ℕ) := eC ((K : ℝ) * η * n)
  have hc : ‖c‖ = 1 := eC_norm _
  have hphase (n : ℕ) (hn : n ∈ win X) : ‖u n - c * v n‖ ≤ E := by
    obtain ⟨hnL, hnU⟩ := mem_Ico.mp hn
    have hKn : (0 : ℝ) < K := by exact_mod_cast hK
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hb₂ : (b : ℝ) ≤ K := by exact_mod_cast hbK
    have hnU' : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast hnU
    let z := (K : ℝ) * n + (b : ℝ) - 1
    have hz : 0 ≤ z := by
      dsimp only [z]
      linarith only [mul_nonneg hKn.le (Nat.cast_nonneg n), hb₁]
    have hzu : z ≤ 3 * (K : ℝ) * X := by
      dsimp only [z]
      calc
        _ ≤ (K : ℝ) * ((n : ℝ) + 1) := by nlinarith only [hb₂]
        _ ≤ (K : ℝ) * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hnU' hKn.le
        _ ≤ _ := by nlinarith only [mul_nonneg hKn.le (Nat.cast_nonneg X)]
    have he : u n - c * v n =
        eC (-ξ * ((b : ℝ) - 1)) * (eC (ξ * z) - eC (η * z)) := by
      simp only [u, v, c, mul_sub, ← efs_eC_add, z]
      congr 2 <;> ring
    rw [he, norm_mul, eC_norm, one_mul]
    exact hE z hz hzu
  have hlin : linArcPrime K b X (fun n => c * v n) g d = c * linArcPrime K b X v g d := by
    unfold linArcPrime
    simp only [Finset.mul_sum, mul_left_comm c]
  have hnorm : ‖linArcPrime K b X (fun n => c * v n) g d‖ = ‖linArcPrime K b X v g d‖ := by
    rw [hlin, norm_mul, hc, one_mul]
  change |‖linArcPrime K b X u g d‖ - ‖linArcPrime K b X v g d‖| ≤ _
  rw [← hnorm]
  exact (abs_norm_sub_norm_le _ _).trans (linArcPrime_perturbation_bound K b X d u (fun n => c * v n) g hphase)

end LeanLab.Teravainen2016.P06
