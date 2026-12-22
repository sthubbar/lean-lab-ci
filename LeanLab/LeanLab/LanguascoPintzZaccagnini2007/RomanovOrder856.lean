import LeanLab.LanguascoPintzZaccagnini2007.Lemma61
import LeanLab.LanguascoPintzZaccagnini2007.Links

/-!
Khalfalah and Pintz 2006 pages 132 and 140 to 141, displays 75 and 78.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical

/-- Group the Romanov series by the order of two. The inner sum is finite
because every positive odd squarefree integer of order `m` divides `2 ^ m - 1`. -/
theorem romanov_series_by_order856 :
    (∑' d : ℕ, seriesTerm d) =
      ∑' m : ℕ, ∑ d ∈ (2 ^ m - 1).divisors.filter (fun d => OddSqf d ∧ xi d = m),
        fd d / (m : ℝ) := by
  classical
  rw [← ((lemma61_proved : Summable seriesTerm).hasSum.tsum_fiberwise xi).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [_root_.tsum_subtype, sum_eq_tsum_indicator]
  apply tsum_congr
  intro d
  by_cases hd : OddSqf d ∧ xi d = m
  · have hm : m ≠ 0 := by
      have h := (xi_spec_sqf hd.1).1
      omega
    have hpow : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) hm
    have hdvd : d ∣ 2 ^ m - 1 := by
      rw [← hd.2]
      exact (xi_spec_sqf hd.1).2.2
    have hne : 2 ^ m - 1 ≠ 0 := by omega
    simp [Set.indicator, hd.1, hd.2, hdvd, hne, seriesTerm]
  · by_cases hxi : xi d = m
    · have hsqf : ¬ OddSqf d := fun h => hd ⟨h, hxi⟩
      simp [Set.indicator, hxi, hsqf, seriesTerm]
    · simp [Set.indicator, hxi]

/-- The positive order of two modulo an odd integer divides the exponent
exactly when the integer divides the corresponding Mersenne number. -/
theorem romanov_order_dvd_iff856 {d : ℕ} (hd : Odd d) (m : ℕ) :
    xi d ∣ m ↔ d ∣ 2 ^ m - 1 := by
  have hcast (k : ℕ) : (2 : ZMod d) ^ k = 1 ↔ 2 ^ k ≡ 1 [MOD d] := by
    simpa using ZMod.natCast_eq_natCast_iff (2 ^ k) 1 d
  have hs := xi_spec hd
  have horder : orderOf (2 : ZMod d) = xi d := by
    refine (orderOf_eq_iff hs.1).2 ⟨(hcast _).2 hs.2, ?_⟩
    intro k hk hkpos heq
    have hle : xi d ≤ k := Nat.sInf_le (by exact ⟨hkpos, (hcast _).1 heq⟩)
    omega
  rw [← horder, orderOf_dvd_iff_pow_eq_one, hcast]
  exact ⟨fun h => (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm,
    fun h => ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 h).symm⟩

/-- The cumulative divisor sum is the sum of the exact order sums over the
divisors of the order cutoff. This is the finite sum regrouping before inversion
in Khalfalah and Pintz displays 75 to 77. -/
theorem romanov_cumulative_order_sum856 (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ (2 ^ m - 1).divisors.filter OddSqf, fd d) =
      ∑ r ∈ m.divisors, ∑ d ∈ (2 ^ r - 1).divisors.filter (fun d => OddSqf d ∧ xi d = r),
        fd d := by
  classical
  let A := (2 ^ m - 1).divisors.filter OddSqf
  have hmap : ∀ d ∈ A, xi d ∈ m.divisors := by
    intro d hd
    obtain ⟨hdvd, hodd⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr
      ⟨(romanov_order_dvd_iff856 hodd.2.1 m).mpr (Nat.dvd_of_mem_divisors hdvd), hm.ne'⟩
  change (∑ d ∈ A, fd d) = _
  rw [← sum_fiberwise_of_maps_to hmap fd]
  refine sum_congr rfl fun r hr => ?_
  refine sum_congr ?_ fun _ _ => rfl
  have hrdvd := Nat.dvd_of_mem_divisors hr
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrdvd hm
  have hpow (n : ℕ) (hn : 0 < n) : 2 ^ n - 1 ≠ 0 := by
    have h := Nat.one_lt_two_pow hn.ne'
    omega
  ext d
  simp only [A, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hodd⟩, horder⟩
    have hd : d ∣ 2 ^ r - 1 :=
      (romanov_order_dvd_iff856 hodd.2.1 r).mp (by rw [horder])
    exact ⟨⟨hd, hpow r hrpos⟩, hodd, horder⟩
  · rintro ⟨_, hodd, horder⟩
    have hd : d ∣ 2 ^ m - 1 :=
      (romanov_order_dvd_iff856 hodd.2.1 m).mp (by rwa [horder])
    exact ⟨⟨⟨hd, hpow m hm⟩, hodd⟩, horder⟩

/-- The odd squarefree divisor sum is the product of the prime factors used
in the cumulative sums of Khalfalah and Pintz display 76. -/
theorem romanov_odd_divisor_product856 {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    (∑ d ∈ n.divisors.filter OddSqf, fd d) =
      ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) := by
  classical
  have hfilters : n.divisors.filter OddSqf = n.divisors.filter Squarefree := by
    ext d
    simp only [mem_filter]
    refine and_congr_right fun hd => ?_
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hn
    have hdodd := hodd.of_dvd_nat hdvd
    exact ⟨fun h => h.2.2, fun h => ⟨hdpos, hdodd, h⟩⟩
  rw [hfilters, Nat.sum_divisors_filter_squarefree hn.ne', prod_one_add]
  have hfac : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq]
    rfl
  rw [hfac]
  refine sum_congr rfl fun t ht => ?_
  have hsub := mem_powerset.mp ht
  have hp (p : ℕ) (h : p ∈ t) : p.Prime := Nat.prime_of_mem_primeFactors (hsub h)
  have hlt (p : ℕ) (h : p ∈ t) : 2 < p := by
    have hpo := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hsub h))
    have hge := (hp p h).two_le
    by_contra! hle
    have he : p = 2 := by omega
    rw [he] at hpo
    exact (by decide : ¬ Odd (2 : ℕ)) hpo
  have hprod : t.val.prod = ∏ p ∈ t, p := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  rw [hprod, fd, Nat.primeFactors_prod hp]
  rw [filter_true_of_mem hlt]

/-- Möbius inversion recovers the exact order weight from the cumulative
prime products in Khalfalah and Pintz displays 76 and 77. -/
theorem romanov_exact_order_from_products856 (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ (2 ^ m - 1).divisors.filter (fun d => OddSqf d ∧ xi d = m), fd d) =
      ∑ p ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℝ) *
        (∏ q ∈ (2 ^ p.2 - 1).primeFactors, (fun q : ℕ => 1 + 1 / ((q : ℝ) - 2)) q) := by
  classical
  have h (n : ℕ) (hn : 0 < n) :
      (∑ r ∈ n.divisors, ∑ d ∈ (2 ^ r - 1).divisors.filter (fun d => OddSqf d ∧ xi d = r),
        fd d) = ∏ q ∈ (2 ^ n - 1).primeFactors, (fun q : ℕ => 1 + 1 / ((q : ℝ) - 2)) q := by
    rw [← romanov_cumulative_order_sum856 n hn]
    have hpos : 0 < (2 : ℕ) ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
    have hodd : Odd ((2 : ℕ) ^ n - 1) :=
      Nat.Even.sub_odd Nat.one_le_two_pow (even_two.pow_of_ne_zero hn.ne') odd_one
    exact romanov_odd_divisor_product856 hpos hodd
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h) m hm).symm

end LeanLab.LPZ2007
