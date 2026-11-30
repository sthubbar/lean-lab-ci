/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: the lower bound for the convolution of the rough sequence a with b.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4RoughDefs
import LeanLab.BHP1997.S4RoughBrun
import LeanLab.BHP1997.S4RoughTail
import LeanLab.BHP1997.S4RoughMertens
import LeanLab.BHP1997.S4RoughExpSum

namespace LeanLab.BHP1997.S4Rough
open Classical

/-- The number of multiples of d in the interval (A, B] is at most (B - A)/d + 1. -/
theorem count_card_multiples_le (A B d : ℕ) (hAB : A ≤ B) (hd : 1 ≤ d) :
    (((Finset.Ioc A B).filter (fun k => d ∣ k)).card : ℝ) ≤ ((B : ℝ) - A) / d + 1 := by
  have hu : (Finset.Ioc 0 B).filter (fun k => d ∣ k) =
      (Finset.Ioc 0 A).filter (fun k => d ∣ k) ∪ (Finset.Ioc A B).filter (fun k => d ∣ k) := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hAB]
  have hdis : Disjoint ((Finset.Ioc 0 A).filter (fun k => d ∣ k))
      ((Finset.Ioc A B).filter (fun k => d ∣ k)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdis, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := Nat.cast_div_le
  have h2 : (A : ℝ) / d < ((A / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdr]
    have hlt : (A : ℝ) < ((A / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add (a := A) hd
    linarith [show (((A / d : ℕ) : ℝ) + 1) * d = ((A / d : ℕ) : ℝ) * d + d by ring]
  have hc' : ((B / d : ℕ) : ℝ) =
      ((A / d : ℕ) : ℝ) + (((Finset.Ioc A B).filter (fun k => d ∣ k)).card : ℝ) := by
    exact_mod_cast hc
  rw [sub_div]
  linarith

/-- Step 1 of the lower bound, the algebraic identity: for a unimodular multiplicative
phase E the convolution of E on the z rough numbers with E on the multiples of 3 at N is
E N times a count of pairs, and that count is at least the number of z rough k in the class
of N mod 3 in the interval (N - b2, N - b1 - 1]. -/
theorem conv_count_le (z N i0 i1 b1 b2 : ℕ) (E : ℕ → ℂ)
    (hmul : ∀ k m : ℕ, E k * E m = E (k + m)) (hnorm : ∀ n : ℕ, ‖E n‖ = 1)
    (h1 : i0 + b2 ≤ N) (h2 : N ≤ i1 + b1 + 1) :
    (((Finset.Ioc (N - b2) (N - b1 - 1)).filter
        (fun k => k % 3 = N % 3 ∧ Rough z k)).card : ℝ) ≤
      ‖∑ k ∈ Finset.Ioc i0 i1, ∑ m ∈ Finset.Ioc b1 b2,
        if k + m = N then (if Rough z k then E k else 0) * (if 3 ∣ m then E m else 0)
        else 0‖ := by
  have hterm : ∀ k m : ℕ,
      (if k + m = N then (if Rough z k then E k else 0) * (if 3 ∣ m then E m else 0)
        else 0) = if (k + m = N ∧ Rough z k ∧ 3 ∣ m) then E N else 0 := by
    intro k m
    by_cases hkm : k + m = N
    · by_cases hr : Rough z k
      · by_cases h3 : 3 ∣ m
        · rw [if_pos hkm, if_pos hr, if_pos h3, if_pos ⟨hkm, hr, h3⟩, hmul, hkm]
        · simp [hkm, hr, h3]
      · simp [hkm, hr]
    · simp [hkm]
  simp only [hterm]
  rw [← Finset.sum_product' (Finset.Ioc i0 i1) (Finset.Ioc b1 b2)
    (fun k m => if (k + m = N ∧ Rough z k ∧ 3 ∣ m) then E N else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
    hnorm, mul_one]
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.Ioc (N - b2) (N - b1 - 1)).filter
        (fun k => k % 3 = N % 3 ∧ Rough z k))
      (t := (Finset.Ioc i0 i1 ×ˢ Finset.Ioc b1 b2).filter
        (fun p => p.1 + p.2 = N ∧ Rough z p.1 ∧ 3 ∣ p.2))
      (fun k => (k, N - k))
      (by
        intro k hk
        simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hk
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq]
        obtain ⟨⟨hk1, hk2⟩, hk3, hk4⟩ := hk
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, hk4, by omega⟩)
      (by
        intro a _ b _ hab
        exact (Prod.mk.inj hab).1)
  exact_mod_cast hcard

/-- Steps 3 of the lower bound, Brun's pure sieve in finite form: the number of z rough k
in the class of N mod 3 in (A, B], N prime to 3, is at least a third of the length times
the Euler product over the primes below z less 2^(-r), minus the Bonferroni remainder and
the count of the squarefree moduli, once r + 1 is at least 2 e (1 + log z). -/
theorem sieve_count_lower (z r A B N : ℕ) (hAB : A ≤ B) (hN : ¬ 3 ∣ N) (hz : 1 ≤ z)
    (hr : 2 * Real.exp 1 * (1 + Real.log z) ≤ (r : ℝ) + 1) :
    ((B : ℝ) - A) / 3 * ((∏ p ∈ (Finset.range z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) -
        (1 / 2 : ℝ) ^ r) - ((B : ℝ) - A) * (1 / 2 : ℝ) ^ (r + 1) -
        2 * ((2 * z : ℕ) : ℝ) ^ (r + 1) ≤
      (((Finset.Ioc A B).filter (fun k => k % 3 = N % 3 ∧ Rough z k)).card : ℝ) := by
  set s := (Finset.range z).filter Nat.Prime with hs_def
  set cnt := ((Finset.Ioc A B).filter (fun k => k % 3 = N % 3 ∧ Rough z k)).card with hcnt
  have hs : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hL : (0 : ℝ) ≤ (B : ℝ) - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith
  have hscard : s.card ≤ z := (Finset.card_filter_le _ _).trans (by simp)
  have hS0 : 0 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := Finset.sum_nonneg fun p _ => by positivity
  have hS : ∑ p ∈ s, (p : ℝ)⁻¹ ≤ 1 + Real.log z := sum_inv_primes_le z hz
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hrS : 2 * Real.exp 1 * (∑ p ∈ s, (p : ℝ)⁻¹) ≤ (r : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hS (by positivity)).trans hr
  let n : Finset ℕ → ℕ := fun t =>
    ((Finset.Ioc A B).filter (fun k => k % 3 = N % 3 ∧ (∏ p ∈ t, p) ∣ k)).card
  let f : ℕ → ℂ := fun k => if k % 3 = N % 3 then 1 else 0
  have hf : ∀ k, ‖f k‖ ≤ 1 := by
    intro k
    simp only [f]
    split_ifs <;> simp
  have hb := brun_sum s hs (Finset.Ioc A B) f hf r
  have hrough : ∀ k, Rough z k ↔ ∀ p ∈ s, ¬ p ∣ k := by
    intro k
    simp only [Rough, hs_def, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h p hp => h p hp.1 hp.2, fun h p h1 h2 => h p ⟨h1, h2⟩⟩
  have hfirst : ∑ k ∈ Finset.Ioc A B, (if ∀ p ∈ s, ¬ p ∣ k then f k else 0) =
      ((cnt : ℕ) : ℂ) := by
    rw [hcnt, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hrough k]
    by_cases h1 : k % 3 = N % 3 <;> by_cases h2 : ∀ p ∈ s, ¬ p ∣ k <;> simp [f, h1, h2]
  have hn : ∀ t : Finset ℕ,
      ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k = ((n t : ℕ) : ℂ) := by
    intro t
    simp only [n]
    rw [Finset.sum_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : (∏ p ∈ t, p) ∣ k <;> by_cases h2 : k % 3 = N % 3 <;> simp [f, h1, h2]
  rw [hfirst] at hb
  simp only [hn] at hb
  have hb2 : |(cnt : ℝ) - ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
      (-1 : ℝ) ^ t.card * (n t : ℝ)| ≤
      ∑ t ∈ s.powersetCard (r + 1),
        (((Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) := by
    have e : ((cnt : ℕ) : ℂ) - ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        (-1 : ℂ) ^ t.card * ((n t : ℕ) : ℂ) =
        (((cnt : ℝ) - ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (-1 : ℝ) ^ t.card * (n t : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb
  have hterm : ∀ t ∈ s.powerset.filter (fun t => t.card ≤ r),
      (if 3 ∈ t then (0 : ℝ) else
        (-1 : ℝ) ^ t.card * (((B : ℝ) - A) / 3 * (∏ p ∈ t, (p : ℝ))⁻¹)) - 1 ≤
      (-1 : ℝ) ^ t.card * (n t : ℝ) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    by_cases h3 : 3 ∈ t
    · rw [if_pos h3]
      have h0 : n t = 0 := by
        simp only [n]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro k _ ⟨hk1, hk2⟩
        have h3k : 3 ∣ k := (Finset.dvd_prod_of_mem (fun p => p) h3).trans hk2
        omega
      rw [h0]
      simp
    · rw [if_neg h3]
      have hd : 1 ≤ ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hs p (ht.1 hp)).pos
      have hd3 : Nat.Coprime (∏ p ∈ t, p) 3 := Nat.coprime_prod_left_iff.2 fun p hp =>
        (Nat.coprime_primes (hs p (ht.1 hp)) Nat.prime_three).2 (fun h => h3 (h ▸ hp))
      have hc : |(n t : ℝ) - ((B : ℝ) - A) / (3 * ((∏ p ∈ t, p : ℕ) : ℝ))| ≤ 1 :=
        count_class_multiples A B (∏ p ∈ t, p) N hAB hd hd3
      have hcast : ((∏ p ∈ t, p : ℕ) : ℝ) = ∏ p ∈ t, (p : ℝ) := Nat.cast_prod _ _
      have hdiv : ((B : ℝ) - A) / 3 * (∏ p ∈ t, (p : ℝ))⁻¹ =
          ((B : ℝ) - A) / (3 * ((∏ p ∈ t, p : ℕ) : ℝ)) := by
        rw [hcast, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hdiv]
      rw [abs_le] at hc
      rcases neg_one_pow_eq_or ℝ t.card with h | h <;> rw [h] <;> linarith [hc.1, hc.2]
  have hMlow := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hMlow
  have hP' : ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
      (if 3 ∈ t then (0 : ℝ) else
        (-1 : ℝ) ^ t.card * (((B : ℝ) - A) / 3 * (∏ p ∈ t, (p : ℝ))⁻¹)) =
      ((B : ℝ) - A) / 3 * ∑ t ∈ (s.erase 3).powerset.filter (fun t => t.card ≤ r),
        (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    have hsub : (s.erase 3).powerset.filter (fun t => t.card ≤ r) ⊆
        s.powerset.filter (fun t => t.card ≤ r) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase] at ht
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ht.1.1, ht.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase] at ht
      rw [if_neg ht.1.2]
      ring
    · intro t ht hnt
      rw [Finset.mem_filter, Finset.mem_powerset] at ht
      by_contra hne
      have h3 : 3 ∉ t := fun h => hne (if_pos h)
      exact hnt (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.subset_erase.2 ⟨ht.1, h3⟩), ht.2⟩)
  have hS' : ∑ p ∈ s.erase 3, (p : ℝ)⁻¹ ≤ ∑ p ∈ s, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => by positivity
  have htr := trunc_prod (s.erase 3) r
    ((mul_le_mul_of_nonneg_left hS' (by positivity)).trans hrS)
  have hW : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ s.erase 3, (1 - (p : ℝ)⁻¹) := by
    have hnn : 0 ≤ ∏ p ∈ s.erase 3, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (hs p (Finset.mem_of_mem_erase hp)).one_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    by_cases h3 : 3 ∈ s
    · rw [← Finset.mul_prod_erase s _ h3]
      have : (1 - ((3 : ℕ) : ℝ)⁻¹) ≤ 1 := by norm_num
      nlinarith
    · rw [Finset.erase_eq_of_notMem h3]
  have hPcard : ((s.powerset.filter (fun t => t.card ≤ r)).card : ℝ) ≤
      ((2 * z : ℕ) : ℝ) ^ (r + 1) := by
    have hsub : s.powerset.filter (fun t => t.card ≤ r) ⊆
        (Finset.range (r + 1)).biUnion (fun j => s.powersetCard j) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset] at ht
      exact Finset.mem_biUnion.2 ⟨t.card, Finset.mem_range.2 (by omega),
        Finset.mem_powersetCard.2 ⟨ht.1, rfl⟩⟩
    have hnat : (s.powerset.filter (fun t => t.card ≤ r)).card ≤ (2 * z) ^ (r + 1) :=
      calc (s.powerset.filter (fun t => t.card ≤ r)).card
          ≤ ((Finset.range (r + 1)).biUnion (fun j => s.powersetCard j)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range (r + 1), (s.powersetCard j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (r + 1), z ^ r := Finset.sum_le_sum fun j hj => by
            rw [Finset.card_powersetCard]
            calc s.card.choose j ≤ s.card ^ j := Nat.choose_le_pow _ _
              _ ≤ z ^ j := Nat.pow_le_pow_left hscard j
              _ ≤ z ^ r := Nat.pow_le_pow_right hz (by have := Finset.mem_range.1 hj; omega)
        _ = (r + 1) * z ^ r := by simp
        _ ≤ 2 ^ r * z ^ r := Nat.mul_le_mul_right _ r.lt_two_pow_self
        _ ≤ 2 ^ r * z ^ r * (2 * z) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * z) ^ (r + 1) := by rw [pow_succ, mul_pow]
    exact_mod_cast hnat
  have hR : ∑ t ∈ s.powersetCard (r + 1),
      (((Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) ≤
      ((B : ℝ) - A) * (1 / 2 : ℝ) ^ (r + 1) + ((2 * z : ℕ) : ℝ) ^ (r + 1) := by
    have h1 : ∀ t ∈ s.powersetCard (r + 1),
        (((Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) ≤
          ((B : ℝ) - A) * (∏ p ∈ t, (p : ℝ))⁻¹ + 1 := by
      intro t ht
      have hts := (Finset.mem_powersetCard.1 ht).1
      have hd : 1 ≤ ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hs p (hts hp)).pos
      have h := count_card_multiples_le A B (∏ p ∈ t, p) hAB hd
      have hcast : ((∏ p ∈ t, p : ℕ) : ℝ) = ∏ p ∈ t, (p : ℝ) := Nat.cast_prod _ _
      rw [hcast, div_eq_mul_inv] at h
      exact h
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_powersetCard]
    have h2 : ∑ t ∈ s.powersetCard (r + 1), (∏ p ∈ t, (p : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ^ (r + 1) :=
      (esymm_inv_le s (r + 1)).trans
        (pow_div_factorial_le _ hS0 (r + 1) (by push_cast; exact hrS))
    have h3 : ((s.card.choose (r + 1) : ℕ) : ℝ) ≤ ((2 * z : ℕ) : ℝ) ^ (r + 1) := by
      have : s.card.choose (r + 1) ≤ (2 * z) ^ (r + 1) :=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h2 hL
    linarith
  have habs := abs_le.1 hb2
  have htr' := abs_le.1 htr
  have hmain : ((B : ℝ) - A) / 3 * ((∏ p ∈ s, (1 - (p : ℝ)⁻¹)) - (1 / 2 : ℝ) ^ r) ≤
      ((B : ℝ) - A) / 3 * ∑ t ∈ (s.erase 3).powerset.filter (fun t => t.card ≤ r),
        (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹ :=
    mul_le_mul_of_nonneg_left (by linarith [htr'.1]) (by linarith)
  rw [hP'] at hMlow
  linarith [habs.1, habs.2]

/-- Growth facts at one point x, from explicit lower bounds on u = log x and l = log log x:
log z ≤ l^2 ≤ u, r + 1 lies between 2 l^3 + 2 and 2 l^3 + 4, 2^(-r) ≤ exp(-l^3) and
(2z)^(r+1) ≤ exp(6 l^5) ≤ exp(u/100), with Y = exp((11/20+ε) u). -/
theorem growth_point (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (c0 : ℝ) (hc0 : 0 < c0)
    (x : ℝ) (hx : 0 < x) (hu600 : 600 ≤ Real.log x) (huc : 4000000 / c0 ≤ Real.log x)
    (hl4 : 4 ≤ Real.log (Real.log x))
    (hpoly : 600 * Real.log (Real.log x) ^ 5 ≤ Real.log x)
    (hlc : -Real.log (c0 / 100) ≤ Real.log (Real.log x)) :
      0 < Real.log x ∧ 2 ≤ level x ∧ Real.log (level x) ≤ Real.log x ∧
      2 * Real.exp 1 * (1 + Real.log (level x)) ≤ (order x : ℝ) + 1 ∧
      (1 / 2 : ℝ) ^ order x ≤ c0 / Real.log x / 100 ∧
      2 * ((2 * level x : ℕ) : ℝ) ^ (order x + 1) ≤
        c0 / Real.log x * x ^ (11 / 20 + ε) / 100 ∧
      300 ≤ x ^ (11 / 20 + ε) ∧
      x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) ≤ x ^ (11 / 20 + ε) - 1 ∧
      2 * x ^ (11 / 20 + ε) ≤ x := by
  have hxu : Real.exp (Real.log x) = x := Real.exp_log hx
  have hY : x ^ (11 / 20 + ε) = Real.exp (Real.log x * (11 / 20 + ε)) :=
    Real.rpow_def_of_pos hx _
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (1 / 16 - 1 / 10 ^ 5) := ⟨_, rfl⟩
  have hb2 : b ≤ 1 / 2 := by rw [hb]; norm_num
  have hH : x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) =
      Real.exp (Real.log x * ((11 / 20 + ε) * b)) := by
    rw [hb]
    exact Real.rpow_def_of_pos hx _
  rw [hY, hH]
  have hlevel : level x = ⌊Real.exp (Real.log (Real.log x) ^ 2)⌋₊ := rfl
  have horder : order x = 2 * ⌈Real.log (Real.log x) ^ 3⌉₊ + 1 := rfl
  have hul : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log (by linarith)
  clear hY hH
  generalize level x = z at *
  generalize order x = r at *
  generalize Real.log x = u at *
  generalize Real.log u = l at *
  have hu0 : 0 < u := by linarith
  have hl1 : 4 * l ≤ l ^ 2 := by nlinarith
  have hl2 : 16 ≤ l ^ 2 := by nlinarith
  have hl3 : 4 * l ^ 2 ≤ l ^ 3 := by nlinarith [sq_nonneg l]
  have hl5 : l ^ 5 = l ^ 2 * l ^ 3 := by ring
  have hl5' : 64 * l ^ 2 ≤ l ^ 5 := by
    rw [hl5]
    have : l ^ 2 * 64 ≤ l ^ 2 * l ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hzle : (z : ℝ) ≤ Real.exp (l ^ 2) := by
    rw [hlevel]
    exact Nat.floor_le (Real.exp_pos _).le
  have hz2 : 2 ≤ z := by
    rw [hlevel]
    exact Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (l ^ 2)])
  have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
  have hlogz : Real.log z ≤ l ^ 2 := by
    calc Real.log z ≤ Real.log (Real.exp (l ^ 2)) := Real.log_le_log (by linarith) hzle
      _ = l ^ 2 := Real.log_exp _
  have hlogz0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hceil1 : l ^ 3 ≤ (⌈l ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : (⌈l ^ 3⌉₊ : ℝ) < l ^ 3 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr : (r : ℝ) = 2 * (⌈l ^ 3⌉₊ : ℝ) + 1 := by
    rw [horder]
    push_cast
    ring
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have ha0 : 0 ≤ 11 / 20 + ε := by linarith
  have hua : u * (11 / 20) ≤ u * (11 / 20 + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hu0.le
  refine ⟨hu0, hz2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · have h1 : Real.exp 1 * (1 + Real.log z) ≤ 3 * (1 + l ^ 2) :=
      mul_le_mul he3 (by linarith) (by linarith) (by norm_num)
    rw [hr]
    linarith
  · have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hpow : (1 / 2 : ℝ) ^ r = Real.exp ((r : ℝ) * (-Real.log 2)) := by
      rw [Real.exp_nat_mul, ← hhalf]
    have htar : c0 / u / 100 = Real.exp (Real.log (c0 / 100) - l) := by
      rw [Real.exp_sub, Real.exp_log (by positivity), hul]
      ring
    rw [hpow, htar]
    apply Real.exp_le_exp.2
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (r : ℝ) * (1 / 2) ≤ r * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  · have hbase : ((2 * z : ℕ) : ℝ) ≤ Real.exp (1 + l ^ 2) := by
      push_cast
      rw [Real.exp_add]
      exact mul_le_mul he2 hzle (by positivity) (by positivity)
    have hT : ((2 * z : ℕ) : ℝ) ^ (r + 1) ≤ Real.exp (u / 100) := by
      calc ((2 * z : ℕ) : ℝ) ^ (r + 1) ≤ Real.exp (1 + l ^ 2) ^ (r + 1) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * (1 + l ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (u / 100) := Real.exp_le_exp.2 (by
            push_cast
            have h1 : (r : ℝ) + 1 ≤ 3 * l ^ 3 := by rw [hr]; linarith
            have h2 : 1 + l ^ 2 ≤ 2 * l ^ 2 := by linarith
            have h3 : ((r : ℝ) + 1) * (1 + l ^ 2) ≤ 3 * l ^ 3 * (2 * l ^ 2) :=
              mul_le_mul h1 h2 (by linarith) (by linarith)
            have h4 : 3 * l ^ 3 * (2 * l ^ 2) = 6 * l ^ 5 := by ring
            linarith)
    have hv : 200 * u / c0 ≤ Real.exp (u / 100) := by
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 100 by positivity)
      have h1 : 200 * u / c0 = u * (200 / c0) := by ring
      have h2 : u * (200 / c0) ≤ u * (u / 20000) :=
        mul_le_mul_of_nonneg_left (by
          have h0 : 200 / c0 = 4000000 / c0 / 20000 := by ring
          rw [h0]
          linarith) hu0.le
      have h3 : (u / 100) ^ 2 / 2 = u * (u / 20000) := by ring
      linarith
    have hvv : Real.exp (u / 100) * Real.exp (u / 100) ≤ Real.exp (u * (11 / 20 + ε)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 : c0 / u * (200 * u / c0) = 200 := by field_simp
    have h6 : 200 ≤ c0 / u * Real.exp (u / 100) := by
      rw [← h5]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    have h7 : 200 * Real.exp (u / 100) ≤ c0 / u * Real.exp (u / 100) * Real.exp (u / 100) :=
      mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    have h8 : c0 / u * (Real.exp (u / 100) * Real.exp (u / 100)) ≤
        c0 / u * Real.exp (u * (11 / 20 + ε)) :=
      mul_le_mul_of_nonneg_left hvv (by positivity)
    linarith
  · linarith [Real.add_one_le_exp (u * (11 / 20 + ε))]
  · have hab : u * ((11 / 20 + ε) * b) ≤ u * ((11 / 20 + ε) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 ha0) hu0.le
    have hs : Real.exp (u * ((11 / 20 + ε) * b)) ≤ Real.exp (u * (11 / 20 + ε) / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have hss : Real.exp (u * (11 / 20 + ε)) =
        Real.exp (u * (11 / 20 + ε) / 2) * Real.exp (u * (11 / 20 + ε) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hs2 : 2 ≤ Real.exp (u * (11 / 20 + ε) / 2) := by
      linarith [Real.add_one_le_exp (u * (11 / 20 + ε) / 2)]
    rw [hss]
    nlinarith
  · rw [← hxu]
    have h1 : Real.exp u =
        Real.exp (u * (11 / 20 + ε)) * Real.exp (u * (1 - (11 / 20 + ε))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : u * (11 / 25) ≤ u * (1 - (11 / 20 + ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have h3 : 2 ≤ Real.exp (u * (1 - (11 / 20 + ε))) := by
      linarith [Real.add_one_le_exp (u * (1 - (11 / 20 + ε)))]
    have h4 : Real.exp (u * (11 / 20 + ε)) * 2 ≤
        Real.exp (u * (11 / 20 + ε)) * Real.exp (u * (1 - (11 / 20 + ε))) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    rw [h1]
    linarith

/-- Growth facts for the sieve level z = level x, the truncation order r = order x and
Y = x^(11/20+ε), all for large x: with l = log log x one has log z ≤ l^2 ≤ log x, r + 1
between 2 l^3 + 2 and 2 l^3 + 4, so 2^(-r) and (2z)^(r+1) = exp(O(l^5)) are negligible
against powers of log x and of x. -/
theorem growth_facts (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (c0 : ℝ) (hc0 : 0 < c0) :
    ∀ᶠ x : ℝ in Filter.atTop,
      0 < Real.log x ∧ 2 ≤ level x ∧ Real.log (level x) ≤ Real.log x ∧
      2 * Real.exp 1 * (1 + Real.log (level x)) ≤ (order x : ℝ) + 1 ∧
      (1 / 2 : ℝ) ^ order x ≤ c0 / Real.log x / 100 ∧
      2 * ((2 * level x : ℕ) : ℝ) ^ (order x + 1) ≤
        c0 / Real.log x * x ^ (11 / 20 + ε) / 100 ∧
      300 ≤ x ^ (11 / 20 + ε) ∧
      x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) ≤ x ^ (11 / 20 + ε) - 1 ∧
      2 * x ^ (11 / 20 + ε) ≤ x := by
  have hl : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h5 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 600 by norm_num))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (600 : ℝ)),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (4000000 / c0)),
    hl.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
    hl.eventually (Filter.eventually_ge_atTop (-Real.log (c0 / 100))),
    hl.eventually h5] with x hx h600 huc hl4 hlc hp
  refine growth_point ε hε hε1 c0 hc0 x hx h600 huc hl4 ?_ hlc
  have hu0 : 0 < Real.log x := by linarith
  have hul : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log hu0
  beta_reduce at hp
  rw [Real.exp_neg, hul, ← div_eq_mul_inv, div_lt_iff₀ hu0] at hp
  linarith

/-- Counterexample to P0069 Theorem 2 page 3 as printed, the lower bound: at every
even N in [x, x + H] not divisible by 3 the convolution of a = roughSeq with
b(m) = e(m(1/9 + δ)) on the multiples of 3 is e(N(1/9 + δ)) times the number of rough k in
one class mod 3 in an interval of length about Y, which is at least c Y / log x by Brun's
pure sieve and the Mertens product bound. Class HARD. PROVED fable-20261129 S4. -/
theorem roughSeq_convolution_lower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ N ∈ Finset.Icc ⌈x⌉₊ ⌊x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))⌋₊,
        Even N → ¬ 3 ∣ N →
        c * x ^ (11 / 20 + ε) / Real.log x ≤
          ‖∑ k ∈ Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊,
            ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
              if k + m = N then roughSeq ε x k * (if 3 ∣ m then
                Complex.exp (2 * Real.pi * Complex.I *
                  (((m : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))
                else 0) else 0‖ := by
  obtain ⟨c0, hc0, hmert⟩ := mertens_prod_lower
  obtain ⟨X₀, hX⟩ := Filter.eventually_atTop.1 (growth_facts ε hε hε1 c0 hc0)
  refine ⟨c0 / 12, by positivity, X₀, fun x hx N hN _ hN3 => ?_⟩
  obtain ⟨hlog, hz2, hlz, hr, hq, hT, hY300, hH, h2Y⟩ := hX x hx
  rw [Finset.mem_Icc] at hN
  have hx0 : 0 ≤ x := by linarith
  have hH0 : 0 ≤ x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) :=
    Real.rpow_nonneg hx0 _
  have hxN : x ≤ N := (Nat.le_ceil x).trans (by exact_mod_cast hN.1)
  have hNx : (N : ℝ) ≤ x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) :=
    (Nat.cast_le.2 hN.2).trans (Nat.floor_le (by linarith))
  have hi0 : ((⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ x - 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hi1 : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hb1 : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hb1' : x ^ (11 / 20 + ε) < ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb2 : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hb2' : 2 * x ^ (11 / 20 + ε) < ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  simp only [roughSeq]
  obtain ⟨i0, hi0d⟩ : ∃ i0 : ℕ, i0 = ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ := ⟨_, rfl⟩
  obtain ⟨i1, hi1d⟩ : ∃ i1 : ℕ, i1 = ⌊x⌋₊ := ⟨_, rfl⟩
  obtain ⟨b2, hb2d⟩ : ∃ b2 : ℕ, b2 = ⌊2 * x ^ (11 / 20 + ε)⌋₊ := ⟨_, rfl⟩
  obtain ⟨b1, hb1d⟩ : ∃ b1 : ℕ, b1 = ⌊x ^ (11 / 20 + ε)⌋₊ := ⟨_, rfl⟩
  rw [← hi0d] at hi0 ⊢
  rw [← hi1d] at hi1 ⊢
  rw [← hb2d] at hb2 hb2' ⊢
  rw [← hb1d] at hb1 hb1' ⊢
  have h1 : i0 + b2 ≤ N := by
    have : ((i0 + b2 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have h2 : N ≤ i1 + b1 + 1 := by
    have : (N : ℝ) ≤ ((i1 + b1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h12 : b1 + 2 ≤ b2 := by
    have : ((b1 + 2 : ℕ) : ℝ) ≤ b2 := by push_cast; linarith
    exact_mod_cast this
  have hEnorm : ∀ n : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I *
      (((n : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))‖ = 1 := by
    intro n
    have e : 2 * Real.pi * Complex.I *
        (((n : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) =
        ((2 * Real.pi * ((n : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ)))) : ℝ) : ℂ) *
          Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hEmul : ∀ k m : ℕ, Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
      ((((k + m : ℕ) : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)) := by
    intro k m
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hB := conv_count_le (level x) N i0 i1 b1 b2 (fun n : ℕ => Complex.exp (2 * Real.pi *
    Complex.I * (((n : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)))
    hEmul hEnorm h1 h2
  beta_reduce at hB
  refine le_trans ?_ hB
  have hAB : N - b2 ≤ N - b1 - 1 := by omega
  have hA := sieve_count_lower (level x) (order x) (N - b2) (N - b1 - 1) N hAB hN3
    (by omega) hr
  refine le_trans ?_ hA
  have hBc : ((N - b1 - 1 : ℕ) : ℝ) - ((N - b2 : ℕ) : ℝ) = (b2 : ℝ) - b1 - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hBc]
  have hzpos : 0 < Real.log (level x) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < level x))
  have hW := hmert (level x) hz2
  have hD : c0 / Real.log x ≤ c0 / Real.log (level x) :=
    div_le_div_of_nonneg_left hc0.le hzpos hlz
  have hD0 : 0 < c0 / Real.log x := div_pos hc0 hlog
  have hq' : (1 / 2 : ℝ) ^ (order x + 1) ≤ c0 / Real.log x / 100 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ order x := by positivity
    linarith
  have hL1 : 99 / 100 * x ^ (11 / 20 + ε) ≤ (b2 : ℝ) - b1 - 1 := by linarith
  have hL2 : (b2 : ℝ) - b1 - 1 ≤ 2 * x ^ (11 / 20 + ε) := by
    have : (0 : ℝ) ≤ b1 := Nat.cast_nonneg _
    linarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := by linarith
  have e1 : (99 / 100 * x ^ (11 / 20 + ε)) / 3 * (99 / 100 * (c0 / Real.log x)) ≤
      ((b2 : ℝ) - b1 - 1) / 3 * ((∏ p ∈ (Finset.range (level x)).filter Nat.Prime,
        (1 - (p : ℝ)⁻¹)) - (1 / 2 : ℝ) ^ order x) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have e2 : ((b2 : ℝ) - b1 - 1) * (1 / 2 : ℝ) ^ (order x + 1) ≤
      (2 * x ^ (11 / 20 + ε)) * (c0 / Real.log x / 100) :=
    mul_le_mul hL2 hq' (by positivity) (by positivity)
  have e3 : c0 / 12 * x ^ (11 / 20 + ε) / Real.log x =
      (c0 / Real.log x) * x ^ (11 / 20 + ε) / 12 := by ring
  have hDY : 0 < (c0 / Real.log x) * x ^ (11 / 20 + ε) := mul_pos hD0 hY0
  rw [e3]
  linarith [e1, e2, hT, hDY]

end LeanLab.BHP1997.S4Rough
