/-
P0076, Section 4, Proposition 4.1 v, page 16, display 4.5.
Split of the HARD leaf `vdecay_quadratic_bound` of VDecay1122b.lean into the exact Selberg
diagonalization of the twisted quadratic form at q, a proved truncated mass bound by G_1,
and a local factor bound at the primes of q. The assembly is proved.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecay1122b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-! ### Helpers for `vdq_selberg_diagonal` -/

/-- Page 16: at a prime above `w`, `omega` is one or two, in particular nonzero. -/
private theorem vdq_sd_omega_ne {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : envelopingOmega w p ≠ 0 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> norm_num

/-- Page 16: the density `g` at a nonzero divisor of `P` is nonzero. -/
private theorem vdq_sd_density_ne {w : ℕ} {z : ℝ} {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) : envelopingDensity w d ≠ 0 := by
  unfold envelopingDensity
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have home : (envelopingOmega w p : ℝ) ≠ 0 := by
    exact_mod_cast vdq_sd_omega_ne (Nat.primeFactors_mono hd (envelopingPrimeProduct_ne_zero w z) hp)
  exact div_ne_zero home hpne

/-- Page 16: for `q` a divisor of `P` that divides the lcm of two divisors of `P`, the density at
the quotient `lcm d1 d2 / q` is the density at the lcm divided by the density at `q`. The
quotient is the complement of the prime set of `q` inside the prime set of the lcm, since both
are square free. -/
private theorem vdq_density_div {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q d1 d2 : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z)
    (hd1 : d1 ∈ (envelopingPrimeProduct w z).divisors)
    (hd2 : d2 ∈ (envelopingPrimeProduct w z).divisors)
    (hqd : q ∣ Nat.lcm d1 d2) :
    envelopingDensity w (Nat.lcm d1 d2 / q) =
      envelopingDensity w (Nat.lcm d1 d2) / envelopingDensity w q := by
  set L := Nat.lcm d1 d2 with hL
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hLP : L ∣ envelopingPrimeProduct w z :=
    Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2)
  have hL0 : L ≠ 0 := fun h => hP0 (Nat.eq_zero_of_zero_dvd (h ▸ hLP))
  have hq0 : q ≠ 0 := fun h => hP0 (Nat.eq_zero_of_zero_dvd (h ▸ hq))
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
  have hsqL : Squarefree L := (enveloping_divisor_support (J := 5) hw hLP).1
  have hsqQ : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hsub : q.primeFactors ⊆ L.primeFactors := Nat.primeFactors_mono hqd hL0
  have hunion : q.primeFactors ∪ (L.primeFactors \ q.primeFactors) = L.primeFactors :=
    Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint q.primeFactors (L.primeFactors \ q.primeFactors) :=
    Finset.disjoint_sdiff
  set T := ∏ p ∈ L.primeFactors \ q.primeFactors, p with hT
  have hQprod : (∏ p ∈ q.primeFactors, p) = q := Nat.prod_primeFactors_of_squarefree hsqQ
  have hLprod : (∏ p ∈ L.primeFactors, p) = L := Nat.prod_primeFactors_of_squarefree hsqL
  have hUprod : (∏ p ∈ q.primeFactors ∪ (L.primeFactors \ q.primeFactors), p)
      = (∏ p ∈ q.primeFactors, p) * T := by
    rw [Finset.prod_union hdisj, hT]
  have hfacL : L = q * T := by
    rw [← hLprod, ← hunion, hUprod, hQprod]
  have hquot : L / q = T := by
    refine Nat.eq_of_mul_eq_mul_right hqpos ?_
    rw [Nat.div_mul_cancel hqd]
    exact hfacL.trans (Nat.mul_comm q T)
  have hprime : ∀ p ∈ L.primeFactors \ q.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hpf : T.primeFactors = L.primeFactors \ q.primeFactors := by
    rw [hT]; exact Nat.primeFactors_prod hprime
  have hLqd : envelopingDensity w (L / q) =
      ∏ p ∈ L.primeFactors \ q.primeFactors, (envelopingOmega w p : ℝ) / (p : ℝ) := by
    rw [hquot, hT]
    unfold envelopingDensity
    rw [hpf]
  have hLd : envelopingDensity w L =
      ∏ p ∈ L.primeFactors, (envelopingOmega w p : ℝ) / (p : ℝ) := rfl
  have hQd : envelopingDensity w q =
      ∏ p ∈ q.primeFactors, (envelopingOmega w p : ℝ) / (p : ℝ) := rfl
  have hQne : (∏ p ∈ q.primeFactors, (envelopingOmega w p : ℝ) / (p : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
    have home : (envelopingOmega w p : ℝ) ≠ 0 := by
      exact_mod_cast vdq_sd_omega_ne (Nat.primeFactors_mono hq hP0 hp)
    exact div_ne_zero home hpne
  rw [hLqd, hLd, hQd]
  conv_rhs => rw [← hunion]
  rw [Finset.prod_union hdisj, eq_div_iff hQne, mul_comm]

/-- Page 16, the twist expansion: the product over the primes of `r` of the three state weight
`x + y - x y` is the double subset sum over the covering pairs `T1 ∪ T2 = r`, weighted by the
Möbius sign of the intersection `T1 ∩ T2`. This is the per prime identity
`[p ∣ lcm d1 d2] = [p ∣ d1] + [p ∣ d2] - [p ∣ d1][p ∣ d2]` multiplied out. -/
private theorem vdq_twist_pair (r : Finset ℕ) (x y : ℕ → ℝ) :
    (∑ T1 ∈ r.powerset, ∑ T2 ∈ r.powerset,
        (if T1 ∪ T2 = r then
          (∏ p ∈ T1, x p) * (∏ p ∈ T2, y p) * (-1 : ℝ) ^ (T1 ∩ T2).card else 0))
      = ∏ p ∈ r, (x p + y p - x p * y p) := by
  induction r using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hinj : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → (insert a u = insert a v ↔ u = v) := by
      intro u v hu hv
      constructor
      · intro h
        ext z
        constructor
        · intro hz
          have hz' : z ∈ insert a v := by rw [← h]; exact Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hz' with h' | h'
          · rw [h'] at hz; exact absurd (hu hz) ha
          · exact h'
        · intro hz
          have hz' : z ∈ insert a u := by rw [h]; exact Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hz' with h' | h'
          · rw [h'] at hz; exact absurd (hv hz) ha
          · exact h'
      · intro h; rw [h]
    have hcondUU : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (insert a u ∪ insert a v = insert a s ↔ u ∪ v = s) := by
      intro u v hu hv
      have hun : insert a u ∪ insert a v = insert a (u ∪ v) := by
        rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      rw [hun]
      exact hinj (u ∪ v) s (Finset.union_subset hu hv) (Finset.Subset.refl s)
    have hcondUV : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (u ∪ insert a v = insert a s ↔ u ∪ v = s) := by
      intro u v hu hv
      rw [Finset.union_insert]
      exact hinj (u ∪ v) s (Finset.union_subset hu hv) (Finset.Subset.refl s)
    have hcondVU : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (insert a u ∪ v = insert a s ↔ u ∪ v = s) := by
      intro u v hu hv
      rw [Finset.insert_union]
      exact hinj (u ∪ v) s (Finset.union_subset hu hv) (Finset.Subset.refl s)
    have hzero : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → u ∪ v ≠ insert a s := by
      intro u v hu hv h
      have hmem : a ∈ u ∪ v := by rw [h]; exact Finset.mem_insert_self a s
      rcases Finset.mem_union.mp hmem with h' | h'
      · exact ha (hu h')
      · exact ha (hv h')
    have hA : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (if u ∪ v = insert a s then
          (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0) = 0 := by
      intro u v hu hv
      rw [if_neg (hzero u v hu hv)]
    have hB : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (if u ∪ insert a v = insert a s then
          (∏ p ∈ u, x p) * (∏ p ∈ insert a v, y p) * (-1 : ℝ) ^ (u ∩ insert a v).card else 0)
        = y a * (if u ∪ v = s then
          (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0) := by
      intro u v hu hv
      have hva : a ∉ v := fun h => ha (hv h)
      have hua : a ∉ u := fun h => ha (hu h)
      have hpin : u ∩ insert a v = u ∩ v := Finset.inter_insert_of_notMem hua
      have hpr : (∏ p ∈ insert a v, y p) = y a * ∏ p ∈ v, y p := Finset.prod_insert hva
      by_cases hc : u ∪ v = s
      · rw [if_pos ((hcondUV u v hu hv).mpr hc), if_pos hc, hpin, hpr]; ring
      · rw [if_neg (fun h => hc ((hcondUV u v hu hv).mp h)), if_neg hc, mul_zero]
    have hC : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (if insert a u ∪ v = insert a s then
          (∏ p ∈ insert a u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (insert a u ∩ v).card else 0)
        = x a * (if u ∪ v = s then
          (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0) := by
      intro u v hu hv
      have hua : a ∉ u := fun h => ha (hu h)
      have hva : a ∉ v := fun h => ha (hv h)
      have hpin : insert a u ∩ v = u ∩ v := by
        rw [Finset.inter_comm, Finset.inter_insert_of_notMem hva, Finset.inter_comm]
      have hpr : (∏ p ∈ insert a u, x p) = x a * ∏ p ∈ u, x p := Finset.prod_insert hua
      by_cases hc : u ∪ v = s
      · rw [if_pos ((hcondVU u v hu hv).mpr hc), if_pos hc, hpin, hpr]; ring
      · rw [if_neg (fun h => hc ((hcondVU u v hu hv).mp h)), if_neg hc, mul_zero]
    have hD : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s →
        (if insert a u ∪ insert a v = insert a s then
          (∏ p ∈ insert a u, x p) * (∏ p ∈ insert a v, y p) *
            (-1 : ℝ) ^ ((insert a u) ∩ (insert a v)).card else 0)
        = (-(x a * y a)) * (if u ∪ v = s then
          (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0) := by
      intro u v hu hv
      have hua : a ∉ u := fun h => ha (hu h)
      have hva : a ∉ v := fun h => ha (hv h)
      have hana : a ∉ u ∩ v := fun h => hua (Finset.mem_inter.mp h).1
      have hpi : insert a u ∩ insert a v = insert a (u ∩ v) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases hx1 with rfl | hx1
          · exact Or.inl rfl
          rcases hx2 with hx2 | hx2
          · rw [hx2] at hx1; exact absurd hx1 hua
          · exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr hx1, Or.inr hx2⟩
      have hcard : ((insert a (u ∩ v)).card) = (u ∩ v).card + 1 :=
        Finset.card_insert_of_notMem hana
      have hpr1 : (∏ p ∈ insert a u, x p) = x a * ∏ p ∈ u, x p := Finset.prod_insert hua
      have hpr2 : (∏ p ∈ insert a v, y p) = y a * ∏ p ∈ v, y p := Finset.prod_insert hva
      have hpow : (-1 : ℝ) ^ ((u ∩ v).card + 1) = -((-1 : ℝ) ^ (u ∩ v).card) := by
        rw [pow_succ]; ring
      by_cases hc : u ∪ v = s
      · rw [if_pos ((hcondUU u v hu hv).mpr hc), if_pos hc, hpi, hcard, hpow, hpr1, hpr2]
        ring
      · rw [if_neg (fun h => hc ((hcondUU u v hu hv).mp h)), if_neg hc, mul_zero]
    have hfac : ∀ c : ℝ, (∑ u ∈ s.powerset, ∑ v ∈ s.powerset, c *
        (if u ∪ v = s then
          (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0))
        = c * (∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then
            (∏ p ∈ u, x p) * (∏ p ∈ v, y p) * (-1 : ℝ) ^ (u ∩ v).card else 0)) := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mul_sum]
    simp only [Finset.sum_powerset_insert ha, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv =>
          hA u v (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv =>
          hB u v (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv =>
          hC u v (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv =>
          hD u v (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)))]
    simp only [Finset.sum_const_zero, zero_add]
    rw [hfac (y a), hfac (x a), hfac (-(x a * y a)), ih, Finset.prod_insert ha]
    ring

/-- A prime divides a least common multiple exactly when it divides one of the two. -/
private theorem vdq_prime_dvd_lcm {p d1 d2 : ℕ} (hp : p.Prime) :
    (p ∣ Nat.lcm d1 d2 ↔ p ∣ d1 ∨ p ∣ d2) := by
  constructor
  · intro h
    exact (Nat.Prime.dvd_mul hp).mp (h.trans (Nat.lcm_dvd_mul d1 d2))
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left d1 d2)
    · exact h.trans (Nat.dvd_lcm_right d1 d2)

/-- The three state weight at a prime of the twist is the indicator of the lcm. -/
private theorem vdq_local_indicator {p d1 d2 : ℕ} (hp : p.Prime) :
    (if p ∣ d1 then (1 : ℝ) else 0) + (if p ∣ d2 then (1 : ℝ) else 0) -
        (if p ∣ d1 then (1 : ℝ) else 0) * (if p ∣ d2 then (1 : ℝ) else 0)
      = (if p ∣ Nat.lcm d1 d2 then (1 : ℝ) else 0) := by
  have hiff := vdq_prime_dvd_lcm (d1 := d1) (d2 := d2) hp
  by_cases h1 : p ∣ d1 <;> by_cases h2 : p ∣ d2 <;> simp [h1, h2, hiff]

/-- A product over a set of indicators is the indicator of the conjunction. -/
private theorem vdq_prod_ite_one (s : Finset ℕ) (c : ℕ → Prop) :
    (∏ p ∈ s, (if c p then (1 : ℝ) else 0)) = (if ∀ p ∈ s, c p then 1 else 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    by_cases hc : c a
    · by_cases hs : ∀ p ∈ s, c p
      · simp [hc, hs, Finset.forall_mem_insert]
      · simp [hc, hs, Finset.forall_mem_insert]
    · simp [hc, Finset.forall_mem_insert]

/-- A product over a prime set of `p ∣ N` implies the product divides `N`. -/
private theorem vdq_prime_prod_dvd {N : ℕ} : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) →
    (∀ p ∈ u, p ∣ N) → (∏ p ∈ u, p) ∣ N := by
  intro u
  induction u using Finset.induction with
  | empty => intro _ _; simp
  | insert a u ha ih =>
    intro hp hv
    have hpa : a.Prime := hp a (Finset.mem_insert_self a u)
    have hpu : ∀ p ∈ u, p.Prime := fun p hp' => hp p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime a (∏ p ∈ u, p) :=
      Nat.Coprime.prod_right (fun p hp' =>
        (Nat.coprime_primes hpa (hpu p hp')).mpr (by rintro rfl; exact ha hp'))
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hv a (Finset.mem_insert_self a u))
      (ih hpu (fun p hp' => hv p (Finset.mem_insert_of_mem hp')))

/-- For squarefree `q` the indicator of `q ∣ lcm d1 d2` is the Möbius sum over the divisors of
`q` restricted to those coprime to both `d1` and `d2`. This is the expansion of the product
`[q ∣ lcm d1 d2] = ∏ p ∈ q.primeFactors, (1 - [p ∤ d1][p ∤ d2])` over the subsets of the prime
factors of `q`. -/
private theorem vdq_moebius_lcm {q d1 d2 : ℕ} (hq : Squarefree q) :
    (∑ r ∈ q.divisors, (ArithmeticFunction.moebius r : ℝ) *
        (if Nat.Coprime r d1 ∧ Nat.Coprime r d2 then 1 else 0))
      = if q ∣ Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hstep : ∀ t ∈ q.primeFactors.powerset,
      (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) *
        (if Nat.Coprime (∏ p ∈ t, p) d1 ∧ Nat.Coprime (∏ p ∈ t, p) d2 then 1 else 0)
      = ∏ p ∈ t, (-(if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0)) := by
    intro t ht
    have ht' : t ⊆ q.primeFactors := Finset.mem_powerset.mp ht
    have hmuZ : ArithmeticFunction.moebius (∏ p ∈ t, p) = (-1) ^ t.card := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors q t ht']
      rw [Finset.prod_congr rfl (fun p hp =>
        ArithmeticFunction.moebius_apply_prime (hpr p (ht' hp))), Finset.prod_const]
    have hcop : (Nat.Coprime (∏ p ∈ t, p) d1 ∧ Nat.Coprime (∏ p ∈ t, p) d2)
        ↔ ∀ p ∈ t, (¬ p ∣ d1 ∧ ¬ p ∣ d2) := by
      rw [Nat.coprime_prod_left_iff, Nat.coprime_prod_left_iff]
      constructor
      · rintro ⟨h1, h2⟩ p hp
        exact ⟨(hpr p (ht' hp)).coprime_iff_not_dvd.mp (h1 p hp),
          (hpr p (ht' hp)).coprime_iff_not_dvd.mp (h2 p hp)⟩
      · rintro h
        exact ⟨fun p hp => (hpr p (ht' hp)).coprime_iff_not_dvd.mpr (h p hp).1,
          fun p hp => (hpr p (ht' hp)).coprime_iff_not_dvd.mpr (h p hp).2⟩
    have hprod : (if Nat.Coprime (∏ p ∈ t, p) d1 ∧ Nat.Coprime (∏ p ∈ t, p) d2 then
        (1 : ℝ) else 0)
        = ∏ p ∈ t, (if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0) := by
      by_cases hc : ∀ p ∈ t, (¬ p ∣ d1 ∧ ¬ p ∣ d2)
      · rw [if_pos (hcop.mpr hc)]
        exact (Finset.prod_eq_one (fun p hp => by rw [if_pos (hc p hp)])).symm
      · rw [if_neg (fun h => hc (hcop.mp h))]
        push_neg at hc
        obtain ⟨p, hp, hpc⟩ := hc
        exact (Finset.prod_eq_zero hp (by rw [if_neg (fun hh => hh.2 (hpc hh.1))])).symm
    rw [hmuZ, hprod]
    push_cast
    rw [Finset.prod_neg]
  rw [sel_sum_divisors hq, Finset.sum_congr rfl hstep]
  have hprod2 : (∑ t ∈ q.primeFactors.powerset,
      ∏ p ∈ t, (-(if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0)))
      = ∏ p ∈ q.primeFactors, (1 - (if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0)) := by
    have h := Finset.prod_add (s := q.primeFactors)
      (f := fun p => -(if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0)) (g := fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  rw [hprod2]
  have hfac : (∏ p ∈ q.primeFactors, (1 - (if ¬ p ∣ d1 ∧ ¬ p ∣ d2 then (1 : ℝ) else 0)))
      = ∏ p ∈ q.primeFactors, (if p ∣ Nat.lcm d1 d2 then (1 : ℝ) else 0) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := hpr p hp
    have hiff := vdq_prime_dvd_lcm (d1 := d1) (d2 := d2) hpp
    by_cases h1 : p ∣ d1 <;> by_cases h2 : p ∣ d2 <;> simp [h1, h2, hiff]
  rw [hfac]
  have hfin : (∏ p ∈ q.primeFactors, (if p ∣ Nat.lcm d1 d2 then (1 : ℝ) else 0))
      = if q ∣ Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
    by_cases hc : ∀ p ∈ q.primeFactors, p ∣ Nat.lcm d1 d2
    · rw [if_pos (by
        rw [← Nat.prod_primeFactors_of_squarefree hq]
        exact vdq_prime_prod_dvd q.primeFactors hpr hc)]
      refine Finset.prod_eq_one (fun p hp => ?_)
      rw [if_pos (hc p hp)]
    · rw [if_neg (fun h => hc (fun p hp => dvd_trans (Nat.dvd_of_mem_primeFactors hp) h))]
      push_neg at hc
      obtain ⟨p, hp, hpd⟩ := hc
      exact Finset.prod_eq_zero hp (by rw [if_neg hpd])
  rw [hfin]

/-- Divisor reindexing: the divisors of `m` that are multiples of `f` are `f` times the divisors
of `m / f`. -/
private theorem vdq_divisors_filter_mul {m f : ℕ} (hf : f ∣ m) (hf0 : f ≠ 0) (hm0 : m ≠ 0) :
    (m.divisors.filter (fun d => f ∣ d)) = (m / f).divisors.image (fun c => f * c) := by
  have hm : m = f * (m / f) := (Nat.mul_div_cancel' hf).symm
  have hmf0 : m / f ≠ 0 := fun h => hm0 (by rw [hm, h, mul_zero])
  have hmul : ∀ c, f * c ∣ m ↔ c ∣ m / f := fun c => by
    conv_lhs => rw [hm]
    rw [Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hf0)]
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hfd⟩
    obtain ⟨c, rfl⟩ := hfd
    exact ⟨c, ⟨(hmul c).mp hd, hmf0⟩, rfl⟩
  · rintro ⟨c, ⟨hc, -⟩, rfl⟩
    exact ⟨⟨(hmul c).mpr hc, hm0⟩, dvd_mul_right f c⟩

/-- The Möbius sum over the divisors of the squarefree `M` restricted to those coprime to `r` is
the indicator of the prime factors of `M` all dividing `r`. -/
private theorem vdq_mu_sum_coprime {M r : ℕ} (hM : Squarefree M) (hr : r ≠ 0) :
    (∑ c ∈ M.divisors, (if Nat.Coprime c r then (ArithmeticFunction.moebius c : ℝ) else 0))
      = if M.primeFactors ⊆ r.primeFactors then 1 else 0 := by
  have hpr : ∀ p ∈ M.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hstep : ∀ t ∈ M.primeFactors.powerset,
      (if Nat.Coprime (∏ p ∈ t, p) r then (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) else 0)
      = ∏ p ∈ t, (-(if ¬ p ∣ r then (1 : ℝ) else 0)) := by
    intro t ht
    have ht' : t ⊆ M.primeFactors := Finset.mem_powerset.mp ht
    have hmuZ : ArithmeticFunction.moebius (∏ p ∈ t, p) = (-1) ^ t.card := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors M t ht']
      rw [Finset.prod_congr rfl (fun p hp =>
        ArithmeticFunction.moebius_apply_prime (hpr p (ht' hp))), Finset.prod_const]
    have hcop : Nat.Coprime (∏ p ∈ t, p) r ↔ ∀ p ∈ t, ¬ p ∣ r := by
      rw [Nat.coprime_prod_left_iff]
      exact forall₂_congr (fun p hp => (hpr p (ht' hp)).coprime_iff_not_dvd)
    have hprod : (if Nat.Coprime (∏ p ∈ t, p) r then (1 : ℝ) else 0)
        = ∏ p ∈ t, (if ¬ p ∣ r then (1 : ℝ) else 0) := by
      by_cases hc : ∀ p ∈ t, ¬ p ∣ r
      · rw [if_pos (hcop.mpr hc)]
        exact (Finset.prod_eq_one (fun p hp => by rw [if_pos (hc p hp)])).symm
      · rw [if_neg (fun h => hc (hcop.mp h))]
        push_neg at hc
        obtain ⟨p, hp, hpc⟩ := hc
        exact (Finset.prod_eq_zero hp (by rw [if_neg (fun h => h hpc)])).symm
    have hfac : (if Nat.Coprime (∏ p ∈ t, p) r then
        (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) else 0)
        = (-1 : ℝ) ^ t.card * (if Nat.Coprime (∏ p ∈ t, p) r then (1 : ℝ) else 0) := by
      by_cases hc : Nat.Coprime (∏ p ∈ t, p) r <;> simp [hc, hmuZ]
    rw [hfac, hprod, Finset.prod_neg]
  rw [sel_sum_divisors hM, Finset.sum_congr rfl hstep]
  have hprod2 : (∑ t ∈ M.primeFactors.powerset,
      ∏ p ∈ t, (-(if ¬ p ∣ r then (1 : ℝ) else 0)))
      = ∏ p ∈ M.primeFactors, (1 - (if ¬ p ∣ r then (1 : ℝ) else 0)) := by
    have h := Finset.prod_add (s := M.primeFactors)
      (f := fun p => -(if ¬ p ∣ r then (1 : ℝ) else 0)) (g := fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  rw [hprod2]
  have hfac : (∏ p ∈ M.primeFactors, (1 - (if ¬ p ∣ r then (1 : ℝ) else 0)))
      = ∏ p ∈ M.primeFactors, (if p ∣ r then (1 : ℝ) else 0) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    by_cases h : p ∣ r <;> simp [h]
  rw [hfac]
  by_cases hc : M.primeFactors ⊆ r.primeFactors
  · rw [if_pos hc]
    refine Finset.prod_eq_one (fun p hp => ?_)
    rw [if_pos (Nat.dvd_of_mem_primeFactors (hc hp))]
  · rw [if_neg hc]
    obtain ⟨p, hp, hpr'⟩ := Finset.not_subset.mp hc
    refine Finset.prod_eq_zero hp ?_
    rw [if_neg]
    intro h
    exact hpr' (Nat.mem_primeFactors.mpr ⟨hpr p hp, h, hr⟩)

/-- The alternating sum over all subsets of a finite set. -/
private theorem vdq_alt_sum (S : Finset ℕ) :
    (∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card) = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_add (s := S) (f := fun _ => (-1 : ℝ)) (g := fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at h
  rw [← h]
  have hz : ((-1 : ℝ) + 1) = 0 := by norm_num
  rw [hz]
  by_cases hS : S = ∅
  · rw [hS]; simp
  · rw [if_neg hS, zero_pow]
    rw [Finset.card_ne_zero]
    exact Finset.nonempty_iff_ne_empty.mpr hS

/-- `μ` is multiplicative at the split `d = f * c` of a squarefree `m`. -/
private theorem vdq_mu_mul {m f c : ℕ} (hm : Squarefree m) (hc : c ∣ m / f) (hf0 : f ≠ 0)
    (hf : f ∣ m) :
    (ArithmeticFunction.moebius (f * c) : ℝ) =
      (ArithmeticFunction.moebius f : ℝ) * ArithmeticFunction.moebius c := by
  have hm' : m = f * (m / f) := (Nat.mul_div_cancel' hf).symm
  have hfdvd : f * c ∣ m := by
    rw [hm']
    exact Nat.mul_dvd_mul_left f hc
  have hcop : Nat.Coprime f c := Nat.coprime_of_squarefree_mul (hm.squarefree_of_dvd hfdvd)
  exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop

/-- The single-side divisor sum: over the divisors of the squarefree `m` that are multiples of
`f` and coprime to `r`, the Möbius sum is `μ f` when `r` is coprime to `f` and the prime factors
of the cofactor all divide `r`, and zero otherwise. -/
private theorem vdq_side_sum {m f r : ℕ} (hm : Squarefree m) (hf : f ∣ m) (hf0 : f ≠ 0)
    (hm0 : m ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ m.divisors,
        (if f ∣ d ∧ Nat.Coprime r d then (ArithmeticFunction.moebius d : ℝ) else 0))
      = if Nat.Coprime r f ∧ (m / f).primeFactors ⊆ r.primeFactors then
          (ArithmeticFunction.moebius f : ℝ) else 0 := by
  have hm' : m = f * (m / f) := (Nat.mul_div_cancel' hf).symm
  have hmf0 : m / f ≠ 0 := fun h => hm0 (by rw [hm', h, mul_zero])
  have hsq : Squarefree (m / f) := hm.squarefree_of_dvd (Nat.div_dvd_of_dvd hf)
  have hset : m.divisors.filter (fun d => f ∣ d ∧ Nat.Coprime r d)
      = ((m / f).divisors.filter (fun c => Nat.Coprime r (f * c))).image (fun c => f * c) := by
    rw [← Finset.filter_filter (s := m.divisors) (p := fun d => f ∣ d)
      (q := fun d => Nat.Coprime r d)]
    rw [vdq_divisors_filter_mul hf hf0 hm0, Finset.filter_image]
  rw [← Finset.sum_filter, hset, Finset.sum_image]
  · rw [Finset.sum_filter]
    have hpt : ∀ c ∈ (m / f).divisors,
        (if Nat.Coprime r (f * c) then (ArithmeticFunction.moebius (f * c) : ℝ) else 0)
          = (if Nat.Coprime r f then (ArithmeticFunction.moebius f : ℝ) else 0) *
            (if Nat.Coprime r c then (ArithmeticFunction.moebius c : ℝ) else 0) := by
      intro c hc
      by_cases h1 : Nat.Coprime r f
      · by_cases h2 : Nat.Coprime r c
        · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2,
            vdq_mu_mul hm (Nat.dvd_of_mem_divisors hc) hf0 hf]
        · rw [if_neg (fun h => h2 (Nat.coprime_mul_iff_right.mp h).2), if_pos h1, if_neg h2,
            mul_zero]
      · rw [if_neg (fun h => h1 (Nat.coprime_mul_iff_right.mp h).1), if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hcomm : (∑ c ∈ (m / f).divisors, (if Nat.Coprime r c then
        (ArithmeticFunction.moebius c : ℝ) else 0))
        = ∑ c ∈ (m / f).divisors, (if Nat.Coprime c r then
            (ArithmeticFunction.moebius c : ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases h : Nat.Coprime r c
      · rw [if_pos h, if_pos (Nat.coprime_comm.mp h)]
      · rw [if_neg h, if_neg (fun hh => h (Nat.coprime_comm.mp hh))]
    rw [hcomm, vdq_mu_sum_coprime hsq hr]
    by_cases h1 : Nat.Coprime r f <;> by_cases h2 : (m / f).primeFactors ⊆ r.primeFactors <;>
      simp [h1, h2]
  · intro c _ c' _ hcc'
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hf0) hcc'

/-- The alternating Möbius sum over the divisors of the squarefree `q` whose prime set lies in `Z`
and contains `Y`: it is `(-1)^{|Y|}` exactly when `Y = Z`. -/
private theorem vdq_alt_div_sum {q : ℕ} (hq : Squarefree q) {Y Z : Finset ℕ}
    (hY : Y ⊆ Z) (hZ : Z ⊆ q.primeFactors) :
    (∑ r ∈ q.divisors, (if r.primeFactors ⊆ Z ∧ Y ⊆ r.primeFactors then
        (ArithmeticFunction.moebius r : ℝ) else 0))
      = if Y = Z then (-1 : ℝ) ^ Y.card else 0 := by
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hstep : ∀ t ∈ q.primeFactors.powerset,
      (if (∏ p ∈ t, p).primeFactors ⊆ Z ∧ Y ⊆ (∏ p ∈ t, p).primeFactors then
          (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) else 0)
        = if t ⊆ Z ∧ Y ⊆ t then (-1 : ℝ) ^ t.card else 0 := by
    intro t ht
    have ht' : t ⊆ q.primeFactors := Finset.mem_powerset.mp ht
    have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod (fun p hp => hpr p (ht' hp))
    have hmuZ : ArithmeticFunction.moebius (∏ p ∈ t, p) = (-1) ^ t.card := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors q t ht']
      rw [Finset.prod_congr rfl (fun p hp =>
        ArithmeticFunction.moebius_apply_prime (hpr p (ht' hp))), Finset.prod_const]
    rw [hpf]
    by_cases hc : t ⊆ Z ∧ Y ⊆ t
    · rw [if_pos hc, if_pos hc, hmuZ]
      push_cast
      rfl
    · rw [if_neg (fun h => hc ⟨h.1, h.2⟩), if_neg hc]
  rw [sel_sum_divisors hq, Finset.sum_congr rfl hstep]
  have hset : (q.primeFactors.powerset.filter (fun t => t ⊆ Z ∧ Y ⊆ t))
      = Z.powerset.filter (fun t => Y ⊆ t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hZ, h1, h2⟩
  rw [← Finset.sum_filter, hset]
  have hbij : (Z.powerset.filter (fun t => Y ⊆ t)) = (Z \ Y).powerset.image (fun u => Y ∪ u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t \ Y, ?_, Finset.union_sdiff_of_subset h2⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨h1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, Finset.subset_union_left⟩
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hY h
      · exact (Finset.mem_sdiff.mp (hu h)).1
  rw [hbij, Finset.sum_image]
  · have hcard : ∀ u ∈ (Z \ Y).powerset, (Y ∪ u).card = Y.card + u.card := by
      intro u hu
      refine Finset.card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro x hxY hxu
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hu hxu)).2 hxY
    rw [Finset.sum_congr rfl (fun u hu => by rw [hcard u hu, pow_add])]
    rw [← Finset.mul_sum, vdq_alt_sum]
    by_cases h : Z \ Y = ∅
    · rw [if_pos h, mul_one, if_pos (Finset.Subset.antisymm hY
        (Finset.sdiff_eq_empty_iff_subset.mp h))]
    · rw [if_neg h, mul_zero, if_neg]
      intro hYZ
      exact h (by rw [hYZ]; exact Finset.sdiff_self Z)
  · intro u hu u' hu' h
    have hu1 : u ⊆ Z \ Y := Finset.mem_powerset.mp hu
    have hu2 : u' ⊆ Z \ Y := Finset.mem_powerset.mp hu'
    have hYu : Y ∪ u = Y ∪ u' := h
    ext x
    constructor
    · intro hx
      have hm : x ∈ Y ∪ u' := hYu ▸ Finset.mem_union_right Y hx
      rcases Finset.mem_union.mp hm with h' | h'
      · exfalso
        exact (Finset.mem_sdiff.mp (hu1 hx)).2 h'
      · exact h'
    · intro hx
      have hm : x ∈ Y ∪ u := hYu.symm ▸ Finset.mem_union_right Y hx
      rcases Finset.mem_union.mp hm with h' | h'
      · exfalso
        exact (Finset.mem_sdiff.mp (hu2 hx)).2 h'
      · exact h'


/-- For squarefree `q` and `r ∣ q`, being coprime to `f` is the same as the prime factors of `r`
avoiding those of `f`. -/
private theorem vdq_coprime_iff_pf {q r f : ℕ} (hq : Squarefree q) (hr : r ∣ q) (hf0 : f ≠ 0) :
    (Nat.Coprime r f ↔ r.primeFactors ⊆ q.primeFactors \ f.primeFactors) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr)
  constructor
  · intro hc p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_sdiff.mpr ⟨Nat.primeFactors_mono hr hq0 hp, ?_⟩
    intro hpf
    exact (hpp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpr))
      (Nat.dvd_of_mem_primeFactors hpf)
  · intro hsub
    by_contra hc
    obtain ⟨p, hpp, hpr, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpr, hr0⟩
    exact (Finset.mem_sdiff.mp (hsub hmem)).2 (Nat.mem_primeFactors.mpr ⟨hpp, hpf, hf0⟩)

/-- The Möbius sum over the divisors of the squarefree `q` coprime to `f` whose prime set contains
`Y`: it is `(-1)^{|Y|}` exactly when `Y` is the set of primes of `q` above `f`, and zero otherwise.
-/
private theorem vdq_alt_div_sum' {q f : ℕ} (hq : Squarefree q) (hf0 : f ≠ 0) {Y : Finset ℕ} :
    (∑ r ∈ q.divisors, (if Nat.Coprime r f ∧ Y ⊆ r.primeFactors then
        (ArithmeticFunction.moebius r : ℝ) else 0))
      = if Y = q.primeFactors \ f.primeFactors then (-1 : ℝ) ^ Y.card else 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  by_cases hY : Y ⊆ q.primeFactors \ f.primeFactors
  · have h1 : (∑ r ∈ q.divisors, (if Nat.Coprime r f ∧ Y ⊆ r.primeFactors then
        (ArithmeticFunction.moebius r : ℝ) else 0))
        = ∑ r ∈ q.divisors, (if r.primeFactors ⊆ q.primeFactors \ f.primeFactors ∧
            Y ⊆ r.primeFactors then (ArithmeticFunction.moebius r : ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hiff := vdq_coprime_iff_pf hq (Nat.dvd_of_mem_divisors hr) hf0
      by_cases hc : Nat.Coprime r f <;> by_cases hy : Y ⊆ r.primeFactors
      · rw [if_pos ⟨hc, hy⟩, if_pos ⟨hiff.mp hc, hy⟩]
      · rw [if_neg (fun h => hy h.2), if_neg (fun h => hy h.2)]
      · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc (hiff.mpr h.1))]
      · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc (hiff.mpr h.1))]
    rw [h1]
    exact vdq_alt_div_sum hq hY (Finset.sdiff_subset)
  · by_cases hYZ : Y = q.primeFactors \ f.primeFactors
    · exact absurd (le_of_eq hYZ) hY
    · rw [if_neg hYZ]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      rw [if_neg]
      rintro ⟨hc, hYr⟩
      exact hY (hYr.trans ((vdq_coprime_iff_pf hq (Nat.dvd_of_mem_divisors hr) hf0).mp hc))

/-- The prime factors of the cofactor `m / f` of a squarefree `m`. -/
private theorem vdq_pf_div {m f : ℕ} (hm : Squarefree m) (hm0 : m ≠ 0) (hf : f ∣ m) (hf0 : f ≠ 0) :
    (m / f).primeFactors = m.primeFactors \ f.primeFactors := by
  have hmf0 : m / f ≠ 0 := by
    intro h
    exact hm0 (by rw [← Nat.mul_div_cancel' hf, h, mul_zero])
  have hcop : Nat.Coprime f (m / f) := Nat.coprime_of_squarefree_mul (by
    rw [Nat.mul_div_cancel' hf]; exact hm)
  ext p
  simp only [Finset.mem_sdiff, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, -⟩
    have hpm : p ∣ m := hpd.trans (Nat.div_dvd_of_dvd hf)
    refine ⟨⟨hp, hpm, hm0⟩, ?_⟩
    rintro ⟨-, hpf, -⟩
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpf hpd) hcop
  · rintro ⟨⟨hp, hpm, -⟩, hpnf⟩
    refine ⟨hp, ?_, hmf0⟩
    have hfm : p ∣ f * (m / f) := by rwa [Nat.mul_div_cancel' hf]
    rcases hp.dvd_mul.mp hfm with h | h
    · exact absurd h (fun hpf => hpnf ⟨hp, hpf, hf0⟩)
    · exact h

/-- A product of two indicators is the indicator of the conjunction. -/
private theorem vdq_ite_mul_ite (a b : Prop) [Decidable a] [Decidable b] (x y : ℝ) :
    (if a then x else 0) * (if b then y else 0) = (if a ∧ b then x * y else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- The Möbius collapse of the twisted form: over the divisors of the squarefree `m1`, `m2` that
are multiples of `f`, with the weight `[q ∣ lcm d1 d2]`, the Möbius sum is `(-1)` to the number of
primes of `q` above `f` exactly when the prime factors of `lcm m1 m2` are those of `f` together
with those of `q`. -/
private theorem vdq_collapse {q f m1 m2 : ℕ} (hq : Squarefree q) (hfm1 : f ∣ m1) (hfm2 : f ∣ m2)
    (hf0 : f ≠ 0) (hm1 : Squarefree m1) (hm2 : Squarefree m2) (hm10 : m1 ≠ 0) (hm20 : m2 ≠ 0) :
    (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
        (if f ∣ d1 ∧ f ∣ d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
            (if q ∣ Nat.lcm d1 d2 then 1 else 0)
        else 0))
      = if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
          (-1 : ℝ) ^ (q.primeFactors \ f.primeFactors).card else 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : ∀ r ∈ q.divisors, r ≠ 0 := fun r hr h =>
    hq0 (by simpa [h] using Nat.dvd_of_mem_divisors hr)
  have hmusq : (ArithmeticFunction.moebius f : ℝ) * ArithmeticFunction.moebius f = 1 := by
    have hfsq : Squarefree f := hm1.squarefree_of_dvd hfm1
    rw [ArithmeticFunction.moebius_apply_of_squarefree hfsq]
    push_cast
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  -- step 1: expand the indicator of `q ∣ lcm d1 d2` and factor the two sides
  have hstep : ∀ d1 ∈ m1.divisors, ∀ d2 ∈ m2.divisors,
      (if f ∣ d1 ∧ f ∣ d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
            (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0)
        = ∑ r ∈ q.divisors, (ArithmeticFunction.moebius r : ℝ) *
            ((if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
             (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)) := by
    intro d1 hd1 d2 hd2
    have hprod : ∀ r : ℕ,
        ((if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
         (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0))
          = (if (f ∣ d1 ∧ Nat.Coprime r d1) ∧ (f ∣ d2 ∧ Nat.Coprime r d2) then
              (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 else 0) :=
      fun r => vdq_ite_mul_ite _ _ _ _
    have hsum : (∑ r ∈ q.divisors, (ArithmeticFunction.moebius r : ℝ) *
          ((if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
           (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)))
        = ∑ r ∈ q.divisors, (ArithmeticFunction.moebius r : ℝ) *
          (if (f ∣ d1 ∧ Nat.Coprime r d1) ∧ (f ∣ d2 ∧ Nat.Coprime r d2) then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 else 0) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hprod r]
    rw [hsum]
    by_cases hfl : f ∣ d1 ∧ f ∣ d2
    · obtain ⟨hf1, hf2⟩ := hfl
      rw [if_pos ⟨hf1, hf2⟩]
      have hsum2 : (∑ r ∈ q.divisors, (ArithmeticFunction.moebius r : ℝ) *
            (if (f ∣ d1 ∧ Nat.Coprime r d1) ∧ (f ∣ d2 ∧ Nat.Coprime r d2) then
              (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 else 0))
          = ∑ r ∈ q.divisors, (ArithmeticFunction.moebius d1 : ℝ) *
              ArithmeticFunction.moebius d2 *
              ((ArithmeticFunction.moebius r : ℝ) *
                (if Nat.Coprime r d1 ∧ Nat.Coprime r d2 then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        by_cases h3 : Nat.Coprime r d1
        · by_cases h4 : Nat.Coprime r d2
          · rw [if_pos ⟨⟨hf1, h3⟩, ⟨hf2, h4⟩⟩, if_pos ⟨h3, h4⟩, mul_one]
            ring
          · rw [if_neg (fun h => h4 h.2.2), if_neg (fun h => h4 h.2)]
            ring
        · rw [if_neg (fun h => h3 h.1.2), if_neg (fun h => h3 h.1)]
          ring
      rw [hsum2, ← Finset.mul_sum, vdq_moebius_lcm hq]
    · rw [if_neg hfl]
      refine (Finset.sum_eq_zero (fun r _ => ?_)).symm
      rw [if_neg]
      · ring
      · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
        exact hfl ⟨h1, h2⟩
  rw [Finset.sum_congr rfl (fun d1 h1 => Finset.sum_congr rfl (fun d2 h2 => hstep d1 h1 d2 h2))]
  rw [Finset.sum_congr rfl (fun d1 _ => Finset.sum_comm), Finset.sum_comm]
  -- step 2: factor each `r` term
  have hfac : ∀ r ∈ q.divisors,
      (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors, (ArithmeticFunction.moebius r : ℝ) *
        ((if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
         (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)))
        = (ArithmeticFunction.moebius r : ℝ) *
          ((∑ d1 ∈ m1.divisors,
              (if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0)) *
           (∑ d2 ∈ m2.divisors,
              (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0))) := by
    intro r hr
    have hR : (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
        (if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
        (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0))
        = (∑ d1 ∈ m1.divisors,
              (if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0)) *
           (∑ d2 ∈ m2.divisors,
              (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d1 _ => ?_)
      rw [Finset.mul_sum]
    have hL : (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors, (ArithmeticFunction.moebius r : ℝ) *
        ((if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
         (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)))
        = (ArithmeticFunction.moebius r : ℝ) *
          (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
            (if f ∣ d1 ∧ Nat.Coprime r d1 then (ArithmeticFunction.moebius d1 : ℝ) else 0) *
            (if f ∣ d2 ∧ Nat.Coprime r d2 then (ArithmeticFunction.moebius d2 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d1 _ => ?_)
      rw [Finset.mul_sum]
    rw [hL, hR]
  rw [Finset.sum_congr rfl hfac]
  -- step 3: evaluate the two single-side sums
  rw [Finset.sum_congr rfl (fun r hr => by
    rw [vdq_side_sum hm1 hfm1 hf0 hm10 (hr0 r hr), vdq_side_sum hm2 hfm2 hf0 hm20 (hr0 r hr)])]
  -- step 4: combine the two indicators, using `(μ f) ^ 2 = 1`
  have hcomb : ∀ r : ℕ, (ArithmeticFunction.moebius r : ℝ) *
      ((if Nat.Coprime r f ∧ (m1 / f).primeFactors ⊆ r.primeFactors then
          (ArithmeticFunction.moebius f : ℝ) else 0) *
       (if Nat.Coprime r f ∧ (m2 / f).primeFactors ⊆ r.primeFactors then
          (ArithmeticFunction.moebius f : ℝ) else 0))
      = (if Nat.Coprime r f ∧ ((m1 / f).primeFactors ∪ (m2 / f).primeFactors) ⊆ r.primeFactors then
          (ArithmeticFunction.moebius r : ℝ) else 0) := by
    intro r
    have hAB : (if Nat.Coprime r f ∧ (m1 / f).primeFactors ⊆ r.primeFactors then
          (ArithmeticFunction.moebius f : ℝ) else 0) *
        (if Nat.Coprime r f ∧ (m2 / f).primeFactors ⊆ r.primeFactors then
          (ArithmeticFunction.moebius f : ℝ) else 0)
        = (if Nat.Coprime r f ∧ ((m1 / f).primeFactors ∪ (m2 / f).primeFactors) ⊆
            r.primeFactors then (1 : ℝ) else 0) := by
      rw [vdq_ite_mul_ite, hmusq]
      by_cases hC : Nat.Coprime r f ∧ ((m1 / f).primeFactors ∪ (m2 / f).primeFactors) ⊆ r.primeFactors
      · have hx : (m1 / f).primeFactors ⊆ r.primeFactors :=
          (Finset.union_subset_iff.mp hC.2).1
        have hy : (m2 / f).primeFactors ⊆ r.primeFactors :=
          (Finset.union_subset_iff.mp hC.2).2
        rw [if_pos hC, if_pos ⟨⟨hC.1, hx⟩, ⟨hC.1, hy⟩⟩]
      · rw [if_neg hC]
        rw [if_neg]
        rintro ⟨⟨hc1, hx⟩, ⟨-, hy⟩⟩
        exact hC ⟨hc1, Finset.union_subset hx hy⟩
    rw [hAB]
    by_cases hC : Nat.Coprime r f ∧ ((m1 / f).primeFactors ∪ (m2 / f).primeFactors) ⊆ r.primeFactors
    · rw [if_pos hC, if_pos hC, mul_one]
    · rw [if_neg hC, if_neg hC, mul_zero]
  rw [Finset.sum_congr rfl (fun r _ => hcomb r)]
  -- step 5: the alternating divisor sum, then translate the conditions
  rw [vdq_alt_div_sum' hq hf0 (Y := (m1 / f).primeFactors ∪ (m2 / f).primeFactors)]
  have hY : (m1 / f).primeFactors ∪ (m2 / f).primeFactors
      = (Nat.lcm m1 m2).primeFactors \ f.primeFactors := by
    rw [vdq_pf_div hm1 hm10 hfm1 hf0, vdq_pf_div hm2 hm20 hfm2 hf0, sel_pf_lcm hm10 hm20,
      Finset.union_sdiff_distrib]
  rw [hY]
  have hsub : f.primeFactors ⊆ (Nat.lcm m1 m2).primeFactors :=
    Nat.primeFactors_mono (dvd_trans hfm1 (Nat.dvd_lcm_left _ _)) (Nat.lcm_ne_zero hm10 hm20)
  have hcond : ((Nat.lcm m1 m2).primeFactors \ f.primeFactors = q.primeFactors \ f.primeFactors)
      ↔ ((Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors) := by
    constructor
    · intro h
      rw [← Finset.sdiff_union_of_subset hsub, h, Finset.sdiff_union_self_eq_union,
        Finset.union_comm]
    · intro h
      rw [h, Finset.union_sdiff_left]
  by_cases hcase : (Nat.lcm m1 m2).primeFactors \ f.primeFactors = q.primeFactors \ f.primeFactors
  · rw [if_pos hcase, if_pos (hcond.mp hcase), hcase]
  · rw [if_neg hcase, if_neg (fun h => hcase (hcond.mpr h))]

/-- The density is multiplicative across `lcm` and `gcd` (proved in `VDQSelbergDiagonal1122d`,
restated here because that module still carries `sorry`s and cannot be imported). -/
private theorem vdq_density_lcm_gcd (w : ℕ) {d1 d2 : ℕ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    envelopingDensity w (Nat.lcm d1 d2) * envelopingDensity w (Nat.gcd d1 d2) =
      envelopingDensity w d1 * envelopingDensity w d2 := by
  unfold envelopingDensity
  have hl : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      rcases (Nat.Prime.dvd_mul hp).mp (hpd.trans (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left d1 d2), Nat.lcm_ne_zero h1 h2⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right d1 d2), Nat.lcm_ne_zero h1 h2⟩
  rw [hl, Nat.primeFactors_gcd h1 h2]
  exact Finset.prod_union_inter

/-- Rewriting the quadratic form in the `y` variables: the scaled twisted form is the sum over
divisors `d1`, `d2` of `P` with the Möbius weights and the reciprocal density at the gcd. -/
private theorem vdq_reduce_a {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    let D := (envelopingPrimeProduct w z).divisors
    let Y : ℕ → ℝ := fun d => ∑ m ∈ D, (if d ∣ m ∧ (m : ℝ) ≤ z then envelopingH w m else 0)
    envelopingG w 1 z ^ 2 * envelopingDensity w q *
        (∑ d1 ∈ D, ∑ d2 ∈ D,
          (if q ∣ Nat.lcm d1 d2 then
            envelopingRho w d1 z * envelopingRho w d2 z *
              envelopingDensity w (Nat.lcm d1 d2 / q) else 0))
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          (if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              (Y d1 * Y d2) * (1 / envelopingDensity w (Nat.gcd d1 d2)) else 0) := by
  intro D Y
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd h => hP0 (by simpa [h] using Nat.dvd_of_mem_divisors hd)
  have hgd : ∀ d ∈ D, envelopingDensity w d ≠ 0 := fun d hd =>
    vdq_sd_density_ne (Nat.dvd_of_mem_divisors hd)
  have hYG : ∀ d ∈ D, envelopingDensity w d * envelopingG w d z = Y d := fun d hd =>
    sel_gG w hw z hz hd
  have hG1 : envelopingG w 1 z ≠ 0 := by
    have h1 := sel_G1 w hw z hz
    have : 0 < envelopingG w 1 z := lt_of_lt_of_le one_pos (envelopingG_one_le w hz)
    exact ne_of_gt this
  have hgcdmem : ∀ d1 ∈ D, ∀ d2 ∈ D, Nat.gcd d1 d2 ∈ D := fun d1 hd1 d2 hd2 =>
    Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_of_mem_divisors hd1), hP0⟩
  have hterm : ∀ d1 ∈ D, ∀ d2 ∈ D,
      envelopingG w 1 z ^ 2 * envelopingDensity w q *
        (if q ∣ Nat.lcm d1 d2 then
          envelopingRho w d1 z * envelopingRho w d2 z *
            envelopingDensity w (Nat.lcm d1 d2 / q) else 0)
        = (if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              (Y d1 * Y d2) * (1 / envelopingDensity w (Nat.gcd d1 d2)) else 0) := by
    intro d1 hd1 d2 hd2
    have h1 := hD0 d1 hd1
    have h2 := hD0 d2 hd2
    by_cases hqc : q ∣ Nat.lcm d1 d2
    · rw [if_pos hqc, if_pos hqc]
      have hdiv := vdq_density_div hw hq hd1 hd2 hqc
      have hlcm : envelopingDensity w (Nat.lcm d1 d2) =
          envelopingDensity w d1 * envelopingDensity w d2 /
            envelopingDensity w (Nat.gcd d1 d2) := by
        rw [eq_div_iff (hgd _ (hgcdmem d1 hd1 d2 hd2))]
        exact vdq_density_lcm_gcd w h1 h2
      have hGd1 : envelopingG w d1 z = Y d1 / envelopingDensity w d1 := by
        rw [eq_div_iff (hgd d1 hd1)]
        simpa [mul_comm] using hYG d1 hd1
      have hGd2 : envelopingG w d2 z = Y d2 / envelopingDensity w d2 := by
        rw [eq_div_iff (hgd d2 hd2)]
        simpa [mul_comm] using hYG d2 hd2
      have hgq : envelopingDensity w q ≠ 0 := vdq_sd_density_ne hq
      have hggcd : envelopingDensity w (Nat.gcd d1 d2) ≠ 0 := hgd _ (hgcdmem d1 hd1 d2 hd2)
      unfold envelopingRho
      rw [hdiv, hlcm, hGd1, hGd2]
      field_simp
      field_simp [hgd d1 hd1, hgd d2 hd2]
    · rw [if_neg hqc, if_neg hqc, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d1 hd1 => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun d2 hd2 => hterm d1 hd1 d2 hd2)

/-- The divisors of a divisor of `P` are a filtered set of the divisors of `P`. -/
private theorem vdq_filter_divisors {w : ℕ} {z : ℝ} {m : ℕ}
    (hm : m ∈ (envelopingPrimeProduct w z).divisors) :
    ((envelopingPrimeProduct w z).divisors.filter (fun d => d ∣ m)) = m.divisors := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hm0 : m ≠ 0 := fun h => hP0 (by simpa [h] using Nat.dvd_of_mem_divisors hm)
  have hmP : m ∣ envelopingPrimeProduct w z := Nat.dvd_of_mem_divisors hm
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨h, hm0⟩
  · rintro ⟨h, -⟩
    exact ⟨⟨h.trans hmP, hP0⟩, h⟩

/-- `1` over the density at a divisor of `P` is the divisor sum of `1` over `h`. -/
private theorem vdq_inv_g_sum {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {m : ℕ}
    (hm : m ∈ (envelopingPrimeProduct w z).divisors) :
    1 / envelopingDensity w m =
      ∑ f ∈ (envelopingPrimeProduct w z).divisors,
        (if f ∣ m then 1 / envelopingH w f else 0) := by
  have hmP : m ∣ envelopingPrimeProduct w z := Nat.dvd_of_mem_divisors hm
  simp only [one_div]
  rw [← sel_inv_g w hw z hmP]
  rw [← vdq_filter_divisors hm, Finset.sum_filter]

/-- The product of two `y` sums. -/
private theorem vdq_Y_mul {w : ℕ} {z : ℝ} (d1 d2 : ℕ) :
    (∑ m ∈ (envelopingPrimeProduct w z).divisors,
        (if d1 ∣ m ∧ (m : ℝ) ≤ z then envelopingH w m else 0)) *
      (∑ m ∈ (envelopingPrimeProduct w z).divisors,
        (if d2 ∣ m ∧ (m : ℝ) ≤ z then envelopingH w m else 0))
      = ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
            ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
             (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [Finset.mul_sum]

/- Reordering the fivefold sum: the `f` sum goes outside. -/
set_option maxHeartbeats 1000000 in
private theorem vdq_reorder {w : ℕ} {z : ℝ} (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ f ∈ (envelopingPrimeProduct w z).divisors, F d1 d2 m1 m2 f)
      = ∑ f ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors, F d1 d2 m1 m2 f := by
  set D := (envelopingPrimeProduct w z).divisors with hD
  have s1 : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, ∑ f ∈ D, F d1 d2 m1 m2 f)
      = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ f ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ =>
      Finset.sum_congr rfl (fun m1 _ => Finset.sum_comm)))
  have s2 : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ f ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ f ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ =>
      Finset.sum_comm))
  have s3 : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ f ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ d1 ∈ D, ∑ f ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun d1 _ => Finset.sum_comm)
  have s4 : (∑ d1 ∈ D, ∑ f ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ f ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f :=
    Finset.sum_comm
  have s5 : (∑ f ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ f ∈ D, ∑ d1 ∈ D, ∑ m1 ∈ D, ∑ d2 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun d1 _ =>
      Finset.sum_comm))
  have s6 : (∑ f ∈ D, ∑ d1 ∈ D, ∑ m1 ∈ D, ∑ d2 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ f ∈ D, ∑ m1 ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
  have s7 : (∑ f ∈ D, ∑ m1 ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ f ∈ D, ∑ m1 ∈ D, ∑ d1 ∈ D, ∑ m2 ∈ D, ∑ d2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun m1 _ =>
      Finset.sum_congr rfl (fun d1 _ => Finset.sum_comm)))
  have s8 : (∑ f ∈ D, ∑ m1 ∈ D, ∑ d1 ∈ D, ∑ m2 ∈ D, ∑ d2 ∈ D, F d1 d2 m1 m2 f)
      = ∑ f ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, F d1 d2 m1 m2 f := by
    refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun m1 _ =>
      Finset.sum_comm))
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

/-- Expanding the `y` sums and the reciprocal density into a fivefold sum. -/
private theorem vdq_reduce_b1 {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    let D := (envelopingPrimeProduct w z).divisors
    let Y : ℕ → ℝ := fun d => ∑ m ∈ D, (if d ∣ m ∧ (m : ℝ) ≤ z then envelopingH w m else 0)
    (∑ d1 ∈ D, ∑ d2 ∈ D,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
            (Y d1 * Y d2) * (1 / envelopingDensity w (Nat.gcd d1 d2)) else 0))
      = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, ∑ f ∈ D,
          (if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
               (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
              (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0) := by
  intro D Y
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hgcdmem : ∀ d1 ∈ D, ∀ d2 ∈ D, Nat.gcd d1 d2 ∈ D := fun d1 hd1 d2 hd2 =>
    Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_of_mem_divisors hd1), hP0⟩
  refine Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => ?_))
  have hYu : Y d1 * Y d2 = ∑ m1 ∈ D, ∑ m2 ∈ D,
      ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
       (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) :=
    vdq_Y_mul d1 d2
  have hg : 1 / envelopingDensity w (Nat.gcd d1 d2) =
      ∑ f ∈ D, (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) := by
    rw [vdq_inv_g_sum hw (hgcdmem d1 hd1 d2 hd2)]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hfd : f ∣ Nat.gcd d1 d2
    · rw [if_pos hfd, if_pos (Nat.dvd_gcd_iff.mp hfd)]
    · rw [if_neg hfd, if_neg (fun hh => hfd (Nat.dvd_gcd_iff.mpr hh))]
  by_cases hqc : q ∣ Nat.lcm d1 d2
  · rw [if_pos hqc]
    have hstep : ∀ m1 ∈ D, ∀ m2 ∈ D, ∀ f ∈ D,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
            ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
             (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
            (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0)
          = (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
            ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
             (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
            (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) := by
      intro m1 _ m2 _ f _
      rw [if_pos hqc]
    rw [Finset.sum_congr rfl (fun m1 hm1 => Finset.sum_congr rfl (fun m2 hm2 =>
      Finset.sum_congr rfl (fun f hf => hstep m1 hm1 m2 hm2 f hf)))]
    rw [hYu, hg, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    ring
  · rw [if_neg hqc]
    refine (Finset.sum_eq_zero (fun m1 _ => Finset.sum_eq_zero (fun m2 _ =>
      Finset.sum_eq_zero (fun f _ => ?_)))).symm
    rw [if_neg hqc]

/-- Turning the indicators `[d1 ∣ m1]`, `[d2 ∣ m2]` into the divisor domains. -/
private theorem vdq_fold {w : ℕ} {z : ℝ} {m1 m2 : ℕ}
    (hm1 : m1 ∈ (envelopingPrimeProduct w z).divisors)
    (hm2 : m2 ∈ (envelopingPrimeProduct w z).divisors) (X : ℕ → ℕ → ℝ) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        ((if d1 ∣ m1 then (1 : ℝ) else 0) *
          ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2)))
      = ∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors, X d1 d2 := by
  have h1 : (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        ((if d1 ∣ m1 then (1 : ℝ) else 0) *
          ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2)))
      = ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ((if d1 ∣ m1 then (1 : ℝ) else 0) *
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
              ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2)) := by
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    rw [Finset.mul_sum]
  rw [h1]
  have h2 : (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ((if d1 ∣ m1 then (1 : ℝ) else 0) *
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2)))
      = ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          (if d1 ∣ m1 then (∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2)) else 0) := by
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    by_cases h : d1 ∣ m1 <;> simp [h]
  rw [h2, ← Finset.sum_filter, vdq_filter_divisors hm1]
  refine Finset.sum_congr rfl (fun d1 _ => ?_)
  have h3 : (∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        ((if d2 ∣ m2 then (1 : ℝ) else 0) * X d1 d2))
      = ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if d2 ∣ m2 then X d1 d2 else 0) := by
    refine Finset.sum_congr rfl (fun d2 _ => ?_)
    by_cases h : d2 ∣ m2 <;> simp [h]
  rw [h3, ← Finset.sum_filter, vdq_filter_divisors hm2]

/- The inner computation over `d1`, `d2` for fixed `f`, `m1`, `m2`. -/
set_option maxHeartbeats 1000000 in
private theorem vdq_key {w : ℕ} {z : ℝ} {q m1 m2 f : ℕ}
    (hm1 : m1 ∈ (envelopingPrimeProduct w z).divisors)
    (hm2 : m2 ∈ (envelopingPrimeProduct w z).divisors) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
            ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
             (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
            (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))
      = (1 / envelopingH w f) *
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
                (if f ∣ d1 ∧ f ∣ d2 then
                  (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                    (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0))
          else 0) := by
  by_cases h1z : (m1 : ℝ) ≤ z
  · by_cases h2z : (m2 : ℝ) ≤ z
    · rw [if_pos ⟨h1z, h2z⟩]
      have hA1 : ∀ d1, (if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0)
          = (if d1 ∣ m1 then (1 : ℝ) else 0) * envelopingH w m1 := by
        intro d1
        by_cases h : d1 ∣ m1 <;> simp [h, h1z]
      have hA2 : ∀ d2, (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)
          = (if d2 ∣ m2 then (1 : ℝ) else 0) * envelopingH w m2 := by
        intro d2
        by_cases h : d2 ∣ m2 <;> simp [h, h2z]
      have hX : ∀ d1 d2, (if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0)
          = (1 / envelopingH w f) * (if f ∣ d1 ∧ f ∣ d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0) := by
        intro d1 d2
        by_cases hq : q ∣ Nat.lcm d1 d2 <;> by_cases hf : f ∣ d1 ∧ f ∣ d2 <;>
          (simp [hq, hf]; try ring_nf)
      have hpt : ∀ d1 d2,
          (if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
               (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
              (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0)
          = envelopingH w m1 * envelopingH w m2 *
              ((if d1 ∣ m1 then (1 : ℝ) else 0) *
                ((if d2 ∣ m2 then (1 : ℝ) else 0) *
                  (if q ∣ Nat.lcm d1 d2 then
                    (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                      (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))) := by
        intro d1 d2
        rw [hA1 d1, hA2 d2]
        by_cases hq : q ∣ Nat.lcm d1 d2 <;>
          (simp [hq]; try ring_nf)
      rw [Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ => hpt d1 d2))]
      have hfac : (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
              envelopingH w m1 * envelopingH w m2 *
                ((if d1 ∣ m1 then (1 : ℝ) else 0) *
                  ((if d2 ∣ m2 then (1 : ℝ) else 0) *
                    (if q ∣ Nat.lcm d1 d2 then
                      (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                        (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))))
          = envelopingH w m1 * envelopingH w m2 *
              (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
                ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
                  ((if d1 ∣ m1 then (1 : ℝ) else 0) *
                    ((if d2 ∣ m2 then (1 : ℝ) else 0) *
                      (if q ∣ Nat.lcm d1 d2 then
                        (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                          (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d1 _ => ?_)
        rw [Finset.mul_sum]
      rw [hfac, vdq_fold hm1 hm2]
      have hY : (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
            (if q ∣ Nat.lcm d1 d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))
          = (1 / envelopingH w f) * (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
              (if f ∣ d1 ∧ f ∣ d2 then
                (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                  (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d1 _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d2 _ => hX d1 d2)
      rw [hY]
      ring_nf
    · rw [if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => h2z h.2), mul_zero]
      refine Finset.sum_eq_zero (fun d1 _ => Finset.sum_eq_zero (fun d2 _ => ?_))
      by_cases hq : q ∣ Nat.lcm d1 d2
      · rw [if_pos hq]
        have h0 : (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0) = 0 := by
          rw [if_neg (fun h => h2z h.2)]
        rw [h0]
        simp
      · rw [if_neg hq]
  · rw [if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => h1z h.1), mul_zero]
    refine Finset.sum_eq_zero (fun d1 _ => Finset.sum_eq_zero (fun d2 _ => ?_))
    by_cases hq : q ∣ Nat.lcm d1 d2
    · rw [if_pos hq]
      have h0 : (if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) = 0 := by
        rw [if_neg (fun h => h1z h.2)]
      rw [h0]
      simp
    · rw [if_neg hq]

/- The fivefold sum, reordered and folded, is the sum over `f`, `m1`, `m2` of the collapse
integrand. -/
set_option maxHeartbeats 1000000 in
private theorem vdq_reduce_b {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    let D := (envelopingPrimeProduct w z).divisors
    (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m1 ∈ D, ∑ m2 ∈ D, ∑ f ∈ D,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
            ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
             (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
            (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))
      = ∑ f ∈ D, (1 / envelopingH w f) *
          ∑ m1 ∈ D, ∑ m2 ∈ D,
            (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
              envelopingH w m1 * envelopingH w m2 *
                (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
                  (if f ∣ d1 ∧ f ∣ d2 then
                    (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                      (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0))
            else 0) := by
  intro D
  rw [vdq_reorder (F := fun d1 d2 m1 m2 f =>
    (if q ∣ Nat.lcm d1 d2 then
      (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
        ((if d1 ∣ m1 ∧ (m1 : ℝ) ≤ z then envelopingH w m1 else 0) *
         (if d2 ∣ m2 ∧ (m2 : ℝ) ≤ z then envelopingH w m2 else 0)) *
        (if f ∣ d1 ∧ f ∣ d2 then 1 / envelopingH w f else 0) else 0))]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m1 hm1 => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m2 hm2 => ?_)
  exact vdq_key hm1 hm2

/- The signed divisor sum of `1 / h` over a squarefree `k`: `∑_{a ∣ k} μ a / h a` is the product
`∏_{p ∣ k} (1 - 1 / h p)`. This is the local factor of the diagonalized kernel. -/
set_option maxHeartbeats 1000000 in
private theorem vdq_mu_inv_h {w k : ℕ} (hk : Squarefree k) :
    (∑ a ∈ k.divisors, (ArithmeticFunction.moebius a : ℝ) * (1 / envelopingH w a))
      = ∏ p ∈ k.primeFactors, (1 - 1 / envelopingH w p) := by
  have hpr : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hstep : ∀ t ∈ k.primeFactors.powerset,
      (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) * (1 / envelopingH w (∏ p ∈ t, p))
        = ∏ p ∈ t, (-(1 / envelopingH w p)) := by
    intro t ht
    have ht' : t ⊆ k.primeFactors := Finset.mem_powerset.mp ht
    have hmuZ : ArithmeticFunction.moebius (∏ p ∈ t, p) = (-1) ^ t.card := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors k t ht']
      rw [Finset.prod_congr rfl (fun p hp =>
        ArithmeticFunction.moebius_apply_prime (hpr p (ht' hp))), Finset.prod_const]
    have hpp : ∀ p ∈ t, envelopingH w p =
        (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
      intro p hp
      have hprime := hpr p (ht' hp)
      unfold envelopingH
      rw [if_pos hprime.squarefree, hprime.primeFactors, Finset.prod_singleton]
    have hH : envelopingH w (∏ p ∈ t, p) = ∏ p ∈ t, envelopingH w p := by
      rw [sel_h_prod w hk ht']
      exact Finset.prod_congr rfl (fun p hp => (hpp p hp).symm)
    rw [hmuZ, hH, one_div, ← Finset.prod_inv_distrib, Finset.prod_neg]
    push_cast
    simp only [one_div]
  rw [sel_sum_divisors hk, Finset.sum_congr rfl hstep]
  have hprod2 : (∑ t ∈ k.primeFactors.powerset, ∏ p ∈ t, (-(1 / envelopingH w p)))
      = ∏ p ∈ k.primeFactors, (1 - (1 / envelopingH w p)) := by
    have h := Finset.prod_add (s := k.primeFactors)
      (f := fun p => -(1 / envelopingH w p)) (g := fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  rw [hprod2]

/- Applying the Möbius collapse inside the reduced sum. The side conditions `f ∣ m1`, `f ∣ m2` are
carried explicitly, since the inner double sum vanishes when either fails. -/
set_option maxHeartbeats 1000000 in
private theorem vdq_reduce_c {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    let D := (envelopingPrimeProduct w z).divisors
    (∑ f ∈ D, (1 / envelopingH w f) * ∑ m1 ∈ D, ∑ m2 ∈ D,
        (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
          envelopingH w m1 * envelopingH w m2 *
            (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
              (if f ∣ d1 ∧ f ∣ d2 then
                (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                  (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0))
        else 0))
      = ∑ f ∈ D, (1 / envelopingH w f) * ∑ m1 ∈ D, ∑ m2 ∈ D,
        (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
          envelopingH w m1 * envelopingH w m2 *
            (if f ∣ m1 ∧ f ∣ m2 then
              (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                (-1 : ℝ) ^ (q.primeFactors \ f.primeFactors).card else 0)
            else 0)
        else 0) := by
  intro D
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hsq : ∀ m ∈ D, Squarefree m := fun m hm =>
    (enveloping_divisor_support (J := 5) hw (Nat.dvd_of_mem_divisors hm)).1
  have hm0 : ∀ m ∈ D, m ≠ 0 := fun m hm h =>
    hP0 (by simpa [h] using Nat.dvd_of_mem_divisors hm)
  have hqsq : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hD0 : ∀ m ∈ D, m ≠ 0 := hm0
  refine Finset.sum_congr rfl (fun f hf => ?_)
  refine congrArg (fun x => (1 / envelopingH w f) * x) ?_
  refine Finset.sum_congr rfl (fun m1 hm1 => Finset.sum_congr rfl (fun m2 hm2 => ?_))
  by_cases hf1 : f ∣ m1
  · by_cases hf2 : f ∣ m2
    · by_cases hz1 : (m1 : ℝ) ≤ z
      · by_cases hz2 : (m2 : ℝ) ≤ z
        · rw [if_pos ⟨hz1, hz2⟩, if_pos ⟨hz1, hz2⟩, if_pos ⟨hf1, hf2⟩,
            vdq_collapse hqsq hf1 hf2 (hD0 f hf) (hsq m1 hm1) (hsq m2 hm2)
              (hm0 m1 hm1) (hm0 m2 hm2)]
        · rw [if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => hz2 h.2),
            if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => hz2 h.2)]
      · rw [if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => hz1 h.1),
          if_neg (fun h : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z => hz1 h.1)]
    · have hR : (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
          envelopingH w m1 * envelopingH w m2 *
            (if f ∣ m1 ∧ f ∣ m2 then
              (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                (-1 : ℝ) ^ (q.primeFactors \ f.primeFactors).card else 0) else 0)
          else 0) = 0 := by
        by_cases hc : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z
        · rw [if_pos hc, if_neg (fun h : f ∣ m1 ∧ f ∣ m2 => hf2 h.2), mul_zero]
        · rw [if_neg hc]
      rw [hR]
      by_cases hc : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z
      · rw [if_pos hc]
        have h0 : (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
            (if f ∣ d1 ∧ f ∣ d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
                (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun d1 hd1 => Finset.sum_eq_zero (fun d2 hd2 => ?_))
          rw [if_neg]
          rintro ⟨-, hfd2⟩
          exact hf2 (hfd2.trans (Nat.dvd_of_mem_divisors hd2))
        rw [h0, mul_zero]
      · rw [if_neg hc]
  · have hR : (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
        envelopingH w m1 * envelopingH w m2 *
          (if f ∣ m1 ∧ f ∣ m2 then
            (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
              (-1 : ℝ) ^ (q.primeFactors \ f.primeFactors).card else 0) else 0)
        else 0) = 0 := by
      by_cases hc : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z
      · rw [if_pos hc, if_neg (fun h : f ∣ m1 ∧ f ∣ m2 => hf1 h.1), mul_zero]
      · rw [if_neg hc]
    rw [hR]
    by_cases hc : (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z
    · rw [if_pos hc]
      have h0 : (∑ d1 ∈ m1.divisors, ∑ d2 ∈ m2.divisors,
          (if f ∣ d1 ∧ f ∣ d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * ArithmeticFunction.moebius d2 *
              (if q ∣ Nat.lcm d1 d2 then 1 else 0) else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun d1 hd1 => Finset.sum_eq_zero (fun d2 hd2 => ?_))
        rw [if_neg]
        rintro ⟨hfd1, -⟩
        exact hf1 (hfd1.trans (Nat.dvd_of_mem_divisors hd1))
      rw [h0, mul_zero]
    · rw [if_neg hc]

/- Recovering the coprime part and the `q` part of `m = n * a` when `(n, q) = 1` and `a ∣ q`.
This is the injectivity input of the final reindexing. -/
private theorem vdq_gcd_mul {n q a : ℕ} (hnq : Nat.Coprime n q) (ha : a ∣ q) (hq0 : q ≠ 0) :
    Nat.gcd (n * a) q = a ∧ (n * a) / Nat.gcd (n * a) q = n := by
  have ha0 : a ≠ 0 := fun h => hq0 (by simpa [h] using ha)
  have hapos : 0 < a := Nat.pos_of_ne_zero ha0
  have hle : a ∣ Nat.gcd (n * a) q := Nat.dvd_gcd (dvd_mul_left a n) ha
  have hge : Nat.gcd (n * a) q ∣ a := by
    have hg : Nat.gcd (n * a) q ∣ n * a := Nat.gcd_dvd_left _ _
    have hcq : Nat.gcd (n * a) q ∣ q := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (Nat.gcd (n * a) q) n := (hnq.coprime_dvd_right hcq).symm
    have hg' : Nat.gcd (n * a) q ∣ a * n := by
      rw [mul_comm a n]
      exact hg
    exact hcop.dvd_of_dvd_mul_right hg'
  have h1 : Nat.gcd (n * a) q = a := Nat.dvd_antisymm hge hle
  refine ⟨h1, ?_⟩
  rw [h1]
  first
    | exact Nat.mul_div_right n hapos
    | exact Nat.mul_div_cancel n hapos

/- `h` is multiplicative along the decomposition `m = n * a` of a squarefree `m`. -/
private theorem vdq_h_mul {w n a : ℕ} (hcop : Nat.Coprime n a) (hn : n ≠ 0) (ha : a ≠ 0)
    (hsq : Squarefree (n * a)) :
    envelopingH w (n * a) = envelopingH w n * envelopingH w a := by
  have hsn : Squarefree n := hsq.squarefree_of_dvd (dvd_mul_right n a)
  have hsa : Squarefree a := hsq.squarefree_of_dvd (dvd_mul_left a n)
  have hdisj : Disjoint n.primeFactors a.primeFactors :=
    Finset.disjoint_left.mpr (fun p hpn hpa =>
      (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hpn).one_lt
        (Nat.dvd_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpa)) hcop)
  unfold envelopingH
  rw [if_pos hsq, if_pos hsn, if_pos hsa, Nat.primeFactors_mul hn ha, Finset.prod_union hdisj]

/- Vanishing off the diagonal of the outside parts: if some prime of `pf(lcm m1 m2) \ pf q` does
not divide `gcd m1 m2`, then the `f`-sum is empty, because `pf f ∪ pf q = pf(lcm)` forces that
prime into `pf f ⊆ pf(gcd m1 m2)`. -/
private theorem vdq_fsum_vanish {w : ℕ} {z : ℝ} {q m1 m2 : ℕ} (hm10 : m1 ≠ 0) (hm20 : m2 ≠ 0)
    (hnot : ¬ ((Nat.lcm m1 m2).primeFactors \ q.primeFactors) ⊆ (Nat.gcd m1 m2).primeFactors) :
    (∑ f ∈ (envelopingPrimeProduct w z).divisors,
        (1 / envelopingH w f) *
          (if f ∣ m1 ∧ f ∣ m2 then
            (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
              (-1 : ℝ) ^ (q.primeFactors \ f.primeFactors).card else 0)
          else 0)) = 0 := by
  obtain ⟨p, hp1, hp2⟩ := Finset.not_subset.mp hnot
  refine Finset.sum_eq_zero (fun f hf => ?_)
  by_cases hfm : f ∣ m1 ∧ f ∣ m2
  · rw [if_pos hfm]
    by_cases hpf : (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors
    · rw [if_pos hpf]
      exfalso
      have hp_lcm : p ∈ (Nat.lcm m1 m2).primeFactors := (Finset.mem_sdiff.mp hp1).1
      have hp_notq : p ∉ q.primeFactors := (Finset.mem_sdiff.mp hp1).2
      have hmem : p ∈ f.primeFactors ∪ q.primeFactors := by rw [← hpf]; exact hp_lcm
      have hpf' : p ∈ f.primeFactors := (Finset.mem_union.mp hmem).resolve_right hp_notq
      have hfgcd : f ∣ Nat.gcd m1 m2 := Nat.dvd_gcd hfm.1 hfm.2
      exact hp2 (Nat.primeFactors_mono hfgcd (Nat.gcd_ne_zero_left hm10) hpf')
    · rw [if_neg hpf]
      ring
  · rw [if_neg hfm]
    ring

/- The `lcm` of the twice-scaled pair, and its prime set. -/
private theorem vdq_lcm_mul (n a1 a2 : ℕ) :
    Nat.lcm (n * a1) (n * a2) = n * Nat.lcm a1 a2 := by
  have h1 : Nat.lcm (n * a1) (n * a2) ∣ n * Nat.lcm a1 a2 :=
    Nat.lcm_dvd (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_left a1 a2))
      (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_right a1 a2))
  have h2 : n * Nat.lcm a1 a2 ∣ Nat.lcm (n * a1) (n * a2) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have hndvd : n ∣ Nat.lcm (n * a1) (n * a2) :=
        dvd_trans (dvd_mul_right n a1) (Nat.dvd_lcm_left _ _)
      obtain ⟨k, hk⟩ := hndvd
      have hk1 : a1 ∣ k := by
        have : n * a1 ∣ n * k := by rw [← hk]; exact Nat.dvd_lcm_left _ _
        exact (Nat.mul_dvd_mul_iff_left hn).mp this
      have hk2 : a2 ∣ k := by
        have : n * a2 ∣ n * k := by rw [← hk]; exact Nat.dvd_lcm_right _ _
        exact (Nat.mul_dvd_mul_iff_left hn).mp this
      rw [hk]
      exact Nat.mul_dvd_mul_left n (Nat.lcm_dvd hk1 hk2)
  exact Nat.dvd_antisymm h1 h2

private theorem vdq_pf_lcm_pair {n a1 a2 : ℕ} (hn : n ≠ 0) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) :
    (Nat.lcm (n * a1) (n * a2)).primeFactors
      = n.primeFactors ∪ (a1.primeFactors ∪ a2.primeFactors) := by
  rw [vdq_lcm_mul, Nat.primeFactors_mul hn (Nat.lcm_ne_zero h1 h2), sel_pf_lcm h1 h2]

/- The fibre sum over the `α ∣ k` with `f = n * α`: with `n` coprime to `q` and `α ∣ k ∣ q`,
`h (n * α) = h n * h α`, so the `μ α / h α` sum is the local factor of `vdq_mu_inv_h`. -/
private theorem vdq_fibre {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n k : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (hnq : Nat.Coprime n q)
    (hnP : n ∣ envelopingPrimeProduct w z) (hn0 : n ≠ 0) (hk : k ∣ q) (hk0 : k ≠ 0) :
    (∑ a ∈ k.divisors, (ArithmeticFunction.moebius a : ℝ) * (1 / envelopingH w (n * a)))
      = (1 / envelopingH w n) * ∏ p ∈ k.primeFactors, (1 - 1 / envelopingH w p) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hkP : k ∣ envelopingPrimeProduct w z := hk.trans hq
  have hsk : Squarefree k := (enveloping_divisor_support (J := 5) hw hkP).1
  have hnmem : n ∈ (envelopingPrimeProduct w z).divisors := Nat.mem_divisors.mpr ⟨hnP, hP0⟩
  have hnne : envelopingH w n ≠ 0 := sel_h_ne w hw z hnmem
  have hpt : ∀ a ∈ k.divisors,
      (ArithmeticFunction.moebius a : ℝ) * (1 / envelopingH w (n * a))
        = (1 / envelopingH w n) *
            ((ArithmeticFunction.moebius a : ℝ) * (1 / envelopingH w a)) := by
    intro a ha
    have haP : a ∣ envelopingPrimeProduct w z := (Nat.dvd_of_mem_divisors ha).trans hkP
    have ha0 : a ≠ 0 := fun h => hP0 (by simpa [h] using haP)
    have hamem : a ∈ (envelopingPrimeProduct w z).divisors := Nat.mem_divisors.mpr ⟨haP, hP0⟩
    have hane : envelopingH w a ≠ 0 := sel_h_ne w hw z hamem
    have hcop : Nat.Coprime n a :=
      hnq.coprime_dvd_right ((Nat.dvd_of_mem_divisors ha).trans hk)
    have hna : n * a ∣ envelopingPrimeProduct w z := hcop.mul_dvd_of_dvd_of_dvd hnP haP
    have hsq : Squarefree (n * a) := (enveloping_divisor_support (J := 5) hw hna).1
    rw [vdq_h_mul hcop hn0 ha0 hsq]
    field_simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, vdq_mu_inv_h hsk]

/- Surjectivity core of the diagonal evaluation: under the collapse condition, every prime of `n`
survives into `f`, because it is not in `q` and does divide `lcm (n a1) (n a2)`. -/
private theorem vdq_pf_n_subset {q n a1 a2 f : ℕ} (hnq : Nat.Coprime n q) (hn0 : n ≠ 0)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (hpf : (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors) :
    n.primeFactors ⊆ f.primeFactors := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_notq : p ∉ q.primeFactors := fun hq' =>
    (Nat.not_coprime_of_dvd_of_dvd hpp.one_lt (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq')) hnq
  have hn_lcm : n ∣ Nat.lcm (n * a1) (n * a2) :=
    dvd_trans (dvd_mul_right n a1) (Nat.dvd_lcm_left _ _)
  have hlcm0 : Nat.lcm (n * a1) (n * a2) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.mul_ne_zero hn0 ha1) (Nat.mul_ne_zero hn0 ha2)
  have hp_lcm : p ∈ (Nat.lcm (n * a1) (n * a2)).primeFactors :=
    Nat.primeFactors_mono hn_lcm hlcm0 hp
  have : p ∈ f.primeFactors ∪ q.primeFactors := by rw [← hpf]; exact hp_lcm
  exact (Finset.mem_union.mp this).resolve_right hp_notq

/- A squarefree divisor whose prime set contains another's is a multiple of it. -/
private theorem vdq_dvd_of_pf_subset {n f : ℕ} (hsn : Squarefree n) (hsf : Squarefree f)
    (h : n.primeFactors ⊆ f.primeFactors) : n ∣ f := by
  rw [← Nat.prod_primeFactors_of_squarefree hsn, ← Nat.prod_primeFactors_of_squarefree hsf]
  exact Finset.prod_dvd_prod_of_subset _ _ _ h

/- Cancelling a union with a set disjoint from the ambient set: the `q`-part of the collapse
condition is decided entirely inside `pf q`. -/
private theorem vdq_union_cancel {S Q A B : Finset ℕ} (hS : Disjoint S Q) (hA : A ⊆ Q) (hB : B ⊆ Q) :
    (S ∪ A = S ∪ B ↔ A = B) := by
  constructor
  · intro h
    ext p
    constructor
    · intro hp
      have : p ∈ S ∪ B := by rw [← h]; exact Finset.mem_union_right S hp
      rcases Finset.mem_union.mp this with h' | h'
      · exact absurd (hA hp) (Finset.disjoint_left.mp hS h')
      · exact h'
    · intro hp
      have : p ∈ S ∪ A := by rw [h]; exact Finset.mem_union_right S hp
      rcases Finset.mem_union.mp this with h' | h'
      · exact absurd (hB hp) (Finset.disjoint_left.mp hS h')
      · exact h'
  · intro h
    rw [h]

/- The collapse condition for `f = n * a` on the diagonal is exactly `Nat.lcm a1 a2 = q`: the
`n`-part cancels because it is disjoint from `pf q`, and the `a`-part is absorbed by `pf q`. -/
private theorem vdq_cond_iff {q n a1 a2 a : ℕ} (hnq : Nat.Coprime n q) (hn0 : n ≠ 0)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha : a ≠ 0) (hq0 : q ≠ 0)
    (ha1q : a1 ∣ q) (ha2q : a2 ∣ q) (haq : a ∣ q) (hsq : Squarefree q) :
    ((Nat.lcm (n * a1) (n * a2)).primeFactors = (n * a).primeFactors ∪ q.primeFactors)
      ↔ (Nat.lcm a1 a2 = q) := by
  have hql : Squarefree (Nat.lcm a1 a2) :=
    hsq.squarefree_of_dvd (Nat.lcm_dvd ha1q ha2q)
  have hdisj : Disjoint n.primeFactors q.primeFactors :=
    Finset.disjoint_left.mpr (fun p hpn hpq =>
      (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hpn).one_lt
        (Nat.dvd_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpq)) hnq)
  have hA : a1.primeFactors ∪ a2.primeFactors ⊆ q.primeFactors :=
    Finset.union_subset (Nat.primeFactors_mono ha1q hq0) (Nat.primeFactors_mono ha2q hq0)
  have h1 : (n.primeFactors ∪ a.primeFactors) ∪ q.primeFactors
      = n.primeFactors ∪ q.primeFactors := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr (Nat.primeFactors_mono haq hq0)]
  rw [vdq_pf_lcm_pair hn0 ha1 ha2, Nat.primeFactors_mul hn0 ha, h1,
    vdq_union_cancel (S := n.primeFactors) (Q := q.primeFactors) hdisj hA (Finset.Subset.refl _),
    ← sel_pf_lcm ha1 ha2]
  constructor
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hql, ← Nat.prod_primeFactors_of_squarefree hsq, h]
  · intro h
    rw [h]

/- The sign bookkeeping: the primes of `q` missing from `n * a` are exactly those missing from `a`,
because the primes of `n` are disjoint from `pf q`. -/
private theorem vdq_sdiff_pf {q n a : ℕ} (hnq : Nat.Coprime n q) (hn0 : n ≠ 0) (ha : a ≠ 0) :
    q.primeFactors \ (n * a).primeFactors = q.primeFactors \ a.primeFactors := by
  have hdisj : Disjoint n.primeFactors q.primeFactors :=
    Finset.disjoint_left.mpr (fun p hpn hpq =>
      (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hpn).one_lt
        (Nat.dvd_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpq)) hnq)
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union, Nat.primeFactors_mul hn0 ha]
  constructor
  · rintro ⟨hpq, hpn⟩
    exact ⟨hpq, fun hpa => hpn (Or.inr hpa)⟩
  · rintro ⟨hpq, hpa⟩
    refine ⟨hpq, ?_⟩
    rintro (h | h)
    · exact absurd hpq (Finset.disjoint_left.mp hdisj h)
    · exact hpa h

/- The Möbius sign of a squarefree `a` as a power of `-1` at the number of its primes. -/
private theorem vdq_mu_pf {a : ℕ} (ha : Squarefree a) :
    (ArithmeticFunction.moebius a : ℝ) = (-1) ^ a.primeFactors.card := by
  have h1 : ArithmeticFunction.moebius a
      = ∏ p ∈ a.primeFactors, ArithmeticFunction.moebius p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ha]
    exact ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors a a.primeFactors
      (Subset.refl _)
  have h2 : (∏ p ∈ a.primeFactors, ArithmeticFunction.moebius p) = (-1) ^ a.primeFactors.card := by
    rw [Finset.prod_congr rfl (fun p hp =>
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)), Finset.prod_const]
  rw [h1, h2]
  push_cast
  rfl

/- The weight of `f = n * a` in the diagonal sum: `h (n*a) = h n · h a`, the sign loses exactly
the primes of `a`, and `μ a` supplies `(-1)^{|pf a|}`. -/
private theorem vdq_val {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n a : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (hnq : Nat.Coprime n q)
    (hnP : n ∣ envelopingPrimeProduct w z) (hn0 : n ≠ 0) (haq : a ∣ q) (ha0 : a ≠ 0) :
    (1 / envelopingH w (n * a)) * (-1 : ℝ) ^ (q.primeFactors \ (n * a).primeFactors).card
      = (1 / envelopingH w n) *
          ((ArithmeticFunction.moebius a : ℝ) * (1 / envelopingH w a)) *
          (-1 : ℝ) ^ q.primeFactors.card := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
  have haP : a ∣ envelopingPrimeProduct w z := haq.trans hq
  have hsa : Squarefree a := (enveloping_divisor_support (J := 5) hw haP).1
  have hcop : Nat.Coprime n a := hnq.coprime_dvd_right haq
  have hna : n * a ∣ envelopingPrimeProduct w z := hcop.mul_dvd_of_dvd_of_dvd hnP haP
  have hsq : Squarefree (n * a) := (enveloping_divisor_support (J := 5) hw hna).1
  have hsub : a.primeFactors ⊆ q.primeFactors := Nat.primeFactors_mono haq hq0
  have hcard : (q.primeFactors \ a.primeFactors).card
      = q.primeFactors.card - a.primeFactors.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hm : a.primeFactors.card ≤ q.primeFactors.card := Finset.card_le_card hsub
  have hpow : (-1 : ℝ) ^ (q.primeFactors.card - a.primeFactors.card)
      = (-1 : ℝ) ^ q.primeFactors.card * (-1 : ℝ) ^ a.primeFactors.card := by
    have h2 : (-1 : ℝ) ^ (q.primeFactors.card - a.primeFactors.card)
        * (-1 : ℝ) ^ a.primeFactors.card = (-1 : ℝ) ^ q.primeFactors.card := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have h3 : (-1 : ℝ) ^ a.primeFactors.card * (-1 : ℝ) ^ a.primeFactors.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ (q.primeFactors.card - a.primeFactors.card)
        = (-1 : ℝ) ^ (q.primeFactors.card - a.primeFactors.card)
            * ((-1 : ℝ) ^ a.primeFactors.card * (-1 : ℝ) ^ a.primeFactors.card) := by
          rw [h3, mul_one]
      _ = ((-1 : ℝ) ^ (q.primeFactors.card - a.primeFactors.card)
            * (-1 : ℝ) ^ a.primeFactors.card) * (-1 : ℝ) ^ a.primeFactors.card := by ring
      _ = (-1 : ℝ) ^ q.primeFactors.card * (-1 : ℝ) ^ a.primeFactors.card := by rw [h2]
  have hnne : envelopingH w n ≠ 0 :=
    sel_h_ne w hw z (Nat.mem_divisors.mpr ⟨hnP, hP0⟩)
  have hane : envelopingH w a ≠ 0 :=
    sel_h_ne w hw z (Nat.mem_divisors.mpr ⟨haP, hP0⟩)
  rw [vdq_h_mul hcop hn0 ha0 hsq, vdq_sdiff_pf hnq hn0 ha0, hcard, vdq_mu_pf hsa, hpow]
  field_simp
  try ring

/-- Splitting a sum over the divisors of `P` along the decomposition `m = n * gcd m q`: the `n`
part runs over the divisors of `P` coprime to `q`, the `a` part over the divisors of `q`. -/
private theorem vdq_split_sum {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (F : ℕ → ℝ) :
    (∑ m ∈ (envelopingPrimeProduct w z).divisors, F m)
      = ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          ∑ a ∈ q.divisors, F (n * a) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => F (p.1 * p.2))]
  have himage : ((envelopingPrimeProduct w z).divisors.filter
      (fun n => Nat.Coprime n q) ×ˢ q.divisors).image (fun p : ℕ × ℕ => p.1 * p.2)
      = (envelopingPrimeProduct w z).divisors := by
    ext m
    constructor
    · intro hm
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp hm
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hnD : p.1 ∣ envelopingPrimeProduct w z :=
        Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp1).1
      have hnc : Nat.Coprime p.1 q := (Finset.mem_filter.mp hp1).2
      have haq : p.2 ∣ q := Nat.dvd_of_mem_divisors hp2
      have hcop : Nat.Coprime p.1 p.2 := hnc.coprime_dvd_right haq
      rw [← hp']
      exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd hnD (haq.trans hq), hP0⟩
    · intro hm
      have hmP : m ∣ envelopingPrimeProduct w z := Nat.dvd_of_mem_divisors hm
      have hsq : Squarefree m := (enveloping_divisor_support (J := 5) hw hmP).1
      refine Finset.mem_image.mpr ⟨(m / Nat.gcd m q, Nat.gcd m q), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Nat.mem_divisors.mpr
            ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m q)).trans hmP, hP0⟩
        · exact Nat.coprime_div_gcd_of_squarefree hsq hq0
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m q, hq0⟩
      · exact Nat.div_mul_cancel (Nat.gcd_dvd_left m q)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ↑((envelopingPrimeProduct w z).divisors.filter
        (fun n => Nat.Coprime n q) ×ˢ q.divisors) := by
    intro p hp p' hp' heq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1', hp2'⟩ := Finset.mem_product.mp hp'
    have hnc : Nat.Coprime p.1 q := (Finset.mem_filter.mp hp1).2
    have hnc' : Nat.Coprime p'.1 q := (Finset.mem_filter.mp hp1').2
    have haq : p.2 ∣ q := Nat.dvd_of_mem_divisors hp2
    have haq' : p'.2 ∣ q := Nat.dvd_of_mem_divisors hp2'
    have h2 : p.2 = p'.2 := by
      have h1 := (vdq_gcd_mul hnc haq hq0).1
      have h2' := (vdq_gcd_mul hnc' haq' hq0).1
      rw [← h1, ← h2']
      exact congrArg (fun t => Nat.gcd t q) heq
    have ha0 : p'.2 ≠ 0 := fun h => hq0 (by simpa [h] using haq')
    have h1 : p.1 = p'.1 := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha0) ?_
      calc p.1 * p'.2 = p.1 * p.2 := by rw [h2]
        _ = p'.1 * p'.2 := heq
    exact Prod.ext h1 h2
  have key := Finset.sum_image (f := F) (g := fun p : ℕ × ℕ => p.1 * p.2) hinj
  rw [← key, himage]


/-- The collapse condition forces the two `m`'s to share their outside part and their `q`-parts to
cover `q`: it implies `n1 = n2` and `Nat.lcm a1 a2 = q`. -/
private theorem vdq_cond_imp {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n1 n2 a1 a2 f : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z)
    (hn1q : Nat.Coprime n1 q) (hn2q : Nat.Coprime n2 q)
    (hn1P : n1 ∣ envelopingPrimeProduct w z) (hn2P : n2 ∣ envelopingPrimeProduct w z)
    (ha1q : a1 ∣ q) (ha2q : a2 ∣ q) (ha10 : a1 ≠ 0) (ha20 : a2 ≠ 0)
    (hsf : Squarefree f) (hfm1 : f ∣ n1 * a1) (hfm2 : f ∣ n2 * a2)
    (hpf : (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors = f.primeFactors ∪ q.primeFactors) :
    n1 = n2 ∧ Nat.lcm a1 a2 = q := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
  have hsq : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hn10 : n1 ≠ 0 := fun h => hP0 (by simpa [h] using hn1P)
  have hn20 : n2 ≠ 0 := fun h => hP0 (by simpa [h] using hn2P)
  have hsn1 : Squarefree n1 := (enveloping_divisor_support (J := 5) hw hn1P).1
  have hsn2 : Squarefree n2 := (enveloping_divisor_support (J := 5) hw hn2P).1
  have hm10 : n1 * a1 ≠ 0 := Nat.mul_ne_zero hn10 ha10
  have hm20 : n2 * a2 ≠ 0 := Nat.mul_ne_zero hn20 ha20
  have hqsub : q.primeFactors ⊆ (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors := by
    rw [hpf]
    exact Finset.subset_union_right
  have hlcm_pf : (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors
      = (n1.primeFactors ∪ a1.primeFactors) ∪ (n2.primeFactors ∪ a2.primeFactors) := by
    rw [sel_pf_lcm hm10 hm20, Nat.primeFactors_mul hn10 ha10, Nat.primeFactors_mul hn20 ha20]
  have ha_sub : a1.primeFactors ∪ a2.primeFactors ⊆ q.primeFactors :=
    Finset.union_subset (Nat.primeFactors_mono ha1q hq0) (Nat.primeFactors_mono ha2q hq0)
  have hq_eq : a1.primeFactors ∪ a2.primeFactors = q.primeFactors := by
    refine Finset.Subset.antisymm ha_sub ?_
    intro p hp
    have hpl : p ∈ (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors := hqsub hp
    rw [hlcm_pf] at hpl
    rcases Finset.mem_union.mp hpl with h | h
    · rcases Finset.mem_union.mp h with h1 | h1
      · exact absurd (Nat.dvd_of_mem_primeFactors h1) (fun hd =>
          (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors h1).one_lt hd
            (Nat.dvd_of_mem_primeFactors hp)) hn1q)
      · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_union.mp h with h2 | h2
      · exact absurd (Nat.dvd_of_mem_primeFactors h2) (fun hd =>
          (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors h2).one_lt hd
            (Nat.dvd_of_mem_primeFactors hp)) hn2q)
      · exact Finset.mem_union_right _ h2
  have hlcm : Nat.lcm a1 a2 = q := by
    have hsql : Squarefree (Nat.lcm a1 a2) := hsq.squarefree_of_dvd (Nat.lcm_dvd ha1q ha2q)
    rw [← Nat.prod_primeFactors_of_squarefree hsql,
      ← Nat.prod_primeFactors_of_squarefree hsq, sel_pf_lcm ha10 ha20, hq_eq]
  refine ⟨?_, hlcm⟩
  have hpf' : (Nat.lcm (n2 * a2) (n1 * a1)).primeFactors = f.primeFactors ∪ q.primeFactors := by
    rw [Nat.lcm_comm]
    exact hpf
  have hnpf : n1.primeFactors = n2.primeFactors := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro p hp
      have hp1 : p ∈ f.primeFactors := by
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∉ q.primeFactors := fun hq' =>
          (Nat.not_coprime_of_dvd_of_dvd hpp.one_lt (Nat.dvd_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hq')) hn1q
        have hlcm0 : Nat.lcm (n1 * a1) (n2 * a2) ≠ 0 :=
          Nat.lcm_ne_zero hm10 hm20
        have hp2 : p ∈ (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors :=
          Nat.primeFactors_mono (dvd_trans (dvd_mul_right n1 a1) (Nat.dvd_lcm_left _ _)) hlcm0 hp
        rw [hpf] at hp2
        exact (Finset.mem_union.mp hp2).resolve_right hpq
      have hmem : p ∈ n2.primeFactors ∪ a2.primeFactors := by
        rw [← Nat.primeFactors_mul hn20 ha20]
        exact Nat.primeFactors_mono hfm2 (Nat.mul_ne_zero hn20 ha20) hp1
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd ((Nat.dvd_of_mem_primeFactors h).trans ha2q) (fun hd =>
          (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
            (Nat.dvd_of_mem_primeFactors hp) hd) hn1q)
    · intro p hp
      have hp1 : p ∈ f.primeFactors := by
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∉ q.primeFactors := fun hq' =>
          (Nat.not_coprime_of_dvd_of_dvd hpp.one_lt (Nat.dvd_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hq')) hn2q
        have hlcm0 : Nat.lcm (n2 * a2) (n1 * a1) ≠ 0 :=
          Nat.lcm_ne_zero hm20 hm10
        have hp2 : p ∈ (Nat.lcm (n2 * a2) (n1 * a1)).primeFactors :=
          Nat.primeFactors_mono (dvd_trans (dvd_mul_right n2 a2) (Nat.dvd_lcm_left _ _)) hlcm0 hp
        rw [hpf'] at hp2
        exact (Finset.mem_union.mp hp2).resolve_right hpq
      have hmem : p ∈ n1.primeFactors ∪ a1.primeFactors := by
        rw [← Nat.primeFactors_mul hn10 ha10]
        exact Nat.primeFactors_mono hfm1 (Nat.mul_ne_zero hn10 ha10) hp1
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd ((Nat.dvd_of_mem_primeFactors h).trans ha1q) (fun hd =>
          (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
            (Nat.dvd_of_mem_primeFactors hp) hd) hn2q)
  rw [← Nat.prod_primeFactors_of_squarefree hsn1,
    ← Nat.prod_primeFactors_of_squarefree hsn2, hnpf]


/-- The diagonal evaluation: for `n` coprime to `q` and `a1`, `a2` divisors of `q` with
`Nat.lcm a1 a2 = q`, the `f`-sum over the twist of `vdq_collapse` collapses to the divisor sum over
`Nat.gcd a1 a2`, which is the local factor of `vdq_mu_inv_h`. -/
private theorem vdq_diag_sum {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n a1 a2 : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (hnq : Nat.Coprime n q)
    (hnP : n ∣ envelopingPrimeProduct w z)
    (ha1q : a1 ∣ q) (ha2q : a2 ∣ q) (ha10 : a1 ≠ 0) (ha20 : a2 ≠ 0)
    (hlcm : Nat.lcm a1 a2 = q) :
    (∑ f ∈ (envelopingPrimeProduct w z).divisors,
        (1 / envelopingH w f) *
          (if f ∣ n * a1 ∧ f ∣ n * a2 then
            (if (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors then
              (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
          else 0))
      = (-1 : ℝ) ^ q.primeFactors.card * (1 / envelopingH w n) *
          ∏ p ∈ (Nat.gcd a1 a2).primeFactors, (1 - 1 / envelopingH w p) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
  have hn0 : n ≠ 0 := fun h => hP0 (by simpa [h] using hnP)
  have hsq : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hsn : Squarefree n := (enveloping_divisor_support (J := 5) hw hnP).1
  set k := Nat.gcd a1 a2 with hk
  have hkq : k ∣ q := (Nat.gcd_dvd_left a1 a2).trans ha1q
  have hk0 : k ≠ 0 := fun h => hq0 (by simpa [h] using hkq)
  have hsk : Squarefree k := hsq.squarefree_of_dvd hkq
  -- step 1: only `f` with `n ∣ f` and `f ∣ n * a_i` contribute
  have hstep1 :
      (∑ f ∈ (envelopingPrimeProduct w z).divisors,
          (1 / envelopingH w f) *
            (if f ∣ n * a1 ∧ f ∣ n * a2 then
              (if (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors then
                (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
            else 0))
        = ∑ f ∈ (envelopingPrimeProduct w z).divisors.filter
            (fun f => n ∣ f ∧ f ∣ n * a1 ∧ f ∣ n * a2),
          (1 / envelopingH w f) *
            (if f ∣ n * a1 ∧ f ∣ n * a2 then
              (if (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors then
                (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
            else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro f hfD hfnot
    have hnot : ¬ (n ∣ f ∧ f ∣ n * a1 ∧ f ∣ n * a2) := fun h =>
      hfnot (Finset.mem_filter.mpr ⟨hfD, h⟩)
    by_cases hfm : f ∣ n * a1 ∧ f ∣ n * a2
    · rw [if_pos hfm]
      have hpf' : ¬ ((Nat.lcm (n * a1) (n * a2)).primeFactors
          = f.primeFactors ∪ q.primeFactors) := by
        intro hpf
        have hsf : Squarefree f :=
          (enveloping_divisor_support (J := 5) hw (Nat.dvd_of_mem_divisors hfD)).1
        exact hnot ⟨vdq_dvd_of_pf_subset hsn hsf (vdq_pf_n_subset hnq hn0 ha10 ha20 hpf), hfm⟩
      rw [if_neg hpf', mul_zero]
    · rw [if_neg hfm, mul_zero]
  -- step 2: that filtered set is the image of the divisors of `k` under `n * ·`
  have hset : (envelopingPrimeProduct w z).divisors.filter
      (fun f => n ∣ f ∧ f ∣ n * a1 ∧ f ∣ n * a2)
      = k.divisors.image (fun α => n * α) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfD, hnd, hf1, hf2⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_image.mpr ⟨f / n, ?_, ?_⟩
      · refine Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ?_ ?_, hk0⟩
        · have h : n * (f / n) ∣ n * a1 := by rw [Nat.mul_div_cancel' hnd]; exact hf1
          exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn0)).mp h
        · have h : n * (f / n) ∣ n * a2 := by rw [Nat.mul_div_cancel' hnd]; exact hf2
          exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn0)).mp h
      · exact Nat.mul_div_cancel' hnd
    · intro hf
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
      have hαk : α ∣ k := Nat.dvd_of_mem_divisors hα
      have hαq : α ∣ q := hαk.trans hkq
      have hα1 : α ∣ a1 := hαk.trans (Nat.gcd_dvd_left a1 a2)
      have hα2 : α ∣ a2 := hαk.trans (Nat.gcd_dvd_right a1 a2)
      have hα0 : α ≠ 0 := fun h => hk0 (by simpa [h] using hαk)
      have hαP : α ∣ envelopingPrimeProduct w z := hαq.trans hq
      have hcop : Nat.Coprime n α := hnq.coprime_dvd_right hαq
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd hnP hαP, hP0⟩,
          dvd_mul_right n α, Nat.mul_dvd_mul_left n hα1, Nat.mul_dvd_mul_left n hα2⟩
  rw [hstep1, hset]
  -- step 3: termwise evaluation over the divisors of `k`
  have hterm : ∀ α ∈ k.divisors,
      (1 / envelopingH w (n * α)) *
        (if n * α ∣ n * a1 ∧ n * α ∣ n * a2 then
          (if (Nat.lcm (n * a1) (n * a2)).primeFactors
              = (n * α).primeFactors ∪ q.primeFactors then
            (-1 : ℝ) ^ ((q.primeFactors \ (n * α).primeFactors).card) else 0)
        else 0)
      = (1 / envelopingH w n) *
          ((ArithmeticFunction.moebius α : ℝ) * (1 / envelopingH w α)) *
          (-1 : ℝ) ^ q.primeFactors.card := by
    intro α hα
    have hαk : α ∣ k := Nat.dvd_of_mem_divisors hα
    have hαq : α ∣ q := hαk.trans hkq
    have hα1 : α ∣ a1 := hαk.trans (Nat.gcd_dvd_left a1 a2)
    have hα2 : α ∣ a2 := hαk.trans (Nat.gcd_dvd_right a1 a2)
    have hα0 : α ≠ 0 := fun h => hk0 (by simpa [h] using hαk)
    have hcond : (Nat.lcm (n * a1) (n * a2)).primeFactors
        = (n * α).primeFactors ∪ q.primeFactors :=
      (vdq_cond_iff hnq hn0 ha10 ha20 hα0 hq0 ha1q ha2q hαq hsq).mpr hlcm
    rw [if_pos ⟨Nat.mul_dvd_mul_left n hα1, Nat.mul_dvd_mul_left n hα2⟩, if_pos hcond]
    exact vdq_val hw hq hnq hnP hn0 hαq hα0
  have hinjk : Set.InjOn (fun α => n * α) ↑k.divisors := by
    intro a _ b _ h
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn0) h
  have step : (∑ f ∈ k.divisors.image (fun α => n * α),
      (1 / envelopingH w f) *
        (if f ∣ n * a1 ∧ f ∣ n * a2 then
          (if (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors then
            (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
        else 0))
      = ∑ α ∈ k.divisors,
          (1 / envelopingH w (n * α)) *
            (if n * α ∣ n * a1 ∧ n * α ∣ n * a2 then
              (if (Nat.lcm (n * a1) (n * a2)).primeFactors
                  = (n * α).primeFactors ∪ q.primeFactors then
                (-1 : ℝ) ^ ((q.primeFactors \ (n * α).primeFactors).card) else 0)
            else 0) :=
    Finset.sum_image hinjk
  rw [step, Finset.sum_congr rfl hterm]
  have hfac : (∑ α ∈ k.divisors,
        (1 / envelopingH w n) * ((ArithmeticFunction.moebius α : ℝ) * (1 / envelopingH w α))
          * (-1 : ℝ) ^ q.primeFactors.card)
      = (1 / envelopingH w n) * (-1 : ℝ) ^ q.primeFactors.card *
          ∑ α ∈ k.divisors, ((ArithmeticFunction.moebius α : ℝ) * (1 / envelopingH w α)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α _ => by ring)
  rw [hfac, vdq_mu_inv_h hsk]
  ring


/-- The `f`-sum for a general pair `(n1 * a1, n2 * a2)`: it vanishes unless the two outside parts
agree and the two `q`-parts cover `q`, and otherwise it is the diagonal local factor. -/
private theorem vdq_fval {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n1 n2 a1 a2 : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z)
    (hn1q : Nat.Coprime n1 q) (hn2q : Nat.Coprime n2 q)
    (hn1P : n1 ∣ envelopingPrimeProduct w z) (hn2P : n2 ∣ envelopingPrimeProduct w z)
    (ha1q : a1 ∣ q) (ha2q : a2 ∣ q) (ha10 : a1 ≠ 0) (ha20 : a2 ≠ 0) :
    (∑ f ∈ (envelopingPrimeProduct w z).divisors,
        (1 / envelopingH w f) *
          (if f ∣ n1 * a1 ∧ f ∣ n2 * a2 then
            (if (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors = f.primeFactors ∪ q.primeFactors
              then (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
          else 0))
      = if n1 = n2 ∧ Nat.lcm a1 a2 = q then
          (-1 : ℝ) ^ q.primeFactors.card * (1 / envelopingH w n1) *
            ∏ p ∈ (Nat.gcd a1 a2).primeFactors, (1 - 1 / envelopingH w p)
        else 0 := by
  by_cases hcase : n1 = n2 ∧ Nat.lcm a1 a2 = q
  · obtain ⟨rfl, hlcm⟩ := hcase
    rw [if_pos ⟨rfl, hlcm⟩]
    exact vdq_diag_sum hw hq hn1q hn1P ha1q ha2q ha10 ha20 hlcm
  · rw [if_neg hcase]
    refine Finset.sum_eq_zero (fun f hf => ?_)
    by_cases hfm : f ∣ n1 * a1 ∧ f ∣ n2 * a2
    · rw [if_pos hfm]
      have hpf' : ¬ ((Nat.lcm (n1 * a1) (n2 * a2)).primeFactors
          = f.primeFactors ∪ q.primeFactors) := by
        intro hpf
        have hsf : Squarefree f :=
          (enveloping_divisor_support (J := 5) hw (Nat.dvd_of_mem_divisors hf)).1
        exact hcase (vdq_cond_imp hw hq hn1q hn2q hn1P hn2P ha1q ha2q ha10 ha20 hsf
          hfm.1 hfm.2 hpf)
      rw [if_neg hpf', mul_zero]
    · rw [if_neg hfm, mul_zero]


/-- Splitting a double sum over the divisors of `P` in both variables. -/
private theorem vdq_split_sum2 {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (F : ℕ → ℕ → ℝ) :
    (∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors, F m1 m2)
      = ∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          ∑ a1 ∈ q.divisors,
            ∑ n2 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
              ∑ a2 ∈ q.divisors, F (n1 * a1) (n2 * a2) := by
  rw [vdq_split_sum hw hq (fun m1 =>
    ∑ m2 ∈ (envelopingPrimeProduct w z).divisors, F m1 m2)]
  refine Finset.sum_congr rfl (fun n1 _ => Finset.sum_congr rfl (fun a1 _ => ?_))
  exact vdq_split_sum hw hq (fun m2 => F (n1 * a1) m2)


/-- The weight of a diagonal pair: once the `f` sum is evaluated, the multiplicative weight splits
and the reciprocal `h n` cancels against the two `h` factors. -/
private theorem vdq_pair_term {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q n a1 a2 : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) (hnq : Nat.Coprime n q)
    (hnP : n ∣ envelopingPrimeProduct w z)
    (ha1q : a1 ∣ q) (ha2q : a2 ∣ q) (ha10 : a1 ≠ 0) (ha20 : a2 ≠ 0) :
    envelopingH w (n * a1) * envelopingH w (n * a2) *
      (∑ f ∈ (envelopingPrimeProduct w z).divisors,
        (1 / envelopingH w f) *
          (if f ∣ n * a1 ∧ f ∣ n * a2 then
            (if (Nat.lcm (n * a1) (n * a2)).primeFactors = f.primeFactors ∪ q.primeFactors
              then (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
          else 0))
      = (-1 : ℝ) ^ q.primeFactors.card *
          (envelopingH w n *
            (if Nat.lcm a1 a2 = q then
              envelopingH w a1 * envelopingH w a2 *
                ∏ p ∈ (Nat.gcd a1 a2).primeFactors, (1 - 1 / envelopingH w p)
            else 0)) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hn0 : n ≠ 0 := fun h => hP0 (by simpa [h] using hnP)
  rw [vdq_fval hw hq hnq hnq hnP hnP ha1q ha2q ha10 ha20]
  by_cases hl : Nat.lcm a1 a2 = q
  · rw [if_pos ⟨rfl, hl⟩, if_pos hl]
    have hcop1 : Nat.Coprime n a1 := hnq.coprime_dvd_right ha1q
    have hcop2 : Nat.Coprime n a2 := hnq.coprime_dvd_right ha2q
    have hPna1 : n * a1 ∣ envelopingPrimeProduct w z :=
      hcop1.mul_dvd_of_dvd_of_dvd hnP (ha1q.trans hq)
    have hPna2 : n * a2 ∣ envelopingPrimeProduct w z :=
      hcop2.mul_dvd_of_dvd_of_dvd hnP (ha2q.trans hq)
    have hsq1 : Squarefree (n * a1) := (enveloping_divisor_support (J := 5) hw hPna1).1
    have hsq2 : Squarefree (n * a2) := (enveloping_divisor_support (J := 5) hw hPna2).1
    have h1 : envelopingH w (n * a1) = envelopingH w n * envelopingH w a1 :=
      vdq_h_mul hcop1 hn0 ha10 hsq1
    have h2 : envelopingH w (n * a2) = envelopingH w n * envelopingH w a2 :=
      vdq_h_mul hcop2 hn0 ha20 hsq2
    have hnne : envelopingH w n ≠ 0 :=
      sel_h_ne w hw z (Nat.mem_divisors.mpr ⟨hnP, hP0⟩)
    rw [h1, h2]
    field_simp
  · rw [if_neg (fun h => hl h.2), if_neg hl]
    ring


/-- The pair reduction: exchanging the `f` sum with the two `m` sums, splitting `m = n * gcd m q` in
both variables, and evaluating the `f` sum on the diagonal produces the diagonal form of the leaf. -/
private theorem vdq_pairs {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    (∑ f ∈ (envelopingPrimeProduct w z).divisors, (1 / envelopingH w f) *
        ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              (if f ∣ m1 ∧ f ∣ m2 then
                (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                  (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
              else 0)
          else 0))
      = (-1 : ℝ) ^ q.primeFactors.card *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
          ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
            (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
              envelopingH w a * envelopingH w b *
                ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
            else 0) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hA : (∑ f ∈ (envelopingPrimeProduct w z).divisors, (1 / envelopingH w f) *
        ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              (if f ∣ m1 ∧ f ∣ m2 then
                (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                  (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
              else 0)
          else 0))
      = ∑ f ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              ((1 / envelopingH w f) *
                (if f ∣ m1 ∧ f ∣ m2 then
                  (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                    (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                else 0))
          else 0) := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    by_cases hc : ((m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z)
    · simp only [if_pos hc] <;> ring
    · simp only [if_neg hc, mul_zero]
  have hB : (∑ f ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              ((1 / envelopingH w f) *
                (if f ∣ m1 ∧ f ∣ m2 then
                  (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                    (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                else 0))
          else 0))
      = ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ f ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              ((1 / envelopingH w f) *
                (if f ∣ m1 ∧ f ∣ m2 then
                  (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                    (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                else 0))
          else 0) :=
    (Finset.sum_comm).trans (Finset.sum_congr rfl (fun m1 _ => Finset.sum_comm))
  have hC : (∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ f ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              ((1 / envelopingH w f) *
                (if f ∣ m1 ∧ f ∣ m2 then
                  (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                    (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                else 0))
          else 0))
      = ∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                (1 / envelopingH w f) *
                  (if f ∣ m1 ∧ f ∣ m2 then
                    (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                      (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                  else 0))
          else 0) := by
    refine Finset.sum_congr rfl (fun m1 _ => Finset.sum_congr rfl (fun m2 _ => ?_))
    by_cases hc : ((m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z)
    · simp only [if_pos hc, Finset.mul_sum] <;>
        refine Finset.sum_congr rfl (fun f _ => by ring)
    · simp only [if_neg hc, Finset.sum_const_zero]
  have hD : (∑ m1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ m2 ∈ (envelopingPrimeProduct w z).divisors,
          (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
            envelopingH w m1 * envelopingH w m2 *
              (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                (1 / envelopingH w f) *
                  (if f ∣ m1 ∧ f ∣ m2 then
                    (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                      (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                  else 0))
          else 0))
      = ∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          ∑ a1 ∈ q.divisors,
            ∑ n2 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
              ∑ a2 ∈ q.divisors,
                (if ((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n2 * a2 : ℕ) : ℝ) ≤ z then
                  envelopingH w (n1 * a1) * envelopingH w (n2 * a2) *
                    (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                      (1 / envelopingH w f) *
                        (if f ∣ n1 * a1 ∧ f ∣ n2 * a2 then
                          (if (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors
                              = f.primeFactors ∪ q.primeFactors then
                            (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                        else 0))
                else 0) :=
    vdq_split_sum2 hw hq (F := fun m1 m2 =>
      (if (m1 : ℝ) ≤ z ∧ (m2 : ℝ) ≤ z then
        envelopingH w m1 * envelopingH w m2 *
          (∑ f ∈ (envelopingPrimeProduct w z).divisors,
            (1 / envelopingH w f) *
              (if f ∣ m1 ∧ f ∣ m2 then
                (if (Nat.lcm m1 m2).primeFactors = f.primeFactors ∪ q.primeFactors then
                  (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
              else 0))
      else 0))
  have hE : (∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
        ∑ a1 ∈ q.divisors,
          ∑ n2 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
            ∑ a2 ∈ q.divisors,
              (if ((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n2 * a2 : ℕ) : ℝ) ≤ z then
                envelopingH w (n1 * a1) * envelopingH w (n2 * a2) *
                  (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                    (1 / envelopingH w f) *
                      (if f ∣ n1 * a1 ∧ f ∣ n2 * a2 then
                        (if (Nat.lcm (n1 * a1) (n2 * a2)).primeFactors
                            = f.primeFactors ∪ q.primeFactors then
                          (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                      else 0))
              else 0))
      = ∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          ∑ a1 ∈ q.divisors,
            ∑ a2 ∈ q.divisors,
              (if ((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z then
                envelopingH w (n1 * a1) * envelopingH w (n1 * a2) *
                  (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                    (1 / envelopingH w f) *
                      (if f ∣ n1 * a1 ∧ f ∣ n1 * a2 then
                        (if (Nat.lcm (n1 * a1) (n1 * a2)).primeFactors
                            = f.primeFactors ∪ q.primeFactors then
                          (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                      else 0))
              else 0) := by
    refine Finset.sum_congr rfl (fun n1 hn1 => Finset.sum_congr rfl (fun a1 ha1 => ?_))
    refine Finset.sum_eq_single n1 ?_ ?_
    · intro n2 hn2 hne
      refine Finset.sum_eq_zero (fun a2 ha2 => ?_)
      have hn1c : Nat.Coprime n1 q := (Finset.mem_filter.mp hn1).2
      have hn2c : Nat.Coprime n2 q := (Finset.mem_filter.mp hn2).2
      have hn1D : n1 ∈ (envelopingPrimeProduct w z).divisors := (Finset.mem_filter.mp hn1).1
      have hn2D : n2 ∈ (envelopingPrimeProduct w z).divisors := (Finset.mem_filter.mp hn2).1
      have ha1q : a1 ∣ q := Nat.dvd_of_mem_divisors ha1
      have ha2q : a2 ∣ q := Nat.dvd_of_mem_divisors ha2
      have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
      have ha10 : a1 ≠ 0 := fun h => hq0 (by simpa [h] using ha1q)
      have ha20 : a2 ≠ 0 := fun h => hq0 (by simpa [h] using ha2q)
      rw [vdq_fval hw hq hn1c hn2c (Nat.dvd_of_mem_divisors hn1D)
        (Nat.dvd_of_mem_divisors hn2D) ha1q ha2q ha10 ha20]
      rw [if_neg (show ¬ (n1 = n2 ∧ Nat.lcm a1 a2 = q) from fun h => hne h.1.symm)]
      by_cases hc : (((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n2 * a2 : ℕ) : ℝ) ≤ z)
      · simp only [if_pos hc] <;> ring
      · simp only [if_neg hc] <;> ring
    · intro hnot
      exact absurd hn1 hnot
  have hF : (∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
        ∑ a1 ∈ q.divisors,
          ∑ a2 ∈ q.divisors,
            (if ((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z then
              envelopingH w (n1 * a1) * envelopingH w (n1 * a2) *
                (∑ f ∈ (envelopingPrimeProduct w z).divisors,
                  (1 / envelopingH w f) *
                    (if f ∣ n1 * a1 ∧ f ∣ n1 * a2 then
                      (if (Nat.lcm (n1 * a1) (n1 * a2)).primeFactors
                          = f.primeFactors ∪ q.primeFactors then
                        (-1 : ℝ) ^ ((q.primeFactors \ f.primeFactors).card) else 0)
                    else 0))
            else 0))
      = ∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          ∑ a1 ∈ q.divisors,
            ∑ a2 ∈ q.divisors,
              ((-1 : ℝ) ^ q.primeFactors.card *
                (envelopingH w n1 *
                  (if Nat.lcm a1 a2 = q ∧ ((n1 * a1 : ℕ) : ℝ) ≤ z
                      ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z then
                    envelopingH w a1 * envelopingH w a2 *
                      ∏ p ∈ (Nat.gcd a1 a2).primeFactors, (1 - 1 / envelopingH w p)
                  else 0))) := by
    refine Finset.sum_congr rfl (fun n1 hn1 => Finset.sum_congr rfl (fun a1 ha1 =>
      Finset.sum_congr rfl (fun a2 ha2 => ?_)))
    have hn1c : Nat.Coprime n1 q := (Finset.mem_filter.mp hn1).2
    have hn1D : n1 ∈ (envelopingPrimeProduct w z).divisors := (Finset.mem_filter.mp hn1).1
    have ha1q : a1 ∣ q := Nat.dvd_of_mem_divisors ha1
    have ha2q : a2 ∣ q := Nat.dvd_of_mem_divisors ha2
    have hq0 : q ≠ 0 := fun h => hP0 (by simpa [h] using hq)
    have ha10 : a1 ≠ 0 := fun h => hq0 (by simpa [h] using ha1q)
    have ha20 : a2 ≠ 0 := fun h => hq0 (by simpa [h] using ha2q)
    by_cases hc : (((n1 * a1 : ℕ) : ℝ) ≤ z ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z)
    · simp only [if_pos hc]
      rw [vdq_pair_term hw hq hn1c (Nat.dvd_of_mem_divisors hn1D) ha1q ha2q ha10 ha20]
      by_cases hl : Nat.lcm a1 a2 = q
      · simp only [if_pos hl, if_pos (show Nat.lcm a1 a2 = q ∧ (((n1 * a1 : ℕ) : ℝ) ≤ z
          ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z) from ⟨hl, hc⟩)]
      · simp only [if_neg hl, if_neg (show ¬ (Nat.lcm a1 a2 = q ∧ (((n1 * a1 : ℕ) : ℝ) ≤ z
          ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z)) from fun h => hl h.1)] <;> ring
    · simp only [if_neg hc, if_neg (show ¬ (Nat.lcm a1 a2 = q ∧ (((n1 * a1 : ℕ) : ℝ) ≤ z
        ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z)) from fun h => hc h.2)] <;> ring
  have hG : (∑ n1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
        ∑ a1 ∈ q.divisors,
          ∑ a2 ∈ q.divisors,
            ((-1 : ℝ) ^ q.primeFactors.card *
              (envelopingH w n1 *
                (if Nat.lcm a1 a2 = q ∧ ((n1 * a1 : ℕ) : ℝ) ≤ z
                    ∧ ((n1 * a2 : ℕ) : ℝ) ≤ z then
                  envelopingH w a1 * envelopingH w a2 *
                    ∏ p ∈ (Nat.gcd a1 a2).primeFactors, (1 - 1 / envelopingH w p)
                else 0))))
      = (-1 : ℝ) ^ q.primeFactors.card *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
          ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
            (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
              envelopingH w a * envelopingH w b *
                ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
            else 0) := by
    simp only [Finset.mul_sum] <;>
      refine Finset.sum_congr rfl (fun n1 _ => Finset.sum_congr rfl (fun a1 _ =>
        Finset.sum_congr rfl (fun a2 _ => by ring)))
  exact hA.trans (hB.trans (hC.trans (hD.trans (hE.trans (hF.trans hG)))))

/-- LEAF: Proposition 4.1 v, page 16, display 4.5 with w_q sharp from reference 18 formulas
4.1.14 and 4.1.15, class HARD. The Selberg diagonalization with y variables y_m equal to
h of m over G 1 of z for m dividing P of z with m at most z, so that rho_d is mu of d over
g of d times the sum of y_m over the multiples m of d. Writing g of lcm d1 d2 as g d1 g d2
over g of gcd d1 d2 and one over g of a square free k as the sum over e dividing k of one
over h of e, the twisted form at q collapses to the diagonal sum over n coprime to q of
h of n times a kernel over pairs a, b of divisors of q with lcm a b equal to q. Checked with
exact rationals for w equal 5, 6, 10, integer z up to 31 and every q dividing P of z. -/
theorem vdq_selberg_diagonal {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 z * envelopingRho w d2 z *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0) =
      (-1 : ℝ) ^ q.primeFactors.card / (envelopingDensity w q * envelopingG w 1 z) *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
            ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
              (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                envelopingH w a * envelopingH w b *
                  ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
              else 0) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hG1 : envelopingG w 1 z ≠ 0 := by
    have h0 : (0 : ℝ) < envelopingG w 1 z := lt_of_lt_of_le one_pos (envelopingG_one_le w hz)
    exact ne_of_gt h0
  have hgq : envelopingDensity w q ≠ 0 := vdq_sd_density_ne hq
  have hEq : envelopingG w 1 z ^ 2 * envelopingDensity w q *
        (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 z * envelopingRho w d2 z *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0))
      = (-1 : ℝ) ^ q.primeFactors.card *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
          ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
            (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
              envelopingH w a * envelopingH w b *
                ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
            else 0) :=
    (vdq_reduce_a hw hz hq).trans ((vdq_reduce_b1 hw hq).trans
      ((vdq_reduce_b hw hz hq).trans ((vdq_reduce_c hw hz hq).trans (vdq_pairs hw hq))))
  have hmain : envelopingG w 1 z *
        (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 z * envelopingRho w d2 z *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0))
      = (-1 : ℝ) ^ q.primeFactors.card *
          (∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
            envelopingH w n *
            ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
              (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                envelopingH w a * envelopingH w b *
                  ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
              else 0)) / (envelopingG w 1 z * envelopingDensity w q) := by
    rw [eq_div_iff (mul_ne_zero hG1 hgq)]
    have hring : (envelopingG w 1 z *
          (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
              (if q ∣ Nat.lcm d1 d2 then
                envelopingRho w d1 z * envelopingRho w d2 z *
                  envelopingDensity w (Nat.lcm d1 d2 / q)
              else 0))) * (envelopingG w 1 z * envelopingDensity w q)
        = envelopingG w 1 z ^ 2 * envelopingDensity w q *
          (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
              (if q ∣ Nat.lcm d1 d2 then
                envelopingRho w d1 z * envelopingRho w d2 z *
                  envelopingDensity w (Nat.lcm d1 d2 / q)
              else 0)) := by ring
    exact hring.trans hEq
  rw [hmain]
  field_simp


/-! ### Helpers for `vdq_local_factor` -/

private theorem vdq_lf_prime {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

private theorem vdq_lf_gt {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : w < p :=
  efs_prime_gt (vdq_lf_prime hp) (Nat.dvd_of_mem_primeFactors hp)

private theorem vdq_lf_omega_pos {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : 1 ≤ envelopingOmega w p := by
  have hwp : w < p := vdq_lf_gt hp
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> omega

private theorem vdq_lf_omega_le_two {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : envelopingOmega w p ≤ 2 := by
  have hwp : w < p := vdq_lf_gt hp
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> omega

/-- `h` at a prime is `omega / (p - omega)`. -/
private theorem vdq_lf_Hpp {w : ℕ} {p : ℕ} (hp : p.Prime) :
    envelopingH w p = (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
  unfold envelopingH
  rw [if_pos hp.squarefree, hp.primeFactors, Finset.prod_singleton]

private theorem vdq_lf_prod_ne (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hpt => (hp p hpt).ne_zero)

/-- The lcm of two squarefree prime products is the product over the union. -/
private theorem vdq_lf_lcm {u1 u2 : Finset ℕ} (h1 : ∀ p ∈ u1, p.Prime)
    (h2 : ∀ p ∈ u2, p.Prime) :
    Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) = ∏ p ∈ u1 ∪ u2, p := by
  have hne1 : (∏ p ∈ u1, p) ≠ 0 := vdq_lf_prod_ne u1 h1
  have hne2 : (∏ p ∈ u2, p) ≠ 0 := vdq_lf_prod_ne u2 h2
  have hneU : (∏ p ∈ u1 ∪ u2, p) ≠ 0 :=
    vdq_lf_prod_ne _ (fun p hpt => by
      rcases Finset.mem_union.mp hpt with h | h
      · exact h1 p h
      · exact h2 p h)
  refine Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hne1 hne2) hneU (fun p => ?_)
  rw [Nat.factorization_lcm hne1 hne2, Finsupp.sup_apply]
  have hsingle : ∀ (u : Finset ℕ), (∀ q ∈ u, q.Prime) →
      (∏ q ∈ u, q).factorization p = if p ∈ u then 1 else 0 := by
    intro u hu
    rw [Nat.factorization_prod_apply (g := fun x => x) (fun x hx => (hu x hx).ne_zero)]
    rw [Finset.sum_congr rfl (fun q hq => by
      rw [(hu q hq).factorization, Finsupp.single_apply])]
    rw [Finset.sum_ite_eq' u p (fun _ => (1 : ℕ))]
  rw [hsingle u1 h1, hsingle u2 h2, hsingle (u1 ∪ u2) (fun p hpt => by
    rcases Finset.mem_union.mp hpt with h | h
    · exact h1 p h
    · exact h2 p h)]
  by_cases h1p : p ∈ u1 <;> by_cases h2p : p ∈ u2 <;>
    simp [h1p, h2p]

/-- The local bound at one prime of `q`. -/
private theorem vdq_lf_local {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    envelopingH w p * envelopingH w p * |1 - 1 / envelopingH w p| +
        envelopingH w p + envelopingH w p ≤
      (21 / 5 : ℝ) * ((envelopingOmega w p : ℝ) / p) := by
  have hpp : p.Prime := vdq_lf_prime hp
  have hwp : w < p := vdq_lf_gt hp
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hom1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by
    exact_mod_cast vdq_lf_omega_pos hp
  have hom2 : (envelopingOmega w p : ℝ) ≤ 2 := by
    exact_mod_cast vdq_lf_omega_le_two hp
  have hlep : envelopingOmega w p ≤ p := by
    have : (6 : ℕ) ≤ p := by omega
    have := vdq_lf_omega_le_two hp
    omega
  set a : ℝ := (envelopingOmega w p : ℝ) / p with hadef
  have ha0 : 0 < a := by
    rw [hadef]
    positivity
  have ha13 : a ≤ 1 / 3 := by
    rw [hadef, div_le_div_iff₀ hp0 (by norm_num)]
    nlinarith
  have h1a : 0 < 1 - a := by linarith
  have hane : (1 - a) ≠ 0 := ne_of_gt h1a
  have hane2 : (1 - a) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hH : envelopingH w p = a / (1 - a) := by
    rw [vdq_lf_Hpp hpp, hadef, Nat.cast_sub hlep]
    field_simp
  have hHpos : 0 < envelopingH w p := by
    rw [hH]
    positivity
  have hinv : 1 / envelopingH w p = (1 - a) / a := by
    rw [hH]
    field_simp
  have hane' : a ≠ 0 := ne_of_gt ha0
  have habs : |1 - 1 / envelopingH w p| = (1 - 2 * a) / a := by
    rw [hinv]
    have h2a : 2 * a - 1 < 0 := by linarith
    have heq : 1 - (1 - a) / a = (2 * a - 1) / a := by field_simp; ring
    rw [heq, abs_of_neg (by rw [div_neg_iff]; right; exact ⟨by linarith, ha0⟩)]
    field_simp
    ring
  rw [habs, hH]
  have key : (a / (1 - a)) * (a / (1 - a)) * ((1 - 2 * a) / a) + a / (1 - a) + a / (1 - a)
      = a * (3 - 4 * a) / (1 - a) ^ 2 := by
    field_simp
    ring
  rw [key]
  have hquad : 3 - 4 * a ≤ (15 / 4) * (1 - a) ^ 2 := by
    have hprod : 0 ≤ (1 / 3 - a) * (3 / 5 - a) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hstep : a * (3 - 4 * a) / (1 - a) ^ 2 ≤ (15 / 4) * a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hquad, ha0.le, sq_nonneg (1 - a)]
  nlinarith [hstep, ha0.le]

/-- The double subset sum over pairs covering the whole set is the product of the local
sums over the three states of a prime. -/
private theorem vdq_lf_pair (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0))
      = ∏ p ∈ s, (f p * f p * g p + f p + f p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hinj : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → (insert a u = insert a v ↔ u = v) := by
      intro u v hu hv
      constructor
      · intro h
        ext x
        constructor
        · intro hx
          have hx' : x ∈ insert a v := by rw [← h]; exact Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with h' | h'
          · rw [h'] at hx; exact absurd (hu hx) ha
          · exact h'
        · intro hx
          have hx' : x ∈ insert a u := by rw [h]; exact Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with h' | h'
          · rw [h'] at hx; exact absurd (hv hx) ha
          · exact h'
      · intro h; rw [h]
    have hzero : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) = 0 := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      rw [if_neg]
      intro h
      have hmem : a ∈ t1 ∪ t2 := by rw [h]; exact Finset.mem_insert_self a s
      rcases Finset.mem_union.mp hmem with h' | h'
      · exact ha (h1 h')
      · exact ha (h2 h')
    have hsecond : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p) else 0)
        = f a * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hcond : (t1 ∪ insert a t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [Finset.union_insert]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hpi : t1 ∩ insert a t2 = t1 ∩ t2 := Finset.inter_insert_of_notMem hana
      have hpr : ∏ p ∈ insert a t2, f p = f a * ∏ p ∈ t2, f p := Finset.prod_insert hana2
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hpr]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hfirst : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if insert a t1 ∪ t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ insert a t1 ∩ t2, g p) else 0)
        = f a * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hcond : (insert a t1 ∪ t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [Finset.insert_union]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hpi : insert a t1 ∩ t2 = t1 ∩ t2 := by
        rw [Finset.inter_comm (insert a t1) t2, Finset.inter_insert_of_notMem hana2,
          Finset.inter_comm t2 t1]
      have hpr : ∏ p ∈ insert a t1, f p = f a * ∏ p ∈ t1, f p := Finset.prod_insert hana
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hpr]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hboth : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if insert a t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ insert a t2, f p) *
            (∏ p ∈ insert a t1 ∩ insert a t2, g p) else 0)
        = (f a * f a * g a) * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hun : insert a t1 ∪ insert a t2 = insert a (t1 ∪ t2) := by
        rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      have hcond : (insert a t1 ∪ insert a t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [hun]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hpi : insert a t1 ∩ insert a t2 = insert a (t1 ∩ t2) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases hx1 with rfl | hx1
          · exact Or.inl rfl
          rcases hx2 with hx2 | hx2
          · rw [hx2] at hx1; exact absurd hx1 hana
          · exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr hx1, Or.inr hx2⟩
      have hp1 : ∏ p ∈ insert a t1, f p = f a * ∏ p ∈ t1, f p := Finset.prod_insert hana
      have hp2 : ∏ p ∈ insert a t2, f p = f a * ∏ p ∈ t2, f p := Finset.prod_insert hana2
      have hpg : ∏ p ∈ insert a (t1 ∩ t2), g p = g a * ∏ p ∈ t1 ∩ t2, g p := by
        exact Finset.prod_insert (fun h => ha (h1 (Finset.mem_inter.mp h).1))
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hp1, hp2, hpg]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hinner1 : ∀ t1 : Finset ℕ, (∑ t2 ∈ (insert a s).powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0))
        = ∑ t2 ∈ s.powerset,
          ((if t1 ∪ t2 = insert a s then
              (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)
            + (if t1 ∪ insert a t2 = insert a s then
              (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p)
              else 0)) :=
      fun t1 => by rw [Finset.sum_powerset_insert ha, Finset.sum_add_distrib]
    rw [Finset.sum_powerset_insert ha]
    simp only [hinner1, Finset.sum_add_distrib]
    have e1 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun t1 ht1 => ?_)
      exact Finset.sum_eq_zero (fun t2 ht2 => hzero t1 ht1 t2 ht2)
    have e2 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p) else 0))
        = f a * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hsecond t1 ht1 t2 ht2)
    have e3 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if insert a t1 ∪ t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ insert a t1 ∩ t2, g p) else 0))
        = f a * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hfirst t1 ht1 t2 ht2)
    have e4 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if insert a t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ insert a t2, f p) *
            (∏ p ∈ insert a t1 ∩ insert a t2, g p) else 0))
        = (f a * f a * g a) * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hboth t1 ht1 t2 ht2)
    rw [e1, e2, e3, e4, ih, Finset.prod_insert ha]
    ring

/-- LEAF: Proposition 4.1 v, page 16, the local factor of w_q sharp at the primes of q, as
in reference 18 formula 4.1.18, class MEDIUM. The kernel of the diagonalization in absolute
value, summed over pairs a, b of divisors of q with lcm a b equal to q, is multiplicative in
q with local factor 2 h of p plus h of p times the absolute value of h of p minus 1 at each
prime p of q. Since h of p is at most 2 over 5 and g of p is h of p times 1 minus g of p,
this local factor over g of p is at most 3 over 1 minus g of p, at most 21 over 5. -/
theorem vdq_local_factor {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q then
          envelopingH w a * envelopingH w b *
            |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
        else 0) ≤
      (21 / 5 : ℝ) ^ q.primeFactors.card * envelopingDensity w q := by
  have hsq : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hQsub : q.primeFactors ⊆ (envelopingPrimeProduct w z).primeFactors :=
    Nat.primeFactors_mono hq hP0
  have hterm : ∀ t1 ∈ q.primeFactors.powerset, ∀ t2 ∈ q.primeFactors.powerset,
      (if Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = q then
          envelopingH w (∏ p ∈ t1, p) * envelopingH w (∏ p ∈ t2, p) *
            |∏ p ∈ (Nat.gcd (∏ p ∈ t1, p) (∏ p ∈ t2, p)).primeFactors,
                (1 - 1 / envelopingH w p)|
        else 0)
      = if t1 ∪ t2 = q.primeFactors then
          (∏ p ∈ t1, envelopingH w p) * (∏ p ∈ t2, envelopingH w p) *
            (∏ p ∈ t1 ∩ t2, |1 - 1 / envelopingH w p|) else 0 := by
    intro t1 ht1 t2 ht2
    have h1 : t1 ⊆ q.primeFactors := Finset.mem_powerset.mp ht1
    have h2 : t2 ⊆ q.primeFactors := Finset.mem_powerset.mp ht2
    have hpr1 : ∀ p ∈ t1, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (h1 hp)
    have hpr2 : ∀ p ∈ t2, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (h2 hp)
    have hprU : ∀ p ∈ t1 ∪ t2, p.Prime := fun p hp =>
      (Finset.mem_union.mp hp).elim (hpr1 p) (hpr2 p)
    have hne1 : (∏ p ∈ t1, p) ≠ 0 := vdq_lf_prod_ne t1 hpr1
    have hne2 : (∏ p ∈ t2, p) ≠ 0 := vdq_lf_prod_ne t2 hpr2
    have hlcm : Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = ∏ p ∈ t1 ∪ t2, p :=
      vdq_lf_lcm hpr1 hpr2
    have hQprod : (∏ p ∈ q.primeFactors, p) = q := Nat.prod_primeFactors_of_squarefree hsq
    have hcond : (Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = q) ↔ (t1 ∪ t2 = q.primeFactors) := by
      rw [hlcm]
      constructor
      · intro h
        have hpf := congrArg Nat.primeFactors h
        rw [Nat.primeFactors_prod hprU] at hpf
        exact hpf
      · intro h
        rw [h, hQprod]
    have hH1 : envelopingH w (∏ p ∈ t1, p) = ∏ p ∈ t1, envelopingH w p := by
      rw [sel_h_prod w hsq h1]
      exact Finset.prod_congr rfl (fun p hp => (vdq_lf_Hpp (hpr1 p hp)).symm)
    have hH2 : envelopingH w (∏ p ∈ t2, p) = ∏ p ∈ t2, envelopingH w p := by
      rw [sel_h_prod w hsq h2]
      exact Finset.prod_congr rfl (fun p hp => (vdq_lf_Hpp (hpr2 p hp)).symm)
    have habs : |∏ p ∈ (Nat.gcd (∏ p ∈ t1, p) (∏ p ∈ t2, p)).primeFactors,
        (1 - 1 / envelopingH w p)| = ∏ p ∈ t1 ∩ t2, |1 - 1 / envelopingH w p| := by
      rw [Nat.primeFactors_gcd hne1 hne2, Nat.primeFactors_prod hpr1,
        Nat.primeFactors_prod hpr2, Finset.abs_prod]
    by_cases hc : t1 ∪ t2 = q.primeFactors
    · rw [if_pos (hcond.mpr hc), if_pos hc, hH1, hH2, habs]
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
  simp only [sel_sum_divisors hsq]
  rw [Finset.sum_congr rfl (fun t1 h1 => Finset.sum_congr rfl (fun t2 h2 => hterm t1 h1 t2 h2))]
  rw [vdq_lf_pair q.primeFactors (fun p => envelopingH w p)
    (fun p => |1 - 1 / envelopingH w p|)]
  have hR : (21 / 5 : ℝ) ^ q.primeFactors.card * envelopingDensity w q
      = ∏ p ∈ q.primeFactors, ((21 / 5 : ℝ) * ((envelopingOmega w p : ℝ) / p)) := by
    rw [envelopingDensity, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hR]
  apply Finset.prod_le_prod₀
  · intro p _
    have h1 := envelopingH_nonneg w p
    have h2 : 0 ≤ |1 - 1 / envelopingH w p| := abs_nonneg _
    have h3 : 0 ≤ envelopingH w p * envelopingH w p * |1 - 1 / envelopingH w p| :=
      mul_nonneg (mul_nonneg h1 h1) h2
    linarith
  · intro p hp
    exact vdq_lf_local hw (hQsub hp)


/-- Page 15: the diagonal mass of h over n dividing P of z with n at most z is at most G 1
of z, since each such n is one of the delta in the sum defining G 1 of z. -/
theorem vdq_truncated_mass (w : ℕ) {z : ℝ} (q : ℕ) :
    ∑ n ∈ ((envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q)).filter
        (fun n : ℕ => (n : ℝ) ≤ z), envelopingH w n ≤ envelopingG w 1 z := by
  unfold envelopingG
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, Nat.mem_divisors] at hn
    obtain ⟨⟨⟨hdvd, hP⟩, -⟩, hnz⟩ := hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hP (zero_dvd_iff.mp hdvd)
    simp only [mem_filter, mem_Icc, Nat.lcm_one_left]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_⟩, hnz⟩
    have hz0 : (0 : ℝ) ≤ z := le_trans (Nat.cast_nonneg n) hnz
    exact Nat.le_floor hnz
  · intro n _ _
    exact envelopingH_nonneg w n

/-- Page 16: the local density g of q is positive for q dividing P of z, since every prime
of q lies above w and so omega of p is 1 or 2. -/
theorem vdq_density_pos {w : ℕ} {z : ℝ} {q : ℕ} (hq : q ∣ envelopingPrimeProduct w z) :
    0 < envelopingDensity w q := by
  unfold envelopingDensity
  apply prod_pos
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  have hgt := efs_prime_gt hpp (dvd_trans hpq hq)
  have hom : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    split_ifs <;> omega
  have : (0 : ℝ) < envelopingOmega w p := by exact_mod_cast hom
  have : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  positivity

/-- The kernel at n vanishes unless n is at most z, and is bounded by the absolute kernel. -/
theorem vdq_kernel_abs_le {w : ℕ} {z : ℝ} {q n : ℕ} :
    |∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
          envelopingH w a * envelopingH w b *
            ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
        else 0)| ≤
      if (n : ℝ) ≤ z then
        ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
          (if Nat.lcm a b = q then
            envelopingH w a * envelopingH w b *
              |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
          else 0)
      else 0 := by
  split_ifs with hnz
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    split_ifs with h1 h2
    · rw [abs_mul, abs_mul, abs_of_nonneg (envelopingH_nonneg w a),
        abs_of_nonneg (envelopingH_nonneg w b)]
    · exact absurd h1.1 h2
    · rw [abs_zero]
      have := envelopingH_nonneg w a
      have := envelopingH_nonneg w b
      positivity
    · rw [abs_zero]
  · rw [abs_nonpos_iff]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right_iff]
    rintro ⟨-, h2, -⟩
    exfalso
    apply hnz
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors ha))
    have : n ≤ n * a := Nat.le_mul_of_pos_right n ha1
    have : (n : ℝ) ≤ ((n * a : ℕ) : ℝ) := by exact_mod_cast this
    linarith

/-- Assembly: the exact statement of `vdecay_quadratic_bound` with K equal to 21 over 5,
from the diagonalization leaf, the local factor leaf and the proved truncated mass bound. -/
theorem vdecay_quadratic_bound_of_leaves :
    type_of% @LeanLab.Teravainen2016.vdecay_quadratic_bound := by
  refine ⟨21 / 5, by norm_num, ?_⟩
  intro w hw z hz q hq
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  rw [vdq_selberg_diagonal hw5 hz hq]
  set U := ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q then
          envelopingH w a * envelopingH w b *
            |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
        else 0) with hU
  have hg := vdq_density_pos hq
  have hG := envelopingG_one_le w hz
  have hG0 : 0 < envelopingG w 1 z := by linarith
  have hU0 : 0 ≤ U := by
    apply sum_nonneg; intro a _; apply sum_nonneg; intro b _
    split_ifs
    · have := envelopingH_nonneg w a
      have := envelopingH_nonneg w b
      positivity
    · exact le_refl 0
  have hloc := vdq_local_factor hw5 (z := z) hq
  rw [← hU] at hloc
  set S := (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q) with hS
  have hsum : |∑ n ∈ S, envelopingH w n *
      ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
          envelopingH w a * envelopingH w b *
            ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
        else 0)| ≤ envelopingG w 1 z * U := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ n ∈ S, (if (n : ℝ) ≤ z then envelopingH w n * U else 0) := by
          apply sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (envelopingH_nonneg w n)]
          have hk := vdq_kernel_abs_le (w := w) (z := z) (q := q) (n := n)
          rw [← hU] at hk
          have hh := envelopingH_nonneg w n
          split_ifs at hk ⊢
          · exact mul_le_mul_of_nonneg_left hk hh
          · have : |∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
                (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                  envelopingH w a * envelopingH w b *
                    ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
                else 0)| = 0 := le_antisymm hk (abs_nonneg _)
            rw [this, mul_zero]
      _ = (∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ z), envelopingH w n) * U := by
          rw [← sum_filter, sum_mul]
      _ ≤ envelopingG w 1 z * U :=
          mul_le_mul_of_nonneg_right (vdq_truncated_mass w q) hU0
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hg hG0)]
  calc 1 / (envelopingDensity w q * envelopingG w 1 z) * |_|
      ≤ 1 / (envelopingDensity w q * envelopingG w 1 z) * (envelopingG w 1 z * U) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = U / envelopingDensity w q := by field_simp
    _ ≤ (21 / 5 : ℝ) ^ q.primeFactors.card := by
        rw [div_le_iff₀ hg]; exact hloc

#print axioms vdq_truncated_mass
#print axioms vdq_density_pos
#print axioms vdq_kernel_abs_le
#print axioms vdecay_quadratic_bound_of_leaves

end LeanLab.Teravainen2016
