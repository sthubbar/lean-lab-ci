/-
An upper sieve denominator for the switched sequence in Cai 2002.
Source https://doi.org/10.1007/s101140200168
Page 597 and page 603 display 4.10.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Statements
import LeanLab.ChenExplicit.Reductions
import LeanLab.Routes.U1436SelbergS

open Finset Real Filter
open scoped Topology
open LeanLab.Routes.U1431
open LeanLab.PNTSieve.SelbergSieve

namespace LeanLab.Cai2002

/-- The product of a full divisor sum and a restricted coprime divisor sum
is bounded by the divisor sum for the product. This is a derived reduction
for the denominator in Cai page 603 display 4.10. -/
theorem selberg_divisor_cutoff_mul777 (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) (hnonneg : ∀ d : ℕ, d ∣ a * b → 0 ≤ f d) (x : ℝ) :
    (∑ d ∈ a.divisors, f d) *
      (∑ d ∈ b.divisors.filter (fun d : ℕ => (d : ℝ) * a ≤ x), f d) ≤
      ∑ d ∈ (a * b).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x), f d := by
  classical
  let B := b.divisors.filter (fun d : ℕ => (d : ℝ) * a ≤ x)
  let T := a.divisors ×ˢ B
  change (∑ d ∈ a.divisors, f d) * (∑ d ∈ B, f d) ≤ _
  rw [Finset.sum_mul_sum, ← Finset.sum_product a.divisors B (fun p => f p.1 * f p.2)]
  change (∑ p ∈ T, f p.1 * f p.2) ≤ _
  have hparts (p : ℕ × ℕ) (hp : p ∈ T) :
      p.1 ∣ a ∧ p.2 ∣ b ∧ (p.2 : ℝ) * a ≤ x := by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp2, hcut⟩ := Finset.mem_filter.mp hp2
    exact ⟨Nat.dvd_of_mem_divisors hp1, Nat.dvd_of_mem_divisors hp2, hcut⟩
  apply Finset.sum_le_sum_of_injOn (fun p : ℕ × ℕ => p.1 * p.2)
  · intro p hp q hq heq
    obtain ⟨hp1, hp2, _⟩ := hparts p hp
    obtain ⟨hq1, hq2, _⟩ := hparts q hq
    change p.1 * p.2 = q.1 * q.2 at heq
    have hpq : p.1 ∣ q.1 :=
      ((hab.coprime_dvd_left hp1).coprime_dvd_right hq2).dvd_mul_right.mp
        (heq ▸ dvd_mul_right p.1 p.2)
    have hqp : q.1 ∣ p.1 :=
      ((hab.coprime_dvd_left hq1).coprime_dvd_right hp2).dvd_mul_right.mp
        (heq.symm ▸ dvd_mul_right q.1 q.2)
    have h1 := Nat.dvd_antisymm hpq hqp
    exact Prod.ext h1 (Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos hp1 (Nat.pos_of_ne_zero ha))
      (h1.symm ▸ heq))
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp1, hp2, hcut⟩ := hparts p hp
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul hp1 hp2, mul_ne_zero ha hb⟩, ?_⟩
    rw [Nat.cast_mul]
    calc (p.1 : ℝ) * p.2 ≤ (a : ℝ) * p.2 := by
          gcongr
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hp1
      _ ≤ x := by rwa [mul_comm]
  · intro p hp
    obtain ⟨hp1, hp2, _⟩ := hparts p hp
    exact (hf.map_mul_of_coprime ((hab.coprime_dvd_left hp1).coprime_dvd_right hp2)).ge
  · intro d hd _
    exact hnonneg d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)

private theorem selberg_sifting_product_split777 (N w z : ℕ) (hwz : w ≤ z) :
    Pprod N z = Pprod N w * Pprod (N * Pprod N w) z := by
  classical
  unfold Pprod
  change (∏ p ∈ LeanLab.Routes.U1431.Pset N z, p) =
    (∏ p ∈ LeanLab.Routes.U1431.Pset N w, p) * (∏ p ∈ LeanLab.Routes.U1431.Pset (N * Pprod N w) z, p)
  have hd : Disjoint (LeanLab.Routes.U1431.Pset N w) (LeanLab.Routes.U1431.Pset (N * Pprod N w) z) := by
    refine Finset.disjoint_left.mpr fun p hp hq => (LeanLab.Routes.U1431.mem_Pset.mp hq).2.2.2 ?_
    exact (Finset.dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
  rw [← Finset.prod_union hd]
  congr 1
  ext p
  rw [Finset.mem_union, LeanLab.Routes.U1431.mem_Pset, LeanLab.Routes.U1431.mem_Pset, LeanLab.Routes.U1431.mem_Pset]
  constructor
  · rintro ⟨hpz, hp, hp3, hpN⟩
    by_cases hpw : p ≤ w
    · exact Or.inl ⟨hpw, hp, hp3, hpN⟩
    · refine Or.inr ⟨hpz, hp, hp3, fun h => ?_⟩
      rcases hp.dvd_mul.mp h with h | h
      · exact hpN h
      · exact hpw (LeanLab.Routes.U1431.mem_Pset.mp (prime_dvd_Pprod hp h)).1
  · rintro (⟨hpw, hp, hp3, hpN⟩ | ⟨hpz, hp, hp3, hpN⟩)
    · exact ⟨hpw.trans hwz, hp, hp3, hpN⟩
    · exact ⟨hpz, hp, hp3, fun h => hpN (h.trans (dvd_mul_right _ _))⟩

/-- The small prime divisor sum factors out of a lower bound for the switched
Selberg denominator. It leaves a reduced cutoff and removes these primes from
the larger factor. This is a derived reduction for Cai page 603 display 4.10. -/
theorem switched_selberg_denominator_split777 (N w z : ℕ) (hwz : w ≤ z)
    (y : ℝ) (hy : 1 ≤ y) (hred : 1 ≤ y / (Pprod N w : ℝ) ^ 2) :
    (∑ d ∈ (Pprod N w).divisors,
      selbergTerms (gbSieve N z y hy).toBoundingSieve d) *
      selbergBoundingSum (gbSieve (N * Pprod N w) z (y / (Pprod N w : ℝ) ^ 2) hred) ≤
      selbergBoundingSum (gbSieve N z y hy) := by
  classical
  set k := Pprod N w with hk
  let m := N * k
  let s := gbSieve N z y hy
  let t := gbSieve m z (y / (k : ℝ) ^ 2) hred
  have hprod : Pprod N z = k * Pprod m z := selberg_sifting_product_split777 N w z hwz
  have hk0 : k ≠ 0 := Pprod_ne_zero N w
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hlargeCoprime : (Pprod m z).Coprime k :=
    (Pprod_coprime m z).coprime_dvd_right (dvd_mul_left k N)
  have hsame (d : ℕ) (hd : d ∣ Pprod m z) :
      selbergTerms t.toBoundingSieve d = selbergTerms s.toBoundingSieve d := by
    have hnu (a : ℕ) (ha : a ∣ Pprod m z) : t.nu a = s.nu a := by
      have ham := (Pprod_coprime m z).coprime_dvd_left ha
      have haN := ham.coprime_dvd_right (dvd_mul_right N k)
      change nuG m a = nuG N a
      rw [nuG_apply, nuG_apply, ite_eq_left ham, ite_eq_left haN]
    rw [selbergTerms_apply, selbergTerms_apply, hnu d hd]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [hnu p ((Nat.dvd_of_mem_primeFactors hp).trans hd)]
  have hfilter (d : ℕ) :
      ((d : ℝ) ^ 2 ≤ y / (k : ℝ) ^ 2) ↔ (d : ℝ) * k ≤ sqrt y := by
    rw [le_div_iff₀ (sq_pos_of_pos hkpos), Real.le_sqrt (by positivity) (by linarith)]
    rw [mul_pow]
  have hsum :
      selbergBoundingSum t =
        ∑ d ∈ (Pprod m z).divisors.filter (fun d : ℕ => (d : ℝ) * k ≤ sqrt y),
          selbergTerms s.toBoundingSieve d := by
    unfold selbergBoundingSum
    change (∑ d ∈ (Pprod m z).divisors,
      if (d : ℝ) ^ 2 ≤ y / (k : ℝ) ^ 2 then selbergTerms t.toBoundingSieve d else 0) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hb := hsame d (Nat.dvd_of_mem_divisors hd)
    by_cases h : (d : ℝ) ^ 2 ≤ y / (k : ℝ) ^ 2
    · rw [ite_eq_left h, ite_eq_left ((hfilter d).mp h), hb]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hfilter d).mpr h'))]
  change (∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d) *
    selbergBoundingSum t ≤ selbergBoundingSum s
  rw [hsum]
  suffices h : (∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d) *
      (∑ d ∈ (Pprod m z).divisors.filter (fun d : ℕ => (d : ℝ) * k ≤ sqrt y),
        selbergTerms s.toBoundingSieve d) ≤
      ∑ d ∈ (Pprod N z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ sqrt y),
        selbergTerms s.toBoundingSieve d by
    apply h.trans_eq
    rw [Finset.sum_filter, selbergBoundingSum]
    apply Finset.sum_congr rfl
    intro d _
    have hcut : ((d : ℝ) ≤ sqrt y) ↔ (d : ℝ) ^ 2 ≤ y :=
      Real.le_sqrt (by positivity) (by linarith)
    change (if (d : ℝ) ≤ sqrt y then selbergTerms s.toBoundingSieve d else 0) =
      (if (d : ℝ) ^ 2 ≤ y then selbergTerms s.toBoundingSieve d else 0)
    by_cases h : (d : ℝ) ≤ sqrt y
    · rw [ite_eq_left h, ite_eq_left (hcut.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcut.mpr h'))]
  rw [hprod]
  refine selberg_divisor_cutoff_mul777 _ (selbergTerms_mult _) hk0 (Pprod_ne_zero _ _)
    hlargeCoprime.symm (fun d hd => ?_) _
  have hdP : d ∣ s.prodPrimes := by
    change d ∣ Pprod N z
    rwa [hprod]
  exact (selbergTerms_pos _ _ hdP).le

private theorem pprod_primeFactors_eq777 (N w : ℕ) :
    (Pprod N w).primeFactors = LeanLab.Routes.U1431.Pset N w := by
  ext p
  constructor
  · intro hp
    exact prime_dvd_Pprod (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro hp
    exact Nat.mem_primeFactors.mpr ⟨(LeanLab.Routes.U1431.mem_Pset.mp hp).2.1,
      Finset.dvd_prod_of_mem id hp, Pprod_ne_zero N w⟩

private theorem totient_ratio_primeFactors777 (m : ℕ) (hm : m ≠ 0) :
    (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors m)
  push_cast at h
  rw [h]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-- The finite correction gained by separating all eligible primes through w.
The resulting coefficient is at least the one obtained from the cutoff
of the full twin product. Derived from Cai page 597 and display 4.10. -/
theorem switched_selberg_small_prime_factor777 (N w z : ℕ) (hN : 2 ≤ N) (he : Even N)
    (hwz : w ≤ z) (y : ℝ) (hy : 1 ≤ y) :
    LeanLab.ChenExplicit.twinC /
      (∏ p ∈ (range (w + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
    2 * C N * (((N * Pprod N w).totient : ℝ) / ((N * Pprod N w : ℕ) : ℝ)) *
      (∑ d ∈ (Pprod N w).divisors, selbergTerms (gbSieve N z y hy).toBoundingSieve d) := by
  classical
  let k := Pprod N w
  let s := gbSieve N z y hy
  let small := LeanLab.Routes.U1431.Pset N w
  let owed := N.primeFactors.filter (fun p => 2 < p)
  let t : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  have ht (p : ℕ) (hp : 2 < p) : 0 < t p ∧ t p ≤ 1 := by
    have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hrec : 1 / ((p : ℝ) - 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
    exact ⟨by dsimp [t]; linarith, sub_le_self _ (by positivity)⟩
  have hkN : k.Coprime N := Pprod_coprime N w
  have hk0 : k ≠ 0 := Pprod_ne_zero N w
  have hN0 : N ≠ 0 := by omega
  have hkP : k ∣ s.prodPrimes := by
    change Pprod N w ∣ Pprod N z
    rw [selberg_sifting_product_split777 N w z hwz]
    exact dvd_mul_right _ _
  have hsmall :
      (∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d) =
        ∏ p ∈ small, (1 - ((p : ℝ) - 1)⁻¹)⁻¹ := by
    have haux := conv_selbergTerms_eq_selbergTerms_mul_nu s.toBoundingSieve hkP
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd
      (BoundingSieve.prodPrimes_ne_zero (s := s.toBoundingSieve)) hkP,
      selbergTerms_apply] at haux
    have hν := (BoundingSieve.nu_pos_of_dvd_prodPrimes (s := s.toBoundingSieve) hkP).ne'
    have hr : (∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d) =
        ∏ p ∈ k.primeFactors, (1 / (1 - s.nu p)) := by
      rw [haux]
      field_simp
    rw [hr, pprod_primeFactors_eq777]
    apply prod_congr rfl
    intro p hp
    obtain ⟨_, hpp, h3, hpN⟩ := LeanLab.Routes.U1431.mem_Pset.mp hp
    have hpc := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpN
    change 1 / (1 - nuG N p) = _
    rw [nuG_apply, ite_eq_left hpc, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one, one_div]
  have htwo : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hN0⟩
  have hodd : N.primeFactors.erase 2 = owed := by
    ext p
    simp only [owed, mem_erase, mem_filter]
    constructor
    · rintro ⟨hp2, hp⟩
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, hp2⟩
      exact ⟨by omega, hp⟩
  have hratioN : (N.totient : ℝ) / N =
      (1 / 2 : ℝ) * ∏ p ∈ owed, (1 - (p : ℝ)⁻¹) := by
    rw [totient_ratio_primeFactors777 N hN0,
      ← Finset.mul_prod_erase _ (fun p : ℕ => 1 - (p : ℝ)⁻¹) htwo, hodd]
    norm_num
  have hratioK : (k.totient : ℝ) / k = ∏ p ∈ small, (1 - (p : ℝ)⁻¹) := by
    rw [totient_ratio_primeFactors777 k hk0, pprod_primeFactors_eq777]
  have hratioNK : (((N * k).totient : ℝ) / ((N * k : ℕ) : ℝ)) =
      (N.totient : ℝ) / N * ((k.totient : ℝ) / k) := by
    rw [Nat.totient_mul hkN.symm]
    push_cast
    rw [mul_div_mul_comm]
  have hdisj : Disjoint owed small := by
    apply Finset.disjoint_left.mpr
    intro p hp hps
    exact (LeanLab.Routes.U1431.mem_Pset.mp hps).2.2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have hlocalO (p : ℕ) (hp : 2 < p) :
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) * (1 - (p : ℝ)⁻¹) = (t p)⁻¹ := by
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp
    have h0 : (p : ℝ) ≠ 0 := by positivity
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have ht' : t p ≠ 0 := (ht p hp).1.ne'
    rw [← one_div (t p), eq_div_iff ht']
    dsimp [t]
    field_simp
    ring
  have hlocalS (p : ℕ) (hp : 2 < p) :
      (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) - 1)⁻¹)⁻¹ = (t p)⁻¹ := by
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp
    have haux : (1 - ((p : ℝ) - 1)⁻¹)⁻¹ = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hx : 1 - ((p : ℝ) - 1)⁻¹ = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        field_simp
        ring
      rw [hx, inv_div]
    rw [haux, mul_comm]
    exact hlocalO p hp
  have hfactorO :
      (∏ p ∈ owed, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ owed, (1 - (p : ℝ)⁻¹)) = (∏ p ∈ owed, t p)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    exact prod_congr rfl (fun p hp => hlocalO p (mem_filter.mp hp).2)
  have hfactorS :
      (∏ p ∈ small, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ small, (1 - ((p : ℝ) - 1)⁻¹)⁻¹) = (∏ p ∈ small, t p)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    exact prod_congr rfl (fun p hp => hlocalS p (LeanLab.Routes.U1431.mem_Pset.mp hp).2.2.1)
  have hformula :
      2 * C N * (((N * k).totient : ℝ) / ((N * k : ℕ) : ℝ)) *
        (∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d) =
      LeanLab.ChenExplicit.twinC / (∏ p ∈ owed ∪ small, t p) := by
    unfold C
    change 2 * (LeanLab.ChenExplicit.twinC *
      (∏ p ∈ owed, ((p : ℝ) - 1) / ((p : ℝ) - 2))) * _ * _ = _
    rw [hratioNK, hratioN, hratioK, hsmall, prod_union hdisj]
    rw [show ∀ a b c d e : ℝ, 2 * (a * b) * (1 / 2 * c * d) * e =
      a * (b * c) * (d * e) by intros; ring, hfactorO, hfactorS, div_eq_mul_inv, mul_inv]
    ring
  rw [hformula]
  let allSmall := (range (w + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have hsub : allSmall ⊆ owed ∪ small := by
    intro p hp
    have hps := mem_filter.mp hp
    have hpp := hps.2.1
    by_cases hd : p ∣ N
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd, hN0⟩, hps.2.2⟩)
    · exact mem_union_right _ (LeanLab.Routes.U1431.mem_Pset.mpr ⟨by have := mem_range.mp hps.1; omega,
        hpp, hps.2.2, hd⟩)
  have hoddUnion (p : ℕ) (hp : p ∈ owed ∪ small) : 2 < p := by
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).2
    · exact (LeanLab.Routes.U1431.mem_Pset.mp hp).2.2.1
  have hle : (∏ p ∈ owed ∪ small, t p) ≤ ∏ p ∈ allSmall, t p :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp => (ht p (hoddUnion p hp)).1.le)
      (fun p hp _ => (ht p (hoddUnion p hp)).2)
  exact div_le_div_of_nonneg_left LeanLab.ChenExplicit.twinC_pos.le
    (prod_pos fun p hp => (ht p (hoddUnion p hp)).1) hle

/-- The Selberg denominator retains the twin factor from Cai page 597.
At level y, the finite cutoff costs the logarithm of the eligible small
prime product. This gives the main coefficient in display 4.10. -/
theorem switched_selberg_denominator_lower777 (N w z : ℕ) (hN : 2 ≤ N) (he : Even N)
    (hwz : w ≤ z) (y : ℝ) (hy : 1 ≤ y) (hyz : y ≤ (z : ℝ) ^ 2)
    (hred : 1 ≤ y / (Pprod N w : ℝ) ^ 2) :
    LeanLab.ChenExplicit.twinC /
      (∏ p ∈ (range (w + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (log y / 2 - log (Pprod N w : ℝ)) ≤
    2 * C N * selbergBoundingSum (gbSieve N z y hy) := by
  let k := Pprod N w
  let m := N * k
  let s := gbSieve N z y hy
  let t := gbSieve m z (y / (k : ℝ) ^ 2) hred
  let H := ∑ d ∈ k.divisors, selbergTerms s.toBoundingSieve d
  have hprod : k ∣ s.prodPrimes := by
    change Pprod N w ∣ Pprod N z
    rw [selberg_sifting_product_split777 N w z hwz]
    exact dvd_mul_right _ _
  have hH : 0 ≤ H := sum_nonneg fun d hd =>
    (selbergTerms_pos _ _ ((Nat.dvd_of_mem_divisors hd).trans hprod)).le
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (Pprod_ne_zero _ _)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : 1 ≤ m := Nat.mul_pos (by omega) hk
  have hmEven : 2 ∣ m := (even_iff_two_dvd.mp he).trans (dvd_mul_right _ _)
  have hC : 0 ≤ C N := (mul_pos LeanLab.ChenExplicit.twinC_pos
    (zero_lt_one.trans_le (LeanLab.ChenExplicit.one_le_oddFactor N))).le
  have hredz : y / (k : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
    refine (div_le_self (by linarith : 0 ≤ y) (one_le_pow₀ hkR)).trans hyz
  have hlarge := LeanLab.Routes.U1436.selbergS_ge m z hm _ hred hredz
  rw [LeanLab.Routes.U1436.totient_two_mul_even hmEven] at hlarge
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hlarge
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hlarge
  have hlog : log (y / (k : ℝ) ^ 2) / 2 = log y / 2 - log (k : ℝ) := by
    rw [log_div (by linarith : y ≠ 0) (by positivity), log_pow]
    push_cast
    ring
  rw [hlog] at hlarge
  have hlog0 : 0 ≤ log (y / (k : ℝ) ^ 2) / 2 :=
    div_nonneg (log_nonneg hred) (by norm_num)
  rw [hlog] at hlog0
  have hsplit := switched_selberg_denominator_split777 N w z hwz y hy hred
  have hfac := switched_selberg_small_prime_factor777 N w z hN he hwz y hy
  change _ ≤ 2 * C N * ((m.totient : ℝ) / m) * H at hfac
  change H * selbergBoundingSum t ≤ selbergBoundingSum s at hsplit
  change ((m.totient : ℝ) / m) * (log y / 2 - log (k : ℝ)) ≤ selbergBoundingSum t at hlarge
  calc
    _ ≤ (2 * C N * ((m.totient : ℝ) / m) * H) * (log y / 2 - log (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hfac hlog0
    _ = (2 * C N) * (H * (((m.totient : ℝ) / m) * (log y / 2 - log (k : ℝ)))) := by ring
    _ ≤ (2 * C N) * (H * selbergBoundingSum t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge hH) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by positivity)

open scoped Topology in
/-- The cutoff product used in the denominator tends to Cai's twin product.
The finite product runs through all odd primes up to the integer cutoff.
Cai page 597. -/
theorem switched_selberg_twin_cutoff_tendsto777 :
    Tendsto (fun w : ℕ => ∏ p ∈ (range (w + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 LeanLab.ChenExplicit.twinC) := by
  classical
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  let P : Set ℕ := {p | p.Prime ∧ 2 < p}
  have hprod : HasProd (fun p : P => f p.1) LeanLab.ChenExplicit.twinC :=
    LeanLab.ChenExplicit.twinC_multipliable.hasProd
  have hprod' : HasProd (P.mulIndicator f) LeanLab.ChenExplicit.twinC :=
    hasProd_subtype_iff_mulIndicator.mp hprod
  have hstep : Tendsto (fun w : ℕ => w + 1) atTop atTop :=
    tendsto_atTop_mono (fun w : ℕ => Nat.le_succ w) tendsto_id
  have h := hprod'.tendsto_prod_nat.comp hstep
  change Tendsto (fun w : ℕ => ∏ p ∈ range (w + 1), P.mulIndicator f p)
    atTop (𝓝 LeanLab.ChenExplicit.twinC) at h
  convert h using 1
  funext w
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  simp [P, f, Set.mulIndicator_apply]

/-- Uniformly over positive even N, the switched Selberg denominator has the
lower main term log y divided by four times C of N, with an arbitrarily
small relative loss. Cai page 603 display 4.10. -/
theorem switched_selberg_denominator_eventually777 (η : ℝ) (hη : 0 < η) :
    ∃ y0 : ℝ, ∀ (N z : ℕ), 2 ≤ N → Even N → ∀ (y : ℝ) (hy : 1 ≤ y),
      y0 ≤ y → y ≤ (z : ℝ) ^ 2 →
      (log y / 2) / (1 + η) ^ 2 ≤ 2 * C N * selbergBoundingSum (gbSieve N z y hy) := by
  let factor : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  let cutoff := fun w : ℕ => (range (w + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have htw := LeanLab.ChenExplicit.twinC_pos
  have hlim := switched_selberg_twin_cutoff_tendsto777.eventually
    (eventually_le_nhds (show LeanLab.ChenExplicit.twinC <
        (1 + η) * LeanLab.ChenExplicit.twinC by nlinarith [mul_pos hη htw]))
  obtain ⟨w, hw⟩ := eventually_atTop.mp hlim
  have hw' : (∏ p ∈ cutoff w, factor p) ≤ (1 + η) * LeanLab.ChenExplicit.twinC := hw w le_rfl
  have hfactor (p : ℕ) (hp : p ∈ cutoff w) : 0 < factor p := by
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hrec : 1 / ((p : ℝ) - 1) ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hp1)).mpr (by nlinarith)
    dsimp [factor]
    linarith
  have hdenPos := Finset.prod_pos hfactor
  have hfrac : 1 / (1 + η) ≤ LeanLab.ChenExplicit.twinC / (∏ p ∈ cutoff w, factor p) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1 + η) hdenPos, one_mul]
    simpa only [mul_comm] using hw'
  let K : ℕ := ∏ p ∈ cutoff w, p
  have hK : 1 ≤ K := by
    have hpos : 0 < ∏ p ∈ cutoff w, p :=
      Finset.prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
    exact hpos
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let b : ℝ := (2 * (1 + η) / η) * log (K : ℝ)
  refine ⟨max ((w : ℝ) ^ 2) (max ((K : ℝ) ^ 2) (exp b)), ?_⟩
  intro N z hN he y hy h0 hyz
  have hwz : w ≤ z := by
    have h := ((le_max_left ..).trans h0).trans hyz
    exact_mod_cast (le_of_sq_le_sq h (by positivity : 0 ≤ (z : ℝ)))
  have hk : 1 ≤ Pprod N w := Nat.pos_of_ne_zero (Pprod_ne_zero _ _)
  have hkR : (1 : ℝ) ≤ Pprod N w := by exact_mod_cast hk
  have hkK : Pprod N w ≤ K := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega : K ≠ 0))
    apply Finset.prod_dvd_prod_of_subset _ _ id
    intro p hp
    obtain ⟨hpw, hpr, hp3, _⟩ := LeanLab.Routes.U1431.mem_Pset.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hp3⟩
  have hkKR : (Pprod N w : ℝ) ≤ K := by exact_mod_cast hkK
  have hred : 1 ≤ y / (Pprod N w : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ (by positivity) hkKR _).trans
      (((le_max_left ..).trans (le_max_right ..)).trans h0)
  have hlogy : b ≤ log y := by
    have h := log_le_log (exp_pos b) (((le_max_right ..).trans (le_max_right ..)).trans h0)
    rwa [log_exp] at h
  have hlogk := log_le_log (by positivity : (0 : ℝ) < Pprod N w) hkKR
  have hη1 : 0 < 1 + η := by linarith
  have hret : (log y / 2) / (1 + η) ≤ log y / 2 - log (Pprod N w : ℝ) := by
    change (2 * (1 + η) / η) * log (K : ℝ) ≤ log y at hlogy
    have h' : (2 * (1 + η) * log (K : ℝ)) ≤ η * log y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hlogy
      simpa [mul_comm] using hlogy
    have h'' := mul_le_mul_of_nonneg_left hlogk (show 0 ≤ 2 * (1 + η) by positivity)
    rw [div_le_iff₀ hη1]
    nlinarith
  have hret0 : 0 ≤ log y / 2 - log (Pprod N w : ℝ) :=
    (div_nonneg (div_nonneg (log_nonneg hy) (by norm_num)) hη1.le).trans hret
  have h := switched_selberg_denominator_lower777 N w z hN he hwz y hy hyz hred
  calc
    _ = ((log y / 2) / (1 + η)) * (1 / (1 + η)) := by
      field_simp [hη1.ne']
    _ ≤ (log y / 2 - log (Pprod N w : ℝ)) * (1 / (1 + η)) :=
      mul_le_mul_of_nonneg_right hret (by positivity)
    _ ≤ (log y / 2 - log (Pprod N w : ℝ)) *
        (LeanLab.ChenExplicit.twinC / (∏ p ∈ cutoff w, factor p)) :=
      mul_le_mul_of_nonneg_left hfrac hret0
    _ ≤ _ := by simpa only [mul_comm] using h

end LeanLab.Cai2002
