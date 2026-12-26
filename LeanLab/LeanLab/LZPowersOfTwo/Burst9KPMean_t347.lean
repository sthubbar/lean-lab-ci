/-
AGY task347: Existence and exact series for the mean value `ν` of `𝔖'(2^d - 1)`.
Paper: P0079 A. Languasco and A. Zaccagnini, "On a Diophantine problem with two primes and
s powers of two", arXiv 0811.3663v2, 2 Apr 2009, page 5, Lemma 1 for `k = 1`, and
A. Khalfalah and J. Pintz, "On the representation of Goldbach numbers by a bounded number of
powers of two", ELAZ 2004, Steiner 2006, pages 129 to 142, Theorem 1 and Theorem 2.
AI wrote this Lean code. Binary Goldbach is OPEN; this file says nothing about it.

This module proves unconditionally that the partial sums `kpF_t347 n = ∑_{1 ≤ d ≤ n} 𝔖'(2^d - 1)`
satisfy `kpF_t347 n / n → kpNu_t347 = ∑'_{q : ℕ} kpH_t347 q / kpEll_t347 q` as `n → ∞`.
-/
import LeanLab.LZPowersOfTwo.Statements

open Real Finset Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst9KPMean

open LeanLab.LZPowersOfTwo

/-- Partial sums `∑_{1 ≤ d ≤ j} 𝔖'(2^d - 1)`, identical to `Burst9Table.kpF`. -/
def kpF_t347 (j : ℕ) : ℝ := ∑ d ∈ Icc 1 j, Sprime (2 ^ d - 1)

/-- Multiplicative divisor weight `h(q) = ∏_{p | q} 1/(p - 2)` for odd squarefree `q ≥ 1`,
and `0` otherwise. -/
def kpH_t347 (q : ℕ) : ℝ :=
  if 1 ≤ q ∧ Odd q ∧ Squarefree q then
    ∏ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 2)
  else 0

/-- Multiplicative order `ℓ(q) = ord_q(2)` in `ZMod q`. -/
def kpEll_t347 (q : ℕ) : ℕ :=
  orderOf (2 : ZMod q)

/-- Exact mean value `ν = ∑' q, h(q) / ℓ(q)` of `𝔖'(2^d - 1)`. -/
def kpNu_t347 : ℝ :=
  ∑' q : ℕ, kpH_t347 q / (kpEll_t347 q : ℝ)

lemma kpH_nonneg_t347 (q : ℕ) : 0 ≤ kpH_t347 q := by
  unfold kpH_t347
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr h.2.1) (even_iff_two_dvd.mpr hp_dvd)
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    positivity
  · exact le_rfl

lemma kpEll_pos_of_odd_t347 {q : ℕ} (hq : Odd q) : 1 ≤ kpEll_t347 q := by
  unfold kpEll_t347
  rcases eq_or_ne q 1 with rfl | hq1
  · have : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this, orderOf_one]
  · have hq0 : q ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hq
    have : NeZero q := ⟨hq0⟩
    have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop
    have hu : (u : ZMod q) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    rw [← hu, orderOf_units]
    exact Nat.pos_of_ne_zero (orderOf_ne_zero_iff.mpr (isOfFinOrder_of_finite u))

lemma dvd_two_pow_sub_one_iff_kpEll_dvd_t347 {q d : ℕ} (_hq : Odd q) :
    q ∣ 2 ^ d - 1 ↔ kpEll_t347 q ∣ d := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [← Nat.modEq_iff_dvd' h1, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.symm

lemma le_two_pow_kpEll_sub_one_t347 {q : ℕ} (hq : Odd q) :
    q ≤ 2 ^ (kpEll_t347 q) - 1 := by
  have hl : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hq
  have hdvd : q ∣ 2 ^ (kpEll_t347 q) - 1 := (dvd_two_pow_sub_one_iff_kpEll_dvd_t347 hq).mpr dvd_rfl
  have hpos : 0 < 2 ^ (kpEll_t347 q) - 1 := by
    have : 2 ≤ 2 ^ (kpEll_t347 q) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (kpEll_t347 q) := Nat.pow_le_pow_right (by norm_num) hl
    omega
  exact Nat.le_of_dvd hpos hdvd

lemma primeFactors_prod_primes_t347 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_p : a.Prime := hs a (mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_p p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_p.ne_zero hprod_ne,
      ha_p.primeFactors, ih hs_p]
    ext x
    simp

lemma squarefree_prod_primes_t347 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_p : a.Prime := hs a (mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

lemma sprime_eq_sum_kpH_t347 {m : ℕ} (hm : Odd m) :
    Sprime m = ∑ q ∈ m.divisors, kpH_t347 q := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hm
  have hfilt : m.primeFactors.filter (fun p => 2 < p) = m.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hp_dvd)
    have := hp_prime.two_le
    omega
  have hstep1 : Sprime m = ∑ s ∈ m.primeFactors.powerset, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
    unfold Sprime
    rw [hfilt]
    have hrewrite : ∀ p ∈ m.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hp_dvd)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp_prime.two_le; omega)
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hp2_ne]
      ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_one_add]
  have hstep2 : ∑ s ∈ m.primeFactors.powerset, (∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2)) =
      ∑ q ∈ m.divisors.filter Squarefree, kpH_t347 q := by
    apply Finset.sum_nbij' (fun s => ∏ p ∈ s, p) (fun q => q.primeFactors)
    · intro s hs
      simp only [mem_powerset, mem_filter, Nat.mem_divisors] at hs ⊢
      have hs_p : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hdvd : (∏ p ∈ s, p) ∣ m :=
        (Finset.prod_dvd_prod_of_subset s m.primeFactors id hs).trans (Nat.prod_primeFactors_dvd m)
      exact ⟨⟨hdvd, hm0⟩, squarefree_prod_primes_t347 s hs_p⟩
    · intro q hq
      simp only [mem_filter, Nat.mem_divisors, mem_powerset] at hq ⊢
      exact Nat.primeFactors_mono hq.1.1 hm0
    · intro s hs
      simp only [mem_powerset] at hs
      exact primeFactors_prod_primes_t347 s (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
    · intro q hq
      simp only [mem_filter, Nat.mem_divisors] at hq
      exact Nat.prod_primeFactors_of_squarefree hq.2
    · intro s hs
      simp only [mem_powerset] at hs
      have hs_p : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hdvd : (∏ p ∈ s, p) ∣ m :=
        (Finset.prod_dvd_prod_of_subset s m.primeFactors id hs).trans (Nat.prod_primeFactors_dvd m)
      have hpos : 1 ≤ ∏ p ∈ s, p := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (hs_p p hp).ne_zero)
      have hodd : Odd (∏ p ∈ s, p) := hm.of_dvd_nat hdvd
      have hsq : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes_t347 s hs_p
      unfold kpH_t347
      rw [if_pos ⟨hpos, hodd, hsq⟩, primeFactors_prod_primes_t347 s hs_p]
  rw [hstep1, hstep2]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnsq
  simp only [mem_filter] at hnsq
  unfold kpH_t347
  exact if_neg (fun h => hnsq ⟨hq, h.2.2⟩)

lemma card_Icc_filter_dvd_t347 (n l : ℕ) (hl : 1 ≤ l) :
    ((Finset.Icc 1 n).filter (fun d => l ∣ d)).card = n / l := by
  have hcard : (Finset.Icc 1 (n / l)).card = n / l := by simp
  rw [← hcard]
  symm
  refine Finset.card_bij (fun k _ => l * k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right l k⟩
    calc l * k ≤ l * (n / l) := Nat.mul_le_mul_left l hk.2
      _ ≤ n := Nat.mul_div_le n l
  · intro k1 _ k2 _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    refine ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩

lemma odd_two_pow_sub_one_t347 {d : ℕ} (hd : 1 ≤ d) : Odd (2 ^ d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine ⟨2 ^ k - 1, ?_⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

lemma kpF_eq_sum_floor_t347 (n : ℕ) :
    kpF_t347 n = ∑ q ∈ Finset.Icc 1 (2 ^ n - 1), kpH_t347 q * ((n / kpEll_t347 q : ℕ) : ℝ) := by
  unfold kpF_t347
  have h1 : ∑ d ∈ Icc 1 n, Sprime (2 ^ d - 1) =
      ∑ d ∈ Icc 1 n, ∑ q ∈ Icc 1 (2 ^ n - 1), if q ∣ 2 ^ d - 1 then kpH_t347 q else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [mem_Icc] at hd
    rw [sprime_eq_sum_kpH_t347 (odd_two_pow_sub_one_t347 hd.1)]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hpos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd.1
      omega
    have hle : 2 ^ d - 1 ≤ 2 ^ n - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd.2) 1
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, (Nat.le_of_dvd hpos hdvd).trans hle⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _hq
  by_cases hodd : Odd q
  · have hl : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hodd
    simp_rw [dvd_two_pow_sub_one_iff_kpEll_dvd_t347 hodd]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_Icc_filter_dvd_t347 n (kpEll_t347 q) hl, mul_comm]
  · have h0 : kpH_t347 q = 0 := by unfold kpH_t347; rw [if_neg (fun h => hodd h.2.1)]
    simp [h0]

lemma kpF_div_eq_tsum_t347 (n : ℕ) :
    kpF_t347 n / (n : ℝ) = ∑' q : ℕ, kpH_t347 q * (((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ)) := by
  rw [kpF_eq_sum_floor_t347, Finset.sum_div]
  symm
  rw [tsum_eq_sum (s := Finset.Icc 1 (2 ^ n - 1))]
  · apply Finset.sum_congr rfl
    intro q _
    ring
  · intro q hq
    simp only [mem_Icc, not_and_or, not_le] at hq
    by_cases hodd : Odd q
    · rcases hq with hq0 | hqgt
      · have : q = 0 := by omega
        subst this
        exact absurd hodd (by decide)
      · have hle : q ≤ 2 ^ (kpEll_t347 q) - 1 := le_two_pow_kpEll_sub_one_t347 hodd
        have hlt : n < kpEll_t347 q := by
          by_contra h
          push_neg at h
          have : 2 ^ (kpEll_t347 q) - 1 ≤ 2 ^ n - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1
          omega
        rw [Nat.div_eq_of_lt hlt]
        simp
    · have h0 : kpH_t347 q = 0 := by unfold kpH_t347; rw [if_neg (fun h => hodd h.2.1)]
      simp [h0]

lemma step_mod6_ineq_t347 (m : ℕ) (hm : 3 ≤ m) :
    ((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3)) * ((6 * (m : ℝ)) / (6 * (m : ℝ) - 1)) ≤
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) ^ ((2 : ℝ) / 5) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x : ℝ := 6 * (m : ℝ) - 3
  have hx15 : 15 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  set t : ℝ := x - 15
  have ht : 0 ≤ t := by linarith
  have hpoly : (x + 1) ^ 5 ≤ (x + 6) * x ^ 4 := by
    have hdiff : (x + 6) * x ^ 4 - (x + 1) ^ 5 =
        t ^ 4 + 50 * t ^ 3 + 890 * t ^ 2 + 6445 * t + 14549 := by
      dsimp [t]; ring
    have : 0 ≤ t ^ 4 + 50 * t ^ 3 + 890 * t ^ 2 + 6445 * t + 14549 := by positivity
    linarith
  have h5 : ((x + 1) / x) ^ 5 ≤ (x + 6) / x := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hxpos]
    nlinarith
  have hratio : (x + 6) / x = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) := by
    dsimp [x]
    have h1 : 6 * (m : ℝ) - 3 ≠ 0 := by linarith
    have h2 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have h1 : (x + 1) / x ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) ^ ((1 : ℝ) / 5) := by
    rw [← hratio]
    have h5' : (((x + 1) / x) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) ≤ ((x + 6) / x) ^ ((1 : ℝ) / 5) := by
      apply Real.rpow_le_rpow (by positivity)
      · exact_mod_cast h5
      · positivity
    rw [← Real.rpow_mul (by positivity)] at h5'
    norm_num at h5'
    exact h5'
  have h2 : (6 * (m : ℝ)) / (6 * (m : ℝ) - 1) ≤ (x + 1) / x := by
    dsimp [x]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsq : ((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3)) * ((6 * (m : ℝ)) / (6 * (m : ℝ) - 1)) ≤
      ((x + 1) / x) ^ 2 := by
    have hx1 : (6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3) = (x + 1) / x := by dsimp [x]; ring
    rw [hx1, sq]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3)) * ((6 * (m : ℝ)) / (6 * (m : ℝ) - 1))
      ≤ ((x + 1) / x) ^ 2 := hsq
    _ ≤ (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) ^ ((1 : ℝ) / 5)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
    _ = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num

lemma finset_one_le_prod_t347 {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma finset_prod_le_prod_t347 {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    apply mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi)))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

lemma prod_le_prod_of_subset_one_le_t347 {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hst hi)))
  have hsd : 1 ≤ ∏ i ∈ t \ s, f i :=
    finset_one_le_prod_t347 (t \ s) (fun i hi => hf i (Finset.sdiff_subset hi))
  nlinarith

lemma prod_sprime_small_le_t347 (N : ℕ) :
    ∏ p ∈ N.primeFactors.filter (fun p => 3 ≤ p ∧ p ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      (128 : ℝ) / 33 := by
  have hsub : N.primeFactors.filter (fun p => 3 ≤ p ∧ p ≤ 16) ⊆ ({3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    simp only [mem_filter, Nat.mem_primeFactors] at hp
    have hp_prime := hp.1.1
    have h1 : 3 ≤ p := hp.2.1
    have h2 : p ≤ 16 := hp.2.2
    interval_cases p <;> first | simp | (exfalso; revert hp_prime; decide)
  calc ∏ p ∈ N.primeFactors.filter (fun p => 3 ≤ p ∧ p ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        apply prod_le_prod_of_subset_one_le_t347 hsub
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    _ = (128 : ℝ) / 33 := by norm_num

lemma prod_telescope_odd_t347 (K : ℕ) (hK : 3 ≤ K) :
    ∏ m ∈ Icc 3 K, ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) = (2 * (K : ℝ) + 1) / 5 := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show Icc 3 (k + 1) = insert (k + 1) (Icc 3 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [Finset.prod_insert (by simp only [mem_Icc]; omega), ih]
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
    field_simp [hne]

lemma finset_prod_rpow_t347 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma prod_sprime_mid_le_t347 (N B : ℕ) (hB : 1 ≤ B) :
    ∏ p ∈ N.primeFactors.filter (fun p => 17 ≤ p ∧ p ≤ B + 2), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      (B : ℝ) ^ ((2 : ℝ) / 5) := by
  by_cases hB15 : B < 15
  · have hemp : N.primeFactors.filter (fun p => 17 ≤ p ∧ p ≤ B + 2) = ∅ := by
      ext p; simp only [mem_filter, notMem_empty, iff_false]; intro h; omega
    rw [hemp, Finset.prod_empty]
    exact Real.one_le_rpow (by exact_mod_cast hB) (by positivity)
  · push_neg at hB15
    set K : ℕ := (B + 3) / 6 + 1
    have hK3 : 3 ≤ K := by omega
    let S : Finset ℕ := (Icc 3 K).biUnion (fun m => {6 * m - 1, 6 * m + 1})
    have hsub : N.primeFactors.filter (fun p => 17 ≤ p ∧ p ≤ B + 2) ⊆ S := by
      intro p hp
      simp only [mem_filter, Nat.mem_primeFactors] at hp
      have hp_prime := hp.1.1
      have hne2 : p ≠ 2 := by omega
      have hne3 : p ≠ 3 := by omega
      have h2 : ¬ 2 ∣ p := fun h => hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h).symm
      have h3 : ¬ 3 ∣ p := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h).symm
      have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
      simp only [S, mem_biUnion, mem_Icc, mem_insert, mem_singleton]
      rcases hmod with h1 | h5
      · refine ⟨p / 6, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
      · refine ⟨p / 6 + 1, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
    have hS_prod : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        ∏ m ∈ Icc 3 K, (((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3)) * ((6 * (m : ℝ)) / (6 * (m : ℝ) - 1))) := by
      dsimp [S]
      rw [Finset.prod_biUnion]
      · apply Finset.prod_congr rfl
        intro m hm
        simp only [mem_Icc] at hm
        have hne : 6 * m - 1 ≠ 6 * m + 1 := by omega
        rw [Finset.prod_pair hne]
        have hm1 : 1 ≤ 6 * m := by omega
        push_cast [Nat.cast_sub hm1]
        ring
      · intro m1 hm1 m2 hm2 hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1 hx2
        simp only [mem_Icc] at hm1 hm2
        omega
    calc ∏ p ∈ N.primeFactors.filter (fun p => 17 ≤ p ∧ p ≤ B + 2), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
          apply prod_le_prod_of_subset_one_le_t347 hsub
          intro p hp
          simp only [S, mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hp
          rcases hp with ⟨m, hm, rfl | rfl⟩
          · have hp3 : (3 : ℝ) ≤ ((6 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 6 * m - 1 by omega)
            rw [one_le_div (by linarith)]; linarith
          · have hp3 : (3 : ℝ) ≤ ((6 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 6 * m + 1 by omega)
            rw [one_le_div (by linarith)]; linarith
      _ = ∏ m ∈ Icc 3 K, (((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 3)) * ((6 * (m : ℝ)) / (6 * (m : ℝ) - 1))) := hS_prod
      _ ≤ ∏ m ∈ Icc 3 K, ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)) ^ ((2 : ℝ) / 5) := by
          apply finset_prod_le_prod_t347
          · intro m hm
            simp only [mem_Icc] at hm
            have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
            have : (0 : ℝ) < 6 * (m : ℝ) - 3 := by linarith
            have : (0 : ℝ) < 6 * (m : ℝ) - 1 := by linarith
            positivity
          · intro m hm
            simp only [mem_Icc] at hm
            exact step_mod6_ineq_t347 m hm.1
      _ = (∏ m ∈ Icc 3 K, ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1))) ^ ((2 : ℝ) / 5) := by
          rw [finset_prod_rpow_t347]
          intro m hm
          simp only [mem_Icc] at hm
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
          have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
          positivity
      _ = ((2 * (K : ℝ) + 1) / 5) ^ ((2 : ℝ) / 5) := by
          rw [prod_telescope_odd_t347 K hK3]
      _ ≤ (B : ℝ) ^ ((2 : ℝ) / 5) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          have hK_le : 6 * (K - 1) ≤ B + 3 := Nat.mul_div_le (B + 3) 6
          have hK_bound : 2 * K + 1 ≤ 5 * B := by omega
          have hKR : (2 * (K : ℝ) + 1) ≤ 5 * (B : ℝ) := by exact_mod_cast hK_bound
          linarith

lemma prod_sprime_large_le_t347 (N B : ℕ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hNB : N ≤ 2 ^ B) :
    ∏ p ∈ N.primeFactors.filter (fun p => B + 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      Real.exp 1 := by
  set F := N.primeFactors.filter (fun p => B + 2 < p)
  have hr : F.card ≤ B := by
    have hpow : 2 ^ F.card ≤ N := by
      calc 2 ^ F.card = ∏ _p ∈ F, 2 := by simp
        _ ≤ ∏ p ∈ F, p := by
            apply Finset.prod_le_prod'
            intro p hp
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).two_le
        _ ≤ N := by
            have hdvd : (∏ p ∈ F, p) ∣ N :=
              (Finset.prod_dvd_prod_of_subset F N.primeFactors id (Finset.filter_subset _ _)).trans
                (Nat.prod_primeFactors_dvd N)
            exact Nat.le_of_dvd hN hdvd
    have h2 : 2 ^ F.card ≤ 2 ^ B := hpow.trans hNB
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  calc ∏ p ∈ F, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ F, Real.exp (1 / (B : ℝ)) := by
        apply finset_prod_le_prod_t347
        · intro p hp
          have hpB : B + 2 < p := (Finset.mem_filter.mp hp).2
          have : (B : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hpB
          have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          positivity
        · intro p hp
          have hpB : B + 2 < p := (Finset.mem_filter.mp hp).2
          have hpBR : (B : ℝ) < (p : ℝ) - 2 := by
            have : (B : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hpB
            linarith
          have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
            have : (p : ℝ) - 2 ≠ 0 := by linarith
            field_simp; ring
          rw [heq]
          calc 1 / ((p : ℝ) - 2) + 1 ≤ 1 / (B : ℝ) + 1 :=
                add_le_add_right (one_div_le_one_div_of_le hBpos hpBR.le) 1
            _ ≤ Real.exp (1 / (B : ℝ)) := Real.add_one_le_exp _
    _ = Real.exp ((F.card : ℝ) / (B : ℝ)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
        congr 1; ring
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [div_le_one hBpos]
        exact_mod_cast hr

lemma sprime_le_of_le_two_pow_t347 {N B : ℕ} (hN : Odd N) (hB : 1 ≤ B) (hNB : N ≤ 2 ^ B) :
    Sprime N ≤ 11 * (B : ℝ) ^ ((2 : ℝ) / 5) := by
  have hNpos : 1 ≤ N := by
    rcases hN with ⟨k, rfl⟩; omega
  have hfilt : N.primeFactors.filter (fun p => 2 < p) = N.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hp_dvd)
    have := hp_prime.two_le; omega
  set S1 := N.primeFactors.filter (fun p => 3 ≤ p ∧ p ≤ 16)
  set S2 := N.primeFactors.filter (fun p => 17 ≤ p ∧ p ≤ B + 2)
  set S3 := N.primeFactors.filter (fun p => max 16 (B + 2) < p)
  have hpart : N.primeFactors = S1 ∪ (S2 ∪ S3) := by
    ext p
    simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · intro hp
      have hp3 : 3 ≤ p := by
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := by
          rintro rfl; exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hp_dvd)
        have := hp_prime.two_le; omega
      by_cases h1 : p ≤ 16
      · exact Or.inl ⟨hp, hp3, h1⟩
      · by_cases h2 : p ≤ B + 2
        · exact Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S2 S3 := by
    simp only [S2, S3, Finset.disjoint_left, mem_filter]; intro p h1 h2; omega
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    simp only [S1, S2, S3, Finset.disjoint_left, mem_union, mem_filter]
    intro p h1 h2; rcases h2 with h2 | h2 <;> omega
  have hS : Sprime N =
      (∏ p ∈ S1, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      ((∏ p ∈ S2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
       (∏ p ∈ S3, ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold Sprime
    rw [hfilt, hpart, Finset.prod_union hd1, Finset.prod_union hd12]
  have hp1_nn : 0 ≤ ∏ p ∈ S1, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg; intro p hp
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hp2_nn : 0 ≤ ∏ p ∈ S2, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg; intro p hp
    have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hp3_nn : 0 ≤ ∏ p ∈ S3, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg; intro p hp
    have hpB : B + 2 < p := lt_of_le_of_lt (le_max_right 16 (B + 2)) (Finset.mem_filter.mp hp).2
    have : (B : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hpB
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hb1 := prod_sprime_small_le_t347 N
  have hb2 := prod_sprime_mid_le_t347 N B hB
  have hb3 : ∏ p ∈ S3, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp 1 := by
    have hS3sub : S3 ⊆ N.primeFactors.filter (fun p => B + 2 < p) := by
      intro p hp
      simp only [S3, mem_filter] at hp ⊢
      exact ⟨hp.1, lt_of_le_of_lt (le_max_right 16 (B + 2)) hp.2⟩
    refine (prod_le_prod_of_subset_one_le_t347 hS3sub ?_).trans (prod_sprime_large_le_t347 N B hB hNpos hNB)
    intro p hp
    have hpB : B + 2 < p := (Finset.mem_filter.mp hp).2
    have : (B : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hpB
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [one_le_div (by linarith)]; linarith
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [hS]
  calc (∏ p ∈ S1, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        ((∏ p ∈ S2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
         (∏ p ∈ S3, ((p : ℝ) - 1) / ((p : ℝ) - 2)))
      ≤ ((128 : ℝ) / 33) * ((B : ℝ) ^ ((2 : ℝ) / 5) * Real.exp 1) := by
        apply mul_le_mul hb1 (mul_le_mul hb2 hb3 hp3_nn (by positivity))
          (mul_nonneg hp2_nn hp3_nn) (by positivity)
    _ ≤ ((128 : ℝ) / 33) * ((B : ℝ) ^ ((2 : ℝ) / 5) * 2.72) := by
        gcongr
    _ ≤ 11 * (B : ℝ) ^ ((2 : ℝ) / 5) := by
        have : (0 : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) / 5) := by positivity
        nlinarith

lemma sum_kpH_ell_le_t347 (M : ℕ) (hM : 1 ≤ M) :
    ∑ q ∈ (Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M), kpH_t347 q ≤
      11 * (M : ℝ) ^ ((4 : ℝ) / 5) := by
  set P : ℕ := ∏ m ∈ Icc 1 M, (2 ^ m - 1)
  have hP_odd : Odd P := by
    have : ∀ s : Finset ℕ, (∀ m ∈ s, Odd (2 ^ m - 1)) → Odd (∏ m ∈ s, (2 ^ m - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact odd_one
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha]
        exact (h a (mem_insert_self a s)).mul (ih (fun m hm => h m (mem_insert_of_mem hm)))
    exact this (Icc 1 M) (fun m hm => odd_two_pow_sub_one_t347 (Finset.mem_Icc.mp hm).1)
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hP_odd; exact (by decide : ¬ Odd 0) hP_odd
  have hP_le : P ≤ 2 ^ (M ^ 2) := by
    calc P = ∏ m ∈ Icc 1 M, (2 ^ m - 1) := rfl
      _ ≤ ∏ m ∈ Icc 1 M, 2 ^ m := Finset.prod_le_prod' (fun m _ => Nat.sub_le _ _)
      _ = 2 ^ (∑ m ∈ Icc 1 M, m) := Finset.prod_pow_eq_pow_sum (Icc 1 M) id 2
      _ ≤ 2 ^ (M ^ 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc ∑ m ∈ Icc 1 M, m ≤ ∑ _m ∈ Icc 1 M, M :=
                Finset.sum_le_sum (fun m hm => (Finset.mem_Icc.mp hm).2)
            _ = M * M := by simp
            _ = M ^ 2 := by ring
  have hsub : ((Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M)).filter Odd ⊆
      P.divisors := by
    intro q hq
    simp only [mem_filter, mem_Icc, Nat.mem_divisors] at hq ⊢
    refine ⟨?_, hP0⟩
    have hl_pos : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hq.2
    have hdvd1 : q ∣ 2 ^ (kpEll_t347 q) - 1 := (dvd_two_pow_sub_one_iff_kpEll_dvd_t347 hq.2).mpr dvd_rfl
    have hmem : kpEll_t347 q ∈ Icc 1 M := Finset.mem_Icc.mpr ⟨hl_pos, hq.1.2⟩
    exact hdvd1.trans (Finset.dvd_prod_of_mem (fun m => 2 ^ m - 1) hmem)
  have hodd_eq : ∑ q ∈ (Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M), kpH_t347 q =
      ∑ q ∈ ((Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M)).filter Odd, kpH_t347 q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hno
    have hno' : ¬ Odd q := fun ho => hno (Finset.mem_filter.mpr ⟨hq, ho⟩)
    unfold kpH_t347
    exact if_neg (fun h => hno' h.2.1)
  rw [hodd_eq]
  calc ∑ q ∈ ((Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M)).filter Odd, kpH_t347 q
      ≤ ∑ q ∈ P.divisors, kpH_t347 q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => kpH_nonneg_t347 q)
    _ = Sprime P := (sprime_eq_sum_kpH_t347 hP_odd).symm
    _ ≤ 11 * ((M ^ 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) :=
        sprime_le_of_le_two_pow_t347 hP_odd (by nlinarith) hP_le
    _ = 11 * (M : ℝ) ^ ((4 : ℝ) / 5) := by
        push_cast
        rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul (by positivity)]
        norm_num

lemma summable_kpH_div_kpEll_t347 :
    Summable (fun q : ℕ => kpH_t347 q / (kpEll_t347 q : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 5)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1r : 0 < 1 - r := by linarith
  apply summable_of_sum_le (c := 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) / (1 - r))
  · intro q; exact div_nonneg (kpH_nonneg_t347 q) (Nat.cast_nonneg _)
  · intro F
    set K : ℕ := F.sup kpEll_t347 + 1
    have hK_bound : ∀ q ∈ F, kpEll_t347 q < 2 ^ K := by
      intro q hq
      have h1 : kpEll_t347 q ≤ F.sup kpEll_t347 := Finset.le_sup hq
      have h2 : K < 2 ^ K := Nat.lt_two_pow_self
      omega
    have hF_odd : ∑ q ∈ F, kpH_t347 q / (kpEll_t347 q : ℝ) =
        ∑ q ∈ F.filter Odd, kpH_t347 q / (kpEll_t347 q : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hno
      simp only [mem_filter] at hno
      have h0 : kpH_t347 q = 0 := by unfold kpH_t347; rw [if_neg (fun h => hno ⟨hq, h.2.1⟩)]
      simp [h0]
    rw [hF_odd]
    have hshell_cov : F.filter Odd ⊆
        (range K).biUnion (fun k => (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1))) := by
      intro q hq
      simp only [mem_filter] at hq
      have hl_pos : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hq.2
      have hl_lt : kpEll_t347 q < 2 ^ K := hK_bound q hq.1
      set k := Nat.log 2 (kpEll_t347 q)
      have hk_le : 2 ^ k ≤ kpEll_t347 q := Nat.pow_log_le_self 2 (by omega)
      have hk_lt : kpEll_t347 q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hk_K : k < K := by
        by_contra h
        push_neg at h
        have : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
        omega
      simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨k, hk_K, ⟨hq.1, hq.2⟩, hk_le, hk_lt⟩
    calc ∑ q ∈ F.filter Odd, kpH_t347 q / (kpEll_t347 q : ℝ)
        ≤ ∑ k ∈ range K, ∑ q ∈ (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1)),
            kpH_t347 q / (kpEll_t347 q : ℝ) := by
          calc ∑ q ∈ F.filter Odd, kpH_t347 q / (kpEll_t347 q : ℝ)
              ≤ ∑ q ∈ (range K).biUnion (fun k => (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1))),
                  kpH_t347 q / (kpEll_t347 q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hshell_cov
                  (fun q _ _ => div_nonneg (kpH_nonneg_t347 q) (Nat.cast_nonneg _))
            _ = _ := by
                rw [Finset.sum_biUnion]
                intro k1 _ k2 _ hne
                simp only [Finset.disjoint_left, mem_filter]
                intro q h1 h2
                rcases lt_or_gt_of_ne hne with h | h
                · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
      _ ≤ ∑ k ∈ range K, 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) * r ^ k := by
          apply Finset.sum_le_sum
          intro k _
          set M := 2 ^ (k + 1)
          have hM1 : 1 ≤ M := Nat.one_le_two_pow
          have hsubM : (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1)) ⊆
              (Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M) := by
            intro q hq
            simp only [mem_filter, mem_Icc] at hq ⊢
            have hq1 : 1 ≤ q := by rcases hq.1.2 with ⟨t, rfl⟩; omega
            have hqle : q ≤ 2 ^ M - 1 :=
              (le_two_pow_kpEll_sub_one_t347 hq.1.2).trans
                (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hq.2.2.le) 1)
            exact ⟨⟨hq1, hqle⟩, hq.2.2.le⟩
          calc ∑ q ∈ (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1)),
                  kpH_t347 q / (kpEll_t347 q : ℝ)
              ≤ ∑ q ∈ (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1)),
                  kpH_t347 q / ((2 ^ k : ℕ) : ℝ) := by
                apply Finset.sum_le_sum
                intro q hq
                simp only [mem_filter] at hq
                apply div_le_div_of_nonneg_left (kpH_nonneg_t347 q) (by positivity)
                exact_mod_cast hq.2.1
            _ = (∑ q ∈ (F.filter Odd).filter (fun q => 2 ^ k ≤ kpEll_t347 q ∧ kpEll_t347 q < 2 ^ (k + 1)),
                  kpH_t347 q) / ((2 ^ k : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
            _ ≤ (∑ q ∈ (Finset.Icc 1 (2 ^ M - 1)).filter (fun q => kpEll_t347 q ≤ M),
                  kpH_t347 q) / ((2 ^ k : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun q _ _ => kpH_nonneg_t347 q)
            _ ≤ (11 * (M : ℝ) ^ ((4 : ℝ) / 5)) / ((2 ^ k : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_right (sum_kpH_ell_le_t347 M hM1) (by positivity)
            _ = 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) * r ^ k := by
                dsimp [M, r]
                push_cast
                rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 5)) k, ← Real.rpow_mul (by positivity),
                  mul_div_assoc, mul_assoc]
                congr 1
                rw [mul_comm ((2 : ℝ) ^ ((k : ℝ) * (4 / 5))), mul_div_assoc,
                  ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
                congr 2
                ring
      _ = 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) * ∑ k ∈ range K, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← tsum_geometric_of_lt_one hr_pos.le hr_lt]
          exact (summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (range K)
            (fun k _ => pow_nonneg hr_pos.le k)
      _ = 11 * (2 : ℝ) ^ ((4 : ℝ) / 5) / (1 - r) := by ring

lemma kpF_div_tendsto_kpNu_t347 :
    Tendsto (fun n : ℕ => kpF_t347 n / (n : ℝ)) atTop (nhds kpNu_t347) := by
  have htsum : Tendsto (fun n : ℕ => ∑' q : ℕ, kpH_t347 q * (((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ)))
      atTop (nhds kpNu_t347) := by
    unfold kpNu_t347
    have hlim : ∀ q : ℕ, Tendsto (fun n : ℕ => kpH_t347 q * (((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ)))
        atTop (nhds (kpH_t347 q / (kpEll_t347 q : ℝ))) := by
      intro q
      by_cases hodd : Odd q
      · have hl : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hodd
        have hlR : (0 : ℝ) < (kpEll_t347 q : ℝ) := by exact_mod_cast hl
        have hratio : Tendsto (fun n : ℕ => ((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ))
            atTop (nhds (1 / (kpEll_t347 q : ℝ))) := by
          have hlow : Tendsto (fun n : ℕ => 1 / (kpEll_t347 q : ℝ) - 1 / (n : ℝ))
              atTop (nhds (1 / (kpEll_t347 q : ℝ) - 0)) :=
            tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
          rw [sub_zero] at hlow
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hdiv : n < (n / kpEll_t347 q + 1) * kpEll_t347 q := by
              have := Nat.div_add_mod n (kpEll_t347 q)
              have := Nat.mod_lt n hl
              nlinarith
            have hdivR : (n : ℝ) < (((n / kpEll_t347 q : ℕ) : ℝ) + 1) * (kpEll_t347 q : ℝ) := by
              exact_mod_cast hdiv
            rw [sub_le_iff_le_add, div_le_iff₀ hlR]
            have : (((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ)) * (kpEll_t347 q : ℝ) =
                ((((n / kpEll_t347 q : ℕ) : ℝ) + 1) * (kpEll_t347 q : ℝ)) / (n : ℝ) := by ring
            rw [this, le_div_iff₀ hnR]
            linarith
          · filter_upwards [eventually_ge_atTop 1] with n hn
            have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hdiv : (n / kpEll_t347 q) * kpEll_t347 q ≤ n := Nat.div_mul_le_self n _
            have hdivR : ((n / kpEll_t347 q : ℕ) : ℝ) * (kpEll_t347 q : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hdiv
            rw [div_le_div_iff₀ hnR hlR]
            linarith
        simpa [div_eq_mul_inv] using hratio.const_mul (kpH_t347 q)
      · have h0 : kpH_t347 q = 0 := by unfold kpH_t347; rw [if_neg (fun h => hodd h.2.1)]
        simp [h0]
    refine tendsto_tsum_of_dominated_convergence summable_kpH_div_kpEll_t347 hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kpH_nonneg_t347 q) (by positivity))]
    by_cases hodd : Odd q
    · have hl : 1 ≤ kpEll_t347 q := kpEll_pos_of_odd_t347 hodd
      have hlR : (0 : ℝ) < (kpEll_t347 q : ℝ) := by exact_mod_cast hl
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hdivR : ((n / kpEll_t347 q : ℕ) : ℝ) * (kpEll_t347 q : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (kpEll_t347 q)
      have hrat : ((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (kpEll_t347 q : ℝ) := by
        rw [div_le_div_iff₀ hnR hlR]; linarith
      calc kpH_t347 q * (((n / kpEll_t347 q : ℕ) : ℝ) / (n : ℝ))
          ≤ kpH_t347 q * (1 / (kpEll_t347 q : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat (kpH_nonneg_t347 q)
        _ = kpH_t347 q / (kpEll_t347 q : ℝ) := by ring
    · have h0 : kpH_t347 q = 0 := by unfold kpH_t347; rw [if_neg (fun h => hodd h.2.1)]
      simp [h0]
  apply htsum.congr'
  filter_upwards [eventually_ge_atTop 1] with n _hn
  exact (kpF_div_eq_tsum_t347 n).symm

/-- Existence of the mean value `ν = kpNu_t347` of `𝔖'(2^d - 1)` (the analytic part of
Khalfalah and Pintz [10], Theorem 1 and Theorem 2 for `k = 1`). PROVED unconditionally. -/
theorem kp_mean_exists_t347 :
    ∃ ν : ℝ, Tendsto (fun n : ℕ => kpF_t347 n / n) atTop (nhds ν) :=
  ⟨kpNu_t347, kpF_div_tendsto_kpNu_t347⟩

end LeanLab.LZPowersOfTwo.Burst9KPMean
