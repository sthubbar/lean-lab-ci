import Mathlib

/-!
# Reciprocal certificate for Erdős Problem 273

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

For an even least common multiple, use its half as the search variable. The first sum counts
reciprocals of half-moduli whose corresponding prime successors are eligible. The second sum
includes every positive divisor. The latter controls the increase when more factors are appended.
-/

namespace LeanLab.OpenProblems.ReciprocalCertificate

open Finset
open scoped Pointwise

def primePredecessorWeight (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors.filter (fun d => 2 ≤ d ∧ (2 * d + 1).Prime), (1 : ℚ) / d

def divisorWeight (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (1 : ℚ) / d

private theorem eligible_even {d : ℕ} (hp : (d + 1).Prime) (hd : 4 ≤ d) : 2 ∣ d := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  omega

theorem reciprocal_zero_of_odd {L : ℕ} (hL : ¬ 2 ∣ L) :
    (∑ d ∈ L.divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hdvd, hp, hmin⟩ := Finset.mem_filter.mp hd
  exact (hL ((eligible_even hp hmin).trans (Nat.dvd_of_mem_divisors hdvd))).elim

theorem reciprocal_double (n : ℕ) :
    (∑ d ∈ (2 * n).divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) =
      primePredecessorWeight n / 2 := by
  let double : ℕ ↪ ℕ := ⟨fun d => 2 * d, by intro a b h; simp at h; omega⟩
  have hindices :
      (n.divisors.filter (fun d => 2 ≤ d ∧ (2 * d + 1).Prime)).map double =
        (2 * n).divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d) := by
    ext d
    simp only [Finset.mem_map, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨e, ⟨⟨he, hn⟩, he2, hp⟩, rfl⟩
      change ((2 * e ∣ 2 * n) ∧ 2 * n ≠ 0) ∧ (2 * e + 1).Prime ∧ 4 ≤ 2 * e
      exact ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, hp, by omega⟩
    · rintro ⟨⟨hd, hn⟩, hp, hmin⟩
      obtain ⟨e, rfl⟩ := eligible_even hp hmin
      exact ⟨e, ⟨⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd, by omega⟩,
        by omega, hp⟩, rfl⟩
  rw [← hindices, Finset.sum_map, primePredecessorWeight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  change (1 : ℚ) / (↑(2 * d) : ℚ) = (1 / (d : ℚ)) / 2
  push_cast
  rw [div_div, mul_comm (d : ℚ)]

private theorem divisorWeight_nonneg (n : ℕ) : 0 ≤ divisorWeight n :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem divisorWeight_mul_le (a b : ℕ) :
    divisorWeight (a * b) ≤ divisorWeight a * divisorWeight b := by
  have hprod : (a * b).divisors = a.divisors * b.divisors := Nat.divisors_mul a b
  rw [divisorWeight, hprod, Finset.mul_def]
  calc
    _ ≤ ∑ d ∈ a.divisors ×ˢ b.divisors, (1 : ℚ) / ((d.1 * d.2 : ℕ) : ℚ) :=
      Finset.sum_image_le_of_nonneg (g := fun d : ℕ × ℕ => d.1 * d.2)
        (f := fun d : ℕ => (1 : ℚ) / d) (fun _ _ => by positivity)
    _ = _ := by
      rw [Finset.sum_product, divisorWeight, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [divisorWeight, Finset.mul_sum]
      simp [one_div, mul_comm]

private theorem divisorWeight_list_le {p : ℕ} (hp : 0 < p) {ps : List ℕ}
    (hps : ∀ q ∈ ps, q.Prime ∧ p ≤ q) :
    divisorWeight ps.prod ≤ ((p + 1 : ℕ) / (p : ℚ)) ^ ps.length := by
  induction ps with
  | nil => simp [divisorWeight]
  | cons q qs ih =>
    have hq := hps q (by simp)
    have ht := ih (fun r hr => hps r (by simp [hr]))
    have hqWeight : divisorWeight q ≤ ((p + 1 : ℕ) / (p : ℚ)) := by
      rw [divisorWeight, hq.1.divisors, Finset.sum_insert (by simpa using hq.1.ne_one.symm),
        Finset.sum_singleton]
      push_cast
      rw [add_div, div_self (by positivity : (p : ℚ) ≠ 0)]
      have hp' : (0 : ℚ) < p := by positivity
      have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hq.2
      simpa using (one_div_le_one_div_of_le hp' hpq')
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact (divisorWeight_mul_le q qs.prod).trans
      (mul_le_mul hqWeight ht (divisorWeight_nonneg _) (by positivity))

theorem divisorWeight_le_of_prime_lower_bound {p r B : ℕ} (hp : 1 < p)
    (hr : r ≠ 0) (hrB : r ≤ B)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) :
    divisorWeight r ≤ ((p + 1 : ℕ) / (p : ℚ)) ^ Nat.log p B := by
  have hprod := Nat.prod_primeFactorsList hr
  have hps : ∀ q ∈ r.primeFactorsList, q.Prime ∧ p ≤ q := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactorsList hq
    exact ⟨hprime, hrough q hprime (hprod ▸ List.dvd_prod hq)⟩
  have hpows : p ^ r.primeFactorsList.length ≤ r := by
    calc
      _ = (r.primeFactorsList.map (fun _ => p)).prod := by simp
      _ ≤ r.primeFactorsList.prod := by
        have : ∀ (ps : List ℕ), (∀ q ∈ ps, p ≤ q) →
            (ps.map (fun _ => p)).prod ≤ ps.prod := by
          intro ps h
          induction ps with
          | nil => rfl
          | cons q qs ih =>
            simp only [List.map_cons, List.prod_cons]
            exact Nat.mul_le_mul (h q (by simp)) (ih (fun q' hq' => h q' (by simp [hq'])))
        exact this _ (fun q hq => (hps q hq).2)
      _ = _ := hprod
  have hlog := Nat.le_log_of_pow_le hp (hpows.trans hrB)
  have hbase : (1 : ℚ) ≤ ((p + 1 : ℕ) / (p : ℚ)) := by
    apply (le_div_iff₀ (by positivity)).2
    push_cast
    linarith
  exact (hprod ▸ divisorWeight_list_le (by omega) hps).trans (pow_le_pow_right₀ hbase hlog)

private theorem prime_weight_add_tail_le {a b : ℕ} (hb : b ≠ 0) :
    primePredecessorWeight (a * b) ≤ primePredecessorWeight a +
      divisorWeight a * (divisorWeight b - 1) := by
  by_cases ha : a = 0
  · simp [ha, primePredecessorWeight, divisorWeight]
  let P := fun d : ℕ => 2 ≤ d ∧ (2 * d + 1).Prime
  let w := fun d : ℕ => (1 : ℚ) / d
  have hsub : a.divisors ⊆ (a * b).divisors :=
    Nat.divisors_subset_of_dvd (mul_ne_zero ha hb) (dvd_mul_right a b)
  have hpartition := Finset.sum_sdiff (f := w) hsub
  have hpartPrime := Finset.sum_sdiff (f := w) (Finset.filter_subset_filter P hsub)
  have htail :
      (a * b).divisors.filter P \ a.divisors.filter P ⊆ (a * b).divisors \ a.divisors := by
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hd ⊢
    exact ⟨hd.1.1, fun ha' => hd.2 ⟨ha', hd.1.2⟩⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg htail (f := w) (fun _ _ _ => by positivity)
  have hmul := divisorWeight_mul_le a b
  change (∑ d ∈ (a * b).divisors, w d) ≤
    (∑ d ∈ a.divisors, w d) * divisorWeight b at hmul
  change (∑ d ∈ (a * b).divisors.filter P, w d) ≤
    (∑ d ∈ a.divisors.filter P, w d) + (∑ d ∈ a.divisors, w d) * (divisorWeight b - 1)
  rw [mul_sub, mul_one]
  linarith only [hpartition, hpartPrime, hle, hmul]

/-- The primes through 251. The last entry provides the final cutoff for the factor search. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private theorem prime_mem_small (q : ℕ) (hq : q < 252) (hp : q.Prime) : q ∈ smallPrimes := by
  have hcheck : ∀ i : Fin 252, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel
  exact hcheck ⟨q, hq⟩ hp

private theorem smallPrimes_le : ∀ q ∈ smallPrimes, q ≤ 251 := by decide +kernel

private def smallPrimeProduct : ℕ :=
  64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private theorem smallPrimeProduct_eq : smallPrimeProduct = smallPrimes.prod := by decide +kernel

/-- The test includes every eligible half-modulus. It discards larger successors with a small
prime divisor by taking a gcd with one fixed product. -/
def passesPrimeTest (d : ℕ) : Bool :=
  decide (2 ≤ d) && (if 2 * d + 1 ≤ 251 then smallPrimes.contains (2 * d + 1)
    else Nat.gcd (2 * d + 1) smallPrimeProduct == 1)

theorem passesPrimeTest_of_prime {d : ℕ} (hd : 2 ≤ d) (hp : (2 * d + 1).Prime) :
    passesPrimeTest d = true := by
  unfold passesPrimeTest
  simp only [hd, decide_true, Bool.true_and]
  split
  · rename_i h
    exact List.contains_iff_mem.mpr (prime_mem_small _ (by omega) hp)
  · rename_i h
    apply beq_iff_eq.mpr
    rw [smallPrimeProduct_eq]
    apply hp.coprime_iff_not_dvd.mpr
    intro hdvd
    have hfactor : ∀ ps : List ℕ, (2 * d + 1) ∣ ps.prod → ∃ q ∈ ps, (2 * d + 1) ∣ q := by
      intro ps hdvd'
      induction ps with
      | nil => exact (hp.ne_one (Nat.dvd_one.mp hdvd')).elim
      | cons q qs ih =>
        rcases hp.dvd_mul.mp hdvd' with hq | hqs
        · exact ⟨q, by simp, hq⟩
        · obtain ⟨q', hq', hq'd⟩ := ih hqs
          exact ⟨q', by simp [hq'], hq'd⟩
    obtain ⟨q, hq, hqd⟩ := hfactor smallPrimes hdvd
    have hqpos : 0 < q := by
      have : ∀ q ∈ smallPrimes, 0 < q := by decide +kernel
      exact this q hq
    have hqle := smallPrimes_le q hq
    have := Nat.le_of_dvd hqpos hqd
    omega

private theorem sum_toFinset_le_sum_map (f : ℕ → ℕ) (ds : List ℕ) :
    (∑ d ∈ ds.toFinset, f d) ≤ (ds.map f).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hd : d ∈ ds.toFinset
    · rw [Finset.insert_eq_of_mem hd]
      omega
    · rw [Finset.sum_insert hd]
      exact Nat.add_le_add_left ih _

private theorem reciprocal_sum_eq_scaled {n : ℕ} (hn : 0 < n) {s : Finset ℕ}
    (hs : s ⊆ n.divisors) :
    (∑ d ∈ s, (1 : ℚ) / d) = ((∑ d ∈ s, n / d : ℕ) : ℚ) / n := by
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd := Nat.dvd_of_mem_divisors (hs hd)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdvd hn).ne'
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hcast : (↑(n / d : ℕ) : ℚ) * d = n := by exact_mod_cast Nat.div_mul_cancel hdvd
  exact (div_eq_div_iff hd0 hn0).2 (by simpa [mul_comm] using hcast.symm)

def predecessorScore (n : ℕ) (ds : List ℕ) : ℕ :=
  ((ds.filter passesPrimeTest).map fun d => n / d).sum

private theorem predecessorWeight_le_score {n : ℕ} (hn : 0 < n) {ds : List ℕ}
    (hds : ∀ d : ℕ, d ∣ n → d ∈ ds) :
    primePredecessorWeight n ≤ (predecessorScore n ds : ℚ) / n := by
  rw [primePredecessorWeight, reciprocal_sum_eq_scaled hn (Finset.filter_subset _ _)]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  norm_cast
  have hsub : n.divisors.filter (fun d => 2 ≤ d ∧ (2 * d + 1).Prime) ⊆
      (ds.filter passesPrimeTest).toFinset := by
    intro d hd
    obtain ⟨hdvd, h2, hp⟩ := Finset.mem_filter.mp hd
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hds _ (Nat.dvd_of_mem_divisors hdvd), passesPrimeTest_of_prime h2 hp⟩)
  exact (Finset.sum_le_sum_of_subset hsub).trans
    (sum_toFinset_le_sum_map _ _)

private theorem divisorWeight_le_score {n : ℕ} (hn : 0 < n) {ds : List ℕ}
    (hds : ∀ d : ℕ, d ∣ n → d ∈ ds) :
    divisorWeight n ≤ (ds.sum : ℚ) / n := by
  have hsum : (∑ d ∈ n.divisors, n / d) = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n id
  rw [divisorWeight, reciprocal_sum_eq_scaled hn (Finset.Subset.rfl), hsum]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  norm_cast
  have hsub : n.divisors ⊆ ds.toFinset := fun d hd =>
    List.mem_toFinset.mpr (hds d (Nat.dvd_of_mem_divisors hd))
  exact (Finset.sum_le_sum_of_subset hsub).trans (by simpa using sum_toFinset_le_sum_map id ds)

def belowReciprocalBound (p c : ℕ) (ds : List ℕ) : Bool :=
  let k := Nat.log p (3999999 / c)
  let denominator := p ^ k
  let excess := (p + 1) ^ k - denominator
  decide (predecessorScore c ds * denominator + ds.sum * excess < 2 * c * denominator)

private theorem belowReciprocalBound_sound {p c r : ℕ} {ds : List ℕ} (hp : 1 < p)
    (hc : 0 < c) (hr : 0 < r) (hn : c * r ≤ 3999999)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) (hds : ∀ d : ℕ, d ∣ c → d ∈ ds)
    (hcheck : belowReciprocalBound p c ds = true) :
    primePredecessorWeight (c * r) < 2 := by
  let k := Nat.log p (3999999 / c)
  have hc' : (0 : ℚ) < c := by positivity
  have hp' : (0 : ℚ) < p := by positivity
  have hpk : (0 : ℚ) < (p : ℚ) ^ k := by positivity
  have hk : p ^ k ≤ (p + 1) ^ k := Nat.pow_le_pow_left (by omega) _
  have hupper := divisorWeight_le_of_prime_lower_bound hp hr.ne'
    ((Nat.le_div_iff_mul_le hc).2 (by simpa [mul_comm] using hn)) hrough
  have hW0 := divisorWeight_nonneg c
  have hA := predecessorWeight_le_score hc hds
  have hW := divisorWeight_le_score hc hds
  have hnum : (predecessorScore c ds : ℚ) * (p : ℚ) ^ k +
      (ds.sum : ℚ) * (((p : ℚ) + 1) ^ k - (p : ℚ) ^ k) < 2 * c * (p : ℚ) ^ k := by
    have hnat : predecessorScore c ds * p ^ k + ds.sum * ((p + 1) ^ k - p ^ k) <
        2 * c * p ^ k := of_decide_eq_true hcheck
    exact_mod_cast hnat
  have htail : (0 : ℚ) ≤ ((p + 1 : ℕ) / (p : ℚ)) ^ k - 1 := by
    apply sub_nonneg.mpr
    apply one_le_pow₀
    apply (le_div_iff₀ hp').2
    push_cast
    linarith
  calc
    _ ≤ primePredecessorWeight c + divisorWeight c * (divisorWeight r - 1) :=
      prime_weight_add_tail_le hr.ne'
    _ ≤ (predecessorScore c ds : ℚ) / c + ((ds.sum : ℚ) / c) *
        (((p + 1 : ℕ) / (p : ℚ)) ^ k - 1) :=
      add_le_add hA ((mul_le_mul_of_nonneg_left (sub_le_sub_right hupper _) hW0).trans
        (mul_le_mul_of_nonneg_right hW htail))
    _ < 2 := by
      push_cast
      rw [div_pow]
      apply (mul_lt_mul_iff_right₀ (show 0 < (c : ℚ) * (p : ℚ) ^ k by positivity)).mp
      field_simp
      simp only [← Nat.cast_list_sum]
      nlinarith only [hnum]

/-- Enumerate the products of each existing divisor with a power of the new prime. -/
def extendDivisors (p e : ℕ) (ds : List ℕ) : List ℕ :=
  if e = 0 then ds else (List.range (e + 1)).flatMap fun j => ds.map (· * p ^ j)

private theorem mem_extendDivisors {p e c d : ℕ} {ds : List ℕ}
    (hp : p.Prime) (hds : ∀ d : ℕ, d ∣ c → d ∈ ds) (hd : d ∣ c * p ^ e) :
    d ∈ extendDivisors p e ds := by
  by_cases he : e = 0
  · simpa [extendDivisors, he] using hds d (by simpa [he] using hd)
  · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
    simp only [extendDivisors, he, ite_false, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨a, hds a ha, rfl⟩⟩

/-- A lookup in an increasing list can stop at the first larger entry. -/
private def listed (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if a < n then listed n as else a == n

private theorem mem_of_listed {n : ℕ} {ns : List ℕ} (h : listed n ns = true) : n ∈ ns := by
  induction ns with
  | nil => simp [listed] at h
  | cons a as ih =>
    simp only [listed] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons.mpr (Or.inl (beq_iff_eq.mp h).symm)

def multiplesListed (c : ℕ) (candidates : List ℕ) : Bool :=
  (List.range' 1 (3999999 / c)).all fun r => listed (2 * (c * r)) candidates

/-- Check a branch by the reciprocal bound or by membership of all multiples. Otherwise partition
the remaining cofactor by the exponent of the next available prime. -/
def checkFactorTree (candidates : List ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => false
  | p :: ps, c, ds =>
    belowReciprocalBound p c ds || multiplesListed c candidates ||
      (List.range (Nat.log p (3999999 / c) + 1)).all fun e =>
        checkFactorTree candidates ps (c * p ^ e) (extendDivisors p e ds)

theorem checkFactorTree_of_children {candidates ps ds : List ℕ} {p c : ℕ}
    (h : ∀ e < Nat.log p (3999999 / c) + 1,
      checkFactorTree candidates ps (c * p ^ e) (extendDivisors p e ds) = true) :
    checkFactorTree candidates (p :: ps) c ds = true := by
  simp only [checkFactorTree, Bool.or_eq_true]
  exact Or.inr (List.all_eq_true.mpr fun e he => h e (List.mem_range.mp he))

private theorem checkFactorTree_sound {candidates ps ds : List ℕ} {c r : ℕ}
    (hPrimes : ∀ q ∈ ps, q.Prime ∧ q ≤ 251) (horder : ps.Pairwise (· < ·))
    (hc : 0 < c) (hr : 0 < r) (hbound : c * r ≤ 3999999)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ ps ∨ 251 ≤ q)
    (hds : ∀ d : ℕ, d ∣ c → d ∈ ds) (hcheck : checkFactorTree candidates ps c ds = true)
    (hC : 2 * (c * r) ∉ candidates) :
    primePredecessorWeight (c * r) < 2 := by
  induction ps generalizing c r ds with
  | nil => simp [checkFactorTree] at hcheck
  | cons p ps ih =>
    obtain ⟨hp, hple⟩ := hPrimes p (by simp)
    have hrough : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q := by
      intro q hq hd
      rcases hfactors q hq hd with hmem | hlarge
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact le_rfl
        · exact ((List.pairwise_cons.mp horder).1 q htail).le
      · exact hple.trans hlarge
    have hrdiv : r ≤ 3999999 / c :=
      (Nat.le_div_iff_mul_le hc).mpr (by simpa [mul_comm] using hbound)
    simp only [checkFactorTree, Bool.or_eq_true] at hcheck
    rcases hcheck with (hsmall | hlisted) | hsplit
    · exact belowReciprocalBound_sound hp.one_lt hc hr hbound hrough hds hsmall
    · have hmem : r ∈ List.range' 1 (3999999 / c) := by
        rw [List.mem_range'_1]
        omega
      exact (hC (mem_of_listed (List.all_eq_true.mp hlisted r hmem))).elim
    · obtain ⟨e, t, hnot, hrt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr.ne' p hp.ne_one
      have htpos : 0 < t := by
        by_contra ht
        have ht0 : t = 0 := by omega
        simp [ht0, hr.ne'] at hrt
      have hpow : p ^ e ≤ r := by rw [hrt]; exact Nat.le_mul_of_pos_right _ htpos
      have he : e ∈ List.range (Nat.log p (3999999 / c) + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hrdiv)))
      have hchild := List.all_eq_true.mp hsplit e he
      have hct : c * p ^ e * t = c * r := by rw [hrt, mul_assoc]
      rw [← hct] at hbound hC ⊢
      apply ih (fun q hq => hPrimes q (by simp [hq])) (List.pairwise_cons.mp horder).2
        (Nat.mul_pos hc (pow_pos hp.pos _)) htpos hbound _ (fun _ hd => mem_extendDivisors hp hds hd)
        hchild hC
      intro q hq hqt
      have hqr : q ∣ r := by
        rw [hrt]
        exact hqt.trans (dvd_mul_left t (p ^ e))
      rcases hfactors q hq hqr with hmem | hlarge
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (hnot hqt).elim
        · exact Or.inl hmem
      · exact Or.inr hlarge

theorem reciprocal_double_lt_one_of_check {candidates : List ℕ}
    (hcheck : checkFactorTree candidates smallPrimes 1 [1] = true)
    {n : ℕ} (hn : 0 < n) (hnmax : n ≤ 3999999) (hC : 2 * n ∉ candidates) :
    (∑ d ∈ (2 * n).divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 := by
  have hPrimes : ∀ q ∈ smallPrimes, q.Prime ∧ q ≤ 251 := by decide +kernel
  have horder : smallPrimes.Pairwise (· < ·) := by decide +kernel
  have hfactors : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ smallPrimes ∨ 251 ≤ q := by
    intro q hq _
    by_cases h : q < 252
    · exact Or.inl (prime_mem_small q h hq)
    · exact Or.inr (by omega)
  have hds : ∀ d : ℕ, d ∣ 1 → d ∈ ([1] : List ℕ) := by simp
  have h := checkFactorTree_sound hPrimes horder (by decide : 0 < 1) hn
    (by simpa using hnmax) hfactors hds hcheck (by simpa using hC)
  rw [reciprocal_double]
  simp only [one_mul] at h
  linarith only [h]

end LeanLab.OpenProblems.ReciprocalCertificate
