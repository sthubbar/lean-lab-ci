import Mathlib

/-!
Divisor enumeration for the finite prime-predecessor count.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.OpenProblems.Novelty1615

open scoped Pointwise

/-- Enumerate divisor products, adding a new prime multiple only when it is not already a divisor
of the remaining product. This avoids the duplicates from repeated prime factors. -/
def candidateDivisorList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := candidateDivisorList ps
    ds ++ (ds.filter (fun d => !(ps.prod % (p * d) == 0))).map (p * ·)

theorem candidateDivisorList_eq (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    (candidateDivisorList ps).toFinset = ps.prod.divisors := by
  induction ps with
  | nil => simp [candidateDivisorList]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hs : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hm : ps.prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hq
      exact (hs 0 hq).ne_zero rfl
    have hmem : ∀ d, d ∈ candidateDivisorList ps ↔ d ∣ ps.prod := by
      intro d
      rw [← List.mem_toFinset, ih hs, Nat.mem_divisors]
      simp [hm]
    rw [List.prod_cons, Nat.divisors_mul, hp.divisors]
    ext d
    simp only [List.mem_toFinset, candidateDivisorList, List.mem_append,
      List.mem_map, List.mem_filter,
      Bool.not_eq_true', beq_eq_false_iff_ne, hmem, Finset.mem_mul,
      Finset.mem_insert, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro (hd | ⟨e, ⟨he, hne⟩, rfl⟩)
      · exact ⟨1, Or.inl rfl, d, ⟨hd, hm⟩, by simp⟩
      · exact ⟨p, Or.inr rfl, e, ⟨he, hm⟩, rfl⟩
    · rintro ⟨a, ha, b, ⟨hb, _⟩, rfl⟩
      rcases ha with ha | ha
      · subst a
        simpa using Or.inl hb
      · subst a
        by_cases h : ps.prod % (p * b) = 0
        · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
        · exact Or.inr ⟨b, ⟨hb, h⟩, rfl⟩

/-- Necessary small-prime tests for primality of `2 * e + 1`, including the small primes themselves. -/
def candidateSieve (e : ℕ) : Bool :=
  decide (2 ≤ e) &&
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all
      (fun q => (2 * e + 1) % q != 0 || 2 * e + 1 == q)

theorem candidateSieve_of_prime (e : ℕ) (he : 2 ≤ e) (hp : (2 * e + 1).Prime) :
    candidateSieve e = true := by
  simp only [candidateSieve, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨he, List.all_eq_true.mpr ?_⟩
  intro q hq
  have hq1 : q ≠ 1 := by
    intro hqone
    subst q
    norm_num at hq
  by_cases h : q ∣ 2 * e + 1
  · have hself : q = 2 * e + 1 := (hp.eq_one_or_self_of_dvd q h).resolve_left hq1
    simp [hself]
  · have hmod : (2 * e + 1) % q ≠ 0 := by
      simpa only [Nat.dvd_iff_mod_eq_zero] using h
    simp [hmod]

theorem candidateSieve_card_le (n : ℕ) (hn : n ≠ 0) :
    ((n.divisors).filter (fun e => candidateSieve e = true)).card ≤
      (candidateDivisorList n.primeFactorsList).countP candidateSieve := by
  have hdiv : (candidateDivisorList n.primeFactorsList).toFinset = n.divisors := by
    rw [candidateDivisorList_eq _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp),
      Nat.prod_primeFactorsList hn]
  rw [← hdiv]
  simpa only [List.toFinset_filter, ← List.countP_eq_length_filter] using
    (List.toFinset_card_le
      (l := (candidateDivisorList n.primeFactorsList).filter candidateSieve))

theorem candidate_card_le_sieve (L : ℕ) (hL0 : 0 < L) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L)
    (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card ≤ (candidateDivisorList (L / 2).primeFactorsList).countP candidateSieve := by
  classical
  have heven : ∀ d ∈ T, 2 ∣ d := by
    intro d hd
    obtain ⟨p, hp, h5, hdp⟩ := hform d hd
    have hpodd : p % 2 = 1 :=
      hp.eq_two_or_odd.resolve_left (by omega)
    omega
  by_cases hL2 : 2 ∣ L
  · have hN0 : L / 2 ≠ 0 := by omega
    have hinj : Set.InjOn (fun d => d / 2) (T : Set ℕ) := by
      intro a ha b hb hab
      simp only at hab ⊢
      have ha2 := heven a ha
      have hb2 := heven b hb
      omega
    have hsub : T.image (fun d => d / 2) ⊆
        ((L / 2).divisors.filter (fun e => candidateSieve e = true)) := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨p, hp, h5, hdp⟩ := hform d hd
      have hd2 := heven d hd
      have hdd : 2 * (d / 2) = d := by omega
      have hLL : 2 * (L / 2) = L := by omega
      have hdN : d / 2 ∣ L / 2 := by
        apply (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
        simpa only [hdd, hLL] using hdvd d hd
      have hp' : (2 * (d / 2) + 1).Prime := by
        convert hp using 1
        omega
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdN, hN0⟩,
          candidateSieve_of_prime _ (by omega) hp'⟩
    calc
      T.card = (T.image (fun d => d / 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := candidateSieve_card_le _ hN0
  · have hT : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hL2 (dvd_trans (heven d hd) (hdvd d hd))
    simp [hT]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem candidateSieve_50000_50100 :
    ((List.range' 50000 100).all
      (fun n => decide ((candidateDivisorList n.primeFactorsList).countP
        candidateSieve < 100))) = true := by
  decide +kernel

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem mod3_pair_count_55440 :
    (let N := 55440
     let t := Nat.sqrt N
     ∑ m ∈ Finset.Ico 1 (t + 1),
       (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
         + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) = 100 := by
  decide +kernel

end LeanLab.OpenProblems.Novelty1615
