import LeanLab.ChenDoubleSieve.Decomp275b
import LeanLab.ChenDoubleSieve.Section3
import LeanLab.BS2022GRH.PortedMertens
import LeanLab.PNTPort.BVMax.PrimesUncond

/-!
Feed split of `main0Pi_lower` in Feed1122_Decomp348a_main0_lower, Wu 2004 page 38.
Source: https://arxiv.org/pdf/0705.1652, page 6 Lemmas 2.2 and 2.3, page 38 before equation 10.2.
The linear sieve lower bound, Lemma 2.2, is applied to the sequence of N minus p,
p prime at most N, of total size pi of N, with density one over phi of d, sifting
level N to the kappa one and level of distribution N to the half over log N to the B.
It leaves the remainder sum over squarefree d below the level dividing the sifting
product of the absolute values of the count of N minus p divisible by d minus
pi of N over phi of d. Lemma 2.3, the Bombieri Vinogradov theorem, bounds that sum.
The remainder is written inline in both leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Feed1122.S120
open LeanLab.ChenDoubleSieve.Task275
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- LEAF: Wu 2004 page 6 Lemma 2.2, the linear sieve lower bound, applied on page 38
to the sequence of N minus p of size pi of N with sifting level N to the kappa one
and level N to the half over log N to the B. The relative error of the sieve
is absorbed into eta Theta N, and the remainder sum over squarefree d up to the level
dividing the sifting product is kept. Class HARD. -/
theorem linear_sieve_piN (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N
          - ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊).filter
              (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p),
              |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
          ≤ sieveTerms N 0 := by
  sorry

section Helpers120
open LeanLab.PNTPort.BVMax

/-- The sieve remainder of `primeSequence N` at modulus `d` is `π(N; d, N)`. -/
private theorem card_dvd_primeSequence (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) = piN N d N := by
  unfold primeSequence piN
  rw [filter_image, card_image_of_injOn]
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Function.comp]
    constructor
    · rintro ⟨⟨hp, hpr⟩, hdvd⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd), hpr⟩
    · rintro ⟨⟨h1, h2⟩, hmod, hpr⟩
      exact ⟨⟨by omega, hpr⟩, (Nat.modEq_iff_dvd' (by omega)).mp hmod⟩
  · intro a ha b hb he
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at he
    omega

/-- The Bombieri-Vinogradov mean value bound for the difference sequence
`{N - p : p ≤ N prime}`, unconditional through `bvPi`. -/
private theorem bvSequence_piN (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ (le_trans hbv ?_)
  · have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
      intro d hd
      rw [mem_filter] at hd
      have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
      rw [had, card_dvd_primeSequence N d (by rw [Finset.mem_Icc] at hd; omega)]
      simp only [piAP, Nat.floor_natCast]
    calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
        = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
          sum_congr rfl hEq
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
          |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      (by positivity)

private theorem totient_mul_card_divisors_ge120 (q : ℕ) (hq : q ≠ 0) :
    q ≤ q.divisors.card * q.totient := by
  have hBpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h1 : q.totient * ∏ p ∈ q.primeFactors, p = q * ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors q
  have hcard : q.divisors.card = ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.card_divisors hq
  have hterm : ∀ p ∈ q.primeFactors, p ≤ (q.factorization p + 1) * (p - 1) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hmem : p ∈ q.factorization.support := by
      rw [Nat.support_factorization]; exact hp
    have hk : 1 ≤ q.factorization p := by
      have h0 : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    have hsub1 : 1 ≤ p - 1 := by omega
    nlinarith [hk, hsub1, hsub]
  have hprod : ∏ p ∈ q.primeFactors, p
      ≤ ∏ p ∈ q.primeFactors, ((q.factorization p + 1) * (p - 1)) :=
    Finset.prod_le_prod hterm
  rw [Finset.prod_mul_distrib] at hprod
  have h2 : q * ∏ p ∈ q.primeFactors, (p - 1)
      ≤ (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
        ∏ p ∈ q.primeFactors, (p - 1) := by
    calc q * ∏ p ∈ q.primeFactors, (p - 1)
        = q.totient * ∏ p ∈ q.primeFactors, p := h1.symm
      _ ≤ q.totient * ((∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hprod
      _ = (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1) := by ring
  have h3 : q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.le_of_mul_le_mul_right h2 hBpos
  rw [hcard]
  calc q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) := h3
    _ = (∏ p ∈ q.primeFactors, (q.factorization p + 1)) * q.totient := by ring

private theorem inv_totient_le120 (q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr hq
    exact_mod_cast this
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hge : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
    exact_mod_cast totient_mul_card_divisors_ge120 q hq0
  refine (div_le_div_iff₀ hphi hqR).mpr ?_
  simpa using hge

private theorem harmonic_sum_le120 (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  have heq : (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) = ((harmonic n : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_div]
  rw [heq]
  exact h

private theorem sum_inv_totient_le120 (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
      (1 + Real.log (Q : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · rw [hQ]; simp
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hA : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact inv_totient_le120 q (Finset.mem_Icc.mp hq).1
  refine hA.trans ?_
  have hB : ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
          (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hdiv : q.divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ q) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hqQ⟩, hdvd⟩
      · rintro ⟨⟨hd1, -⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hdiv, Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ q <;> simp [h]
  rw [hB, Finset.sum_comm]
  have hD : ∀ d ∈ Finset.Icc 1 Q,
      (∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0))
        ≤ (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ)) := by
    intro d hd
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    let f : ℕ → ℕ := fun m => d * m
    have hinj : Set.InjOn f (Finset.Icc 1 (Q / d) : Set ℕ) := by
      intro a _ b _ hab
      have : d * a = d * b := hab
      exact Nat.mul_left_cancel (by omega) this
    have hsub : (Finset.Icc 1 Q).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (Q / d)).image f := by
      intro q hq
      obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
      have hdle : d ≤ q := Nat.le_of_dvd (by omega) hdvd
      have hq1' : 1 ≤ q / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        simpa using hdle
      refine Finset.mem_image.mpr ⟨q / d, Finset.mem_Icc.mpr ⟨hq1', Nat.div_le_div_right hqQ⟩, ?_⟩
      exact Nat.mul_div_cancel' hdvd
    have hstep1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ) := by
      have h1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (Finset.Icc 1 (Q / d)).image f, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      rwa [Finset.sum_image hinj] at h1
    have hstep2 : ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ)
        ≤ (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have heq : (1 : ℝ) / (d * m : ℕ) = (1 / (d : ℝ)) * (1 / (m : ℝ)) := by
        push_cast
        field_simp
      rw [heq]
    have hstep3 : (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (harmonic_sum_le120 (Q / d))
      positivity
    have hstep4 : (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases Nat.eq_zero_or_pos (Q / d) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        linarith
      · have hpos : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast h0
        have hle : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast Nat.div_le_self Q d
        linarith [Real.log_le_log hpos hle]
    calc ∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0)
        = ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) :=
          (Finset.sum_filter ..).symm
      _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hstep3
      _ ≤ _ := hstep4
  refine (Finset.sum_le_sum hD).trans ?_
  have hE : ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ))
      = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) :=
    (Finset.sum_mul ..).symm
  rw [hE]
  have hH : (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (Q : ℝ) :=
    harmonic_sum_le120 Q
  have hc : (0 : ℝ) ≤ 1 + Real.log (Q : ℝ) := by linarith
  nlinarith [hH, hc]

/-- `pi N` as the `q = 1` count of the lab's Bombieri-Vinogradov port. -/
private theorem primeCounting_eq_piAP (N : ℕ) :
    (Nat.primeCounting N : ℝ) = piAP (N : ℝ) 1 1 := by
  unfold piAP piN
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  congr 1
  ext n
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.mod_one, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

/-- The prime number theorem with a fifth log power saving, in the `liD` form. -/
private theorem primeCounting_sub_liD :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      1 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B →
      |(Nat.primeCounting N : ℝ) - liD (N : ℝ)| ≤ K * N / Real.log N ^ (5 : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := pi_sub_liD 5 (by norm_num)
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN hQ => ?_⟩
  have h := hK (N : ℝ) (by exact_mod_cast hN) hQ (N : ℝ) (by positivity) le_rfl
  rw [primeCounting_eq_piAP]
  refine h.trans ?_
  have hnum : K * (N : ℝ) ≤ |K| * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hden : (0 : ℝ) < Real.log (N : ℝ) ^ (5 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) 5
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Every modulus dividing the product of the primes of `PS N 0 z` is coprime to `N`. -/
private theorem coprime_of_dvd_prod_PS (N d : ℕ) (z : ℝ)
    (hd : d ∣ ∏ p ∈ Wu41.PS N 0 z, p) : d.Coprime N := by
  have hprod : (∏ p ∈ Wu41.PS N 0 z, p).Coprime N := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Wu41.mem_PS.mp hp).2.2.2
  exact Nat.Coprime.coprime_dvd_left hd hprod

end Helpers120

section Leaf120
open LeanLab.PNTPort.BVMax

/-- LEAF: Wu 2004 page 6 Lemma 2.3, the Bombieri Vinogradov theorem, at the level
N to the half over log N to the B on page 38: for B large the remainder sum of the
linear sieve is at most eta Theta N for N large. Class MEDIUM. -/
theorem remainder_piN_small :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊).filter
            (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p),
            |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
          ≤ η * Θ N := by
  intro η hη
  obtain ⟨Bv, hBv, Kv, hKv0, hbv⟩ := bvSequence_piN 3 (by norm_num)
  obtain ⟨Bp, hBp, Kp, hKp0, hpi⟩ := primeCounting_sub_liD
  have htwin : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  set c : ℝ := η * LeanLab.ChenExplicit.twinC / 2 with hcdef
  have hcpos : 0 < c := by positivity
  set B : ℝ := max Bv Bp with hBdef
  have hB : 0 < B := lt_of_lt_of_le hBv (le_max_left _ _)
  have hBvB : Bv ≤ B := le_max_left _ _
  have ev1 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ Bp ≤ Real.sqrt N := by
    have h := (isLittleO_log_rpow_rpow_atTop Bp (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1)
    have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ Bp ≤ Real.sqrt x := by
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      rw [Real.sqrt_eq_rpow]; exact hx
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  have ev2 : ∀ᶠ N : ℕ in atTop, (Kv + 4 * Kp) / c ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (eventually_ge_atTop 3)))
  refine ⟨B, hB, N0, fun N hEven hN => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN0 N hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast e3
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log N := by
    have h := Real.log_three_near_10
    rw [abs_le] at h
    have h3' : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) hNR
    nlinarith [h.1]
  have hlogB : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hlog _
  have hlogBv : 0 < Real.log N ^ Bv := Real.rpow_pos_of_pos hlog _
  have hlogBp : 0 < Real.log N ^ Bp := Real.rpow_pos_of_pos hlog _
  have hlog2 : 0 < Real.log N ^ 2 := by positivity
  have hlog3 : 0 < Real.log N ^ 3 := by positivity
  have hQp : 1 ≤ Real.sqrt (N : ℝ) / Real.log N ^ Bp := by
    rw [le_div_iff₀ hlogBp, one_mul]; exact e1
  set Q : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊ with hQdef
  have hQQb : Q ≤ ⌊Real.sqrt (N : ℝ) / Real.log N ^ Bv⌋₊ := by
    have hmono : (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B ≤
        Real.sqrt (N : ℝ) / Real.log N ^ Bv := by
      rw [Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (by positivity) hlogBv
        (Real.rpow_le_rpow_of_exponent_le hlog1 hBvB)
    rw [hQdef]
    exact Nat.floor_le_floor hmono
  set S : Finset ℕ := (Finset.Icc 1 Q).filter
    (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p) with hSdef
  have hSsub : S ⊆ (Finset.Icc 1 ⌊Real.sqrt (N : ℝ) / Real.log N ^ Bv⌋₊).filter
      (fun d => Nat.Coprime N d) := by
    intro d hd
    simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdQ⟩, -, hddvd⟩ := hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans hdQ hQQb⟩,
        (coprime_of_dvd_prod_PS N d _ hddvd).symm⟩
  have hbound1 : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        liD (N : ℝ) / (d.totient : ℝ)| ≤ Kv * N / Real.log N ^ 3 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSsub
      (fun _ _ _ => abs_nonneg _)) ?_
    have h := hbv N (by omega)
    have h3eq : Real.log (N : ℝ) ^ (3 : ℝ) = Real.log N ^ 3 := Real.rpow_natCast _ 3
    rwa [h3eq] at h
  have hQle : (Q : ℝ) ≤ N := by
    rw [hQdef]
    have hlB : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
    have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ N :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hpos : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B := by positivity
    calc (⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊ : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B := Nat.floor_le hpos
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hlB
      _ ≤ N := by rw [div_one]; exact hsq
  have hSQ : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤ 4 * Real.log N ^ 2 := by
    have h1 : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have h2 := sum_inv_totient_le120 Q
    have hlQ : Real.log (Q : ℝ) ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; exact hlog.le
      · exact Real.log_le_log (by exact_mod_cast h0) hQle
    have hlQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
    have h3 : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
    linarith
  have hEp : |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| ≤ Kp * N / Real.log N ^ 5 := by
    have h := hpi N (by omega) hQp
    rw [abs_sub_comm] at h
    have h5eq : Real.log (N : ℝ) ^ (5 : ℝ) = Real.log N ^ 5 := Real.rpow_natCast _ 5
    rwa [h5eq] at h
  have hterm : ∀ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.filter_subset _ _ hd)).1
    have hphi : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hd1
    have heq : liD (N : ℝ) / (d.totient : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ) =
        (liD (N : ℝ) - (Nat.primeCounting N : ℝ)) * (1 / (d.totient : ℝ)) := by ring
    calc |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)| +
          |liD (N : ℝ) / (d.totient : ℝ) -
            (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| := abs_sub_le _ _ _
      _ = _ := by
          rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d.totient : ℝ))]
  have hmain : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ)) := by
    calc ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ ∑ d ∈ S, (|(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
            + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
            + ∑ d ∈ S, |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ)) :=
          Finset.sum_add_distrib
      _ = _ := by rw [Finset.mul_sum]
  refine hmain.trans ?_
  have hstep1 : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ))
      ≤ Kv * N / Real.log N ^ 3 +
        (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) := by
    refine add_le_add hbound1 ?_
    have hE0 : (0 : ℝ) ≤ |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| := abs_nonneg _
    have h4 : (0 : ℝ) ≤ 4 * Real.log N ^ 2 := by positivity
    calc |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ))
        ≤ |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_left hSQ hE0
      _ ≤ (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_right hEp h4
  have harith : Kv * N / Real.log N ^ 3 +
        (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) =
      (Kv + 4 * Kp) * N / Real.log N ^ 3 := by
    field_simp
  rw [harith] at hstep1
  refine hstep1.trans ?_
  have hc' : Kv + 4 * Kp ≤ c * Real.log N := by
    have h := (div_le_iff₀ hcpos).mp e2
    linarith
  have hA : (Kv + 4 * Kp) * N / Real.log N ^ 3 ≤ c * N / Real.log N ^ 2 := by
    rw [div_le_div_iff₀ hlog3 hlog2]
    have h1 : (Kv + 4 * Kp) * (N : ℝ) ≤ (c * Real.log N) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    calc ((Kv + 4 * Kp) * (N : ℝ)) * Real.log N ^ 2
        ≤ ((c * Real.log N) * (N : ℝ)) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hlog2.le
      _ = (c * (N : ℝ)) * Real.log N ^ 3 := by ring
  refine hA.trans ?_
  have hof := LeanLab.ChenExplicit.one_le_oddFactor N
  have hT : LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2 ≤
      oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hof
      (by positivity : (0 : ℝ) ≤ LeanLab.ChenExplicit.twinC * (N : ℝ))
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    calc LeanLab.ChenExplicit.twinC * (N : ℝ)
        = 1 * (LeanLab.ChenExplicit.twinC * (N : ℝ)) := by ring
      _ ≤ oddFactor N * (LeanLab.ChenExplicit.twinC * (N : ℝ)) := h1
      _ = oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) := by ring
  have hc2 : c * N / Real.log N ^ 2 =
      (η / 2) * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
    rw [hcdef]; ring
  have hT2 : η * Θ N =
      η * (oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
    rw [Θ, CN]
  rw [hc2, hT2]
  calc (η / 2) * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2)
      ≤ η * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
        have hx : (0 : ℝ) ≤ LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
          positivity
        nlinarith [hη, hx]
    _ ≤ η * (oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_left hT hη.le

end Leaf120

/-- Assembly of Wu 2004 page 38: Lemma 2.2 at size pi of N with Lemma 2.3. -/
theorem main0Pi_lower_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N ≤ sieveTerms N 0 := by
  intro η hη
  obtain ⟨B, hB, N1, hN1⟩ := remainder_piN_small (η / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := linear_sieve_piN F f h (η / 2) (by positivity) B hB
  refine ⟨B, hB, max N0 N1, fun N hE hN => ?_⟩
  have h1 := hN0 N hE (le_trans (le_max_left _ _) hN)
  have h2 := hN1 N hE (le_trans (le_max_right _ _) hN)
  linarith

end LeanLab.ChenDoubleSieve.Feed1122.S120
