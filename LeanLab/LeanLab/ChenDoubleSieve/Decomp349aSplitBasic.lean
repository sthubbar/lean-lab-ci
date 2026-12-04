import LeanLab.ChenDoubleSieve.Decomp349a

/-!
Split of `Task349.basic_finite_upper`, Wu 2004 page 39, the sieve step before 10.3
and the same step for 10.4. Source: https://arxiv.org/pdf/0705.1652.
The count to prime sum comparison is reduced to three analytic inputs:
the linear sieve upper bound of Jurkat and Richert applied to each A_p, the
Bombieri and Vinogradov remainder sum, and a Mertens type mass bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- The sieve remainder of Wu 2004 page 38, display for R(D) with the prime sequence:
the sum over squarefree d below D whose prime factors are sifting primes below z,
of the absolute discrepancy between the number of N minus p' divisible by m d and
the expected value pi N over phi of m d. -/
def sieveRemainder (N m : ℕ) (z D : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range ⌈D⌉₊).filter
      (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N),
    |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) -
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((m * d).totient : ℝ)|

/-- LEAF: Wu 2004 page 39, the linear sieve upper bound before 10.3, applied to
A_p with sifting level p and level of distribution D over p, D equal square root N
over log N to B; Iwaniec and Jurkat Richert linear sieve, Wu Lemma 2.1 type input,
with pi N replaced by N over log N inside the uniform error eta. Class HARD. -/
theorem leaf_sieve_one (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
        ((Wu41.S (primeSequence N) p N (basicSifting N p 1) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p 1)) + η)) +
          sieveRemainder N p (basicSifting N p 1)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  sorry

/-- LEAF: Wu 2004 page 39, the same linear sieve upper bound used for 10.4, applied
to A_p with fixed sifting level N to kappa one, p below N to sigma one or sigma two,
level D over p; linear sieve with pi N replaced by N over log N inside eta.
Class HARD. -/
theorem leaf_sieve_two_three (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p i)) + η)) +
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  sorry

/-! ### Divisor weighted Bombieri–Vinogradov remainder, proved from the cited inputs

`leaf_remainder_bv` below is reduced to the two cited inputs that the file's import
closure already states — the unweighted Bombieri–Vinogradov sum for the difference
sequence `primeSequence` (`PNTPort.BVMax.bvPi`) and the prime number theorem with a
log power saving read off it (`pi_sub_liD`) — plus the divisor moment
`Σ_{q ≤ Q} τ(q)²/φ(q) ≪ (log Q)^8`, proved here from `HeathBrown1985.DivMoments`.
The reductions are transplanted, statements unchanged, from
`ChenDoubleSieve/Decomp349RemainderBV.lean` and
`ChenDoubleSieve/Feed1122_S148_bv_weighted.lean`, which import this module and so
cannot be imported here.
-/

section RemainderBVProved

open LeanLab.PNTPort.BV (sqfTot inv_totient_eq sum_divisors_le_mul sqfTot_nonneg sqfTot_le)
open LeanLab.HeathBrown1985 (Hn Hn_le Hn_nonneg sum_sq_divisors_div_le card_divisors_mul_le)
open LeanLab.PNTPort.BVMax (liD piN piAP bvPi)

private theorem b349_tau_sq_div_totient_moment (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
      (1 + Real.log Q) ^ 8 := by
  have hstep : ∀ m ∈ Finset.Icc 1 Q,
      ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) ≤
        ∑ d ∈ m.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hinv := inv_totient_eq hm0
    have hEq : ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) =
        ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) := by
      have hinv' : ((m.totient : ℝ))⁻¹ = (m : ℝ)⁻¹ * ∑ d ∈ m.divisors, (sqfTot d : ℝ) := by
        rw [inv_eq_one_div, hinv, one_div]
      rw [div_eq_mul_inv, hinv', ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_eq_mul_inv]
    rw [hEq]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
    have hjeq : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
    have hcard : (m.divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ) := by
      have h := card_divisors_mul_le d (m / d)
      rw [← hjeq] at h
      exact_mod_cast h
    have hsq : (m.divisors.card : ℝ) ^ 2 ≤
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 := by
      have hd0' : (0 : ℝ) ≤ (d.divisors.card : ℝ) := Nat.cast_nonneg _
      have hj0' : (0 : ℝ) ≤ (((m / d)).divisors.card : ℝ) := Nat.cast_nonneg _
      have := mul_nonneg hd0' hj0'
      nlinarith [hcard, this, Nat.cast_nonneg (α := ℝ) m.divisors.card]
    have hmcast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      conv_lhs => rw [hjeq]
      push_cast
      ring
    have hL : ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) =
        (m.divisors.card : ℝ) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [hmcast, div_eq_mul_inv, mul_inv]
      ring
    have hR : ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
        (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) =
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (sqfTot_nonneg d) (by positivity))
  have ha : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 * (sqfTot n : ℝ) / (n : ℝ) := by
    intro n
    have h := sqfTot_nonneg n
    positivity
  have hb : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
    intro n; positivity
  have hmom : ∀ d ∈ Finset.Icc 1 Q,
      (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ) ≤
        (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 : (sqfTot d : ℝ) ≤ 1 := by
      refine (sqfTot_le d).trans ?_
      have h2 : (1 : ℝ) ≤ (d.totient : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp; omega)
      exact div_le_one_of_le₀ h2 (by positivity)
    have h4 : (0 : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by positivity
    calc (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)
        = (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * (sqfTot d : ℝ) := by ring
      _ ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 h4
      _ = _ := mul_one _
  calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((q / d).divisors.card : ℝ) ^ 2 / ((q / d : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ ≤ (∑ d ∈ Finset.Icc 1 Q,
            ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) :=
        sum_divisors_le_mul Q _ _ ha hb
    _ ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ 2 / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum hmom) ?_
        exact Finset.sum_nonneg fun _ _ => hb _
    _ ≤ Hn Q ^ 4 * Hn Q ^ 4 := by
        have h1 := sum_sq_divisors_div_le Q
        exact mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => hb _) (by positivity)
    _ = Hn Q ^ 8 := by ring
    _ ≤ (1 + Real.log Q) ^ 8 :=
        pow_le_pow_left₀ (Hn_nonneg Q) (Hn_le Q) 8


/-- Number of elements of `primeSequence N` divisible by `q` is at most `N / q + 1`. -/
private theorem b349_card_filter_dvd_le (N q : ℕ) (hq : 1 ≤ q) :
    (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hsub : (primeSequence N).filter (fun a => q ∣ a) ⊆
      insert 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a)) := by
    intro a ha
    simp only [primeSequence, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨⟨p, ⟨hp, _⟩, rfl⟩, hd⟩ := ha
    rcases Nat.eq_zero_or_pos (N - p) with h0 | h0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨h0, by omega⟩, hd⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a))
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
  have h3 : (((N / q : ℕ)) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have h4 : (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-- The count of `primeSequence N` is the prime count. -/
private theorem b349_card_primeSequence (N : ℕ) :
    (primeSequence N).card = ((Finset.range (N + 1)).filter Nat.Prime).card := by
  unfold primeSequence
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
  simp only at h
  omega

/-- Final arithmetic: from Cauchy Schwarz. -/
private theorem b349_final_arith (X a b α β n L : ℝ) (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (hXab : X ^ 2 ≤ a * b) (haα : a ≤ α * n / L ^ 14) (hbβ : b ≤ β * n * L ^ 8) :
    X ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hab : a * b ≤ (α * n / L ^ 14) * (β * n * L ^ 8) :=
    mul_le_mul haα hbβ hb (by positivity)
  have heq : (α * n / L ^ 14) * (β * n * L ^ 8) = (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα hβ)]
    field_simp
  have hsq : X ^ 2 ≤ (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by linarith
  have hX' : X ≤ Real.sqrt (α * β) * n / L ^ 3 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have : Real.sqrt (α * β) * n / L ^ 3 ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
    apply div_le_div_of_nonneg_right _ hL3.le
    nlinarith
  linarith

/-- Assembly: Cauchy Schwarz from an unweighted Bombieri Vinogradov bound with main term `Lf N`.
Wu 2004 page 38, display before 10.3. -/
private theorem b349_weighted_of_bv (Lf : ℕ → ℝ)
    (hbv : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          Lf N / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
            (fun q => q.Coprime N),
          (q.divisors.card : ℝ) *
            |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
              (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
          K * N / (log N) ^ 3 := by
  obtain ⟨B, hB, K, hK⟩ := hbv 22 (by norm_num)
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
        Km * (1 + Real.log Q) ^ 8 :=
    ⟨1, zero_le_one, fun Q => by simpa using b349_tau_sq_div_totient_moment Q⟩
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set G := 256 * Km with hG
  set α := K' * (1 + G) with hα
  set β := 4 * G with hβ
  refine ⟨B, hB, Real.sqrt (α * β) + 1, by positivity, 3, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hLdef
  set P : ℝ := (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) with hP
  set M := ⌊Real.sqrt N / L ^ B⌋₊ with hM
  set S := (Finset.Icc 1 M).filter (fun d => Nat.Coprime N d) with hS
  set c : ℕ → ℝ := fun q => (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) with hc
  -- step 1: the target range is inside S
  have hsub : (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / L ^ B⌉₊).filter
      (fun q => q.Coprime N) ⊆ S := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hq2
      omega
    have hlt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / L ^ B := Nat.lt_ceil.mp hq1
    rw [← Real.sqrt_eq_rpow] at hlt
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hq0, Nat.le_floor hlt.le⟩, hq2.symm⟩
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun q => (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|)
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine le_trans hstep1 ?_
  have hL3 : 0 < L ^ 3 := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · have : S = ∅ := by
      rw [hS, hM0]; rfl
    rw [this, Finset.sum_empty]
    positivity
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL hB.le
  have hMN : (M : ℝ) ≤ N := by
    have h1 : (M : ℝ) ≤ Real.sqrt N / L ^ B := Nat.floor_le (by positivity)
    have h2 : Real.sqrt N / L ^ B ≤ Real.sqrt N := div_le_self (Real.sqrt_nonneg _) hLB
    have h3 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    linarith
  have hqS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ N := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨hq.1.1, ?_⟩
    have : (q : ℝ) ≤ M := by exact_mod_cast hq.1.2
    linarith
  have hphi : ∀ q ∈ S, 0 < (q.totient : ℝ) := by
    intro q hq
    exact_mod_cast Nat.totient_pos.mpr (hqS q hq).1
  have hbvN := hK N hN2
  have h14 : L ^ (22 : ℝ) = L ^ (22 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  set T := K' * N / L ^ (22 : ℕ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hD : ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| ≤ T := by
    have : K * N / L ^ (22 : ℝ) ≤ T := by
      rw [h14, hT]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_trans hbvN this
  have h1S : 1 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM0⟩, Nat.coprime_one_right _⟩
  have herr : |P - Lf N| ≤ T := by
    have h1 := Finset.single_le_sum (f := fun q => |c q - Lf N / (q.totient : ℝ)|)
      (fun q _ => abs_nonneg _) h1S
    have hc1 : c 1 = P := by
      simp only [hc, Nat.one_dvd, Finset.filter_true]
      rw [b349_card_primeSequence]
    simp only [hc1, Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hmomS : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have h2 := hKm M
    have hlogM : Real.log M ≤ L := Real.log_le_log (by exact_mod_cast hM0) hMN
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
    have h3 : (1 + Real.log M) ^ 8 ≤ (2 * L) ^ 8 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    have h4 : Km * (1 + Real.log M) ^ 8 ≤ G * L ^ 8 := by
      rw [hG]
      have hh : Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 :=
        mul_le_mul_of_nonneg_left h3 hKm0
      calc Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 := hh
        _ = 256 * Km * L ^ 8 := by ring
    linarith
  have hinv : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) hmomS
    apply div_le_div_of_nonneg_right _ (hphi q hq).le
    have : (1 : ℝ) ≤ q.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (hqS q hq).1; omega)⟩
    nlinarith
  have hE1 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
      |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    have : c q - P / (q.totient : ℝ) = (c q - Lf N / (q.totient : ℝ)) - (P - Lf N) / (q.totient : ℝ) := by
      field_simp; ring
    rw [this]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hp]; ring
  have hE2 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ 4 * N * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    obtain ⟨hq1, hqN⟩ := hqS q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hc1 : c q ≤ N / q + 1 := b349_card_filter_dvd_le N q hq1
    have hc0 : 0 ≤ c q := Nat.cast_nonneg _
    have hPle : P ≤ N + 1 := by
      have : ((Finset.range (N + 1)).filter Nat.Prime).card ≤ N + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp only [hP]; exact_mod_cast this
    have hP0 : 0 ≤ P := Nat.cast_nonneg _
    have hNq : (N : ℝ) / q ≤ N / q.totient := div_le_div_of_nonneg_left (by positivity) hp htq
    have h1q : (1 : ℝ) ≤ N / q.totient := by rw [le_div_iff₀ hp]; linarith
    have hPq : P / q.totient ≤ 2 * (N / q.totient) := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hp.le; linarith
    have hPq0 : 0 ≤ P / q.totient := div_nonneg hP0 hp.le
    rw [abs_le]
    constructor
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
  -- sums
  have hsumE : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ α * N / L ^ 14 := by
    have h1 : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hE1
    have h2 : |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ T * (G * L ^ 8) :=
      mul_le_mul herr hinv (Finset.sum_nonneg fun q hq => (one_div_pos.mpr (hphi q hq)).le) hT0
    have h3 : T + T * (G * L ^ 8) ≤ α * N / L ^ 14 := by
      have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
      have e1 : T = K' * N / L ^ 14 * (1 / L ^ 8) := by
        rw [hT]; field_simp
      rw [e1, hα]
      have hprod : K' * N / L ^ 14 * (1 / L ^ 8) * (G * L ^ 8) = K' * N / L ^ 14 * G := by
        field_simp
      rw [hprod]
      have e2 : K' * (1 + G) * N / L ^ 14 = K' * N / L ^ 14 + K' * N / L ^ 14 * G := by
        ring
      rw [e2]
      have hX : 0 ≤ K' * N / L ^ 14 := by positivity
      have hinvL : 1 / L ^ 8 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL8
      nlinarith [mul_le_mul_of_nonneg_left hinvL hX]
    linarith
  have hsumE2 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤ β * N * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, 4 * N * ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have := mul_le_mul_of_nonneg_left (hE2 q hq) (sq_nonneg (q.divisors.card : ℝ))
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hmomS (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [hβ]; nlinarith
  have hCS : (∑ q ∈ S, (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|) ^ 2 ≤
      (∑ q ∈ S, |c q - P / (q.totient : ℝ)|) *
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _; exact abs_nonneg _
    · intro q _; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · intro q _; exact le_of_eq (by ring)
  exact b349_final_arith _ _ _ α β N L
    (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun q _ => abs_nonneg _)
    (Finset.sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity) (Nat.cast_nonneg _) hL hCS hsumE hsumE2

section BVCopy
open LeanLab.PNTPort.BVMax

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
the sieve remainder of `primeSequence N` at modulus `d` is `pi(N; d, N)`. -/
private theorem b349_card_dvd_primeSequence (N d : ℕ) (hd : 1 ≤ d) :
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

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
Bombieri Vinogradov for the difference sequence `{N - p : p <= N prime}`,
unconditional through `bvPi`. -/
private theorem b349_bvPrimeSequence (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ hbv
  have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
    intro d hd
    rw [mem_filter] at hd
    have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
    rw [had, b349_card_dvd_primeSequence N d (by rw [Finset.mem_Icc] at hd; omega)]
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

end BVCopy

/-- Wu 2004 page 38, display before 10.3, from Lemma 2.3: the tau weighted
Bombieri Vinogradov remainder with main term pi(N) / phi(q). -/
theorem b349_leaf_bv_weighted_pi :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        K * N / (log N) ^ 3 :=
  b349_weighted_of_bv (fun N => LeanLab.PNTPort.BVMax.liD (N : ℝ)) b349_bvPrimeSequence



/-- The weighted remainder is at most eta times Theta N for large N, from
`b349_leaf_bv_weighted_pi` and C_N at least the twin prime constant, Wu 2004 page 39. -/
theorem b349_leaf_bv_divisor_weighted :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        η * Θ N := by
  obtain ⟨B, hB, K, hK, N0, h⟩ := b349_leaf_bv_weighted_pi
  refine ⟨B, hB, fun η hη => ?_⟩
  have hc : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  set M : ℝ := K / (η * LeanLab.ChenExplicit.twinC)
  refine ⟨max N0 (max 3 ⌈Real.exp M⌉₊), fun N _ hN => le_trans (h N (le_of_max_le_left hN)) ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by
    have : 3 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
    exact_mod_cast this
  have hNe : Real.exp M ≤ N := by
    have : ⌈Real.exp M⌉₊ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogM : M ≤ log N := by
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos M) hNe
  have hlog1 : 1 < log N := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < log N := by linarith
  have hCN : LeanLab.ChenExplicit.twinC ≤ CN N := by
    unfold CN
    have := oddFactor_one_le N
    nlinarith
  have hKle : K ≤ η * LeanLab.ChenExplicit.twinC * log N := by
    have hpos : 0 < η * LeanLab.ChenExplicit.twinC := by positivity
    have : K = η * LeanLab.ChenExplicit.twinC * M := by
      simp only [M]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogM hpos.le
  unfold Θ
  rw [div_le_iff₀ (by positivity)]
  have e2 : η * (CN N * N / log N ^ 2) * log N ^ 3 = η * CN N * log N * N := by
    field_simp
  rw [e2]
  have : η * LeanLab.ChenExplicit.twinC * log N ≤ η * CN N * log N := by
    have := mul_le_mul_of_nonneg_left hCN hη.le
    exact mul_le_mul_of_nonneg_right this hlogpos.le
  nlinarith

/-- Grouping of Wu 2004 page 39: the double sum over primes p and squarefree d below
D over p with prime factors coprime to N is at most the sum over moduli q below D
coprime to N of tau q times the summand at q. -/
private theorem b349_remainder_group_le (N : ℕ) (D : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p.Coprime N) (z : ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q) :
    ∑ p ∈ P, ∑ d ∈ (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N),
      g (p * d) ≤
    ∑ q ∈ (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N), (q.divisors.card : ℝ) * g q := by
  set Q := (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N)
  set S : ℕ → Finset ℕ := fun p => (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N)
  -- maps to
  have hmaps : ∀ p ∈ P, ∀ d ∈ S p, p * d ∈ Q := by
    intro p hp d hd
    obtain ⟨hp0, hpN⟩ := hP p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdD, hsq, hfac⟩ := hd
    have hd0 : d ≠ 0 := hsq.ne_zero
    have hdlt : (d : ℝ) < D / p := Nat.lt_ceil.mp hdD
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hpd : ((p * d : ℕ) : ℝ) < D := by
      push_cast
      have := (lt_div_iff₀ hpR).mp hdlt
      linarith
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_ceil.mpr hpd, Nat.coprime_mul_iff_left.mpr ⟨hpN, ?_⟩⟩
    apply Nat.coprime_of_dvd
    intro k hk hkd hkN
    have hkmem : k ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkd, hd0⟩
    have hc := (hfac k hkmem).2
    have : k ∣ Nat.gcd k N := Nat.dvd_gcd (dvd_refl k) hkN
    rw [hc] at this
    exact hk.one_lt.ne' (Nat.dvd_one.mp this)
  have hinner : ∀ p ∈ P, ∑ d ∈ S p, g (p * d) =
      ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q := by
    intro p hp
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => p * d) (hmaps p hp)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => g q)]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro d hd
      rw [(Finset.mem_filter.mp hd).2]
  have hcard : ∀ p ∈ P, ∀ q : ℕ,
      ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) ≤ if p ∈ q.divisors then 1 else 0 := by
    intro p hp q
    obtain ⟨hp0, -⟩ := hP p hp
    have hsub : (S p).filter (fun d => p * d = q) ⊆ {q / p} := by
      intro d hd
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp hd).2
      rw [← h, Nat.mul_div_cancel_left d hp0]
    split_ifs with hdiv
    · have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    · have hempty : (S p).filter (fun d => p * d = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        apply hdiv
        obtain ⟨hd1, h⟩ := Finset.mem_filter.mp hd
        simp only [S, Finset.mem_filter] at hd1
        have hd0 : d ≠ 0 := hd1.2.1.ne_zero
        rw [Nat.mem_divisors]
        refine ⟨⟨d, h.symm⟩, ?_⟩
        rw [← h]
        exact Nat.mul_ne_zero hp0.ne' hd0
      rw [hempty]
      simp
  calc ∑ p ∈ P, ∑ d ∈ S p, g (p * d)
      = ∑ p ∈ P, ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_congr rfl hinner
    _ = ∑ q ∈ Q, ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ) * g q := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg q)
      calc ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ)
          ≤ ∑ p ∈ P, (if p ∈ q.divisors then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun p hp => hcard p hp q)
        _ = ((P.filter (fun p => p ∈ q.divisors)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (q.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)

end RemainderBVProved

/-- LEAF: Wu 2004 page 39 with page 38, the remainder terms summed over p are
negligible by the Bombieri and Vinogradov theorem at level square root N over
log N to B, after grouping m equal p d with the divisor function and Cauchy Schwarz.
Class HARD. -/
theorem leaf_remainder_bv :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) ≤ η * Θ N := by
  obtain ⟨B, hB, h⟩ := b349_leaf_bv_divisor_weighted
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨N0, hN0⟩ := h η hη
  refine ⟨N0, fun N hE hN i _ => le_trans ?_ (hN0 N hE hN)⟩
  unfold sieveRemainder
  refine b349_remainder_group_le N ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) _ ?_
    (fun p => basicSifting N p i)
    (fun q => |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)|)
    (fun q => abs_nonneg _)
  intro p hp
  simp only [Wu41.PS, Finset.mem_filter] at hp
  exact ⟨hp.2.1.pos, hp.2.2.2.2⟩

/-- LEAF: Wu 2004 page 39, size of the main term of 10.3: by Mertens' product for
the local density V p of page 5 and the prime reciprocal sum over the band from
N to kappa one to N to kappa two, the mass is O of Theta N. Class MEDIUM. -/
theorem leaf_mass_one :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
        Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨D, hD, MD, hMD⟩ := Task363.density_scale_bounded
  obtain ⟨K, hK, MK, hMK⟩ := b349v_mass_bounded
  refine ⟨D * K, mul_pos hD hK, max 2 (max MD MK), ?_⟩
  intro N hEven hN
  have hN2 : 2 ≤ N := by omega
  have hΘ := Θ_pos hN2
  have hV : 0 ≤ Task348.lowerDensity N :=
    (Task363.localDensity_pos hEven ((N : ℝ) ^ kappa1)).le
  have hscale := hMD N hEven (by omega)
  have hmass := hMK N (by omega)
  have hsum : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
      Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1)) ≤
      Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1) := by
    simp only [basicEndpoint, basicSifting, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hprop := Wu41.mem_PS.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprop.1.two_le
    have hden : 0 ≤ (p : ℝ) - 1 := by linarith
    have hcut : Task363.localDensity N p ≤ Task348.lowerDensity N := by
      rw [Task363.localDensity_split N (by positivity : 0 ≤ (N : ℝ) ^ kappa1) hprop.2.1]
      change Task348.lowerDensity N * _ ≤ Task348.lowerDensity N
      apply mul_le_of_le_one_right hV
      apply Finset.prod_le_one₀
      · intro r hr
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Wu41.mem_PS.mp hr).1.two_le
        have hrden : 0 < (r : ℝ) - 1 := by linarith
        have := (div_le_one₀ hrden).mpr (show (1 : ℝ) ≤ (r : ℝ) - 1 by linarith)
        linarith
      · intro r hr
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Wu41.mem_PS.mp hr).1.two_le
        have : 0 ≤ 1 / ((r : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
        linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hcut hden
  have hmass0 : 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
      (1 : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  calc
    _ ≤ (N : ℝ) / log N * (Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N))
    _ = ((N : ℝ) / log N * Task348.lowerDensity N) *
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1)) := by ring
    _ ≤ (D * Θ N) * K := mul_le_mul hscale hmass hmass0 (by positivity)
    _ = (D * K) * Θ N := by ring

/-- LEAF: Wu 2004 page 39, size of the main terms of 10.4: the local density at
N to kappa one is O of C_N over log N by Mertens, and the prime reciprocal sum
over the band up to N to sigma one or sigma two is bounded. Class MEDIUM. -/
theorem leaf_mass_two_three :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨D, hD, MD, hMD⟩ := Task363.density_scale_bounded
  let K : ℝ := max (log (sigma1 / kappa1) + 1) 1
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlim := b349_ps_mass_recip_tendsto (a := kappa1) (b := sigma1)
    (by norm_num [kappa1]) (by norm_num [kappa1]) (by norm_num [kappa1, sigma1])
  have he : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma1),
        (1 : ℝ) / ((p : ℝ) - 1)) ≤ log (sigma1 / kappa1) + 1 :=
    hlim.eventually (eventually_le_nhds (by linarith))
  obtain ⟨MK, hMK⟩ := eventually_atTop.1 he
  refine ⟨D * K, mul_pos hD hK, max 2 (max MD MK), ?_⟩
  intro N hEven hN i hi
  have hN2 : 2 ≤ N := by omega
  have hΘ := Θ_pos hN2
  have hscale := hMD N hEven (by omega)
  have hi1 : i ≠ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  have hEnd : basicEndpoint i ≤ sigma1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [basicEndpoint, sigma1, sigma2]
  have hsub : Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i) ⊆
      Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma1) := by
    intro p hp
    obtain ⟨hpp, hlow, hupp, hcop⟩ := Wu41.mem_PS.mp hp
    exact Wu41.mem_PS.mpr ⟨hpp, hlow, hupp.trans_le
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hEnd), hcop⟩
  have hmass : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      (1 : ℝ) / ((p : ℝ) - 1)) ≤ K := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      ((hMK N (by omega)).trans (le_max_left _ _))
    intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hmass0 : 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      (1 : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hsum : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1)) =
      Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          (1 : ℝ) / ((p : ℝ) - 1) := by
    simp only [basicSifting, if_neg hi1, b349_localDensity_fixed, Finset.mul_sum, mul_one_div]
  rw [hsum, ← mul_assoc]
  calc
    _ ≤ (D * Θ N) * K := mul_le_mul hscale hmass hmass0 (by positivity)
    _ = (D * K) * Θ N := by ring

/-! ### Glue, proved -/

/-- The three ordinary sieve counts are the sums over p of S at the basic sifting level. -/
theorem sieveTerms_basic_eq (N : ℕ) (i : Fin 12) (hi : i ∈ ({1, 2, 3} : Finset (Fin 12))) :
    sieveTerms N i = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;>
    simp [sieveTerms, basicEndpoint, basicSifting]

/-- The sieve leaves for coordinates one, two and three together. -/
theorem leaf_sieve_all (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p i)) + η)) +
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  intro η hη B hB
  obtain ⟨N1, h1⟩ := leaf_sieve_one F f h η hη B hB
  obtain ⟨N2, h2⟩ := leaf_sieve_two_three F f h η hη B hB
  refine ⟨max N1 N2, fun N hEven hN i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | hi
  · exact h1 N hEven (le_of_max_le_left hN)
  · exact h2 N hEven (le_of_max_le_right hN) i (by simpa using hi)

/-- The mass leaves for coordinates one, two and three together. -/
theorem leaf_mass_all :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨K1, hK1, M1, hM1⟩ := leaf_mass_one
  obtain ⟨K2, hK2, M2, hM2⟩ := leaf_mass_two_three
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, max 2 (max M1 M2), fun N hEven hN i hi => ?_⟩
  have hΘ : 0 ≤ Θ N := (Θ_pos (show 2 ≤ N by omega)).le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | hi
  · exact (hM1 N hEven (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hΘ)
  · exact (hM2 N hEven (by omega) i (by simpa using hi)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΘ)

/-- `basic_finite_upper`, exactly as stated in `Decomp349a`, proved from the five
leaves above. CONDITIONAL ON the LEAFs. -/
theorem basic_finite_upper_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
          sieveTerms N i ≤ basicMain F B N i + η * Θ N := by
  intro η hη
  obtain ⟨B, hB, hR⟩ := leaf_remainder_bv
  obtain ⟨K, hK, M, hM⟩ := leaf_mass_all
  obtain ⟨N1, hS⟩ := leaf_sieve_all F f h (η / (2 * K)) (by positivity) B hB
  obtain ⟨N2, hR2⟩ := hR (η / 2) (by positivity)
  refine ⟨B, hB, max M (max N1 N2), fun N hEven hN i hi => ?_⟩
  have hM' := hM N hEven (le_of_max_le_left hN) i hi
  have hR' := hR2 N hEven (le_of_max_le_right (le_of_max_le_right hN)) i hi
  have hS' := hS N hEven (le_of_max_le_left (le_of_max_le_right hN)) i hi
  rw [sieveTerms_basic_eq N i hi]
  set P := Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i)
  set X := (N : ℝ) / log N
  set D := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B
  set a : ℕ → ℝ := fun p => Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1)
  set G : ℕ → ℝ := fun p => F (log (D / p) / log (basicSifting N p i))
  set r : ℕ → ℝ := fun p => sieveRemainder N p (basicSifting N p i) (D / p)
  have hsum : ∑ p ∈ P, ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
      ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) :=
    Finset.sum_le_sum hS'
  have hsplit : ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) =
      X * ∑ p ∈ P, a p * G p + η / (2 * K) * (X * ∑ p ∈ P, a p) + ∑ p ∈ P, r p := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hmain : basicMain F B N i = X * ∑ p ∈ P, a p * G p := rfl
  have hmass : η / (2 * K) * (X * ∑ p ∈ P, a p) ≤ η / (2 * K) * (K * Θ N) :=
    mul_le_mul_of_nonneg_left hM' (by positivity)
  have hcalc : η / (2 * K) * (K * Θ N) = η / 2 * Θ N := by
    field_simp
  rw [hmain]
  linarith

end LeanLab.ChenDoubleSieve.Task349
