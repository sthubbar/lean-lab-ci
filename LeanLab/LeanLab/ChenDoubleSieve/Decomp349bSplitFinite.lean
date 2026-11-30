import LeanLab.ChenDoubleSieve.Decomp349b

/-!
Split of `Task349.switched_finite_upper`, Wu 2004 pages 40 and 41, equations 10.6
to 10.8 and 10.11. Source: https://arxiv.org/pdf/0705.1652.
Chen's switching principle turns the three switched counts into counts of primes
in the sequence N minus p q m; the linear sieve at s equal 2 and a bilinear
Bombieri and Vinogradov mean value theorem bound that count.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- The switched count of Wu 2004 page 40: for each switched pair p, q the number of
primes m with p q m at most N and N minus p q m prime. -/
def switchedCount (N : ℕ) (i : Fin 12) : ℝ :=
  ∑ q ∈ switchedPairs N i,
    (((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)

/-- The sieve remainder of the switched sequence N minus p q m, Wu 2004 page 40, at
level D equal square root N over log N to B: over squarefree d below D coprime to N,
the discrepancy between the switched multiples of d and the expected value, the sum
over the pairs of pi of N over p q, divided by phi d. -/
def switchedRemainder (N : ℕ) (i : Fin 12) (B : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
      (fun d => Squarefree d ∧ d.Coprime N),
    |(∑ q ∈ switchedPairs N i,
        (((Finset.range (N + 1)).filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
      (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
        (d.totient : ℝ)|

/-! ### Private helpers for `leaf_switching` -/

lemma rpow_mul_log_pow_le {a : ℝ} (ha : a < 1) {b : ℝ} (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ a * (Real.log N) ^ b ≤ c * (N : ℝ) := by
  have hδ : 0 < (1 - a) / 2 := by linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop b hδ).bound (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually (Filter.eventually_ge_atTop (1 / c)))
  refine ⟨max (Nat.ceil X1) (max (Nat.ceil X2) 3), ?_⟩
  intro N hN
  have hle1 : Nat.ceil X1 ≤ N := le_trans (le_max_left _ _) hN
  have hle2 : Nat.ceil X2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hle3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : X1 ≤ (N : ℝ) := le_trans (Nat.le_ceil X1) (by exact_mod_cast hle1)
  have hN2 : X2 ≤ (N : ℝ) := le_trans (Nat.le_ceil X2) (by exact_mod_cast hle2)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle3
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact Real.le_log_iff_exp_le (by linarith) |>.mpr (by
      have := Real.exp_one_lt_three
      linarith)
  have hb1 : (0 : ℝ) ≤ (Real.log N) ^ b := Real.rpow_nonneg (by linarith) b
  have hstep : (Real.log N) ^ b ≤ (N : ℝ) ^ ((1 - a) / 2) := by
    have := hX1 (N : ℝ) hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb1,
      abs_of_nonneg (Real.rpow_nonneg hN0 _), one_mul] at this
    exact this
  have hmul : (N : ℝ) ^ a * (Real.log N) ^ b ≤ (N : ℝ) ^ a * (N : ℝ) ^ ((1 - a) / 2) :=
    mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hN0 a)
  have hcomb : (N : ℝ) ^ a * (N : ℝ) ^ ((1 - a) / 2) = (N : ℝ) ^ ((1 + a) / 2) := by
    rw [← Real.rpow_add (by linarith : (0:ℝ) < N)]
    ring_nf
  have hfin : (N : ℝ) ^ ((1 + a) / 2) ≤ c * (N : ℝ) := by
    have hp := hX2 (N : ℝ) hN2
    -- N^((1-a)/2) >= 1/c  =>  N = N^((1+a)/2) * N^((1-a)/2)
    have hsplit : (N : ℝ) ^ ((1 + a) / 2) * (N : ℝ) ^ ((1 - a) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < N)]
      have hsum : (1 + a) / 2 + (1 - a) / 2 = 1 := by ring
      rw [hsum, Real.rpow_one]
    have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 + a) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hc1 : (1 : ℝ) ≤ c * (N : ℝ) ^ ((1 - a) / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hp hc.le
      have h3 : c * (1 / c) = 1 := by field_simp
      rw [h3] at h2
      exact h2
    calc (N : ℝ) ^ ((1 + a) / 2) ≤ (N : ℝ) ^ ((1 + a) / 2) * (c * (N : ℝ) ^ ((1 - a) / 2)) := by
          nlinarith
      _ = c * ((N : ℝ) ^ ((1 + a) / 2) * (N : ℝ) ^ ((1 - a) / 2)) := by ring
      _ = c * (N : ℝ) := by rw [hsplit]
  linarith [hmul, hcomb ▸ hmul, hfin]

/-! ## Counting ingredients (as in Decomp349bCoprimeRemoval / SwitchExceptions) -/

lemma card_primeFactors_le_log (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ log N / log 2 := by
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hle : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hR : (2 : ℝ) ^ N.primeFactors.card ≤ N := by exact_mod_cast h2.trans hle
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have := Real.log_le_log (by positivity) hR
  rwa [Real.log_pow] at this

lemma prime_multiples_card_le (N d : ℕ) (hd : 0 < d) :
    (((primeSequence N).filter (fun a => d ∣ a)).card : ℝ) ≤ (N : ℝ) / d + 1 := by
  have hsub : (primeSequence N).filter (fun a => d ∣ a) ⊆
      (Finset.range (N + 1)).filter (fun a => d ∣ a) := by
    intro a ha
    obtain ⟨hA, hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hda⟩
  have hmap : ∀ a ∈ (Finset.range (N + 1)).filter (fun a => d ∣ a), a / d ∈ Finset.range (N / d + 1) := by
    intro a ha
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn (fun a => a / d) ((Finset.range (N + 1)).filter (fun a => d ∣ a) : Set ℕ) := by
    intro a ha b hb hab
    have hda := (Finset.mem_filter.mp ha).2
    have hdb := (Finset.mem_filter.mp hb).2
    simp only at hab
    rw [← Nat.div_mul_cancel hda, ← Nat.div_mul_cancel hdb, hab]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_le_card_of_injOn _ hmap hinj)
  rw [Finset.card_range] at h1
  have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have h3 : (((primeSequence N).filter (fun a => d ∣ a)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1
  linarith

lemma noncoprime_card_le (N : ℕ) (hN : 1 ≤ N) :
    (((primeSequence N).filter (fun a => ¬ Nat.Coprime a N)).card : ℝ) ≤ log N / log 2 := by
  have hsub : (primeSequence N).filter (fun a => ¬ Nat.Coprime a N) ⊆
      N.primeFactors.image (fun r => N - r) := by
    intro a ha
    obtain ⟨hA, hnc⟩ := Finset.mem_filter.mp ha
    obtain ⟨p', hp'm, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hp'r, hp'⟩ := Finset.mem_filter.mp hp'm
    have hp'N : p' ≤ N := by have := Finset.mem_range.mp hp'r; omega
    obtain ⟨r, hr, hra, hrN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrp : r ∣ p' := by
      have := Nat.dvd_sub hrN hra
      rwa [Nat.sub_sub_self hp'N] at this
    have hreq : r = p' := (Nat.prime_dvd_prime_iff_eq hr hp').mp hrp
    exact Finset.mem_image.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrN, by omega⟩, by rw [hreq]⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := card_primeFactors_le_log N hN
  have h3 : (((primeSequence N).filter (fun a => ¬ Nat.Coprime a N)).card : ℝ) ≤
      (N.primeFactors.card : ℝ) := by exact_mod_cast h1
  linarith

lemma pair_exc_le (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hN : 1 ≤ N) :
    (((primeSequence N).filter (fun a => p * q ∣ a ∧
      (a = p * q ∨ p * (p * q) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) ≤
      2 + log N / log 2 + (N : ℝ) / ((p : ℝ) * (p * q)) := by
  set A := primeSequence N
  have hsub : A.filter (fun a => p * q ∣ a ∧ (a = p * q ∨ p * (p * q) ∣ a ∨ ¬ Nat.Coprime a N)) ⊆
      ({p * q} ∪ A.filter (fun a => p * (p * q) ∣ a)) ∪ A.filter (fun a => ¬ Nat.Coprime a N) := by
    intro a ha
    obtain ⟨hA, _, h⟩ := Finset.mem_filter.mp ha
    rcases h with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h⟩)
  have hd : 0 < p * (p * q) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hq.pos)
  have hm := prime_multiples_card_le N (p * (p * q)) hd
  have hc := noncoprime_card_le N hN
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at hu
  have hu' : (((A.filter (fun a => p * q ∣ a ∧
      (a = p * q ∨ p * (p * q) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℕ) : ℝ) ≤
      1 + ((A.filter (fun a => p * (p * q) ∣ a)).card : ℝ) +
        ((A.filter (fun a => ¬ Nat.Coprime a N)).card : ℝ) := by exact_mod_cast hu
  push_cast at hm
  linarith

/-! ## Harmonic telescoping bound -/

lemma telescope_log_sum {A m : ℕ} :
    ∑ i ∈ Finset.range m,
        (Real.log (((A + i + 1 : ℕ)) : ℝ) - Real.log ((A + i : ℕ) : ℝ)) =
      Real.log ((A + m : ℕ) : ℝ) - Real.log (A : ℝ) := by
  have h := Finset.sum_range_sub (fun k : ℕ => Real.log ((A + k : ℕ) : ℝ)) m
  simpa [Nat.add_assoc] using h

lemma sum_Ico_inv_le_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (1 : ℝ) / n ≤ 1 / A + Real.log B - Real.log A := by
  rcases Nat.eq_or_lt_of_le hAB with h | h
  · subst h
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hB : (0:ℝ) < (A:ℝ) := by exact_mod_cast hA
    have h1 : (0:ℝ) < 1 / (A:ℝ) := by positivity
    have h2 : 0 ≤ Real.log (A:ℝ) := Real.log_nonneg (by exact_mod_cast hA)
    linarith
  · have hstep : ∀ n : ℕ, 2 ≤ n → (1:ℝ)/n ≤ Real.log n - Real.log ((n:ℝ) - 1) := by
      intro n hn
      have hn2 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (0:ℝ) < (n:ℝ) - 1 := by
        have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        linarith
      have h1 : Real.log (((n:ℝ)-1)/(n:ℝ)) ≤ ((n:ℝ)-1)/(n:ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hn1) (ne_of_gt hn2)] at h1
      have h2 : ((n:ℝ)-1)/(n:ℝ) - 1 = -(1/(n:ℝ)) := by
        field_simp
        ring
      rw [h2] at h1
      linarith
    have hsplit : ∑ n ∈ Finset.Ico A B, (1:ℝ)/n =
        1/(A:ℝ) + ∑ n ∈ Finset.Ico (A+1) B, (1:ℝ)/n := by
      have hins : Finset.Ico A B = insert A (Finset.Ico (A+1) B) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    have htail : ∑ n ∈ Finset.Ico (A+1) B, (1:ℝ)/n ≤ Real.log ((B-1 : ℕ) : ℝ) - Real.log A := by
      have hb : ∑ n ∈ Finset.Ico (A+1) B, (1:ℝ)/n ≤
          ∑ n ∈ Finset.Ico (A+1) B, (Real.log (n:ℝ) - Real.log ((n:ℝ)-1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have := (Finset.mem_Ico.mp hn).1
        exact hstep n (by omega)
      have htel : ∑ n ∈ Finset.Ico (A+1) B, (Real.log (n:ℝ) - Real.log ((n:ℝ)-1)) =
          Real.log ((B-1 : ℕ) : ℝ) - Real.log A := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hterm : ∀ i : ℕ,
            (Real.log (((A+1) + i : ℕ) : ℝ) - Real.log ((((A+1) + i : ℕ) : ℝ) - 1)) =
              (Real.log (((A + i + 1 : ℕ)) : ℝ) - Real.log ((A + i : ℕ) : ℝ)) := by
          intro i
          have h1 : (((A+1) + i : ℕ) : ℝ) = (((A + i + 1 : ℕ)) : ℝ) := by push_cast; ring
          have h2 : ((((A + i + 1 : ℕ)) : ℝ) - 1) = ((A + i : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2]
        simp only [hterm]
        rw [telescope_log_sum]
        have hAB' : A + (B - (A+1)) = B - 1 := by omega
        rw [hAB']
      rw [← htel]
      exact hb
    have hlog : Real.log ((B-1 : ℕ) : ℝ) ≤ Real.log B := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < B - 1)) ?_
      exact_mod_cast (by omega : B - 1 ≤ B)
    linarith


lemma swp_p_ge {N : ℕ} {i : Fin 12} {x : ℕ × ℕ} (hN : 1 ≤ N)
    (hx : x ∈ switchedPairs N i) (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (N : ℝ) ^ kappa2 ≤ (x.1 : ℝ) := by
  have hprime := (switchedPairs_properties hx).1
  simp only [switchedPairs, Wu08Sum.P2, Finset.mem_filter] at hx
  have hconj := hx.2.2.2.2.2.1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk : kappa2 ≤ sigma1 := by norm_num [kappa2, sigma1]
  have hk2 : kappa2 ≤ sigma2 := by norm_num [kappa2, sigma2]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · simp only [↓reduceIte] at hconj
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hk) hconj
  · simp only [show (7 : Fin 12) ≠ 6 by decide, ↓reduceIte] at hconj
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hk2) hconj
  · simp only [show (9 : Fin 12) ≠ 6 by decide, show (9 : Fin 12) ≠ 7 by decide,
      ↓reduceIte] at hconj
    exact hconj.1

lemma swp_pq_bounds {N : ℕ} (hN : 2 ≤ N) {i : Fin 12} {x : ℕ × ℕ}
    (hx : x ∈ switchedPairs N i) (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (N : ℝ) ^ (2 * kappa2) ≤ (x.1 : ℝ) * (x.2 : ℝ) ∧ (x.1 : ℝ) * (x.2 : ℝ) < (N : ℝ) := by
  obtain ⟨hp, hq, -, -, hlt, hsqrt⟩ := switchedPairs_properties hx
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hq.pos
  have hltR : (x.1 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hlt
  have hge := swp_p_ge (by omega : 1 ≤ N) hx hi
  constructor
  · have h1 : ((N : ℝ) ^ kappa2) ^ 2 ≤ (x.1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hN0) _) hge 2
    have h2 : ((N : ℝ) ^ kappa2) ^ 2 = (N : ℝ) ^ (2 * kappa2) := by
      have hh := Real.rpow_mul (x := (N : ℝ)) (le_of_lt hN0) kappa2 ((2 : ℕ) : ℝ)
      rw [show kappa2 * ((2 : ℕ) : ℝ) = 2 * kappa2 by push_cast; ring] at hh
      rw [← Real.rpow_natCast ((N : ℝ) ^ kappa2) 2]
      exact hh.symm
    rw [← h2]
    nlinarith [h1, hltR, hp0, sq_nonneg ((x.1 : ℝ) - (x.2 : ℝ))]
  · have hsq0 : (0 : ℝ) ≤ (x.2 : ℝ) := le_of_lt hq0
    have hs : (x.2 : ℝ) ^ 2 < (N : ℝ) / (x.1 : ℝ) := (Real.lt_sqrt hsq0).mp hsqrt
    have h1 : (x.2 : ℝ) ^ 2 * (x.1 : ℝ) < (N : ℝ) := by
      rw [lt_div_iff₀ hp0] at hs; linarith
    have hq1 : (1 : ℝ) ≤ (x.2 : ℝ) := by
      exact_mod_cast (show 1 ≤ x.2 by omega)
    nlinarith [h1, hq1, hp0, hq0]

lemma swp_pq_inj {N : ℕ} {i : Fin 12} :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (switchedPairs N i : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  obtain ⟨hpa, hqa, -, -, hlta, -⟩ := switchedPairs_properties ha
  obtain ⟨hpb, hqb, -, -, hltb, -⟩ := switchedPairs_properties hb
  simp only at hab
  have h1 : a.1 = b.1 := by
    have hd : a.1 ∣ b.1 * b.2 := hab ▸ dvd_mul_right a.1 a.2
    rcases (hpa.dvd_mul).mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpa hpb).mp h
    · exfalso
      have he : a.1 = b.2 := (Nat.prime_dvd_prime_iff_eq hpa hqb).mp h
      have h2 : a.2 = b.1 := by
        have h3 : a.1 * a.2 = a.1 * b.1 := by rw [hab, he]; ring
        exact Nat.mul_left_cancel hpa.pos h3
      omega
  have h2 : a.2 = b.2 := by
    have h3 : a.1 * a.2 = a.1 * b.2 := by rw [hab, h1]
    exact Nat.mul_left_cancel hpa.pos h3
  exact Prod.ext h1 h2

lemma card_switchedPairs_le {N : ℕ} (hN : 2 ≤ N) (i : Fin 12) :
    ((switchedPairs N i).card : ℝ) ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hsub : switchedPairs N i ⊆
      Finset.range (Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3))) ×ˢ
        Finset.range (Nat.ceil (Real.sqrt (N : ℝ))) := by
    intro x hx
    obtain ⟨hp, hq, -, -, hlt, hsqrt⟩ := switchedPairs_properties hx
    have hp0 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) ≤ (x.2 : ℝ) := by positivity
    have hs : (x.2 : ℝ) ^ 2 < (N : ℝ) / (x.1 : ℝ) := (Real.lt_sqrt hq0).mp hsqrt
    have h1 : (x.2 : ℝ) ^ 2 * (x.1 : ℝ) < (N : ℝ) := by
      rw [lt_div_iff₀ hp0] at hs; linarith
    have hltR : (x.1 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hlt
    have hs2 : (x.1 : ℝ) ^ 2 < (x.2 : ℝ) ^ 2 := by nlinarith
    have hcube : (x.1 : ℝ) ^ 3 < (N : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hs2 hp0
      nlinarith [hm, h1]
    have hp13 : (x.1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h3 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
        have hh := Real.rpow_mul (x := (N : ℝ)) (le_of_lt hN0) ((1 : ℝ) / 3) ((3 : ℕ) : ℝ)
        rw [show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hh
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 3]
        exact hh.symm
      rw [← h3] at hcube
      exact (pow_lt_pow_iff_left₀ (n := 3) (le_of_lt hp0)
        (Real.rpow_nonneg (le_of_lt hN0) _) (by norm_num)).mp hcube
    have hmono : Real.sqrt ((N : ℝ) / (x.1 : ℝ)) ≤ Real.sqrt (N : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hp0]
      have hx1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hp.one_le
      nlinarith [hp0, hx1, hN0.le]
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_ceil.mpr hp13
    · rw [Finset.mem_range]
      exact Nat.lt_ceil.mpr (lt_of_lt_of_le hsqrt hmono)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have hb1 : ((Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) by positivity)
    linarith
  have hb2 : ((Nat.ceil (Real.sqrt (N : ℝ)) : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.sqrt (N : ℝ) by positivity)
    linarith
  have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
  have hprod : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have ha : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hb : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) := by
    calc (1 : ℝ) = (N : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hfin : ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * (Real.sqrt (N : ℝ) + 1) ≤
      4 * (N : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [hsq, ← hprod]
    nlinarith [ha, hb, h1le, Real.rpow_nonneg (le_of_lt hN0) ((5 : ℝ) / 6)]
  calc ((switchedPairs N i).card : ℝ)
      ≤ ((Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3)) * Nat.ceil (Real.sqrt (N : ℝ)) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℕ) : ℝ) *
          ((Nat.ceil (Real.sqrt (N : ℝ)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * (Real.sqrt (N : ℝ) + 1) := by
        apply mul_le_mul hb1 hb2 (by positivity) (by positivity)
    _ ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6) := hfin


lemma sum_div_pq_le {N : ℕ} (hN : 3 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    ∑ x ∈ switchedPairs N i, (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2)) ≤
      2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N := by
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hpt : ∀ x ∈ switchedPairs N i, (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2)) ≤
      (N : ℝ) ^ (1 - kappa2) * (1 / (((x.1 * x.2 : ℕ)) : ℝ)) := by
    intro x hx
    obtain ⟨hp, hq, -, -, hlt, hsqrt⟩ := switchedPairs_properties hx
    have hp0 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hq.pos
    have hge := swp_p_ge (by omega : 1 ≤ N) hx hi
    have hkey : (N : ℝ) ≤ (N : ℝ) ^ (1 - kappa2) * (x.1 : ℝ) := by
      have h1 : (N : ℝ) ^ (1 - kappa2) * (N : ℝ) ^ kappa2 = (N : ℝ) := by
        rw [← Real.rpow_add hN0]
        rw [show (1 - kappa2) + kappa2 = 1 by ring, Real.rpow_one]
      nlinarith [h1, hge, Real.rpow_nonneg (le_of_lt hN0) (1 - kappa2)]
    have hcast : (((x.1 * x.2 : ℕ)) : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := Nat.cast_mul _ _
    rw [hcast, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hkey (le_of_lt (mul_pos hp0 hq0))
    nlinarith [hm]
  have hsum : ∑ x ∈ switchedPairs N i, (1 / (((x.1 * x.2 : ℕ)) : ℝ)) ≤ 2 * Real.log N := by
    have hinj := swp_pq_inj (N := N) (i := i)
    have hu : ∑ x ∈ switchedPairs N i, (1 / (((x.1 * x.2 : ℕ)) : ℝ)) =
        ∑ n ∈ (switchedPairs N i).image (fun x : ℕ × ℕ => x.1 * x.2), (1 / (n : ℝ)) :=
      (Finset.sum_image (f := fun n : ℕ => (1 / (n : ℝ))) hinj).symm
    rw [hu]
    have hsub : (switchedPairs N i).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆
        Finset.Ico (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) N := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hge, hlt⟩ := swp_pq_bounds hN2 hx hi
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · exact Nat.ceil_le.mpr (by rw [Nat.cast_mul]; exact hge)
      · exact_mod_cast hlt
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => by positivity)) ?_
    have hA1 : 1 ≤ Nat.ceil ((N : ℝ) ^ (2 * kappa2)) := by
      have hpos : (0 : ℝ) < (N : ℝ) ^ (2 * kappa2) := Real.rpow_pos_of_pos hN0 _
      exact Nat.ceil_pos.mpr hpos
    have hAB : Nat.ceil ((N : ℝ) ^ (2 * kappa2)) ≤ N := by
      rw [Nat.ceil_le]
      calc (N : ℝ) ^ (2 * kappa2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2])
        _ = (N : ℝ) := Real.rpow_one _
    have hb := sum_Ico_inv_le_log hA1 hAB
    have hlogA : 2 * kappa2 * Real.log N ≤ Real.log (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) := by
      have h1 : Real.log ((N : ℝ) ^ (2 * kappa2)) ≤
          Real.log (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) := by
        refine Real.log_le_log (Real.rpow_pos_of_pos hN0 _) (Nat.le_ceil _)
      rw [Real.log_rpow hN0] at h1
      linarith
    have h1A : 1 / (Nat.ceil ((N : ℝ) ^ (2 * kappa2)) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hA1
    have step1 : ∑ n ∈ Finset.Ico (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) N, (1 : ℝ) / n ≤
        1 + Real.log N - Real.log (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) := by
      linarith [hb, h1A]
    have step2 : (1 : ℝ) + Real.log N - Real.log (Nat.ceil ((N : ℝ) ^ (2 * kappa2))) ≤
        1 + Real.log N - 2 * kappa2 * Real.log N := by linarith [hlogA]
    have step3 : (1 : ℝ) + Real.log N - 2 * kappa2 * Real.log N ≤ 2 * Real.log N := by
      have h0 : (0 : ℝ) ≤ kappa2 := by norm_num [kappa2]
      nlinarith [hlog, h0]
    linarith [step1, step2, step3]
  calc ∑ x ∈ switchedPairs N i, (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2))
      ≤ ∑ x ∈ switchedPairs N i, (N : ℝ) ^ (1 - kappa2) * (1 / (((x.1 * x.2 : ℕ)) : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (N : ℝ) ^ (1 - kappa2) * ∑ x ∈ switchedPairs N i, (1 / (((x.1 * x.2 : ℕ)) : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (1 - kappa2) * (2 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (le_of_lt hN0) _)
    _ = 2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N := by
        have he : (1 : ℝ) - kappa2 = (221 : ℝ) / 250 := by norm_num [kappa2]
        rw [he]
        ring


lemma exceptions_sum :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        ∑ q ∈ switchedPairs N i,
          (2 + Real.log N / Real.log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤ η * Θ N := by
  intro η hη
  have htwin : (0 : ℝ) < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  obtain ⟨M1, hM1⟩ := rpow_mul_log_pow_le (a := (5 : ℝ) / 6) (by norm_num)
    (b := ((2 : ℕ) : ℝ)) (by norm_num)
    (c := η * LeanLab.ChenExplicit.twinC / 24) (by positivity)
  obtain ⟨M2, hM2⟩ := rpow_mul_log_pow_le (a := (5 : ℝ) / 6) (by norm_num)
    (b := ((3 : ℕ) : ℝ)) (by norm_num)
    (c := η * LeanLab.ChenExplicit.twinC / 24) (by positivity)
  obtain ⟨M3, hM3⟩ := rpow_mul_log_pow_le (a := (221 : ℝ) / 250) (by norm_num)
    (b := ((3 : ℕ) : ℝ)) (by norm_num)
    (c := η * LeanLab.ChenExplicit.twinC / 6) (by positivity)
  refine ⟨max 3 (max M1 (max M2 M3)), ?_⟩
  intro N hEven hN i hi
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hM1' : M1 ≤ N :=
    le_trans (le_trans (le_max_left M1 (max M2 M3)) (le_max_right 3 _)) hN
  have hM2' : M2 ≤ N :=
    le_trans (le_trans (le_trans (le_max_left M2 M3) (le_max_right M1 _))
      (le_max_right 3 _)) hN
  have hM3' : M3 ≤ N :=
    le_trans (le_trans (le_trans (le_max_right M2 M3) (le_max_right M1 _))
      (le_max_right 3 _)) hN
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hlogpos : (0 : ℝ) < Real.log N := lt_of_lt_of_le one_pos hlog
  have hl2 : (0 : ℝ) < Real.log N ^ 2 := by positivity
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- the Theta lower bound
  have hfac : ∀ a : ℕ, 2 < a → (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
    intro a ha2
    have h2 : (2 : ℝ) < (a : ℝ) := by exact_mod_cast ha2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hprod : ∀ S : Finset ℕ, (∀ a ∈ S, 2 < a) →
      (1 : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha]
        have hmem : 2 < a := h a (Finset.mem_insert_self a s)
        have h1 : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := hfac a hmem
        have h0 : (0 : ℝ) < ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
          have h2 : (2 : ℝ) < (a : ℝ) := by exact_mod_cast hmem
          apply div_pos <;> linarith
        have ih' : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
        nlinarith [h1, ih', h0, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ih')]
  have hodd : (1 : ℝ) ≤ oddFactor N := by
    unfold oddFactor
    exact hprod (N.primeFactors.filter (2 < ·)) (fun a ha => (Finset.mem_filter.mp ha).2)
  have hTheta : LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
    have h1 : LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 ≤
        oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
      rw [div_le_div_iff₀ hl2 hl2]
      have hc : (0 : ℝ) < LeanLab.ChenExplicit.twinC * (N : ℝ) * Real.log N ^ 2 :=
        by positivity
      nlinarith [hodd, hc]
    have h2 : Θ N = oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
      unfold Θ CN
      ring
    linarith [h1, h2]
  -- the three power bounds
  have hA1 : (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N ^ 2 ≤
      (η * LeanLab.ChenExplicit.twinC / 24) * (N : ℝ) := by
    simpa [Real.rpow_natCast] using hM1 N hM1'
  have hA2 : (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 24) * (N : ℝ) := by
    simpa [Real.rpow_natCast] using hM2 N hM2'
  have hA3 : (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 6) * (N : ℝ) := by
    simpa [Real.rpow_natCast] using hM3 N hM3'
  -- the cardinality and the reciprocal sum
  have hcard := card_switchedPairs_le hN2 i
  have hsum2 := sum_div_pq_le hN3 hi
  have hclog : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [Real.log_two_gt_d9, hlogpos]
  set P := switchedPairs N i with hP
  have hsumeq : ∑ q ∈ P, (2 + Real.log N / Real.log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) =
      ((P.card : ℕ) : ℝ) * (2 + Real.log N / Real.log 2) +
        ∑ q ∈ P, (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard0 : (0 : ℝ) ≤ ((P.card : ℕ) : ℝ) := by positivity
  have hAp : (0 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (le_of_lt hN0) _
  have hBp : (0 : ℝ) ≤ (N : ℝ) ^ ((221 : ℝ) / 250) := Real.rpow_nonneg (le_of_lt hN0) _
  have htot : ∑ q ∈ P, (2 + Real.log N / Real.log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤
      8 * (N : ℝ) ^ ((5 : ℝ) / 6) + 8 * (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N +
        2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N := by
    rw [hsumeq]
    have hbA : ((P.card : ℕ) : ℝ) * (2 + Real.log N / Real.log 2) ≤
        8 * (N : ℝ) ^ ((5 : ℝ) / 6) + 8 * (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N := by
      nlinarith [hcard, hclog, hcard0, hAp, hlogpos.le]
    linarith [hbA, hsum2]
  have hbt : (8 * (N : ℝ) ^ ((5 : ℝ) / 6) + 8 * (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N +
        2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N) * Real.log N ^ 2 ≤
      η * LeanLab.ChenExplicit.twinC * (N : ℝ) := by
    have e : (8 * (N : ℝ) ^ ((5 : ℝ) / 6) + 8 * (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N +
        2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N) * Real.log N ^ 2 =
        8 * ((N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N ^ 2) +
        8 * ((N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N ^ 3) +
        2 * ((N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N ^ 3) := by
      ring
    rw [e]
    nlinarith [hA1, hA2, hA3]
  calc ∑ q ∈ P, (2 + Real.log N / Real.log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)))
      ≤ 8 * (N : ℝ) ^ ((5 : ℝ) / 6) + 8 * (N : ℝ) ^ ((5 : ℝ) / 6) * Real.log N +
        2 * (N : ℝ) ^ ((221 : ℝ) / 250) * Real.log N := htot
    _ ≤ η * LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
        rw [le_div_iff₀ hl2]
        exact hbt
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2) := by ring
    _ ≤ η * Θ N := mul_le_mul_of_nonneg_left hTheta hη.le

/-- Wu 2004 page 40, Chen's switching for one pair: an element a of A_{pq} sifted at z
by the primes not dividing N p is p q m with m prime, unless a equals p q, p squared q
divides a, or a has a factor in common with N; here N is below p q z squared. -/
private theorem sw_pair_le (N p q : ℕ) (z : ℝ) (hp : p.Prime) (hq : q.Prime)
    (hz : (N : ℝ) < p * q * z ^ 2) (hz0 : 0 ≤ z) :
    (Wu41.S (primeSequence N) (p * q) (N * p) z : ℝ) ≤
      (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ p * q * m ≤ N ∧ (N - p * q * m).Prime)).card : ℝ) +
      (((primeSequence N).filter (fun a => p * q ∣ a ∧
        (a = p * q ∨ p * (p * q) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) := by
  set A := primeSequence N
  set E := A.filter (fun a => p * q ∣ a ∧ (a = p * q ∨ p * (p * q) ∣ a ∨ ¬ Nat.Coprime a N))
  set G := A.filter (fun a => p * q ∣ a ∧ Wu41.Sifted (N * p) z a)
  set M := (Finset.range (N + 1)).filter
    (fun m => m.Prime ∧ p * q * m ≤ N ∧ (N - p * q * m).Prime)
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hS : Wu41.S A (p * q) (N * p) z = G.card := rfl
  have hsplit : G ⊆ G.filter (fun a => a ∉ E) ∪ E := by
    intro a ha
    by_cases h : a ∈ E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
  have hmaps : ∀ a ∈ G.filter (fun a => a ∉ E), a / (p * q) ∈ M := by
    intro a ha
    obtain ⟨hG, hnE⟩ := Finset.mem_filter.mp ha
    obtain ⟨hA, hdvd, hsift⟩ := Finset.mem_filter.mp hG
    obtain ⟨p', hp'mem, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hp'r, hp'⟩ := Finset.mem_filter.mp hp'mem
    have hp'N : p' ≤ N := by have := Finset.mem_range.mp hp'r; omega
    have hnot : ¬ (N - p' = p * q ∨ p * (p * q) ∣ N - p' ∨ ¬ Nat.Coprime (N - p') N) := by
      intro h; exact hnE (Finset.mem_filter.mpr ⟨hA, hdvd, h⟩)
    push Not at hnot
    obtain ⟨hne, hnp, hcop⟩ := hnot
    obtain ⟨m, hm⟩ := hdvd
    have hmdiv : (N - p') / (p * q) = m := by rw [hm]; exact Nat.mul_div_cancel_left m hpq0
    rw [hmdiv]
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h0 : N - p' = 0 := by simpa using hm
      rw [h0, Nat.coprime_zero_left] at hcop
      have := hp'.two_le
      omega
    have hm1 : m ≠ 1 := by rintro rfl; exact hne (by rw [hm, mul_one])
    have hmprime : m.Prime := by
      by_contra hmp
      have hm2 : 2 ≤ m := by omega
      set r := m.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrm : r ∣ m := Nat.minFac_dvd m
      have hra : r ∣ N - p' := hm ▸ dvd_mul_of_dvd_right hrm _
      by_cases hrz : (r : ℝ) < z
      · by_cases hrD : r ∣ N * p
        · rcases (Nat.Prime.dvd_mul hr).mp hrD with hrN | hrp
          · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hra, hrN⟩ hcop
          · have hrp' : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
            apply hnp
            rw [hrp'] at hrm
            obtain ⟨k, hk⟩ := hrm
            rw [hm, hk]
            exact ⟨k, by ring⟩
        · exact hsift r hr hrz hrD hra
      · push Not at hrz
        have hsq : r ^ 2 ≤ m := by
          have := Nat.minFac_sq_le_self (by omega : 0 < m) hmp
          simpa [pow_two] using this
        have hle : p * q * m ≤ N := by rw [← hm]; omega
        have hmR : (r : ℝ) ^ 2 ≤ m := by exact_mod_cast hsq
        have hzr : z ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hrz 2
        have hleR : (p : ℝ) * q * m ≤ N := by exact_mod_cast hle
        have hpqR : (0 : ℝ) < p * q := by exact_mod_cast hpq0
        nlinarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hmprime, ?_, ?_⟩
    · have : m ≤ p * q * m := Nat.le_mul_of_pos_left m hpq0
      omega
    · rw [← hm]; omega
    · rw [← hm]
      have : N - (N - p') = p' := by omega
      rw [this]; exact hp'
  have hinj : Set.InjOn (fun a => a / (p * q)) (G.filter (fun a => a ∉ E) : Set ℕ) := by
    intro a ha b hb hab
    have hda := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
    have hdb := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
    simp only at hab
    rw [← Nat.div_mul_cancel hda, ← Nat.div_mul_cancel hdb, hab]
  have hcard1 : (G.filter (fun a => a ∉ E)).card ≤ M.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  rw [hS]
  exact_mod_cast (by omega : G.card ≤ M.card + E.card)


/-- Wu 2004 page 40: membership in the switched pairs gives prime coordinates and the
defining bounds. -/
private theorem sw_mem {N : ℕ} {i : Fin 12} {q : ℕ × ℕ} (hq : q ∈ switchedPairs N i) :
    q.1.Prime ∧ q.2.Prime ∧
      (if i = 6 then (N : ℝ) ^ sigma1 ≤ q.1 else
        if i = 7 then (N : ℝ) ^ sigma2 ≤ q.1 else
          (N : ℝ) ^ kappa2 ≤ q.1 ∧ (q.1 : ℝ) < (N : ℝ) ^ sigma2 ∧
            (N : ℝ) ^ sigma2 ≤ q.2) ∧ q.1 < q.2 := by
  simp only [switchedPairs, Wu08Sum.P2, Finset.mem_filter] at hq
  exact ⟨hq.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1⟩

/-- Wu 2004 page 40, the size condition of the switching: N is below p q z squared, with
z equal q for coordinates six and seven, from p q cubed above N. -/
private theorem sw_size_q {N p q : ℕ} {σ : ℝ} (hN : 1 ≤ N) (hσ : 1 / 4 ≤ σ)
    (hp : (N : ℝ) ^ σ ≤ p) (hpq : p < q) : (N : ℝ) < p * q * (q : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℝ) ≤ ((N : ℝ) ^ σ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ (σ * ((4 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hp0 : (0 : ℝ) ≤ (N : ℝ) ^ σ := by positivity
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hp4 : ((N : ℝ) ^ σ) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ hp0 hp 4
  have hpp : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have : (p : ℝ) ^ 4 < p * q * q ^ 2 := by
    have h1 : (p : ℝ) ^ 3 < (q : ℝ) ^ 3 := pow_lt_pow_left₀ hpq' hpp.le (by norm_num)
    nlinarith
  linarith

/-- Wu 2004 page 40, the size condition for coordinate nine: p q times N to two sigma one
is above N since kappa2 plus sigma2 plus 2 sigma1 exceeds 1. -/
private theorem sw_size_nine {N p q : ℕ} (hN : 2 ≤ N) (hp : (N : ℝ) ^ kappa2 ≤ p)
    (hq : (N : ℝ) ^ sigma2 ≤ q) : (N : ℝ) < p * q * ((N : ℝ) ^ sigma1) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hprod : (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 * ((N : ℝ) ^ sigma1) ^ 2 =
      (N : ℝ) ^ (kappa2 + sigma2 + 2 * sigma1) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    push_cast; ring_nf
  have hlt : (N : ℝ) < (N : ℝ) ^ (kappa2 + sigma2 + 2 * sigma1) := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num [kappa2, sigma2, sigma1])
  have h1 : (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 ≤ p * q :=
    mul_le_mul hp hq (by positivity) (le_trans (by positivity) hp)
  have h2 : (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 * ((N : ℝ) ^ sigma1) ^ 2 ≤
      p * q * ((N : ℝ) ^ sigma1) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith


/-- Wu 2004 page 40, the exceptions of Chen's switching summed. -/
private theorem switch_exceptions :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        ∑ q ∈ switchedPairs N i, (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) ≤
          η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := exceptions_sum η hη
  refine ⟨max N0 1, fun N hEven hN i hi => ?_⟩
  refine le_trans (Finset.sum_le_sum fun q hq => ?_)
    (hN0 N hEven (le_of_max_le_left hN) i hi)
  obtain ⟨hp, hq', -, -⟩ := (switchedPairs_properties hq)
  exact pair_exc_le N q.1 q.2 hp hq' (le_of_max_le_right hN)

/-- LEAF: Wu 2004 page 40, Chen's switching principle before 10.6: writing N minus
p' as p q m, the sifting conditions and the size bounds p q cubed above N, or
p q times N to two sigma one above N for coordinate nine, force m to be prime
up to O of N to one minus epsilon exceptions from m equal 1, p dividing m or a
prime factor of N. Class MEDIUM. -/
theorem leaf_switching :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        sieveTerms N i ≤ switchedCount N i + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := switch_exceptions η hη
  refine ⟨max N0 2, fun N hEven hN i hi => ?_⟩
  have hE := hN0 N hEven (le_of_max_le_left hN) i hi
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  refine le_trans ?_ (add_le_add (le_refl (switchedCount N i)) hE)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · show ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ sigma1 ≤ p ∧ p < q ∧
        (q : ℝ) < Real.sqrt ((N : ℝ) / p)),
        Wu41.S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℕ) : ℝ) ≤ _
    have hset : Wu08Sum.P2 N (fun p q => (N : ℝ) ^ sigma1 ≤ p ∧ p < q ∧
        (q : ℝ) < Real.sqrt ((N : ℝ) / p)) = switchedPairs N 6 := by
      simp only [switchedPairs]
      rfl
    push_cast
    rw [hset, switchedCount, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hp, hq', hc, hpq⟩ := sw_mem hq
    simp only [↓reduceIte] at hc
    exact sw_pair_le N q.1 q.2 q.2 hp hq'
      (sw_size_q (by omega) (by norm_num [sigma1]) hc hpq) (by positivity)
  · show ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ sigma2 ≤ p ∧ p < q ∧
        (q : ℝ) < Real.sqrt ((N : ℝ) / p)),
        Wu41.S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℕ) : ℝ) ≤ _
    have hset : Wu08Sum.P2 N (fun p q => (N : ℝ) ^ sigma2 ≤ p ∧ p < q ∧
        (q : ℝ) < Real.sqrt ((N : ℝ) / p)) = switchedPairs N 7 := by
      simp only [switchedPairs]
      rfl
    push_cast
    rw [hset, switchedCount, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hp, hq', hc, hpq⟩ := sw_mem hq
    simp only [show (7 : Fin 12) ≠ 6 by decide, ↓reduceIte] at hc
    exact sw_pair_le N q.1 q.2 q.2 hp hq'
      (sw_size_q (by omega) (by norm_num [sigma2]) hc hpq) (by positivity)
  · show ((∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa2 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ sigma2 ∧
        (N : ℝ) ^ sigma2 ≤ q ∧ (q : ℝ) < Real.sqrt ((N : ℝ) / p)),
        Wu41.S (primeSequence N) (q.1 * q.2) (N * q.1) ((N : ℝ) ^ sigma1) : ℕ) : ℝ) ≤ _
    have hset : Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa2 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ sigma2 ∧
        (N : ℝ) ^ sigma2 ≤ q ∧ (q : ℝ) < Real.sqrt ((N : ℝ) / p)) = switchedPairs N 9 := by
      simp only [switchedPairs, Wu08Sum.P2, show (9 : Fin 12) ≠ 6 by decide,
        show (9 : Fin 12) ≠ 7 by decide, ↓reduceIte]
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, by exact_mod_cast h6.trans_le h7, h8⟩
      · rintro ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, _, h8⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    push_cast
    rw [hset, switchedCount, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hp, hq', hc, hpq⟩ := sw_mem hq
    simp only [show (9 : Fin 12) ≠ 6 by decide, show (9 : Fin 12) ≠ 7 by decide,
      ↓reduceIte] at hc
    exact sw_pair_le N q.1 q.2 _ hp hq' (sw_size_nine hN2 hc.1 hc.2.2) (by positivity)

/-- LEAF: Wu 2004 pages 40 and 41, equations 10.6 to 10.8 and 10.11: the linear
sieve upper bound with s equal 2 applied to the switched sequence at level D and
sifting level D to one half, with F 2 equal e to gamma, the Mertens product for
the local density and the prime number theorem for pi of N over p q, which gives
8 C_N N over log N times the switched sum. Class HARD. -/
theorem leaf_switched_sieve :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedCount N i ≤ switchedMain N i + η * Θ N + switchedRemainder N i B := by
  intro η hη B hB
  use 1
  intro N hEven hN i hi
  have h₁ : switchedCount N i ≤ switchedMain N i + η * Θ N + switchedRemainder N i B := by sorry
  exact h₁

/-- LEAF: Wu 2004 page 40, the remainder of the switched sequence is negligible by
the bilinear mean value theorem of Bombieri and Vinogradov type cited there, at
level square root N over log N to B. Class HARD. -/
theorem leaf_switched_remainder :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedRemainder N i B ≤ η * Θ N := by
  sorry

/-- `switched_finite_upper`, exactly as stated in `Decomp349b`, proved from the three
leaves above. CONDITIONAL ON the LEAFs. -/
theorem switched_finite_upper_of_leaves :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
          sieveTerms N i ≤ switchedMain N i + η * Θ N := by
  intro η hη
  obtain ⟨B, hB, hR⟩ := leaf_switched_remainder
  obtain ⟨N1, h1⟩ := leaf_switching (η / 3) (by positivity)
  obtain ⟨N2, h2⟩ := leaf_switched_sieve (η / 3) (by positivity) B hB
  obtain ⟨N3, h3⟩ := hR (η / 3) (by positivity)
  refine ⟨max N1 (max N2 N3), fun N hEven hN i hi => ?_⟩
  have a1 := h1 N hEven (le_of_max_le_left hN) i hi
  have a2 := h2 N hEven (le_of_max_le_left (le_of_max_le_right hN)) i hi
  have a3 := h3 N hEven (le_of_max_le_right (le_of_max_le_right hN)) i hi
  linarith

end LeanLab.ChenDoubleSieve.Task349
