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
private theorem sum_fiber_ite {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → ℕ) (M : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hM : ∀ x ∈ T, f x ≤ M) :
    ∑ n ∈ Finset.range (M + 1),
        (if p n then ((T.filter (fun x => f x = n)).card : ℝ) else 0)
      = ((T.filter (fun x => p (f x))).card : ℝ) := by
  classical
  let T' : Finset α := T.filter (fun x => p (f x))
  have hmaps : Set.MapsTo f ↑T' ↑(Finset.range (M + 1)) := by
    intro x hx
    simp only [T', Finset.mem_coe, Finset.mem_filter] at hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM x hx.1))
  have hcard := Finset.card_eq_sum_card_fiberwise (s := T') (t := Finset.range (M + 1))
    (f := f) hmaps
  have hterm : ∀ n ∈ Finset.range (M + 1),
      (if p n then ((T.filter (fun x => f x = n)).card : ℝ) else 0)
        = (((T'.filter (fun x => f x = n)).card : ℕ) : ℝ) := by
    intro n _
    by_cases hp : p n
    · rw [if_pos hp]
      have hfilt : T.filter (fun x => f x = n) = T'.filter (fun x => f x = n) := by
        ext x
        simp only [T', Finset.mem_filter]
        constructor
        · rintro ⟨hx, hfx⟩
          exact ⟨⟨hx, by rw [hfx]; exact hp⟩, hfx⟩
        · rintro ⟨⟨hx, _⟩, hfx⟩
          exact ⟨hx, hfx⟩
      rw [hfilt]
    · rw [if_neg hp]
      have hempty : T'.filter (fun x => f x = n) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [T', Finset.mem_filter] at hx
        exact hp (hx.2 ▸ hx.1.2)
      rw [hempty]
      simp
  calc ∑ n ∈ Finset.range (M + 1),
        (if p n then ((T.filter (fun x => f x = n)).card : ℝ) else 0)
      = ∑ n ∈ Finset.range (M + 1),
          (((T'.filter (fun x => f x = n)).card : ℕ) : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = ((∑ n ∈ Finset.range (M + 1),
          (T'.filter (fun x => f x = n)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ = (T'.card : ℝ) := by rw [hcard]
private theorem sws_PS_squarefree (N : ℕ) (z : ℝ) :
    Squarefree (∏ p ∈ Wu41.PS N 0 z, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq)
  · intro p hp
    exact (Wu41.mem_PS.mp hp).1.squarefree
private theorem sws_PS_primeFactors (N : ℕ) (z : ℝ) :
    (∏ p ∈ Wu41.PS N 0 z, p).primeFactors = Wu41.PS N 0 z :=
  Nat.primeFactors_prod (fun p hp => (Wu41.mem_PS.mp hp).1)
private theorem sws_PS_three_le (N : ℕ) (z : ℝ) (hN : Even N) {p : ℕ}
    (hp : p ∈ Wu41.PS N 0 z) : 3 ≤ p := by
  have hpP := (Wu41.mem_PS.mp hp).1
  have hcop := (Wu41.mem_PS.mp hp).2.2.2
  by_contra hlt
  have h2 : p = 2 := by have := hpP.two_le; omega
  subst h2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (even_iff_two_dvd.mp hN)
private theorem sws_sieve_instance (N : ℕ) (i : Fin 12) (z : ℝ) (hE : Even N) :
    ∃ s : BoundingSieve,
      s.support = Finset.range (N + 1) ∧
      s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p) ∧
      (∀ n : ℕ, s.weights n =
        ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            N - x.1.1 * x.1.2 * x.2 = n)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairs N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) ∧
      s.totalMass = (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = Task363.localDensity N z := by
  classical
  set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hP
  have hsq : Squarefree P := sws_PS_squarefree N z
  have hpf : P.primeFactors = Wu41.PS N 0 z := sws_PS_primeFactors N z
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (switchedPairs N i)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  let w : ℕ → ℝ := fun n =>
    (Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T) : ℝ)
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  refine ⟨BoundingSieve.mk (Finset.range (N + 1)) P hsq w (fun _ => by positivity)
    (∑ q ∈ switchedPairs N i,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) nu hnu_mult ?_ ?_,
    rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro p hp hpd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩
    rw [hpf] at hmem
    have hp3 := sws_PS_three_le N z hE hmem
    rw [hnu, Nat.totient_prime hp]
    have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  · intro p hp hpd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩
    rw [hpf] at hmem
    have hp3 := sws_PS_three_le N z hE hmem
    rw [hnu, Nat.totient_prime hp]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < p - 1))]
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    linarith
  · intro n
    rfl
  · intro p hp
    show nu p = 1 / ((p : ℝ) - 1)
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  · intro d _
    show nu d = 1 / (d.totient : ℝ)
    rw [hnu]
  · show (∏ p ∈ P.primeFactors, (1 - nu p)) = Task363.localDensity N z
    rw [Task363.localDensity, hpf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
private theorem sws_siftedSum_eq (N : ℕ) (i : Fin 12) (z : ℝ) (s : BoundingSieve)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_P : s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) :
    s.siftedSum =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2))
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (switchedPairs N i)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hM : ∀ x ∈ T, N - x.1.1 * x.1.2 * x.2 ≤ N := fun x _ => Nat.sub_le _ _
  have h := sum_fiber_ite T (fun x : (ℕ × ℕ) × ℕ => N - x.1.1 * x.1.2 * x.2) N
    (fun n => Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) n) hM
  have hsift : s.siftedSum = ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime s.prodPrimes n then s.weights n else 0) := by
    rw [BoundingSieve.siftedSum, hs_sup]
  rw [hsift]
  have hcongr : ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime s.prodPrimes n then s.weights n else 0)
    = ∑ n ∈ Finset.range (N + 1),
      (if Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) n then
        ((Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [hs_P, hs_w n]
  rw [hcongr]
  exact h
private theorem sws_multSum_eq (N : ℕ) (i : Fin 12) (z : ℝ) (d : ℕ) (s : BoundingSieve)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)) :
    s.multSum d =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          d ∣ N - x.1.1 * x.1.2 * x.2)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (switchedPairs N i)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hM : ∀ x ∈ T, N - x.1.1 * x.1.2 * x.2 ≤ N := fun x _ => Nat.sub_le _ _
  have h := sum_fiber_ite T (fun x : (ℕ × ℕ) × ℕ => N - x.1.1 * x.1.2 * x.2) N
    (fun n => d ∣ n) hM
  have hmulti : s.multSum d = ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then s.weights n else 0) := by
    rw [BoundingSieve.multSum, hs_sup]
  rw [hmulti]
  have hcongr : ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then s.weights n else 0)
    = ∑ n ∈ Finset.range (N + 1),
      (if d ∣ n then
        ((Finset.card (Finset.filter (fun x => N - x.1.1 * x.1.2 * x.2 = n) T)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [hs_w n]
  rw [hcongr]
  exact h
private theorem sws_T_filter_card_eq_sum (N : ℕ) (i : Fin 12) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        p (N - x.1.1 * x.1.2 * x.2))
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairs N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) =
      ∑ q ∈ switchedPairs N i,
        (Finset.card (Finset.filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m))
          (Finset.range (N + 1)))) := by
  classical
  let A := switchedPairs N i
  let B := Finset.filter Nat.Prime (Finset.range (N + 1))
  have h1 : Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        p (N - x.1.1 * x.1.2 * x.2))
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product A B)))
      = ∑ x ∈ Finset.product A B,
          (if x.1.1 * x.1.2 * x.2 ≤ N ∧ p (N - x.1.1 * x.1.2 * x.2) then (1 : ℕ) else 0) := by
    rw [Finset.filter_filter, Finset.card_filter]
  rw [h1]
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_filter]
  have h2 : Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m))
        (Finset.range (N + 1)))
      = ∑ m ∈ Finset.range (N + 1),
          (if m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m) then (1 : ℕ) else 0) := by
    rw [Finset.card_filter]
  rw [h2]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Prime
  · by_cases h : q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m)
    · simp [hm, h]
    · simp [hm, h]
  · have : ¬ (m.Prime ∧ q.1 * q.2 * m ≤ N ∧ p (N - q.1 * q.2 * m)) := fun hh => hm hh.1
    simp [hm, this]
private theorem sws_LinearDensity (K : ℝ)
    (hK : ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w))
    (s : BoundingSieve) (N : ℕ) (z : ℝ) (hEven : Even N)
    (hP : s.prodPrimes = (∏ q ∈ Wu41.PS N 0 z, q))
    (hnu : ∀ q ∈ s.prodPrimes.primeFactors, s.nu q = 1 / ((q : ℝ) - 1)) :
    LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
  intro w w' hw hww'
  set S := s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have hpP : p ∈ (∏ q ∈ Wu41.PS N 0 z, q).primeFactors := by rw [← hP]; exact hp1
    have hpPS : p ∈ Wu41.PS N 0 z := by rw [sws_PS_primeFactors N z] at hpP; exact hpP
    exact ⟨Nat.prime_of_mem_primeFactors hp1, sws_PS_three_le N z hEven hpPS, hp2, hp3⟩
  have hprod : ∏ p ∈ S, (1 - s.nu p)⁻¹ = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hnu p (Finset.mem_filter.mp hp).1]
  show ∏ p ∈ S, (1 - s.nu p)⁻¹ ≤ log w' / log w * (1 + K / log w)
  rw [hprod]
  exact hK S w w' hw hww' hS

private theorem mertensConst_nn_f :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith
private theorem primeBlock_le_f {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_f
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := by
    intro z hz
    rw [hC]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime)
      ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY
    linarith [hSY, hSX]
  have hlogdiv : Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ))
      = Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) := by
    rw [Real.log_div hlogY.ne' hlogX.ne']
  have hEY : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) ≤ C / Real.log (Y : ℝ) := (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX : -(C / Real.log (X : ℝ)) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX
      (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  have hstep1 : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)
      ≤ C / Real.log (Y : ℝ) + C / Real.log (X : ℝ) := by linarith [hEY, hEX]
  have hstep2 : C / Real.log (Y : ℝ) + C / Real.log (X : ℝ)
      ≤ C / Real.log (X : ℝ) + C / Real.log (X : ℝ) := by linarith [hCY]
  rw [hsplit, hlogdiv, hC]
  linarith [hstep1, hstep2]
private theorem local_factor_split_f {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring
private theorem extra_factor_tail_f :
    ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + 6 / log w := by
  intro S w hw hS
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have h2T : 2 * T ≤ 6 / log w := by
    have hT3 : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith
private theorem exp_le_one_add_two_mul_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, h1⟩)
  rw [abs_of_nonneg h0] at h
  linarith [le_abs_self (exp x - 1)]
private theorem neg_log_one_sub_le_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1' : -log (1 - x) = log (1 / (1 - x)) := by rw [log_div (one_ne_zero : (1:ℝ) ≠ 0) hpos.ne', log_one, zero_sub]
  have h2 : log (1 / (1 - x)) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - x) by positivity)
    have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith [h1', h2]
set_option maxHeartbeats 800000 in
/- The log-ratio estimate behind the Mertens block bound. -/
private theorem log_ratio_le_f {X Y L L' : ℝ} (hX2 : 2 ≤ X) (hY3 : 3 ≤ Y)
    (hlogX1 : Real.log 2 ≤ Real.log X) (hlogX2 : L - 2 / L ≤ Real.log X)
    (hlogY : Real.log Y ≤ L' + Real.log 2) (hL : Real.log 2 ≤ L) (hLL' : L < L') :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (L' / L) + 8 / L := by
  have hL0 : 0 < L := lt_of_lt_of_le (log_pos (by norm_num)) hL
  have hL'0 : 0 < L' := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (log_pos (by norm_num)) hlogX1
  have hlogY : 0 < Real.log Y := lt_of_lt_of_le (log_pos (by norm_num : (1:ℝ) < 3)) (Real.log_le_log (by norm_num) hY3)
  have hlog2lt : Real.log 2 < 6931471808 / 10000000000 := by
    have h := Real.log_two_lt_d9
    rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
  have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
  have hmain : Real.log Y / Real.log X ≤ (L' / L) * (1 + 8 / L) := by
    rw [div_le_iff₀ hlogX]
    have hcoeff : 0 ≤ (L' / L) * (1 + 8 / L) := by positivity
    rcases le_total L 2 with hcase | hcase
    · -- L ≤ 2: log X ≥ log 2
      have hR : (L' / L) * (1 + 8 / L) * Real.log 2 ≤ (L' / L) * (1 + 8 / L) * Real.log X := mul_le_mul_of_nonneg_left hlogX1 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * Real.log 2 := by
        have hcalc : (L' / L) * (1 + 8 / L) * Real.log 2 =
            L' * (L + 8) * Real.log 2 / L ^ 2 := by field_simp
        rw [hcalc, le_div_iff₀ (by positivity : (0:ℝ) < L ^ 2)]
        have h2 : (L' + Real.log 2) * L ^ 2 ≤ L' * (L + 8) * Real.log 2 := by
          have e1 : L ^ 2 * L' ≤ 2 * L * L' := by
            have hsq : L ^ 2 ≤ 2 * L := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq (by linarith)
          have e2 : L ^ 2 * Real.log 2 ≤ L * L' * Real.log 2 := by
            have h1 : L ^ 2 ≤ L * L' := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hlog2gt])
          have e3 : 2 * L * L' + L * L' * Real.log 2 ≤ L' * (L + 8) * Real.log 2 := by
            have hLle : L ≤ 4 * Real.log 2 := by linarith [hlog2gt]
            nlinarith
          nlinarith
        nlinarith
      exact le_trans hgoal hR
    · -- 2 ≤ L: log X ≥ L - 2/L
      have hpos : 0 < L - 2 / L := by rw [sub_pos, div_lt_iff₀ hL0]; nlinarith
      have hR : (L' / L) * (1 + 8 / L) * (L - 2 / L) ≤ (L' / L) * (1 + 8 / L) * Real.log X := mul_le_mul_of_nonneg_left hlogX2 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * (L - 2 / L) := by
        have hcalc : (L' / L) * (1 + 8 / L) * (L - 2 / L) =
            L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by field_simp; ring
        rw [hcalc]
        have e1 : 2 / L ≤ 1 := (div_le_one hL0).mpr hcase
        have e2 : 16 / L ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity : (0:ℝ) < L ^ 2)]; nlinarith
        have h3 : Real.log 2 ≤ 8 - 2 / L - 16 / L ^ 2 := by linarith [hlog2lt, e1, e2]
        have hEq : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) = 8 - 2 / L - 16 / L ^ 2 := by field_simp
        have hfactor : 0 ≤ 8 / L - 2 / L ^ 2 - 16 / L ^ 3 := by
          have : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ Real.log 2 := by rw [hEq]; exact h3
          nlinarith [hL0, hlog2gt]
        have h2 : L' + Real.log 2 ≤ L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
          have h4 : Real.log 2 ≤ L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
            have : L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := mul_le_mul_of_nonneg_right (le_of_lt hLL') hfactor
            linarith [h3, hEq]
          nlinarith
        nlinarith
      exact le_trans hgoal hR
  have h1 : Real.log (Real.log Y / Real.log X) ≤ Real.log ((L' / L) * (1 + 8 / L)) := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hL'0.ne' hL0.ne'] at h1
  rw [Real.log_div hL'0.ne' hL0.ne']
  have h2 : Real.log (1 + 8 / L) ≤ 8 / L := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 8 / L by positivity)
    linarith
  linarith
private theorem one_le_prod_f {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith
private theorem one_add_sum_le_prod_f {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, (1 + g i) := Finset.prod_nonneg (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h2 : 1 ≤ ∏ i ∈ s, (1 + g i) := one_le_prod_f s (fun i => 1 + g i)
      (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h3 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith
set_option maxHeartbeats 1000000 in
/- Mertens block bound: product over primes in a block, explicit `K`. -/
private theorem mertens_block_inv_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCnn : 0 ≤ C := mertensConst_nn_f
  have hC10 : C ≤ 10 := by
    rw [hC]
    have hE : LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ ≤ (5 * Real.log 2 + 3) / 4 := LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.le
    have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
      have h := Real.log_two_lt_d9
      rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
    have hl1 : Real.log 2 < 1 := by linarith
    have hl4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  set K4 : ℝ := 32 + 4 * C with hK4
  have hK4nn : 0 ≤ K4 := by rw [hK4]; linarith
  set C6 : ℝ := Real.exp (K4 / Real.log 2) with hC6
  have hC6pos : 0 < C6 := by rw [hC6]; exact Real.exp_pos _
  refine ⟨(C6 + 2) * K4, mul_nonneg (by linarith [hC6pos]) hK4nn, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hceilw : ⌈w⌉₊ ≤ ⌈w'⌉₊ := Nat.ceil_le_ceil (le_of_lt hww')
  have hY3 : 3 ≤ ⌈w'⌉₊ := by
    have h1 : (2 : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le (by linarith : (2:ℝ) < w') (Nat.le_ceil w')
    have h1n : 2 < ⌈w'⌉₊ := by exact_mod_cast h1
    omega
  have hX2 : 2 ≤ max 2 (⌈w⌉₊ - 1) := le_max_left _ _
  have hXY : max 2 (⌈w⌉₊ - 1) ≤ ⌈w'⌉₊ := by
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]
      exact le_trans (by norm_num : (2:ℕ) ≤ 3) hY3
    · have hsub1 : ⌈w⌉₊ - 1 ≤ ⌈w'⌉₊ := (by omega : ⌈w⌉₊ - 1 ≤ ⌈w⌉₊).trans hceilw
      calc max 2 (⌈w⌉₊ - 1) = ⌈w⌉₊ - 1 := max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)
        _ ≤ ⌈w'⌉₊ := hsub1
  have hsub : S ⊆ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp3, hwp, hpw'⟩ := hS p hp
    have hqp : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
    have hpY : p ≤ ⌈w'⌉₊ := by
      have h1 : (p : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le hpw' (Nat.le_ceil w')
      exact_mod_cast h1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpY⟩, hpp⟩
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; omega
    · rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)]; omega
  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (⌈w'⌉₊ : ℝ) / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    hsum1.trans hblock
  have hXw : (w - 1 : ℝ) ≤ ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
    rcases le_total ⌈w⌉₊ 3 with h | h
    · have hw3 : w ≤ (3 : ℝ) := Nat.ceil_le.mp h
      have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = 2 := by rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; norm_num
      rw [hcast]; linarith
    · have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
        rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1), Nat.cast_sub (by omega : 1 ≤ ⌈w⌉₊), Nat.cast_one]
      rw [hcast]; linarith
  have hYle : (⌈w'⌉₊ : ℝ) ≤ w' + 1 := by
    have h0 : (0 : ℝ) ≤ w' := by linarith
    exact (Nat.ceil_lt_add_one h0).le
  have hlogX_lo1 : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  set X' : ℝ := Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) with hX'def
  have hlogX_lo2 : log w - 2 / log w ≤ X' := by
    rw [hX'def]
    have h1 : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := Real.log_le_log (by linarith) hXw
    have h4 : Real.log (w - 1) = log w + Real.log (1 - 1 / w) := by
      have heq : (w - 1 : ℝ) = w * (1 - 1 / w) := by field_simp [hw0.ne']
      have hne2 : (1 : ℝ) - 1 / w ≠ 0 := by
        rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp [hw0.ne']]
        exact div_ne_zero (by linarith) hw0.ne'
      rw [heq, Real.log_mul hw0.ne' hne2]
    have h2 : -2 / w ≤ Real.log (1 - 1 / w) := by
      have hx : 1 / w ≤ 1 / 2 := by rw [div_le_iff₀ hw0]; linarith
      have h := neg_log_one_sub_le_f (x := 1 / w) (by positivity) hx
      rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp] at h
      rw [Real.log_div (show (w - 1 : ℝ) ≠ 0 by linarith) hw0.ne'] at h
      rw [show 2 * (1 / w) ^ 2 = 2 / w ^ 2 by ring] at h
      have h3 : 2 / w ^ 2 ≤ 1 / w := (div_le_div_iff₀ (by positivity : (0:ℝ) < w ^ 2) hw0).mpr (by nlinarith)
      have h7 : 1 / w + 2 / w ^ 2 ≤ 2 / w := by
        have h8 : 1 / w + 2 / w ^ 2 ≤ 1 / w + 1 / w := add_le_add_right h3 (1 / w)
        have h9 : 1 / w + 1 / w = 2 / w := by ring
        rw [h9] at h8; exact h8
      have h6 : -(Real.log (w - 1) - Real.log w) ≤ 2 / w := le_trans h h7
      simp only [div_eq_mul_inv] at h6 h4 ⊢
      linarith [h6, h4]
    have h5 : 2 / w ≤ 2 / log w := by
      rw [div_le_div_iff₀ hw0 hL]
      have h6 : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
      linarith
    simp only [div_eq_mul_inv] at h1 h2 h4 h5 ⊢
    linarith [h1, h2, h4, h5]
  have hlogY : Real.log (⌈w'⌉₊ : ℝ) ≤ log w' + Real.log 2 := by
    calc Real.log (⌈w'⌉₊ : ℝ) ≤ Real.log (w' + 1) := Real.log_le_log (by positivity) hYle
      _ ≤ Real.log (2 * w') := Real.log_le_log (by linarith) (by linarith)
      _ = log w' + Real.log 2 := by rw [Real.log_mul (by norm_num) (by linarith), add_comm]
  have hratio := log_ratio_le_f (X := ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) (Y := (⌈w'⌉₊ : ℝ))
    (L := log w) (L' := log w')
    (by exact_mod_cast hX2) (by exact_mod_cast hY3) hlogX_lo1 hlogX_lo2 hlogY
    (log_le_log (by norm_num) hw) (log_lt_log (by linarith) hww')
  have hlogX_half : log w / 2 ≤ X' := by
    rw [hX'def]
    have hA : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := Real.log_le_log (by linarith) hXw
    have hB : log w - Real.log 2 ≤ Real.log (w - 1) := by
      have h0 : Real.log (w / 2) ≤ Real.log (w - 1) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hw0.ne' (by norm_num)] at h0
      linarith
    rcases le_total (log w) (2 * Real.log 2) with h | h
    · have hC : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      linarith
    · linarith
  have hC1 : C / X' ≤ 2 * C / log w := by
    have h := div_le_div_of_nonneg_left hCnn (by positivity : (0:ℝ) < log w / 2) hlogX_half
    have h2 : C / (log w / 2) = 2 * C / log w := by ring
    rw [h2] at h; exact h
  have hsum2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (log w' / log w) + (8 + 4 * C) / log w := by
    have h8 : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') ≤ Real.log (log w' / log w) + 8 / log w := hratio
    have h9 : 2 * C / log w + 2 * C / log w = 4 * C / log w := by ring
    have hstep : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') + C / X' + C / X' ≤
        Real.log (log w' / log w) + (8 + 4 * C) / log w := by
      rw [add_div]
      simp only [div_eq_mul_inv] at h8 hC1 h9 ⊢
      linarith [h8, hC1, h9]
    exact hsum.trans hstep
  have hT : (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 6 / log w := by
    have hprod := extra_factor_tail_f S w hw
      (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
    have hbern := one_add_sum_le_prod_f S (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      (fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
        apply div_nonneg zero_le_one
        nlinarith)
    have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
    linarith
  have hsumsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 12 / log w := by
    have hle : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      rw [div_le_div_iff₀ (by nlinarith [h3]) (by nlinarith [h3])]
      nlinarith
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hle
      _ = 2 * (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 12 / log w := by
          simp only [div_eq_mul_inv] at hT ⊢
          linarith
  have hfin : (8 + 4 * C) / log w + 2 * (12 / log w) ≤ K4 / log w := by
    have h24 : 2 * (12 / log w) = 24 / log w := by ring
    rw [h24, ← add_div, hK4]
    have hEq : (8 + 4 * C) + 24 = 32 + 4 * C := by ring
    rw [hEq]
  have hlogprod : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (log w' / log w) + K4 / log w := by
    have hne : ∀ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      exact inv_ne_zero (by
        intro h
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0] at h
        linarith)
    rw [Real.log_prod hne]
    have hterm : ∀ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      intro p hp
      rw [Real.log_inv]
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have hx : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith [h3])]
        linarith
      have h := neg_log_one_sub_le_f (x := 1 / (p : ℝ))
        (div_nonneg zero_le_one (by linarith [h3])) hx
      have h3' : 2 * (1 / (p : ℝ)) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
      rw [h3'] at h
      exact h
    have h1 := mul_le_mul_of_nonneg_left hsumsq (by norm_num : (0:ℝ) ≤ 2)
    calc (∑ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, 1 / (p : ℝ)) + 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ (Real.log (log w' / log w) + (8 + 4 * C) / log w) + 2 * (12 / log w) := by
          simp only [div_eq_mul_inv] at hsum2 h1 ⊢
          linarith [hsum2, h1]
      _ ≤ Real.log (log w' / log w) + K4 / log w := by
          simp only [div_eq_mul_inv] at hfin ⊢
          linarith [hfin]
  have hpos' : ∀ p ∈ S, (0 : ℝ) < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_pos, sub_pos, div_lt_one hp0]
    linarith
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_pos hpos'
  have hld : Real.log (log w' / log w) = Real.log (log w') - Real.log (log w) := Real.log_div hL'.ne' hL.ne'
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (log w' / log w) * Real.exp (K4 / log w) := by
    have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ =
        Real.exp (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹)) := (Real.exp_log hprodpos).symm
    rw [h1, ← Real.exp_log (div_pos hL' hL), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact hlogprod
  rcases le_total K4 (log w) with hcase | hcase
  · have hexp : Real.exp (K4 / log w) ≤ 1 + 2 * (K4 / log w) :=
      exp_le_one_add_two_mul_f (div_nonneg hK4nn hL.le) ((div_le_one hL).mpr hcase)
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : 2 * (K4 / log w) ≤ ((C6 + 2) * K4) / log w := by
        rw [show 2 * (K4 / log w) = (2 * K4) / log w by ring, div_le_div_iff₀ hL hL]
        have h0 : 0 ≤ K4 * log w := mul_nonneg hK4nn hL.le
        nlinarith [hC6pos, h0]
      linarith [hexp, hK]
    exact hprod_le.trans hgoal
  · have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
    have hC6' : Real.exp (K4 / log w) ≤ C6 := by
      rw [hC6]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hL (log_pos (by norm_num))]
      have hlog2w : Real.log 2 ≤ log w := log_le_log (by norm_num) hw
      nlinarith [hK4nn, hlog2w]
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : C6 ≤ 1 + ((C6 + 2) * K4) / log w := by
        have h1 : C6 * log w ≤ (C6 + 2) * K4 := by
          have h0 : 0 ≤ C6 * (K4 - log w) := mul_nonneg hC6pos.le (by linarith)
          nlinarith
        have h2 : C6 ≤ ((C6 + 2) * K4) / log w := (le_div_iff₀ hL).mpr h1
        linarith
      linarith [hC6', hK]
    exact hprod_le.trans hgoal
set_option maxHeartbeats 800000 in
/- The totient-weighted LinearDensity product bound, combining the block bound and the
convergent tail. -/
private theorem linearDensity_prod_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_inv_f
  refine ⟨K1 + 6 + K1 * 6 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp =>
      local_factor_split_f (by exact_mod_cast (hS p hp).2.1))
  have hA := hM S w w' hw hww'
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2⟩)
  have hB := extra_factor_tail_f S w hw
    (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by apply div_nonneg zero_le_one; nlinarith
    linarith
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + 6 / log w) := mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + 6 + K1 * 6 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * 6 / log w / log w ≤ K1 * 6 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
            (log_le_log (by norm_num) hw)
        have e1 : (1 + K1 / log w) * (1 + 6 / log w) =
            1 + (K1 + 6) / log w + K1 * 6 / log w / log w := by
          field_simp; ring
        have e2 : 1 + (K1 + 6 + K1 * 6 / log 2) / log w =
            1 + (K1 + 6) / log w + K1 * 6 / log 2 / log w := by
          field_simp; ring
        rw [e1, e2]; linarith

private theorem sws_card_range_prime (M : ℕ) :
    ((Finset.range (M + 1)).filter Nat.Prime).card = Nat.primeCounting M := by
  rw [Nat.primeCounting, Nat.primeCounting']
  exact (Nat.count_eq_card_filter_range (p := Nat.Prime) (M + 1)).symm
private theorem sws_z_bounds (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      2 ≤ Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) ∧
      (N : ℝ) ^ kappa1 ≤ Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) ∧
      0 < Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ∧
      (1 / 8 : ℝ) * Real.log N ≤
        Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ∧
      (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ^ 2 =
        (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B ∧
      Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) =
        Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / 2 ∧
      1 ≤ Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) ∧
      0 < (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B ∧
      0 < Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) := by
  have hloss : ∀ᶠ N : ℕ in Filter.atTop,
      B * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤ 1 / 4 :=
    (b349_loss_tendsto B).eventually (eventually_le_nhds (by norm_num))
  have hlogbig : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 8)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hloss.and (hlogbig.and (Filter.eventually_ge_atTop 3)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hl, hlbig, hN3⟩ := hN0 N hN
  have hN3' : 3 ≤ N := hN3
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log N := Real.log_pos hN1r
  have hL2 : (0 : ℝ) < Real.log N ^ B := Real.rpow_pos_of_pos hLpos B
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  have hQpos : 0 < Q := by rw [hQdef]; positivity
  have hlogQ : Real.log Q = (1 / 2) * Real.log N - B * Real.log (Real.log N) := by
    rw [hQdef, Real.log_div (Real.rpow_pos_of_pos hN0r _).ne' hL2.ne',
      Real.log_rpow hN0r (1 / 2 : ℝ), Real.log_rpow hLpos B]
  have hzpos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
  have hzsq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQpos.le
  have hlogz : Real.log (Real.sqrt Q) = Real.log Q / 2 := Real.log_sqrt hQpos.le
  have hloss' : (B / 2) * (Real.log (Real.log N) / Real.log N) ≤ 1 / 8 := by
    have hEq : B * (Real.log (Real.log N) / Real.log N) / 2 = (B / 2) * (Real.log (Real.log N) / Real.log N) := by ring
    linarith
  have hlogz_low : (1 / 8 : ℝ) * Real.log N ≤ Real.log (Real.sqrt Q) := by
    rw [hlogz, hlogQ]
    have h1 : (B / 2) * (Real.log (Real.log N) / Real.log N) * Real.log N ≤ (1 / 8) * Real.log N := mul_le_mul_of_nonneg_right hloss' hLpos.le
    have h2 : B * Real.log (Real.log N) = (B / 2) * (Real.log (Real.log N) / Real.log N) * Real.log N * 2 := by field_simp [hLpos.ne']
    linarith
  have hlogz_pos : 0 < Real.log (Real.sqrt Q) := by nlinarith
  have hlogQ_one : (1 : ℝ) ≤ Real.log Q := by
    have h1 : (1 : ℝ) ≤ Real.log (Real.sqrt Q) := by nlinarith [hlogz_low, hlbig]
    linarith [hlogz]
  have hz2 : (2 : ℝ) ≤ Real.sqrt Q := by
    have h2 : Real.log 2 ≤ Real.log (Real.sqrt Q) := by
      have hlt : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        norm_num at this ⊢
        linarith
      nlinarith
    exact (Real.log_le_log_iff (by norm_num) hzpos).mp h2
  have hzNk : (N : ℝ) ^ kappa1 ≤ Real.sqrt Q := by
    have hk1 : kappa1 = (1 : ℝ) / 12 := rfl
    have hlogNk : Real.log ((N : ℝ) ^ kappa1) = kappa1 * Real.log N := Real.log_rpow hN0r kappa1
    have hposNk : 0 < (N : ℝ) ^ kappa1 := Real.rpow_pos_of_pos hN0r kappa1
    apply (Real.log_le_log_iff hposNk hzpos).mp
    rw [hlogNk, hk1]
    nlinarith
  exact ⟨hz2, hzNk, hlogz_pos, hlogz_low, hzsq, hlogz, hlogQ_one, hQpos, hzpos⟩
private theorem sws_pq_log_ge_third {N : ℕ} (hN : 2 ≤ N) {i : Fin 12} {q : ℕ × ℕ}
    (hq : q ∈ switchedPairs N i) :
    (1 / 3 : ℝ) * Real.log (N : ℝ) ≤
      Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by
  obtain ⟨hp, hq2, -, -, hlt, hsqrt⟩ := switchedPairs_properties hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp0 : (0 : ℝ) < q.1 := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q.2 := by exact_mod_cast hq2.pos
  have hpq0 : (0 : ℝ) < (q.1 : ℝ) * (q.2 : ℝ) := mul_pos hp0 hq0
  have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
  have hsqrt' : (q.2 : ℝ) < Real.sqrt ((N : ℝ) / (q.1 : ℝ)) := hsqrt
  have hsq : (q.2 : ℝ) ^ 2 < (N : ℝ) / (q.1 : ℝ) := (Real.lt_sqrt hq0.le).mp hsqrt'
  have hpq2 : (q.1 : ℝ) * (q.2 : ℝ) ^ 2 < (N : ℝ) := by
    rw [lt_div_iff₀ hp0] at hsq
    linarith
  have hp3lt : (q.1 : ℝ) ^ 3 < (N : ℝ) := by
    have hsq2 : (q.1 : ℝ) ^ 2 < (q.2 : ℝ) ^ 2 := by nlinarith
    have hm := mul_lt_mul_of_pos_left hsq2 hp0
    nlinarith
  have hp13 : (q.1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h3 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      have hh := Real.rpow_mul (x := (N : ℝ)) hN0.le ((1 : ℝ) / 3) ((3 : ℕ) : ℝ)
      rw [show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hh
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 3]
      exact hh.symm
    rw [← h3] at hp3lt
    exact (pow_lt_pow_iff_left₀ (n := 3) hp0.le (Real.rpow_nonneg hN0.le _) (by norm_num)).mp hp3lt
  have hpq23 : (q.1 : ℝ) * (q.2 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := by
    have hsq2 : ((q.1 : ℝ) * (q.2 : ℝ)) ^ 2 < (N : ℝ) ^ ((4 : ℝ) / 3) := by
      have hpN : (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 < (q.1 : ℝ) * (N : ℝ) := by
        have hm := mul_lt_mul_of_pos_left hpq2 hp0
        nlinarith
      have hm2 := mul_lt_mul_of_pos_right hp13 hN0
      have heq : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) = (N : ℝ) ^ ((4 : ℝ) / 3) := by rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]
      rw [heq] at hm2
      calc ((q.1 : ℝ) * (q.2 : ℝ)) ^ 2 = (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 := by ring
        _ < (q.1 : ℝ) * (N : ℝ) := hpN
        _ < (N : ℝ) ^ ((4 : ℝ) / 3) := hm2
    have h23 : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hN0.le]
      norm_num
    rw [← h23] at hsq2
    have hpqnonneg : 0 ≤ (q.1 : ℝ) * (q.2 : ℝ) := hpq0.le
    exact (pow_lt_pow_iff_left₀ (n := 2) hpqnonneg (Real.rpow_nonneg hN0.le _) (by norm_num)).mp hsq2
  have hloglt : Real.log ((q.1 : ℝ) * (q.2 : ℝ)) < (2 / 3) * Real.log (N : ℝ) := by
    have h := Real.log_lt_log hpq0 hpq23
    rwa [Real.log_rpow hN0 ((2 : ℝ) / 3)] at h
  have hdivlog : Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) =
      Real.log (N : ℝ) - Real.log ((q.1 : ℝ) * (q.2 : ℝ)) :=
    Real.log_div hN0.ne' hpq0.ne'
  rw [hdivlog]
  linarith
private theorem sws_sum_recip_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤ C := by
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa2) atTop atTop := (tendsto_rpow_atTop (by norm_num [kappa2])).comp tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      (8 : ℝ) ≤ (N : ℝ) ^ kappa2 ∧
        max (2 * Real.log 2 / kappa2) (8 / kappa2) ≤ Real.log (N : ℝ) ∧ 2 ≤ N := by
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop 8),
      hlogn.eventually (Filter.eventually_ge_atTop (max (2 * Real.log 2 / kappa2) (8 / kappa2))),
      Filter.eventually_ge_atTop (2 : ℕ)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEv
  set Cb : ℝ := Real.log (2 / kappa2) + 1 with hCb
  have hCbpos : 0 < Cb := by
    rw [hCb]
    have harg : (1 : ℝ) < 2 / kappa2 := by norm_num [kappa2]
    have := Real.log_pos harg
    linarith
  refine ⟨Cb ^ 2, by positivity, N0, fun N hN i hi => ?_⟩
  obtain ⟨hNpow, hlogNbig, hN2⟩ := hN0 N hN
  have hN2' : 2 ≤ N := hN2
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hk2 : (0 : ℝ) < kappa2 := by norm_num [kappa2]
  set y : ℝ := (N : ℝ) ^ kappa2 / 2 with hydef
  have hy2 : 2 ≤ y := by
    rw [hydef, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hyN : y ≤ (N : ℝ) := by
    rw [hydef, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hpowle : (N : ℝ) ^ kappa2 ≤ (N : ℝ) := by
      calc (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
              (by norm_num [kappa2])
        _ = (N : ℝ) := Real.rpow_one _
    linarith
  have hlogy : Real.log y = kappa2 * Real.log (N : ℝ) - Real.log 2 := by
    rw [hydef, Real.log_div (Real.rpow_pos_of_pos hN0r _).ne' (by norm_num),
      Real.log_rpow hN0r kappa2]
  have hlogy_ge : (kappa2 / 2) * Real.log (N : ℝ) ≤ Real.log y := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hbig : Real.log 2 ≤ (kappa2 / 2) * Real.log (N : ℝ) := by
      have h1 : 2 * Real.log 2 / kappa2 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogNbig
      have h2 : Real.log 2 ≤ (kappa2 / 2) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hk2.le
        field_simp at this
        linarith
      exact h2
    nlinarith
  have hlogy_pos : 0 < Real.log y := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have hlogy_ge4 : (4 : ℝ) ≤ Real.log y := by
    have h1 : 8 / kappa2 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogNbig
    have h2 : (4 : ℝ) ≤ (kappa2 / 2) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ kappa2 / 2)
      field_simp at this
      linarith
    linarith
  set Pset : Finset ℕ := (Finset.Ioc ⌊y⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime with hPset
  have hMB := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyN
  have hsumP : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ≤ Cb := by
    have hle := (abs_le.mp hMB).2
    have hlogratio : Real.log (Real.log (N : ℝ)) - Real.log (Real.log y) =
        Real.log (Real.log (N : ℝ) / Real.log y) := by
      rw [Real.log_div hlogNpos.ne' hlogy_pos.ne']
    have hratio : Real.log (N : ℝ) / Real.log y ≤ 2 / kappa2 := by
      rw [div_le_div_iff₀ hlogy_pos (by norm_num [kappa2])]
      nlinarith [hlogy_ge]
    have hlogratio_le : Real.log (Real.log (N : ℝ) / Real.log y) ≤ Real.log (2 / kappa2) := by
      apply Real.log_le_log
      · apply div_pos hlogNpos hlogy_pos
      · exact hratio
    have h4 : 4 / Real.log y ≤ 1 := by
      rw [div_le_one hlogy_pos]
      exact hlogy_ge4
    rw [hCb]
    have hrewrite : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p := rfl
    rw [hrewrite]
    linarith [hle, hlogratio, hlogratio_le, h4]
  -- membership of both coordinates in Pset
  have hsub : ∀ q ∈ switchedPairs N i,
      q.1 ∈ Pset ∧ q.2 ∈ Pset := by
    intro q hq
    obtain ⟨hpp, hqp, -, -, hpqlt, -⟩ := switchedPairs_properties hq
    have hpqb := swp_pq_bounds hN2' hq hi
    have hq1ge := swp_p_ge (by omega : 1 ≤ N) hq hi
    have hpq_ltN : (q.1 : ℝ) * (q.2 : ℝ) < (N : ℝ) := hpqb.2
    have hq1le : (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
      have hq2ge : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqp.one_le
      nlinarith [show (0 : ℝ) < (q.1 : ℝ) by exact_mod_cast hpp.pos]
    have hq2le : (q.2 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
      have hq1ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hpp.two_le
      have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hqp.pos
      nlinarith
    have hq1N : (q.1 : ℝ) < (N : ℝ) := lt_of_le_of_lt hq1le hpq_ltN
    have hq2N : (q.2 : ℝ) < (N : ℝ) := lt_of_le_of_lt hq2le hpq_ltN
    have hyeq : (N : ℝ) ^ kappa2 = 2 * y := by rw [hydef]; ring
    have hq1_gt_y : y < (q.1 : ℝ) := by
      rw [hyeq] at hq1ge
      nlinarith [show (0 : ℝ) < y by linarith]
    have hq1_gt_floor : ⌊y⌋₊ < q.1 := by
      have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have h1 : (⌊y⌋₊ : ℝ) < (q.1 : ℝ) := lt_of_le_of_lt hle hq1_gt_y
      exact_mod_cast h1
    have hq1_le_floorN : q.1 ≤ ⌊(N : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]
      exact_mod_cast hq1N.le
    have hq2_gt_y : y < (q.2 : ℝ) := by
      have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hpqlt
      linarith
    have hq2_gt_floor : ⌊y⌋₊ < q.2 := by
      have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have h1 : (⌊y⌋₊ : ℝ) < (q.2 : ℝ) := lt_of_le_of_lt hle hq2_gt_y
      exact_mod_cast h1
    have hq2_le_floorN : q.2 ≤ ⌊(N : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]
      exact_mod_cast hq2N.le
    refine ⟨?_, ?_⟩
    · rw [hPset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq1_gt_floor, hq1_le_floorN⟩, hpp⟩
    · rw [hPset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq2_gt_floor, hq2_le_floorN⟩, hqp⟩
  -- sum over pairs of reciprocal products at most square of full prime sum
  have hpair_le : ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
      (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    let f : ℕ × ℕ → ℝ := fun x => (1 : ℝ) / (x.1 : ℝ) * (1 : ℝ) / (x.2 : ℝ)
    have hterm : ∀ q ∈ switchedPairs N i,
        (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) = f q := by
      intro q hq
      have hq1 : (q.1 : ℝ) ≠ 0 := by
        have := (switchedPairs_properties hq).1.pos
        exact_mod_cast (show q.1 ≠ 0 by omega)
      have hq2 : (q.2 : ℝ) ≠ 0 := by
        have := (switchedPairs_properties hq).2.1.pos
        exact_mod_cast (show q.2 ≠ 0 by omega)
      dsimp [f]
      field_simp
    rw [Finset.sum_congr rfl hterm]
    let S := switchedPairs N i
    have hsumimg : ∑ q ∈ S, f q = ∑ x ∈ S.image id, f x := by
      symm
      exact Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)
    rw [hsumimg]
    have hsubimg : S.image id ⊆ Pset ×ˢ Pset := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr (hsub q hq)
    have h1 : ∑ q ∈ S, f q ≤ ∑ x ∈ Pset ×ˢ Pset, f x := by
      rw [hsumimg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubimg
        (fun x _ _ => by
          rw [show f x = (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) by dsimp [f]; ring]
          positivity)
    have h2 : ∑ x ∈ Pset ×ˢ Pset, f x = (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := by
      rw [Finset.sum_product, sq]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      dsimp [f]; ring
    linarith [h1, h2]
  have hSnonneg : 0 ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by apply Finset.sum_nonneg; intro p _; positivity
  have hSle : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ≤ Cb := hsumP
  calc ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
      ≤ (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2 := hpair_le
    _ ≤ Cb ^ 2 := by nlinarith [hSnonneg, hSle, hCbpos]
private theorem sws_switchedSum_le :
    ∃ C2 : ℝ, 0 < C2 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedSum N i ≤ C2 / Real.log (N : ℝ) := by
  obtain ⟨Cb, hCbpos, N0, hN0⟩ := sws_sum_recip_bound
  refine ⟨3 * Cb, by positivity, max N0 2, fun N hN i hi => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hpoint : ∀ q ∈ switchedPairs N i,
      1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))
        ≤ (3 / Real.log (N : ℝ)) * (1 / ((q.1 : ℝ) * (q.2 : ℝ))) := by
    intro q hq
    obtain ⟨hpp, hqp, -, -, hpqlt, hsqrt⟩ := switchedPairs_properties hq
    have hp0 : (0 : ℝ) < q.1 := by exact_mod_cast hpp.pos
    have hq0 : (0 : ℝ) < q.2 := by exact_mod_cast hqp.pos
    have hpq0 : (0 : ℝ) < (q.1 : ℝ) * (q.2 : ℝ) := mul_pos hp0 hq0
    have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hpqlt
    have hsqrt' : (q.2 : ℝ) < Real.sqrt ((N : ℝ) / (q.1 : ℝ)) := hsqrt
    have hsq : (q.2 : ℝ) ^ 2 < (N : ℝ) / (q.1 : ℝ) := (Real.lt_sqrt hq0.le).mp hsqrt'
    have hprod : (q.1 : ℝ) * (q.2 : ℝ) < (N : ℝ) := by
      rw [lt_div_iff₀ hp0] at hsq
      have hq2gt1 : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqp.one_le
      nlinarith
    have hlogpos : 0 < Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := Real.log_pos (one_lt_div hpq0 |>.mpr hprod)
    have hge := sws_pq_log_ge_third hN2 hq
    have hkey : Real.log (N : ℝ) ≤ 3 * Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by linarith
    rw [div_mul_eq_mul_div, one_div, one_div]
    field_simp [hpq0.ne', hLpos.ne', hlogpos.ne']
    nlinarith
  calc switchedSum N i
      = ∑ q ∈ switchedPairs N i,
          1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) := rfl
    _ ≤ ∑ q ∈ switchedPairs N i,
          (3 / Real.log (N : ℝ)) * (1 / ((q.1 : ℝ) * (q.2 : ℝ))) :=
        Finset.sum_le_sum hpoint
    _ = (3 / Real.log (N : ℝ)) *
          ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (3 / Real.log (N : ℝ)) * Cb := mul_le_mul_of_nonneg_left (hN0 N hN0' i hi) (by positivity)
    _ = (3 * Cb) / Real.log (N : ℝ) := by ring
private theorem sws_switchedMain_le :
    ∃ K0 : ℝ, 0 < K0 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedMain N i ≤ K0 * Θ N := by
  obtain ⟨C2, hC2, N0, hN0⟩ := sws_switchedSum_le
  refine ⟨8 * C2, by positivity, max N0 2, fun N hN hEven i hi => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hs := hN0 N hN0' i hi
  have hCNpos : 0 < CN N := CN_pos N
  unfold switchedMain Θ
  have hEq : 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        switchedSum N i
      ≤ 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (C2 / Real.log (N : ℝ)) := by
    apply mul_le_mul_of_nonneg_left hs
    positivity
  have hEq2 : 8 * CN N * (N : ℝ) / Real.log (N : ℝ) * (C2 / Real.log (N : ℝ))
      = (8 * C2) * (CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by
    field_simp [hLpos.ne']
  rw [hEq2] at hEq
  exact hEq
private theorem sws_z_log_ge (B : ℝ) (hB : 0 < B) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (1 / 4 - c) * Real.log (N : ℝ) ≤
        Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) := by
  have hloss : ∀ᶠ N : ℕ in atTop,
      B * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤ 2 * c :=
    (b349_loss_tendsto B).eventually (eventually_le_nhds (by positivity))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hloss.and (Filter.eventually_ge_atTop 2))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hl, hN2⟩ := hN0 N hN
  have hN2' : 2 ≤ N := hN2
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log N := Real.log_pos hN1r
  have hL2 : (0 : ℝ) < Real.log N ^ B := Real.rpow_pos_of_pos hLpos B
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  have hQpos : 0 < Q := by rw [hQdef]; positivity
  have hlogQ : Real.log Q = (1 / 2) * Real.log N - B * Real.log (Real.log N) := by
    rw [hQdef, Real.log_div (Real.rpow_pos_of_pos hN0r _).ne' hL2.ne',
      Real.log_rpow hN0r (1 / 2 : ℝ), Real.log_rpow hLpos B]
  have hlogz : Real.log (Real.sqrt Q) = Real.log Q / 2 := Real.log_sqrt hQpos.le
  change (1 / 4 - c) * Real.log (N : ℝ) ≤ Real.log (Real.sqrt Q)
  rw [hlogz, hlogQ]
  have hmul : (B / 2) * Real.log (Real.log N) ≤ c * Real.log N := by
    have h := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hL := mul_le_mul_of_nonneg_right h hLpos.le
    have e : (1 / 2) * (B * (Real.log (Real.log N) / Real.log N)) * Real.log N =
        (B / 2) * Real.log (Real.log N) := by
      field_simp [hLpos.ne']
    have e2 : (1 / 2) * (2 * c) * Real.log N = c * Real.log N := by ring
    linarith [hL, e, e2]
  linarith
private theorem sws_V_arith (c e0 ε : ℝ) (hc0 : 0 < c) (hc16 : c ≤ 1 / 16)
    (he00 : 0 < e0) (he01 : e0 ≤ 1) (hcε : 64 * c ≤ ε / 4)
    (he0e : 4 * e0 * Real.exp eulerMascheroniConstant ≤ ε / 4) (hε : 0 < ε) :
    (2 + e0 * Real.exp eulerMascheroniConstant) * (4 * (1 + 8 * c)) ≤ 8 + ε := by
  have hEpos : 0 < Real.exp eulerMascheroniConstant := Real.exp_pos _
  have hcross : 32 * c * e0 * Real.exp eulerMascheroniConstant ≤ ε / 8 := by
    have h8c : 8 * c ≤ 1 / 2 := by linarith
    have h4 : 4 * e0 * Real.exp eulerMascheroniConstant ≤ ε / 4 := he0e
    have hmul := mul_le_mul h8c h4 (by positivity) (by norm_num)
    have he : (8 * c) * (4 * e0 * Real.exp eulerMascheroniConstant) =
        32 * c * e0 * Real.exp eulerMascheroniConstant := by ring
    have hr : (1 / 2 : ℝ) * (ε / 4) = ε / 8 := by ring
    linarith [hmul, he, hr]
  calc (2 + e0 * Real.exp eulerMascheroniConstant) * (4 * (1 + 8 * c))
      = 8 + 64 * c + 4 * e0 * Real.exp eulerMascheroniConstant +
          32 * c * e0 * Real.exp eulerMascheroniConstant := by ring
    _ ≤ 8 + ε / 4 + ε / 4 + ε / 8 := by linarith [hcε, he0e, hcross]
    _ ≤ 8 + ε := by linarith
private theorem sws_V_bound (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      Task363.localDensity N (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) *
        Real.exp eulerMascheroniConstant ≤ (8 + ε) * CN N / Real.log (N : ℝ) := by
  have hEpos : 0 < Real.exp eulerMascheroniConstant := Real.exp_pos _
  set c : ℝ := min (1 / 16) (ε / 256) with hcdef
  have hcpos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc16 : c ≤ 1 / 16 := min_le_left _ _
  have hc256 : c ≤ ε / 256 := min_le_right _ _
  have hcε : 64 * c ≤ ε / 4 := by nlinarith [hc256]
  set e0 : ℝ := min 1 (ε / (16 * Real.exp eulerMascheroniConstant)) with he0def
  have he00 : 0 < e0 := lt_min (by norm_num) (by positivity)
  have he01 : e0 ≤ 1 := min_le_left _ _
  have he016 : e0 ≤ ε / (16 * Real.exp eulerMascheroniConstant) := min_le_right _ _
  have he0e : 4 * e0 * Real.exp eulerMascheroniConstant ≤ ε / 4 := by
    have h2 : e0 * Real.exp eulerMascheroniConstant ≤ ε / 16 := by
      calc e0 * Real.exp eulerMascheroniConstant
          ≤ (ε / (16 * Real.exp eulerMascheroniConstant)) * Real.exp eulerMascheroniConstant := mul_le_mul_of_nonneg_right he016 hEpos.le
        _ = ε / 16 := by field_simp [hEpos.ne']
    nlinarith [h2]
  obtain ⟨N1, hN1⟩ := sws_z_bounds B hB
  obtain ⟨N2, hN2⟩ := sws_z_log_ge B hB c hcpos
  obtain ⟨N3, hN3⟩ := b349v_density_uniform e0 he00
  refine ⟨max N1 (max N2 (max N3 2)), fun N hN hEven => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNge2 : 2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hN1 N hN1'
  have hzlog := hN2 N hN2'
  have hden := hN3 N hEven hN3' _ hzNk
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hCNpos : 0 < CN N := CN_pos N
  set z : ℝ := Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) with hzdef
  have hzpos' : 0 < z := hzpos
  have hlogzpos' : 0 < Real.log z := hlogzpos
  have hden' : |Real.log z * Task363.localDensity N z / CN N -
      2 / Real.exp eulerMascheroniConstant| ≤ e0 := hden
  have hle : Real.log z * Task363.localDensity N z / CN N ≤
      2 / Real.exp eulerMascheroniConstant + e0 := by
    linarith [(abs_le.mp hden').2]
  have hVle : Task363.localDensity N z ≤ (2 / Real.exp eulerMascheroniConstant + e0) * CN N / Real.log z := by
    rw [le_div_iff₀ hlogzpos']
    have hmul : Real.log z * Task363.localDensity N z ≤
        (2 / Real.exp eulerMascheroniConstant + e0) * CN N := by
      have h1 := mul_le_mul_of_nonneg_right hle hCNpos.le
      have e : Real.log z * Task363.localDensity N z / CN N * CN N =
          Real.log z * Task363.localDensity N z := by field_simp [hCNpos.ne']
      linarith [h1, e]
    simpa [mul_comm] using hmul
  have hlogz_low' : (1 / 4 - c) * Real.log (N : ℝ) ≤ Real.log z := hzlog
  have hfrac : 1 / Real.log z ≤ 4 * (1 + 8 * c) / Real.log (N : ℝ) := by
    have hbase : 0 < (1 / 4 - c) * Real.log (N : ℝ) := by
      have : (0 : ℝ) < 1 / 4 - c := by linarith [hc16]
      positivity
    have h1 : 1 / Real.log z ≤ 1 / ((1 / 4 - c) * Real.log (N : ℝ)) := one_div_le_one_div_of_le hbase hlogz_low'
    have h2 : 1 / ((1 / 4 - c) * Real.log (N : ℝ)) ≤
        4 * (1 + 8 * c) / Real.log (N : ℝ) := by
      rw [div_le_div_iff₀ hbase hLpos]
      have hfac : 1 ≤ (1 + 8 * c) * (1 - 4 * c) := by nlinarith [hcpos, hc16]
      have hEq : ((1 + 8 * c) * (1 - 4 * c)) = (1/4 - c) * 4 * (1 + 8 * c) := by ring
      nlinarith [hfac, hLpos]
    linarith
  have hprod : Task363.localDensity N z * Real.exp eulerMascheroniConstant ≤
      (2 + e0 * Real.exp eulerMascheroniConstant) * CN N / Real.log z := by
    have h1 := mul_le_mul_of_nonneg_right hVle hEpos.le
    have e : (2 / Real.exp eulerMascheroniConstant + e0) * CN N / Real.log z *
        Real.exp eulerMascheroniConstant
        = (2 + e0 * Real.exp eulerMascheroniConstant) * CN N / Real.log z := by
      field_simp [hEpos.ne', hlogzpos'.ne'] <;> ring
    linarith [h1, e]
  have hbound1 : (2 + e0 * Real.exp eulerMascheroniConstant) * CN N / Real.log z
      ≤ (2 + e0 * Real.exp eulerMascheroniConstant) * CN N *
          (4 * (1 + 8 * c) / Real.log (N : ℝ)) := by
    have heq : (2 + e0 * Real.exp eulerMascheroniConstant) * CN N / Real.log z
        = ((2 + e0 * Real.exp eulerMascheroniConstant) * CN N) * (1 / Real.log z) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have harith := sws_V_arith c e0 ε hcpos hc16 he00 he01 hcε he0e hε
  have hfinal : (2 + e0 * Real.exp eulerMascheroniConstant) * CN N *
        (4 * (1 + 8 * c) / Real.log (N : ℝ))
      ≤ (8 + ε) * CN N / Real.log (N : ℝ) := by
    have h1 : (2 + e0 * Real.exp eulerMascheroniConstant) * CN N *
          (4 * (1 + 8 * c) / Real.log (N : ℝ))
        = ((2 + e0 * Real.exp eulerMascheroniConstant) * (4 * (1 + 8 * c))) *
            CN N / Real.log (N : ℝ) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right harith hCNpos.le) hLpos.le
  exact le_trans hprod (le_trans hbound1 hfinal)
private theorem sws_X_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ (1 + δ) * (N : ℝ) * switchedSum N i := by
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    (LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_real LeanLab.PNTPort.psi_explicit_strong)
  have hlogn : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      max 6 (max (6 / δ) (3 * Real.log (max X0 2))) ≤ Real.log (N : ℝ) ∧ 2 ≤ N := by
    filter_upwards [hlogn.eventually (Filter.eventually_ge_atTop
        (max 6 (max (6 / δ) (3 * Real.log (max X0 2))))),
      Filter.eventually_ge_atTop (2 : ℕ)] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEv
  refine ⟨N0, fun N hN hEven i hi => ?_⟩
  obtain ⟨hlogNbig, hN2⟩ := hN0 N hN
  have hN2' : 2 ≤ N := hN2
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  simp only [max_le_iff] at hlogNbig
  obtain ⟨hL6, h6, hX0big⟩ := hlogNbig
  have hX0pos : 0 < max X0 2 := by have : (2 : ℝ) ≤ max X0 2 := le_max_right _ _; linarith
  have hsumle : ∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
      ≤ ∑ q ∈ switchedPairs N i,
        (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by
    apply Finset.sum_le_sum
    intro q hq
    set X : ℝ := (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) with hXdef
    obtain ⟨hpp, hqp, -, -, hpqlt, hsqrt⟩ := switchedPairs_properties hq
    have hp0 : (0 : ℝ) < q.1 := by exact_mod_cast hpp.pos
    have hq0 : (0 : ℝ) < q.2 := by exact_mod_cast hqp.pos
    have hXpos : 0 < X := by rw [hXdef]; positivity
    have hlogX : Real.log X = Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := rfl
    have hlogX_ge : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log X := by rw [hXdef]; exact sws_pq_log_ge_third hN2' hq
    have hlogX_big : (2 : ℝ) ≤ Real.log X := by
      have h2 : (2 : ℝ) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by linarith
      linarith [hlogX_ge, h2]
    have hXgeX0 : X0 ≤ X := by
      have hlogX0 : Real.log (max X0 2) ≤ Real.log X := by
        have h3 : Real.log (max X0 2) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by
          have := hX0big
          have h1 : Real.log (max X0 2) = (1/3) * (3 * Real.log (max X0 2)) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hX0big (by norm_num)
        linarith [h3, hlogX_ge]
      have hmaxpos : 0 < max X0 2 := hX0pos
      have hmaxle : max X0 2 ≤ X := (Real.log_le_log_iff hmaxpos hXpos).mp hlogX0
      exact le_trans (le_max_left _ _) hmaxle
    have hcard : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card =
        Nat.primeCounting (N / (q.1 * q.2)) := sws_card_range_prime _
    have hfloor : ⌊X⌋₊ = N / (q.1 * q.2) := by
      rw [hXdef]
      have hcast : (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_div_eq_div]
    have hpi := hX0 X hXgeX0
    rw [hfloor] at hpi
    have hcardR : (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) =
        (Nat.primeCounting (N / (q.1 * q.2)) : ℝ) := by exact_mod_cast hcard
    have hτ : X / Real.log X + 2 * X / Real.log X ^ 2 ≤ (1 + δ) * X / Real.log X := by
      have hlogXpos : 0 < Real.log X := by linarith [hlogX_big]
      have h2 : 2 / Real.log X ≤ δ := by
        rw [div_le_iff₀ hlogXpos]
        have hL3 : (2 : ℝ) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) := by linarith
        have h1 : δ * ((1 / 3 : ℝ) * Real.log (N : ℝ)) ≤ δ * Real.log X := mul_le_mul_of_nonneg_left hlogX_ge hδ.le
        have h6' : 6 ≤ δ * Real.log (N : ℝ) := by
          have := (div_le_iff₀ hδ).mp h6
          linarith
        have h3 : δ * ((1 / 3 : ℝ) * Real.log (N : ℝ)) =
            (δ * Real.log (N : ℝ)) * (1 / 3) := by ring
        nlinarith
      have e : 2 * X / Real.log X ^ 2 = (X / Real.log X) * (2 / Real.log X) := by field_simp [hlogXpos.ne']
      rw [e]
      have hXlog_nonneg : 0 ≤ X / Real.log X := div_nonneg hXpos.le hlogXpos.le
      have hmul2 := mul_le_mul_of_nonneg_left h2 hXlog_nonneg
      have hrew : (1 + δ) * X / Real.log X = X / Real.log X + X / Real.log X * δ := by field_simp [hlogXpos.ne']
      linarith [hmul2, hrew]
    have hsummand : (1 + δ) * X / Real.log X =
        (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log X)) := by
      rw [hXdef]
      have hpq0 : (0 : ℝ) < (q.1 : ℝ) * (q.2 : ℝ) := mul_pos hp0 hq0
      have hlogXpos : 0 < Real.log X := by linarith [hlogX_big]
      field_simp [hpq0.ne', hlogXpos.ne']
    calc (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
        = (Nat.primeCounting (N / (q.1 * q.2)) : ℝ) := hcardR
      _ ≤ X / Real.log X + 2 * X / Real.log X ^ 2 := hpi
      _ ≤ (1 + δ) * X / Real.log X := hτ
      _ = (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) * Real.log X)) := hsummand
      _ = (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := by rw [← hlogX]
  calc ∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)
      ≤ ∑ q ∈ switchedPairs N i,
          (1 + δ) * (N : ℝ) * (1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) := hsumle
    _ = (1 + δ) * (N : ℝ) * switchedSum N i := by rw [switchedSum, Finset.mul_sum]
private theorem sws_coprime_of_prime_ge (N : ℕ) (z : ℝ) {b : ℕ}
    (hb : b.Prime) (hzb : z ≤ (b : ℝ)) :
    Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) b := by
  apply Nat.coprime_of_dvd
  intro k hk hkP hkb
  obtain ⟨r, hrPS, hkr⟩ := (Prime.dvd_finsetProd_iff hk.prime (fun p => p)).mp hkP
  have hk_eq_r : k = r := (Nat.prime_dvd_prime_iff_eq hk (Wu41.mem_PS.mp hrPS).1).mp hkr
  have hkb' : k = b := (Nat.prime_dvd_prime_iff_eq hk hb).mp hkb
  have hrz : (r : ℝ) < z := (Wu41.mem_PS.mp hrPS).2.2.1
  have hkz : (k : ℝ) < z := by
    rw [← hk_eq_r] at hrz
    exact hrz
  have hbz : (b : ℝ) < z := by
    rw [← hkb']
    exact hkz
  exact not_le_of_gt hbz hzb
private theorem sws_card_lt_bound (N d : ℕ) (hd : 0 < d) {z : ℝ} (hz : 0 ≤ z) :
    ((((Finset.range (N + 1)).filter
        (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z)).card : ℕ) : ℝ)
      ≤ z / (d : ℝ) + 1 := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter
    (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z)
  let K : ℕ := Nat.ceil (z / (d : ℝ))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hK_le : (K : ℝ) ≤ z / (d : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ z / (d : ℝ) by positivity)
    dsimp [K]
    linarith
  by_cases hne : S.Nonempty
  · let m0 : ℕ := S.min' hne
    have hm0mem : m0 ∈ S := Finset.min'_mem S hne
    have hmarith : ∀ m ∈ S, m - m0 < K := by
      intro m hm
      have hmS := Finset.mem_filter.mp hm
      have hm0S := Finset.mem_filter.mp hm0mem
      have hle : m0 ≤ m := Finset.min'_le S m hm
      have hmulN : (d : ℝ) * m ≤ (N : ℝ) := by exact_mod_cast hmS.2.1
      have hmulN0 : (N : ℝ) - (d : ℝ) * m0 < z := by
        have h := hm0S.2.2
        have hcast : ((d * m0 : ℕ) : ℝ) = (d : ℝ) * m0 := by push_cast; ring
        have hsub : ((N - d * m0 : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) * m0 := by rw [Nat.cast_sub hm0S.2.1, hcast]
        linarith
      have hlt : ((m - m0 : ℕ) : ℝ) < z / (d : ℝ) := by
        have hcast_sub : ((m - m0 : ℕ) : ℝ) = (m : ℝ) - m0 := by rw [Nat.cast_sub hle]
        rw [hcast_sub, lt_div_iff₀ hdR]
        have hmulm : (d : ℝ) * m0 ≤ (d : ℝ) * m := by apply mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hdR.le
        nlinarith
      exact Nat.lt_ceil.mpr hlt
    have hmaps : Set.MapsTo (fun m => m - m0) (S : Set ℕ) (Finset.range K : Set ℕ) := by
      intro m hm
      simp only [Finset.mem_coe] at hm
      exact Finset.mem_range.mpr (hmarith m hm)
    have hinj : Set.InjOn (fun m => m - m0) (S : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      have ha0 : m0 ≤ a := Finset.min'_le S a ha
      have hb0 : m0 ≤ b := Finset.min'_le S b hb
      simp only at hab
      omega
    have hcard := Finset.card_le_card_of_injOn (fun m => m - m0) hmaps hinj
    rw [Finset.card_range] at hcard
    have hcast : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
    exact le_trans hcast hK_le
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [show (((Finset.range (N + 1)).filter
        (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z)).card : ℕ) = S.card from rfl]
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
private theorem sws_Theta_lower (N : ℕ) (hN : 2 ≤ N) :
    LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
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
        have ih' : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
        nlinarith [h1, ih', h0, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ih')]
  have hodd : (1 : ℝ) ≤ oddFactor N := by
    unfold oddFactor
    exact hprod (N.primeFactors.filter (2 < ·)) (fun a ha => (Finset.mem_filter.mp ha).2)
  have hl2 : (0 : ℝ) < Real.log N ^ 2 := by
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    positivity
  have h1 : LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 ≤
      oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
    rw [div_le_div_iff₀ hl2 hl2]
    have hc : (0 : ℝ) < LeanLab.ChenExplicit.twinC * (N : ℝ) * Real.log N ^ 2 := by
      have := LeanLab.ChenExplicit.twinC_pos
      positivity
    nlinarith [hodd, hc]
  have h2 : Θ N = oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
    unfold Θ CN
    ring
  linarith [h1, h2]
private theorem sws_coprime_of_dvd_PS (N : ℕ) (z : ℝ) {d : ℕ}
    (hd : d ∣ ∏ p ∈ Wu41.PS N 0 z, p) : d.Coprime N := by
  apply Nat.coprime_of_dvd
  intro k hk hkd hkN
  have hkP : k ∣ ∏ p ∈ Wu41.PS N 0 z, p := dvd_trans hkd hd
  obtain ⟨r, hrPS, hkr⟩ := (Prime.dvd_finsetProd_iff hk.prime (fun p => p)).mp hkP
  have hk_eq_r : k = r := (Nat.prime_dvd_prime_iff_eq hk (Wu41.mem_PS.mp hrPS).1).mp hkr
  have hcop : k.Coprime N := by
    rw [hk_eq_r]
    exact (Wu41.mem_PS.mp hrPS).2.2.2
  exact ((Nat.Prime.coprime_iff_not_dvd hk).mp hcop) hkN
private theorem sws_exception_bound (η : ℝ) (hη : 0 < η) (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) <
              Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B))
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairs N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
        ≤ (η / 2) * Θ N := by
  obtain ⟨Cb, hCbpos, NC, hNC⟩ := sws_sum_recip_bound
  obtain ⟨Nz, hNz⟩ := sws_z_bounds B hB
  have htwin : (0 : ℝ) < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  obtain ⟨N1, hN1⟩ := rpow_mul_log_pow_le (a := (1 : ℝ) / 2) (by norm_num)
    (b := ((2 : ℕ) : ℝ)) (by norm_num)
    (c := η * LeanLab.ChenExplicit.twinC / (4 * Cb)) (by positivity)
  obtain ⟨N2, hN2⟩ := rpow_mul_log_pow_le (a := (5 : ℝ) / 6) (by norm_num)
    (b := ((2 : ℕ) : ℝ)) (by norm_num)
    (c := η * LeanLab.ChenExplicit.twinC / 16) (by positivity)
  refine ⟨max (max NC Nz) (max N1 (max N2 3)), fun N hN hEven i hi => ?_⟩
  have hNC' : NC ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNz' : Nz ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hNge3 : 3 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hL2pos : (0 : ℝ) < Real.log N ^ 2 := by positivity
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  have hz_nonneg : 0 ≤ z := hzpos.le
  -- z is at most sqrt N
  have hz_le_sqrtN : z ≤ Real.sqrt (N : ℝ) := by
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hbig := hN0r
      -- log N >= 1 eventually from N >= 3
      have hN3 : 3 ≤ N := hNge3
      have h3 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      have : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
      linarith
    have hpow1 : (1 : ℝ) ≤ Real.log N ^ B := Real.one_le_rpow hlogN1 hB.le
    have hQle : Q ≤ (N : ℝ) := by
      rw [hQdef]
      have hsqrtN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
                (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos B)]
      nlinarith [hsqrtN, hL2pos, hpow1]
    have hzsqle : z ^ 2 ≤ N := by rw [hzsq, hQdef]; exact hQle
    have hsqrt_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0r.le
    have hsqrt_nonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    rw [← hsqrt_sq] at hzsqle
    exact (pow_le_pow_iff_left₀ (n := 2) hz_nonneg hsqrt_nonneg (by norm_num)).mp hzsqle
  have hzle : z ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by simpa [Real.sqrt_eq_rpow] using hz_le_sqrtN
  -- decomposition into pair sums
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (switchedPairs N i)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  have hTdec := sws_T_filter_card_eq_sum N i (fun n : ℕ => ((n : ℝ) < z))
  have hleft : ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T)) : ℝ)
      = ∑ q ∈ switchedPairs N i,
          ((Finset.card (Finset.filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
              ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
            (Finset.range (N + 1)))) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hTdec
  rw [show ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) <
          Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B))
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairs N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
      = ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T)) : ℝ) from rfl]
  rw [hleft]
  have hper : ∀ q ∈ switchedPairs N i,
      ((Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)))) : ℝ)
      ≤ z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1 := by
    intro q hq
    let d : ℕ := q.1 * q.2
    have hd0 : 0 < d := by
      obtain ⟨hp, hqp, -, -, -, -⟩ := switchedPairs_properties hq
      exact Nat.mul_pos hp.pos hqp.pos
    have hsub : Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)) ⊆
        (Finset.range (N + 1)).filter
          (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z) := by
      intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
    have hcard := Finset.card_le_card hsub
    have hbound := sws_card_lt_bound N d hd0 hz_nonneg
    have hcast : ((Finset.card (Finset.filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
          ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
        (Finset.range (N + 1)))) : ℝ)
        ≤ (((Finset.card ((Finset.range (N + 1)).filter
          (fun m => d * m ≤ N ∧ ((N - d * m : ℕ) : ℝ) < z))) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hdeq : z / ((d : ℕ) : ℝ) = z / ((q.1 : ℝ) * (q.2 : ℝ)) := by dsimp [d]; push_cast; ring
    linarith [hcast, hbound, hdeq]
  have hsumle := Finset.sum_le_sum hper
  have hsumform : ∑ q ∈ switchedPairs N i,
        (z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1)
      = z * (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))
        + ((switchedPairs N i).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hrecip := hNC N hNC' i hi
  have hzrec : z * (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))
      ≤ Cb * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hs0 : 0 ≤ ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by apply Finset.sum_nonneg; intro q _; positivity
    calc z * ∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Cb := mul_le_mul hzle hrecip hs0 (Real.rpow_nonneg hN0r.le _)
      _ = Cb * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hpairs := card_switchedPairs_le (by omega : 2 ≤ N) i
  have hsqrtb := hN1 N hN1'
  have hpairb := hN2 N hN2'
  have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤
      (η * LeanLab.ChenExplicit.twinC / (4 * Cb)) * (N : ℝ) / Real.log N ^ 2 := by
    have h := hsqrtb
    have hlog2 : (Real.log (N : ℝ)) ^ ((2 : ℕ) : ℝ) = (Real.log (N : ℝ)) ^ 2 := Real.rpow_natCast _ 2
    rw [hlog2] at h
    rw [le_div_iff₀ hL2pos]
    exact h
  have hpair_le : ((switchedPairs N i).card : ℝ) ≤
      (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 := by
    have h := hpairb
    have hlog2 : (Real.log (N : ℝ)) ^ ((2 : ℕ) : ℝ) = (Real.log (N : ℝ)) ^ 2 := Real.rpow_natCast _ 2
    rw [hlog2] at h
    have h4 : (4 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 6) ≤
        (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 := by
      have hc : η * LeanLab.ChenExplicit.twinC / 4 =
          4 * (η * LeanLab.ChenExplicit.twinC / 16) := by ring
      rw [hc]
      rw [show 4 * (η * LeanLab.ChenExplicit.twinC / 16) * (N : ℝ) / Real.log N ^ 2
          = (4 * ((η * LeanLab.ChenExplicit.twinC / 16) * (N : ℝ))) / Real.log N ^ 2 by ring]
      rw [le_div_iff₀ hL2pos]
      have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 by norm_num)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hm
    linarith [hpairs, h4]
  have hzrecCb : z * (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))
      ≤ (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 := by
    calc _ ≤ Cb * (N : ℝ) ^ (1 / 2 : ℝ) := hzrec
      _ ≤ Cb * ((η * LeanLab.ChenExplicit.twinC / (4 * Cb)) * (N : ℝ) / Real.log N ^ 2) := mul_le_mul_of_nonneg_left hsqrt_le hCbpos.le
      _ = (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 := by field_simp [hCbpos.ne'] <;> ring
  have hTheta := sws_Theta_lower N (by omega : 2 ≤ N)
  calc ∑ q ∈ switchedPairs N i,
        ((Finset.card (Finset.filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧
            ((N - q.1 * q.2 * m : ℕ) : ℝ) < z)
          (Finset.range (N + 1)))) : ℝ)
      ≤ ∑ q ∈ switchedPairs N i, (z / ((q.1 : ℝ) * (q.2 : ℝ)) + 1) := hsumle
    _ = z * (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))
        + ((switchedPairs N i).card : ℝ) := hsumform
    _ ≤ (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 +
        (η * LeanLab.ChenExplicit.twinC / 4) * (N : ℝ) / Real.log N ^ 2 :=
        add_le_add hzrecCb hpair_le
    _ = (η * LeanLab.ChenExplicit.twinC / 2) * (N : ℝ) / Real.log N ^ 2 := by ring
    _ = (η / 2) * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2) := by ring
    _ ≤ (η / 2) * Θ N := mul_le_mul_of_nonneg_left hTheta (by positivity)
private theorem sws_switchedCount_le_card (N : ℕ) (i : Fin 12) (z : ℝ) :
    switchedCount N i ≤
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2))
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
      + ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
  classical
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
      (Finset.product (switchedPairs N i)
        (Finset.filter Nat.Prime (Finset.range (N + 1))))
  let A : Finset ((ℕ × ℕ) × ℕ) := Finset.filter (fun x : (ℕ × ℕ) × ℕ => (N - x.1.1 * x.1.2 * x.2).Prime) T
  let B : Finset ((ℕ × ℕ) × ℕ) :=
    Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
      Nat.Coprime (∏ p ∈ Wu41.PS N 0 z, p) (N - x.1.1 * x.1.2 * x.2)) T
  let C : Finset ((ℕ × ℕ) × ℕ) := Finset.filter (fun x : (ℕ × ℕ) × ℕ => ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z) T
  have hTdec := sws_T_filter_card_eq_sum N i (fun n : ℕ => n.Prime)
  have hsw : switchedCount N i = (A.card : ℝ) := by
    unfold switchedCount
    rw [← Nat.cast_sum, ← hTdec]
  have hsub : A ⊆ B ∪ C := by
    intro x hx
    have hxA : x ∈ T ∧ (N - x.1.1 * x.1.2 * x.2).Prime := by simpa [A] using hx
    by_cases hlt : ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z
    · exact Finset.mem_union_right _ (by simp [C, hxA.1, hlt])
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hxA.1, ?_⟩
      push Not at hlt
      exact sws_coprime_of_prime_ge N z hxA.2 hlt
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le B C)
  have hcast : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard
  change switchedCount N i ≤ (B.card : ℝ) + (C.card : ℝ)
  rw [hsw]
  exact hcast
private theorem sws_rem_sum_le (N : ℕ) (i : Fin 12) (z : ℝ) (s : BoundingSieve) (B : ℝ)
    (hs_sup : s.support = Finset.range (N + 1))
    (hs_P : s.prodPrimes = (∏ p ∈ Wu41.PS N 0 z, p))
    (hs_w : ∀ n : ℕ, s.weights n =
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          N - x.1.1 * x.1.2 * x.2 = n)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product (switchedPairs N i)
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ))
    (hs_X : s.totalMass = (∑ q ∈ switchedPairs N i,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)))
    (hs_nu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ))
    (hQ : z ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) :
    ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d|
      ≤ switchedRemainder N i B := by
  classical
  let Df : Finset ℕ := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2)
  have hterm : ∀ d ∈ Df, |s.rem d| =
      |(∑ q ∈ switchedPairs N i,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hddiv : d ∈ s.prodPrimes.divisors := hdmem.1
    have hnu_d := hs_nu d hddiv
    have hmult := sws_multSum_eq N i z d s hs_sup hs_w
    have hTdec := sws_T_filter_card_eq_sum N i (fun n : ℕ => d ∣ n)
    have hmult_sum : s.multSum d =
        ∑ q ∈ switchedPairs N i,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ) := by
      rw [hmult, ← Nat.cast_sum]
      exact_mod_cast hTdec
    have hremdef : s.rem d = s.multSum d - s.nu d * s.totalMass := rfl
    rw [hremdef, hmult_sum, hnu_d, hs_X]
    congr 1
    ring
  have hsubset : Df ⊆ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
      (fun d => Squarefree d ∧ d.Coprime N) := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hddiv : d ∈ s.prodPrimes.divisors := hdmem.1
    have hdlt : (d : ℝ) < z ^ 2 := hdmem.2
    have hdvd : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hddiv).1
    have hdvdP : d ∣ ∏ p ∈ Wu41.PS N 0 z, p := by rwa [hs_P] at hdvd
    have hsq : Squarefree d := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hddiv
    have hcop : d.Coprime N := sws_coprime_of_dvd_PS N z hdvdP
    have hdltQ : (d : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B := by rw [← hQ]; exact hdlt
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.mpr hdltQ, hsq, hcop⟩
  calc ∑ d ∈ Df, |s.rem d|
      = ∑ d ∈ Df, |(∑ q ∈ switchedPairs N i,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| := Finset.sum_congr rfl hterm
    _ ≤ ∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun d => Squarefree d ∧ d.Coprime N),
        |(∑ q ∈ switchedPairs N i,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => abs_nonneg _)
    _ = switchedRemainder N i B := rfl
private theorem sws_logQ_neg_third_le (B K η : ℝ) (hB : 0 < B) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      K * ((Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ^ (-(1 / 3 : ℝ))) ≤ η := by
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · refine ⟨0, fun N _ => ?_⟩
    rw [← hK0, zero_mul]
    exact hη.le
  · obtain ⟨Nz, hNz⟩ := sws_z_bounds B hB
    have hlogn : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
      (hlogn.eventually (Filter.eventually_ge_atTop (max 8 (4 * (K / η) ^ 3))))
    refine ⟨max Nz NL, fun N hN => ?_⟩
    have hNz' : Nz ≤ N := le_trans (le_max_left _ _) hN
    have hNL' : NL ≤ N := le_trans (le_max_right _ _) hN
    obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
    have hLbig := hNL N hNL'
    have hLge : 4 * (K / η) ^ 3 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hLbig
    have hLpos : 0 < Real.log (N : ℝ) := by
      have h8 : (8 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hLbig
      linarith
    have hlogQge : (K / η) ^ 3 ≤ Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) := by
      have h1 : (1 / 8 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) := by exact hlogzlow
      have h2 : Real.log (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) =
          Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / 2 := hlogzrel
      linarith
    have hbase : 0 < (K / η) ^ 3 := by positivity
    have hpow := Real.rpow_le_rpow_of_nonpos hbase hlogQge (by norm_num : (-(1 / 3 : ℝ)) ≤ 0)
    have hval : (((K / η) ^ 3) ^ (-(1 / 3 : ℝ))) = η / K := by
      have ha : 0 ≤ K / η := by positivity
      rw [← Real.rpow_natCast (K / η) 3, ← Real.rpow_mul ha]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp [hKpos.ne', hη.ne'] <;> ring
    rw [hval] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hK
    have heq : K * (η / K) = η := by field_simp [hKpos.ne']
    linarith [hmul, heq]
set_option maxHeartbeats 2000000 in
private theorem sws_main_bound (C : ℝ) (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
          (∑ q ∈ switchedPairs N i,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
            * Task363.localDensity N (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B))
            * (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve 2 +
                C * (Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B)) ^ (-(1 / 3 : ℝ)))
          ≤ switchedMain N i + η * Θ N := by
  intro η hη B hB
  obtain ⟨K0, hK0pos, NK0, hK0le⟩ := sws_switchedMain_le
  obtain ⟨C2, hC2pos, NC2, hC2le⟩ := sws_switchedSum_le
  set δ : ℝ := min 1 (η / (32 * (K0 + 1))) with hδdef
  have hK1pos : 0 < K0 + 1 := by linarith
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : δ ≤ η / (32 * (K0 + 1)) := min_le_right _ _
  set εv : ℝ := min 1 (η / (8 * (K0 + 1))) with hεvdef
  have hεvpos : 0 < εv := lt_min (by norm_num) (by positivity)
  have hεv1 : εv ≤ 1 := min_le_left _ _
  have hεvη : εv ≤ η / (8 * (K0 + 1)) := min_le_right _ _
  obtain ⟨NX, hNX⟩ := sws_X_bound δ hδpos
  obtain ⟨NV, hNV⟩ := sws_V_bound B hB εv hεvpos
  obtain ⟨NV1, hNV1⟩ := sws_V_bound B hB 1 (by norm_num)
  obtain ⟨Nz, hNz⟩ := sws_z_bounds B hB
  obtain ⟨NE, hNE⟩ := sws_logQ_neg_third_le B
    (18 * C2 * Real.exp (-eulerMascheroniConstant) * C) (η / 2) hB (by positivity) (by positivity)
  refine ⟨max 2 (max NK0 (max NC2 (max NX (max NV (max NV1 (max Nz NE)))))), ?_⟩
  intro N hEven hN i hi
  simp only [max_le_iff] at hN
  obtain ⟨hNge2, hNK0', hNC2', hNX', hNV', hNV1', hNz', hNE'⟩ := hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hThetaPos : 0 < Θ N := Θ_pos hNge2
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  have hXle := hNX N hNX' hEven i hi
  have hVle := hNV N hNV' hEven
  have hVle1 := hNV1 N hNV1' hEven
  have hK0b := hK0le N hNK0' hEven i hi
  have hC2b := hC2le N hNC2' i hi
  have hEpos : 0 < Real.exp eulerMascheroniConstant := Real.exp_pos _
  have hCNpos : 0 < CN N := CN_pos N
  have hVnonneg : 0 ≤ Task363.localDensity N z := (Task363.localDensity_pos hEven z).le
  have hBsum_nonneg : 0 ≤ ∑ q ∈ switchedPairs N i,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) := by
    apply Finset.sum_nonneg; intro q _; positivity
  -- first piece: main term
  have hfirst : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * Real.exp eulerMascheroniConstant
      ≤ switchedMain N i + (η / 8) * Θ N := by
    have hprod1 : (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * Task363.localDensity N z * Real.exp eulerMascheroniConstant
        = (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * (Task363.localDensity N z * Real.exp eulerMascheroniConstant) := by ring
    rw [hprod1]
    have hstep : (∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
          * (Task363.localDensity N z * Real.exp eulerMascheroniConstant)
        ≤ ((1 + δ) * (N : ℝ) * switchedSum N i) * ((8 + εv) * CN N / Real.log (N : ℝ)) := by
      have hVnn : 0 ≤ Task363.localDensity N z * Real.exp eulerMascheroniConstant := mul_nonneg hVnonneg hEpos.le
      have hXnn : 0 ≤ (1 + δ) * (N : ℝ) * switchedSum N i := mul_nonneg (mul_nonneg (by linarith [hδpos]) hN0r.le) (switchedSum_nonneg N i)
      exact mul_le_mul hXle hVle hVnn hXnn
    have hfactor : ((1 + δ) * (N : ℝ) * switchedSum N i) * ((8 + εv) * CN N / Real.log (N : ℝ))
        ≤ ((1 + δ) * (8 + εv) / 8) * switchedMain N i := by
      unfold switchedMain
      have hEq : ((1 + δ) * (N : ℝ) * switchedSum N i) * ((8 + εv) * CN N / Real.log (N : ℝ))
          = ((1 + δ) * (8 + εv) / 8) * (8 * CN N * (N : ℝ) / Real.log (N : ℝ) * switchedSum N i) := by
        ring
      rw [hEq]
    have hfac : (1 + δ) * (8 + εv) / 8 ≤ 1 + η / (8 * (K0 + 1)) := by
      have hK1 : 0 < K0 + 1 := by linarith
      have hpos : 0 < η / (8 * (K0 + 1)) := by exact div_pos hη (by nlinarith [hK1])
      have hcross : δ * εv ≤ δ := by nlinarith [hεv1, hδpos]
      have h1 : (1 + δ) * (8 + εv) = 8 + 8 * δ + εv + δ * εv := by ring
      have h2 : 8 * δ + εv + δ * εv ≤ 9 * δ + εv := by linarith [hcross]
      have h3 : 9 * δ + εv ≤ 9 * (η / (32 * (K0 + 1))) + η / (8 * (K0 + 1)) := by nlinarith [hδη, hεvη]
      have h4 : 9 * (η / (32 * (K0 + 1))) + η / (8 * (K0 + 1)) =
          (13 / 32) * (η / (K0 + 1)) := by
        field_simp [hK1.ne'] <;> ring
      have h5 : (13 / 32 : ℝ) * (η / (K0 + 1)) ≤ η / (K0 + 1) := by nlinarith [show (0 : ℝ) ≤ η / (K0 + 1) by exact div_nonneg hη.le (by linarith [hK1pos])]
      have h6 : η / (K0 + 1) = 8 * (η / (8 * (K0 + 1))) := by field_simp [hK1.ne'] <;> ring
      rw [h1]
      have h7 : 8 + (8 * δ + εv + δ * εv) ≤ 8 + η / (K0 + 1) := by linarith
      have h8 : 8 * (1 + η / (8 * (K0 + 1))) = 8 + η / (K0 + 1) := by field_simp [hK1.ne'] <;> ring
      rw [← h8] at h7
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hstep2 : ((1 + δ) * (8 + εv) / 8) * switchedMain N i
        ≤ (1 + η / (8 * (K0 + 1))) * switchedMain N i :=
      mul_le_mul_of_nonneg_right hfac (by have := switchedMain_nonneg N i; exact this)
    have hstep3 : (1 + η / (8 * (K0 + 1))) * switchedMain N i
        ≤ switchedMain N i + (η / 8) * Θ N := by
      have hsm_nonneg : 0 ≤ switchedMain N i := switchedMain_nonneg N i
      have h1 : (1 + η / (8 * (K0 + 1))) * switchedMain N i
          = switchedMain N i + η / (8 * (K0 + 1)) * switchedMain N i := by ring
      rw [h1]
      have h2 : η / (8 * (K0 + 1)) * switchedMain N i ≤ η / (8 * (K0 + 1)) * (K0 * Θ N) := mul_le_mul_of_nonneg_left hK0b (by positivity)
      have h3 : η / (8 * (K0 + 1)) * (K0 * Θ N) ≤ (η / 8) * Θ N := by
        have hK1 : 0 < K0 + 1 := by linarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hThetaPos]
      linarith
    linarith [hstep, hfactor, hstep2, hstep3]
  -- error piece
  have herror : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      ≤ (η / 2) * Θ N := by
    have hX2 : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ 2 * (N : ℝ) * switchedSum N i := by
      have h1 := hXle
      have h2 : (1 + δ) * (N : ℝ) * switchedSum N i ≤ 2 * (N : ℝ) * switchedSum N i := by
        have hsws := switchedSum_nonneg N i
        nlinarith [hN0r, hsws, hδ1]
      linarith
    have hX3 : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        ≤ 2 * (N : ℝ) * (C2 / Real.log (N : ℝ)) := by
      have := hC2b
      have hLpos := hLpos
      have h1 : 2 * (N : ℝ) * switchedSum N i ≤ 2 * (N : ℝ) * (C2 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have hVbound : Task363.localDensity N z ≤
        9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ) := by
      have hposE : (0 : ℝ) < Real.exp (-eulerMascheroniConstant) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right hVle1 hposE.le
      have he : Real.exp eulerMascheroniConstant * Real.exp (-eulerMascheroniConstant) = 1 := by rw [← Real.exp_add]; norm_num
      have hEq : Task363.localDensity N z * Real.exp eulerMascheroniConstant *
          Real.exp (-eulerMascheroniConstant) = Task363.localDensity N z := by
        rw [mul_assoc, he, mul_one]
      have hEq2 : (8 + 1) * CN N / Real.log (N : ℝ) * Real.exp (-eulerMascheroniConstant) =
          9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ) := by ring
      linarith [hm, hEq, hEq2]
    have hXV : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z
        ≤ 18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N := by
      have h1 := mul_le_mul hX3 hVbound hVnonneg (by positivity)
      have hEq : (2 * (N : ℝ) * (C2 / Real.log (N : ℝ))) *
          (9 * Real.exp (-eulerMascheroniConstant) * CN N / Real.log (N : ℝ))
          = 18 * C2 * Real.exp (-eulerMascheroniConstant) *
              (CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by
        field_simp [hLpos.ne'] <;> ring
      rw [hEq] at h1
      rw [show Θ N = CN N * (N : ℝ) / Real.log (N : ℝ) ^ 2 from rfl]
      exact h1
    have hEsmall := hNE N hNE'
    have hEq3 : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        = ((∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by ring
    rw [hEq3]
    have h1 : ((∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        ≤ (18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N) *
            (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_right hXV (by positivity)
    have h2 : (18 * C2 * Real.exp (-eulerMascheroniConstant) * Θ N) *
          (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        = (18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
            (Real.log Q) ^ (-(1 / 3 : ℝ))) * Θ N := by ring
    rw [h2] at h1
    have h3 : 18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
          (Real.log Q) ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
      simpa [hQdef] using hEsmall
    calc ((∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z) * (C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
        ≤ (18 * C2 * Real.exp (-eulerMascheroniConstant) * C *
            (Real.log Q) ^ (-(1 / 3 : ℝ))) * Θ N := h1
      _ ≤ (η / 2) * Θ N := mul_le_mul_of_nonneg_right h3 hThetaPos.le
  -- combine
  have hFs := LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two
  calc (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z *
          (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve 2 +
              C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      = (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * Real.exp eulerMascheroniConstant
        + (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ))
        * Task363.localDensity N z * (C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by
        rw [hFs]; ring
    _ ≤ (switchedMain N i + (η / 8) * Θ N) + (η / 2) * Θ N := add_le_add hfirst herror
    _ ≤ switchedMain N i + η * Θ N := by nlinarith [hThetaPos]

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
  obtain ⟨K, hKnonneg, hKprod⟩ := linearDensity_prod_f
  obtain ⟨C, hCpos, hCjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hKnonneg
  obtain ⟨NM, hNM⟩ := sws_main_bound C hCpos (η / 2) (by positivity) B hB
  obtain ⟨NE, hNE⟩ := sws_exception_bound η hη B hB
  obtain ⟨Nz, hNz⟩ := sws_z_bounds B hB
  refine ⟨max 2 (max NM (max NE Nz)), fun N hEven hN i hi => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNge2, hNM', hNE', hNz'⟩ := hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hThetaPos : 0 < Θ N := Θ_pos hNge2
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  obtain ⟨s, hs_sup, hs_P, hs_w, hs_X, hs_nu_p, hs_nu_d, hs_V⟩ := sws_sieve_instance N i z hEven
  have hLD := sws_LinearDensity K hKprod s N z hEven hs_P hs_nu_p
  have hPz : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hs_P, sws_PS_primeFactors N z] at hp
    exact (Wu41.mem_PS.mp hp).2.2.1
  have hX0 : 0 ≤ s.totalMass := by
    rw [hs_X]
    apply Finset.sum_nonneg
    intro q _
    positivity
  have hz1 : (1 : ℝ) ≤ z := by linarith [hz2]
  have hzz : z ≤ z ^ 2 := by nlinarith [hz2, hzpos]
  have hz25 : z ^ 2 ≤ z ^ 5 := by
    have hz3 : (1 : ℝ) ≤ z ^ 3 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hz1 3
      simpa using this
    have := pow_le_pow_right₀ hz1 (by norm_num : 2 ≤ 5)
    exact this
  have hjr := hCjr s z (z ^ 2) hz2 hzz hz25 hPz hLD hX0
  have hlogz2 : Real.log (z ^ 2) = 2 * Real.log z := by
    rw [show z ^ 2 = z * z by ring, Real.log_mul hzpos.ne' hzpos.ne']
    ring
  have hratio : Real.log (z ^ 2) / Real.log z = 2 := by
    rw [hlogz2]
    exact mul_div_cancel_right₀ 2 hlogzpos.ne'
  have hlogz2Q : Real.log (z ^ 2) = Real.log Q := by rw [hzsq]
  have hjr2 := hjr
  rw [hs_X, hs_V, hratio, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two, hlogz2Q] at hjr2
  have hjr3 : s.siftedSum ≤
      (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ))) +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d| := by
    have heq : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        (Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant + C * (Real.log Q) ^ (-(1 / 3 : ℝ))))
        = (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by ring
    rwa [heq] at hjr2
  have hmain0 := hNM N hEven hNM' i hi
  have hmain : (∑ q ∈ switchedPairs N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      ≤ switchedMain N i + (η / 2) * Θ N := by
    simpa [hzdef, hQdef, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two] using hmain0
  have hrem := sws_rem_sum_le N i z s B hs_sup hs_P hs_w hs_X hs_nu_d (hzsq.trans hQdef)
  have hsift := sws_siftedSum_eq N i z s hs_sup hs_P hs_w
  have hcount := sws_switchedCount_le_card N i z
  have hexc := hNE N hNE' hEven i hi
  have hexc' : ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairs N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
      ≤ (η / 2) * Θ N := by
    simpa [hzdef, hQdef] using hexc
  have hcount' : switchedCount N i ≤ s.siftedSum +
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairs N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
    rw [hsift]
    exact hcount
  calc switchedCount N i
      ≤ s.siftedSum +
          ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairs N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := hcount'
    _ ≤ ((∑ q ∈ switchedPairs N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
          Task363.localDensity N z *
            (Real.exp eulerMascheroniConstant +
              C * (Real.log Q) ^ (-(1 / 3 : ℝ))) +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d|) +
          ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairs N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
        linarith [hjr3]
    _ ≤ (switchedMain N i + (η / 2) * Θ N + switchedRemainder N i B) + (η / 2) * Θ N := by linarith [hmain, hrem, hexc']
    _ = switchedMain N i + η * Θ N + switchedRemainder N i B := by ring


private lemma sw349_erase_univ_congr_inst_k7q2 {α : Type*} [Fintype α] (a : α)
    (i1 i2 : DecidableEq α) :
    @Finset.erase α i1 Finset.univ a = @Finset.erase α i2 Finset.univ a := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

private lemma sw349_sum_erase_univ_congr_inst_k7q2 {α : Type*} [Fintype α] (a : α)
    (i1 i2 : DecidableEq α) (f : α → ℝ) :
    (∑ x ∈ @Finset.erase α i1 Finset.univ a, f x) =
      ∑ x ∈ @Finset.erase α i2 Finset.univ a, f x := by
  rw [sw349_erase_univ_congr_inst_k7q2 a i1 i2]

/-! ### Basic bounds for switched pairs -/

lemma sw349_i_cases_k7q2 {i : Fin 12} (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    i = 6 ∨ i = 7 ∨ i = 9 := by
  fin_cases i <;> simp_all

lemma sw349_pair_props_k7q2 {N : ℕ} (hN : 2 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) {q : ℕ × ℕ}
    (hq : q ∈ switchedPairs N i) :
    q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
      q.1 < q.2 ∧ (q.2 : ℝ) < Real.sqrt ((N : ℝ) / q.1) ∧
      (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) ∧
      (q.1 : ℝ) ^ 3 < (N : ℝ) ∧
      ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
      (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) ∧
      q.1 * q.2 ≤ N := by
  have hmem := hq
  simp only [switchedPairs, Wu08Sum.P2, Finset.mem_filter, Finset.mem_product] at hmem
  rcases hmem with ⟨_, hP1, hP2, hc1, hc2, hcond, hlt, hsqrt⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hP1.pos
  have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hP2.pos
  have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
  -- coordinate lower bounds and m lower bound
  have hcoord : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) ∧
      (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
    rcases sw349_i_cases_k7q2 hi with rfl | rfl | rfl
    · simp at hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma1 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma1])
      have h1 : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) := le_trans hs hcond
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans h1 hltR.le
      have hsq : ((N : ℝ) ^ sigma1) ^ 2 ≤ (q.1 : ℝ) * (q.1 : ℝ) := by
        have := mul_le_mul hcond hcond (by positivity) (by positivity)
        nlinarith [hq1pos]
      have hlow : ((N : ℝ) ^ sigma1) ^ 2 = (N : ℝ) ^ (2 * sigma1) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        congr 1; ring
      have hmul : (q.1 : ℝ) * (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul_of_nonneg_left hltR.le hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hexp : (199 / 500 : ℝ) ≤ 2 * sigma1 := by norm_num [sigma1]
      have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      exact ⟨h1, h2, le_trans hpow (le_trans (by rw [← hlow]; exact hsq) hmul)⟩
    · simp at hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma2 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma2])
      have h1 : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) := le_trans hs hcond
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans h1 hltR.le
      have hsq : ((N : ℝ) ^ sigma2) ^ 2 ≤ (q.1 : ℝ) * (q.1 : ℝ) := by
        have := mul_le_mul hcond hcond (by positivity) (by positivity)
        nlinarith [hq1pos]
      have hlow : ((N : ℝ) ^ sigma2) ^ 2 = (N : ℝ) ^ (2 * sigma2) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        congr 1; ring
      have hmul : (q.1 : ℝ) * (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul_of_nonneg_left hltR.le hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hexp : (199 / 500 : ℝ) ≤ 2 * sigma2 := by norm_num [sigma2]
      have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      exact ⟨h1, h2, le_trans hpow (le_trans (by rw [← hlow]; exact hsq) hmul)⟩
    · simp at hcond
      obtain ⟨h1, -, h2'⟩ := hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma2 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma2])
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans hs h2'
      have hprod : (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul h1 h2' (by positivity) hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hprod_eq : (N : ℝ) ^ (199 / 500 : ℝ) = (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 := by
        rw [show (199 / 500 : ℝ) = kappa2 + sigma2 by norm_num [kappa2, sigma2], Real.rpow_add hNpos]
      exact ⟨h1, h2, le_trans hprod_eq.le hprod⟩
  obtain ⟨hκ1, hκ2, hprod_ge⟩ := hcoord
  -- cube bound
  have hq2sq : ((q.2 : ℝ)) ^ 2 < (N : ℝ) / q.1 :=
    (Real.lt_sqrt hq2pos.le).mp hsqrt
  have hq1sq : (q.1 : ℝ) ^ 2 < (q.2 : ℝ) ^ 2 := by
    have := pow_lt_pow_left₀ hltR hq1pos.le (by norm_num : (2:ℕ) ≠ 0)
    simpa using this
  have hq1cube : (q.1 : ℝ) ^ 3 < (N : ℝ) := by
    have h2 : (q.1 : ℝ) ^ 2 < (N : ℝ) / q.1 := lt_trans hq1sq hq2sq
    have h3 : (q.1 : ℝ) ^ 2 * q.1 < (N : ℝ) := (lt_div_iff₀ hq1pos).mp h2
    have he : (q.1 : ℝ) ^ 2 * q.1 = (q.1 : ℝ) ^ 3 := by ring
    linarith
  -- upper bound on product
  have hprod_lt : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
    rw [hcast]
    have h1 : (q.1 : ℝ) * (q.2 : ℝ) < (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) :=
      mul_lt_mul_of_pos_left hsqrt hq1pos
    have h2 : (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) = Real.sqrt ((N : ℝ) * q.1) := by
      calc (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1)
          = Real.sqrt ((q.1 : ℝ) ^ 2) * Real.sqrt ((N : ℝ) / q.1) := by
              rw [Real.sqrt_sq hq1pos.le]
        _ = Real.sqrt ((q.1 : ℝ) ^ 2 * ((N : ℝ) / q.1)) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt ((N : ℝ) * q.1) := by
              congr 1; field_simp
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hcubeR : (q.1 : ℝ) ^ (3 : ℝ) < (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hq1cube
      have hlt3 := (Real.lt_rpow_inv_iff_of_pos (x := (q.1 : ℝ)) (y := (N : ℝ))
        (z := (3 : ℝ)) hq1pos.le hNpos.le (by norm_num)).mpr hcubeR
      have hinv : (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
      rwa [hinv] at hlt3
    have h3 : Real.sqrt ((N : ℝ) * q.1) < Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by
      apply Real.sqrt_lt_sqrt (by positivity)
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hq1_lt) hNpos
    have h4 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [pow_two]
      have e1 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_one]
      rw [e1, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      norm_num
    have h5 : Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [h4, Real.sqrt_sq (by positivity)]
    linarith
  have hprod_le_N : ((q.1 * q.2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hle : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact le_trans hprod_lt.le hle
  have hprod_le_Nnat : q.1 * q.2 ≤ N := by exact_mod_cast hprod_le_N
  exact ⟨hP1, hP2, hc1, hc2, hlt, hsqrt, hκ1, hκ2, hq1cube, hprod_lt, hprod_ge, hprod_le_Nnat⟩

lemma sw349_pair_X_bounds_k7q2 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) {q : ℕ × ℕ}
    (hq : q ∈ switchedPairs N i) :
    let X := N / (q.1 * q.2)
    (N : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ∧ (X : ℝ) ≤ (N : ℝ) ∧
      X ≤ N ∧ 1 ≤ X := by
  intro X
  have hN2 : 2 ≤ N := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hprod_lt, -, hprod_le⟩ := sw349_pair_props_k7q2 hN2 hi hq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hprod_pos : 0 < q.1 * q.2 := by
    have hq1 : 0 < q.1 := (sw349_pair_props_k7q2 hN2 hi hq).1.pos
    have hq2 : 0 < q.2 := (sw349_pair_props_k7q2 hN2 hi hq).2.1.pos
    positivity
  -- X equals the floor of the real quotient
  have hXfloor : (X : ℕ) = ⌊(N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_div_eq_div]
  have hXeq : (X : ℝ) = ((⌊(N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
    rw [← hXfloor]
  have hlt_floor := Nat.lt_floor_add_one ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ))
  -- real quotient exceeds N^(1/4)
  have hdivreal : (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ))]
    have h4 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have hle : (N : ℝ) ^ (11 / 12 : ℝ) ≤ (N : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 12 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have hmul := mul_lt_mul_of_pos_left hprod_lt (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ))
    rw [h4] at hmul
    linarith
  have hX1 : (N : ℝ) ^ (1 / 4 : ℝ) < (X : ℝ) + 1 := by
    rw [hXeq]
    exact lt_trans hdivreal hlt_floor
  -- N^(1/3) ≥ 2 N^(1/4)
  have hN12 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hpow : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
      have h2 : (2 : ℝ) ^ (12 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
      have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^12) h2 (by norm_num : (0:ℝ) ≤ 1/12)
      have e : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) = (2 : ℝ) := by
        rw [← Real.rpow_natCast (2:ℝ) 12, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at h
    exact hpow
  have hN13 : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hsplit : (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hN12 (by positivity : (0:ℝ) ≤ (N:ℝ)^(1/4:ℝ))
    linarith
  have hbig : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ))]
    have h2 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have := mul_le_mul_of_nonneg_left hprod_lt.le (by positivity : (0:ℝ) ≤ (N:ℝ)^(1/3:ℝ))
    rwa [h2] at this
  have hXle : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) := by
    have hbound : (N : ℝ) ^ (1 / 3 : ℝ) < (X : ℝ) + 1 := by
      rw [hXeq]; exact lt_of_le_of_lt hbig hlt_floor
    have hN14ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h2 : (1 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 1 ≤ N by omega)
      have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1:ℝ)^4) h2 (by norm_num : (0:ℝ) ≤ 1/4)
      have e : ((1 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (1 : ℝ) := by
        rw [← Real.rpow_natCast (1:ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at h
    linarith
  have hXleN : (X : ℝ) ≤ (N : ℝ) := by
    have : X ≤ N := Nat.div_le_self N (q.1 * q.2)
    exact_mod_cast this
  have hXge1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : ((1 : ℝ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 : (1 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 1 ≤ N by omega)
        have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1:ℝ)^4) h2 (by norm_num : (0:ℝ) ≤ 1/4)
        have e : ((1 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (1 : ℝ) := by
          rw [← Real.rpow_natCast (1:ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [e] at h
      simpa using hpow
    have : (1 : ℝ) ≤ (X : ℝ) := le_trans h1 hXle
    exact_mod_cast this
  exact ⟨hXle, hXleN, Nat.div_le_self N _, hXge1⟩

lemma sw349_card_switchedPairs_le_k7q2 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    ((switchedPairs N i).card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsub : switchedPairs N i ⊆
      (Finset.range (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1)) ×ˢ
        (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)) := by
    intro q hq
    obtain ⟨-, -, -, -, hlt, hsqrt, -, -, hcube, -, -, -⟩ := sw349_pair_props_k7q2 hN2 hi hq
    have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (sw349_pair_props_k7q2 hN2 hi hq).1.pos
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hcubeR : (q.1 : ℝ) ^ (3 : ℝ) < (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hcube
      have hlt3 := (Real.lt_rpow_inv_iff_of_pos (x := (q.1 : ℝ)) (y := (N : ℝ))
        (z := (3 : ℝ)) hq1pos.le hNpos.le (by norm_num)).mpr hcubeR
      have hinv : (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
      rwa [hinv] at hlt3
    have hq1lt : q.1 < ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq1_lt.le)) (Nat.lt_floor_add_one _)
    have hq2_lt : (q.2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv : (N : ℝ) / (q.1 : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hq1pos]
        have hq1ge : (1 : ℝ) ≤ (q.1 : ℝ) := by
          exact_mod_cast (sw349_pair_props_k7q2 hN2 hi hq).1.one_lt.le
        nlinarith
      have hs := Real.sqrt_le_sqrt hdiv
      have hsqN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      exact lt_of_lt_of_le hsqrt (by rwa [hsqN] at hs)
    have hq2lt : q.2 < ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq2_lt.le)) (Nat.lt_floor_add_one _)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq1lt, Finset.mem_range.mpr hq2lt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have h1 : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have h2 : ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have hmul : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
      ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
      4 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
    calc _ ≤ (2 * (N : ℝ) ^ (1 / 3 : ℝ)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hcardR : ((switchedPairs N i).card : ℝ) ≤
      ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [hpow] at hmul
  exact le_trans hcardR hmul

/-! ### Elementary summatory bounds -/

lemma sw349_log_ne_zero_k7q2 {N : ℕ} (hN : 2 ≤ N) :
    (Real.log (N : ℝ) : ℂ) ≠ 0 := by
  have h : Real.log (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  exact_mod_cast h

lemma sw349_prime_recip_le_k7q2 (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  refine le_trans ?_ h
  have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆ Finset.Icc 1 N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.one_lt.le, Nat.lt_succ_iff.mp hp.1⟩
  have h1 : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro p _
    rw [one_div]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma sw349_totient_restricted_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ D r : ℕ, 1 ≤ r →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d), (1 : ℝ) / (d.totient : ℝ)) ≤
        C * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by
  obtain ⟨C0, hC0, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨C0, hC0, fun D r hr => ?_⟩
  calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d), (1 : ℝ) / (d.totient : ℝ))
      ≤ (1 / (r.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m.totient : ℝ) :=
        LeanLab.PNTPort.BV.sum_dvd_inv_totient_le hr D
    _ ≤ (1 / (r.totient : ℝ)) * (C0 * (1 + Real.log (D : ℝ))) := by
        apply mul_le_mul_of_nonneg_left (hsum D) (by positivity)
    _ = C0 * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by ring

lemma sw349_sum_range_prime_eq_k7q2 (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ (Finset.range (X + 1)).filter Nat.Prime, f n) =
      ∑ n ∈ Finset.Icc 2 X, if n.Prime then f n else 0 := by
  have hset : (Finset.range (X + 1)).filter Nat.Prime =
      (Finset.Icc 2 X).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    · rintro ⟨⟨h2, hle⟩, hp⟩; exact ⟨by omega, hp⟩
  calc (∑ n ∈ (Finset.range (X + 1)).filter Nat.Prime, f n)
      = ∑ n ∈ (Finset.Icc 2 X).filter Nat.Prime, f n := by rw [hset]
    _ = ∑ n ∈ Finset.Icc 2 X, if n.Prime then f n else 0 := by
        rw [Finset.sum_filter]

lemma sw349_tele_k7q2 {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Ico 2 N,
        ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1))) =
      1 / Real.log 2 - 1 / Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top (a := 2) (b := N) hN, ih]
      push_cast <;> ring

lemma sw349_theta_abel_identity_k7q2 (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, a n) =
      (∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ) +
      ∑ n ∈ Finset.Ico 2 N,
        (∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
          (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
      have hlog2 : (Real.log ((2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
        have : Real.log ((2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        exact_mod_cast this
      simp only [Finset.Icc_self, Finset.Ico_self, Finset.sum_singleton, Finset.sum_empty,
        add_zero]
      field_simp
  | succ N hN ih =>
      have hp : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast <;> ring
      have hlogN : (Real.log (N : ℝ) : ℂ) ≠ 0 := sw349_log_ne_zero_k7q2 hN
      have hlogN1 : (Real.log ((N : ℝ) + 1) : ℂ) ≠ 0 := by
        have h : Real.log ((N : ℝ) + 1) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < N + 1 by omega)))
        exact_mod_cast h
      have hT : (∑ n ∈ Finset.Icc 2 (N + 1), a n * (Real.log n : ℂ)) =
          (∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) +
            a (N + 1) * (Real.log ((N : ℝ) + 1) : ℂ) := by
        rw [Finset.sum_Icc_succ_top (a := 2) (b := N) (by omega), hp]
      have hS : (∑ n ∈ Finset.Icc 2 (N + 1), a n) =
          (∑ n ∈ Finset.Icc 2 N, a n) + a (N + 1) := by
        rw [Finset.sum_Icc_succ_top (a := 2) (b := N) (by omega)]
      rw [hT, hS, Finset.sum_Ico_succ_top (a := 2) (b := N) hN, ih]
      field_simp [hlogN, hlogN1]
      push_cast <;> ring

lemma sw349_abel_bound_k7q2 (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : ∀ n ∈ Finset.Icc 2 N, ‖∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc 2 N, a n‖ ≤ M / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hdiff : ∀ n ∈ Finset.Ico 2 N,
      0 ≤ (1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hle : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hl hle
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : ∀ n ∈ Finset.Ico 2 N,
      ‖(1 : ℂ) / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ)‖ =
        (1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hl : Real.log n ≠ 0 := ne_of_gt (Real.log_pos (by linarith : (1 : ℝ) < n))
    have hl1 : Real.log ((n : ℝ) + 1) ≠ 0 :=
      ne_of_gt (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ) + 1))
    have hcast : (1 : ℂ) / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ) =
        Complex.ofReal ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff n hn)]
  rw [sw349_theta_abel_identity_k7q2 a hN]
  have hterm : ∀ n ∈ Finset.Ico 2 N,
      ‖(∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
        (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖ ≤
      M * ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    intro n hn
    rw [norm_mul, hcoef n hn]
    have hn' : n ∈ Finset.Icc 2 N := by
      rw [Finset.mem_Ico] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.le⟩
    exact mul_le_mul_of_nonneg_right (hM n hn') (hdiff n hn)
  calc ‖(∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ) +
        ∑ n ∈ Finset.Ico 2 N, (∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
          (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖
      ≤ ‖(∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ)‖ +
          ∑ n ∈ Finset.Ico 2 N, ‖(∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
            (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖ := by
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ M / Real.log N + ∑ n ∈ Finset.Ico 2 N,
          M * ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
        refine add_le_add ?_ (Finset.sum_le_sum hterm)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN]
        exact div_le_div_of_nonneg_right (hM N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)) hlogN.le
    _ = M / Real.log 2 := by
        rw [← Finset.mul_sum, sw349_tele_k7q2 hN]
        field_simp <;> ring

lemma sw349_theta_psi_diff_k7q2 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
      LeanLab.PNTPort.BV.psiChi x χ‖ ≤ 2 * Real.sqrt x * Real.log x := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hpsi : LeanLab.PNTPort.BV.psiChi x χ =
      ∑ n ∈ Finset.Icc 2 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) := by
    unfold LeanLab.PNTPort.BV.psiChi
    have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    symm
    refine Finset.sum_subset hsub (fun n hn hn2 => ?_)
    simp only [Finset.mem_Icc] at hn hn2
    have hn1 : n = 1 := by omega
    subst hn1
    simp
  rw [hpsi, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ Finset.Icc 2 N,
        ((if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d))‖
      ≤ ∑ n ∈ Finset.Icc 2 N, ‖(if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 N,
        (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hp : n.Prime
        · rw [if_pos hp, if_neg (not_not.mpr hp)]
          have hΛ : ArithmeticFunction.vonMangoldt n = Real.log n :=
            ArithmeticFunction.vonMangoldt_apply_prime hp
          rw [hΛ, mul_comm (Real.log n : ℂ) (χ (n : ZMod d)), sub_self, norm_zero]
        · rw [if_neg hp, if_pos hp, zero_sub, norm_neg]
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n :=
            ArithmeticFunction.vonMangoldt_nonneg
          have hχ : ‖χ (n : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod d)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
          calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod d)‖
              ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                mul_le_mul_of_nonneg_left hχ hΛ0
            _ = ArithmeticFunction.vonMangoldt n := mul_one _
    _ ≤ ∑ n ∈ Finset.Ioc 0 N with ¬ n.Prime, ArithmeticFunction.vonMangoldt n := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
        · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime x]
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le (by linarith)

lemma sw349_exp_decay_self_k7q2 {c : ℝ} (hc : 0 < c) {X n : ℝ}
    (hX : 2 ≤ X) (hn2 : 2 ≤ n) (hnX : n ≤ X) (hu : c ^ 2 ≤ Real.log X) :
    n * Real.exp (-c * Real.sqrt (Real.log n)) ≤
      X * Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
  have hn0 : 0 < n := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog_le : Real.log n ≤ Real.log X := Real.log_le_log hn0 hnX
  have hsqn : 0 ≤ Real.sqrt (Real.log n) := Real.sqrt_nonneg _
  have hsqX : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hmain : Real.log n - c * Real.sqrt (Real.log n) ≤
      Real.log X - (c / 2) * Real.sqrt (Real.log X) := by
    rcases le_or_gt (Real.log n) (Real.log X / 2) with hle | hgt
    · have hc_le : c ≤ Real.sqrt (Real.log X) := (Real.le_sqrt hc.le (by positivity)).mpr hu
      have h1 : Real.log n - c * Real.sqrt (Real.log n) ≤ Real.log n := by
        nlinarith [mul_nonneg hc.le hsqn]
      have h2 : (c / 2) * Real.sqrt (Real.log X) ≤ Real.log X / 2 := by
        have h3 : c * Real.sqrt (Real.log X) ≤ Real.log X := by
          calc c * Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log X) * Real.sqrt (Real.log X) :=
                mul_le_mul_of_nonneg_right hc_le hsqX
            _ = Real.log X := by rw [← pow_two, Real.sq_sqrt hlogX0]
        linarith
      linarith
    · have hsqrt_le : Real.sqrt (Real.log X / 2) ≤ Real.sqrt (Real.log n) :=
        Real.sqrt_le_sqrt hgt.le
      have h1 : Real.log n - c * Real.sqrt (Real.log n) ≤
          Real.log X - c * Real.sqrt (Real.log X / 2) := by
        have := mul_le_mul_of_nonneg_left hsqrt_le hc.le
        linarith
      have h2 : (c / 2) * Real.sqrt (Real.log X) ≤ c * Real.sqrt (Real.log X / 2) := by
        have hhalf : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log X / 2) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (Real.log X) / 2)]
          apply Real.sqrt_le_sqrt
          have hsX : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X := by
            rw [← pow_two, Real.sq_sqrt hlogX0]
          nlinarith
        calc (c / 2) * Real.sqrt (Real.log X) = c * (Real.sqrt (Real.log X) / 2) := by ring
          _ ≤ c * Real.sqrt (Real.log X / 2) :=
              mul_le_mul_of_nonneg_left hhalf hc.le
      linarith
  have hn_exp : n = Real.exp (Real.log n) := (Real.exp_log hn0).symm
  have hX_exp : X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
  rw [hn_exp, hX_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmain' : Real.log n + -(c * Real.sqrt (Real.log n)) ≤
      Real.log X + -((c / 2) * Real.sqrt (Real.log X)) := by linarith [hmain]
  simpa [Real.log_exp] using hmain'

lemma sw349_numeric_aux_k7q2 {c : ℝ} (hc : 0 < c) :
    ∃ U0 : ℝ, 0 ≤ U0 ∧ c ^ 2 ≤ U0 ∧ ∀ u : ℝ, U0 ≤ u → 0 ≤ u →
      (u ^ (9 / 10 : ℝ) ≤ u - (c / 2) * Real.sqrt u) ∧
      ((c / 2) * Real.sqrt u ≤ u / 4) ∧
      (2 * Real.sqrt (Real.exp u) * u ≤ Real.exp u * Real.exp (-(c / 2) * Real.sqrt u)) := by
  set B1 : ℝ := (2 : ℝ) ^ (10 : ℕ) with hB1
  set B2 : ℝ := max (c ^ 2) (max ((2 * c) ^ 2) 112) with hB2
  set U0 : ℝ := max B1 B2 with hU0
  have hB1pos : (0 : ℝ) ≤ B1 := by rw [hB1]; positivity
  have hB2ge1 : (1 : ℝ) ≤ 112 := by norm_num
  have hB2pos : (0 : ℝ) ≤ B2 := by
    rw [hB2]
    exact le_trans (le_trans (by norm_num : (0:ℝ) ≤ 112) (le_max_right ((2*c)^2) 112))
      (le_max_right (c^2) (max ((2*c)^2) 112))
  refine ⟨U0, le_trans hB1pos (le_max_left _ _), ?_, ?_⟩
  · rw [hU0, hB2]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · intro u hu hu0
    have hB1le : B1 ≤ u := le_trans (le_max_left B1 B2) hu
    have hB2le : B2 ≤ u := le_trans (le_max_right B1 B2) hu
    rw [hB2] at hB2le
    have hu2 : (2 : ℝ) ^ (10 : ℕ) ≤ u := by rwa [hB1] at hB1le
    have huc : c ^ 2 ≤ u := le_trans (le_max_left (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le
    have hu2c : (2 * c) ^ 2 ≤ u :=
      le_trans (le_max_left ((2 * c) ^ 2) 112)
        (le_trans (le_max_right (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le)
    have hu112 : (112 : ℝ) ≤ u :=
      le_trans (le_max_right ((2 * c) ^ 2) 112)
        (le_trans (le_max_right (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le)
    have hsqrt_ge_c : c ≤ Real.sqrt u := (Real.le_sqrt hc.le (by positivity)).mpr huc
    have hsqrt_ge_2c : 2 * c ≤ Real.sqrt u :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hu2c
    have hsq : Real.sqrt u * Real.sqrt u = u := by
      rw [← pow_two, Real.sq_sqrt hu0]
    have h10 : (2 : ℝ) ≤ u ^ (1 / 10 : ℝ) := by
      have hpow : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ u ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hu2 (by norm_num)
      have e : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (2 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at hpow
    have hpow1 : u ^ (9 / 10 : ℝ) ≤ u / 2 := by
      have hmul : u ^ (9 / 10 : ℝ) * u ^ (1 / 10 : ℝ) = u := by
        rw [← Real.rpow_add (by linarith), show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
          Real.rpow_one]
      have hpos : 0 < u ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hle : 2 * u ^ (9 / 10 : ℝ) ≤ u ^ (9 / 10 : ℝ) * u ^ (1 / 10 : ℝ) := by
        rw [hmul]
        nlinarith
      linarith
    have hpart1 : u ^ (9 / 10 : ℝ) ≤ u - (c / 2) * Real.sqrt u := by
      have h2 : (c / 2) * Real.sqrt u ≤ u / 2 := by
        have h3 : c * Real.sqrt u ≤ u := by
          calc c * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u :=
                mul_le_mul_of_nonneg_right hsqrt_ge_c (Real.sqrt_nonneg u)
            _ = u := hsq
        linarith
      linarith
    have hpart2 : (c / 2) * Real.sqrt u ≤ u / 4 := by
      have h3 : c * Real.sqrt u ≤ u / 2 := by
        have h := mul_le_mul_of_nonneg_right hsqrt_ge_2c (Real.sqrt_nonneg u)
        rw [hsq] at h
        nlinarith [Real.sqrt_nonneg u]
      linarith
    have hpart3 : 2 * Real.sqrt (Real.exp u) * u ≤
        Real.exp u * Real.exp (-(c / 2) * Real.sqrt u) := by
      rw [← Real.exp_half u, ← Real.exp_add]
      have hsplit : u + -(c / 2) * Real.sqrt u =
          u / 2 + (u / 2 - (c / 2) * Real.sqrt u) := by ring
      have hge : u / 4 ≤ u / 2 - (c / 2) * Real.sqrt u := by linarith
      have hexp1 : Real.exp (u / 4) ≤ Real.exp (u / 2 - (c / 2) * Real.sqrt u) :=
        Real.exp_le_exp.mpr hge
      have h2u : 2 * u ≤ Real.exp (u / 4) := by
        have h1 : u / 8 + 1 ≤ Real.exp (u / 8) := Real.add_one_le_exp (u / 8)
        have h1pos : 0 ≤ u / 8 + 1 := by positivity
        have h1' : 1 + u / 8 ≤ Real.exp (u / 8) := by linarith
        have hsqexp : (1 + u / 8) ^ 2 ≤ (Real.exp (u / 8)) ^ 2 := by
          have h1pos' : 0 ≤ 1 + u / 8 := by positivity
          exact pow_le_pow_left₀ h1pos' h1' 2
        have hexp : (Real.exp (u / 8)) ^ 2 = Real.exp (u / 4) := by
          rw [pow_two, ← Real.exp_add]
          congr 1; ring
        have hquad : 2 * u ≤ (1 + u / 8) ^ 2 := by
          have hmul : 0 ≤ u * (u - 112) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
      calc 2 * Real.exp (u / 2) * u = Real.exp (u / 2) * (2 * u) := by ring
        _ ≤ Real.exp (u / 2) * Real.exp (u / 4) :=
              mul_le_mul_of_nonneg_left h2u (Real.exp_pos _).le
        _ ≤ Real.exp (u / 2) * Real.exp (u / 2 - (c / 2) * Real.sqrt u) :=
              mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
        _ = Real.exp (u / 2 + (u / 2 - (c / 2) * Real.sqrt u)) := by rw [Real.exp_add]
        _ = Real.exp (u + -(c / 2) * Real.sqrt u) := by rw [hsplit]
    exact ⟨hpart1, hpart2, hpart3⟩

lemma sw349_piChi_le_k7q2 :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N0 : ℝ, ∀ X : ℝ, N0 ≤ X → ∀ d : ℕ, 1 ≤ d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → (d : ℝ) ≤ Real.log X ^ (9 : ℝ) →
        ‖∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, χ (n : ZMod d)‖ ≤
          K * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨c₁, K₁, hc₁, hbound⟩ :=
    LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound (10 : ℝ) (by norm_num)
  obtain ⟨U0, hU0, hUc, hnum⟩ := sw349_numeric_aux_k7q2 hc₁
  set U := max U0 112 with hUdef
  have hU : 0 ≤ U := le_trans hU0 (le_max_left _ _)
  have hUc : c₁ ^ 2 ≤ U := le_trans hUc (le_max_left _ _)
  have hU112 : (112 : ℝ) ≤ U := le_max_right U0 112
  refine ⟨c₁ / 2, by positivity, (max K₁ 0 + 8) / Real.log 2, Real.exp U, ?_⟩
  intro X hX0 d hd χ hχ hdle
  have hX2 : 2 ≤ X := by
    have h1 : U + 1 ≤ Real.exp U := Real.add_one_le_exp U
    have hU1 : (1 : ℝ) ≤ U := by linarith
    linarith
  have hXpos : 0 < X := by linarith
  have hlogX : U ≤ Real.log X := by
    rw [← Real.log_exp U]
    exact Real.log_le_log (Real.exp_pos U) hX0
  have hu0 : 0 ≤ Real.log X := by linarith
  have hd2 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have hd0 : d = 1 := by omega
      subst hd0
      haveI : NeZero (1 : ℕ) := ⟨by norm_num⟩
      have hcond1 : χ.conductor = 1 := Nat.dvd_one.mp χ.conductor_dvd_level
      exact (hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 hcond1)).elim
    · exact h
  haveI : NeZero d := ⟨by omega⟩
  set N := ⌊X⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor hX2
  have hpsi_six : ∀ t : ℝ, 0 ≤ t → Chebyshev.psi t ≤ 6 * t := by
    intro t ht
    have h := Chebyshev.psi_le_const_mul_self ht
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    nlinarith
  have hnumX := hnum (Real.log X) (le_trans (le_max_left U0 112) hlogX) hu0
  obtain ⟨hnum1, hnum2, hnum3⟩ := hnumX
  have hMbound : ∀ n ∈ Finset.Icc 2 N,
      ‖∑ k ∈ Finset.Icc 2 n,
        (if k.Prime then (χ (k : ZMod d) : ℂ) else 0) * (Real.log k : ℂ)‖ ≤
        (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
    intro n hn
    have hn2N : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2N
    have hnX : (n : ℝ) ≤ X := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact this.trans (Nat.floor_le hXpos.le)
    have heq : (∑ k ∈ Finset.Icc 2 n,
        (if k.Prime then (χ (k : ZMod d) : ℂ) else 0) * (Real.log k : ℂ)) =
        ∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    rw [heq]
    have hbase : 0 ≤ X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by positivity
    have hmulc : (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) =
        (max K₁ 0 + 8) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by ring
    rw [hmulc]
    by_cases hSW : (d : ℝ) ≤ Real.log (n : ℝ) ^ (10 : ℝ)
    · have hdiff := sw349_theta_psi_diff_k7q2 χ hnR2
      rw [Nat.floor_natCast] at hdiff
      have hpsi_bound := hbound (n : ℝ) hnR2 d χ hχ hSW
      have hdecay := sw349_exp_decay_self_k7q2 hc₁ hX2 hnR2 hnX
        (le_trans hUc hlogX)
      have hpsi' : ‖LeanLab.PNTPort.BV.psiChi (n : ℝ) χ‖ ≤
          max K₁ 0 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        have h1 : K₁ * (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) ≤
            max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := by
          have hpos : 0 ≤ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have h := mul_le_mul_of_nonneg_right (le_max_left K₁ 0) hpos
          calc K₁ * (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))
              = K₁ * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := by ring
            _ ≤ max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := h
        have h2 : max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) ≤
            max K₁ 0 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdecay (le_max_right K₁ 0)
        exact le_trans (le_trans hpsi_bound h1) h2
      have hdiff' : ‖(∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0) -
            LeanLab.PNTPort.BV.psiChi (n : ℝ) χ‖ ≤
          X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hnX
        have hlog_le : Real.log (n : ℝ) ≤ Real.log X :=
          Real.log_le_log (by positivity) hnX
        have hmul1 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
            2 * Real.sqrt X * Real.log X := by
          have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith : (1:ℝ) ≤ n)
          have hsqrt0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
          nlinarith
        have hXeq : X = Real.exp (Real.log X) := (Real.exp_log hXpos).symm
        have hmain : 2 * Real.sqrt X * Real.log X ≤
            X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
          rwa [← hXeq] at hnum3
        exact le_trans (le_trans hdiff hmul1) hmain
      have htheta' : ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖ ≤
          (max K₁ 0 + 1) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
        set T := ∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0
        set P := LeanLab.PNTPort.BV.psiChi (n : ℝ) χ
        have htri : ‖T‖ ≤ ‖T - P‖ + ‖P‖ := by
          have h := norm_add_le (T - P) P
          simpa [sub_add_cancel] using h
        have hdiff'' : ‖T - P‖ ≤ 1 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
          simpa using hdiff'
        have hpsi'' : ‖P‖ ≤ max K₁ 0 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
          simpa [mul_assoc] using hpsi'
        calc ‖T‖ ≤ ‖T - P‖ + ‖P‖ := htri
          _ ≤ 1 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) +
                max K₁ 0 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) :=
              add_le_add hdiff'' hpsi''
          _ = (max K₁ 0 + 1) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by ring
      have hle8 : (max K₁ 0 + 1) ≤ (max K₁ 0 + 8) := by linarith
      have := mul_le_mul_of_nonneg_right hle8 hbase
      linarith
    · -- trivial bound
      have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith : (1:ℝ) < n)
      have hltpow : (Real.log (n : ℝ)) ^ (10 : ℝ) < (d : ℝ) := not_le.mp hSW
      have hdnonneg : (0 : ℝ) ≤ d := by positivity
      have hrpow : Real.log (n : ℝ) < (d : ℝ) ^ (1 / 10 : ℝ) := by
        have h1 : ((Real.log (n : ℝ)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) <
            (d : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hltpow (by norm_num)
        have e : ((Real.log (n : ℝ)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) = Real.log (n : ℝ) := by
          rw [← Real.rpow_mul hlogpos.le]
          norm_num
        rwa [e] at h1
      have hd_le : (d : ℝ) ^ (1 / 10 : ℝ) ≤ (Real.log X) ^ (9 / 10 : ℝ) := by
        have h1 : (d : ℝ) ^ (1 / 10 : ℝ) ≤ (Real.log X ^ (9 : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hdnonneg hdle (by norm_num)
        have e : (Real.log X ^ (9 : ℝ)) ^ (1 / 10 : ℝ) = (Real.log X) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_mul hu0]
          norm_num
        rwa [e] at h1
      have hn_lt : (n : ℝ) ≤ Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) := by
        have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by positivity)).symm
        rw [hn_exp]
        apply Real.exp_le_exp.mpr
        exact le_trans hrpow.le hd_le
      have hexp_le : Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤
          X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        calc Real.exp ((Real.log X) ^ (9 / 10 : ℝ))
            ≤ Real.exp (Real.log X - (c₁ / 2) * Real.sqrt (Real.log X)) :=
              Real.exp_le_exp.mpr hnum1
          _ = Real.exp (Real.log X) * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by rw [Real.exp_log hXpos]
      have hpsi6 := hpsi_six (n : ℝ) (by positivity)
      have htheta_le : ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖ ≤
          Chebyshev.theta (n : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hsub : (Finset.Icc 2 n) = Finset.Icc 2 n := rfl
        calc ∑ k ∈ Finset.Icc 2 n,
            ‖if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖
            ≤ ∑ k ∈ Finset.Icc 2 n,
              if k.Prime then Real.log (k : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro k _
              by_cases hk : k.Prime
              · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
                simp only [hk, if_true]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (Real.log_nonneg hk1)]
                exact mul_le_of_le_one_left (Real.log_nonneg hk1)
                  (DirichletCharacter.norm_le_one χ (k : ZMod d))
              · simp only [hk, if_false, norm_zero, le_refl]
          _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊(n : ℝ)⌋₊ with k.Prime, Real.log (k : ℝ) := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                simp only [Finset.mem_filter, Finset.mem_Ioc]
                have : k ≤ ⌊(n : ℝ)⌋₊ := by simpa [Nat.floor_natCast] using hk.1.2
                exact ⟨⟨by omega, this⟩, hk.2⟩
              · intro _ _ _; positivity
          _ = Chebyshev.theta (n : ℝ) := by
              simp [Chebyshev.theta, Nat.floor_natCast]
      have hpsi6' : Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := hpsi6
      have hθψ : Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
        Chebyshev.theta_le_psi (n : ℝ)
      calc ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖
          ≤ Chebyshev.theta (n : ℝ) := htheta_le
        _ ≤ Chebyshev.psi (n : ℝ) := hθψ
        _ ≤ 6 * (n : ℝ) := hpsi6'
        _ ≤ 6 * Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) := by gcongr
        _ ≤ 6 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by gcongr
        _ ≤ (max K₁ 0 + 8) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
            have hle8 : (6 : ℝ) ≤ max K₁ 0 + 8 := by
              have := le_max_right K₁ 0; linarith
            exact mul_le_mul_of_nonneg_right hle8 hbase
  -- Abel bound for piChi
  have hpi := sw349_abel_bound_k7q2
    (fun n : ℕ => (if n.Prime then χ (n : ZMod d) else 0))
    hN2 (M := (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)))
    (fun n hn => hMbound n hn)
  have hpi_eq : (∑ n ∈ Finset.Icc 2 N,
      (if n.Prime then χ (n : ZMod d) else 0)) =
      ∑ n ∈ (Finset.range (N + 1)).filter Nat.Prime, χ (n : ZMod d) := by
    rw [sw349_sum_range_prime_eq_k7q2 N (fun n => χ (n : ZMod d))]
  rw [hpi_eq] at hpi
  have hN_eq : N = ⌊X⌋₊ := rfl
  rw [hN_eq] at hpi
  calc ‖∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, χ (n : ZMod d)‖
      ≤ (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) /
          Real.log 2 := hpi
    _ = (max K₁ 0 + 8) / Real.log 2 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by ring


/-! ### Character orthogonality and the per-pair count decomposition -/

lemma sw349_filter_prime_mul_eq_k7q2 {N m : ℕ} (hm : 0 < m) :
    (Finset.range (N + 1)).filter (fun k => k.Prime ∧ m * k ≤ N) =
      (Finset.range (N / m + 1)).filter Nat.Prime := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hklt, hp, hle⟩
    refine ⟨?_, hp⟩
    have hk : k ≤ N / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hle)
    omega
  · rintro ⟨hklt, hp⟩
    have hk : k ≤ N / m := by omega
    have hle : k * m ≤ N := (Nat.le_div_iff_mul_le hm).mp hk
    have hmul : m * k ≤ N := by simpa [mul_comm] using hle
    have hk_le_N : k ≤ N := by
      have h1 : k ≤ m * k := Nat.le_mul_of_pos_left k hm
      omega
    exact ⟨by omega, hp, hmul⟩

lemma sw349_dvd_sub_iff_zmod_k7q2 {N n d : ℕ} (hnd : n ≤ N) :
    d ∣ N - n ↔ (n : ZMod d) = (N : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hnd]

lemma sw349_indicator_char_k7q2 {N n d : ℕ} [NeZero d] (hnd : n ≤ N)
    (hcop : Nat.Coprime d N) :
    (if d ∣ N - n then (1 : ℂ) else 0) =
      (1 / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) * χ (n : ZMod d) := by
  have hNunit : IsUnit (N : ZMod d) :=
    (ZMod.isUnit_iff_coprime N d).2 hcop.symm
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d) hNunit (n : ZMod d)
  have hφ0 : (d.totient : ℂ) ≠ 0 := by
    have : d.totient ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
    exact_mod_cast this
  by_cases h : d ∣ N - n
  · rw [if_pos h]
    have hEq : (N : ZMod d) = (n : ZMod d) :=
      ((sw349_dvd_sub_iff_zmod_k7q2 hnd).mp h).symm
    rw [horth, if_pos hEq, one_div]
    field_simp
  · rw [if_neg h, horth]
    have hne : (N : ZMod d) ≠ (n : ZMod d) := by
      intro he
      exact h ((sw349_dvd_sub_iff_zmod_k7q2 hnd).mpr he.symm)
    rw [if_neg hne, mul_zero]

lemma sw349_card_filter_complex_k7q2 {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ((s.filter p).card : ℂ) = ∑ x ∈ s, (if p x then (1 : ℂ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma sw349_principal_char_apply_k7q2 {d : ℕ} [NeZero d] (x : ZMod d) :
    (1 : DirichletCharacter ℂ d) x = if IsUnit x then (1 : ℂ) else 0 := by
  by_cases hx : IsUnit x
  · rw [if_pos hx, MulChar.one_apply hx]
  · rw [if_neg hx, MulChar.map_nonunit _ hx]

lemma sw349_perq_identity_k7q2 {N d : ℕ} [NeZero d] (q : ℕ × ℕ)
    (hq : 0 < q.1 * q.2) (hcop : Nat.Coprime d N) :
    (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℂ) -
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℂ) /
        (d.totient : ℂ) =
    (1 / (d.totient : ℂ)) *
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
          χ ((N : ZMod d)⁻¹) *
            (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) -
        ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ)) := by
  set m0 : ℕ := q.1 * q.2 with hm0def
  set T : Finset ℕ := (Finset.range (N / m0 + 1)).filter Nat.Prime with hTdef
  have hm0pos : 0 < m0 := by rw [hm0def]; exact hq
  have hAeq : (Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m) =
      T.filter (fun m => d ∣ N - m0 * m) := by
    ext m
    simp only [T, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp, hle, hd⟩
      have hle' : m * m0 ≤ N := by simpa [mul_comm] using hle
      have hmle : m ≤ N / m0 := (Nat.le_div_iff_mul_le hm0pos).mpr hle'
      exact ⟨⟨by omega, hp⟩, hd⟩
    · rintro ⟨⟨hlt, hp⟩, hd⟩
      have hmle : m ≤ N / m0 := by omega
      have hle' : m * m0 ≤ N := (Nat.le_div_iff_mul_le hm0pos).mp hmle
      have hle : m0 * m ≤ N := by simpa [mul_comm] using hle'
      have hmN : m ≤ N := by
        have h1 : m ≤ m0 * m := Nat.le_mul_of_pos_left m hm0pos
        omega
      exact ⟨by omega, hp, hle, hd⟩
  have hmlt_le : ∀ m ∈ T, m0 * m ≤ N := by
    intro m hm
    simp only [T, Finset.mem_filter, Finset.mem_range] at hm
    have hmle : m ≤ N / m0 := by omega
    have hle' : m * m0 ≤ N := (Nat.le_div_iff_mul_le hm0pos).mp hmle
    simpa [mul_comm] using hle'
  have hAcomplex : (((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m)).card : ℂ) =
      ∑ m ∈ T, (if d ∣ N - m0 * m then (1 : ℂ) else 0) := by
    rw [hAeq]
    exact sw349_card_filter_complex_k7q2 T (fun m => d ∣ N - m0 * m)
  have hstep : (((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m)).card : ℂ) =
      (1 / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [hAcomplex]
    calc ∑ m ∈ T, (if d ∣ N - m0 * m then (1 : ℂ) else 0)
        = ∑ m ∈ T, (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          apply Finset.sum_congr rfl
          intro m hm
          exact sw349_indicator_char_k7q2 (hmlt_le m hm) hcop
      _ = (1 / (d.totient : ℂ)) *
            ∑ m ∈ T, ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          rw [Finset.mul_sum]
      _ = (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, ∑ m ∈ T, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          rw [Finset.sum_comm]
      _ = (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
          congr 1
          apply Finset.sum_congr rfl
          intro χ _
          rw [Finset.mul_sum]
  have hsplit : (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ T,
        χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d)) =
      (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
          (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) +
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
          ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
  have hNunit : IsUnit (N : ZMod d) :=
    (ZMod.isUnit_iff_coprime N d).2 hcop.symm
  have hNinvt : IsUnit ((N : ZMod d)⁻¹) := by
    obtain ⟨u, hu⟩ := hNunit
    refine ⟨u⁻¹, ?_⟩
    rw [← hu]
    simp
  have honeN : (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) = 1 := by
    rw [sw349_principal_char_apply_k7q2, if_pos hNinvt]
  have hprin : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
      (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) =
      ((T.filter (fun m => Nat.Coprime (m0 * m) d)).card : ℂ) := by
    have hcg : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
        (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) =
        ∑ m ∈ T, (if Nat.Coprime (m0 * m) d then (1 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [honeN, one_mul, sw349_principal_char_apply_k7q2]
      by_cases hc : IsUnit (((m0 * m : ℕ)) : ZMod d)
      · have hc' : Nat.Coprime (m0 * m) d := (ZMod.isUnit_iff_coprime (m0 * m) d).mp hc
        rw [if_pos hc, if_pos hc']
      · have hc' : ¬ Nat.Coprime (m0 * m) d := fun h => hc ((ZMod.isUnit_iff_coprime (m0 * m) d).mpr h)
        rw [if_neg hc, if_neg hc']
    rw [hcg]
    exact (sw349_card_filter_complex_k7q2 T (fun m => Nat.Coprime (m0 * m) d)).symm
  have hcardT : ((T.card : ℂ)) =
      ((T.filter (fun m => Nat.Coprime (m0 * m) d)).card : ℂ) +
      ((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun m => Nat.Coprime (m0 * m) d)
    exact_mod_cast h.symm
  have hbad : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
      (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) =
      -((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) := by
    rw [hprin, hcardT]
    ring
  -- assemble
  have hTdef2 : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime) = T := by
    rw [hTdef, hm0def]
  have hbad2 : (T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)) =
      ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
        (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) := by
    rw [hTdef, hm0def]
  have hsumχ : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
      χ ((N : ZMod d)⁻¹) *
        (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          χ (((q.1 * q.2 * m : ℕ)) : ZMod d))) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
        ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [hTdef2, Finset.mul_sum]
  have hsplit_f : (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
        ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) =
      (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
          (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) +
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
            (1 : DirichletCharacter ℂ d)),
          χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d))
      (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
    congr 1
    rw [Finset.mul_sum]
  have hsumχT : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d)) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.mul_sum]
  have hsumχ' : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            χ (((q.1 * q.2 * m : ℕ)) : ZMod d) :=
    hsumχT.symm.trans hsumχ.symm
  have hcardB : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card =
      T.card := by rw [hTdef2]
  have hinner :
      (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) =
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
            (1 : DirichletCharacter ℂ d)),
            χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) -
          ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ) := by
    rw [hsplit_f, hprin, hcardT, hsumχ']
    have hbadcard : ((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) =
        ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
          (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ) := by rw [hbad2]
    rw [hbadcard]
    ring
  rw [hcardB, hstep]
  rw [show (1 / (d.totient : ℂ)) *
        (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) / (d.totient : ℂ) =
      (1 / (d.totient : ℂ)) *
        ((∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ)) by ring]
  rw [hinner]

lemma sw349_Sd_bound_k7q2 {N d : ℕ} [NeZero d] (hcop : Nat.Coprime d N)
    (P : Finset (ℕ × ℕ)) (hPpos : ∀ q ∈ P, 0 < q.1 * q.2)
    (hPle : ∀ q ∈ P, q.1 * q.2 ≤ N) :
    |(∑ q ∈ P, (((Finset.range (N + 1)).filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|
      ≤ (1 / (d.totient : ℝ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d))‖) +
          ∑ q ∈ P, ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℝ)) := by
  set A : ℕ × ℕ → ℕ := fun q =>
    ((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card with hAdef
  set B : ℕ × ℕ → ℕ := fun q =>
    ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card with hBdef
  set Bad : ℕ × ℕ → ℕ := fun q =>
    (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
      (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card with hBaddef
  set S : ℕ × ℕ → DirichletCharacter ℂ d → ℂ := fun q χ =>
    ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
      χ (((q.1 * q.2 * m : ℕ)) : ZMod d) with hSdef
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by
    have : 0 < d.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    exact_mod_cast this
  -- per-q identity summed over P in ℂ
  have hsumC : ((∑ q ∈ P, (A q : ℝ)) : ℂ) -
      ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ) =
      (1 / (d.totient : ℂ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
          ∑ q ∈ P, (Bad q : ℂ)) := by
    have hstep : ∀ q ∈ P,
        ((A q : ℝ) : ℂ) - ((B q : ℝ) : ℂ) / (d.totient : ℂ) =
          (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) := by
      intro q hq
      have := sw349_perq_identity_k7q2 (N := N) (d := d) q (hPpos q hq) hcop
      simpa [hAdef, hBdef, hBaddef, hSdef] using this
    calc ((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)
        = ∑ q ∈ P, (((A q : ℝ) : ℂ) - ((B q : ℝ) : ℂ) / (d.totient : ℂ)) := by
          push_cast
          rw [Finset.sum_sub_distrib, Finset.sum_div]
      _ = ∑ q ∈ P, (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) :=
          Finset.sum_congr rfl hstep
      _ = (1 / (d.totient : ℂ)) *
            ∑ q ∈ P, ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) := by
          rw [Finset.mul_sum]
      _ = (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
              ∑ q ∈ P, (Bad q : ℂ)) := by
          congr 1
          rw [Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_comm
  -- take norms and bound
  have hnorm : ‖((∑ q ∈ P, (A q : ℝ)) : ℂ) -
      ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)‖ ≤
      (1 / (d.totient : ℝ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖) +
          ∑ q ∈ P, (Bad q : ℝ)) := by
    rw [hsumC]
    have h1 : ‖(1 / (d.totient : ℂ)) *
        ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d), ∑ q ∈ P, χ (N⁻¹) * S q χ) -
          ∑ q ∈ P, (Bad q : ℂ))‖ ≤
        (1 / (d.totient : ℝ)) *
          (‖(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
            ∑ q ∈ P, (Bad q : ℂ)‖) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : ‖(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
            ∑ q ∈ P, (Bad q : ℂ)‖ ≤
        ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ +
          ‖∑ q ∈ P, (Bad q : ℂ)‖ := norm_sub_le _ _
    refine htri.trans ?_
    have h2 : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
          ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ := norm_sum_le _ _
    have h3 : ‖∑ q ∈ P, (Bad q : ℂ)‖ ≤ ∑ q ∈ P, (Bad q : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q _
      rw [Complex.norm_natCast]
    linarith
  have hreal : ((∑ q ∈ P, (A q : ℝ)) - (∑ q ∈ P, (B q : ℝ)) / (d.totient : ℝ) : ℝ) =
      ((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ) := by
    push_cast <;> rfl
  have habs : |(∑ q ∈ P, (A q : ℝ)) - (∑ q ∈ P, (B q : ℝ)) / (d.totient : ℝ)| =
      ‖((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)‖ := by
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  refine hnorm.trans ?_
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply add_le_add
  · apply Finset.sum_le_sum
    intro χ _
    simp [hSdef]
  · apply Finset.sum_le_sum
    intro q _
    exact le_rfl

lemma sw349_mul_prime_unique_k7q2 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (hab : a < b) (hcd : c < d)
    (heq : a * b = c * d) : a = c ∧ b = d := by
  have hadvd : a ∣ c * d := by
    rw [← heq]
    exact dvd_mul_right a b
  rcases ha.dvd_mul.mp hadvd with hac | had
  · have h1 : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp hac
    subst h1
    have hpos : a ≠ 0 := ha.pos.ne'
    have h2 : b = d := by
      have := mul_left_cancel₀ (show (a : ℕ) ≠ 0 from hpos) heq
      exact this
    exact ⟨rfl, h2⟩
  · have h1 : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp had
    subst h1
    have h2 : b = c := by
      rw [mul_comm c a] at heq
      exact mul_left_cancel₀ (show (a : ℕ) ≠ 0 from ha.pos.ne') heq
    omega

lemma sw349_char_eq_prim_k7q2 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ (n : ZMod d) =
      if Nat.Coprime n d then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  by_cases hc : Nat.Coprime n d
  · rw [if_pos hc]
    have hd : χ.conductor ∣ d := χ.conductor_dvd_level
    have hcast : DirichletCharacter.changeLevel hd χ.primitiveCharacter = χ :=
      χ.changeLevel_primitiveCharacter
    have hcopInt : IsCoprime (n : ℤ) (d : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact hc
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ.primitiveCharacter) hd
      (a := (n : ℤ)) (m := d) ?_
    · rw [hcast] at h
      -- both sides integer casts; convert to ZMod casts
      simpa using h
    · exact hcopInt
  · rw [if_neg hc]
    have hnu : ¬ IsUnit (n : ZMod d) := fun hu => hc ((ZMod.isUnit_iff_coprime n d).mp hu)
    exact MulChar.map_nonunit χ hnu

lemma sw349_char_zero_of_not_coprime_k7q2 {p : ℕ} [NeZero p]
    (ψ : DirichletCharacter ℂ p) {n : ℕ} (h : ¬ Nat.Coprime n p) :
    ψ (n : ZMod p) = 0 := by
  apply MulChar.map_nonunit ψ
  intro hu
  exact h ((ZMod.isUnit_iff_coprime n p).mp hu)

lemma sw349_char_sum_eq_prim_sum_k7q2 {N d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (q : ℕ × ℕ) :
    (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
      if Nat.Coprime (q.1 * q.2) (d / χ.conductor) then
        χ.primitiveCharacter (((q.1 * q.2 : ℕ)) : ZMod χ.conductor) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m (d / χ.conductor) then
              χ.primitiveCharacter ((m : ℕ) : ZMod χ.conductor) else 0
      else 0 := by
  have hpne : χ.conductor ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero χ.conductor := ⟨hpne⟩
  set p : ℕ := χ.conductor with hpdef
  set e : ℕ := d / p with hedef
  have hdvd : p ∣ d := χ.conductor_dvd_level
  have hde : p * e = d := by
    rw [hedef]; exact Nat.mul_div_cancel' hdvd
  set ψ : DirichletCharacter ℂ p := χ.primitiveCharacter with hψdef
  have hchar : ∀ n : ℕ, χ (n : ZMod d) =
      if Nat.Coprime n d then ψ (n : ZMod p) else 0 := by
    intro n
    have := sw349_char_eq_prim_k7q2 χ n
    simpa [p, ψ] using this
  have hmul : ∀ a b : ℕ, ψ (((a * b : ℕ)) : ZMod p) =
      ψ ((a : ℕ) : ZMod p) * ψ ((b : ℕ) : ZMod p) := by
    intro a b
    rw [← map_mul]
    congr 1
    push_cast <;> ring
  have hcop_de : ∀ n : ℕ, Nat.Coprime n d ↔
      Nat.Coprime n p ∧ Nat.Coprime n e := by
    intro n
    rw [← hde, Nat.coprime_mul_iff_right]
  have hcop_e_mul : ∀ a b : ℕ, Nat.Coprime (a * b) e ↔
      Nat.Coprime a e ∧ Nat.Coprime b e := by
    intro a b
    exact Nat.coprime_mul_iff_left
  set qp : ℕ := q.1 * q.2 with hqpdef
  set T : Finset ℕ := (Finset.range (N / qp + 1)).filter Nat.Prime with hTdef
  have hT_statement : (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime = T := by
    rw [hTdef, hqpdef]
  by_cases hqe : Nat.Coprime qp e
  · rw [if_pos (by simpa [qp] using hqe)]
    have hterm : ∀ m ∈ T,
        χ (((qp * m : ℕ)) : ZMod d) =
          ψ ((qp : ℕ) : ZMod p) *
            (if Nat.Coprime m e then ψ ((m : ℕ) : ZMod p) else 0) := by
      intro m hm
      rw [hchar]
      by_cases hme : Nat.Coprime m e
      · have hcdeq : Nat.Coprime (qp * m) d ↔ Nat.Coprime (qp * m) p := by
          rw [hcop_de]
          constructor
          · intro h; exact h.1
          · intro hp
            exact ⟨hp, by rw [hcop_e_mul]; exact ⟨hqe, hme⟩⟩
        rw [if_congr hcdeq rfl rfl, if_pos hme, hmul]
        by_cases hcp : Nat.Coprime (qp * m) p
        · rw [if_pos hcp]
        · rw [if_neg hcp]
          have hnot : ¬ (Nat.Coprime qp p ∧ Nat.Coprime m p) :=
            fun h => hcp (Nat.coprime_mul_iff_left.mpr h)
          by_cases h1 : Nat.Coprime qp p
          · have h2 : ¬ Nat.Coprime m p := fun h2 => hnot ⟨h1, h2⟩
            rw [sw349_char_zero_of_not_coprime_k7q2 ψ h2, mul_zero]
          · rw [sw349_char_zero_of_not_coprime_k7q2 ψ h1, zero_mul]
      · rw [if_neg hme, mul_zero]
        have hnc : ¬ Nat.Coprime (qp * m) d := by
          intro hc
          have he := ((hcop_de _).mp hc).2
          rw [hcop_e_mul] at he
          exact hme he.2
        rw [if_neg hnc]
    have hsum : (∑ m ∈ T, χ (((qp * m : ℕ)) : ZMod d)) =
        ∑ m ∈ T, ψ ((qp : ℕ) : ZMod p) *
          (if Nat.Coprime m e then ψ ((m : ℕ) : ZMod p) else 0) :=
      Finset.sum_congr rfl hterm
    rw [hsum, ← Finset.mul_sum]
  · rw [if_neg (by simpa [qp] using hqe)]
    apply Finset.sum_eq_zero
    intro m hm
    rw [hchar]
    have hnc : ¬ Nat.Coprime (qp * m) d := by
      intro hc
      have he := ((hcop_de _).mp hc).2
      rw [hcop_e_mul] at he
      exact hqe he.1
    rw [if_neg hnc]

private lemma sw349_sum_Ioc_int_zero_k7q2 {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (N : ℕ) :
    (∑ m ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), f m) =
      ∑ t ∈ Finset.Ioc 0 N, f (t : ℤ) := by
  have h := LeanLab.PNTPort.BV.sum_Ioc_int f 0 N
  simpa using h

/-! ### One bilinear block from the hyperbolic large sieve -/

set_option maxHeartbeats 1000000 in
private lemma sw349_HSL_block_k7q2 :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ {N u Q : ℕ} {A B : ℕ → ℂ},
      (4096 ≤ N) → (1 ≤ u) → (1 ≤ Q) → (((Q : ℕ) : ℝ) ^ 2 ≤ 16 * (N : ℝ)) →
      (∀ r : ℕ, ‖A r‖ ≤ 1) → (∀ m : ℕ, ‖B m‖ ≤ 1) →
      (∀ r : ℕ, A r ≠ 0 → (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ m : ℕ, B m ≠ 0 → 1 ≤ m ∧ m ≤ N) →
      (∃ r : ℕ, u < r ∧ r ≤ u + u ∧ A r ≠ 0) →
      (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
        ((p.1 : ℝ) / (p.1.totient : ℝ)) *
          ‖∑ r ∈ Finset.Ioc u (u + u),
              ∑ m ∈ Finset.Ioc 0 (N / u),
                if r * m ≤ N then
                  A r * B m * p.2 ((r * m : ℕ) : ZMod p.1)
                else 0‖)
        ≤ Cb * (1 + Real.log (N : ℝ)) *
            ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
  obtain ⟨C₀, hC₀, hHSL⟩ := LeanLab.PNTPort.BV.hyperbolic_large_sieve
  refine ⟨1000 * C₀, by positivity, ?_⟩
  intro N u Q A B hN hu1 hQ1 hQ2N hA1 hB1 hAsup hBsup hwit
  have hN2 : 2 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  -- the witness gives the exponent bounds on u
  obtain ⟨rw, hrw1, hrw2, hArw⟩ := hwit
  have hsuprw := hAsup rw hArw
  have hu_low : (N : ℝ) ^ (199 / 500 : ℝ) ≤ 2 * (u : ℝ) := by
    have h1 : (rw : ℝ) ≤ 2 * (u : ℝ) := by
      have h2 : (rw : ℝ) ≤ (u : ℝ) + (u : ℝ) := by exact_mod_cast hrw2
      linarith
    linarith [hsuprw.1]
  have hu_high : (u : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (u : ℝ) < (rw : ℝ) := by exact_mod_cast hrw1
    linarith [hsuprw.2]
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  -- L = N / u
  set L : ℕ := N / u with hL
  have hL1 : 1 ≤ L := by
    have huN : u ≤ N := by
      have h1 : (u : ℝ) ≤ (N : ℝ) := by
        refine le_trans hu_high ?_
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using this
      exact_mod_cast h1
    rw [hL]
    exact (Nat.one_le_div_iff (by omega : 0 < u)).mpr huN
  have hLu : (u : ℕ) * L ≤ N := by
    rw [hL]
    exact Nat.mul_div_le N u
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ub : (L : ℝ) ≤ 2 * (N : ℝ) ^ (301 / 500 : ℝ) := by
    have hfl : (L : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      rw [hL]
      exact le_trans (Nat.cast_div_le) (by norm_num)
    have hu_low' : (N : ℝ) ^ (199 / 500 : ℝ) ≤ 2 * (u : ℝ) := hu_low
    have hdiv : (N : ℝ) / (u : ℝ) ≤ 2 * (N : ℝ) ^ (301 / 500 : ℝ) := by
      have h1 : (u : ℝ) ≥ (N : ℝ) ^ (199 / 500 : ℝ) / 2 := by linarith
      have h2 : (N : ℝ) / (u : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ (199 / 500 : ℝ) / 2) := by
        apply div_le_div_of_nonneg_left hNpos.le (by positivity) h1
      refine h2.trans ?_
      have hsplit : (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (199 / 500 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        have : (301 / 500 : ℝ) + 199 / 500 = 1 := by norm_num
        rw [this, Real.rpow_one]
      rw [div_div_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      have he : 2 * (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (199 / 500 : ℝ) = 2 * (N : ℝ) := by
        rw [mul_assoc, hsplit]
      rw [he]
      linarith
    linarith
  -- w = N^(1/3)/4
  set w : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) / 4 with hw
  have hwpos : 0 < w := by rw [hw]; positivity
  have hwle : (u : ℝ) * w ≤ (N : ℝ) := by
    rw [hw]
    have h1 : (u : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hu_high (Real.rpow_pos_of_pos hNpos _).le
    have h2 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [hNpos]
  have hLw : (L : ℝ) * w ≤ (N : ℝ) := by
    rw [hw]
    have h1 : (L : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hL_ub (Real.rpow_pos_of_pos hNpos _).le
    have h2 : (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
        (N : ℝ) ^ (1403 / 1500 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h3 : (N : ℝ) ^ (1403 / 1500 : ℝ) ≤ (N : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1403 / 1500 : ℝ) ≤ 1)
      simpa using this
    nlinarith [h1, h2, h3, hNpos]
  -- the sqrt estimate from TypeIIAux
  have huL : (u : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLu
  have hsqrt := LeanLab.PNTPort.BV.sqrt_block_le
    (M := (u : ℝ)) (N₂ := (L : ℝ)) (R := (Q : ℝ)) (x := (N : ℝ)) (w := w)
    (Sa := (u : ℝ)) (Sb := (L : ℝ)) (c := 1) (ℓ := 1)
    (by positivity) (by positivity) (by positivity) hwpos (by norm_num) (by norm_num)
    (by positivity) (by positivity)
    (by nlinarith) (by nlinarith) huL hwle hLw
  have hsqrt' : Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ 2 * ((N : ℝ) + 4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    rw [show 4 * (Q : ℝ) * (N : ℝ) / Real.sqrt w =
      4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) by ring] at hsqrt
    simpa using hsqrt
  have hsqrtw : Real.sqrt w = (N : ℝ) ^ (1 / 6 : ℝ) / 2 := by
    have hpos6 : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) / 2 := by positivity
    have hsq : ((N : ℝ) ^ (1 / 6 : ℝ) / 2) ^ 2 = w := by
      rw [hw]
      have e : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        norm_num
      rw [div_pow, e]
      norm_num
    rw [← hsq, Real.sqrt_sq hpos6]
  have hdivw : (N : ℝ) / Real.sqrt w = 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [hsqrtw]
    have h2 : (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne']
      rw [← Real.rpow_add hNpos]
      norm_num
    calc (N : ℝ) / ((N : ℝ) ^ (1 / 6 : ℝ) / 2)
        = 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ)) := by field_simp
      _ = 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by rw [h2]
  have hsqrtfin : Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ 20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    calc _ ≤ 2 * ((N : ℝ) + 4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := hsqrt'
      _ = 2 * ((N : ℝ) + 4 * (Q : ℝ) * (2 * (N : ℝ) ^ (5 / 6 : ℝ)) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by rw [hdivw]
      _ ≤ 20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
          have hq0 : 0 ≤ (Q : ℝ) := by positivity
          have hM0 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
          have hs0 : 0 ≤ Real.sqrt (N : ℝ) := by positivity
          have hQM : 0 ≤ (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := mul_nonneg hq0 hM0
          have hQ2s : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
          nlinarith [hNpos, hQM, hQ2s]
  -- the block sums in the two index sets
  set a : ℤ → ℂ := fun z => if 0 ≤ z then A z.toNat else 0 with ha
  set b : ℤ → ℂ := fun z => if 0 ≤ z then B z.toNat else 0 with hb
  set H : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)),
      ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
        if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then a m * b n * p.2 (((m * n : ℤ) : ZMod p.1)) else 0 with hH
  set T : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ r ∈ Finset.Ioc u (u + u),
      ∑ m ∈ Finset.Ioc 0 (N / u),
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hT
  have hH_eq : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d, T p = H p := by
    intro p
    simp only [hT, hH]
    rw [LeanLab.PNTPort.BV.sum_Ioc_int
      (fun m : ℤ => ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
        if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then
          a m * b n * p.2 (((m * n : ℤ) : ZMod p.1)) else 0) u u]
    apply Finset.sum_congr rfl
    intro r hr
    rw [sw349_sum_Ioc_int_zero_k7q2
      (fun n : ℤ => if ((((r : ℤ) * n : ℤ) : ℝ) ≤ (N : ℝ)) then
        a (r : ℤ) * b n * p.2 ((((r : ℤ) * n : ℤ) : ZMod p.1)) else 0) L]
    have hrL : r ∈ Finset.Ioc u (u + u) := hr
    apply Finset.sum_congr
    · rw [hL]
    · intro m hm
      have hposr : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
      have hposm : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
      have har : a (r : ℤ) = A r := by
        rw [ha]
        simp [hposr]
      have hbm : b (m : ℤ) = B m := by
        rw [hb]
        simp [hposm]
      have hcut : ((((r : ℤ) * (m : ℤ) : ℤ) : ℝ) ≤ (N : ℝ)) ↔ r * m ≤ N := by
        have h1 : ((((r : ℤ) * (m : ℤ) : ℤ) : ℝ)) = ((r * m : ℕ) : ℝ) := by
          push_cast <;> ring
        rw [h1, Nat.cast_le]
      have hchar : p.2 ((((r : ℤ) * (m : ℤ) : ℤ) : ZMod p.1)) =
          p.2 ((r * m : ℕ) : ZMod p.1) := by
        congr 1
        push_cast <;> rfl
      rw [har, hbm, hchar]
      by_cases hc : r * m ≤ N
      · rw [if_pos (hcut.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hcut.mp h)), if_neg hc]
  -- bounds on the two sequences
  have hA_sq : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖ ^ 2) ≤ (u : ℝ) := by
    rw [LeanLab.PNTPort.BV.sum_Ioc_int (fun z : ℤ => ‖a z‖ ^ 2) u u]
    calc (∑ t ∈ Finset.Ioc u (u + u), ‖a (t : ℤ)‖ ^ 2)
        ≤ ∑ _t ∈ Finset.Ioc u (u + u), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have haz : a (t : ℤ) = A t := by
            rw [ha]
            simp [ht0]
          rw [haz]
          have h := hA1 t
          have hn := norm_nonneg (A t)
          nlinarith
      _ = (u : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc u (u + u)).card = u := by
            rw [Nat.card_Ioc]
            omega
          rw [hcard]
          norm_num
  have hA_abs : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) ≤ (u : ℝ) := by
    rw [LeanLab.PNTPort.BV.sum_Ioc_int (fun z : ℤ => ‖a z‖) u u]
    calc (∑ t ∈ Finset.Ioc u (u + u), ‖a (t : ℤ)‖)
        ≤ ∑ _t ∈ Finset.Ioc u (u + u), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have haz : a (t : ℤ) = A t := by rw [ha]; simp [ht0]
          rw [haz]
          exact hA1 t
      _ = (u : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc u (u + u)).card = u := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  have hB_sq : (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖ ^ 2) ≤ (L : ℝ) := by
    rw [sw349_sum_Ioc_int_zero_k7q2 (fun z : ℤ => ‖b z‖ ^ 2) L]
    calc (∑ t ∈ Finset.Ioc 0 L, ‖b (t : ℤ)‖ ^ 2)
        ≤ ∑ _t ∈ Finset.Ioc 0 L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have hbz : b (t : ℤ) = B t := by rw [hb]; simp [ht0]
          rw [hbz]
          have h := hB1 t
          have hn := norm_nonneg (B t)
          nlinarith
      _ = (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc 0 L).card = L := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  have hB_abs : (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) ≤ (L : ℝ) := by
    rw [sw349_sum_Ioc_int_zero_k7q2 (fun z : ℤ => ‖b z‖) L]
    calc (∑ t ∈ Finset.Ioc 0 L, ‖b (t : ℤ)‖)
        ≤ ∑ _t ∈ Finset.Ioc 0 L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have hbz : b (t : ℤ) = B t := by rw [hb]; simp [ht0]
          rw [hbz]
          exact hB1 t
      _ = (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc 0 L).card = L := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  -- the large sieve bound
  have hM1 : (0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast Nat.zero_le u
  have hls := hHSL (N : ℝ) hNr2 Q hQ1 (u : ℤ) 0 u L hM1 le_rfl a b
  have hH_eq_prim : (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
        ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖T p‖) =
      ∑ i ∈ LeanLab.PNTPort.LargeSieve.primIdx Q,
        (((i.1 + 1 : ℕ) : ℝ) / ((i.1 + 1).totient : ℝ)) *
          ‖∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)),
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
              if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then
                a m * b n * i.2 (((m * n : ℤ) : ZMod (i.1 + 1))) else 0‖ := by
    simp_rw [hH_eq]
    rw [← LeanLab.PNTPort.BV.sum_primIdx_eq Q
      (fun p : Σ d : ℕ, DirichletCharacter ℂ d =>
        ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖H p‖)]
  rw [hH_eq_prim]
  -- bound the logarithmic factor
  have hlogfac : (1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)))
      ≤ 10 * (1 + Real.log (N : ℝ)) := by
    have huN : (u : ℝ) ≤ (N : ℝ) := by
      refine le_trans hu_high ?_
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      simpa using this
    have hLN : (L : ℝ) ≤ 2 * (N : ℝ) := by
      refine le_trans hL_ub ?_
      have hle1 : (N : ℝ) ^ (301 / 500 : ℝ) ≤ (N : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (301 / 500 : ℝ) ≤ 1)
        simpa using this
      nlinarith [hNpos]
    have harg0 : (1 : ℝ) + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) ≤ 6 * (N : ℝ) := by
      push_cast
      nlinarith [hNpos, huN, hLN]
    have hargpos : 0 < (1 : ℝ) + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) := by positivity
    have hlogarg : Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))
        ≤ 5 + Real.log (N : ℝ) := by
      have h1 : Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))
          ≤ Real.log (6 * (N : ℝ)) := Real.log_le_log hargpos harg0
      have h2 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
      have hlog6 : Real.log 6 ≤ 5 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
        linarith
      linarith
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    linarith
  -- assemble the bound
  have hstep := hls
  refine hstep.trans ?_
  -- replace the large sieve terms by their numerical upper bounds
  have hA_sq0 : 0 ≤ ∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖ ^ 2 := by positivity
  have hB_sq0 : 0 ≤ ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖ ^ 2 := by positivity
  have hsqrt_le := hsqrtfin
  have h1 : C₀ * (1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
      Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) *
         (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
           (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by
    have hLf0 : 0 ≤ 1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hlogarg0 : 0 ≤ Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
        apply Real.log_nonneg
        push_cast
        have : (0 : ℝ) ≤ (u : ℝ) := by positivity
        nlinarith
      linarith
    have hsq0 : 0 ≤ Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hlogfac hC₀.le
    have hB0 : 0 ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      positivity
    exact mul_le_mul h1 hsqrt_le hsq0 hB0
  have h2 : C₀ * (Q : ℝ) ^ 2 *
      (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
      (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
      ≤ C₀ * (Q : ℝ) ^ 2 := by
    have hAB : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
        (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) ≤ (N : ℝ) := by
      have hm := mul_le_mul hA_abs hB_abs (by positivity) (by positivity)
      have hcast : (u : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLu
      linarith
    have hnum : C₀ * (Q : ℝ) ^ 2 *
        ((∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
         (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖)) ≤
        C₀ * (Q : ℝ) ^ 2 * (N : ℝ) := by
      apply mul_le_mul_of_nonneg_left hAB (by positivity)
    calc C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
        = C₀ * (Q : ℝ) ^ 2 * ((∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
            (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖)) / (N : ℝ) := by ring
      _ ≤ C₀ * (Q : ℝ) ^ 2 * (N : ℝ) / (N : ℝ) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = C₀ * (Q : ℝ) ^ 2 := by field_simp
  have hQ2le : C₀ * (Q : ℝ) ^ 2 ≤
      C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    have hbase_ge : (N : ℝ) ≤ (N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      have hM0 : 0 ≤ (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
      have hSQ0 : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
      linarith
    have h1 : (Q : ℝ) ^ 2 ≤ 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
      exact le_trans hQ2N (mul_le_mul_of_nonneg_left hbase_ge (by norm_num))
    have := mul_le_mul_of_nonneg_left h1 hC₀.le
    simpa [mul_assoc] using this
  have hLf0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg hN1
    linarith
  have hbase0 : 0 ≤ (N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
      (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
  have hlogarg0 : 0 ≤ 1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have harg1 : (1 : ℝ) ≤ 1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) := by
      push_cast
      have hup0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
      have hLp0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
      linarith
    have hlogarg0 : 0 ≤ Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) :=
      Real.log_nonneg harg1
    linarith
  have hbridge : C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2))
      ≤ C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) := by
    have hsA : (0 : ℝ) ≤ (u : ℝ) + 2 * (Q : ℝ) ^ 2 := by positivity
    have hsB : (0 : ℝ) ≤ (L : ℝ) + 2 * (Q : ℝ) ^ 2 := by positivity
    have hprod_le : (((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
          ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2)
      ≤ (((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hA_sq hsA
      · exact mul_le_mul_of_nonneg_left hB_sq hsB
      · exact mul_nonneg hsB hB_sq0
      · exact mul_nonneg hsA hupos.le
    have hsqle := Real.sqrt_le_sqrt hprod_le
    exact mul_le_mul_of_nonneg_left hsqle (mul_nonneg hC₀.le hlogarg0)
  calc C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2)) +
        C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
      ≤ C₀ * (1 + Real.log (N : ℝ) +
          Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
          Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
            (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) +
        C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ) := by
        exact add_le_add hbridge le_rfl
    _ ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) *
          (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) + C₀ * (Q : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ 1000 * C₀ * (1 + Real.log (N : ℝ)) *
          ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
        have hmain : C₀ * (10 * (1 + Real.log (N : ℝ))) *
            (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) =
            200 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
        rw [hmain]
        have hrem : C₀ * (Q : ℝ) ^ 2 ≤
            16 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
          refine hQ2le.trans ?_
          have h1 : 1 ≤ 1 + Real.log (N : ℝ) := by
            have := Real.log_nonneg hN1
            linarith
          have h2 : 0 ≤ C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by positivity
          calc C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))
              = C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * 1 := by ring
            _ ≤ C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * (1 + Real.log (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_left h1 h2
            _ = 16 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
        calc 200 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) + C₀ * (Q : ℝ) ^ 2
            ≤ 200 * C₀ * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) +
                16 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := add_le_add_right hrem _
            _ = 216 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
            _ ≤ 1000 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
                have hpos : 0 ≤ C₀ * (1 + Real.log (N : ℝ)) *
                    ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                      (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by positivity
                calc 216 * C₀ * (1 + Real.log (N : ℝ)) *
                      ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))
                    = 216 * (C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by ring
                  _ ≤ 1000 * (C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) :=
                      mul_le_mul_of_nonneg_right (by norm_num) hpos
                  _ = 1000 * C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring

/-! ### Universal primitive character bound for the pair-product times prime sequence -/

set_option maxHeartbeats 1000000 in
private lemma sw349_bilinear_prim_le_k7q2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N D : ℕ} {U Bexp : ℝ} {A B : ℕ → ℂ},
        (4096 ≤ N) → (1 ≤ D) → ((D : ℝ) ^ 2 ≤ 4 * (N : ℝ)) →
        (1 ≤ U) → (0 < Bexp) →
        ((D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) →
        (∀ r : ℕ, ‖A r‖ ≤ 1) → (∀ m : ℕ, ‖B m‖ ≤ 1) →
        (∀ r : ℕ, A r ≠ 0 → (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧
          (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∀ m : ℕ, B m ≠ 0 → 1 ≤ m ∧ m ≤ N) →
        (∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => U < (p.1 : ℝ)),
            (1 / (p.1.totient : ℝ)) *
              ‖∑ r ∈ Finset.Ioc 1 N,
                  ∑ m ∈ Finset.Ioc 0 N,
                    if r * m ≤ N then
                      A r * B m * p.2 ((r * m : ℕ) : ZMod p.1)
                    else 0‖)
          ≤ C * (Real.log (N : ℝ)) ^ 3 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
  obtain ⟨Cb, hCb, hBlock⟩ := sw349_HSL_block_k7q2
  refine ⟨5000 * Cb, by positivity, ?_⟩
  intro N D U Bexp A B hN hD1 hD2 hU1 hBexp hDle hA1 hB1 hAsup hBsup
  have hN2 : 2 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    -- exp 1 < 2.9 < 4096 ≤ N
    have hN4096 : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := by linarith
  classical
  set S : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    (LeanLab.PNTPort.BV.primSigma D).filter (fun p => U < (p.1 : ℝ)) with hS
  set Full : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ r ∈ Finset.Ioc 1 N,
      ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hFull
  -- dyadic blocks in the pair product
  set Jr : ℕ := Nat.log 2 N + 1 with hJr
  have hNle : N ≤ 2 ^ Jr := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    rw [hJr]
    exact le_of_lt (by simpa [Nat.succ_eq_add_one] using this)
  set Block : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun j p =>
    ∑ r ∈ Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j),
      ∑ m ∈ Finset.Ioc 0 (N / 2 ^ j),
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hBlockdef
  have hFull_split : ∀ p, Full p = ∑ j ∈ Finset.range Jr, Block j p := by
    intro p
    rw [hFull, hBlockdef]
    beta_reduce
    set f : ℕ → ℂ := fun r =>
      ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hf
    have hsub : Finset.Ioc 1 N ⊆ Finset.Ioc 1 (2 ^ Jr) :=
      Finset.Ioc_subset_Ioc le_rfl hNle
    have hzero : ∀ r ∈ Finset.Ioc 1 (2 ^ Jr), r ∉ Finset.Ioc 1 N → f r = 0 := by
      intro r hr hrN
      have hmem := Finset.mem_Ioc.mp hr
      have hrgt : N < r := by
        by_contra h
        exact hrN (Finset.mem_Ioc.mpr ⟨hmem.1, le_of_not_gt h⟩)
      simp only [hf]
      apply Finset.sum_eq_zero
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hm).1
      have hcut : ¬ r * m ≤ N := by nlinarith
      rw [if_neg hcut]
    rw [Finset.sum_subset hsub hzero]
    have hdyad := LeanLab.PNTPort.BV.sum_Ioc_dyadic f 1 Jr
    have hleft : (1 : ℕ) * 2 ^ Jr = 2 ^ Jr := by omega
    rw [hleft] at hdyad
    rw [hdyad]
    simp only [one_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hMj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    apply Finset.sum_congr rfl
    intro r hr
    have hrM : 2 ^ j < r := (Finset.mem_Ioc.mp hr).1
    rw [hf]
    symm
    have hsubm : Finset.Ioc 0 (N / 2 ^ j) ⊆ Finset.Ioc 0 N := by
      apply Finset.Ioc_subset_Ioc le_rfl
      exact Nat.div_le_self N (2 ^ j)
    refine Finset.sum_subset hsubm ?_
    intro m hmBig hmSmall
    have hmN : m ≤ N := (Finset.mem_Ioc.mp hmBig).2
    have hmNot : ¬ m ≤ N / 2 ^ j := by
      intro hle
      exact hmSmall (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hmBig).1, hle⟩)
    have hmgt : N / 2 ^ j < m := Nat.lt_of_not_ge hmNot
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmgt
    have hmge : N / 2 ^ j + 1 ≤ m := hmgt
    have hprod : N < r * m := by
      have hdiv := Nat.div_add_mod N (2 ^ j)
      have hmodlt := Nat.mod_lt N (Nat.pos_of_ne_zero (by positivity : (2 ^ j : ℕ) ≠ 0))
      have h1 : N = 2 ^ j * (N / 2 ^ j) + N % (2 ^ j) := (Nat.div_add_mod N (2 ^ j)).symm
      have h2 : N % (2 ^ j) < 2 ^ j := hmodlt
      calc N = 2 ^ j * (N / 2 ^ j) + N % (2 ^ j) := h1
        _ < 2 ^ j * (N / 2 ^ j) + 2 ^ j := Nat.add_lt_add_left h2 _
        _ = 2 ^ j * (N / 2 ^ j + 1) := by ring
        _ ≤ 2 ^ j * m := Nat.mul_le_mul_left _ hmge
        _ < r * m := Nat.mul_lt_mul_of_pos_right hrM hmpos
    have hcut : ¬ r * m ≤ N := not_le.mpr hprod
    rw [if_neg hcut]
  -- triangle inequality over product blocks
  have hstep1 : (∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Full p‖) ≤
      ∑ j ∈ Finset.range Jr, ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := by
    calc ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Full p‖
        ≤ ∑ p ∈ S, (1 / (p.1.totient : ℝ)) *
            ∑ j ∈ Finset.range Jr, ‖Block j p‖ := by
          apply Finset.sum_le_sum
          intro p hp
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hFull_split p]
          exact norm_sum_le _ _
      _ = ∑ p ∈ S, ∑ j ∈ Finset.range Jr,
            (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range Jr, ∑ p ∈ S,
            (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := Finset.sum_comm
  -- modulus dyadic blocks and the block estimate
  set Jm : ℕ := Nat.log 2 D + 1 with hJm
  set ModBlk : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → Prop := fun k p =>
    U * (2 : ℝ) ^ k < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) with hModBlk
  have hcov : ∀ p ∈ S, ∃ k < Jm, ModBlk k p := by
    intro p hp
    have hps : p ∈ S := hp
    rw [hS, Finset.mem_filter] at hps
    have hpI : p.1 ∈ Finset.Icc 1 D := by
      have hp_sig : p ∈ LeanLab.PNTPort.BV.primSigma D := hps.1
      unfold LeanLab.PNTPort.BV.primSigma at hp_sig
      exact (Finset.mem_sigma.mp hp_sig).1
    have hpD : p.1 ≤ D := (Finset.mem_Icc.mp hpI).2
    obtain ⟨k, hk, h1, h2⟩ :=
      LeanLab.PNTPort.BV.dyadic_exists hU1 hps.2 (by exact_mod_cast hpD)
    exact ⟨k, by rw [hJm]; exact hk, by rw [hModBlk]; exact ⟨h1, h2⟩⟩
  have hJmle : (Jm : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
    have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
      have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      apply Real.log_le_log hDreal
      have hDsq : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1 : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hNpos.le]
          nlinarith [hD2]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]
        nlinarith
      have hsN : 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        have h := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (N : ℝ))
        nlinarith [h, hsq]
      exact le_trans hDsq hsN
    have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast hD1
    have hnd := LeanLab.PNTPort.BV.natLog_two_le hD1 (y := (D : ℝ)) (le_refl _)
    rw [hJm]; push_cast
    linarith
  have hblock_bound : ∀ j ∈ Finset.range Jr,
      ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
        54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
    intro j hj
    set u : ℕ := 2 ^ j with hu
    have hu1 : 1 ≤ u := Nat.one_le_two_pow
    by_cases hwit : ∃ r : ℕ, u < r ∧ r ≤ u + u ∧ A r ≠ 0
    · have hdyad := LeanLab.PNTPort.BV.sum_le_sum_blocks S
        (fun p => (1 / (p.1.totient : ℝ)) * ‖Block j p‖)
        (fun p _ => by positivity) Jm ModBlk hcov
      refine hdyad.trans ?_
      have hperk : ∀ k ∈ Finset.range Jm,
          ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
            Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        intro k hk
        set V : ℝ := U * (2 : ℝ) ^ k with hV
        have hV1 : 1 ≤ V := by
          rw [hV]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hVpos : 0 < V := by linarith
        by_cases hne : (S.filter (ModBlk k)).Nonempty
        · obtain ⟨p0, hp0⟩ := hne
          have hp0' := Finset.mem_filter.mp hp0
          have hp0B := hp0'.2
          have hp0S := hp0'.1
          rw [hS, Finset.mem_filter] at hp0S
          have hp0I : p0.1 ∈ Finset.Icc 1 D := by
            have hp_sig : p0 ∈ LeanLab.PNTPort.BV.primSigma D := hp0S.1
            unfold LeanLab.PNTPort.BV.primSigma at hp_sig
            exact (Finset.mem_sigma.mp hp_sig).1
          have hVD : V ≤ (D : ℝ) := by
            rw [hV]; exact le_trans hp0B.1.le
              (by exact_mod_cast (Finset.mem_Icc.mp hp0I).2)
          set Q : ℕ := max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ with hQ
          have hQ1 : 1 ≤ Q := le_max_left _ _
          have hQfloor : ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ ≤ Q := le_max_right _ _
          have hQle : (Q : ℝ) ≤ 1 + 2 * V := by
            have hfl : (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) :=
              Nat.floor_le (by positivity)
            have h2V : U * (2 : ℝ) ^ (k + 1) = 2 * V := by
              rw [hV, pow_succ]; ring
            have hQle' : (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := by
              exact_mod_cast (show Q ≤ max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ from le_rfl)
            calc (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := hQle'
              _ ≤ 1 + U * (2 : ℝ) ^ (k + 1) := by
                  apply max_le
                  · linarith
                  · have : (0 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) := by positivity
                    linarith
              _ = 1 + 2 * V := by rw [h2V]
          have hQ3 : (Q : ℝ) ≤ 3 * V := by nlinarith
          have hQ2V : (Q : ℝ) ≤ 2 * V := by
            have hfl : (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) ≤ 2 * V := by
              have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1))
              have h2V : U * (2 : ℝ) ^ (k + 1) = 2 * V := by rw [hV, pow_succ]; ring
              linarith
            have hQle' : (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := by
              exact_mod_cast (show Q ≤ max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ from le_rfl)
            calc (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := hQle'
              _ ≤ 2 * V := max_le (by linarith) hfl
          have hQ2N : ((Q : ℕ) : ℝ) ^ 2 ≤ 16 * (N : ℝ) := by
            have h1 : (Q : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
              apply pow_le_pow_left₀ (by positivity) (le_trans hQ2V (by nlinarith))
            nlinarith [h1, hD2]
          have hbound := hBlock (N := N) (u := u) (Q := Q) (A := A) (B := B)
            hN hu1 hQ1 hQ2N hA1 hB1 hAsup hBsup hwit
          have hsum_le : ∑ p ∈ S.filter (ModBlk k),
                (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
              (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖ := by
            have hterm : ∀ p ∈ S.filter (ModBlk k),
                (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
                  (1 / V) * (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
              intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hpV : V < (p.1 : ℝ) := hp'.2.1
              have hp1 : 1 ≤ p.1 := by
                have hps2 : p ∈ S := hp'.1
                rw [hS, Finset.mem_filter] at hps2
                have hp_sig : p ∈ LeanLab.PNTPort.BV.primSigma D := hps2.1
                unfold LeanLab.PNTPort.BV.primSigma at hp_sig
                exact (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp_sig).1).1
              have hφ : (0 : ℝ) < (p.1.totient : ℝ) := by
                exact_mod_cast Nat.totient_pos.2 (by omega)
              have h1 : (1 : ℝ) / (p.1.totient : ℝ) =
                  ((p.1 : ℝ) / (p.1.totient : ℝ)) * (1 / (p.1 : ℝ)) := by
                field_simp
              have h2 : (1 / (p.1 : ℝ)) ≤ 1 / V :=
                one_div_le_one_div_of_le hVpos hpV.le
              have hc0 : (0 : ℝ) ≤ (p.1 : ℝ) / (p.1.totient : ℝ) := by positivity
              have hn0 : 0 ≤ ‖Block j p‖ := norm_nonneg _
              have hmul := mul_le_mul_of_nonneg_left h2 hc0
              have hmul2 := mul_le_mul_of_nonneg_right hmul hn0
              rw [h1]
              linarith
            calc ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖
                ≤ ∑ p ∈ S.filter (ModBlk k),
                    (1 / V) * (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) :=
                  Finset.sum_le_sum hterm
              _ = (1 / V) * ∑ p ∈ S.filter (ModBlk k),
                    (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
                  rw [Finset.mul_sum]
              _ ≤ (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                    (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
                  intro p hp
                  have hp' := Finset.mem_filter.mp hp
                  have hpsigma : p ∈ LeanLab.PNTPort.BV.primSigma D :=
                    (Finset.mem_filter.mp hp'.1).1
                  have hpQ : p.1 ≤ Q := by
                    have hle : (p.1 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) := hp'.2.2
                    have hleN : p.1 ≤ ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ := Nat.le_floor hle
                    exact le_trans hleN hQfloor
                  unfold LeanLab.PNTPort.BV.primSigma at hpsigma ⊢
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨
                    (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpsigma).1).1, hpQ⟩,
                    (Finset.mem_sigma.mp hpsigma).2⟩
          refine hsum_le.trans ?_
          have h1 : (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
              (1 / V) * (Cb * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hbound (by positivity)
          refine h1.trans ?_
          have hQsqrt : (Q : ℝ) * Real.sqrt (N : ℝ) ≤
              (3 * (D : ℝ)) * Real.sqrt (N : ℝ) := by
            exact mul_le_mul_of_nonneg_right (le_trans hQ3 (by nlinarith)) (Real.sqrt_nonneg _)
          have hDsqrt : (D : ℝ) * Real.sqrt (N : ℝ) ≤
              2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by
            have h := mul_le_mul_of_nonneg_right hDle (Real.sqrt_nonneg (N : ℝ))
            have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNpos.le
            calc (D : ℝ) * Real.sqrt (N : ℝ)
                ≤ (2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) * Real.sqrt (N : ℝ) := h
              _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) /
                    (Real.log (N : ℝ)) ^ Bexp := by ring
              _ = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by rw [hsq]
          have hVsqrt : (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V ≤
              18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
            have hQ2V : (Q : ℝ) ^ 2 / V ≤ 9 * (D : ℝ) := by
              have h1 : (Q : ℝ) ^ 2 / V = ((Q : ℝ) / V) * (Q : ℝ) := by
                field_simp
              rw [h1]
              have h2 : (Q : ℝ) / V ≤ 3 := by
                rw [div_le_iff₀ hVpos]; nlinarith
              have h3 : (Q : ℝ) ≤ 3 * (D : ℝ) := by
                refine le_trans hQ3 ?_
                nlinarith
              calc ((Q : ℝ) / V) * (Q : ℝ) ≤ 3 * (3 * (D : ℝ)) := by
                    apply mul_le_mul h2 h3 (by positivity) (by norm_num)
                _ = 9 * (D : ℝ) := by ring
            have h2 : (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V =
                ((Q : ℝ) ^ 2 / V) * Real.sqrt (N : ℝ) := by ring
            rw [h2]
            calc ((Q : ℝ) ^ 2 / V) * Real.sqrt (N : ℝ)
                ≤ (9 * (D : ℝ)) * Real.sqrt (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hQ2V (Real.sqrt_nonneg _)
              _ = 9 * ((D : ℝ) * Real.sqrt (N : ℝ)) := by ring
              _ ≤ 9 * (2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) :=
                  mul_le_mul_of_nonneg_left hDsqrt (by norm_num)
              _ = 18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
          have hUV : U ≤ V := by
            rw [hV]
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            calc U = U * 1 := by ring
              _ ≤ U * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow (by linarith)
          have hNV : (N : ℝ) / V ≤ (N : ℝ) / U := by
            apply div_le_div_of_nonneg_left hNpos.le (by linarith : (0 : ℝ) < U) hUV
          have hM0 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
          have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          have hpowpos : 0 < (Real.log (N : ℝ)) ^ Bexp :=
            Real.rpow_pos_of_pos (by linarith) Bexp
          -- expand the bracket divided by V
          have hexp : ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) / V =
              (N : ℝ) / V + ((Q : ℝ) / V) * (N : ℝ) ^ (5 / 6 : ℝ) +
                ((Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V) := by
            field_simp
          calc 1 / V * (Cb * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)))
              = Cb * (1 + Real.log (N : ℝ)) *
                  (((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) / V) := by ring
            _ ≤ Cb * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                    18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [hexp]
                have hq := mul_le_mul_of_nonneg_right (show (Q : ℝ) / V ≤ 3 by
                  rw [div_le_iff₀ hVpos]; nlinarith) hM0
                linarith
        · have hempty : S.filter (ModBlk k) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty, Finset.sum_empty]
          positivity
      have hbr : (N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
            18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) ≤
          18 * ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
        have h10 : 0 ≤ (N : ℝ) / U := by positivity
        have h20 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
        have h30 : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by positivity
        nlinarith
      calc ∑ k ∈ Finset.range Jm,
            ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖
          ≤ ∑ k ∈ Finset.range Jm, Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) :=
              Finset.sum_le_sum hperk
        _ = (Jm : ℝ) * (Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * (1 + Real.log (N : ℝ))) * (Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp))) := by
              apply mul_le_mul_of_nonneg_right hJmle (by positivity)
        _ = 3 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by ring
        _ ≤ 3 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              (18 * ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
              apply mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = 54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
    · -- no witness: Block j is zero
      have hzero : ∀ p, Block j p = 0 := by
        intro p
        rw [hBlockdef]
        apply Finset.sum_eq_zero
        intro r hr
        apply Finset.sum_eq_zero
        intro m _
        have hrA : A r = 0 := by
          by_contra hne
          have hrM : u < r := (Finset.mem_Ioc.mp hr).1
          have hrle : r ≤ u + u := (Finset.mem_Ioc.mp hr).2
          exact hwit ⟨r, hrM, hrle, hne⟩
        simp [hrA]
      have hz : ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [hzero p, norm_zero, mul_zero]
      rw [hz]
      positivity
  -- sum the product blocks
  refine hstep1.trans ?_
  calc ∑ j ∈ Finset.range Jr, ∑ p ∈ S,
        (1 / (p.1.totient : ℝ)) * ‖Block j p‖
      ≤ ∑ j ∈ Finset.range Jr, 54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) :=
        Finset.sum_le_sum hblock_bound
    _ = (Jr : ℝ) * (54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * (1 + Real.log (N : ℝ))) * (54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        have hJrle : (Jr : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
          have hnd := LeanLab.PNTPort.BV.natLog_two_le (show 1 ≤ N by omega)
            (y := (N : ℝ)) le_rfl
          rw [hJr]; push_cast
          linarith
        apply mul_le_mul_of_nonneg_right hJrle (by positivity)
    _ = 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
    _ ≤ 5000 * Cb * (Real.log (N : ℝ)) ^ 3 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
        have hbase0 : 0 ≤ (N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by positivity
        have hcube : (1 + Real.log (N : ℝ)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
          have h2 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
          have hpos : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          calc (1 + Real.log (N : ℝ)) ^ 3 ≤ (2 * Real.log (N : ℝ)) ^ 3 :=
                pow_le_pow_left₀ hpos h2 3
            _ = 8 * (Real.log (N : ℝ)) ^ 3 := by ring
        have h1 : 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 ≤
            162 * Cb * (8 * (Real.log (N : ℝ)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hcube (by positivity)
        calc 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)
            ≤ 162 * Cb * (8 * (Real.log (N : ℝ)) ^ 3) *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
              exact mul_le_mul_of_nonneg_right h1 hbase0
          _ = 1296 * Cb * (Real.log (N : ℝ)) ^ 3 *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
          _ ≤ 5000 * Cb * (Real.log (N : ℝ)) ^ 3 *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
              apply mul_le_mul_of_nonneg_right ?_ hbase0
              have hl3 : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
              nlinarith

/-! ### Principal-character bad terms -/

private lemma sw349_two_le_rpow_kappa2_k7q2 {N : ℕ} (hN : 4096 ≤ N) :
    (2 : ℝ) ≤ (N : ℝ) ^ kappa2 := by
  have hNr : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase : ((4096 : ℝ)) ^ kappa2 = (2 : ℝ) ^ ((12 : ℝ) * kappa2) := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
  have h1 : (4096 : ℝ) ^ kappa2 ≤ (N : ℝ) ^ kappa2 :=
    Real.rpow_le_rpow (by norm_num) hNr (by norm_num [kappa2])
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((12 : ℝ) * kappa2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    norm_num [kappa2]
  have h3 : (2 : ℝ) ^ ((12 : ℝ) * kappa2) = (4096 : ℝ) ^ kappa2 := hbase.symm
  rw [Real.rpow_one] at h2
  linarith

private lemma sw349_harmonic_le_k7q2 (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simpa using h

private lemma sw349_prime_recip_shift_le_k7q2 (N : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / ((m : ℝ) - 1)) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  set S := (Finset.range (N + 1)).filter Nat.Prime with hS
  have h1 : (∑ m ∈ S, (1 : ℝ) / ((m : ℝ) - 1)) ≤
      ∑ m ∈ S, 2 * ((1 : ℝ) / (m : ℝ)) := by
    apply Finset.sum_le_sum
    intro m hm
    have hmP := (Finset.mem_filter.mp hm).2
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 1)]
    have heq : 2 * ((1 : ℝ) / (m : ℝ)) * ((m : ℝ) - 1) = 2 - 2 / (m : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := hm0.ne'
      field_simp
    rw [heq]
    have h2 : 2 / (m : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hm0]
      linarith
    linarith
  calc (∑ m ∈ S, (1 : ℝ) / ((m : ℝ) - 1))
      ≤ ∑ m ∈ S, 2 * ((1 : ℝ) / (m : ℝ)) := h1
    _ = 2 * ∑ m ∈ S, (1 : ℝ) / (m : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 + Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sw349_prime_recip_le_k7q2 N

private lemma sw349_pair_recip_bounds_k7q2 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (∑ q ∈ switchedPairs N i, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) ≤
        4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) ∧
    (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) ≤
        4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hX2 : (2 : ℝ) ≤ (N : ℝ) ^ kappa2 := sw349_two_le_rpow_kappa2_k7q2 hN
  set a : ℕ := ⌈(N : ℝ) ^ kappa2⌉₊ with ha
  have hceil : (N : ℝ) ^ kappa2 ≤ (a : ℝ) := Nat.le_ceil _
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hX2 hceil
    exact_mod_cast this
  have har2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
  have hXpos : (0 : ℝ) < (N : ℝ) ^ kappa2 := by linarith
  have htail : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) ≤
      2 / (N : ℝ) ^ kappa2 := by
    have h := LeanLab.ChenExplicit.sum_inv_sq_le a (N + 1) ha2
    have hden : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hge : (N : ℝ) ^ kappa2 / 2 ≤ (a : ℝ) - 1 := by linarith
    have h1 : 1 / ((a : ℝ) - 1) ≤ 2 / (N : ℝ) ^ kappa2 := by
      rw [div_le_div_iff₀ hden hXpos]
      nlinarith
    exact le_trans h h1
  have hharm : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) ≤
      1 + Real.log (N : ℝ) := by
    have hsub : Finset.Ico a (N + 1) ⊆ Finset.Icc 1 N := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
      omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)) (sw349_harmonic_le_k7q2 N)
  have hsubset : switchedPairs N i ⊆
      Finset.Ico a (N + 1) ×ˢ Finset.Ico a (N + 1) := by
    intro q hq
    obtain ⟨-, -, -, -, hlt, hsqrt, hκ, -, -, -, -, hprodN⟩ :=
      sw349_pair_props_k7q2 hN2 hi hq
    have hq1a : a ≤ q.1 := Nat.ceil_le.mpr hκ
    have hq2a : a ≤ q.2 := le_trans hq1a hlt.le
    have hq1N : q.1 ≤ N := by
      have h1 : q.1 * q.2 ≤ N := hprodN
      have hq2 : 1 ≤ q.2 := (sw349_pair_props_k7q2 hN2 hi hq).2.1.one_lt.le
      calc q.1 = q.1 * 1 := (Nat.mul_one q.1).symm
        _ ≤ q.1 * q.2 := Nat.mul_le_mul_left q.1 hq2
        _ ≤ N := h1
    have hq2N : q.2 ≤ N := by
      have hq1p : (0 : ℝ) < (q.1 : ℝ) := by
        exact_mod_cast (sw349_pair_props_k7q2 hN2 hi hq).1.pos
      have hle : Real.sqrt ((N : ℝ) / (q.1 : ℝ)) ≤ (N : ℝ) := by
        have hq1ge1 : (1 : ℝ) ≤ (q.1 : ℝ) := by
          exact_mod_cast (sw349_pair_props_k7q2 hN2 hi hq).1.one_lt.le
        have hdiv : (N : ℝ) / (q.1 : ℝ) ≤ (N : ℝ) := by
          rw [div_le_iff₀ hq1p]
          calc (N : ℝ) = (N : ℝ) * 1 := by ring
            _ ≤ (N : ℝ) * (q.1 : ℝ) := mul_le_mul_of_nonneg_left hq1ge1 hNpos.le
        have hsN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_iff]
          constructor
          · exact hNpos.le
          · calc (N : ℝ) = (N : ℝ) * 1 := by ring
              _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 hNpos.le
              _ = (N : ℝ) ^ 2 := by ring
        exact le_trans (Real.sqrt_le_sqrt hdiv) hsN
      have : (q.2 : ℝ) < (N : ℝ) := lt_of_lt_of_le hsqrt hle
      exact_mod_cast this.le
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hq1a, by omega⟩, Finset.mem_Ico.mpr ⟨hq2a, by omega⟩⟩
  have hprod1 : (∑ q ∈ switchedPairs N i, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) ≤
      (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have : 1 ≤ x := by
        have := (Finset.mem_Ico.mp hx).1
        omega
      positivity
    have hy0 : (y : ℝ) ≠ 0 := by
      have : 1 ≤ y := by
        have := (Finset.mem_Ico.mp hy).1
        omega
      positivity
    have heq : (1 : ℝ) / ((x : ℝ) ^ 2 * (y : ℝ)) =
        (1 : ℝ) / ((x : ℝ) * (x : ℝ)) * (1 / (y : ℝ)) := by
      rw [pow_two]
      field_simp
    exact le_of_eq heq
  have hprod2 : (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) ≤
      (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((y : ℝ) * (y : ℝ))) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have : 1 ≤ x := by
        have := (Finset.mem_Ico.mp hx).1
        omega
      positivity
    have hy0 : (y : ℝ) ≠ 0 := by
      have : 1 ≤ y := by
        have := (Finset.mem_Ico.mp hy).1
        omega
      positivity
    have heq : (1 : ℝ) / ((x : ℝ) * (y : ℝ) ^ 2) =
        (1 : ℝ) / (x : ℝ) * (1 / ((y : ℝ) * (y : ℝ))) := by
      rw [pow_two]
      field_simp
    exact le_of_eq heq
  constructor
  · refine hprod1.trans ?_
    calc (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
          (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ))
        ≤ (2 / (N : ℝ) ^ kappa2) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul htail hharm (by positivity) (by positivity)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by
          rw [div_mul_eq_mul_div]
          have hpos : 0 < (N : ℝ) ^ kappa2 := hXpos
          gcongr <;> norm_num
  · refine hprod2.trans ?_
    calc (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) *
          (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((y : ℝ) * (y : ℝ)))
        ≤ (1 + Real.log (N : ℝ)) * (2 / (N : ℝ) ^ kappa2) :=
          mul_le_mul hharm htail (by positivity) (by positivity)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by
          rw [mul_comm, div_mul_eq_mul_div]
          have hpos : 0 < (N : ℝ) ^ kappa2 := hXpos
          gcongr <;> norm_num

set_option maxHeartbeats 1000000 in
private lemma sw349_principal_bad_le_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {i : Fin 12},
      4096 ≤ N → D ≤ N → i ∈ ({6, 7, 9} : Finset (Fin 12)) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ switchedPairs N i,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 := by
  classical
  obtain ⟨C0, hC0, htot⟩ := sw349_totient_restricted_k7q2
  refine ⟨100 * C0, by linarith [hC0], ?_⟩
  intro N D i hN hDN hi
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h
      rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hN1
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hDN)
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  set P := switchedPairs N i with hP
  -- drop the coprimality filter on d
  have hdrop : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd; exact (Finset.mem_filter.mp hd).1
    · intro d _ _
      exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun q _ => Nat.cast_nonneg _))
  refine hdrop.trans ?_
  -- swap the d and q sums
  have hswap : (∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      = ∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hq_bound : ∀ q ∈ P,
      (∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C0 * (1 + Real.log (D : ℝ)) *
          ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
              (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
            ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              (1 : ℝ) / ((m : ℝ) - 1)) := by
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, hlt, -, hκ1, -, -, -, -, -⟩ :=
      sw349_pair_props_k7q2 hN2 hi hq
    set T : Finset ℕ := (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime with hT
    set Bad : ℕ → ℝ := fun d =>
      (((T.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) with hBad
    have hBadq : ∀ d : ℕ, Bad d ≤
        (T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
          (if q.2 ∣ d then (1 : ℝ) else 0)) +
        ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by
      intro d
      by_cases h1 : q.1 ∣ d
      · have hcard : Bad d ≤ (T.card : ℝ) := by
          simp only [hBad]
          exact_mod_cast Finset.card_filter_le (T) (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)
        have hif : (1 : ℝ) ≤ (if q.1 ∣ d then (1 : ℝ) else 0) +
            (if q.2 ∣ d then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hT0 : 0 ≤ (T.card : ℝ) := by positivity
        have hS0 : 0 ≤ ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by positivity
        nlinarith
      · by_cases h2 : q.2 ∣ d
        · have hcard : Bad d ≤ (T.card : ℝ) := by
            simp only [hBad]
            exact_mod_cast Finset.card_filter_le (T) (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)
          have hif : (1 : ℝ) ≤ (if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have hT0 : 0 ≤ (T.card : ℝ) := by positivity
          have hS0 : 0 ≤ ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by positivity
          nlinarith
        · have hsub : T.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) ⊆
              T.filter (fun m => m ∣ d) := by
            intro m hm
            rw [Finset.mem_filter] at hm ⊢
            obtain ⟨hmT, hnc⟩ := hm
            have hmP : m.Prime := (Finset.mem_filter.mp hmT).2
            have hcop12 : Nat.Coprime (q.1 * q.2) d := by
              rw [Nat.coprime_mul_iff_left]
              exact ⟨(hq1P.coprime_iff_not_dvd).mpr h1,
                (hq2P.coprime_iff_not_dvd).mpr h2⟩
            have hnc' : ¬ Nat.Coprime ((q.1 * q.2) * m) d := by
              rwa [show (q.1 * q.2) * m = q.1 * q.2 * m by ring]
            rw [Nat.coprime_mul_iff_left] at hnc'
            have hnm : ¬ Nat.Coprime m d := fun h => hnc' ⟨hcop12, h⟩
            have hmd : m ∣ d := by
              by_contra hmd
              exact hnm ((hmP.coprime_iff_not_dvd).mpr hmd)
            exact ⟨hmT, hmd⟩
          have hcard : Bad d ≤ ((T.filter (fun m => m ∣ d)).card : ℝ) := by
            simp only [hBad]
            exact_mod_cast Finset.card_le_card hsub
          have hsum : (((T.filter (fun m => m ∣ d)).card : ℕ) : ℝ) =
              ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by
            simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero]
          have hz1 : (if q.1 ∣ d then (1 : ℝ) else 0) = 0 := by simp [h1]
          have hz2 : (if q.2 ∣ d then (1 : ℝ) else 0) = 0 := by simp [h2]
          rw [hz1, hz2]
          linarith
    set Sr : ℕ → ℝ := fun r => ∑ d ∈ Finset.Icc 1 D,
      (1 / (d.totient : ℝ)) * (if r ∣ d then (1 : ℝ) else 0) with hSrdef
    have hSr : ∀ r : ℕ, 1 ≤ r →
        Sr r ≤ C0 * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by
      intro r hr
      have h1 : Sr r = ∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d),
          (1 / (d.totient : ℝ)) := by
        rw [hSrdef, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h : r ∣ d <;> simp [h]
      rw [h1]
      exact htot D r hr
    have hlast : (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) = ∑ m ∈ T, Sr m := by
      simp only [hSrdef]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hfirst : ∀ r : ℕ,
        (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ((T.card : ℝ) * (if r ∣ d then (1 : ℝ) else 0))) =
          (T.card : ℝ) * Sr r := by
      intro r
      rw [hSrdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    have hlin : (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0)) +
            ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0))) =
        (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := by
      calc (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
            ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
                (if q.2 ∣ d then (1 : ℝ) else 0)) +
              ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)))
          = (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ((T.card : ℝ) * (if q.1 ∣ d then (1 : ℝ) else 0))) +
              (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ((T.card : ℝ) * (if q.2 ∣ d then (1 : ℝ) else 0))) +
              (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro d _
              ring
        _ = (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := by
              rw [hfirst q.1, hfirst q.2, hlast]
    have htotq1 : (q.1.totient : ℝ) = (q.1 : ℝ) - 1 := by
      rw [Nat.totient_prime hq1P, Nat.cast_sub hq1P.one_lt.le]
      norm_num
    have htotq2 : (q.2.totient : ℝ) = (q.2 : ℝ) - 1 := by
      rw [Nat.totient_prime hq2P, Nat.cast_sub hq2P.one_lt.le]
      norm_num
    calc (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) * Bad d)
        ≤ ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
            ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0)) +
            ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) := by
            apply Finset.sum_le_sum
            intro d _
            exact mul_le_mul_of_nonneg_left (hBadq d)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := hlin
      _ ≤ (T.card : ℝ) * (C0 * (1 + Real.log (D : ℝ)) / (q.1.totient : ℝ)) +
            (T.card : ℝ) * (C0 * (1 + Real.log (D : ℝ)) / (q.2.totient : ℝ)) +
            ∑ m ∈ T, C0 * (1 + Real.log (D : ℝ)) / (m.totient : ℝ) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (hSr q.1 (by have := hq1P.two_le; omega)) (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left
                (hSr q.2 (by have := hq2P.two_le; omega)) (Nat.cast_nonneg _)
          · apply Finset.sum_le_sum
            intro m hm
            have hmP : m.Prime := (Finset.mem_filter.mp hm).2
            exact hSr m (by exact_mod_cast hmP.one_lt.le)
      _ = C0 * (1 + Real.log (D : ℝ)) *
            ((T.card : ℝ) * (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
              ∑ m ∈ T, (1 : ℝ) / ((m : ℝ) - 1)) := by
          rw [htotq1, htotq2]
          have hsumtot : (∑ m ∈ T, C0 * (1 + Real.log (D : ℝ)) / (m.totient : ℝ)) =
              C0 * (1 + Real.log (D : ℝ)) * ∑ m ∈ T, (1 : ℝ) / ((m : ℝ) - 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            have hmP : m.Prime := (Finset.mem_filter.mp hm).2
            have hmt : (m.totient : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.totient_prime hmP, Nat.cast_sub hmP.one_lt.le]
              norm_num
            rw [hmt, one_div, div_eq_mul_inv]
          rw [hsumtot]
          ring
  -- sum over q
  have hq_sum : (∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C0 * (1 + Real.log (D : ℝ)) *
          ((∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
              (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
            ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              (1 : ℝ) / ((m : ℝ) - 1)) := by
    calc (∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
          (1 / (d.totient : ℝ)) *
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
        ≤ ∑ q ∈ P, C0 * (1 + Real.log (D : ℝ)) *
            ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
                (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                (1 : ℝ) / ((m : ℝ) - 1)) := Finset.sum_le_sum hq_bound
      _ = C0 * (1 + Real.log (D : ℝ)) *
            ((∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
                (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
              ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                (1 : ℝ) / ((m : ℝ) - 1)) := by
          rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  refine hq_sum.trans ?_
  -- bound the two sums over q
  have hcardTq : ∀ q ∈ P,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) ≤
        2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    intro q hq
    have hXb := sw349_pair_X_bounds_k7q2 hN hi hq
    dsimp only at hXb
    have hXreal : (1 : ℝ) ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
      have hge1 : 1 ≤ N / (q.1 * q.2) := hXb.2.2.2
      have h1 : (1 : ℝ) ≤ ((N / (q.1 * q.2) : ℕ) : ℝ) := by exact_mod_cast hge1
      have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := q.1 * q.2)
      rw [Nat.cast_mul] at hdiv
      exact le_trans h1 hdiv
    have hcardnat : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card ≤
        N / (q.1 * q.2) + 1 := by
      simpa using Finset.card_filter_le (Finset.range (N / (q.1 * q.2) + 1)) Nat.Prime
    have hcard : (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) ≤
        ((N / (q.1 * q.2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardnat
    have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := q.1 * q.2)
    have hpos_r : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := by
      have hq1 := (sw349_pair_props_k7q2 hN2 hi hq).1
      have hq2 := (sw349_pair_props_k7q2 hN2 hi hq).2.1
      exact_mod_cast (Nat.mul_pos (by have := hq1.two_le; omega)
        (by have := hq2.two_le; omega))
    push_cast at hdiv ⊢
    have h2 : ((N / (q.1 * q.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
      simpa using hdiv
    have h3 : (2 : ℝ) * ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) =
        2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by ring
    calc ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℕ) : ℝ)
        ≤ ((N / (q.1 * q.2) + 1 : ℕ) : ℝ) := hcard
      _ = ((N / (q.1 * q.2) : ℕ) : ℝ) + 1 := by push_cast <;> ring
      _ ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + 1 := by linarith
      _ ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
          linarith
      _ = 2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by ring
  have hS1 : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)))
      ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hterm : ∀ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) ≤
        4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
          4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) := by
      intro q hq
      have hcard := hcardTq q hq
      have hq1 := (sw349_pair_props_k7q2 hN2 hi hq).1
      have hq2 := (sw349_pair_props_k7q2 hN2 hi hq).2.1
      have hq1r : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1.two_le
      have hq2r : (2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2.two_le
      have h1 : 1 / ((q.1 : ℝ) - 1) ≤ 2 / (q.1 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h2 : 1 / ((q.2 : ℝ) - 1) ≤ 2 / (q.2 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hsumle : 1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1) ≤
          2 / (q.1 : ℝ) + 2 / (q.2 : ℝ) := by linarith
      have hc0 : 0 ≤ 1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1) := by
        have h1 : 0 ≤ 1 / ((q.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have h2 : 0 ≤ 1 / ((q.2 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      have hb0 : 0 ≤ 2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by positivity
      have hmul := mul_le_mul hcard hsumle hc0 hb0
      have hring : (2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
          (2 / (q.1 : ℝ) + 2 / (q.2 : ℝ)) =
          4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
            4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) := by
        have hq1n : (q.1 : ℝ) ≠ 0 := by linarith
        have hq2n : (q.2 : ℝ) ≠ 0 := by linarith
        field_simp <;> ring
      exact le_trans hmul (le_of_eq hring)
    calc (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
            (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)))
        ≤ ∑ q ∈ P, (4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
            4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) :=
          Finset.sum_le_sum hterm
      _ = 4 * (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) +
            4 * (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro q _
            rw [one_div, div_eq_mul_inv]
          · apply Finset.sum_congr rfl
            intro q _
            rw [one_div, div_eq_mul_inv]
      _ ≤ 4 * (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) +
            4 * (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) := by
          have hp := sw349_pair_recip_bounds_k7q2 hN hi
          have hN0 : 0 ≤ 4 * (N : ℝ) := by positivity
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp.1 hN0
          · exact mul_le_mul_of_nonneg_left hp.2 hN0
      _ = 32 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by ring
      _ ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
          have hpowle : (N : ℝ) / (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
            have h1 : (N : ℝ) / (N : ℝ) ^ kappa2 = (N : ℝ) ^ (1 - kappa2 : ℝ) := by
              have hone : (N : ℝ) ^ (1 - kappa2 : ℝ) =
                  (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-kappa2) := by
                rw [← Real.rpow_add hNpos]
                congr 1
              rw [hone, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
            rw [h1]
            apply Real.rpow_le_rpow_of_exponent_le hN1
            norm_num [kappa2]
          have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          calc 32 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2
              = 32 * ((N : ℝ) / (N : ℝ) ^ kappa2) * (1 + Real.log (N : ℝ)) := by ring
            _ ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply mul_le_mul_of_nonneg_left hpowle (by norm_num)
  have hS2 : (∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        (1 : ℝ) / ((m : ℝ) - 1))
      ≤ 8 * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hinner : ∀ q ∈ P,
        (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1)) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      intro q hq
      have hsub : (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime ⊆
          (Finset.range (N + 1)).filter Nat.Prime := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        obtain ⟨hmR, hmP⟩ := hm
        have hle : m ≤ N := by
          have h1 : m ≤ N / (q.1 * q.2) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmR)
          have h2 : N / (q.1 * q.2) ≤ N := Nat.div_le_self _ _
          omega
        exact ⟨Finset.mem_range.mpr (by omega), hmP⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
        (sw349_prime_recip_shift_le_k7q2 N)
      intro m hm _
      have hmP : m.Prime := (Finset.mem_filter.mp hm).2
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
      exact div_nonneg zero_le_one (by linarith)
    calc (∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
        ≤ ∑ q ∈ P, 2 * (1 + Real.log (N : ℝ)) := Finset.sum_le_sum hinner
      _ = (P.card : ℝ) * (2 * (1 + Real.log (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (sw349_card_switchedPairs_le_k7q2 hN hi)
          positivity
      _ = 8 * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have hstepfinal : C0 * (1 + Real.log (D : ℝ)) *
      ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
        ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
      ≤ 100 * C0 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 := by
    have hlogle : 1 + Real.log (D : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hsumle : ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
        ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
        ≤ (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) := by
      linarith [hS1, hS2]
    set E1 : ℝ := ∑ q ∈ P,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
        (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) with hE1
    set E2 : ℝ := ∑ q ∈ P,
      ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        (1 : ℝ) / ((m : ℝ) - 1) with hE2
    have hE0 : 0 ≤ E1 + E2 := by
      rw [hE1, hE2]
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro q hq
        have hq1 := (sw349_pair_props_k7q2 hN2 hi hq).1
        have hq2 := (sw349_pair_props_k7q2 hN2 hi hq).2.1
        have hq1r : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1.two_le
        have hq2r : (2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2.two_le
        have hcard0 : 0 ≤
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) := by
          positivity
        have h1 : 0 ≤ 1 / ((q.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have h2 : 0 ≤ 1 / ((q.2 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        exact mul_nonneg hcard0 (add_nonneg h1 h2)
      · apply Finset.sum_nonneg
        intro q hq
        apply Finset.sum_nonneg
        intro m hm
        have hmP : m.Prime := (Finset.mem_filter.mp hm).2
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
        exact div_nonneg zero_le_one (by linarith)
    have hleft : C0 * (1 + Real.log (D : ℝ)) ≤ C0 * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogle hC0.le
    have hstep1 : C0 * (1 + Real.log (D : ℝ)) * (E1 + E2) ≤
        C0 * (1 + Real.log (N : ℝ)) *
          ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) := by
      have hSle : E1 + E2 ≤
          (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) := by
        simpa [hE1, hE2] using hsumle
      calc C0 * (1 + Real.log (D : ℝ)) * (E1 + E2)
          ≤ C0 * (1 + Real.log (N : ℝ)) * (E1 + E2) :=
            mul_le_mul_of_nonneg_right hleft hE0
        _ ≤ C0 * (1 + Real.log (N : ℝ)) *
            ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
              (1 + Real.log (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hSle (by positivity)
    refine hstep1.trans ?_
    have hA0 : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
    have hB0 : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
    have hL1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    have h1 : C0 * (1 + Real.log (N : ℝ)) *
          ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) =
        C0 * (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 2 := by ring
    rw [h1]
    have h2 : 32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ) ≤
        100 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) := by
      nlinarith [hA0, hB0, hL1, mul_nonneg hA0 hL0, mul_nonneg hB0 hL0]
    calc C0 * (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 2
        ≤ C0 * (100 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) * (1 + Real.log (N : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left h2 hC0.le
            · positivity
      _ = 100 * C0 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 := by ring
  exact hstepfinal

/-! ### Auxiliary estimates for the primitive-character bound -/

private lemma sw349_log_ge_four_k7q2 {N : ℕ} (hN : 4096 ≤ N) :
    (4 : ℝ) ≤ Real.log (N : ℝ) := by
  have hle : Real.log (4096 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  rw [h4096] at hle
  linarith

private lemma sw349_log_pow_exp_decay_k7q2 {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ k * Real.exp (-d * Real.sqrt (Real.log x)) ≤ 1 := by
  have ht : Tendsto (fun u : ℝ => u ^ (2 * k : ℝ) * Real.exp (-d * u))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * k : ℝ) d hd
  have hev : ∀ᶠ u : ℝ in Filter.atTop,
      u ^ (2 * k : ℝ) * Real.exp (-d * u) < 1 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
  set M : ℝ := max T0 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMT : T0 ≤ M := le_max_left _ _
  refine ⟨Real.exp (M ^ 2), Real.one_le_exp (by positivity), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by positivity)) hx
  have hlog_eq : M ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (M ^ 2)) hx
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log x := by
    have : 0 ≤ M ^ 2 := sq_nonneg M
    linarith
  set u : ℝ := Real.sqrt (Real.log x) with hu
  have hu2 : u ^ 2 = Real.log x := Real.sq_sqrt hlog0
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huM : M ≤ u := by
    rw [hu, Real.le_sqrt (by positivity) hlog0]
    exact hlog_eq
  have huT : T0 ≤ u := le_trans hMT huM
  have hpow : (Real.log x) ^ k = u ^ (2 * k : ℝ) := by
    have h1 : (Real.log x) ^ k = (u ^ 2) ^ k := by rw [hu2]
    have h2 : (u ^ 2) ^ k = u ^ (2 * k : ℕ) := (pow_mul u 2 k).symm
    have hexp : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast <;> ring
    rw [h1, h2, hexp, Real.rpow_natCast]
  rw [hpow]
  exact (hT0 u huT).le

private lemma sw349_pair_recip_sum_le_k7q2 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
      (1 + Real.log (N : ℝ)) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hsubset : switchedPairs N i ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, hprodN⟩ :=
      sw349_pair_props_k7q2 hN2 hi hq
    have hq1le : q.1 ≤ N :=
      le_trans (Nat.le_mul_of_pos_right q.1 (by have := hq2P.two_le; omega)) hprodN
    have hq2le : q.2 ≤ N :=
      le_trans (Nat.le_mul_of_pos_left q.2 (by have := hq1P.two_le; omega)) hprodN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq1P.one_lt.le, hq1le⟩,
       Finset.mem_Icc.mpr ⟨hq2P.one_lt.le, hq2le⟩⟩
  have hprod : (∑ q ∈ switchedPairs N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
      (∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hx).1
      exact_mod_cast (show x ≠ 0 by omega)
    have hy0 : (y : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hy).1
      exact_mod_cast (show y ≠ 0 by omega)
    have heq : (1 : ℝ) / ((x : ℝ) * (y : ℝ)) =
        (1 : ℝ) / (x : ℝ) * (1 / (y : ℝ)) := by
      field_simp
    exact le_of_eq heq
  refine hprod.trans ?_
  have h := sw349_harmonic_le_k7q2 N
  have h0 : 0 ≤ ∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ) := by positivity
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  calc (∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ))
      ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul h h h0 (by linarith [Real.log_nonneg hN1r])
    _ = (1 + Real.log (N : ℝ)) ^ 2 := by ring

private lemma sw349_dvd_sum_shift_k7q2 {D p : ℕ} (hp : 1 ≤ p)
    (F : ℕ → ℝ) (hF : ∀ e, 0 ≤ F e) :
    (∑ d ∈ Finset.Icc 1 D,
        if p ∣ d then (1 / (d.totient : ℝ)) * F (d / p) else 0)
      ≤ (1 / (p.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * F e := by
  classical
  set S := (Finset.Icc 1 D).filter (fun d => p ∣ d) with hS
  have hleft : (∑ d ∈ Finset.Icc 1 D,
        if p ∣ d then (1 / (d.totient : ℝ)) * F (d / p) else 0) =
      ∑ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p) := by
    rw [hS, Finset.sum_filter]
  rw [hleft]
  have hp0 : 0 < p := by omega
  have hpdvd : ∀ d ∈ S, p ∣ d := fun d hd => (Finset.mem_filter.mp hd).2
  have hinj : Set.InjOn (fun d : ℕ => d / p) (S : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have h1 : p ∣ d1 := hpdvd d1 hd1
    have h2 : p ∣ d2 := hpdvd d2 hd2
    change d1 / p = d2 / p at heq
    calc d1 = p * (d1 / p) := (Nat.mul_div_cancel' h1).symm
      _ = p * (d2 / p) := by rw [heq]
      _ = d2 := Nat.mul_div_cancel' h2
  have hsub : S.image (fun d => d / p) ⊆ Finset.Icc 1 D := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hdI := Finset.mem_filter.mp hd
    have hd1D := Finset.mem_Icc.mp hdI.1
    have hpd := hdI.2
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_div_iff hp0).mpr hple,
      le_trans (Nat.div_le_self d p) hd1D.2⟩
  have hcomp : ∀ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p) ≤
      (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) := by
    intro d hd
    have hpd : p ∣ d := hpdvd d hd
    have hdpos : 0 < d := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have he1 : 1 ≤ d / p := (Nat.one_le_div_iff hp0).mpr (Nat.le_of_dvd hdpos hpd)
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hsup : ((p.totient * (d / p).totient : ℕ) : ℝ) ≤ (d.totient : ℝ) := by
      have h := Nat.totient_super_multiplicative p (d / p)
      rw [hd_eq] at h
      exact_mod_cast h
    have hφp : (0 : ℝ) < (p.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 hp0
    have hφe : (0 : ℝ) < ((d / p).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    have hφd : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 hdpos
    have hle : 1 / (d.totient : ℝ) ≤ 1 / ((p.totient : ℝ) * ((d / p).totient : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hφp hφe)
      exact_mod_cast hsup
    have hF0 : 0 ≤ F (d / p) := hF _
    have hmul := mul_le_mul_of_nonneg_right hle hF0
    have hrew : 1 / ((p.totient : ℝ) * ((d / p).totient : ℝ)) =
        (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) := by
      field_simp
    rw [hrew] at hmul
    simpa [mul_assoc] using hmul
  have himgsum : (∑ e ∈ S.image (fun d => d / p),
        (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e) =
      ∑ d ∈ S, (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) :=
    Finset.sum_image hinj
  calc (∑ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p))
      ≤ ∑ d ∈ S, (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) :=
        Finset.sum_le_sum hcomp
    _ = ∑ e ∈ S.image (fun d => d / p),
          (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e := himgsum.symm
    _ ≤ ∑ e ∈ Finset.Icc 1 D,
          (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact mul_nonneg
          (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (div_nonneg zero_le_one (Nat.cast_nonneg _))) (hF e)
    _ = (1 / (p.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * F e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring

private lemma sw349_sum_Ioc_prime_k7q2 {N r : ℕ} (hr : 0 < r) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc 0 N, if m.Prime ∧ r * m ≤ N then f m else 0) =
      ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime, f m := by
  have hset : (Finset.Ioc 0 N).filter (fun m => m.Prime ∧ r * m ≤ N) =
      (Finset.range (N / r + 1)).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hm0, hmN⟩, hmP, hle⟩
      have hm : m ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm m r])
      exact ⟨by omega, hmP⟩
    · rintro ⟨hmR, hmP⟩
      have hm : m ≤ N / r := by omega
      have hle : r * m ≤ N := by
        have h' := (Nat.le_div_iff_mul_le hr).mp hm
        simpa [mul_comm] using h'
      have hmN : m ≤ N := le_trans hm (Nat.div_le_self N r)
      exact ⟨⟨by have := hmP.two_le; omega, hmN⟩, hmP, hle⟩
  calc (∑ m ∈ Finset.Ioc 0 N, if m.Prime ∧ r * m ≤ N then f m else 0)
      = ∑ m ∈ (Finset.Ioc 0 N).filter (fun m => m.Prime ∧ r * m ≤ N), f m := by
        rw [Finset.sum_filter]
    _ = ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime, f m := by rw [hset]

private lemma sw349_U_aggregate_k7q2 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) (e : ℕ)
    (p : Σ d : ℕ, DirichletCharacter ℂ d) :
    (∑ q ∈ switchedPairs N i,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0)
      = ∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then
              (if r ∈ (switchedPairs N i).image (fun q : ℕ × ℕ => q.1 * q.2)
                then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0 := by
  classical
  have hN2 : 2 ≤ N := by omega
  set P := switchedPairs N i with hP
  set prod : ℕ × ℕ → ℕ := fun q => q.1 * q.2 with hprod
  have hinj : Set.InjOn prod (P : Set (ℕ × ℕ)) := by
    intro q hq q' hq' heq
    rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
      ⟨hq1P, hq2P, -, -, hlt, -⟩
    rcases sw349_pair_props_k7q2 hN2 hi (hq' : q' ∈ switchedPairs N i) with
      ⟨hq'1P, hq'2P, -, -, hlt', -⟩
    have h := sw349_mul_prime_unique_k7q2 hq1P hq2P hq'1P hq'2P hlt hlt' heq
    exact Prod.ext h.1 h.2
  set S : Finset ℕ := P.image prod with hS
  set Fpre : ℕ → ℂ := fun r =>
    if Nat.Coprime r e then
      p.2 ((r : ℕ) : ZMod p.1) *
        ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime,
          if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
    else 0 with hFpre
  have hL : (∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0) = ∑ r ∈ S, Fpre r := by
    rw [hS, Finset.sum_image hinj]
  have hsubS : S ⊆ Finset.Ioc 1 N := by
    intro r hr
    rw [hS, Finset.mem_image] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
      ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, hprodle⟩
    have hgt1 : 1 < q.1 * q.2 := by
      have h4 : 2 * 2 ≤ q.1 * q.2 := Nat.mul_le_mul hq1P.two_le hq2P.two_le
      omega
    exact Finset.mem_Ioc.mpr ⟨hgt1, hprodle⟩
  set G : ℕ → ℂ := fun r =>
    ∑ m ∈ Finset.Ioc 0 N,
      if r * m ≤ N then
        (if Nat.Coprime r e then
          (if r ∈ S then (1 : ℂ) else 0) else 0) *
        (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
        p.2 (((r * m : ℕ)) : ZMod p.1)
      else 0 with hG
  have hR1 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, G r := by
    symm
    apply Finset.sum_subset hsubS
    intro r hrI hrS
    rw [hG]
    beta_reduce
    apply Finset.sum_eq_zero
    intro m _
    have hrnot : r ∉ S := hrS
    simp [hrnot]
  have hRG : ∀ r ∈ S, G r = Fpre r := by
    intro r hrS
    have hrI : r ∈ Finset.Ioc 1 N := hsubS hrS
    have hrpos : 0 < r := by
      have := (Finset.mem_Ioc.mp hrI).1
      omega
    rw [hG, hFpre]
    beta_reduce
    by_cases hrc : Nat.Coprime r e
    ·
      have hpm : ∀ m : ℕ, p.2 (((r * m : ℕ)) : ZMod p.1) =
          p.2 ((r : ℕ) : ZMod p.1) * p.2 ((m : ℕ) : ZMod p.1) := by
        intro m
        rw [← map_mul]
        congr 1
        push_cast <;> ring
      have hinner : (∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then (if r ∈ S then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0) =
          p.2 ((r : ℕ) : ZMod p.1) *
            ∑ m ∈ Finset.Ioc 0 N,
              if m.Prime ∧ r * m ≤ N then
                (if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        have hS1 : (if r ∈ S then (1 : ℂ) else 0) = 1 := if_pos hrS
        by_cases hcut : r * m ≤ N
        · rw [if_pos hcut, if_pos hrc, hS1, one_mul, hpm m]
          by_cases hmp : m.Prime
          · by_cases hmc : Nat.Coprime m e
            · rw [if_pos ⟨hmp, hmc⟩, if_pos ⟨hmp, hcut⟩, if_pos hmc]
              ring
            · rw [if_neg (fun h => hmc h.2), if_pos ⟨hmp, hcut⟩, if_neg hmc]
              ring
          · rw [if_neg (fun h => hmp h.1), if_neg (fun h => hmp h.1)]
            ring
        · rw [if_neg hcut, if_neg (fun h => hcut h.2)]
          ring
      rw [hinner, sw349_sum_Ioc_prime_k7q2 hrpos
        (fun m => if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)]
      rw [if_pos hrc]
    · rw [if_neg hrc, if_neg hrc]
      apply Finset.sum_eq_zero
      intro m _
      simp [hrc]
  have hR2 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, Fpre r := by
    rw [hR1]
    exact Finset.sum_congr rfl hRG
  have hRHS : (∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then
          (if Nat.Coprime r e then
            (if r ∈ S then (1 : ℂ) else 0) else 0) *
          (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
          p.2 (((r * m : ℕ)) : ZMod p.1)
        else 0) = ∑ r ∈ Finset.Ioc 1 N, G r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hG]
  rw [hL, ← hR2, ← hRHS]

private lemma sw349_card_primeFactors_le_log_k7q2 (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hle : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hR : (2 : ℝ) ^ N.primeFactors.card ≤ N := by exact_mod_cast h2.trans hle
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have := Real.log_le_log (by positivity) hR
  rwa [Real.log_pow] at this

private lemma sw349_log40_le_sqrt_k7q2 :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ 40 ≤ Real.sqrt x := by
  have hlo : (fun x : ℝ => Real.log x ^ (40 : ℝ)) =o[Filter.atTop]
      fun x : ℝ => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 40 (by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hlo.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨max X0 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X0 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX0 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (40 : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _), one_mul] at h
  rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rwa [Real.sqrt_eq_rpow]

private lemma sw349_log16_le_rpow_k7q2 :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ 16 ≤ x ^ (1 / 6 : ℝ) := by
  have hlo : (fun x : ℝ => Real.log x ^ (16 : ℝ)) =o[Filter.atTop]
      fun x : ℝ => x ^ (1 / 6 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (s := (1 / 6 : ℝ)) 16 (by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hlo.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨max X0 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X0 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX0 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (16 : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _), one_mul] at h
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

set_option maxHeartbeats 12000000 in
private lemma sw349_nonprincipal_le_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∃ N1 : ℕ, ∀ {N D : ℕ} {i : Fin 12},
      N1 ≤ N → 4096 ≤ N → 2 ≤ D → D ≤ N →
      ((D : ℝ) ^ 2 ≤ 4 * (N : ℝ)) →
      ((D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (20 : ℝ)) →
      i ∈ ({6, 7, 9} : Finset (Fin 12)) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ switchedPairs N i, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  classical
  obtain ⟨Cb, hCb, hbil⟩ := sw349_bilinear_prim_le_k7q2
  obtain ⟨c0, hc0, K0, Npi, hpi⟩ := sw349_piChi_le_k7q2
  obtain ⟨Ctot, hCtot, hsumtot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  obtain ⟨Xlog, hXlog1, hXlog⟩ := sw349_log40_le_sqrt_k7q2
  obtain ⟨Xpow, hXpow1, hXpow⟩ := sw349_log16_le_rpow_k7q2
  obtain ⟨Xdec, hXdec1, hXdec⟩ := sw349_log_pow_exp_decay_k7q2 (d := c0 / 2) (by positivity) 17
  obtain ⟨Xpi, hXpi⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
      (Filter.eventually_ge_atTop Npi))
  set Kp : ℝ := max K0 0 with hKp
  set Ctp : ℝ := max Ctot 0 with hCtp
  set Cbp : ℝ := max Cb 0 with hCbp
  set Cfin : ℝ := 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 with hCfin
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hCtp0 : 0 ≤ Ctp := le_max_right _ _
  have hCbp0 : 0 ≤ Cbp := le_max_right _ _
  have hKpK : K0 ≤ Kp := le_max_left _ _
  have hCtpC : Ctot ≤ Ctp := le_max_left _ _
  have hCbpC : Cb ≤ Cbp := le_max_left _ _
  have hCfinpos : 0 < Cfin := by rw [hCfin]; positivity
  let N1 : ℕ := max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096
  refine ⟨2 * Cfin, by linarith [hCfinpos], N1, ?_⟩
  intro N D i hN1 hN4096 hD2 hDN hD2N hDle hi
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD1 : 1 ≤ D := by omega
  have hlogN4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_k7q2 hN4096
  set L : ℝ := Real.log (N : ℝ) with hL
  have hL4 : (4 : ℝ) ≤ L := hlogN4
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogD_le : Real.log (D : ℝ) ≤ L := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    apply Real.log_le_log hDpos
    exact_mod_cast hDN
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hD1
  -- thresholds hold
  have hN1' : max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096 ≤ N := hN1
  simp only [max_le_iff] at hN1'
  obtain ⟨⟨⟨hNA1, hNA2⟩, ⟨hNA3, hNA4⟩⟩, -⟩ := hN1'
  have hNgeXlog : max Xlog 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xlog 1) ≤ N := hNA1
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXlog' : Xlog ≤ (N : ℝ) := le_trans (le_max_left _ _) hNgeXlog
  have hlog40 : L ^ 40 ≤ Real.sqrt (N : ℝ) := by
    have := hXlog (N : ℝ) hNgeXlog'
    simpa [hL] using this
  have hNgeXpow : max Xpow 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpow 1) ≤ N := hNA2
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog16 : L ^ 16 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have := hXpow (N : ℝ) (le_trans (le_max_left _ _) hNgeXpow)
    simpa [hL] using this
  have hNgeXdec : Xdec ≤ (N : ℝ) := by
    have hceil : Nat.ceil Xdec ≤ N := hNA3
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXpi : max Xpi 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpi 1) ≤ N := hNA4
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hdec17 : L ^ 17 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 := by
    have := hXdec (N : ℝ) hNgeXdec
    simpa [hL] using this
  have hNpi_le : Npi ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hXpi (N : ℝ) (le_trans (le_max_left _ _) hNgeXpi)
  set P : Finset (ℕ × ℕ) := switchedPairs N i with hPdef
  set U0 : ℝ := L ^ 9 / 262144 with hU0def
  have hU0_ge1 : (1 : ℝ) ≤ U0 := by
    rw [hU0def]
    have h4pow : (4 : ℝ) ^ 9 = 262144 := by norm_num
    have hL9 : (4 : ℝ) ^ 9 ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL4 9
    have hL9' : (262144 : ℝ) ≤ L ^ 9 := by rwa [h4pow] at hL9
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 262144)]
    linarith
  have hU0_nonneg : 0 ≤ U0 := by linarith
  set U : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun e p =>
    ∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0 with hUdef
  have hreduce :
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖ := by
    have hstep1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdI := Finset.mem_filter.mp hd
      have hdIcc := Finset.mem_Icc.mp hdI.1
      have hcop : d.Coprime N := hdI.2
      have hd1 : 1 ≤ d := hdIcc.1
      haveI : NeZero d := ⟨by omega⟩
      apply mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      have hpt : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
          ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ =
            ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        intro χ hχ
        have hp0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
        have hfac : (∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            χ ((N : ZMod d)⁻¹) *
              ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d) := by
          rw [Finset.mul_sum]
        have hNinv_norm : ‖χ ((N : ZMod d)⁻¹)‖ = 1 := by
          have hNu : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).2 hcop.symm
          have hNinvu : IsUnit ((N : ZMod d)⁻¹) := by
            obtain ⟨u, hu⟩ := hNu
            refine ⟨u⁻¹, ?_⟩
            rw [← hu]
            simp
          have h := χ.unit_norm_eq_one hNinvu.unit
          rwa [hNinvu.unit_spec] at h
        have hsum_eq : (∑ q ∈ P,
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩ := by
          simp only [hUdef]
          apply Finset.sum_congr rfl
          intro q _
          exact sw349_char_sum_eq_prim_sum_k7q2 χ q
        rw [hfac, hsum_eq, norm_mul, hNinv_norm, one_mul]
      have hFnn : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d, 0 ≤ ‖U (d / p.1) p‖ :=
        fun p => norm_nonneg _
      have hreg := LeanLab.PNTPort.BV.sum_erase_le_primSigma (q := d) (Q := D)
        hdIcc.2 (fun p : Σ d : ℕ, DirichletCharacter ℂ d => ‖U (d / p.1) p‖) hFnn
      have hsum_eq : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
          = ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        letI : DecidableEq (DirichletCharacter ℂ d) := fun a b => Classical.propDecidable (a = b)
        apply Finset.sum_congr rfl
        intro χ hχ
        exact hpt χ (Finset.mem_erase.mp hχ).1
      have hreg' : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)
          ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => 2 ≤ p.1 ∧ p.1 ∣ d), ‖U (d / p.1) p‖ := by
        refine (sw349_sum_erase_univ_congr_inst_k7q2 (1 : DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b)) _
            (fun χ : DirichletCharacter ℂ d =>
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)).trans_le hreg
      exact hsum_eq.trans_le hreg'
    refine hstep1.trans ?_
    have hstep2 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
              ‖U (d / p.1) p‖)
        ≤ ∑ d ∈ Finset.Icc 1 D,
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 := by
      have hle1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖)
          ≤ ∑ d ∈ Finset.Icc 1 D,
              (1 / (d.totient : ℝ)) *
                ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                    (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                  ‖U (d / p.1) p‖ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (Finset.sum_nonneg (fun p _ => norm_nonneg _)))
      refine hle1.trans ?_
      · apply Finset.sum_le_sum
        intro d hd
        have hset : (LeanLab.PNTPort.BV.primSigma D).filter
            (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1 ∧ p.1 ∣ d) =
            ((LeanLab.PNTPort.BV.primSigma D).filter
              (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1)).filter
              (fun p => p.1 ∣ d) := by
          ext p
          simp only [Finset.mem_filter, and_assoc]
        rw [Finset.mul_sum, hset, Finset.sum_filter]
    refine hstep2.trans ?_
    have hswap : (∑ d ∈ Finset.Icc 1 D,
          ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0)
        = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            ∑ d ∈ Finset.Icc 1 D,
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 :=
      Finset.sum_comm
    rw [hswap]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p.1 := by omega
    have hsh := sw349_dvd_sum_shift_k7q2 (D := D) (p := p.1) hp1 (fun e => ‖U e p‖)
      (fun e => norm_nonneg _)
    exact hsh
  refine hreduce.trans ?_
  set PA : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1) with hPA
  set Pbig : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => U0 < (p.1 : ℝ)) with hPbig
  set Psmall : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => ¬ U0 < (p.1 : ℝ)) with hPsmall
  have hswapE : (∑ p ∈ PA,
        (1 / (p.1.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
      = ∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) *
            ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
    calc (∑ p ∈ PA,
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
        = ∑ p ∈ PA, ∑ e ∈ Finset.Icc 1 D,
            (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
        _ = ∑ e ∈ Finset.Icc 1 D, ∑ p ∈ PA,
              (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) :=
            Finset.sum_comm
        _ = ∑ e ∈ Finset.Icc 1 D,
              (1 / (e.totient : ℝ)) *
                ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
  rw [hswapE]
  have hsplitE : ∀ e : ℕ,
      (∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖) =
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
          (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    intro e
    have h := Finset.sum_filter_add_sum_filter_not PA
      (fun p : Σ d : ℕ, DirichletCharacter ℂ d => U0 < (p.1 : ℝ))
      (fun p => (1 / (p.1.totient : ℝ)) * ‖U e p‖)
    simpa [hPbig, hPsmall] using h.symm
  have hsum_split : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      = (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
        (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    simp_rw [hsplitE]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_add]
  rw [hsum_split]
  -- the large moduli, p above U0
  have hPbig_eq : Pbig = (LeanLab.PNTPort.BV.primSigma D).filter
      (fun p => U0 < (p.1 : ℝ)) := by
    ext p
    simp only [hPbig, hPA, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, h2⟩, hgt⟩; exact ⟨hp, hgt⟩
    · rintro ⟨hp, hgt⟩
      have h1r : (1 : ℝ) < (p.1 : ℝ) := lt_of_le_of_lt hU0_ge1 hgt
      have h1 : 1 < p.1 := by exact_mod_cast h1r
      exact ⟨⟨hp, by omega⟩, hgt⟩
  have hLarge_core :
      (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
    have hinner_e : ∀ e : ℕ,
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Cb * L ^ 3 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
      intro e
      let Ae : ℕ → ℂ := fun r =>
        if Nat.Coprime r e then
          (if r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) then (1 : ℂ) else 0)
        else 0
      let Be : ℕ → ℂ := fun m =>
        if m ≤ N ∧ m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0
      have hA1 : ∀ r : ℕ, ‖Ae r‖ ≤ 1 := by
        intro r; dsimp only [Ae]; split_ifs <;> simp
      have hB1 : ∀ m : ℕ, ‖Be m‖ ≤ 1 := by
        intro m; dsimp only [Be]; split_ifs <;> simp
      have hAsup : ∀ r : ℕ, Ae r ≠ 0 →
          (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
        intro r hr
        dsimp only [Ae] at hr
        by_cases hc : Nat.Coprime r e
        · rw [if_pos hc] at hr
          have hrS : r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) := by
            by_contra h
            rw [if_neg h] at hr
            exact hr rfl
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hrS
          rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
            ⟨hq1P, hq2P, hc1, hc2, hlt, hsqrt, hκ1, hκ2, hcube, hprod_lt, hprod_ge, hprod_le⟩
          exact ⟨hprod_ge, hprod_lt⟩
        · rw [if_neg hc] at hr
          exact (hr rfl).elim
      have hBsup : ∀ m : ℕ, Be m ≠ 0 → 1 ≤ m ∧ m ≤ N := by
        intro m hm
        dsimp only [Be] at hm
        by_cases h : m ≤ N ∧ m.Prime ∧ Nat.Coprime m e
        · exact ⟨le_trans (by norm_num : (1 : ℕ) ≤ 2) h.2.1.two_le, h.1⟩
        · rw [if_neg h] at hm
          exact (hm rfl).elim
      have hbe := hbil (N := N) (D := D) (U := U0) (Bexp := 20)
        (A := Ae) (B := Be) hN4096 hD1 hD2N hU0_ge1
        (by norm_num : (0 : ℝ) < 20) hDle hA1 hB1 hAsup hBsup
      have hUeq : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d,
          ‖U e p‖ = ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
            if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
        intro p
        simp only [hUdef, hPdef]
        rw [sw349_U_aggregate_k7q2 hN4096 hi e p]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro m hm
        have hmle : m ≤ N := (Finset.mem_Ioc.mp hm).2
        dsimp only [Ae, Be]
        simp only [hPdef, hmle, true_and]
      rw [hPbig_eq]
      calc (∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
            (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
              (1 / (p.1.totient : ℝ)) *
                ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
                  if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
              apply Finset.sum_congr rfl
              intro p _
              rw [hUeq p]
        _ ≤ Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
              simpa [hL] using hbe
    calc (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply Finset.sum_le_sum
            intro e _
            exact mul_le_mul_of_nonneg_left (hinner_e e)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            rw [Finset.sum_mul]
      _ ≤ (Ctot * (1 + L)) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle := hsumtot D
            have hlogD_le' : 1 + Real.log (D : ℝ) ≤ 1 + L := by linarith
            exact le_trans hle (mul_le_mul_of_nonneg_left hlogD_le' hCtot.le)
      _ = Ctot * (1 + L) * Cb * L ^ 3 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by ring
  have hLarge : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Cfin * (N : ℝ) / L ^ 5 := by
    refine hLarge_core.trans ?_
    have hCfac : Ctot * (1 + L) * Cb * L ^ 3 ≤ 2 * Ctp * Cbp * L ^ 4 := by
      have h1 : Ctot ≤ Ctp := hCtpC
      have h2 : Cb ≤ Cbp := hCbpC
      have h3 : 1 + L ≤ 2 * L := by linarith
      calc Ctot * (1 + L) * Cb * L ^ 3 ≤ Ctp * (2 * L) * Cbp * L ^ 3 := by
            apply mul_le_mul
            · apply mul_le_mul
              · apply mul_le_mul h1 h3 (by linarith) hCtp0
              · exact h2
              · exact hCb.le
              · positivity
            · exact le_rfl
            · positivity
            · positivity
        _ = 2 * Ctp * Cbp * L ^ 4 := by ring
    have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
      rw [← Real.rpow_add hNpos]
      norm_num
    have hterm2 : L ^ 4 * (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) / L ^ 5 := by
      have hstep : L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ 1 / L ^ 5 := by
        calc L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ L ^ 4 / L ^ 16 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlog16
          _ = 1 / L ^ 12 := by
              field_simp <;> ring
          _ ≤ 1 / L ^ 5 := by
              apply one_div_le_one_div_of_le (by positivity)
              exact pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 12)
      calc L ^ 4 * (N : ℝ) ^ (5 / 6 : ℝ)
          = (N : ℝ) * (L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ)) := by
              rw [hNpow]
              field_simp
          _ ≤ (N : ℝ) * (1 / L ^ 5) := by
              apply mul_le_mul_of_nonneg_left hstep hNpos.le
          _ = (N : ℝ) / L ^ 5 := by ring
    have hterm3 : L ^ 4 * ((N : ℝ) / L ^ 20) ≤ (N : ℝ) / L ^ 5 := by
      have h1 : L ^ 4 * ((N : ℝ) / L ^ 20) = (N : ℝ) / L ^ 16 := by
        field_simp <;> ring
      rw [h1]
      apply div_le_div_of_nonneg_left hNpos.le (by positivity)
      exact pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 16)
    have hBbase_le : ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) ≤
        262146 * ((N : ℝ) / L ^ 9) := by
      have e1 : (N : ℝ) / U0 = 262144 * ((N : ℝ) / L ^ 9) := by
        rw [hU0def]
        field_simp <;> ring
      have e2 : (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) / L ^ 9 := by
        rw [hNpow]
        have hL9 : L ^ 9 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
          have h1 : L ^ 9 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 16)
          exact le_trans h1 hlog16
        exact div_le_div_of_nonneg_left hNpos.le (by positivity) hL9
      have e3 : (N : ℝ) / L ^ 20 ≤ (N : ℝ) / L ^ 9 := by
        apply div_le_div_of_nonneg_left hNpos.le (by positivity)
        exact pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 20)
      calc (N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20
          = 262144 * ((N : ℝ) / L ^ 9) + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20 := by
              rw [e1]
        _ ≤ 262144 * ((N : ℝ) / L ^ 9) + (N : ℝ) / L ^ 9 + (N : ℝ) / L ^ 9 := by
              linarith [e2, e3]
        _ = 262146 * ((N : ℝ) / L ^ 9) := by ring
    have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
    have hSnon : 0 ≤ Kp + Ctp + Cbp + 1 := by linarith [hS1]
    have hCtpS : Ctp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0]
    have hCbpS : Cbp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0]
    have hconst : 2 * Ctp * Cbp * 262146 ≤ Cfin := by
      rw [hCfin]
      have hS2 : 1 ≤ (Kp + Ctp + Cbp + 1) ^ 2 := one_le_pow₀ hS1
      have hS24 : (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 :=
        pow_le_pow_right₀ hS1 (by norm_num : 2 ≤ 4)
      have hprod : Ctp * Cbp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
        simpa [pow_two] using mul_le_mul hCtpS hCbpS hCbp0 hSnon
      have h1 : 2 * Ctp * Cbp * 262146 ≤ 524292 * (Kp + Ctp + Cbp + 1) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 524292)
        calc 2 * Ctp * Cbp * 262146 = 524292 * (Ctp * Cbp) := by ring
          _ ≤ 524292 * (Kp + Ctp + Cbp + 1) ^ 2 := h
      have h2 : 524292 * (Kp + Ctp + Cbp + 1) ^ 2 ≤
          10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 := by
        have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
        have hm1 := mul_le_mul_of_nonneg_left hS24 (by norm_num : (0 : ℝ) ≤ 524292)
        have hm2 := mul_le_mul_of_nonneg_right
          (by norm_num : (524292 : ℝ) ≤ 10 ^ 12) hS4non
        linarith only [hm1, hm2]
      linarith only [h1, h2]
    calc Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)
        ≤ (2 * Ctp * Cbp * L ^ 4) *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
            apply mul_le_mul_of_nonneg_right hCfac (by positivity)
      _ = 2 * Ctp * Cbp * (L ^ 4 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by ring
      _ ≤ 2 * Ctp * Cbp * (L ^ 4 * (262146 * ((N : ℝ) / L ^ 9))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hBbase_le (by positivity)
      _ = (2 * Ctp * Cbp * 262146) * ((N : ℝ) / L ^ 5) := by
            field_simp <;> ring
      _ ≤ Cfin * ((N : ℝ) / L ^ 5) := by
            apply mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = Cfin * (N : ℝ) / L ^ 5 := by ring
  -- the small moduli, p at most U0
  set Bsmall : ℝ := Kp * (N : ℝ) * (1 + L) ^ 2 *
      Real.exp (-(c0 / 2) * Real.sqrt L) +
      4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) with hBsmalldef
  have hN14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : ((4096 : ℝ)) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN4096) (by norm_num)
    have h4096 : ((4096 : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (4096 : ℝ) = ((2 : ℝ) ^ (12 : ℕ)) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h4096] at hpow
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h8] at hpow
    linarith
  have hsmallpoint : ∀ p ∈ Psmall, ∀ e : ℕ, 1 ≤ e → e ≤ N →
      ‖U e p‖ ≤ Bsmall := by
    intro p hpP e he1 heN
    have hpP' := Finset.mem_filter.mp hpP
    have hpA : p ∈ PA := hpP'.1
    have hpnot : ¬ U0 < (p.1 : ℝ) := hpP'.2
    have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
    have hpA' := Finset.mem_filter.mp hpA
    have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
    have hp2 : 2 ≤ p.1 := hpA'.2
    have hp1 : 1 ≤ p.1 := by omega
    haveI : NeZero p.1 := ⟨by omega⟩
    have hpPrim : p.2.IsPrimitive := by
      unfold LeanLab.PNTPort.BV.primSigma at hpIn
      have hmem := (Finset.mem_sigma.mp hpIn).2
      exact (Finset.mem_filter.mp hmem).2
    have hpne1 : p.2 ≠ 1 := by
      intro h1
      have hcond : p.2.conductor = p.1 := (DirichletCharacter.isPrimitive_def p.2).mp hpPrim
      have hc1 : p.2.conductor = 1 := by rw [h1, DirichletCharacter.conductor_one]
      omega
    have hq_bound : ∀ q ∈ P,
        ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) +
            (e.primeFactors.card : ℝ) := by
      intro q hq
      set r : ℕ := q.1 * q.2 with hr
      have hrpos : 0 < r := by
        rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
          ⟨hq1P, hq2P, -⟩
        rw [hr]
        exact Nat.mul_pos (by have := hq1P.two_le; omega)
          (by have := hq2P.two_le; omega)
      set Xr : ℝ := (N : ℝ) / ((r : ℕ) : ℝ) with hXr
      have hfloor : ⌊Xr⌋₊ = N / r := by
        rw [hXr]
        exact Nat.floor_div_eq_div N r
      have hXb := sw349_pair_X_bounds_k7q2 hN4096 hi hq
      dsimp only at hXb
      have hXge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Xr := by
        have h1 : ((N / (q.1 * q.2) : ℕ) : ℝ) ≤ Xr := by
          rw [hXr, hr]
          exact Nat.cast_div_le
        exact le_trans hXb.1 h1
      have hX2 : 2 ≤ Xr := le_trans hN14_ge2 hXge
      have hXpi : Npi ≤ Xr := le_trans hNpi_le hXge
      have hLhalf : L / 4 ≤ Real.log Xr := by
        have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
        have hlog := Real.log_le_log hpos hXge
        rw [Real.log_rpow hNpos (1 / 4 : ℝ)] at hlog
        have : (1 / 4 : ℝ) * L = L / 4 := by ring
        linarith
      have hlog_pow : (p.1 : ℝ) ≤ Real.log Xr ^ (9 : ℝ) := by
        have hpow9 : (L / 4) ^ 9 ≤ (Real.log Xr) ^ 9 := by
          apply pow_le_pow_left₀ (by positivity)
          exact hLhalf
        have hUeq : (L / 4) ^ 9 = U0 := by
          rw [hU0def, div_pow]
          norm_num
        have hle : (p.1 : ℝ) ≤ (L / 4) ^ 9 := by
          rw [hUeq]
          exact hpU
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans hle hpow9
      set Tq : Finset ℕ := (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime
        with hTq
      set Fq : ℂ := ∑ m ∈ Tq, p.2 ((m : ℕ) : ZMod p.1) with hFq
      have hFq_eq_pi : Fq =
          ∑ n ∈ (Finset.range (⌊Xr⌋₊ + 1)).filter Nat.Prime,
            p.2 (n : ZMod p.1) := by
        rw [hFq, hTq, hfloor]
      have hpiq := hpi Xr hXpi p.1 hp1 p.2 hpne1 hlog_pow
      have hpiq' : ‖Fq‖ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
        have h1 : ‖Fq‖ ≤ K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) := by
          rw [hFq_eq_pi]
          exact hpiq
        have hsqrt_le : Real.sqrt (L / 4) ≤ Real.sqrt (Real.log Xr) :=
          Real.sqrt_le_sqrt hLhalf
        have hsqrt_eq : Real.sqrt (L / 4) = Real.sqrt L / 2 := by
          rw [show L / 4 = L * (1 / 4) by ring, Real.sqrt_mul hLpos.le]
          norm_num <;> ring
        have hsqrt_half : Real.sqrt L / 2 ≤ Real.sqrt (Real.log Xr) := by
          rwa [← hsqrt_eq]
        have hexp_le : Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hsqrt_half hc0.le
          linarith
        have hXr0 : 0 ≤ Xr := le_trans (by norm_num : (0:ℝ) ≤ 2) hX2
        have he0 : 0 ≤ Real.exp (-c0 * Real.sqrt (Real.log Xr)) := Real.exp_pos _ |>.le
        have hKle : K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
          have hK := hKpK
          have hprod0 : 0 ≤ Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) := mul_nonneg hXr0 he0
          have h1 := mul_le_mul_of_nonneg_right hK hXr0
          have h2 := mul_le_mul_of_nonneg_right h1 he0
          have h3 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hKp0 hXr0)
          nlinarith [h2, h3]
        exact le_trans h1 hKle
      -- split off the primes dividing e
      have hsplit_sum : (∑ m ∈ Tq,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) =
          Fq - ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) := by
        rw [hFq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : Nat.Coprime m e <;> simp [hc]
      have hbadnorm : ‖∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)‖ ≤
          (e.primeFactors.card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc (∑ m ∈ Tq, ‖if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖)
            ≤ ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum
              intro m _
              by_cases hc : ¬ Nat.Coprime m e
              · rw [if_pos hc, if_pos hc]
                exact DirichletCharacter.norm_le_one p.2 _
              · rw [if_neg hc, if_neg hc]; simp
          _ = ((Tq.filter (fun m => ¬ Nat.Coprime m e)).card : ℝ) := by
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                Nat.cast_zero]
          _ ≤ (e.primeFactors.card : ℝ) := by
              have hsub : Tq.filter (fun m => ¬ Nat.Coprime m e) ⊆ e.primeFactors := by
                intro m hm
                rw [Finset.mem_filter] at hm
                have hmP : m.Prime := (Finset.mem_filter.mp hm.1).2
                have hnc : ¬ Nat.Coprime m e := hm.2
                have hmd : m ∣ e := by
                  by_contra h
                  exact hnc ((Nat.Prime.coprime_iff_not_dvd hmP).mpr h)
                exact Nat.mem_primeFactors.mpr ⟨hmP, hmd, by omega⟩
              exact_mod_cast Finset.card_le_card hsub
      have hinner_le : ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by
        rw [hsplit_sum]
        have htri := norm_sub_le Fq
          (∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0))
        exact htri.trans (add_le_add hpiq' hbadnorm)
      -- convert to the weighted bound with Xr = N / r
      calc ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          = ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by
              rw [hTq]
        _ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := hinner_le
        _ = Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by rw [hXr, hr]
    -- sum over the pairs and use the pi bound and the divisor count
    have hU_le : ‖U e p‖ ≤
        ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by
      simp only [hUdef]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q _
      by_cases hc : Nat.Coprime (q.1 * q.2) e
      · rw [if_pos hc]
        refine (norm_mul _ _).le.trans ?_
        have h1 : ‖p.2 ((q.1 * q.2 : ℕ) : ZMod p.1)‖ ≤ 1 :=
          DirichletCharacter.norm_le_one p.2 _
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [if_neg hc, norm_zero]
        exact norm_nonneg _
    have hsum_q : ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
        Kp * ((N : ℝ) * (1 + L) ^ 2) * Real.exp (-(c0 / 2) * Real.sqrt L) +
          ((P.card : ℝ) * (L / Real.log 2)) := by
      have h1 : ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ))
          = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          ring
      have hXsum : (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) ≤ (N : ℝ) * (1 + L) ^ 2 := by
        have hqle : ∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) ≤
            (N : ℝ) * ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro q _
          rw [Nat.cast_mul, one_div, div_eq_mul_inv]
        refine hqle.trans ?_
        apply mul_le_mul_of_nonneg_left _ hNpos.le
        have := sw349_pair_recip_sum_le_k7q2 hN4096 hi
        have hL' : (1 + L) ^ 2 = (1 + Real.log (N : ℝ)) ^ 2 := by rw [hL]
        rwa [hL']
      have hcard_e : (e.primeFactors.card : ℝ) ≤ L / Real.log 2 := by
        have h := sw349_card_primeFactors_le_log_k7q2 e he1
        have hloge : Real.log (e : ℝ) ≤ L := by
          have hepos : (0 : ℝ) < (e : ℝ) := by
            exact_mod_cast (show 0 < e by omega)
          rw [hL]
          apply Real.log_le_log hepos
          exact_mod_cast heN
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc (e.primeFactors.card : ℝ) ≤ Real.log (e : ℝ) / Real.log 2 := h
          _ ≤ L / Real.log 2 := div_le_div_of_nonneg_right hloge hl2.le
      calc ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          ≤ ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
                Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ)) :=
              Finset.sum_le_sum hq_bound
        _ = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := h1
        _ ≤ Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              ((N : ℝ) * (1 + L) ^ 2) +
            (P.card : ℝ) * (L / Real.log 2) := by
              apply add_le_add
              · apply mul_le_mul_of_nonneg_left hXsum (by positivity)
              · apply mul_le_mul_of_nonneg_left hcard_e (by positivity)
        _ = Kp * ((N : ℝ) * (1 + L) ^ 2) *
              Real.exp (-(c0 / 2) * Real.sqrt L) +
            (P.card : ℝ) * (L / Real.log 2) := by ring
    have hPcard : (P.card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) :=
      sw349_card_switchedPairs_le_k7q2 hN4096 hi
    have hU_final : ‖U e p‖ ≤
        Kp * ((N : ℝ) * (1 + L) ^ 2) * Real.exp (-(c0 / 2) * Real.sqrt L) +
          4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) := by
      refine hU_le.trans (hsum_q.trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hPcard
        (div_nonneg hLpos.le (Real.log_pos (by norm_num)).le))
    -- compare with Bsmall
    have hKpNle : Kp * ((N : ℝ) * (1 + L) ^ 2) *
        Real.exp (-(c0 / 2) * Real.sqrt L) =
        Kp * (N : ℝ) * (1 + L) ^ 2 * Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
    rw [hBsmalldef]
    linarith [hU_final, hKpNle]
  -- sum the small part
  have hPsmall_weight : (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) ≤ U0 := by
    let Q0 : ℕ := ⌊U0⌋₊
    have hQ0 : (Q0 : ℝ) ≤ U0 := Nat.floor_le hU0_nonneg
    have hsub : Psmall ⊆ LeanLab.PNTPort.BV.primSigma Q0 := by
      intro p hp
      have hpA : p ∈ PA := (Finset.mem_filter.mp hp).1
      have hpA' := Finset.mem_filter.mp hpA
      have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
      have hpnot : ¬ U0 < (p.1 : ℝ) := (Finset.mem_filter.mp hp).2
      have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
      have hp_le_floor : p.1 ≤ Q0 := Nat.le_floor hpU
      unfold LeanLab.PNTPort.BV.primSigma at hpIn ⊢
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpIn).1).1, hp_le_floor⟩,
        (Finset.mem_sigma.mp hpIn).2⟩
    have hsumQ := LeanLab.PNTPort.BV.sum_inv_totient_primSigma_le Q0
      (fun _ => True) (by norm_num : (0 : ℝ) ≤ 1)
    have hsumQ' : (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 : ℝ) / (p.1.totient : ℝ)) ≤
        (Q0 : ℝ) := by
      have h := hsumQ
      have hset : (LeanLab.PNTPort.BV.primSigma Q0).filter (fun _ => True) =
          LeanLab.PNTPort.BV.primSigma Q0 := by ext p; simp
      rw [hset] at h
      simpa using h
    calc (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)))
        ≤ ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 / (p.1.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ ≤ (Q0 : ℝ) := hsumQ'
      _ ≤ U0 := hQ0
  have hBsmall_nonneg : 0 ≤ Bsmall := by
    rw [hBsmalldef]
    positivity
  have hSmall : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Cfin * (N : ℝ) / L ^ 5 := by
    have hinner_bound : ∀ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
        ≤ (1 / (e.totient : ℝ)) * (U0 * Bsmall) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heN : e ≤ N := le_trans (Finset.mem_Icc.mp he).2 hDN
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      calc ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
          ≤ ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * Bsmall := by
            apply Finset.sum_le_sum
            intro p hp
            exact mul_le_mul_of_nonneg_left (hsmallpoint p hp e he1 heN)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) * Bsmall := by
            rw [← Finset.sum_mul]
        _ ≤ U0 * Bsmall := by
            apply mul_le_mul_of_nonneg_right hPsmall_weight hBsmall_nonneg
    have hsum_small_le : (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Ctot * (1 + L) * (U0 * Bsmall) := by
      calc (∑ e ∈ Finset.Icc 1 D,
            (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * (U0 * Bsmall) :=
            Finset.sum_le_sum hinner_bound
        _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) * (U0 * Bsmall) := by
            rw [← Finset.sum_mul]
        _ ≤ (Ctot * (1 + Real.log (D : ℝ))) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right (hsumtot D) (by positivity)
        _ ≤ (Ctot * (1 + L)) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (D : ℝ) ≤ 1 + L) hCtot.le
    refine hsum_small_le.trans ?_
    have hBsplit : Ctot * (1 + L) * (U0 * Bsmall) =
        Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
          Real.exp (-(c0 / 2) * Real.sqrt L))) +
        Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2))) := by
      rw [hBsmalldef]
      ring
    rw [hBsplit]
    have hterm_exp : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
          Real.exp (-(c0 / 2) * Real.sqrt L))) ≤ (Cfin / 2) * (N : ℝ) / L ^ 5 := by
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
        have h1 : 0 ≤ 1 + L := by linarith
        have p := pow_le_pow_left₀ h1 hL2 3
        nlinarith
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_pos : 0 < Real.exp (-(c0 / 2) * Real.sqrt L) := Real.exp_pos _
      have hcoef : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
            Real.exp (-(c0 / 2) * Real.sqrt L))) =
          Ctot * Kp * (N : ℝ) * U0 * (1 + L) ^ 3 *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
      rw [hcoef, hU0def]
      have hstep1 : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
            Real.exp (-(c0 / 2) * Real.sqrt L) ≤
          Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (8 * L ^ 3) *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
        have hnon : 0 ≤ Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
          have hK0' : 0 ≤ Kp := hKp0
          positivity
        have := mul_le_mul_of_nonneg_left hL3 hnon
        have heq : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
            Real.exp (-(c0 / 2) * Real.sqrt L) * (1 + L) ^ 3 =
            Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
              Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
        -- use direct nlinarith? simpler:
        calc Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
              Real.exp (-(c0 / 2) * Real.sqrt L)
            = (Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
                Real.exp (-(c0 / 2) * Real.sqrt L)) * (1 + L) ^ 3 := by ring
          _ ≤ (Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
                Real.exp (-(c0 / 2) * Real.sqrt L)) * (8 * L ^ 3) := this
          _ = _ := by ring
      have hstep2 : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (8 * L ^ 3) *
            Real.exp (-(c0 / 2) * Real.sqrt L) =
          (8 * Ctot * Kp / 262144) * (N : ℝ) * (L ^ 12 *
            Real.exp (-(c0 / 2) * Real.sqrt L)) := by ring
      have hstep3 : L ^ 12 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 / L ^ 5 := by
        have hL17 := hdec17
        have hL5pos : 0 < L ^ 5 := pow_pos hLpos 5
        rw [le_div_iff₀ hL5pos]
        have hmul : (L ^ 12 * Real.exp (-(c0 / 2) * Real.sqrt L)) * L ^ 5 =
            L ^ 17 * Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
        rw [hmul]
        exact hL17
      have hstep4 : (8 * Ctot * Kp / 262144) * (N : ℝ) * (L ^ 12 *
            Real.exp (-(c0 / 2) * Real.sqrt L)) ≤
          (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5) := by
        apply mul_le_mul_of_nonneg_left hstep3
        positivity
      have hstep5 : (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5) ≤
          (Cfin / 2) * (N : ℝ) / L ^ 5 := by
        have hcoefle : (8 * Ctot * Kp / 262144) ≤ Cfin / 2 := by
          have hCtp' : Ctot ≤ Ctp := hCtpC
          have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
          have hSnon : 0 ≤ Kp + Ctp + Cbp + 1 := by linarith
          have hKpS : Kp ≤ Kp + Ctp + Cbp + 1 := by linarith [hCtp0, hCbp0]
          have hCtpS : Ctp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0]
          have hprod : Kp * Ctp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
            have := mul_le_mul hKpS hCtpS hCtp0 hSnon
            nlinarith
          have hS24 : (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 :=
            pow_le_pow_right₀ hS1 (by norm_num : 2 ≤ 4)
          rw [hCfin]
          have hnum : 8 * Ctot * Kp / 262144 ≤ Ctp * Kp := by
            have hpos : 0 < Ctp * Kp + 1 := by nlinarith [hKp0,hCtp0]
            have h1 : 8 * Ctot * Kp / 262144 ≤ Ctot * Kp := by
              rw [div_le_iff₀ (by norm_num : (0:ℝ) < 262144)]
              have hCtpKp : 0 ≤ Ctot * Kp := mul_nonneg hCtot.le hKp0
              nlinarith
            have h2 : Ctot * Kp ≤ Ctp * Kp := by
              apply mul_le_mul_of_nonneg_right hCtp' hKp0
            linarith
          have h3 : Ctp * Kp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
            have := mul_le_mul hCtpS hKpS hKp0 hSnon
            nlinarith
          have h4 : (Kp + Ctp + Cbp + 1) ^ 2 ≤
              10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by
            have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
            have h10 : (1 : ℝ) ≤ 10 ^ 12 / 2 := by norm_num
            calc (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := hS24
              _ = 1 * (Kp + Ctp + Cbp + 1) ^ 4 := by ring
              _ ≤ (10 ^ 12 / 2) * (Kp + Ctp + Cbp + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right h10 hS4non
              _ = 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by ring
          linarith
        calc (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5)
            = (8 * Ctot * Kp / 262144) * ((N : ℝ) / L ^ 5) := by ring
          _ ≤ (Cfin / 2) * ((N : ℝ) / L ^ 5) := by
              apply mul_le_mul_of_nonneg_right hcoefle (by positivity)
          _ = (Cfin / 2) * (N : ℝ) / L ^ 5 := by ring
      linarith [hstep1, hstep2, hstep4]
    have hterm_poly : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
          (L / Real.log 2))) ≤ (Cfin / 2) * (N : ℝ) / L ^ 5 := by
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcoef : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L / Real.log 2))) =
          (4 * Ctot / Real.log 2) * (N : ℝ) ^ (5 / 6 : ℝ) * U0 * L * (1 + L) := by
        ring
      rw [hcoef, hU0def]
      have hstepL : L ^ 9 * L * (1 + L) ≤ 2 * L ^ 11 := by
        have : L ^ 9 * L = L ^ 10 := by ring
        rw [this]
        have h1 : L ^ 10 * (1 + L) ≤ L ^ 10 * (2 * L) := by
          apply mul_le_mul_of_nonneg_left hL2 (by positivity)
        calc L ^ 10 * (1 + L) ≤ L ^ 10 * (2 * L) := h1
          _ = 2 * L ^ 11 := by ring
      have hpoly_expr : (4 * Ctot / Real.log 2) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 / 262144) * L * (1 + L) =
          (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 * L * (1 + L)) := by
        field_simp <;> ring
      rw [hpoly_expr]
      have hstep1 : (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 * L * (1 + L)) ≤
          (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (2 * L ^ 11) := by
        apply mul_le_mul_of_nonneg_left hstepL
        positivity
      have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
        rw [← Real.rpow_add hNpos]
        norm_num
      have hstep2 : (N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11) ≤ 2 * ((N : ℝ) / L ^ 5) := by
        have hdiv1 : L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ 1 / L ^ 5 := by
          calc L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ L ^ 11 / L ^ 16 := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlog16
            _ = 1 / L ^ 5 := by
                field_simp <;> ring
        rw [hNpow]
        calc (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) * (2 * L ^ 11)
            = (N : ℝ) * (2 * (L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ))) := by
                field_simp <;> ring
          _ ≤ (N : ℝ) * (2 * (1 / L ^ 5)) := by
                apply mul_le_mul_of_nonneg_left _ hNpos.le
                apply mul_le_mul_of_nonneg_left hdiv1 (by norm_num)
          _ = 2 * ((N : ℝ) / L ^ 5) := by ring
      have hstep3 : (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (2 * L ^ 11) ≤
          (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) := by
        calc (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
              (2 * L ^ 11)
            = (4 * Ctot / (262144 * Real.log 2)) *
                ((N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11)) := by ring
          _ ≤ (4 * Ctot / (262144 * Real.log 2)) * (2 * ((N : ℝ) / L ^ 5)) := by
                apply mul_le_mul_of_nonneg_left hstep2; positivity
          _ = (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) := by ring
      have hstep4 : (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) ≤
          (Cfin / 2) * (N : ℝ) / L ^ 5 := by
        have hcoefle : (8 * Ctot / (262144 * Real.log 2)) ≤ Cfin / 2 := by
          have hCtp' : Ctot ≤ Ctp := hCtpC
          have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
          have hS4 : Kp + Ctp + Cbp + 1 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by
            have h := pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 4)
            simpa using h
          have hloghalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9
            linarith
          have h1 : 8 * Ctot / (262144 * Real.log 2) ≤ 16 * Ctot / 262144 := by
            have hden1 : (0 : ℝ) < 262144 * Real.log 2 := by positivity
            have hden2 : (131072 : ℝ) ≤ 262144 * Real.log 2 := by nlinarith
            have hle := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 * Ctot by positivity)
              (by norm_num : (0 : ℝ) < 131072) hden2
            calc 8 * Ctot / (262144 * Real.log 2)
                ≤ 8 * Ctot / 131072 := hle
              _ = 16 * Ctot / 262144 := by field_simp <;> ring
          have h2 : 16 * Ctot / 262144 ≤ Ctot := by
            rw [div_le_iff₀ (by norm_num : (0:ℝ) < 262144)]
            have hC0 : 0 ≤ Ctot := hCtot.le
            nlinarith
          have h3 : Ctot ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0, hCtp']
          rw [hCfin]
          have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
          have h4 : (Kp + Ctp + Cbp + 1) ^ 4 ≤
              10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by
            have h10 : (1 : ℝ) ≤ 10 ^ 12 / 2 := by norm_num
            calc (Kp + Ctp + Cbp + 1) ^ 4 = 1 * (Kp + Ctp + Cbp + 1) ^ 4 := by ring
              _ ≤ (10 ^ 12 / 2) * (Kp + Ctp + Cbp + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right h10 hS4non
              _ = 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by ring
          linarith
        calc (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5)
            ≤ (Cfin / 2) * ((N : ℝ) / L ^ 5) := by
              apply mul_le_mul_of_nonneg_right hcoefle (by positivity)
          _ = (Cfin / 2) * (N : ℝ) / L ^ 5 := by ring
      linarith [hstep1, hstep2, hstep3]
    have hsum2 := add_le_add hterm_exp hterm_poly
    have hEq2 : Cfin / 2 * (N : ℝ) / L ^ 5 + Cfin / 2 * (N : ℝ) / L ^ 5 =
        Cfin * (N : ℝ) / L ^ 5 := by ring
    exact le_trans hsum2 (le_of_eq hEq2)
  -- combine large and small
  have hcomb : Cfin * (N : ℝ) / L ^ 5 + Cfin * (N : ℝ) / L ^ 5 =
      (2 * Cfin) * (N : ℝ) / L ^ 5 := by ring
  exact le_trans (add_le_add hLarge hSmall) (le_of_eq hcomb)

private lemma sw349_log_pow_le_const_rpow_k7q2 (k : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ k ≤ c * x ^ r := by
  have hlo : (fun x : ℝ => Real.log x ^ ((k : ℝ))) =o[Filter.atTop]
      fun x : ℝ => x ^ r :=
    isLittleO_log_rpow_rpow_atTop (s := r) (k : ℝ) hr
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hlo.bound hc)
  refine ⟨max X1 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X1 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX1 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (k : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) r),
    Real.rpow_natCast] at h
  exact h

set_option maxHeartbeats 2000000 in
private lemma sw349_leaf_bound_k7q2 :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B⌉₊).filter
            (fun d => Squarefree d ∧ d.Coprime N),
          |(∑ q ∈ switchedPairs N i,
              (((Finset.range (N + 1)).filter
                (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
            (∑ q ∈ switchedPairs N i,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
              (d.totient : ℝ)|) ≤ η * Θ N := by
  classical
  obtain ⟨Cbad, hCbad, hbad⟩ := sw349_principal_bad_le_k7q2
  obtain ⟨Cnp, hCnp, N1np, hnp⟩ := sw349_nonprincipal_le_k7q2
  refine ⟨20, by norm_num, fun η hη => ?_⟩
  have htw : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  have hηt : 0 < η * LeanLab.ChenExplicit.twinC := mul_pos hη htw
  obtain ⟨Xlog, hXlog1, hXlog⟩ := sw349_log_pow_le_const_rpow_k7q2 20 (r := 1 / 2)
    (c := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Xp1, hXp11, hXp1⟩ := sw349_log_pow_le_const_rpow_k7q2 5 (r := 1 / 10)
    (c := η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) (by norm_num) (by positivity)
  obtain ⟨Xp2, hXp21, hXp2⟩ := sw349_log_pow_le_const_rpow_k7q2 5 (r := 1 / 6)
    (c := η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) (by norm_num) (by positivity)
  obtain ⟨XlogA, hXlogA⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (max 1 (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)))))
  let A1 : ℕ := Nat.ceil (max Xlog 1)
  let A2 : ℕ := Nat.ceil (max Xp1 1)
  let A3 : ℕ := Nat.ceil (max Xp2 1)
  let A4 : ℕ := Nat.ceil (max XlogA 1)
  let N0 : ℕ := max (max 4096 N1np) (max (max A1 A2) (max (max A3 A4) 4))
  refine ⟨N0, fun N hEven hN i hi => ?_⟩
  have hN' : max (max 4096 N1np) (max (max A1 A2) (max (max A3 A4) 4)) ≤ N := hN
  simp only [max_le_iff] at hN'
  obtain ⟨⟨hN4096, hNN1⟩, ⟨⟨hNA1, hNA2⟩, ⟨⟨hNA3, hNA4⟩, hN4⟩⟩⟩ := hN'
  have hN2 : 2 ≤ N := by omega
  have hN4' : 4 ≤ N := hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_k7q2 (by omega)
  set L : ℝ := Real.log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- threshold instances
  have hge_Xlog : max Xlog 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA1)
  have hlog20_half : L ^ 20 ≤ (1 / 2) * Real.sqrt (N : ℝ) := by
    have h := hXlog (N : ℝ) (le_trans (le_max_left _ _) hge_Xlog)
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hL, hsqrt]
    exact h
  have hge_Xp1 : max Xp1 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA2)
  have hP1 : L ^ 5 ≤ (η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h := hXp1 (N : ℝ) (le_trans (le_max_left _ _) hge_Xp1)
    rw [hL]
    exact h
  have hge_Xp2 : max Xp2 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA3)
  have hP2 : L ^ 5 ≤ (η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    have h := hXp2 (N : ℝ) (le_trans (le_max_left _ _) hge_Xp2)
    rw [hL]
    exact h
  have hge_XlogA : max XlogA 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA4)
  have hlogA_le : max 1 (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)) ≤ L := by
    have h := hXlogA (N : ℝ) (le_trans (le_max_left _ _) hge_XlogA)
    simpa [hL] using h
  -- D bounds
  set D : ℕ := ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊ with hDdef
  set V : ℝ := Real.sqrt (N : ℝ) / L ^ 20 with hV
  have hVeq : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ) = V := by
    rw [hV, Real.sqrt_eq_rpow, hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hD_eq : (D : ℝ) = (⌈V⌉₊ : ℝ) := by
    simp only [hDdef, hVeq]
  have hV2 : 2 ≤ V := by
    rw [hV]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 20)]
    nlinarith [hlog20_half]
  have hD2le : 2 ≤ D := by
    have hceil : V ≤ (⌈V⌉₊ : ℝ) := Nat.le_ceil V
    have h2 : (2 : ℝ) ≤ (D : ℝ) := by
      rw [hD_eq]; exact le_trans hV2 hceil
    exact_mod_cast h2
  have hDle2V : (D : ℝ) ≤ 2 * V := by
    have hlt : (⌈V⌉₊ : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith [hV2])
    have h1 : V + 1 ≤ 2 * V := by linarith
    linarith [hD_eq, hlt, h1]
  have hDle20 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ (20 : ℝ) := by
    calc (D : ℝ) ≤ 2 * V := hDle2V
      _ = 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)) := by rw [hVeq]
      _ = 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ (20 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          ring
  have hDN : D ≤ N := by
    have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4'
      nlinarith
    have hVle : V ≤ (N : ℝ) / 2 := by
      rw [hV]
      have hL20ge1 : 1 ≤ L ^ 20 := one_le_pow₀ hL1
      have hdiv : Real.sqrt (N : ℝ) / L ^ 20 ≤ Real.sqrt (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 20)]
        calc Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * 1 := by ring
          _ ≤ Real.sqrt (N : ℝ) * L ^ 20 :=
              mul_le_mul_of_nonneg_left hL20ge1 (Real.sqrt_nonneg _)
      linarith
    have hDle : (D : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      have hlt : (⌈V⌉₊ : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith [hV2])
      have h1 : V + 1 ≤ (N : ℝ) / 2 + 1 := by linarith
      linarith [hD_eq, hlt, h1]
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hleN : (N : ℝ) / 2 + 1 ≤ (N : ℝ) := by linarith
    have : (D : ℝ) ≤ (N : ℝ) := le_trans hDle hleN
    exact_mod_cast this
  have hD2sq : (D : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
    have h1 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have := hDle20
      have hL20ge1 : 1 ≤ (Real.log N : ℝ) ^ (20 : ℝ) := by
        rw [← hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact one_le_pow₀ hL1
      have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hdiv : 2 * Real.sqrt (N : ℝ) / (Real.log N : ℝ) ^ (20 : ℝ) ≤
          2 * Real.sqrt (N : ℝ) := by
        have hpos20 : (0 : ℝ) < (Real.log N : ℝ) ^ (20 : ℝ) :=
          lt_of_lt_of_le zero_lt_one hL20ge1
        rw [div_le_iff₀ hpos20]
        calc 2 * Real.sqrt (N : ℝ) = 2 * Real.sqrt (N : ℝ) * 1 := by ring
          _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log N : ℝ) ^ (20 : ℝ) :=
              mul_le_mul_of_nonneg_left hL20ge1 (by positivity)
      linarith
    have hsqN : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]
      ring
    calc (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * (N : ℝ) := hsqN
  -- the remainder is at most the sum over all d up to D
  set P : Finset (ℕ × ℕ) := switchedPairs N i with hPdef
  have hPpos : ∀ q ∈ P, 0 < q.1 * q.2 := by
    intro q hq
    rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
      ⟨hq1P, hq2P, -⟩
    exact Nat.mul_pos (by have := hq1P.two_le; omega)
      (by have := hq2P.two_le; omega)
  have hPle : ∀ q ∈ P, q.1 * q.2 ≤ N := by
    intro q hq
    rcases sw349_pair_props_k7q2 hN2 hi (hq : q ∈ switchedPairs N i) with
      ⟨-, -, -, -, -, -, -, -, -, -, -, hprodle⟩
    exact hprodle
  have hrem_le : (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊).filter
        (fun d => Squarefree d ∧ d.Coprime N),
      |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|)
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          |(∑ q ∈ P,
            (((Finset.range (N + 1)).filter
              (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
          (∑ q ∈ P,
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
            (d.totient : ℝ)| := by
    rw [hDdef]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨hdR, hsq, hcop⟩ := hd
      have hdlt : d < D := Finset.mem_range.mp hdR
      have hdne : d ≠ 0 := by
        intro h0
        subst h0
        exact not_squarefree_zero hsq
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩
    · intro d _ _; exact abs_nonneg _
  refine hrem_le.trans ?_
  have hsplit_Sd : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|)
      ≤ (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ q ∈ P,
              (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := by
    have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|
        ≤ (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ +
          (1 / (d.totient : ℝ)) *
            ∑ q ∈ P,
              (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
      intro d hd
      have hdI := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI.1).1
      haveI : NeZero d := ⟨by omega⟩
      have h := sw349_Sd_bound_k7q2 (N := N) (d := d) hdI.2 P hPpos hPle
      have hsumχ_inst : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => FunLike.toDecidableEq a b)
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
          = ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ := by
        refine sw349_sum_erase_univ_congr_inst_k7q2 (1 : DirichletCharacter ℂ d) _ _
          (fun χ : DirichletCharacter ℂ d =>
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      have h' : |(∑ q ∈ P,
            (((Finset.range (N + 1)).filter
              (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
          (∑ q ∈ P,
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
            (d.totient : ℝ)| ≤ (1 / (d.totient : ℝ)) *
            ((∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := by
        rw [← hsumχ_inst]
        exact h
      calc _ ≤ (1 / (d.totient : ℝ)) *
            ((∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := h'
        _ = _ := by rw [mul_add]
    calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          |(∑ q ∈ P, _) - (∑ q ∈ P, _) / (d.totient : ℝ)|)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            ((1 / (d.totient : ℝ)) *
              ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
                  (fun a b => Classical.propDecidable (a = b))
                  (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
                ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                  ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                    χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ +
            (1 / (d.totient : ℝ)) *
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib]
  refine hsplit_Sd.trans ?_
  have hnp_app := hnp (N := N) (D := D) (i := i) hNN1 hN4096 hD2le hDN hD2sq hDle20 hi
  have hbad_app := hbad (N := N) (D := D) (i := i) hN4096 hDN hi
  have hnp_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ Cnp * (N : ℝ) / L ^ 5 := by
    simpa [hL, hPdef] using hnp_app
  have hbad_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ Cbad * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) * (1 + L) ^ 3 := by
    simpa [hL, hPdef] using hbad_app
  refine (add_le_add hnp_app' hbad_app').trans ?_
  have hTheta_ge : LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2 ≤ Θ N := by
    unfold Θ CN
    have hodd := oddFactor_one_le N
    have h1 : LeanLab.ChenExplicit.twinC ≤ oddFactor N * LeanLab.ChenExplicit.twinC := by
      calc LeanLab.ChenExplicit.twinC = 1 * LeanLab.ChenExplicit.twinC := by ring
        _ ≤ oddFactor N * LeanLab.ChenExplicit.twinC :=
            mul_le_mul_of_nonneg_right hodd htw.le
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    rw [hL]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNpos.le)
      (by rw [← hL]; exact hL2pos.le)
  have hRHS : η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2) ≤ η * Θ N :=
    mul_le_mul_of_nonneg_left hTheta_ge hη.le
  have hNA1 : 3 * Cnp / (η * LeanLab.ChenExplicit.twinC) ≤ L := by
    have := le_trans (le_max_right _ _) hlogA_le
    exact this
  have h1le1 : Cnp * (N : ℝ) / L ^ 5 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hCnp_le : Cnp ≤ η * LeanLab.ChenExplicit.twinC * L ^ 3 / 3 := by
      have hLcube : L ≤ L ^ 3 := by
        have h := pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3)
        simpa using h
      have h1 : 3 * Cnp ≤ η * LeanLab.ChenExplicit.twinC * L := by
        have h := mul_le_mul_of_nonneg_left hNA1 hηt.le
        have hcancel : (η * LeanLab.ChenExplicit.twinC) *
            (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)) = 3 * Cnp := by
          field_simp <;> ring
        rwa [hcancel] at h
      have h2 := mul_le_mul_of_nonneg_left hLcube hηt.le
      have h3 := le_trans h1 h2
      linarith
    calc Cnp * (N : ℝ) / L ^ 5
        ≤ (η * LeanLab.ChenExplicit.twinC * L ^ 3 / 3) * (N : ℝ) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hCnp_le hNpos.le
      _ = (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
          field_simp <;> ring
  have htw_pos : 0 < η * LeanLab.ChenExplicit.twinC := hηt
  have h2le1 : Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
      have h1 : 1 + L ≤ 2 * L := by linarith
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L) h1 3
      calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := h
        _ = 8 * L ^ 3 := by ring
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hNpow10 : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hNpow910 : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hCbad0 : 0 < Cbad := hCbad
    have hN10_lower : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) ≤
        (N : ℝ) ^ (1 / 10 : ℝ) := by
      have hcpos : 0 < η * LeanLab.ChenExplicit.twinC / (24 * Cbad) := by positivity
      have h1 := hP1
      have h2 : (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 ≤
          (N : ℝ) ^ (1 / 10 : ℝ) := by
        calc (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5
            ≤ (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) *
                ((η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 10 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (N : ℝ) ^ (1 / 10 : ℝ) := by
              field_simp
      have heq : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) =
          (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 := by ring
      rwa [heq]
    have h1 : Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 ≤
        8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by
      have hnon : 0 ≤ Cbad * (N : ℝ) ^ (9 / 10 : ℝ) := mul_nonneg hCbad.le hNpow910
      have h := mul_le_mul_of_nonneg_left hL3 hnon
      calc Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3
          ≤ Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (8 * L ^ 3) := h
        _ = 8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by ring
    have h2 : (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 =
        (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) / L ^ 2 := by
      rw [← hNsplit]
    have h3 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 = 8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by
      field_simp <;> ring
    have h4 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 ≤ (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left hN10_lower hNpow910
    rw [h2]
    refine h1.trans (le_trans ?_ h4)
    rw [h3]
  have h3le1 : Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
      have h1 : 1 + L ≤ 2 * L := by linarith
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L) h1 3
      calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := h
        _ = 8 * L ^ 3 := by ring
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hNpow6 : (0 : ℝ) < (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hNpow56 : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hN6_lower : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) ≤
        (N : ℝ) ^ (1 / 6 : ℝ) := by
      have h2 : (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 ≤
          (N : ℝ) ^ (1 / 6 : ℝ) := by
        calc (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5
            ≤ (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) *
                ((η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 6 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hP2 (by positivity)
          _ = (N : ℝ) ^ (1 / 6 : ℝ) := by field_simp
      have heq : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) =
          (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 := by ring
      rwa [heq]
    have h1 : Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 ≤
        8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by
      have hnon : 0 ≤ Cbad * (N : ℝ) ^ (5 / 6 : ℝ) := mul_nonneg hCbad.le hNpow56
      have h := mul_le_mul_of_nonneg_left hL3 hnon
      calc Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3
          ≤ Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (8 * L ^ 3) := h
        _ = 8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by ring
    have h2 : (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 =
        (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) / L ^ 2 := by
      rw [← hNsplit]
    have h3 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 = 8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by
      field_simp <;> ring
    have h4 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 ≤ (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left hN6_lower hNpow56
    rw [h2]
    refine h1.trans (le_trans ?_ h4)
    rw [h3]
  calc Cnp * (N : ℝ) / L ^ 5 +
        Cbad * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) * (1 + L) ^ 3
      = Cnp * (N : ℝ) / L ^ 5 +
          Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 +
          Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 := by ring
    _ ≤ (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 +
          (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 +
          (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
        linarith [h1le1, h2le1, h3le1]
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2) := by ring
    _ ≤ η * Θ N := hRHS
/-- LEAF: Wu 2004 page 40, the remainder of the switched sequence is negligible by
the bilinear mean value theorem of Bombieri and Vinogradov type cited there, at
level square root N over log N to B. Class HARD. -/
theorem leaf_switched_remainder :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedRemainder N i B ≤ η * Θ N := by
  obtain ⟨B, hB, hR⟩ := sw349_leaf_bound_k7q2
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨N0, h0⟩ := hR η hη
  refine ⟨N0, fun N hEven hN i hi => ?_⟩
  have h := h0 N hEven hN i hi
  simpa [switchedRemainder] using h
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
