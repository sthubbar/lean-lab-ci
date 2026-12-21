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
