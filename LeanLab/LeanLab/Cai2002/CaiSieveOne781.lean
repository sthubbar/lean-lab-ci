/-
Cai 2002 page 602 display 4.7. The first weighted upper term uses the
uniform reciprocal totient dimension and the existing remainder bound.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.CaiFiniteSieve781
import LeanLab.Cai2002.Decomp337a

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- Cai page 602 display 4.7, with its exact finite support and coefficient.
The logarithmic sieve error is uniformly small on the q-dependent range. -/
theorem cai_sieve_one_jr781 :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S1 N 0.95 : ℝ) ≤
        18.7347 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  classical
  apply sieve_upper_of_limit337 (fun N => (S1 N 0.95 : ℝ)) sieveOnePrimeSum337
    sieveOneCoefficient337 18.7347
  · have h : sieveOneCoefficient337 ≤ 18.73465 := eq47_margin118
    linarith
  · exact leaf337_one_prime_sum
  intro δ hδ
  obtain ⟨ε, hε, _, hmainε⟩ := leaf337_one_main_term (δ / 3) (by positivity)
  obtain ⟨E, _, hE, _, hfinite⟩ := cai_finite_jr781
  obtain ⟨M, hM0, hM⟩ := upper_phi_bound337 ε hε.le
  have hk : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨B, hB, nR, hR⟩ := sieve_one_recenter_small337 (δ / 3) (by positivity)
  obtain ⟨nM, hmain⟩ := hmainε B 1 hk
  obtain ⟨nP, hP⟩ := upper_q_param_range337 B 1 hk
  obtain ⟨nD, hD⟩ := sieve_one_mass_small337 (δ / 3 / (M + 1)) (by positivity)
  have hzTop : Tendsto z1 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp tendsto_natCast_atTop_atTop
  have hz := hzTop.eventually (eventually_ge_atTop (2 : ℝ))
  let reserve := ε * 106 * exp 2 * (exp (-5) / 2)
  have hreserve : 0 < reserve := by dsimp [reserve]; positivity
  have hsmall := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    (tendsto_log_atTop.comp hzTop)).const_mul E
  simp only [mul_zero] at hsmall
  have hevent := hsmall.eventually ((eventually_lt_nhds hreserve).mono fun _ h => h.le)
  have hweight (s : ℝ) (hs : s ∈ Set.Icc (1.8 : ℝ) 4.3) :
      exp (-5) / 2 ≤ LeanLab.ChenExplicit.hSieve s := by
    have h5 : s ≤ 5 := by linarith [hs.2]
    have he : exp (-5) ≤ exp (-s) := exp_le_exp.mpr (by linarith)
    unfold LeanLab.ChenExplicit.hSieve
    split_ifs
    · exact (div_le_self (exp_nonneg _) (by norm_num)).trans
        (exp_le_exp.mpr (by norm_num))
    · linarith [exp_nonneg (-5)]
    · have hs0 : 0 < s := by linarith [hs.1]
      have hd := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hs0).mpr
        (show (3 : ℝ) * s ≤ 3 * 5 by linarith)
      simpa only [div_eq_mul_inv, mul_assoc] using
        (show exp (-5) / 2 ≤ 3 / s * exp (-s) from
          (show exp (-5) / 2 ≤ 3 / 5 * exp (-5) by linarith [exp_nonneg (-5)]).trans
            (mul_le_mul hd he (exp_nonneg _) (by positivity)))
  suffices hall : ∀ᶠ N : ℕ in atTop, Even N →
      (S1 N 0.95 : ℝ) ≤ (sieveOnePrimeSum337 N + δ) *
        (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) by
    obtain ⟨n, hn⟩ := eventually_atTop.mp hall
    exact ⟨n, fun N he hN => hn N hN he⟩
  filter_upwards [hz, hevent, eventually_ge_atTop nR, eventually_ge_atTop nM,
    eventually_ge_atTop nP, eventually_ge_atTop nD, eventually_ge_atTop (2 : ℕ)]
    with N hzN heN hNR hNM hNP hND hN2
  intro he
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hz1 : 1 < z1 N := by
    unfold z1
    exact one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (by norm_num)
  have hK : 0 < C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 := leaf118_scale_pos N hN2
  obtain ⟨hV0, hV1⟩ := caiV337_bounds N he
  let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
    {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
  let f : ℕ × ℕ → ℝ := fun b =>
    |((((caiSequence118 N).filter (fun a => b.1 ∣ a)).filter (fun a => b.2 ∣ a)).card : ℝ) -
      (((caiSequence118 N).filter (fun a => b.1 ∣ a)).card : ℝ) * caiDensity118 b.2|
  let Rq : ℕ → ℝ := fun q => ∑ d ∈ PP.divisors.filter
      (fun d : ℕ => (d : ℝ) < upperLevel337 N B 1 q), f (q, d)
  have hper : ∀ q ∈ Q1 N, ((Asift N 0.95 q).card : ℝ) ≤
      upperPhi337 ε (upperParam337 N B 1 q) *
          (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N +
        M * caiRemainder337 N q + Rq q := by
    intro q hq
    have hqprime : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hqp : (0 : ℝ) < q := by exact_mod_cast hqprime.pos
    have hrange := hP N hNP q hq
    have hDpos : 0 < upperLevel337 N B 1 q := by
      unfold upperLevel337
      exact div_pos (div_pos (rpow_pos_of_pos hNp _) (rpow_pos_of_pos hLp _)) (mul_pos hk hqp)
    have hlev : z1 N ≤ upperLevel337 N B 1 q := by
      have h1 : 1 ≤ upperParam337 N B 1 q := by linarith [hrange.1]
      unfold upperParam337 at h1
      have hlz : 0 < log (z1 N) := log_pos hz1
      rw [le_div_iff₀ hlz, one_mul] at h1
      exact (log_le_log_iff (by linarith) hDpos).mp h1
    have hlev5 : upperLevel337 N B 1 q ≤ (z1 N) ^ 5 := by
      have hlz := log_pos hz1
      have h1 : upperParam337 N B 1 q ≤ 5 := by linarith [hrange.2]
      unfold upperParam337 at h1
      rw [div_le_iff₀ hlz] at h1
      apply (log_le_log_iff hDpos (pow_pos (by linarith) _)).mp
      simpa only [log_pow, Nat.cast_ofNat] using h1
    have hu := (hfinite N he hzN q (upperLevel337 N B 1 q)).1 hlev hlev5
    have hlog := log_le_log (show 0 < z1 N by linarith) hlev
    have hsmall' : E * log (upperLevel337 N B 1 q) ^ (-(1 / 3 : ℝ)) ≤ reserve :=
      (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (log_pos hz1) hlog (by norm_num)) hE.le).trans heN
    have hcoef : sieveUpper306 (upperParam337 N B 1 q) +
        E * log (upperLevel337 N B 1 q) ^ (-(1 / 3 : ℝ)) ≤
          upperPhi337 ε (upperParam337 N B 1 q) := by
      exact add_le_add_right
        (hsmall'.trans (mul_le_mul_of_nonneg_left (hweight _ hrange) (by positivity))) _
    obtain ⟨hφ0, hφM⟩ := hM _ hrange
    have hr : (((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) ≤
        ((caiSequence118 N).card : ℝ) * caiDensity118 q + caiRemainder337 N q := by
      unfold caiRemainder337
      have := le_abs_self ((((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 q)
      linarith
    have hφV : upperPhi337 ε (upperParam337 N B 1 q) * caiV337 N ≤ M := by nlinarith
    have hrem0 : 0 ≤ caiRemainder337 N q := abs_nonneg _
    let mass : ℝ := ((caiSequence118 N).filter (fun a => q ∣ a)).card
    have huRaw : ((Asift N 0.95 q).card : ℝ) ≤
        (sieveUpper306 (upperParam337 N B 1 q) +
          E * log (upperLevel337 N B 1 q) ^ (-(1 / 3 : ℝ))) * mass * caiV337 N + Rq q := hu
    have hm0 : 0 ≤ mass := Nat.cast_nonneg _
    change mass ≤ _ at hr
    have hu' := huRaw.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hm0)
        hV0.le) (Rq q))
    nlinarith only [hu', mul_le_mul_of_nonneg_left hr (mul_nonneg hφ0 hV0.le),
      mul_le_mul_of_nonneg_right hφV hrem0]
  have hsum : (S1 N 0.95 : ℝ) ≤ ∑ q ∈ Q1 N,
      (upperPhi337 ε (upperParam337 N B 1 q) *
          (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N +
        M * caiRemainder337 N q + Rq q) := by
    unfold S1
    push_cast
    exact Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- the recentered remainder
  let T : Finset (ℕ × ℕ) := ((Q1 N) ×ˢ PP.divisors).filter
    (fun b : ℕ × ℕ => (b.2 : ℝ) < upperLevel337 N B 1 b.1)
  have hT : ∑ q ∈ Q1 N, Rq q = ∑ b ∈ T, f b := by
    simp only [T, Rq, Finset.sum_filter, Finset.sum_product]
  have hcN : N.Coprime PP := Nat.coprime_prod_right_iff.mpr (fun p hp => by
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
    exact hp.2.2.symm)
  have hRT := hR N hNR (z1 N) T (by
    intro b hb
    obtain ⟨hbprod, hblt⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hbprod
    obtain ⟨_, hprime, hqlo, _, hcop⟩ :=
      (show b.1 < N + 1 ∧ b.1.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧
          b.1.Coprime N from by simpa only [Q1, mem_filter, mem_range] using hb1)
    have hd0 := Nat.pos_of_mem_divisors hb2
    have hdvd := (Nat.mem_divisors.mp hb2).1
    refine ⟨hprime, hqlo, hd0, ?_, ?_, ?_⟩
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpPP := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpPP
      simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter,
        Finset.mem_range] at hr
      have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hr.2.1).mp hpr
      have hrlt : r < ⌈z1 N⌉₊ := hr.1
      rw [hreq]
      exact Nat.lt_ceil.mp hrlt
    · apply Nat.le_floor
      push_cast
      apply level_cut337 N hN2 B 1 hB.le hk b.1 hprime.pos
      exact hblt.le.trans_eq (one_mul _).symm
    · exact Nat.Coprime.mul_right hcop.symm (hcN.coprime_dvd_right hdvd))
  have hRsum : ∑ q ∈ Q1 N, Rq q ≤ δ / 3 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    rw [hT]
    exact hRT
  have hmainN := hmain N he hNM
  have hDN := hD N hND
  have hfrac : M * (δ / 3 / (M + 1)) ≤ δ / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hMY : M * ∑ q ∈ Q1 N, caiRemainder337 N q ≤
      δ / 3 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    calc M * ∑ q ∈ Q1 N, caiRemainder337 N q ≤
          M * (δ / 3 / (M + 1) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2)) :=
        mul_le_mul_of_nonneg_left hDN hM0
      _ = (M * (δ / 3 / (M + 1))) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hK.le
  nlinarith [hsum, hmainN, hRsum, hMY]

end LeanLab.Cai2002
