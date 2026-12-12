/-
P0044, Cai 2002, page 602, the condition (p, N) = 1 in L, against display 4.11 on page 603:
the LEAF leaf118TwoR_R3 of Split118SieveTwoRemainder.lean PROVED, as
leaf118TwoR_R3_split118S3 with the statement word for word. For a prime p ∣ N and a modulus d with
(d, N) = 1, each pair e, p maps to m = N - e p, a positive multiple of d p at most N^θ, and
p > N^{1/3}/2 since e < N^{2/3}; N has at most 2 log N prime factors and the sum of 1/d up to D
is at most 1 + log N. The bound comes out as 8 N^{2/3} log² N.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRemainder
import LeanLab.Cai2002.Split118SieveTwoHuxley

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Every e in E is below N^2/3 once N is at least 2^20, the step heN in
Split118SieveTwoHuxley.lean, page 602. -/
theorem e_lt_two_thirds_S3 (N : ℕ) (hN : 2 ^ 20 ≤ N) (e : ℕ) (he : e ∈ caiE118Two N) :
    (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  have hNnat : (1 : ℕ) ≤ N := le_trans (by norm_num : 1 ≤ 2 ^ 20) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1pos
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  rw [z2] at hp1lt
  have hp1_lt_third : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_lt_of_le hp1lt
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3.29 : ℝ) ≤ 1 / 3))
  have hmul : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (4 / 3 : ℝ) := by
    have hlt : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right hp1_lt_third hNpos
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      norm_num
    exact hlt.trans_eq hpow
  have hhalf : (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) =
      ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / p1 := div_nonneg hNpos.le hp1R.le
    have hsq : ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = p1 := by
      rw [← Real.rpow_mul hp1R.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : ((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1) = (p1 : ℝ) * (N : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hp1R.ne']
    calc (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ))
        = ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hp1R.le _) hnn]
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hprod]
  have heN : (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    calc (e : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by rw [heq, Nat.cast_mul]
      _ < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hp2ub hp1R
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
      _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (mul_nonneg hp1R.le hNpos.le) hmul (by norm_num)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow
  exact heN

/-- For N at least 2^20, three times N^0.95 is at most 2 N. -/
theorem three_rpow_le_S3 (N : ℕ) (hN : 2 ^ 20 ≤ N) :
    3 * (N : ℝ) ^ (0.95 : ℝ) ≤ 2 * (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (20 : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one]
  have h120 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (0.95 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
  have hp : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
  have : 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ N := by
    calc 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
          nlinarith
      _ = N := hsplit.symm
  linarith

/-- Cai 2002 page 603, display 4.10, the term R2 for a fixed modulus d: for d coprime
to N, the pairs e p with p a prime divisor of N, N - N^0.95 < e p < N and d dividing N - e p
have N - e p a positive multiple of d p below N^0.95, and p exceeds N^1/3 over 2 since
e is below N^2/3; so each prime divisor p of N contributes at most 2 N^2/3 over d pairs.
Proved. -/
theorem leaf118TwoR_R3_perd_prime :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d → Nat.Coprime d N →
      ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) ≤
        (N.primeFactors.card : ℝ) * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d) := by
  classical
  refine ⟨2 ^ 20, fun N hN d hd hcop => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 := three_rpow_le_S3 N hN
  set X := (N : ℝ) ^ (0.95 : ℝ) with hX
  set A := (N : ℝ) ^ (2 / 3 : ℝ) with hA
  set K := ⌊X⌋₊ with hK
  set P : Finset ℕ := N.primeFactors.filter (fun p : ℕ => X ≤ 2 * A * (p : ℝ)) with hP
  set S := (caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2) with hS
  have hsub : S ⊆ P.biUnion (fun p : ℕ => ((Finset.Ioc 0 K).filter (fun m : ℕ => d * p ∣ m)).image
      (fun m : ℕ => ((N - m) / p, p))) := by
    intro b hb
    obtain ⟨e, p⟩ := b
    rw [hS, Finset.mem_filter, Finset.mem_product] at hb
    obtain ⟨⟨he, _⟩, hp, hnc, hlow, hlt, hdvd⟩ := hb
    simp only at he hp hnc hlow hlt hdvd
    have hpN : p ∣ N := by
      by_contra h
      exact hnc ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have heA := e_lt_two_thirds_S3 N hN e he
    have hle : e * p ≤ N := hlt.le
    have hcast : ((N - e * p : ℕ) : ℝ) = (N : ℝ) - ((e * p : ℕ) : ℝ) := Nat.cast_sub hle
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hP, Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hp, hpN, by omega⟩, ?_⟩
      have h1 : ((e * p : ℕ) : ℝ) = (e : ℝ) * p := by push_cast; ring
      have h2 : (e : ℝ) * p < A * p := mul_lt_mul_of_pos_right heA hpR
      rw [h1] at hlow
      linarith
    · rw [Finset.mem_image]
      refine ⟨N - e * p, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · apply Nat.le_floor
          rw [hcast]
          linarith
        · have hcp : Nat.Coprime d p := Nat.Coprime.coprime_dvd_right hpN hcop
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp hdvd
            (Nat.dvd_sub hpN (dvd_mul_left p e))
      · have : N - (N - e * p) = e * p := Nat.sub_sub_self hle
        rw [this, Nat.mul_div_cancel e hp.pos]
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ P, (((K / (d * p) : ℕ)) : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := P) (t := fun p : ℕ => ((Finset.Ioc 0 K).filter
      (fun m : ℕ => d * p ∣ m)).image (fun m : ℕ => ((N - m) / p, p)))
    have h3 : ∑ p ∈ P, (((Finset.Ioc 0 K).filter (fun m => d * p ∣ m)).image
        (fun m => ((N - m) / p, p))).card ≤ ∑ p ∈ P, K / (d * p) := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      exact Finset.card_image_le
    have h4 := le_trans h1 (le_trans h2 h3)
    exact_mod_cast h4
  refine le_trans hcard ?_
  have hterm : ∀ p ∈ P, ((K / (d * p) : ℕ) : ℝ) ≤ 2 * A / d := by
    intro p hp
    rw [hP, Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, _, _⟩, hXp⟩ := hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hX0 : 0 ≤ X := Real.rpow_nonneg hNpos.le _
    have hKX : (K : ℝ) ≤ X := Nat.floor_le hX0
    calc ((K / (d * p) : ℕ) : ℝ) ≤ (K : ℝ) / ((d * p : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ X / ((d : ℝ) * p) := by
          push_cast
          exact div_le_div_of_nonneg_right hKX (by positivity)
      _ ≤ 2 * A / d := by
          rw [div_le_div_iff₀ (by positivity) hdR]
          nlinarith
  calc ∑ p ∈ P, (((K / (d * p) : ℕ)) : ℝ) ≤ ∑ _p ∈ P, 2 * A / d := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * (2 * A / d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N.primeFactors.card : ℝ) * (2 * A / d) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast Finset.card_filter_le _ _
        · positivity

/-- The number of distinct prime factors of N is at most 2 log N, for N at least 1. -/
theorem card_primeFactors_le_two_log_S3 (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    have := Finset.pow_card_le_prod N.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa using this
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h3 : ((2 : ℝ) ^ N.primeFactors.card) ≤ N := by exact_mod_cast le_trans h1 h2
  have h4 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hc : (0 : ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

/-- The per modulus bound: from leaf118TwoR_R3_perd_prime and the bound on the number of
prime factors. -/
theorem leaf118TwoR_R3_perd :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d → Nat.Coprime d N →
      ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) ≤
        4 * Real.log N * (N : ℝ) ^ (2 / 3 : ℝ) / d := by
  obtain ⟨N0, h0⟩ := leaf118TwoR_R3_perd_prime
  refine ⟨max N0 1, fun N hN d hd hcop => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  refine le_trans (h0 N hN0 d hd hcop) ?_
  have hw := card_primeFactors_le_two_log_S3 N hN1
  have hq : 0 ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) / d :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)
  calc (N.primeFactors.card : ℝ) * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d)
      ≤ 2 * Real.log N * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d) := mul_le_mul_of_nonneg_right hw hq
    _ = 4 * Real.log N * (N : ℝ) ^ (2 / 3 : ℝ) / d := by ring

/-- The harmonic sum over 1 to n is at most 1 plus log n, in real form. -/
theorem sum_Icc_inv_le_one_add_log_S3 (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  have : (∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d) = ((∑ i ∈ Finset.Icc 1 n, ((i : ℚ))⁻¹ : ℚ) : ℝ) := by
    push_cast
    simp [one_div]
  rw [this]
  exact h

/-- Page 603, display 4.10: the exact statement of leaf118TwoR_R3 in
Split118SieveTwoRemainder.lean, from leaf118TwoR_R3_perd and the harmonic bound.
Fully proved. -/
theorem leaf118TwoR_R3_split118S3 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  obtain ⟨N0, h0⟩ := leaf118TwoR_R3_perd
  refine ⟨8, max N0 3, fun N _ hN => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hL
  set A := (N : ℝ) ^ (2 / 3 : ℝ) with hA
  set M := ⌊caiD118Two N 0.95 B⌋₊ with hM
  have hApos : 0 ≤ A := Real.rpow_nonneg (by linarith) _
  have hc : 0 ≤ 4 * L * A := by positivity
  have step1 := Finset.sum_le_sum (s := (Finset.Icc 1 M).filter
      (fun d => Squarefree d ∧ Nat.Coprime d N))
    (fun d hd => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      exact h0 N hN0 d hd.1.1 hd.2.2)
  refine le_trans step1 ?_
  have step2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
      4 * L * A / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 M, 4 * L * A / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => div_nonneg hc (Nat.cast_nonneg _))
  refine le_trans step2 ?_
  have step3 : ∑ d ∈ Finset.Icc 1 M, 4 * L * A / (d : ℝ) =
      4 * L * A * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d := by
    rw [Finset.mul_sum]
    congr 1
    ext d
    ring
  rw [step3]
  have hH := sum_Icc_inv_le_one_add_log_S3 M
  have hDle : caiD118Two N 0.95 B ≤ N := by
    unfold caiD118Two
    have hB1 : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
    have hpow : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := Real.rpow_one _
    exact le_trans (div_le_self (Real.rpow_nonneg (by linarith) _) hB1) hpow
  have hMN : M ≤ N := Nat.floor_le_of_le hDle
  have hlogM : Real.log M ≤ L := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]; simp; linarith
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hMN)
  have hAB : A ≤ (N : ℝ) ^ (10 / 11 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsum : ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d ≤ 2 * L := by linarith
  calc 4 * L * A * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d ≤ 4 * L * A * (2 * L) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = 8 * (A * L ^ 2) := by ring
    _ ≤ 8 * ((N : ℝ) ^ (10 / 11 : ℝ) * L ^ 2) := by
        have : 0 ≤ L ^ 2 := sq_nonneg _
        nlinarith

end LeanLab.Cai2002
