/-
P0044, Cai 2002, pages 603 to 604, display 4.13: the split of the LEAF leaf118TwoH_prime_sum of
Split118SieveTwoHuxley.lean. The paper passes from the sum over e in E of the Li increments, by
Huxley's prime number theorem in short intervals and integration by parts, through three displays:
  X = (1 + o(1)) times the sum over e in E of N^θ / (e log((N - N^θ)/e)),
    = (1 + o(1)) N^θ times the double sum over primes N^{1/11} ≤ p1 < N^{1/3.29} ≤ p2 < (N/p1)^{1/2}
      of 1 / (p1 p2 log(N/(p1 p2))),
    = (1 + o(1)) N^θ times the double integral of dt/(t log t) du/(u log u log(N/(t u))),
    = (1 + o(1)) N^θ / log N times the integral from 2.29 to 10 of log(2.29 - 3.29/(s + 1))/s ds.
Here the middle step, the double sum to the double integral by the prime number theorem, is split into `leaf118TwoH_pnt_inner` and
`leaf118TwoH_pnt_outer`, both PROVED here from the generic LEAF `leaf118TwoH_pnt_weighted` of
Split118SieveTwoHuxleyPNTWeighted.lean, assembled as `leaf118TwoH_pnt_pairs_integral`, the step from the sum over e to the double sum is
`leaf118TwoH_e_to_pairs`, PROVED here, and the evaluation of the double integral is the calculus
identity `leaf118TwoH_calculus`, PROVED here. The assembly of `leaf118TwoH_prime_sum` from these is proved here.
AI wrote the Lean code, Claude, burst-20261210, session S4. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoHuxleyEndpoint
import LeanLab.Cai2002.Split118SieveTwoHuxleyPNTWeighted

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- product of the two primes is below N^{2/3}. -/
theorem prod_lt_118E2P (N : ℕ) (hN : 1 ≤ N) (p1 p2 : ℕ) (hp1 : p1.Prime)
    (hp1lt : (p1 : ℝ) < z2 N) (hp2ub : (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :
    ((p1 : ℝ) * p2) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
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
  have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  calc (p1 : ℝ) * (p2 : ℝ)
      < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hp2ub hp1R
    _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
    _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (mul_nonneg hp1R.le hNpos.le) hmul (by norm_num)
    _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow

/-- termwise comparison. -/
theorem termwise_118E2P (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN2 : 2 ^ 20 ≤ N)
    (hNe : Real.exp (3 * (1 + δ) / δ) ≤ N) (e : ℕ) (he : 0 < e)
    (h2 : 2 ≤ ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) (heN : (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) :
    (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
      (1 + δ) * ((N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℕ) ≤ N := le_trans (by norm_num) hN2
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hθpos : (0 : ℝ) < (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    exact_mod_cast hN2
  -- x = N^{-0.05} ≤ 1/2, i.e. N^0.95 ≤ N/2
  have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (20 : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one]
  have h120 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (19 / 20 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
  have h95 : (0.95 : ℝ) = 19 / 20 := by norm_num
  rw [h95] at hθpos h2 ⊢
  set T := (N : ℝ) ^ (19 / 20 : ℝ) with hT
  have hT2 : 2 * T ≤ (N : ℝ) := by
    rw [hsplit]
    nlinarith
  have hx : T / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  -- logs
  have hlogN : 3 * (1 + δ) / δ ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hNe
    rwa [Real.log_exp] at this
  have hloge : Real.log e < (2 / 3) * Real.log N := by
    have := Real.log_lt_log heR heN
    rwa [Real.log_rpow hNpos] at this
  set L := Real.log ((N : ℝ) / e) with hL
  have hL' : L = Real.log N - Real.log e := Real.log_div hNpos.ne' heR.ne'
  have hLge : (1 + δ) / δ ≤ L := by
    have : (1 / 3) * Real.log N ≤ L := by rw [hL']; linarith
    have h3 : (1 + δ) / δ = (1 / 3) * (3 * (1 + δ) / δ) := by ring
    rw [h3]
    linarith
  have hLpos : 0 < L := by
    have : 0 < (1 + δ) / δ := by positivity
    linarith
  have hM : Real.log (((N : ℝ) - T) / e) = L + Real.log (1 - T / N) := by
    have h1 : ((N : ℝ) - T) / e = ((N : ℝ) / e) * (1 - T / N) := by
      field_simp
    have hpos1 : 0 < 1 - T / (N : ℝ) := by linarith
    rw [h1, Real.log_mul (by positivity) hpos1.ne']
  have hlog1 : -1 ≤ Real.log (1 - T / N) := by
    have hpos1 : 0 < 1 - T / (N : ℝ) := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
    rw [Real.log_inv] at h
    have hinv : (1 - T / (N : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos1 (by norm_num)]
      linarith
    linarith
  have hMpos : 0 < Real.log (((N : ℝ) - T) / e) := Real.log_pos (by linarith)
  have hkey : L ≤ (1 + δ) * Real.log (((N : ℝ) - T) / e) := by
    rw [hM]
    have : (1 + δ) / δ * δ = 1 + δ := by field_simp
    nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (e : ℝ) * L ≤ (e : ℝ) * ((1 + δ) * Real.log (((N : ℝ) - T) / e)) :=
    mul_le_mul_of_nonneg_left hkey heR.le
  nlinarith [mul_le_mul_of_nonneg_left this hθpos.le]

/-- Cai 2002 page 603, first equality of display 4.13: the sum over e in E of
N^θ / (e log((N - N^θ)/e)) is at most 1 + δ times N^θ times the double sum over the primes
N^{1/11} ≤ p1 < N^{1/3.29} ≤ p2 < (N/p1)^{1/2} of 1 / (p1 p2 log(N/(p1 p2))). Each e in E is
p1 p2 for one such pair, the condition (p1 p2, N) = 1 is dropped, and log((N - N^θ)/e) differs from
log(N/e) by a relative error that tends to 0 since e < N^{2/3}. Proved in burst-20261210 S4,
formerly a MEDIUM LEAF. -/
theorem leaf118TwoH_e_to_pairs (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ) * (N : ℝ) ^ (0.95 : ℝ) *
          ∑ b ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b =>
              b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
                (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)),
            1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2))) := by
  obtain ⟨N1, hN1⟩ := leaf118TwoH_endpoint
  refine ⟨max N1 (max (2 ^ 20) ⌈Real.exp (3 * (1 + δ) / δ)⌉₊), fun N hN => ?_⟩
  have hNa : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNb : 2 ^ 20 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNc : Real.exp (3 * (1 + δ) / δ) ≤ N :=
    le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hN1R : (1 : ℝ) ≤ N := by
    have : (1 : ℕ) ≤ N := le_trans (by norm_num) hNb
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  classical
  set P := ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b : ℕ × ℕ =>
              b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
                (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)) with hP
  -- E bound
  have hEe : ∀ e ∈ caiE118Two N, e < N + 1 ∧
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ e = p1 * p2 ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N ∧
        z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) ∧ p1 < N + 1 ∧ p2 < N + 1 := by
    intro e he
    simp only [caiE118Two, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨hlt, p1, hp1r, p2, hp2r, hp1, hp2, heq, a, b, c, d, _⟩ := he
    exact ⟨hlt, p1, p2, hp1, hp2, heq, a, b, c, d, hp1r, hp2r⟩
  have hsub : caiE118Two N ⊆ P.image (fun b => b.1 * b.2) := by
    intro e he
    obtain ⟨_, p1, p2, hp1, hp2, heq, a, b, c, d, hp1r, hp2r⟩ := hEe e he
    rw [Finset.mem_image]
    refine ⟨(p1, p2), ?_, heq.symm⟩
    rw [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨hp1r, hp2r⟩, hp1, hp2, a, b, c, d⟩
  -- positivity of the target function on the image
  set h : ℕ → ℝ := fun e => (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log ((N : ℝ) / e)) with hh
  have hnnimg : ∀ u ∈ P.image (fun b : ℕ × ℕ => b.1 * b.2), 0 ≤ h u := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    rw [hP, Finset.mem_filter] at hb
    obtain ⟨_, hp1, hp2, _, hlt1, _, hub⟩ := hb
    have hlt := prod_lt_118E2P N (by exact_mod_cast hN1R) b.1 b.2 hp1 hlt1 hub
    have hp1R : (0 : ℝ) < b.1 := by exact_mod_cast hp1.pos
    have hp2R : (0 : ℝ) < b.2 := by exact_mod_cast hp2.pos
    have hlog : 0 < Real.log ((N : ℝ) / ((b.1 * b.2 : ℕ) : ℝ)) := by
      apply Real.log_pos
      push_cast
      rw [lt_div_iff₀ (by positivity)]
      have : (N : ℝ) ^ (2 / 3 : ℝ) ≤ N := by
        calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
          _ = N := Real.rpow_one _
      linarith
    simp only [hh]
    positivity
  have hstep1 : ∑ e ∈ caiE118Two N, h e ≤ ∑ b ∈ P, h (b.1 * b.2) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnnimg u hu))
      (Finset.sum_image_le_of_nonneg hnnimg)
  have hterm : ∀ e ∈ caiE118Two N,
      (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ) * h e := by
    intro e he
    obtain ⟨hepos, h2⟩ := hN1 N hNa e he
    obtain ⟨_, p1, p2, hp1, hp2, heq, a, b, c, d, hp1r, hp2r⟩ := hEe e he
    have hlt := prod_lt_118E2P N (by exact_mod_cast hN1R) p1 p2 hp1 b d
    have heN : (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [heq]; push_cast; exact hlt
    exact termwise_118E2P δ hδ N hNb hNc e hepos h2 heN
  calc ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
      ≤ ∑ e ∈ caiE118Two N, (1 + δ) * h e := Finset.sum_le_sum hterm
    _ = (1 + δ) * ∑ e ∈ caiE118Two N, h e := by rw [← Finset.mul_sum]
    _ ≤ (1 + δ) * ∑ b ∈ P, h (b.1 * b.2) :=
        mul_le_mul_of_nonneg_left hstep1 (by linarith)
    _ = (1 + δ) * (N : ℝ) ^ (0.95 : ℝ) * ∑ b ∈ P,
          1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2))) := by
        rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [hh]
        push_cast
        ring

/-- Cai 2002 page 604, last equality of display 4.13, helper: the inner integral over u by partial
fractions, the integral from A to B of du/(u log u log(K/u)) with 2 log B = log K. Proved. -/
lemma inner118Calc413 (K A B : ℝ) (hK : 0 < K) (hA : 1 < A) (hAB : A ≤ B)
    (hB : 2 * Real.log B = Real.log K) :
    ∫ u in A..B, 1 / (u * Real.log u * Real.log (K / u)) =
      (1 / Real.log K) * (Real.log (Real.log K - Real.log A) - Real.log (Real.log A)) := by
  set c := Real.log K with hc
  have hlA : 0 < Real.log A := Real.log_pos hA
  have hB1 : 1 < B := lt_of_lt_of_le hA hAB
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
  have hcpos : 0 < c := by linarith
  have hmem : ∀ u ∈ Set.uIcc A B, 1 < u ∧ 0 < Real.log u ∧ Real.log u ≤ c / 2 := by
    intro u hu
    rw [Set.uIcc_of_le hAB] at hu
    have hu1 : 1 < u := lt_of_lt_of_le hA hu.1
    refine ⟨hu1, Real.log_pos hu1, ?_⟩
    have := Real.log_le_log (by linarith) hu.2
    linarith
  let F : ℝ → ℝ := fun u => (1 / c) * (Real.log (Real.log u) - Real.log (c - Real.log u))
  have hderiv : ∀ u ∈ Set.uIcc A B,
      HasDerivAt F (1 / (u * Real.log u * Real.log (K / u))) u := by
    intro u hu
    obtain ⟨hu1, hlu, hlu2⟩ := hmem u hu
    have hu0 : 0 < u := by linarith
    have hlogK : Real.log (K / u) = c - Real.log u := Real.log_div hK.ne' hu0.ne'
    have hcu : 0 < c - Real.log u := by linarith
    have h1 : HasDerivAt (fun u => Real.log u) u⁻¹ u := Real.hasDerivAt_log hu0.ne'
    have h2 : HasDerivAt (fun u => Real.log (Real.log u)) (u⁻¹ / Real.log u) u :=
      h1.log hlu.ne'
    have h3 : HasDerivAt (fun u => c - Real.log u) (-u⁻¹) u := by
      simpa using h1.const_sub c
    have h4 : HasDerivAt (fun u => Real.log (c - Real.log u)) (-u⁻¹ / (c - Real.log u)) u :=
      h3.log hcu.ne'
    have h5 := (h2.sub h4).const_mul (1 / c)
    convert h5 using 1
    rw [hlogK]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u => 1 / (u * Real.log u * Real.log (K / u)))
      MeasureTheory.volume A B := by
    apply ContinuousOn.intervalIntegrable
    have hne : ∀ u ∈ Set.uIcc A B, u ≠ 0 := by
      intro u hu; have := (hmem u hu).1; positivity
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul
      · apply ContinuousOn.mul continuousOn_id
        exact Real.continuousOn_log.mono (fun u hu => hne u hu)
      · apply Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id hne)
        intro u hu
        have := (hmem u hu).1
        have hu0 : 0 < u := by linarith
        exact (div_pos hK hu0).ne'
    · intro u hu
      obtain ⟨hu1, hlu, hlu2⟩ := hmem u hu
      have hu0 : 0 < u := by linarith
      have hlogK : Real.log (K / u) = c - Real.log u := Real.log_div hK.ne' hu0.ne'
      rw [hlogK]
      have : 0 < c - Real.log u := by linarith
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hBc : c - Real.log B = Real.log B := by linarith
  simp only [F]
  rw [hBc]
  ring

/-- Cai 2002 page 604, last equality of display 4.13 with the powers written out: the double
integral evaluates to 1 / log N times the integral from 2.29 to 10 of log(2.29 - 3.29/(s + 1))/s.
Proved, formerly a MEDIUM LEAF. -/
theorem leaf118TwoH_calculus_raw118PS (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (N : ℝ) ^ (1 / 11 : ℝ)..(N : ℝ) ^ (1 / 3.29 : ℝ),
      (1 / (t * Real.log t)) *
        ∫ u in (N : ℝ) ^ (1 / 3.29 : ℝ)..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) =
      (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 0 < L := Real.log_pos hN1
  set A : ℝ := (N : ℝ) ^ (1 / 11 : ℝ) with hAdef
  set B : ℝ := (N : ℝ) ^ (1 / 3.29 : ℝ) with hBdef
  have hlogA : Real.log A = L / 11 := by
    rw [hAdef, Real.log_rpow hN0]; ring
  have hlogB : Real.log B = L * (100 / 329) := by
    rw [hBdef, Real.log_rpow hN0]; norm_num; ring
  have hA1 : 1 < A := Real.one_lt_rpow hN1 (by norm_num)
  have hB1 : 1 < B := Real.one_lt_rpow hN1 (by norm_num)
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hmem : ∀ t ∈ Set.uIcc A B, 1 < t ∧ L / 11 ≤ Real.log t ∧ Real.log t ≤ L * (100 / 329) := by
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    refine ⟨lt_of_lt_of_le hA1 ht.1, ?_, ?_⟩
    · have := Real.log_le_log (by linarith) ht.1
      linarith
    · have := Real.log_le_log (by linarith [ht.1]) ht.2
      linarith
  -- inner integral
  have hinner : ∀ t ∈ Set.uIcc A B,
      (1 / (t * Real.log t)) *
        (∫ u in B..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) =
      -(L / (t * Real.log t ^ 2)) *
        (-(1 / L) * (Real.log (2.29 - 3.29 / ((L / Real.log t - 1) + 1)) /
          (L / Real.log t - 1))) := by
    intro t ht
    obtain ⟨ht1, htl1, htl2⟩ := hmem t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := by linarith
    have hNt : 0 < (N : ℝ) / t := div_pos hN0 ht0
    have hlogNt : Real.log ((N : ℝ) / t) = L - Real.log t := Real.log_div hN0.ne' ht0.ne'
    have hlogb : Real.log (((N : ℝ) / t) ^ (1 / 2 : ℝ)) = (L - Real.log t) / 2 := by
      rw [Real.log_rpow hNt, hlogNt]; ring
    have hb0 : 0 < ((N : ℝ) / t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNt _
    have hBb : B ≤ ((N : ℝ) / t) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log B ≤ Real.log (((N : ℝ) / t) ^ (1 / 2 : ℝ)) := by
        rw [hlogb, hlogB]; linarith
      exact (Real.log_le_log_iff (by linarith) hb0).1 h1
    have hrw : ∀ u : ℝ, Real.log ((N : ℝ) / (t * u)) = Real.log (((N : ℝ) / t) / u) := by
      intro u; rw [div_div]
    simp_rw [hrw]
    rw [inner118Calc413 ((N : ℝ) / t) B _ hNt hB1 hBb (by rw [hlogb, hlogNt]; ring)]
    rw [hlogNt, hlogB]
    have hx : 0 < Real.log t := hlt
    have hLx : 0 < L - Real.log t := by linarith
    have hc1 : 0 < L - Real.log t - L * (100 / 329) := by linarith
    have hc2 : 0 < L * (100 / 329) := by positivity
    have hq : Real.log (L - Real.log t - L * (100 / 329)) - Real.log (L * (100 / 329)) =
        Real.log (2.29 - 3.29 / (L / Real.log t)) := by
      rw [← Real.log_div hc1.ne' hc2.ne']
      congr 1
      field_simp
      norm_num
      ring
    rw [hq, show L / Real.log t - 1 + 1 = L / Real.log t by ring,
      show L / Real.log t - 1 = (L - Real.log t) / Real.log t by field_simp]
    field_simp
  have e1 := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hinner
  rw [e1]
  have hderiv : ∀ t ∈ Set.uIcc A B,
      HasDerivAt (fun t => L / Real.log t - 1) (-(L / (t * Real.log t ^ 2))) t := by
    intro t ht
    obtain ⟨ht1, htl1, htl2⟩ := hmem t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := by linarith
    have h1 : HasDerivAt (fun t => Real.log t) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h2 := ((hasDerivAt_const t L).div h1 hlt.ne').sub_const 1
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => -(L / (t * Real.log t ^ 2))) (Set.uIcc A B) := by
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.pow
      apply Real.continuousOn_log.mono
      intro t ht
      have := (hmem t ht).1
      exact (show t ≠ 0 by positivity)
    · intro t ht
      obtain ⟨ht1, htl1, htl2⟩ := hmem t ht
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := by linarith
      positivity
  have himg : (fun t : ℝ => L / Real.log t - 1) '' Set.uIcc A B ⊆ Set.Icc (2.29 : ℝ) 10 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ht1, htl1, htl2⟩ := hmem t ht
    have hlt : 0 < Real.log t := by linarith
    constructor
    · have : (329 / 100 : ℝ) ≤ L / Real.log t := by
        rw [le_div_iff₀ hlt]; linarith
      norm_num; linarith
    · have : L / Real.log t ≤ 11 := by
        rw [div_le_iff₀ hlt]; linarith
      linarith
  have hg : ContinuousOn (fun r : ℝ => -(1 / L) * (Real.log (2.29 - 3.29 / (r + 1)) / r))
      ((fun t : ℝ => L / Real.log t - 1) '' Set.uIcc A B) := by
    apply ContinuousOn.mono _ himg
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div _ continuousOn_id
    · intro r hr
      have : (2.29 : ℝ) ≤ r := hr.1
      show r ≠ 0
      intro h; rw [h] at this; norm_num at this
    · apply Real.continuousOn_log.comp
      · apply ContinuousOn.sub continuousOn_const
        apply ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
        intro r hr
        have : (2.29 : ℝ) ≤ r := hr.1
        show r + 1 ≠ 0
        linarith
      · intro r hr
        have h1 : (2.29 : ℝ) ≤ r := hr.1
        have h2 : (0:ℝ) < r + 1 := by linarith
        have h3 : 3.29 / (r + 1) ≤ 1 := by
          rw [div_le_iff₀ h2]; linarith
        show 2.29 - 3.29 / (r + 1) ∈ ({0}ᶜ : Set ℝ)
        have : (0:ℝ) < 2.29 - 3.29 / (r + 1) := by linarith
        exact this.ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hg
  have e2 : (∫ t in A..B, -(L / (t * Real.log t ^ 2)) *
      (-(1 / L) * (Real.log (2.29 - 3.29 / ((L / Real.log t - 1) + 1)) /
          (L / Real.log t - 1)))) =
      ∫ t in A..B, ((fun r : ℝ => -(1 / L) * (Real.log (2.29 - 3.29 / (r + 1)) / r)) ∘
        (fun t : ℝ => L / Real.log t - 1)) t * -(L / (t * Real.log t ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Function.comp]
    ring
  rw [e2, hsub]
  have hfA : L / Real.log A - 1 = 10 := by
    rw [hlogA]; field_simp; norm_num
  have hfB : L / Real.log B - 1 = 2.29 := by
    rw [hlogB]; field_simp; norm_num
  rw [hfA, hfB, intervalIntegral.integral_symm, intervalIntegral.integral_const_mul]
  field_simp

/-- Cai 2002 page 604, last equality of display 4.13: the double integral evaluates to
1 / log N times the integral from 2.29 to 10 of log(2.29 - 3.29/(s + 1))/s. Proved in
burst-20261210 S4, formerly a MEDIUM LEAF; the inner integral is elementary by partial fractions,
and the outer by the substitution t = N^{1/s}. -/
theorem leaf118TwoH_calculus (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) =
      (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) / Real.log N :=
  leaf118TwoH_calculus_raw118PS N hN

/-- The integrand of display 4.13 is nonnegative on [2.29, 10], so the integral is. Proved. -/
theorem integral413_nonneg118PS :
    0 ≤ ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s hs
  have hs1 : (2.29 : ℝ) ≤ s := hs.1
  have hpos : (0 : ℝ) < s + 1 := by linarith
  apply div_nonneg
  · apply Real.log_nonneg
    have : 3.29 / (s + 1) ≤ 1.29 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · linarith

theorem log_eq118PI (N p1 u : ℝ) (hN : 0 < N) (hp : 0 < p1) (hu : 0 < u) :
    Real.log (N / (p1 * u)) = Real.log (N / p1) - Real.log u := by
  rw [← div_div, Real.log_div (by positivity) hu.ne']

theorem hasDeriv118PI (c t : ℝ) (ht : 0 < t) (hl : 1 ≤ c - Real.log t) :
    HasDerivAt (fun u : ℝ => (u * (c - Real.log u))⁻¹)
      (-((c - Real.log t) - 1) / (t * (c - Real.log t)) ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ => u * (c - Real.log u))
      (1 * (c - Real.log t) + t * (0 - t⁻¹)) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_const t c).sub (Real.hasDerivAt_log ht.ne'))
  have h2 := h1.inv (by positivity : t * (c - Real.log t) ≠ 0)
  have e : 1 * (c - Real.log t) + t * (0 - t⁻¹) = (c - Real.log t) - 1 := by
    field_simp; ring
  rw [e] at h2
  exact h2

theorem derivBound118PI (c t : ℝ) (ht : 0 < t) (hl : 1 ≤ c - Real.log t) :
    |deriv (fun u : ℝ => (u * (c - Real.log u))⁻¹) t| ≤
      3 * (t * (c - Real.log t))⁻¹ / t := by
  rw [(hasDeriv118PI c t ht hl).deriv]
  set L := c - Real.log t with hL
  have hLpos : 0 < L := by linarith
  have : -(L - 1) / (t * L) ^ 2 = -((L - 1) / (t * L) ^ 2) := by ring
  rw [this, abs_neg, abs_of_nonneg (by apply div_nonneg <;> first | linarith | positivity)]
  rw [div_le_div_iff₀ (by positivity) ht]
  field_simp
  nlinarith [mul_pos ht ht, mul_pos (mul_pos ht ht) hLpos, mul_pos (mul_pos ht ht) (mul_pos hLpos hLpos)]


/-- Cai 2002 page 603 to 604, second equality of display 4.13, the inner step: for each prime
p1 with N^{1/11} ≤ p1 < N^{1/3.29}, the sum over the primes N^{1/3.29} ≤ p2 < (N/p1)^{1/2} of
1 / (p2 log(N/(p1 p2))) is at most 1 + δ times the integral of du/(u log u log(N/(p1 u))) over the
same range. Derived from the generic LEAF `leaf118TwoH_pnt_weighted` with the weight
1 / (u log(N/(p1 u))). Proved, formerly a HARD LEAF. -/
theorem leaf118TwoH_pnt_inner (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 : ℕ, p1.Prime → z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N →
      ∑ p2 ∈ (range (N + 1)).filter (fun (p2 : ℕ) =>
          p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / (p1 * p2))) ≤
      (1 + δ) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
        1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u))) := by
  obtain ⟨X0, hX2, hX⟩ := leaf118TwoH_pnt_weighted δ hδ
  set Y : ℝ := max X0 ((4 : ℝ) ^ ((100 : ℝ) / 29)) with hY
  have hYX : X0 ≤ Y := le_max_left _ _
  have hY4 : (4 : ℝ) ^ ((100 : ℝ) / 29) ≤ Y := le_max_right _ _
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ ((100 : ℝ) / 29) := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hYpos : 0 < Y := by linarith
  refine ⟨⌈Y ^ (3.29 : ℝ)⌉₊, ?_⟩
  intro N hN p1 hp1 _ hp1lt
  have hNY : Y ^ (3.29 : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNY
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ Y ^ (3.29 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  set s : ℝ := z2 N with hs
  have hsY : Y ≤ s := by
    have := Real.rpow_le_rpow (by positivity) hNY (by norm_num : (0:ℝ) ≤ 1 / 3.29)
    rw [← Real.rpow_mul hYpos.le, show (3.29 : ℝ) * (1 / 3.29) = 1 by norm_num, Real.rpow_one] at this
    exact this
  have hspos : 0 < s := by linarith
  have hs4 : (4 : ℝ) ≤ s := by linarith
  have hsN : s ^ (3.29 : ℝ) = N := by
    rw [hs, z2, ← Real.rpow_mul hNpos.le, show (1 / 3.29 : ℝ) * 3.29 = 1 by norm_num, Real.rpow_one]
  have hs29 : (4 : ℝ) ≤ s ^ ((29 : ℝ) / 100) := by
    have := Real.rpow_le_rpow (by positivity) (hY4.trans hsY) (by norm_num : (0:ℝ) ≤ 29 / 100)
    rw [← Real.rpow_mul (by norm_num), show ((100 : ℝ) / 29) * (29 / 100) = 1 by norm_num,
      Real.rpow_one] at this
    exact this
  have hN4 : 4 * s ^ 3 ≤ (N : ℝ) := by
    rw [← hsN, show (3.29 : ℝ) = 3 + 29 / 100 by norm_num, Real.rpow_add hspos]
    have : s ^ (3 : ℝ) = s ^ 3 := by exact_mod_cast Real.rpow_natCast s 3
    rw [this]
    have : 0 < s ^ 3 := by positivity
    nlinarith
  have hp1R : (2 : ℝ) ≤ p1 := by exact_mod_cast hp1.two_le
  have hp1pos : (0 : ℝ) < p1 := by linarith
  set b : ℝ := ((N : ℝ) / p1) ^ (1 / 2 : ℝ) with hb
  have hbpos : 0 < b := by positivity
  have hb2s : 2 * s ≤ b := by
    have h1 : (2 * s) ^ 2 ≤ (N : ℝ) / p1 := by
      have : (N : ℝ) / s ≤ (N : ℝ) / p1 := div_le_div_of_nonneg_left hNpos.le hp1pos hp1lt.le
      have h2 : (2 * s) ^ 2 ≤ (N : ℝ) / s := by
        rw [le_div_iff₀ hspos]; nlinarith
      linarith
    have : 2 * s = ((2 * s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by linarith), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rw [this, hb]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [Real.rpow_two]; exact h1
  have hbN : b ≤ N := by
    have h1 : (N : ℝ) / p1 ≤ N := div_le_self hNpos.le (by linarith)
    calc b ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _
  have hb3 : 3 ≤ b := by linarith
  have hlogb : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hbpos]
    have := Real.exp_one_lt_d9
    linarith
  set c : ℝ := Real.log ((N : ℝ) / p1) with hc
  set f : ℝ → ℝ := fun u => (u * (c - Real.log u))⁻¹ with hf
  -- lower bound for c - log u on [s, b]
  have hcl : ∀ u : ℝ, u ≤ b → 0 < u → Real.log b ≤ c - Real.log u := by
    intro u hub hu
    have hbb : b * b = (N : ℝ) / p1 := by
      rw [hb, ← Real.rpow_add (by positivity)]; norm_num
    have : Real.log b + Real.log b = c := by
      rw [← Real.log_mul hbpos.ne' hbpos.ne', hbb]
    have := Real.log_le_log hu hub
    linarith
  have hsub : Set.Icc s b ⊆ Set.Ioi 0 := fun u hu => lt_of_lt_of_le hspos hu.1
  have hX' := hX s b (hYX.trans hsY) hb2s f ?_ ?_ ?_
  · -- assemble
    have hsum : (range (N + 1)).filter (fun (p2 : ℕ) =>
          p2.Prime ∧ s ≤ (p2 : ℝ) ∧ (p2 : ℝ) < b) =
        (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ s ≤ (p : ℝ) ∧ (p : ℝ) < b) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3, h4⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor h4.le), h2, h3, h4⟩
      · rintro ⟨_, h2, h3, h4⟩
        refine ⟨?_, h2, h3, h4⟩
        have : (p : ℝ) < N + 1 := by linarith
        exact_mod_cast this
    rw [hsum]
    refine le_trans (le_of_eq ?_) (hX'.trans (le_of_eq ?_))
    · apply Finset.sum_congr rfl
      intro p hpm
      simp only [Finset.mem_filter] at hpm
      have hpp : 0 < (p : ℝ) := lt_of_lt_of_le hspos hpm.2.2.1
      rw [hf]; simp only
      rw [log_eq118PI N p1 p hNpos hp1pos hpp, ← hc, one_div]
    · congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hupos : 0 < u := lt_of_lt_of_le hspos hu.1
      simp only
      rw [hf]; simp only
      rw [log_eq118PI N p1 u hNpos hp1pos hupos, ← hc]
      have hlu : 1 ≤ Real.log u := by
        have : (3 : ℝ) ≤ u := by linarith [hu.1]
        rw [Real.le_log_iff_exp_le hupos]
        have := Real.exp_one_lt_d9
        linarith
      have h1 : 0 < c - Real.log u := by linarith [hcl u hu.2 hupos]
      field_simp
  · -- ContDiffOn
    apply ContDiffOn.inv
    · apply ContDiffOn.mul contDiffOn_id
      apply ContDiffOn.sub contDiffOn_const
      exact Real.contDiffOn_log.mono (fun u hu => (hsub hu).ne')
    · intro u hu
      have hupos := hsub hu
      have := hcl u hu.2 hupos
      have : 0 < c - Real.log u := by linarith
      exact (mul_pos hupos this).ne'
  · intro u hu
    have hupos := hsub hu
    have : 0 < c - Real.log u := by linarith [hcl u hu.2 hupos]
    rw [hf]; simp only
    exact inv_nonneg.mpr (mul_nonneg hupos.le this.le)
  · intro u hu
    have hupos : 0 < u := lt_of_lt_of_le hspos hu.1.le
    have := hcl u hu.2.le hupos
    exact derivBound118PI c u hupos (by linarith)

/-- Cai 2002 page 604, display 4.13, the closed form of the inner integral over u, as a function of
x = log t and L = log N, 1/(L - x) times log(2.29 - 3.29 x/L). New definition for a reviewer; the
equality with the inner integral is `inner118PO`. -/
def g118PO (L x : ℝ) : ℝ := (1 / (L - x)) * Real.log (2.29 - 3.29 * x / L)

/-- Cai 2002 page 604, display 4.13: the derivative in x of `g118PO`, written out. New definition for
a reviewer; used only for the derivative bound of the weight in the outer prime sum. -/
def gd118PO (L x : ℝ) : ℝ :=
  1 / (L - x) ^ 2 * Real.log (2.29 - 3.29 * x / L) +
    (1 / (L - x)) * ((-(3.29 / L)) / (2.29 - 3.29 * x / L))

/-- Cai 2002 page 604, display 4.13: the weight G(t)/t of the outer prime sum, G the inner integral in
closed form. New definition for a reviewer. -/
def f118PO (L t : ℝ) : ℝ := (1 / t) * g118PO L (Real.log t)

lemma q_ge118PO (L x : ℝ) (hL : 0 < L) (hx : x ≤ L * (100 / 329)) :
    (1.29 : ℝ) ≤ 2.29 - 3.29 * x / L := by
  have : 3.29 * x / L ≤ 1 := by
    rw [div_le_iff₀ hL]; linarith
  linarith

lemma D_ge118PO (L x : ℝ) (hL : 0 < L) (hx : x ≤ L * (100 / 329)) :
    L * (229 / 329) ≤ L - x := by linarith

lemma g_deriv118PO (L x : ℝ) (hL : 0 < L) (hx : x ≤ L * (100 / 329)) :
    HasDerivAt (g118PO L) (gd118PO L x) x := by
  have hq := q_ge118PO L x hL hx
  have hD := D_ge118PO L x hL hx
  have hDpos : 0 < L - x := by
    have : 0 < L * (229 / 329) := by positivity
    linarith
  have hqpos : (0:ℝ) < 2.29 - 3.29 * x / L := by linarith
  have h1 : HasDerivAt (fun x : ℝ => L - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub L
  have h2 : HasDerivAt (fun x : ℝ => 1 / (L - x)) (-(-1) / (L - x) ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div h1 hDpos.ne'
    convert this using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ => 2.29 - 3.29 * x / L) (-(3.29 / L)) x := by
    have := ((hasDerivAt_id x).const_mul (3.29:ℝ)).div_const L
    have := this.const_sub (2.29:ℝ)
    exact this.congr_deriv (by ring)
  have h4 := h3.log hqpos.ne'
  have h5 := h2.mul h4
  exact h5.congr_deriv (by unfold gd118PO; ring)


lemma g_bound118PO (L x : ℝ) (hL : 10 ≤ L) (hx : x ≤ L * (100 / 329)) :
    0 ≤ g118PO L x ∧ |gd118PO L x - g118PO L x| ≤ 3 * g118PO L x := by
  have hL0 : 0 < L := by linarith
  have hq := q_ge118PO L x hL0 hx
  have hD := D_ge118PO L x hL0 hx
  have hDge : 1 ≤ L - x := by linarith
  have hDpos : 0 < L - x := by linarith
  set q : ℝ := 2.29 - 3.29 * x / L with hqdef
  have hqpos : 0 < q := by linarith
  have hl : (0.22 : ℝ) ≤ Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos hqpos
    have h2 : (1.29 : ℝ)⁻¹ ≥ q⁻¹ := inv_anti₀ (by norm_num) hq
    have h3 : (1.29 : ℝ)⁻¹ ≤ 0.78 := by norm_num
    linarith
  set ℓ := Real.log q with hℓ
  set u : ℝ := 1 / (L - x) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hDpos]; exact hDge
  set w : ℝ := (3.29 / L) / q with hw
  have hw0 : 0 < w := by positivity
  have hw2 : w ≤ 2 * ℓ := by
    rw [hw, div_le_iff₀ hqpos]
    have h1 : 3.29 / L ≤ 0.329 := by
      rw [div_le_iff₀ hL0]; linarith
    nlinarith
  have hg : g118PO L x = ℓ * u := by
    unfold g118PO; rw [← hℓ, hu]; ring
  have hgd : gd118PO L x = ℓ * u ^ 2 - w * u := by
    have hu2 : 1 / (L - x) ^ 2 = u ^ 2 := by rw [hu, one_div, one_div, inv_pow]
    unfold gd118PO; rw [hu2, ← hu]; simp only [hw, hℓ, hqdef]; ring
  rw [hg, hgd]
  have hℓ0 : 0 < ℓ := by linarith
  have hlu : 0 ≤ ℓ * u := by positivity
  refine ⟨hlu, abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg (mul_nonneg hℓ0.le hu0.le) (sub_nonneg.2 hw2), mul_nonneg hu0.le (sub_nonneg.2 hw2), mul_nonneg hlu hu0.le]
  · nlinarith [mul_nonneg hlu (sub_nonneg.2 hu1), mul_nonneg hw0.le hu0.le]

lemma g_pos118PO (L x : ℝ) (hL : 10 ≤ L) (hx : x ≤ L * (100 / 329)) :
    0 ≤ g118PO L x := (g_bound118PO L x hL hx).1

lemma f_deriv118PO (L t : ℝ) (hL : 10 ≤ L) (ht : 0 < t) (hx : Real.log t ≤ L * (100 / 329)) :
    HasDerivAt (f118PO L) ((gd118PO L (Real.log t) - g118PO L (Real.log t)) / t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(t ^ 2)⁻¹) t := by
    simp only [one_div]; exact hasDerivAt_inv ht.ne'
  have h2 := (g_deriv118PO L (Real.log t) (by linarith) hx).comp t (Real.hasDerivAt_log ht.ne')
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

lemma f_bound118PO (L t : ℝ) (hL : 10 ≤ L) (ht : 0 < t) (hx : Real.log t ≤ L * (100 / 329)) :
    |(gd118PO L (Real.log t) - g118PO L (Real.log t)) / t ^ 2| ≤ 3 * f118PO L t / t := by
  obtain ⟨h0, h1⟩ := g_bound118PO L (Real.log t) hL hx
  rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  unfold f118PO
  have : 3 * (1 / t * g118PO L (Real.log t)) / t = 3 * g118PO L (Real.log t) / t ^ 2 := by
    field_simp
  rw [this]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma f_cd118PO (L t : ℝ) (hL : 10 ≤ L) (ht : 0 < t) (hx : Real.log t ≤ L * (100 / 329)) :
    ContDiffAt ℝ 1 (f118PO L) t := by
  have hL0 : 0 < L := by linarith
  have hq := q_ge118PO L (Real.log t) hL0 hx
  have hD := D_ge118PO L (Real.log t) hL0 hx
  have hDpos : 0 < L - Real.log t := by
    have : 0 < L * (229 / 329) := by positivity
    linarith
  have hlog : ContDiffAt ℝ 1 Real.log t := Real.contDiffAt_log.2 ht.ne'
  have hDc : ContDiffAt ℝ 1 (fun t => L - Real.log t) t := contDiffAt_const.sub hlog
  have hqc : ContDiffAt ℝ 1 (fun t => 2.29 - 3.29 * Real.log t / L) t :=
    contDiffAt_const.sub ((contDiffAt_const.mul hlog).div_const L)
  have hq2 : ContDiffAt ℝ 1 (fun t => Real.log (2.29 - 3.29 * Real.log t / L)) t :=
    hqc.log (by linarith)
  unfold f118PO g118PO
  exact (contDiffAt_const.div contDiffAt_id ht.ne').mul
    ((contDiffAt_const.div hDc hDpos.ne').mul hq2)


lemma inner118PO (N : ℕ) (hN1 : 1 < (N : ℝ)) (t : ℝ) (ht0 : 0 < t) (hxp : 0 < Real.log t)
    (hx : Real.log t ≤ Real.log N * (100 / 329)) :
    ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
        1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) =
      g118PO (Real.log N) (Real.log t) := by
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 0 < L := Real.log_pos hN1
  set B : ℝ := z2 N with hBdef
  have hlogB : Real.log B = L * (100 / 329) := by
    rw [hBdef, z2, Real.log_rpow hN0]; norm_num; ring
  have hB1 : 1 < B := Real.one_lt_rpow hN1 (by norm_num)
  have hNt : 0 < (N : ℝ) / t := div_pos hN0 ht0
  have hlogNt : Real.log ((N : ℝ) / t) = L - Real.log t := Real.log_div hN0.ne' ht0.ne'
  have hlogb : Real.log (((N : ℝ) / t) ^ (1 / 2 : ℝ)) = (L - Real.log t) / 2 := by
    rw [Real.log_rpow hNt, hlogNt]; ring
  have hb0 : 0 < ((N : ℝ) / t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNt _
  have hBb : B ≤ ((N : ℝ) / t) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log B ≤ Real.log (((N : ℝ) / t) ^ (1 / 2 : ℝ)) := by
      rw [hlogb, hlogB]; linarith
    exact (Real.log_le_log_iff (by linarith) hb0).1 h1
  have hrw : ∀ u : ℝ, Real.log ((N : ℝ) / (t * u)) = Real.log (((N : ℝ) / t) / u) := by
    intro u; rw [div_div]
  simp_rw [hrw]
  rw [inner118Calc413 ((N : ℝ) / t) B _ hNt hB1 hBb (by rw [hlogb, hlogNt]; ring)]
  rw [hlogNt, hlogB]
  have hLx : 0 < L - Real.log t := by linarith
  have hc1 : 0 < L - Real.log t - L * (100 / 329) := by linarith
  have hc2 : 0 < L * (100 / 329) := by positivity
  have hq : Real.log (L - Real.log t - L * (100 / 329)) - Real.log (L * (100 / 329)) =
      Real.log (2.29 - 3.29 * Real.log t / L) := by
    rw [← Real.log_div hc1.ne' hc2.ne']
    congr 1
    field_simp
    norm_num
    ring
  rw [hq]
  unfold g118PO
  ring

lemma sets118PO (N : ℕ) (b : ℝ) (a : ℝ) (hb : b ≤ N) :
    (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) =
    (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨?_, h⟩
    have := Nat.lt_floor_add_one b
    have h2 : (p : ℝ) < ⌊b⌋₊ + 1 := lt_trans h.2.2 this
    exact_mod_cast h2
  · rintro ⟨_, h⟩
    refine ⟨?_, h⟩
    have h2 : (p : ℝ) < N + 1 := by linarith [h.2.2]
    exact_mod_cast h2

/-- Cai 2002 page 603 to 604, second equality of display 4.13, the outer step: the sum over
the primes N^{1/11} ≤ p1 < N^{1/3.29} of (1/p1) times the inner integral G(p1) is at most 1 + δ times
the integral over t of G(t) dt/(t log t). Derived from the generic LEAF `leaf118TwoH_pnt_weighted`
with the weight G(t)/t, G in the closed form of the inner integral. Proved, formerly a HARD LEAF. -/
theorem leaf118TwoH_pnt_outer (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u))) ≤
      (1 + δ) * ∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) := by
  obtain ⟨X0, hX0, hgen⟩ := leaf118TwoH_pnt_weighted δ hδ
  refine ⟨max ⌈Real.exp 10⌉₊ ⌈Real.exp (11 * Real.log X0)⌉₊, fun N hN => ?_⟩
  have hN1 : Real.exp 10 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hN2 : Real.exp (11 * Real.log X0) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN1
  have hN1' : 1 < (N : ℝ) := by
    have := Real.add_one_le_exp (10 : ℝ)
    linarith
  have hL10 : 10 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hN1
  set L := Real.log N with hLdef
  have hL0 : 0 < L := by linarith
  have hlz1 : Real.log (z1 N) = L / 11 := by
    rw [z1, Real.log_rpow hNpos]; ring
  have hlz2 : Real.log (z2 N) = L * (100 / 329) := by
    rw [z2, Real.log_rpow hNpos]; norm_num; ring
  have hz1pos : 0 < z1 N := Real.rpow_pos_of_pos hNpos _
  have hz2pos : 0 < z2 N := Real.rpow_pos_of_pos hNpos _
  have hX0pos : 0 < X0 := by linarith
  have hXa : X0 ≤ z1 N := by
    rw [← Real.log_le_log_iff hX0pos hz1pos, hlz1]
    have := (Real.le_log_iff_exp_le hNpos).2 hN2
    linarith
  have h2ab : 2 * z1 N ≤ z2 N := by
    rw [← Real.log_le_log_iff (by positivity) hz2pos, Real.log_mul (by norm_num) hz1pos.ne',
      hlz1, hlz2]
    have := Real.log_two_lt_d9
    linarith
  have hbN : z2 N ≤ N := by
    have : z2 N ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1'.le (by norm_num)
    simpa using this
  have ha1 : 1 < z1 N := by linarith
  -- range of log t
  have hrange : ∀ t ∈ Set.Icc (z1 N) (z2 N),
      0 < t ∧ 0 < Real.log t ∧ Real.log t ≤ L * (100 / 329) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz1pos ht.1
    refine ⟨ht0, Real.log_pos (lt_of_lt_of_le ha1 ht.1), ?_⟩
    rw [← hlz2]
    exact Real.log_le_log ht0 ht.2
  have hG : ∀ t ∈ Set.Icc (z1 N) (z2 N),
      ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
        1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) = g118PO L (Real.log t) := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hrange t ht
    exact inner118PO N hN1' t h0 h1 h2
  have hcd : ContDiffOn ℝ 1 (f118PO L) (Set.Icc (z1 N) (z2 N)) := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hrange t ht
    exact (f_cd118PO L t hL10 h0 h2).contDiffWithinAt
  have hnn : ∀ t ∈ Set.Icc (z1 N) (z2 N), 0 ≤ f118PO L t := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hrange t ht
    unfold f118PO
    exact mul_nonneg (by positivity) (g_pos118PO L _ hL10 h2)
  have hder : ∀ t ∈ Set.Ioo (z1 N) (z2 N), |deriv (f118PO L) t| ≤ 3 * f118PO L t / t := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hrange t ⟨ht.1.le, ht.2.le⟩
    rw [(f_deriv118PO L t hL10 h0 h2).deriv]
    exact f_bound118PO L t hL10 h0 h2
  have hmain := hgen (z1 N) (z2 N) hXa h2ab (f118PO L) hcd hnn hder
  rw [sets118PO N (z2 N) (z1 N) hbN]
  have hsum : ∑ p1 ∈ (Finset.range (⌊z2 N⌋₊ + 1)).filter
        (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u))) =
      ∑ p ∈ (Finset.range (⌊z2 N⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ z1 N ≤ (p : ℝ) ∧ (p : ℝ) < z2 N), f118PO L p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hG (p : ℝ) ⟨hp.2.2.1, hp.2.2.2.le⟩]
    rfl
  have hint : ∫ t in z1 N..z2 N, f118PO L t / Real.log t =
      ∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : z1 N ≤ z2 N)] at ht
    obtain ⟨h0, h1, h2⟩ := hrange t ht
    simp only
    rw [hG t ht]
    unfold f118PO
    field_simp
  rw [hsum]
  rw [← hint]
  exact hmain

/-- The double sum of display 4.13 is the sum over p1 of 1/p1 times the sum over p2. Proved. -/
theorem pairs_eq_iter118PS (N : ℕ) :
    ∑ b ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b =>
        b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
          (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)),
      1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2))) =
    ∑ p1 ∈ (range (N + 1)).filter (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
      (1 / (p1 : ℝ)) * ∑ p2 ∈ (range (N + 1)).filter (fun (p2 : ℕ) =>
          p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / (p1 * p2))) := by
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  by_cases h1 : p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N
  · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    by_cases h2 : p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)
    · rw [if_pos h2, if_pos ⟨h1.1, h2.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩]
      rw [one_div_mul_one_div, mul_assoc]
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
  · rw [if_neg h1]
    refine Finset.sum_eq_zero fun p2 _ => ?_
    rw [if_neg (fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2.1⟩)]

/-- Cai 2002 page 603 to 604, second equality of display 4.13: the double sum over the primes
N^{1/11} ≤ p1 < N^{1/3.29} ≤ p2 < (N/p1)^{1/2} of 1 / (p1 p2 log(N/(p1 p2))) is at most 1 + δ
times the double integral. From the two PNT LEAFs above, the inner step then the outer step.
CONDITIONAL ON leaf118TwoH_pnt_weighted. -/
theorem leaf118TwoH_pnt_pairs_integral (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ b ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b =>
              b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
                (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)),
            1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2))) ≤
        (1 + δ) *
          ∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
            ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
              1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) := by
  set ε : ℝ := min 1 (δ / 3) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / 3 := min_le_right _ _
  obtain ⟨N1, h1⟩ := leaf118TwoH_pnt_inner ε hε0
  obtain ⟨N2, h2⟩ := leaf118TwoH_pnt_outer ε hε0
  refine ⟨max N1 (max N2 2), fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN3)
  set D : ℝ := ∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))) with hD
  have hD0 : 0 ≤ D := by
    rw [hD, leaf118TwoH_calculus N hN3]
    exact div_nonneg integral413_nonneg118PS hlog.le
  rw [pairs_eq_iter118PS]
  have s1 : ∑ p1 ∈ (range (N + 1)).filter (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
      (1 / (p1 : ℝ)) * ∑ p2 ∈ (range (N + 1)).filter (fun (p2 : ℕ) =>
          p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / (p1 * p2))) ≤
      ∑ p1 ∈ (range (N + 1)).filter (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 + ε) * ((1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u)))) := by
    refine Finset.sum_le_sum fun p1 hp1 => ?_
    obtain ⟨_, hp, ha, hb⟩ := Finset.mem_filter.mp hp1
    have hpR : (0 : ℝ) ≤ 1 / (p1 : ℝ) := by positivity
    calc _ ≤ (1 / (p1 : ℝ)) * ((1 + ε) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u)))) :=
          mul_le_mul_of_nonneg_left (h1 N hN1 p1 hp ha hb) hpR
      _ = _ := by ring
  rw [← Finset.mul_sum] at s1
  have s2 := h2 N hN2
  have s3 : (1 + ε) * (∑ p1 ∈ (range (N + 1)).filter (fun (p1 : ℕ) => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u)))) ≤ (1 + ε) * ((1 + ε) * D) :=
    mul_le_mul_of_nonneg_left s2 (by linarith)
  refine le_trans s1 (le_trans s3 ?_)
  have : (1 + ε) * ((1 + ε) * D) ≤ (1 + δ) * D := by
    have h3 : (1 + ε) * (1 + ε) ≤ 1 + δ := by nlinarith
    calc (1 + ε) * ((1 + ε) * D) = ((1 + ε) * (1 + ε)) * D := by ring
      _ ≤ (1 + δ) * D := mul_le_mul_of_nonneg_right h3 hD0
  exact this

/-- Page 603 to 604, display 4.13: the statement of leaf118TwoH_prime_sum, from the three LEAF
pieces above. CONDITIONAL ON leaf118TwoH_pnt_weighted only. -/
theorem leaf118TwoH_prime_sum_split118PS (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  set I : ℝ := ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s with hI
  have hI0 : 0 ≤ I := integral413_nonneg118PS
  set ε : ℝ := min 1 (δ / (3 * (I + 1))) with hε
  have hden : 0 < 3 * (I + 1) := by linarith
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / (3 * (I + 1)) := min_le_right _ _
  obtain ⟨N1, h1⟩ := leaf118TwoH_e_to_pairs ε hε0
  obtain ⟨N2, h2⟩ := leaf118TwoH_pnt_pairs_integral ε hε0
  refine ⟨max N1 (max N2 2), fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN3)
  have hpow : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e1 := h1 N hN1
  have e2 := h2 N hN2
  have e3 := leaf118TwoH_calculus N hN3
  rw [← hI] at e3
  have step : (1 + ε) * (N : ℝ) ^ (0.95 : ℝ) *
      (∑ b ∈ ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b =>
              b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
                (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)),
            1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2)))) ≤
      (1 + ε) * (N : ℝ) ^ (0.95 : ℝ) * ((1 + ε) * (I / Real.log N)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← e3]; exact e2
  refine le_trans e1 (le_trans step ?_)
  have hc : (1 + ε) * (1 + ε) * I ≤ I + δ := by
    have h3 : 3 * (I + 1) * ε ≤ δ := by
      have := mul_le_mul_of_nonneg_left hε2 hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    nlinarith
  have hfinal : (1 + ε) * (1 + ε) * (I / Real.log N) ≤ (I + δ) / Real.log N := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc hlog.le
  calc (1 + ε) * (N : ℝ) ^ (0.95 : ℝ) * ((1 + ε) * (I / Real.log N))
      = (N : ℝ) ^ (0.95 : ℝ) * ((1 + ε) * (1 + ε) * (I / Real.log N)) := by ring
    _ ≤ (N : ℝ) ^ (0.95 : ℝ) * ((I + δ) / Real.log N) := mul_le_mul_of_nonneg_left hfinal hpow
    _ = (I + δ) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by ring

end LeanLab.Cai2002
