/-
Split of the HARD LEAF `leaf118TwoPS_pnt_double_sum`, Split118SieveTwoPrimeSum.lean, P0044,
Cai 2002 pages 603 to 604, display 4.13. ROUTE BURST burst-20261210, session S3, KEEP GOING on
target Cai2002, part p3 of claude/Cai2002-S3-b1210-ps.

The sum carries log((N - N^theta)/e) where the prime number theorem naturally gives log(N/e).
The split separates the elementary replacement of the logarithm from the analytic input:

* LEAF `leaf118TwoPNT_log_shift`, class EASY: for every delta' > 0 and N large, each term
  N^theta / (e log((N - N^theta)/e)) is at most (1 + delta') N^theta / (e log(N/e)) for e in E:
  log(N/e) >= log N / 3 since e < N^(2/3), and the two logarithms differ by
  -log(1 - N^(theta - 1)) <= 2 N^(theta - 1).
* LEAF `leaf118TwoPNT_mertens_double`, class HARD, cited PNT: the sum over e = p1 p2 in E of
  1/(e log(N/e)) is at most (J + delta)/log N, J the double integral of display 4.13 in the
  variables alpha = log p1/log N, beta = log p2/log N; partial summation in p2 and p1 with the
  prime number theorem.
* PROVED `leaf118TwoPS_pnt_double_sum_of_split`: the exact statement of
  `leaf118TwoPS_pnt_double_sum`, with delta' = min(1, delta/(4 (|J| + 1))) and delta/4 in the
  two LEAFs.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoPrimeSum

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Elementary comparison of two reciprocals of logarithms: if `L1` exceeds `L2 - log 2` and
`delta * L2` dominates `(1 + delta) * log 2`, then `c / (e L1) <= (1 + delta) (c / (e L2))`.
Used for the Li increment of display 4.13. -/
private lemma div_log_le_of_le {c e L1 L2 d : ℝ} (hc : 0 < c) (he : 0 < e)
    (hL1 : L2 - Real.log 2 ≤ L1) (hL2 : Real.log 2 < L2)
    (hd : (1 + d) * Real.log 2 ≤ d * L2) :
    c / (e * L1) ≤ (1 + d) * (c / (e * L2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1pos : 0 < L1 := by linarith
  have hL2pos : 0 < L2 := by linarith
  have hkey : L2 ≤ (1 + d) * L1 := by nlinarith
  have hcL : c * L2 ≤ c * ((1 + d) * L1) := mul_le_mul_of_nonneg_left hkey hc.le
  rw [div_le_iff₀ (mul_pos he hL1pos)]
  have hstep : (1 + d) * (c / (e * L2)) * (e * L1) = (1 + d) * c * L1 / L2 := by
    field_simp
  rw [hstep, le_div_iff₀ hL2pos]
  calc c * L2 ≤ c * ((1 + d) * L1) := hcL
    _ = (1 + d) * c * L1 := by ring

/-- LEAF: Cai 2002 page 604, display 4.13, the logarithm in the Li increment: for e = p1 p2 in E,
e < N^(2/3), so log(N/e) >= log N / 3, while log(N/e) - log((N - N^theta)/e) =
-log(1 - N^(theta - 1)) <= 2 N^(theta - 1), theta = 0.95; hence for every delta' > 0 and N large
each term with log((N - N^theta)/e) is at most 1 + delta' times the term with log(N/e).
Class EASY. -/
theorem leaf118TwoPNT_log_shift (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ') * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := (1 + δ') * Real.log 2 / δ' with hC
  have hCnn : 0 ≤ C := by
    rw [hC]
    exact div_nonneg (by nlinarith) hδ'.le
  have hCeq : C * δ' = (1 + δ') * Real.log 2 := by
    rw [hC]
    field_simp
  -- eventual threshold on log N
  have hev : ∀ᶠ (N : ℕ) in Filter.atTop, 6 * C + 6 * Real.log 2 + 6 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (6 * C + 6 * Real.log 2 + 6))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N1 (2 ^ 20), fun N hN => ?_⟩
  have hN1le : N1 ≤ N := (le_max_left _ _).trans hN
  have hNbig : 2 ^ 20 ≤ N := (le_max_right _ _).trans hN
  have hlogN : 6 * C + 6 * Real.log 2 + 6 ≤ Real.log (N : ℝ) := hN1 N hN1le
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hlog2pow : Real.log ((2 : ℝ) ^ 20) = 20 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hlogN20 : 20 * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← hlog2pow]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hNbig)
  have htheta : (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : Real.log ((N : ℝ) ^ (0.95 : ℝ)) ≤ Real.log ((N : ℝ) / 2) := by
      rw [Real.log_rpow hNpos, Real.log_div (ne_of_gt hNpos) (by norm_num : (2 : ℝ) ≠ 0)]
      nlinarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos _) (by positivity)).mp h1
  have hnum : (N : ℝ) / 2 ≤ (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) := by linarith
  have hterm : ∀ e ∈ caiE118Two N,
      (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ') * ((N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
    intro e he
    simp only [caiE118Two, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨heN, p1, hp1N, p2, hp2N, hp1, hp2, heq, hz1, hz12, hz2, hz2b, hcop⟩ := he
    have he4 : 4 ≤ e := by
      rw [heq]
      exact Nat.mul_le_mul hp1.two_le hp2.two_le
    have hepos : (0 : ℝ) < (e : ℝ) := by
      have h : 0 < e := lt_of_lt_of_le (by norm_num) he4
      exact_mod_cast h
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by
      have h : 0 < p1 := lt_of_lt_of_le (by norm_num) hp1.two_le
      exact_mod_cast h
    have hp1one : (1 : ℝ) ≤ (p1 : ℝ) := by
      have h : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
      exact_mod_cast h
    -- (p1 : ℝ) < N^(1/3)
    have hp1b : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / 3.29 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      exact lt_of_lt_of_le (by simpa [z2] using hz12) h1
    -- (p2 : ℝ) < N^(1/2)
    have hp2b : (p2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv : (N : ℝ) / (p1 : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hp1pos]
        nlinarith
      have h1 : ((N : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      exact lt_of_lt_of_le (by simpa using hz2b) h1
    -- (e : ℝ) < N^(5/6)
    have herb : (e : ℝ) < (N : ℝ) ^ (5 / 6 : ℝ) := by
      have hcast : ((e : ℝ)) = (p1 : ℝ) * (p2 : ℝ) := by
        rw [heq]
        push_cast
        ring
      rw [hcast]
      have hmul : (p1 : ℝ) * (p2 : ℝ) <
          (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr
      calc (p1 : ℝ) * (p2 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := hmul
        _ = (N : ℝ) ^ (5 / 6 : ℝ) := by
            rw [← Real.rpow_add hNpos]
            norm_num
    -- log e <= (5/6) log N
    have hloge : Real.log ((e : ℝ)) ≤ (5 / 6) * Real.log (N : ℝ) := by
      have h1 : Real.log ((e : ℝ)) ≤ Real.log ((N : ℝ) ^ (5 / 6 : ℝ)) :=
        Real.log_le_log hepos herb.le
      rwa [Real.log_rpow hNpos] at h1
    set L2 : ℝ := Real.log ((N : ℝ) / (e : ℝ)) with hL2def
    have hL2eq : L2 = Real.log (N : ℝ) - Real.log (e : ℝ) := by
      rw [hL2def, Real.log_div (ne_of_gt hNpos) (ne_of_gt hepos)]
    have hL2low : C + Real.log 2 + 1 ≤ L2 := by
      rw [hL2eq]
      nlinarith
    have hL2pos : 0 < L2 := by linarith
    have hL2gt : Real.log 2 < L2 := by linarith
    -- the two logarithms differ by at most log 2
    have hquot : (N : ℝ) / (2 * (e : ℝ)) ≤
        ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ) := by
      have h1 : (N : ℝ) / (2 * (e : ℝ)) = ((N : ℝ) / 2) / (e : ℝ) := by rw [div_div]
      rw [h1, div_le_iff₀ hepos, div_mul_cancel₀ _ (ne_of_gt hepos)]
      exact hnum
    set L1 : ℝ := Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)) with hL1def
    have hL1low : L2 - Real.log 2 ≤ L1 := by
      have hqpos : 0 < (N : ℝ) / (2 * (e : ℝ)) := by positivity
      have h1 : Real.log ((N : ℝ) / (2 * (e : ℝ))) ≤ L1 := by
        rw [hL1def]
        exact Real.log_le_log hqpos hquot
      have h2 : Real.log ((N : ℝ) / (2 * (e : ℝ))) = L2 - Real.log 2 := by
        have heq2 : (N : ℝ) / (2 * (e : ℝ)) = ((N : ℝ) / (e : ℝ)) / 2 := by
          rw [div_div]
          rw [mul_comm]
        rw [heq2, hL2def,
          Real.log_div (by positivity : (N : ℝ) / (e : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    have hd : (1 + δ') * Real.log 2 ≤ δ' * L2 := by
      have h1 : δ' * (C + Real.log 2 + 1) ≤ δ' * L2 :=
        mul_le_mul_of_nonneg_left hL2low hδ'.le
      nlinarith
    exact div_log_le_of_le (Real.rpow_pos_of_pos hNpos _) hepos hL1low hL2gt hd
  calc ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
        ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
      ≤ ∑ e ∈ caiE118Two N, (1 + δ') * ((N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e))) := Finset.sum_le_sum hterm
    _ = (1 + δ') * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := by rw [Finset.mul_sum]

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the prime number theorem step proper: for
every delta > 0 and N large, the sum over e = p1 p2 in E of 1/(e log(N/e)) is at most
(J + delta) / log N, J the double integral over 1/11 <= alpha <= 1/3.29,
1/3.29 <= beta <= (1 - alpha)/2 of 1/(alpha beta (1 - alpha - beta)), with p1 = N^alpha,
p2 = N^beta; partial summation in p2 and then in p1 with pi(t) = li(t) + O(t / log^2 t).
Class HARD, cited PNT input. -/
theorem leaf118TwoPNT_mertens_double (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
            1 / (α * β * (1 - α - β))) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  sorry

/-- The exact statement of `leaf118TwoPS_pnt_double_sum` from the two LEAFs of this file.
CONDITIONAL ON both. -/
theorem leaf118TwoPS_pnt_double_sum_of_split : type_of% @leaf118TwoPS_pnt_double_sum := by
  intro δ hδ
  set J := ∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
    1 / (α * β * (1 - α - β)) with hJ
  set δ1 := min 1 (δ / (4 * (|J| + 1))) with hδ1
  have hJ1 : 0 < |J| + 1 := by positivity
  have hδ1pos : 0 < δ1 := lt_min one_pos (by positivity)
  have hδ1le : δ1 ≤ δ / (4 * (|J| + 1)) := min_le_right _ _
  have hδ1one : δ1 ≤ 1 := min_le_left _ _
  obtain ⟨N1, h1⟩ := leaf118TwoPNT_log_shift δ1 hδ1pos
  obtain ⟨N2, h2⟩ := leaf118TwoPNT_mertens_double (δ / 4) (by positivity)
  refine ⟨max (max N1 N2) 2, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 2 ≤ N := (le_max_right _ _).trans hN
  have hX : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have e1 := h1 N hN1
  have e2 := h2 N hN2
  have hc : (1 + δ1) * (J + δ / 4) ≤ J + δ := by
    have hA : δ1 * J ≤ δ1 * |J| := mul_le_mul_of_nonneg_left (le_abs_self J) hδ1pos.le
    have hB : δ1 * (|J| + 1) ≤ δ / 4 := by
      calc δ1 * (|J| + 1) ≤ δ / (4 * (|J| + 1)) * (|J| + 1) :=
            mul_le_mul_of_nonneg_right hδ1le hJ1.le
        _ = δ / 4 := by field_simp
    have hC : δ1 * (δ / 4) ≤ δ / 4 := by nlinarith
    nlinarith
  calc _ ≤ (1 + δ1) * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := e1
    _ ≤ (1 + δ1) * ((J + δ / 4) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N)) :=
        mul_le_mul_of_nonneg_left e2 (by linarith)
    _ = ((1 + δ1) * (J + δ / 4)) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by ring
    _ ≤ (J + δ) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := mul_le_mul_of_nonneg_right hc hX

#print axioms leaf118TwoPS_pnt_double_sum_of_split

end LeanLab.Cai2002
