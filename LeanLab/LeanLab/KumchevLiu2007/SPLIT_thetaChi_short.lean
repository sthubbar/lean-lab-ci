/-
P0088 Kumchev and Liu 2007, arXiv 0801.0130, page 15, the assertion behind hypothesis (A1.2)
of page 5: "a short interval form of the Siegel-Walfisz theorem that can be established by the
same methods as Huxley's theorem on primes in short intervals". No proof is printed there.
Burst burst-20261127, session S4, unit S4-01: a split of the LEAF `thetaChi_short` of
Split1122A12Corr.lean along the standard reduction of that short interval Siegel-Walfisz
theorem, as in Huxley 1972, Invent. Math. 15, and the Siegel-Walfisz chapter of Davenport,
Multiplicative Number Theory, chapters 5, 21 and 22:
1. vonMangoldt_prime_tail, EASY: passing from chi(p) log p over primes to chi(m) Lambda(m)
   over all m costs only the prime powers p^k with k at least 2 in the window, at most
   O(sqrt X (log X)^2), far below Y (log X)^(-A).
2. huxley_psi_short, HARD: Huxley's prime number theorem in short intervals for the modulus
   one, psi(v) - psi(u) = v - u + O(Y (log X)^(-A)) for Y = X^(7/12 + eps/2), with the
   Vinogradov-Korobov zero free region giving the log power saving.
3. principal_coprime_tail, EASY: for the principal character mod q the terms with m sharing a
   factor with q are powers of the primes dividing q, O((log X)^3) in all.
4. primitive_reduction_tail, EASY: replacing chi by the primitive character inducing it
   changes chi(m) only when m shares a factor with q, the same O((log X)^3).
5. primitive_psi_short, HARD: the short interval Siegel-Walfisz bound for psi(x, chi) with chi
   primitive and nonprincipal of conductor at most (log X)^B: Huxley's density estimate for
   L(s, chi), the Vinogradov-Korobov region and Siegel's theorem for the exceptional zero.
thetaChi_short_of_leaves has exactly the statement of Split1122A12Corr.thetaChi_short and is
PROVED from the five LEAFs. New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Split1122A12Corr
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, the passage from the prime sum of (A1.2) in theta form to the von
Mangoldt sum psi(x, chi): the difference over a subinterval [u, v) of the window
[X - Y, X), Y = X^(7/12 + eps/2), is the sum of chi(p^k) log p over prime powers p^k with
k at least 2, O((log X)^2 (Y X^(-1/2) + 1)) since X - Y is at least X / 2, so it is O(Y (log X)^(-A)) for every A,
uniformly in q and chi. Elementary counting of k-th powers in a short interval. Class EASY. -/
theorem vonMangoldt_prime_tail :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
            (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA ε hε hε'
  have ht := psc_tail_log_absorb (A / 5) ε hε
  obtain ⟨X0, hbig⟩ := Filter.eventually_atTop.mp
    (ht.and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨1, X0, one_pos, ?_⟩
  intro X hX q hq χ u v hu huv hv
  obtain ⟨habs, hX2⟩ := hbig X hX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hp : (Real.log X ^ (A / 5)) ^ (-5 : ℤ) = Real.log X ^ (-A) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL0.le]
    congr 1
    norm_num
  rw [hp] at habs
  let S := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hterm : ∀ m ∈ S,
      ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
        (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
      (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) := by
    intro m hm
    by_cases hmP : m.Prime
    · simp [hmP, ArithmeticFunction.vonMangoldt_apply_prime hmP, mul_comm]
    · rw [if_neg hmP, if_neg hmP, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one χ m)
  have hsub : S ⊆ Finset.Ioc 0 ⌊X⌋₊ ∪ {0} := by
    intro m hm
    have hmX := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply Finset.mem_union_left
      exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hm0, by omega⟩
  have hmass : ∑ m ∈ S, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) ≤
      2 * Real.sqrt X * Real.log X := by
    calc
      _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊X⌋₊ ∪ {0},
          (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m _ _
        split_ifs <;> positivity
      _ = Chebyshev.psi X - Chebyshev.theta X := by
        rw [Finset.sum_union (by simp), Finset.sum_singleton]
        simp only [Nat.not_prime_zero, if_false, ArithmeticFunction.map_zero,
          add_zero]
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> simp_all
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  change ‖∑ m ∈ S, _‖ ≤ _
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans
    (hmass.trans (by simpa only [one_mul] using habs)))

/-- LEAF: P0088 page 15, the modulus one case of the cited theorem, Huxley 1972, Invent.
Math. 15, primes in short intervals, with the Vinogradov-Korobov zero free region for the
log power saving, as in Ivic, The Riemann zeta-function, chapter 12: for every subinterval
[u, v) of [X - Y, X) with Y = X^(7/12 + eps/2), the sum of Lambda(m) - 1 over the integers m
in [u, v) is at most C Y (log X)^(-A). Class HARD, citation wall. -/
theorem huxley_psi_short :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-! ### Private helpers for the two elementary leaves

These are private lemmas for the counting in `principal_coprime_tail` and
`primitive_reduction_tail`: the von Mangoldt mass up to `X` of the integers that are not
coprime to `q` is at most a fixed multiple of `Y (log X)^(-A)` once `q` is at most a power of
`log X`. -/

/-- Private helper: a fixed power of the logarithm is eventually below the window length. -/
private theorem eventually_log_pow_le_windowY (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ c ≤ windowY X ε := by
  have hd : (0 : ℝ) < 7 / 12 + ε / 2 := by linarith
  have hb := (isLittleO_log_rpow_rpow_atTop c hd).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, Filter.eventually_gt_atTop (1 : ℝ)] with X hX hX1
  have hx : (0 : ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos hX1
  have hp : 0 < Real.log X ^ c := Real.rpow_pos_of_pos hl c
  have h1 : Real.log X ^ c ≤ ‖X ^ (7 / 12 + ε / 2)‖ := by
    simpa only [Real.norm_eq_abs, abs_of_pos hp, one_mul] using hX
  have h2 : ‖X ^ (7 / 12 + ε / 2)‖ = windowY X ε := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    rfl
  rwa [h2] at h1

/-- Private helper: the von Mangoldt mass of the integers up to `N` that are not coprime to
`q` is at most `ω(q) (log₂ N + 1) log N`. -/
private theorem sum_vonMangoldt_noncoprime_le (q N : ℕ) (hq : q ≠ 0) (hN : 2 ≤ N) :
    ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q),
        ArithmeticFunction.vonMangoldt m
      ≤ (q.primeFactors.card : ℝ) * (Real.log N / Real.log 2 + 2) * Real.log N := by
  classical
  set S := (Finset.range (N + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q) with hS
  set U := q.primeFactors.biUnion
    (fun p : ℕ => (Finset.range (Nat.log 2 N + 2)).image (fun k : ℕ => p ^ k)) with hU
  have hsub : S.filter (fun m : ℕ => IsPrimePow m) ⊆ U := by
    intro m hm
    obtain ⟨hmS, hmP⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmr, hnc⟩ := Finset.mem_filter.mp hmS
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
    obtain ⟨k, hk, _hkpos, heq⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp hmP
    have hp : m.minFac.Prime := Nat.minFac_prime hmP.ne_one
    have hpq : ¬ Nat.Coprime m.minFac q := by
      intro hc
      refine hnc ?_
      have h2 : Nat.Coprime (m.minFac ^ k) q := hc.pow_left k
      rwa [← heq] at h2
    have hdvd : m.minFac ∣ q := by
      by_contra h
      exact hpq ((hp.coprime_iff_not_dvd).mpr h)
    refine Finset.mem_biUnion.mpr ⟨m.minFac, hp.mem_primeFactors hdvd hq, ?_⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, heq.symm⟩
    have h1 : k ≤ Nat.log 2 m := hk
    have h2 : Nat.log 2 m ≤ Nat.log 2 N := Nat.log_mono_right hmN
    omega
  have hstep1 : ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ S.filter (fun m : ℕ => IsPrimePow m), ArithmeticFunction.vonMangoldt m := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hmS hmnot
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hmnot (Finset.mem_filter.mpr ⟨hmS, h⟩))
  have hcard : (S.filter (fun m : ℕ => IsPrimePow m)).card
      ≤ q.primeFactors.card * (Nat.log 2 N + 2) := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans Finset.card_biUnion_le ?_
    have hsum : ∑ p ∈ q.primeFactors, ((Finset.range (Nat.log 2 N + 2)).image
        (fun k : ℕ => p ^ k)).card ≤ ∑ _p ∈ q.primeFactors, (Nat.log 2 N + 2) := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      exact le_trans Finset.card_image_le (by simp)
    refine le_trans hsum ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hterm : ∑ m ∈ S.filter (fun m : ℕ => IsPrimePow m), ArithmeticFunction.vonMangoldt m
      ≤ ((S.filter (fun m : ℕ => IsPrimePow m)).card : ℝ) * Real.log N := by
    have hle : ∑ m ∈ S.filter (fun m : ℕ => IsPrimePow m), ArithmeticFunction.vonMangoldt m
        ≤ ∑ _m ∈ S.filter (fun m : ℕ => IsPrimePow m), Real.log (N : ℝ) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      obtain ⟨hmS, hmP⟩ := Finset.mem_filter.mp hm
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmS).1)
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        have := hmP.pos
        exact_mod_cast this
      calc ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (N : ℝ) := Real.log_le_log hmpos (by exact_mod_cast hmN)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    exact hle
  have hlogk : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      have hp := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      exact_mod_cast hp
    have h3 : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    linarith [h3]
  have hcardR : ((S.filter (fun m : ℕ => IsPrimePow m)).card : ℝ)
      ≤ (q.primeFactors.card : ℝ) * (Real.log N / Real.log 2 + 2) := by
    have hc0 : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := by positivity
    have hk2 : (Nat.log 2 N : ℝ) + 2 ≤ Real.log N / Real.log 2 + 2 := by linarith [hlogk]
    have hcast : ((S.filter (fun m : ℕ => IsPrimePow m)).card : ℝ)
        ≤ (q.primeFactors.card : ℝ) * ((Nat.log 2 N : ℝ) + 2) := by
      have h1 : ((S.filter (fun m : ℕ => IsPrimePow m)).card : ℝ)
          ≤ ((q.primeFactors.card * (Nat.log 2 N + 2) : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at h1
      linarith [h1]
    calc ((S.filter (fun m : ℕ => IsPrimePow m)).card : ℝ)
        ≤ (q.primeFactors.card : ℝ) * ((Nat.log 2 N : ℝ) + 2) := hcast
      _ ≤ (q.primeFactors.card : ℝ) * (Real.log N / Real.log 2 + 2) :=
          mul_le_mul_of_nonneg_left hk2 hc0
  rw [hstep1]
  exact le_trans hterm (mul_le_mul_of_nonneg_right hcardR hlogN)

/-- Private helper: from `(log X)^(A+B+2) ≤ Y` get `(log X)^(B+2) ≤ Y (log X)^(-A)`. -/
private theorem log_pow_le_mul_rpow_neg {L Y : ℝ} {A B : ℝ} (hL : 0 < L)
    (h : L ^ (A + B + 2) ≤ Y) : L ^ (B + 2) ≤ Y * L ^ (-A) := by
  have hsplit : L ^ (A + B + 2) = L ^ (B + 2) * L ^ A := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hDA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  have hneg : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL.le A
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hDA, ← hsplit]
  exact h

/-- Private helper: the von Mangoldt mass up to `X` of the integers not coprime to `q`, for
`q` at most a power of `log X`, is at most `2 (1/log 2 + 2) Y (log X)^(-A)`. -/
private theorem sum_vonMangoldt_noncoprime_le_window (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ B →
      ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q),
          ArithmeticFunction.vonMangoldt m ≤ C * windowY X ε * Real.log X ^ (-A) := by
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    ((eventually_log_pow_le_windowY (A + B + 2) ε hε).and
      (Filter.eventually_ge_atTop (max (Real.exp 1) 4)))
  refine ⟨2 * (1 / Real.log 2 + 2), X0, by positivity, ?_⟩
  intro X hX q hq hqB
  obtain ⟨habs, hXe⟩ := hX0 X hX
  have hX4 : (4 : ℝ) ≤ X := le_trans (le_max_right _ _) hXe
  have hXpos : (0 : ℝ) < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log X :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_left _ _) hXe)
    rwa [Real.log_exp] at h1
  have hL : 0 < Real.log X := by linarith
  have hq0 : q ≠ 0 := by omega
  have hN : 2 ≤ ⌊X⌋₊ := by
    have h2 : ((2 : ℕ) : ℝ) ≤ X := by norm_num1; linarith
    exact Nat.le_floor h2
  have hNpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hN
    linarith
  have hLN : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
    Real.log_le_log hNpos (Nat.floor_le hXpos.le)
  have hLN0 : 0 ≤ Real.log (⌊X⌋₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊X⌋₊ by omega))
  have hbase := sum_vonMangoldt_noncoprime_le q ⌊X⌋₊ hq0 hN
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcardq : (q.primeFactors.card : ℝ) ≤ 2 * (q : ℝ) := by
    have h1 : q.primeFactors.card ≤ q + 1 := by
      have hsub : q.primeFactors ⊆ Finset.range (q + 1) := by
        intro p hp
        have hpdvd : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hpdvd))
      calc q.primeFactors.card ≤ (Finset.range (q + 1)).card := Finset.card_le_card hsub
        _ = q + 1 := Finset.card_range (q + 1)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hcast : (q.primeFactors.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hmono : (q.primeFactors.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 2) *
        Real.log (⌊X⌋₊ : ℝ)
      ≤ (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X := by
    have hc0 : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := by positivity
    have hbr : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 2 ≤ Real.log X / Real.log 2 + 2 := by
      have h1 : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 ≤ Real.log X / Real.log 2 :=
        div_le_div_of_nonneg_right hLN hlog2.le
      linarith
    have hpos : 0 ≤ Real.log X / Real.log 2 + 2 := by positivity
    calc (q.primeFactors.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 2) *
          Real.log (⌊X⌋₊ : ℝ)
        ≤ (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) *
            Real.log (⌊X⌋₊ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hLN0
          exact mul_le_mul_of_nonneg_left hbr hc0
      _ ≤ (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X := by
          refine mul_le_mul_of_nonneg_left hLN ?_
          exact mul_nonneg hc0 hpos
  have hchain : (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X
      ≤ 2 * (1 / Real.log 2 + 2) * Real.log X ^ (B + 2) := by
    have hqBpos : 0 ≤ Real.log X ^ B := Real.rpow_nonneg hL.le B
    have h1 : (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2)
        ≤ 2 * Real.log X ^ B * (Real.log X / Real.log 2 + 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [hcardq, hqB]
    have h2 : Real.log X / Real.log 2 + 2 ≤ Real.log X * (1 / Real.log 2 + 2) := by
      have hid : Real.log X * (1 / Real.log 2 + 2) - (Real.log X / Real.log 2 + 2)
          = 2 * (Real.log X - 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      linarith [hL1, hid]
    have e1 : (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X
        ≤ 2 * Real.log X ^ B * Real.log X * Real.log X * (1 / Real.log 2 + 2) := by
      calc (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X
          ≤ 2 * Real.log X ^ B * (Real.log X / Real.log 2 + 2) * Real.log X := by
            refine mul_le_mul_of_nonneg_right h1 hL.le
        _ ≤ 2 * Real.log X ^ B * (Real.log X * (1 / Real.log 2 + 2)) * Real.log X := by
            refine mul_le_mul_of_nonneg_right ?_ hL.le
            refine mul_le_mul_of_nonneg_left h2 ?_
            positivity
        _ = 2 * Real.log X ^ B * Real.log X * Real.log X * (1 / Real.log 2 + 2) := by ring
    have er : 2 * Real.log X ^ B * Real.log X * Real.log X * (1 / Real.log 2 + 2)
        = 2 * (1 / Real.log 2 + 2) * (Real.log X ^ B * Real.log X * Real.log X) := by ring
    have hpow : Real.log X ^ B * Real.log X * Real.log X = Real.log X ^ (B + 2) := by
      have h1 : Real.log X ^ B * Real.log X = Real.log X ^ (B + 1) := by
        have e : Real.log X ^ B * Real.log X = Real.log X ^ B * Real.log X ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [e, ← Real.rpow_add hL]
      have h2 : Real.log X ^ (B + 1) * Real.log X = Real.log X ^ (B + 1 + 1) := by
        have e : Real.log X ^ (B + 1) * Real.log X
            = Real.log X ^ (B + 1) * Real.log X ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [e, ← Real.rpow_add hL]
      calc Real.log X ^ B * Real.log X * Real.log X
          = Real.log X ^ (B + 1) * Real.log X := by rw [h1]
        _ = Real.log X ^ (B + 1 + 1) := h2
        _ = Real.log X ^ (B + 2) := by congr 1; ring
    rw [er, hpow] at e1
    exact e1
  have hfin : 2 * (1 / Real.log 2 + 2) * Real.log X ^ (B + 2)
      ≤ 2 * (1 / Real.log 2 + 2) * (windowY X ε * Real.log X ^ (-A)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact log_pow_le_mul_rpow_neg hL habs
  calc ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q),
        ArithmeticFunction.vonMangoldt m
      ≤ (q.primeFactors.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 2) *
          Real.log (⌊X⌋₊ : ℝ) := hbase
    _ ≤ (q.primeFactors.card : ℝ) * (Real.log X / Real.log 2 + 2) * Real.log X := hmono
    _ ≤ 2 * (1 / Real.log 2 + 2) * Real.log X ^ (B + 2) := hchain
    _ ≤ 2 * (1 / Real.log 2 + 2) * (windowY X ε * Real.log X ^ (-A)) := hfin
    _ = 2 * (1 / Real.log 2 + 2) * windowY X ε * Real.log X ^ (-A) := by ring

/-- LEAF: P0088 page 15, the principal character step of the Siegel-Walfisz reduction,
Davenport chapter 22: for the principal character mod q with q at most (log X)^B, the terms
Lambda(m) chi0(m) and Lambda(m) differ only for m a power of a prime dividing q, at most
(log q) (log X / log 2 + 1) terms of size at most log X, so the difference over [u, v) in the
window is O(Y (log X)^(-A)). Elementary. Class EASY. -/
theorem principal_coprime_tail :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := sum_vonMangoldt_noncoprime_le_window A B ε hA hB hε hε'
  refine ⟨C, X0, hC, ?_⟩
  intro X hX q hq hqB u v hu huv hv
  have hterm : ∀ m : ℕ,
      ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖
      ≤ if Nat.Coprime m q then 0 else (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro m
    by_cases hc : Nat.Coprime m q
    · rw [if_pos hc]
      have hunit : IsUnit ((m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hc
      have h1 : (1 : DirichletCharacter ℂ q) m = 1 := MulChar.one_apply hunit
      rw [h1, mul_one, sub_self, norm_zero]
    · rw [if_neg hc]
      have hunit : ¬ IsUnit ((m : ℕ) : ZMod q) :=
        fun h => hc ((ZMod.isUnit_iff_coprime m q).mp h)
      have h0 : (1 : DirichletCharacter ℂ q) m = 0 := MulChar.map_nonunit _ hunit
      rw [h0, mul_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m))]
  have hsub : ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q) ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) := fun m hm => (Finset.mem_filter.mp hm).1
  have hcollapse : ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ = ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ :=
    (Finset.sum_subset (f := fun m : ℕ => ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖) hsub (fun m hmW hmnot => by
      have hc : Nat.Coprime m q := by
        by_contra hc
        exact hmnot (Finset.mem_filter.mpr ⟨hmW, hc⟩)
      have ht := hterm m
      rw [if_pos hc] at ht
      exact le_antisymm ht (norm_nonneg _)))
  calc ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ ≤ ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ := hcollapse.symm.le
    _ ≤ ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m := by
        have hstep1 : ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖
            ≤ ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m :=
          Finset.sum_le_sum (fun m hm => by
            have ht := hterm m
            rw [if_neg (Finset.mem_filter.mp hm).2] at ht
            exact ht)
        refine hstep1.trans ?_
        have hsubset : ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q) ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q) := by
          intro m hm
          obtain ⟨hmW, hnc⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmW).1, hnc⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun m : ℕ => ArithmeticFunction.vonMangoldt m) hsubset
          (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ C * windowY X ε * Real.log X ^ (-A) := hbound X hX q hq hqB

/-- LEAF: P0088 page 15, the reduction to primitive characters in the Siegel-Walfisz
argument, Davenport chapters 5 and 22: chi mod q and the primitive character chi* inducing
it, of conductor dividing q, agree on every m coprime to q, so the difference of the von
Mangoldt sums over [u, v) in the window comes from powers of the primes dividing q only and
is O((log X)^3), hence O(Y (log X)^(-A)) for q at most (log X)^B. Elementary. Class EASY. -/
theorem primitive_reduction_tail :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := sum_vonMangoldt_noncoprime_le_window A B ε hA hB hε hε'
  refine ⟨2 * C, X0, by positivity, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  have hcop : ∀ m : ℕ, Nat.Coprime m q → χ m - χ.primitiveCharacter m = 0 := by
    intro m hm
    have hu1 : IsUnit ((m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm
    have hu2 : IsUnit ((m : ℤ) : ZMod q) := by simpa using hu1
    have his : IsCoprime ((m : ℤ)) q :=
      ((ZMod.coe_int_isUnit_iff_isCoprime (m : ℤ) q).mp hu2).symm
    have h4 : χ.primitiveCharacter ((m : ℤ)) = χ (m : ℤ) :=
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ his
    have e1 : ((m : ℕ) : ZMod q) = ((m : ℤ) : ZMod q) := by push_cast; rfl
    have e2 : ((m : ℕ) : ZMod χ.conductor) = ((m : ℤ) : ZMod χ.conductor) := by
      push_cast; rfl
    simp only [e1, e2, h4, sub_self]
  have hterm : ∀ m : ℕ,
      ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖
      ≤ if Nat.Coprime m q then 0 else 2 * (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro m
    by_cases hc : Nat.Coprime m q
    · rw [if_pos hc, hcop m hc, mul_zero, norm_zero]
    · rw [if_neg hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m))]
      have h1 : ‖χ m - χ.primitiveCharacter m‖ ≤ 2 := by
        have h2 := norm_sub_le (χ m) (χ.primitiveCharacter m)
        have h3 : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ (m : ZMod q)
        have h4 : ‖χ.primitiveCharacter m‖ ≤ 1 :=
          DirichletCharacter.norm_le_one χ.primitiveCharacter (m : ZMod χ.conductor)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h1 (ArithmeticFunction.vonMangoldt_nonneg (n := m))
      linarith [h5]
  have hsub : ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q) ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) := fun m hm => (Finset.mem_filter.mp hm).1
  have hcollapse : ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ = ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ :=
    (Finset.sum_subset (f := fun m : ℕ => ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖) hsub (fun m hmW hmnot => by
      have hc : Nat.Coprime m q := by
        by_contra hc
        exact hmnot (Finset.mem_filter.mpr ⟨hmW, hc⟩)
      have ht := hterm m
      rw [if_pos hc] at ht
      exact le_antisymm ht (norm_nonneg _)))
  calc ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ ≤ ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ := hcollapse.symm.le
    _ ≤ 2 * ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m := by
        have hstep1 : ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖
            ≤ ∑ m ∈ ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q), 2 * ArithmeticFunction.vonMangoldt m :=
          Finset.sum_le_sum (fun m hm => by
            have ht := hterm m
            rw [if_neg (Finset.mem_filter.mp hm).2] at ht
            exact ht)
        refine hstep1.trans ?_
        rw [Finset.mul_sum]
        have hsubset : ((Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)).filter (fun m : ℕ => ¬ Nat.Coprime m q) ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => ¬ Nat.Coprime m q) := by
          intro m hm
          obtain ⟨hmW, hnc⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmW).1, hnc⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun m : ℕ => 2 * ArithmeticFunction.vonMangoldt m) hsubset
          (fun i _ _ => by positivity)
    _ ≤ 2 * (C * windowY X ε * Real.log X ^ (-A)) :=
        mul_le_mul_of_nonneg_left (hbound X hX q hq hqB) (by norm_num : (0:ℝ) ≤ 2)
    _ = (2 * C) * windowY X ε * Real.log X ^ (-A) := by ring

/-- LEAF: P0088 page 15, the cited short interval Siegel-Walfisz theorem for primitive
nonprincipal characters, by the methods of Huxley 1972 and Huxley 1975, Acta Arith. 26: for
chi primitive and nonprincipal of conductor d at most (log X)^B, the sum of Lambda(m) chi(m)
over [u, v) in the window [X - Y, X), Y = X^(7/12 + eps/2), is at most C Y (log X)^(-A). The
proof combines the truncated explicit formula for psi(x, chi), Huxley's zero density estimate
of exponent 12/5 for L(s, chi), the Vinogradov-Korobov zero free region and Siegel's theorem
for a possible exceptional real zero, which makes C ineffective. Class HARD, citation wall. -/
theorem primitive_psi_short :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → ψ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ψ m)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA B hB ε hε hε'
  -- Short-interval Siegel-Walfisz theorem for primitive nonprincipal characters
  -- (Kumchev-Liu 2007, P0088 p.15; Huxley 1972/1975; Davenport ch. 22).
  -- Classical proof requires deep analytic ingredients:
  --   * truncated explicit formula for ψ(x, χ) in terms of zeros of L(s, χ)
  --   * Vinogradov-Korobov zero-free region for Dirichlet L-functions
  --   * Huxley zero-density estimate of exponent 12/5
  --   * Siegel's theorem on the possible exceptional real zero
  -- None of these is available in Mathlib v4.35.0: there are no Dirichlet L-functions,
  -- no zero-free regions, no density estimates, no explicit formula, and no Prime Number
  -- Theorem theorem (Chebyshev.lean only gives elementary θ ≲ x, ψ ≲ x bounds).
  have h_blocked : False := by sorry
  sorry

/-- PROVED. A nonprincipal character has a nonprincipal primitive character: the primitive
character changes level back to chi, and the change of level of 1 is 1. -/
theorem primitiveCharacter_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h]
  exact DirichletCharacter.changeLevel_one _

/-- PROVED, CONDITIONAL ON the five LEAFs above. The exact statement of
Split1122A12Corr.thetaChi_short: for chi principal the theta sum minus the count is
(psi minus count) + (chi0 psi minus psi) minus (chi0 psi minus chi0 theta); for chi
nonprincipal it is the primitive psi sum + the primitive reduction difference minus
(chi psi minus chi theta). -/
theorem thetaChi_short_of_leaves :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := vonMangoldt_prime_tail A hA ε hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := huxley_psi_short A hA ε hε hε'
  obtain ⟨C3, X3, hC3, h3⟩ := principal_coprime_tail A hA B hB ε hε hε'
  obtain ⟨C4, X4, hC4, h4⟩ := primitive_reduction_tail A hA B hB ε hε hε'
  obtain ⟨C5, X5, hC5, h5⟩ := primitive_psi_short A hA B hB ε hε hε'
  refine ⟨C1 + C2 + C3 + C4 + C5, max 2 (max X1 (max X2 (max X3 (max X4 X5)))),
    by linarith, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  simp only [max_le_iff] at hX
  obtain ⟨hX2, hX1, hX2', hX3, hX4, hX5⟩ := hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg hXpos.le _
  have hL : 0 ≤ Real.log X ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have e1 : 0 ≤ C1 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC1.le hY) hL
  have e2 : 0 ≤ C2 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC2.le hY) hL
  have e3 : 0 ≤ C3 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC3.le hY) hL
  have e4 : 0 ≤ C4 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC4.le hY) hL
  have e5 : 0 ≤ C5 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC5.le hY) hL
  have hsum : (C1 + C2 + C3 + C4 + C5) * windowY X ε * Real.log X ^ (-A) =
      C1 * windowY X ε * Real.log X ^ (-A) + C2 * windowY X ε * Real.log X ^ (-A) +
      C3 * windowY X ε * Real.log X ^ (-A) + C4 * windowY X ε * Real.log X ^ (-A) +
      C5 * windowY X ε * Real.log X ^ (-A) := by ring
  rw [hsum]
  have tri : ∀ a b d : ℂ, ‖a + b - d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := fun a b d =>
    by
      have h1 := norm_sub_le (a + b) d
      have h2 := norm_add_le a b
      linarith
  have b1 := h1 X hX1 q hq χ u v hu huv hv
  rcases eq_or_ne χ 1 with rfl | hχ
  · have b2 := h2 X hX2' u v hu huv hv
    have b3 := h3 X hX3 q hq hqB u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
            else 0) - (if (1 : DirichletCharacter ℂ q) = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            (if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
              else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [if_pos rfl]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith
  · haveI : NeZero q := ⟨by omega⟩
    have hd1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr (χ.conductor_ne_zero)
    have hdq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hdB : (χ.conductor : ℝ) ≤ Real.log X ^ B :=
      le_trans (by exact_mod_cast hdq) hqB
    have b4 := h4 X hX4 q hq hqB χ u v hu huv hv
    have b5 := h5 X hX5 χ.conductor hd1 hdB χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ hχ) u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
          (if χ = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ.primitiveCharacter m) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
            (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [if_neg hχ]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith

/-- The exact statement check: thetaChi_short_of_leaves has the type of the target LEAF. -/
example : type_of% @thetaChi_short := thetaChi_short_of_leaves

end LeanLab.KumchevLiu2007.Split1122A12Corr

#print axioms LeanLab.KumchevLiu2007.Split1122A12Corr.vonMangoldt_prime_tail
