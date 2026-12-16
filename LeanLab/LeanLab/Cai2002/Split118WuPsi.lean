/-
Split of `leaf_split118_wu_theorem2_bdd`, Split118SieveThree.lean, the bounded coefficient
form of J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, Theoreme 2, display 1.7, page 111; this is
Cai 2002, Lemma 4, page 599. ROUTE BURST burst-20261209, session S4, unit S4-01.

Wu states on page 111, right after Theoreme 1, "Le theoreme suivant est equivalent au
Theoreme 1, et il est plus commode dans les applications". Theoreme 1 is the von Mangoldt
form, display 1.5, with H(z, h, q, a, l) = psi(z + h; q, a, l) - psi(z; q, a, l) - (h/l)/phi(q);
display 1.5 prints z/l for h/l, a misprint recorded in `WuDisplay15Printed.lean`, so the
statement here uses h/l, as Wu's relation 3.1 and Theoreme 2 do. Theoreme 2 is the prime
counting form, display 1.7. Wu gives no proof of the equivalence. The unit is split along it.

* LEAF `leaf_split118_wu_thm1_psi_bdd`, class HARD: Theoreme 1, display 1.5, for g with
  |g l| at most one, the whole of Wu sections 2 and 3. This remains a cited wall.
* LEAF `leaf_split118_wu_prime_power_negligible`, class MEDIUM: the prime powers p^k with
  k at least 2 that psi counts and the prime count does not, summed as in display 1.5,
  are at most K y / log x ^ A, for every B. Elementary: n = p^k with k at least 2 and
  l n = a mod q has at most 2^(omega(q) + 2) times (interval length / q + 1) values of p.
* LEAF `leaf_split118_wu_theta_imp_thm2_bdd`, class MEDIUM: partial summation from the
  log weighted prime count, display 1.5 with theta in place of psi, to the unweighted prime
  count with the integral of dt / log t, display 1.7. The identity is
  pi count = integral of (1 / log t) d theta(t), with the main terms matching exactly.
* PROVED here `wuThm1Theta_of_psi_pp`: display 1.5 for theta follows from display 1.5 for psi
  and the prime power bound, by splitting Lambda = log on primes plus Lambda off primes.
* PROVED here `wuThm2Bdd_of_split`, and `leaf_split118_wu_theorem2_bdd_of_split` which has the
  exact type of `leaf_split118_wu_theorem2_bdd`.

Definitions added, each cited: `wuWSum`, `wuPsiH`, `wuThetaH`, `wuPPDiff`, `WuSumBound`.
The maxima over a, h and z are written, as in `WuTheorem2Stmt`, as a bound for every choice
at each q, the lab convention. The constants depend only on theta, epsilon and A, and
are uniform in g with |g l| at most one.

AI wrote the Lean code. Binary Goldbach is OPEN; this file only splits a cited analytic input.
-/
import LeanLab.Cai2002.Split118SieveThree

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The weighted sum of w(n) over n with l n at most z and l n = a mod q: Wu 1993 page 111,
psi(z; q, a, l) = sum of Lambda(n) over l n at most z, l n = a mod q, for the weight
w = Lambda. The range n at most z is no restriction for l at least one. -/
def wuWSum (w : ℕ → ℝ) (z : ℝ) (q a l : ℕ) : ℝ :=
  ∑ n ∈ (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]), w n

/-- H(z, h, q, a, l) of Wu 1993, Theoreme 1, page 111, with the main term (h/l)/phi(q): the
printed z/l is a misprint of h/l, see `WuDisplay15Printed.lean`. -/
def wuPsiH (z h : ℝ) (q a l : ℕ) : ℝ :=
  wuWSum (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) (z + h) q a l -
    wuWSum (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) z q a l -
    (h / l) / (q.totient : ℝ)

/-- Display 1.5 with theta(z; q, a, l) = sum of log p over primes p with l p at most z,
l p = a mod q, in place of psi: the von Mangoldt weight restricted to primes. -/
def wuThetaH (z h : ℝ) (q a l : ℕ) : ℝ :=
  wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
    wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l -
    (h / l) / (q.totient : ℝ)

/-- The prime power part of psi(z + h; q, a, l) - psi(z; q, a, l): the von Mangoldt weight
restricted to n that are not prime, that is n = p^k with k at least 2. -/
def wuPPDiff (z h : ℝ) (q a l : ℕ) : ℝ :=
  wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z + h) q a l -
    wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) z q a l

/-- The shape of Wu 1993 displays 1.5 and 1.7, page 111, for real g with |g l| at most one,
for the kernel Hf: for 3/5 + epsilon at most theta at most 1 and every A there are B, K, x0
with the sum over q at most Q = x^(theta - 1/2) / log x ^ B of the absolute value of the sum
over l at most L = x^((5 theta - 3)/2 - epsilon), (l, q) = 1, of g(l) Hf(z, h, q, a, l)
at most K y / log x ^ A, y = x^theta, for every choice of a coprime to q, h in [0, y] and
z in (x/2, x] at each q. The kernel is `wuPsiH` for display 1.5 and `wuH1` for 1.7. -/
def WuSumBound (Hf : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
    ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
      (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * Hf (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A

/-- `WuSumBound wuH1` is the statement of `leaf_split118_wu_theorem2_bdd`, word for word. -/
theorem wuSumBound_wuH1_iff :
    WuSumBound wuH1 ↔ type_of% leaf_split118_wu_theorem2_bdd :=
  Iff.rfl

/-- LEAF: Wu 1993, Theoreme 1, display 1.5, page 111, quoted in the introduction of Cai 2002
page 599 through Lemma 4, for real coefficients g with every |g l| at most one, which
satisfy hypothesis 1.4 with lambda = 1. Main term (h/l)/phi(q), the printed z/l being a
misprint. Class HARD, a CITED wall: sections 2 and 3 of Wu 1993, the zero density
estimates, Heath-Brown's identity and the hybrid large sieve of Gallagher and Ricci. -/
theorem leaf_split118_wu_thm1_psi_bdd : WuSumBound wuPsiH := by
  sorry

/-! ## Helpers for `leaf_split118_wu_prime_power_negligible`

The prime power part of the Wu sum counts `n = p ^ k`, `k ≥ 2`, with `l n ≡ a [MOD q]`.
The helpers unfold `wuPPDiff` into a single sum over the prime powers in the window and
give the counting facts used to sum it over `l` and `q`. -/

/-- `wuWSum` as a sum over a range with an indicator. -/
private lemma wuWSum_eq_sum_range (w : ℕ → ℝ) (z : ℝ) (q a l : ℕ) :
    wuWSum w z q a l = ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) := by
  unfold wuWSum
  rw [sum_filter]

/-- The two `wuWSum`s in `wuPPDiff` telescope, for `1 ≤ l` and `0 ≤ h`, into the sum over the
prime powers in the window `z < l n ≤ z + h`. -/
private lemma wuPPDiff_eq_sum (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    wuPPDiff z h q a l = ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) else 0) := by
  have hle : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_mono (by linarith)
  have hdef : wuPPDiff z h q a l =
      wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
          (z + h) q a l -
        wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
          z q a l := rfl
  rw [hdef, wuWSum_eq_sum_range, wuWSum_eq_sum_range]
  have hS2 : ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]
        then (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) else 0) =
      ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]
        then (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) else 0) := by
    refine sum_subset (range_mono (Nat.succ_le_succ hle)) (fun n _ hn2 => ?_)
    have hge : ⌊z⌋₊ + 1 ≤ n := by
      by_contra hcon
      exact hn2 (mem_range.mpr (by omega))
    have hz : z < (n : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      linarith
    have hln : z < ((l * n : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
        push_cast
        exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < l)
      linarith
    simp only [not_le.mpr hln, false_and, ite_false]
  rw [hS2, ← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  set m : ℝ := ((l * n : ℕ) : ℝ) with hm
  by_cases hmod : l * n ≡ a [MOD q]
  · by_cases h1 : m ≤ z
    · have h2 : m ≤ z + h := by linarith
      simp [hmod, h1, h2]
    · have h3 : z < m := not_le.mp h1
      by_cases h2 : m ≤ z + h
      · simp [hmod, h1, h2]
      · simp [hmod, h1, h2]
  · simp [hmod]

/-- The absolute value of `wuPPDiff` is at most the von Mangoldt weight of the prime powers in
the window `z < l n ≤ z + h` that are counted by `psi` and not by the prime count. -/
private lemma abs_wuPPDiff_le (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |wuPPDiff z h q a l| ≤ ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
  rw [wuPPDiff_eq_sum z h q a l hh hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun n _ => ?_))
  simp only [Nat.cast_mul]
  by_cases hc : z < (l : ℝ) * (n : ℝ) ∧ (l : ℝ) * (n : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
  · by_cases hp : n.Prime
    · simp [hc, hp, ArithmeticFunction.vonMangoldt_nonneg]
    · simp [hc, hp, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  · simp [hc]

/-- The number of natural numbers in a finite set of pairwise congruent integers all lying in an
interval `(A, A + L]` of length `L` is at most `L / q + 1`: the count of one residue class
modulo `q` in an interval. -/
private lemma card_le_div_of_modEq (S : Finset ℕ) (q : ℕ) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L)
    (hq : 1 ≤ q)
    (hmem : ∀ n ∈ S, A < (n : ℝ) ∧ (n : ℝ) ≤ A + L)
    (hmod : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD q]) :
    (S.card : ℝ) ≤ L / q + 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := ⌊A⌋₊ + 1 with hK
  have hAK : A < (K : ℝ) := by have h := Nat.lt_floor_add_one A; rw [hK]; push_cast; exact h
  have hKS : ∀ n ∈ S, K ≤ n := by
    intro n hn
    have hn1 : A < (n : ℝ) := (hmem n hn).1
    have hfloor : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (le_of_lt hA)
    have h1 : (⌊A⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor hn1
    have h2 : ⌊A⌋₊ < n := by exact_mod_cast h1
    omega
  have hinj : Set.InjOn (fun n : ℕ => (n - K) / q) (↑S : Set ℕ) := by
    intro n hn m hm heq
    simp only [Finset.mem_coe] at hn hm
    have hnK : K ≤ n := hKS n hn
    have hmK : K ≤ m := hKS m hm
    have heq2 : (n - K) / q = (m - K) / q := heq
    rcases lt_trichotomy n m with hlt | heq' | hgt
    · have hle : n ≤ m := le_of_lt hlt
      have hdvd : q ∣ m - n := (Nat.modEq_iff_dvd' hle).mp (hmod n hn m hm)
      have hpos : 0 < m - n := by omega
      have hqm : q ≤ m - n := Nat.le_of_dvd hpos hdvd
      have hnm : (n - K) + q ≤ m - K := by omega
      have hdiv : (n - K) / q + 1 ≤ (m - K) / q := by
        rw [← Nat.add_div_right (n - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (n - K) / q < (m - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
    · exact heq'
    · have hle : m ≤ n := le_of_lt hgt
      have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hle).mp (hmod m hm n hn)
      have hpos : 0 < n - m := by omega
      have hqm : q ≤ n - m := Nat.le_of_dvd hpos hdvd
      have hnm : (m - K) + q ≤ n - K := by omega
      have hdiv : (m - K) / q + 1 ≤ (n - K) / q := by
        rw [← Nat.add_div_right (m - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (m - K) / q < (n - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [← heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
  have hrange : S.image (fun n : ℕ => (n - K) / q) ⊆ range (⌊L / q⌋₊ + 1) := by
    intro mm hmm
    simp only [mem_image] at hmm
    obtain ⟨n, hn, rfl⟩ := hmm
    rw [mem_range]
    have hn2 : (n : ℝ) ≤ A + L := (hmem n hn).2
    have hnK : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKS n hn
    have hlt : ((n - K : ℕ) : ℝ) < L := by
      rw [Nat.cast_sub (hKS n hn)]
      linarith
    have hle : (((n - K) / q : ℕ) : ℝ) ≤ L / q := by
      refine le_of_lt (lt_of_le_of_lt (Nat.cast_div_le (m := n - K) (n := q)) ?_)
      exact div_lt_div_of_pos_right hlt hqpos
    have := Nat.le_floor hle
    omega
  have h1 : (S.image (fun n : ℕ => (n - K) / q)).card = S.card :=
    card_image_of_injOn hinj
  have h2 : (S.image (fun n : ℕ => (n - K) / q)).card ≤ ⌊L / q⌋₊ + 1 := by
    simpa using card_le_card hrange
  have h3 : ((⌊L / q⌋₊ : ℝ)) ≤ L / q := Nat.floor_le (div_nonneg hL hqpos.le)
  have h4 : (S.card : ℝ) ≤ (⌊L / q⌋₊ : ℝ) + 1 := by
    rw [← h1]; exact_mod_cast h2
  linarith

/-- `∑_{l=1}^{N} l^{-1/2} ≤ 3 √N`. -/
private lemma sum_inv_sqrt_range_le (N : ℕ) :
    ∑ l ∈ range N, (1 : ℝ) / Real.sqrt (l + 1) ≤ 3 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hstep : (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) ≤
        3 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 := by
        rw [← pow_two]; exact Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      have hsq2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := by
        rw [← pow_two]; exact Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) by positivity)
      have h1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith [hstep, ih]

/-- A prime power that is not itself prime is a `k ≥ 2` power of a prime. -/
private lemma exists_prime_pow_of_isPrimePow_not_prime (n : ℕ) (h : IsPrimePow n)
    (hn : ¬ n.Prime) : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_def n).mp h
  have hp' : p.Prime := Prime.nat_prime hp
  refine ⟨p, k, hp', ?_, hpk.symm⟩
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · interval_cases k
    exact absurd (by rw [← hpk]; simpa using hp') hn
  · exact h2

/-- The von Mangoldt weight of the non-prime prime powers up to `N` is `ψ N - θ N`, hence at
most `2 √N log N` (Chebyshev, `Chebyshev.psi_sub_theta_le`). -/
private lemma sum_vonMangoldt_not_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℝ)
      ≤ 2 * Real.sqrt N * Real.log N := by
  rw [← Nat.floor_natCast (R := ℝ) N, ← Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)]
  simpa using Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)

/-- The same sum restricted to prime powers, which is where `Λ` lives. -/
private lemma sum_vonMangoldt_not_prime_primePow_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℝ)
      ≤ 2 * Real.sqrt N * Real.log N := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (sum_vonMangoldt_not_prime_le N hN)
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg

section WuPsiPPProof
open Classical

private theorem wpsi_wuPPDiff_eq_split (z h : ℝ) (q a l : ℕ) :
    wuPPDiff z h q a l = (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z + h) q a l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) z q a l) + (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z + h) q a l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) z q a l) := by
  have hw : ∀ z'' : ℝ, wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
      z'' q a l = wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) z'' q a l + wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) z'' q a l := by
    intro z''
    unfold wuWSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    dsimp only
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hs : ∃ p, p.Prime ∧ n = p ^ 2 <;> simp [hp, hs]
  unfold wuPPDiff
  rw [hw (z + h), hw z]
  ring

/-! ## Helpers for the three LEAFs

Counting lemmas and the polylog-absorption step shared by the three splits. -/

/-- `wuWSum` as an indicator sum over a range. -/
private lemma wpsi_wuWSum_eq_sum_range (w : ℕ → ℝ) (z : ℝ) (q a l : ℕ) :
    wuWSum w z q a l = ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) := by
  unfold wuWSum
  rw [sum_filter]

/-- `wuWDiff` is the sum of the weight over the window `z < l n ≤ z + h`. -/
private lemma wpsi_wuWDiff_eq_sum (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    (wuWSum w (z + h) q a l - wuWSum w z q a l) = ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then w n else 0) := by
  have hle : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_mono (by linarith)
  have hdef : (wuWSum w (z + h) q a l - wuWSum w z q a l) = wuWSum w (z + h) q a l - wuWSum w z q a l := rfl
  rw [hdef, wpsi_wuWSum_eq_sum_range, wpsi_wuWSum_eq_sum_range]
  have hS2 : ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) =
      ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) := by
    refine sum_subset (range_mono (Nat.succ_le_succ hle)) (fun n _ hn2 => ?_)
    have hge : ⌊z⌋₊ + 1 ≤ n := by
      by_contra hcon
      exact hn2 (mem_range.mpr (by omega))
    have hz : z < (n : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      linarith
    have hln : z < ((l * n : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
        push_cast
        exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < l)
      linarith
    simp only [not_le.mpr hln, false_and, ite_false]
  rw [hS2, ← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  set m : ℝ := ((l * n : ℕ) : ℝ) with hm
  by_cases hmod : l * n ≡ a [MOD q]
  · by_cases h1 : m ≤ z
    · have h2 : m ≤ z + h := by linarith
      simp [hmod, h1, h2]
    · have h3 : z < m := not_le.mp h1
      by_cases h2 : m ≤ z + h
      · simp [hmod, h1, h2]
      · simp [hmod, h1, h2]
  · simp [hmod]

/-- The absolute value of `wuWDiff` is at most the indicator sum of `|w|` over the window. -/
private lemma wpsi_abs_wuWDiff_le (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |(wuWSum w (z + h) q a l - wuWSum w z q a l)| ≤ ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then |w n| else 0) := by
  rw [wpsi_wuWDiff_eq_sum w z h q a l hh hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs <;> simp_all

/-- `wuPPw2` vanishes away from the prime squares. -/
private lemma wpsi_wuPPw2_apply_of_not_prime_sq (n : ℕ)
    (hn : ¬ ∃ p, p.Prime ∧ n = p ^ 2) : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) n = 0 := by
  dsimp only
  simp [hn]

/-- `wuPPw2 (p ^ 2) = log p` for a prime `p`. -/
private lemma wpsi_wuPPw2_sq (p : ℕ) (hp : p.Prime) : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (p ^ 2) = Real.log p := by
  have hnp : ¬ (p ^ 2).Prime := by
    intro h
    have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd h p hdvd with h1 | h1
    · exact hp.ne_one h1
    · have hpp : p * p = p := by rw [← pow_two]; exact h1.symm
      have h2 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.two_le
      rw [hpp] at h2
      have hp2 := hp.two_le
      omega
  have hex : ∃ r, r.Prime ∧ p ^ 2 = r ^ 2 := ⟨p, hp, rfl⟩
  have hval : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (p ^ 2) = (ArithmeticFunction.vonMangoldt (p ^ 2) : ℝ) := by
    dsimp only
    rw [if_neg hnp, if_pos hex]
  rw [hval, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2:ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The prime square part of `wuWDiff` as a sum over primes. -/
private lemma wpsi_abs_wuWDiff_wuPPw2_le (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z + h) q a l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) z q a l)| ≤
      ∑ p ∈ (range (⌊z + h⌋₊ + 1)).filter
        (fun p => p.Prime ∧ z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]), Real.log p := by
  classical
  refine (wpsi_abs_wuWDiff_le (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) z h q a l hh hl).trans ?_
  rw [← sum_filter]
  set Ns := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hNs
  set Ns' := Ns.filter (fun n => ∃ p, p.Prime ∧ n = p ^ 2) with hNs'
  set Ps := (range (⌊z + h⌋₊ + 1)).filter
    (fun p => p.Prime ∧ z < ((l * p ^ 2 : ℕ) : ℝ) ∧
      ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]) with hPs
  have h2 : ∑ n ∈ Ns', |(fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) n| = ∑ n ∈ Ns, |(fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) n| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hn' => ?_)
    have hn2 : ¬ (∃ p, p.Prime ∧ n = p ^ 2) := by
      intro h
      exact hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [wpsi_wuPPw2_apply_of_not_prime_sq n hn2, abs_zero]
  have h3 : Ns' = Ps.image (fun p => p ^ 2) := by
    ext n
    simp only [hNs', hNs, hPs, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hnM, hc1, hc2, hc3⟩, p, hp, rfl⟩
      have hpin : p < ⌊z + h⌋₊ + 1 := by
        have hle1 : p ≤ p ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left p hp.pos
        have hle : ((p : ℝ)) ≤ z + h := by
          have h1 : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle1
          have h2 : ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h := hc2
          have h3 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
            have h4 : p ^ 2 ≤ l * p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
            exact_mod_cast h4
          linarith
        have := Nat.le_floor hle
        omega
      exact ⟨p, ⟨hpin, hp, hc1, hc2, hc3⟩, rfl⟩
    · rintro ⟨p, ⟨hpin, hp, hc1, hc2, hc3⟩, rfl⟩
      refine ⟨⟨?_, hc1, hc2, hc3⟩, p, hp, rfl⟩
      have hle : ((p ^ 2 : ℕ) : ℝ) ≤ z + h := by
        have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
          have h4 : p ^ 2 ≤ l * p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
          exact_mod_cast h4
        linarith
      have hfl := Nat.le_floor hle
      omega
  rw [← h2, h3, Finset.sum_image (f := fun n => |(fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) n|) (g := fun p => p ^ 2)
    (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) hxy)]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
  rw [wpsi_wuPPw2_sq p hpp]
  exact le_of_eq (abs_of_pos (Real.log_pos (by exact_mod_cast hpp.one_lt)))

/-- `∑_{q=1}^{N} 1/q ≤ 1 + log N`. -/
private lemma wpsi_sum_inv_Icc_le (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have key : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -1 / ((k : ℝ) + 1) := by
        have h := Real.log_le_sub_one_of_pos (x := (k : ℝ) / ((k : ℝ) + 1)) (by positivity)
        have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -1 / ((k : ℝ) + 1) := by
          field_simp
          ring
        linarith [h, heq]
      have hsplit : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
          -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
        rw [← Real.log_div hk1.ne' hk0.ne', ← Real.log_inv]
        congr 1
        field_simp
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        calc (1 : ℝ) / ((k : ℝ) + 1) = -(-1 / ((k : ℝ) + 1)) := by ring
          _ ≤ -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := neg_le_neg key
          _ = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := hsplit.symm
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [ih, hlog]

/-- The number of natural numbers in a finite set of pairwise congruent integers all lying in an
interval `(A, A + L]` of length `L` is at most `L / q + 1`: the count of one residue class
modulo `q` in an interval. -/
private lemma wpsi_card_le_div_of_modEq (S : Finset ℕ) (q : ℕ) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L)
    (hq : 1 ≤ q)
    (hmem : ∀ n ∈ S, A < (n : ℝ) ∧ (n : ℝ) ≤ A + L)
    (hmod : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD q]) :
    (S.card : ℝ) ≤ L / q + 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := ⌊A⌋₊ + 1 with hK
  have hAK : A < (K : ℝ) := by have h := Nat.lt_floor_add_one A; rw [hK]; push_cast; exact h
  have hKS : ∀ n ∈ S, K ≤ n := by
    intro n hn
    have hn1 : A < (n : ℝ) := (hmem n hn).1
    have hfloor : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (le_of_lt hA)
    have h1 : (⌊A⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor hn1
    have h2 : ⌊A⌋₊ < n := by exact_mod_cast h1
    omega
  have hinj : Set.InjOn (fun n : ℕ => (n - K) / q) (↑S : Set ℕ) := by
    intro n hn m hm heq
    simp only [Finset.mem_coe] at hn hm
    have hnK : K ≤ n := hKS n hn
    have hmK : K ≤ m := hKS m hm
    have heq2 : (n - K) / q = (m - K) / q := heq
    rcases lt_trichotomy n m with hlt | heq' | hgt
    · have hle : n ≤ m := le_of_lt hlt
      have hdvd : q ∣ m - n := (Nat.modEq_iff_dvd' hle).mp (hmod n hn m hm)
      have hpos : 0 < m - n := by omega
      have hqm : q ≤ m - n := Nat.le_of_dvd hpos hdvd
      have hnm : (n - K) + q ≤ m - K := by omega
      have hdiv : (n - K) / q + 1 ≤ (m - K) / q := by
        rw [← Nat.add_div_right (n - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (n - K) / q < (m - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
    · exact heq'
    · have hle : m ≤ n := le_of_lt hgt
      have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hle).mp (hmod m hm n hn)
      have hpos : 0 < n - m := by omega
      have hqm : q ≤ n - m := Nat.le_of_dvd hpos hdvd
      have hnm : (m - K) + q ≤ n - K := by omega
      have hdiv : (m - K) / q + 1 ≤ (n - K) / q := by
        rw [← Nat.add_div_right (m - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (m - K) / q < (n - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [← heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
  have hrange : S.image (fun n : ℕ => (n - K) / q) ⊆ range (⌊L / q⌋₊ + 1) := by
    intro mm hmm
    simp only [mem_image] at hmm
    obtain ⟨n, hn, rfl⟩ := hmm
    rw [mem_range]
    have hn2 : (n : ℝ) ≤ A + L := (hmem n hn).2
    have hnK : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKS n hn
    have hlt : ((n - K : ℕ) : ℝ) < L := by
      rw [Nat.cast_sub (hKS n hn)]
      linarith
    have hle : (((n - K) / q : ℕ) : ℝ) ≤ L / q := by
      refine le_of_lt (lt_of_le_of_lt (Nat.cast_div_le (m := n - K) (n := q)) ?_)
      exact div_lt_div_of_pos_right hlt hqpos
    have := Nat.le_floor hle
    omega
  have h1 : (S.image (fun n : ℕ => (n - K) / q)).card = S.card :=
    card_image_of_injOn hinj
  have h2 : (S.image (fun n : ℕ => (n - K) / q)).card ≤ ⌊L / q⌋₊ + 1 := by
    simpa using card_le_card hrange
  have h3 : ((⌊L / q⌋₊ : ℝ)) ≤ L / q := Nat.floor_le (div_nonneg hL hqpos.le)
  have h4 : (S.card : ℝ) ≤ (⌊L / q⌋₊ : ℝ) + 1 := by
    rw [← h1]; exact_mod_cast h2
  linarith

/-- A power saving and a fixed power of `log` beat any power of `log`. -/
private lemma wpsi_pow_saving_log_le (m : ℕ) {θ δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      x ^ (θ - δ) * (Real.log x) ^ m ≤ C * (x ^ θ / Real.log x ^ A) := by
  have hlit : (fun x : ℝ => Real.log x ^ ((m : ℝ) + A)) =o[atTop] (fun x : ℝ => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop ((m : ℝ) + A) hδ
  have hb := hlit.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hb
  obtain ⟨x0, hx0⟩ := hb
  refine ⟨1, one_pos, max x0 2, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hnorm : Real.log x ^ ((m : ℝ) + A) ≤ x ^ δ := by
    have h := hx0 x (le_trans (le_max_left _ _) hx)
    have h1 : Real.log x ^ ((m : ℝ) + A) = ‖Real.log x ^ ((m : ℝ) + A)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlogpos _)]
    have h2 : ‖x ^ δ‖ = x ^ δ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos _)]
    rw [← h1, h2] at h
    simpa using h
  have hkey : (Real.log x) ^ m * Real.log x ^ A ≤ x ^ δ := by
    rw [← Real.rpow_natCast (Real.log x) m, ← Real.rpow_add hlogpos]
    exact hnorm
  have hxd : 0 < x ^ δ := Real.rpow_pos_of_pos hxpos δ
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hA' : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlogpos A
  have hstep : x ^ θ * ((Real.log x) ^ m * Real.log x ^ A) ≤ x ^ θ * x ^ δ :=
    mul_le_mul_of_nonneg_left hkey hxθ.le
  have hmain : x ^ (θ - δ) * (Real.log x) ^ m ≤ x ^ θ / Real.log x ^ A := by
    rw [Real.rpow_sub hxpos, div_mul_eq_mul_div, div_le_div_iff₀ hxd hA']
    rw [mul_assoc]
    exact hstep
  calc x ^ (θ - δ) * (Real.log x) ^ m ≤ 1 * (x ^ θ / Real.log x ^ A) := by
        rw [one_mul]; exact hmain

/-! ## The prime-square count for `l` above `x^(1/3)` -/

/-- `∑_{p ∈ range (N+1)} 1/p ≤ 1 + log N`. -/
private lemma wpsi_sum_inv_range_succ_le (N : ℕ) :
    ∑ p ∈ Finset.range (N + 1), (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hr : Finset.range (N + 1) = Finset.Icc 0 N := by
    ext p; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hi : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext p; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, hi, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
  exact wpsi_sum_inv_Icc_le N

/-- Per-`q` counting bound for the prime squares with `l` above `x^(1/3)`, counted by `p`. -/
private lemma wpsi_large_l_per_q {θ ε x Pp : ℝ} {q Np : ℕ} {g : ℕ → ℝ} {a : ℕ → ℕ} {h z : ℕ → ℝ}
    (hPp : Pp = x ^ ((5 - 5 * θ) / 4 + ε / 2) / Real.sqrt 2)
    (hNp : Np = ⌊2 * x ^ (1 / 3 : ℝ)⌋₊)
    (hPp2 : 2 ≤ Pp)
    (hθ1 : θ ≤ 1) (hε : 0 < ε) (hx2 : 2 ≤ x)
    (hq1 : 1 ≤ q) (hac : (a q).Coprime q)
    (hg : ∀ n, |g n| ≤ 1)
    (hh0 : 0 ≤ h q) (hhx : h q ≤ x ^ θ)
    (hz1 : x / 2 < z q) (hz2 : z q ≤ x) :
    |∑ l ∈ ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
        (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
      g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| ≤
    Real.log (2 * x) * ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
  classical
  set Lq := ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
    (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) with hLq
  set Pall := Finset.range (Np + 1) with hPall
  set PsFun : ℕ → Finset ℕ := fun l => (Finset.range (⌊z q + h q⌋₊ + 1)).filter
    (fun p => p.Prime ∧ z q < ((l * p ^ 2 : ℕ) : ℝ) ∧ ((l * p ^ 2 : ℕ) : ℝ) ≤ z q + h q ∧
      l * p ^ 2 ≡ a q [MOD q]) with hPsFun
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx13 : (0 : ℝ) < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hθx : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    rwa [Real.rpow_one] at h
  have hzh : z q + h q ≤ 2 * x := by linarith
  have hPp_pos : 0 < Pp := by linarith
  have hlog2x : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hIcc : ∀ l ∈ Lq, l ∈ Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ := fun l hl =>
    Finset.filter_subset _ _ (Finset.filter_subset _ _ hl)
  have hge1 : ∀ l ∈ Lq, 1 ≤ l := fun l hl => (Finset.mem_Icc.mp (hIcc l hl)).1
  have hleL : ∀ l ∈ Lq, (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
    intro l hl
    have h1 : ((l : ℕ) : ℝ) ≤ ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (hIcc l hl)).2
    have h2 : ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      Nat.floor_le (Real.rpow_pos_of_pos hxpos _).le
    linarith
  have hgt : ∀ l ∈ Lq, x ^ (1 / 3 : ℝ) < (l : ℝ) := fun l hl => (Finset.mem_filter.mp hl).2
  -- `p` stays below `2 x^(1/3)`, hence in `Pall`
  have hPs_sub : ∀ l ∈ Lq, PsFun l ⊆ Pall := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨-, hpp, h1, h2, -⟩ := hp
    have hlgt : x ^ (1 / 3 : ℝ) < (l : ℝ) := hgt l hl
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (hge1 l hl)
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hlp : (l : ℝ) * (p : ℝ) ^ 2 ≤ 2 * x := by rw [← hcast]; linarith
    have hp2x : (p : ℝ) ^ 2 = ((p ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have hlt : (p : ℝ) ^ 2 * x ^ (1 / 3 : ℝ) < 2 * x := by nlinarith [hp2x, hlp, hlgt, hlpos]
    have hdiv : 2 * x / x ^ (1 / 3 : ℝ) = 2 * x ^ ((2 : ℝ) / 3) := by
      have h1 : x / x ^ (1 / 3 : ℝ) = x ^ ((2 : ℝ) / 3) := by
        nth_rewrite 1 [show x = x ^ (1 : ℝ) from (Real.rpow_one x).symm]
        rw [← Real.rpow_sub hxpos,
          show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
      rw [mul_div_assoc, h1]
    have hp2 : (p : ℝ) ^ 2 < 2 * x ^ ((2 : ℝ) / 3) := by
      rw [← hdiv]; exact (lt_div_iff₀ hx13).mpr hlt
    have hsq : (2 * x ^ (1 / 3 : ℝ)) ^ 2 = 4 * x ^ ((2 : ℝ) / 3) := by
      have h2 : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
        norm_num
      rw [mul_pow, h2]; norm_num
    have hplt : (p : ℝ) < 2 * x ^ (1 / 3 : ℝ) := by
      nlinarith [hp2, hsq, hx13, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    rw [hPall, hNp]
    simp only [Finset.mem_range]
    have hle : p ≤ ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor hplt.le
    omega
  -- `p` stays above `Pp`
  have hPp_lt : ∀ l ∈ Lq, ∀ p ∈ PsFun l, Pp < (p : ℝ) := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpp, h1, h2, -⟩ := hp
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (hge1 l hl)
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hle : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := hleL l hl
    have hLpos : (0 : ℝ) < x ^ ((5 * θ - 3) / 2 - ε) := Real.rpow_pos_of_pos hxpos _
    have hp2 : (p : ℝ) ^ 2 > x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
      have h1' : z q < (l : ℝ) * (p : ℝ) ^ 2 := by rw [← hcast]; exact h1
      have hlt1 : x / 2 < (l : ℝ) * (p : ℝ) ^ 2 := lt_trans hz1 h1'
      have h3 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε) = x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
        have hxpow : x / x ^ ((5 * θ - 3) / 2 - ε) = x ^ ((5 - 5 * θ) / 2 + ε) := by
          nth_rewrite 1 [show x = x ^ (1 : ℝ) from (Real.rpow_one x).symm]
          rw [← Real.rpow_sub hxpos,
            show (1 : ℝ) - ((5 * θ - 3) / 2 - ε) = (5 - 5 * θ) / 2 + ε by ring]
        have e1 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε)
            = 1 / 2 * (x / x ^ ((5 * θ - 3) / 2 - ε)) := by
          rw [div_div, div_mul_div_comm, one_mul]
        rw [e1, hxpow]; ring
      have h4 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε) ≤ (x / 2) / (l : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hlpos hle
      have h5 : (x / 2) / (l : ℝ) < (p : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hlpos]; linarith
      linarith [h3, h4, h5]
    have hPpsq : Pp ^ 2 = x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
      rw [hPp, div_pow]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : (x ^ ((5 - 5 * θ) / 4 + ε / 2)) ^ 2 = x ^ ((5 - 5 * θ) / 2 + ε) := by
        rw [sq, ← Real.rpow_add hxpos,
          show (5 - 5 * θ) / 4 + ε / 2 + ((5 - 5 * θ) / 4 + ε / 2)
            = (5 - 5 * θ) / 2 + ε by ring]
      rw [hs2, h2]
    have hpn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hPpnn : (0 : ℝ) ≤ Pp := hPp_pos.le
    nlinarith [hp2, hPpsq, hpn, hPpnn, hPp_pos]
  have stepA : |∑ l ∈ Lq, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lq, |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [abs_mul]
    nlinarith [hg l, abs_nonneg ((wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l))]
  have stepB : ∑ l ∈ Lq, |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hl1 : 1 ≤ l := hge1 l hl
    have h := wpsi_abs_wuWDiff_wuPPw2_le (z q) (h q) q (a q) l hh0 hl1
    rw [hPsFun]; exact h
  have hix : ∀ l ∈ Lq, ∀ p ∈ PsFun l, Real.log p ≤ Real.log (2 * x) := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpp, hb1, hb2, -⟩ := hp
    refine Real.log_le_log (by exact_mod_cast hpp.pos) ?_
    have hlpos : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hge1 l hl
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h3 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      nlinarith
    nlinarith [hb2, hcast, hlpos, hp2]
  have hthree : ∀ l ∈ Lq, ∑ p ∈ PsFun l, Real.log (2 * x)
      = Real.log (2 * x) * ∑ p ∈ Pall, (if p ∈ PsFun l then (1 : ℝ) else 0) := by
    intro l hl
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hPs_sub l hl)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have stepC : ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p
      ≤ Real.log (2 * x) * ∑ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ) := by
    have h1 : ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p
        ≤ ∑ l ∈ Lq, Real.log (2 * x) * ∑ p ∈ Pall, (if p ∈ PsFun l then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      refine (Finset.sum_le_sum (hix l hl)).trans (le_of_eq (hthree l hl))
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum]
    push_cast
    rfl
  -- the per-`p` count
  have stepE : ∀ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ)
      ≤ (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0) := by
    intro p _
    by_cases hPp' : Pp < (p : ℝ)
    · rw [if_pos hPp']
      by_cases hpp : p.Prime
      · by_cases hpdvd : p ∣ q
        · have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro l hl
            rw [Finset.mem_filter] at hl
            obtain ⟨hlq, hpPs⟩ := hl
            rw [hPsFun] at hpPs
            simp only [Finset.mem_filter, Finset.mem_range] at hpPs
            obtain ⟨-, -, -, -, hmod⟩ := hpPs
            have hmodp : l * p ^ 2 ≡ a q [MOD p] := hmod.of_dvd hpdvd
            have hzero : l * p ^ 2 ≡ 0 [MOD p] :=
              Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self p (by norm_num)) l)
            have haq : a q ≡ 0 [MOD p] := hmodp.symm.trans hzero
            have hpa : p ∣ a q := Nat.modEq_zero_iff_dvd.mp haq
            have hcop : (a q).Coprime p := Nat.Coprime.coprime_dvd_right hpdvd hac
            exact (hpp.coprime_iff_not_dvd.mp hcop.symm) hpa
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          have hden : (0 : ℝ) ≤ (p : ℝ) ^ 2 * (q : ℝ) := by positivity
          have h2 := div_nonneg hh0 hden
          linarith
        · have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
            have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
            nlinarith
          have hmem : ∀ l ∈ Lq.filter (fun l => p ∈ PsFun l), z q / (p : ℝ) ^ 2 < (l : ℝ) ∧
              (l : ℝ) ≤ z q / (p : ℝ) ^ 2 + h q / (p : ℝ) ^ 2 := by
            intro l hl
            rw [Finset.mem_filter] at hl
            obtain ⟨hlq, hpPs⟩ := hl
            rw [hPsFun] at hpPs
            simp only [Finset.mem_filter, Finset.mem_range] at hpPs
            obtain ⟨-, -, h1, h2, -⟩ := hpPs
            have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
            rw [hcast] at h1 h2
            refine ⟨?_, ?_⟩
            · rw [div_lt_iff₀ hp2pos]; linarith
            · rw [show z q / (p : ℝ) ^ 2 + h q / (p : ℝ) ^ 2 = (z q + h q) / (p : ℝ) ^ 2 by ring]
              rw [le_div_iff₀ hp2pos]; linarith
          have hmodq : ∀ l ∈ Lq.filter (fun l => p ∈ PsFun l),
              ∀ l' ∈ Lq.filter (fun l => p ∈ PsFun l), l ≡ l' [MOD q] := by
            intro l hl l' hl'
            have h1 : l * p ^ 2 ≡ a q [MOD q] := by
              have hpPs := (Finset.mem_filter.mp hl).2
              rw [hPsFun] at hpPs
              exact (Finset.mem_filter.mp hpPs).2.2.2.2
            have h2 : l' * p ^ 2 ≡ a q [MOD q] := by
              have hpPs := (Finset.mem_filter.mp hl').2
              rw [hPsFun] at hpPs
              exact (Finset.mem_filter.mp hpPs).2.2.2.2
            have h3 : p ^ 2 * l ≡ p ^ 2 * l' [MOD q] := by
              have h4 : l * p ^ 2 ≡ l' * p ^ 2 [MOD q] := h1.trans h2.symm
              rwa [mul_comm l (p ^ 2), mul_comm l' (p ^ 2)] at h4
            have hcop : q.gcd (p ^ 2) = 1 := (hpp.coprime_iff_not_dvd.mpr hpdvd).pow_left 2 |>.symm
            exact Nat.ModEq.cancel_left_of_coprime hcop h3
          have hkey := wpsi_card_le_div_of_modEq (Lq.filter (fun l => p ∈ PsFun l)) q
            (z q / (p : ℝ) ^ 2) (h q / (p : ℝ) ^ 2)
            (div_pos (by linarith) hp2pos) (by positivity) hq1 hmem hmodq
          have hrw : h q / (p : ℝ) ^ 2 / (q : ℝ) = h q / ((p : ℝ) ^ 2 * (q : ℝ)) := by
            rw [div_div, mul_comm]
          rw [hrw] at hkey
          exact hkey
      · have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          have hpPs := (Finset.mem_filter.mp hl).2
          rw [hPsFun] at hpPs
          exact hpp (Finset.mem_filter.mp hpPs).2.1
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        have hden : (0 : ℝ) ≤ (p : ℝ) ^ 2 * (q : ℝ) := by positivity
        have h2 := div_nonneg hh0 hden
        linarith
    · rw [if_neg hPp']
      have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        have hl' := Finset.mem_filter.mp hl
        exact hPp' (hPp_lt l hl'.1 p hl'.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  have stepF : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0)
      = (h q / (q : ℝ)) * (∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0))
        + ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hsplit : h q / (q : ℝ) * (1 / ((p : ℝ) ^ 2)) = h q / ((p : ℝ) ^ 2 * (q : ℝ)) := by
      rw [div_mul_div_comm, mul_one, mul_comm (q : ℝ) ((p : ℝ) ^ 2)]
    by_cases h : Pp < (p : ℝ)
    · simp only [h, if_true]; rw [hsplit]
    · simp only [h, if_false, mul_zero, add_zero]
  have S1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
      ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by
    have hstep : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
        ≤ (1 / Pp) * ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases hp : Pp < (p : ℝ)
      · have e1 : (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0) = 1 / ((p : ℝ) ^ 2) :=
          if_pos hp
        have e2 : (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) = 1 / (p : ℝ) := if_pos hp
        rw [e1, e2]
        have hppos : (0 : ℝ) < (p : ℝ) := by linarith
        have h2 : (1 : ℝ) / (p : ℝ) ≤ 1 / Pp := by
          rw [div_le_div_iff₀ hppos hPp_pos]; linarith
        have h3 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        calc (1 : ℝ) / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
          _ ≤ (1 / Pp) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h2 h3
      · have e1 : (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0) = 0 := if_neg hp
        have e2 : (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) = 0 := if_neg hp
        rw [e1, e2, mul_zero]
    have htail : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0)
        ≤ 1 + Real.log (Np : ℝ) := by
      have h1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0)
          ≤ ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum (fun p _ => by
          by_cases hp : Pp < (p : ℝ)
          · rw [if_pos hp]
          · rw [if_neg hp]; exact div_nonneg zero_le_one (Nat.cast_nonneg p))
      refine h1.trans ?_
      rw [hPall]; exact wpsi_sum_inv_range_succ_le Np
    have h1Pp : (1 : ℝ) / Pp ≤ 2 / Pp := by
      rw [div_le_div_iff₀ hPp_pos hPp_pos]; linarith
    have hnonneg : (0 : ℝ) ≤ 1 + Real.log (Np : ℝ) := by
      have : (0 : ℝ) ≤ Real.log (Np : ℝ) := by
        rcases Nat.eq_zero_or_pos Np with h | h
        · simp [h]
        · exact Real.log_nonneg (by exact_mod_cast h)
      linarith
    calc ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
        ≤ (1 / Pp) * ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) := hstep
      _ ≤ (1 / Pp) * (1 + Real.log (Np : ℝ)) := by
          exact mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by
          exact mul_le_mul_of_nonneg_right h1Pp hnonneg
  have S0 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) ≤ (Np : ℝ) + 1 := by
    have h1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) ≤ ∑ p ∈ Pall, (1 : ℝ) :=
      Finset.sum_le_sum (fun p _ => by
        by_cases hp : Pp < (p : ℝ)
        · rw [if_pos hp]
        · rw [if_neg hp]; exact zero_le_one)
    have h2 : ∑ p ∈ Pall, (1 : ℝ) = ((Np : ℝ) + 1) := by
      rw [hPall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [h2] at h1
    exact h1
  have hsum : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0)
      ≤ (h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1) := by
    rw [stepF]
    have h1 : (h q / (q : ℝ)) * (∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0))
        ≤ (h q / (q : ℝ)) * ((2 / Pp) * (1 + Real.log (Np : ℝ))) :=
      mul_le_mul_of_nonneg_left S1 (by positivity)
    linarith [h1, S0]
  calc |∑ l ∈ Lq, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lq, |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| := stepA
    _ ≤ ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p := stepB
    _ ≤ Real.log (2 * x) * ∑ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ) := stepC
    _ ≤ Real.log (2 * x) * ∑ p ∈ Pall,
          (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum stepE) hlog2x
    _ ≤ Real.log (2 * x) *
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum hlog2x

/-! ## The square-root count for a fixed residue class modulo `p ^ e`

The `l`-count in `wpsi_leaf_split118_wu_pp_square_small_l` needs the number of `p` in a window
with `l * p ^ 2 ≡ a [MOD q]` to be cut by `1 / q`: for each `l` those `p` fall into the
square roots of one residue class modulo `q`. Here is that count for an odd prime power.
Two solutions of `x ^ 2 ≡ c [MOD p ^ e]` with `p ∤ c` are equal or sum to `p ^ e`, so
there are at most two. -/


/-- For an odd prime `p` the congruence `x ^ 2 ≡ c [MOD p ^ e]` with `p ∤ c` has at most two
solutions `x < p ^ e`: any two of them are equal or sum to `p ^ e`. -/
private lemma wpsi_key_pair {p e x y : ℕ} (hp : p.Prime) (hpo : p ≠ 2) (_he : 1 ≤ e)
    (_hx : ¬ p ∣ x) (hy : ¬ p ∣ y) (h : x ^ 2 ≡ y ^ 2 [MOD p ^ e])
    (hle : x ≤ y) (hlt : y < p ^ e) :
    x = y ∨ x + y = p ^ e := by
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have hdvd : p ^ e ∣ y ^ 2 - x ^ 2 := (Nat.modEq_iff_dvd' (by nlinarith)).mp h
  rw [Nat.sq_sub_sq] at hdvd
  have hodd2 : ¬ p ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hp.ne_one h1
    · exact hpo h2
  rcases Nat.eq_or_lt_of_le hle with rfl | hltxy
  · exact Or.inl rfl
  have hA : 0 < y - x := by omega
  have hB : 0 < y + x := by omega
  have hne1 : (y + x) ≠ 0 := by omega
  have hne2 : (y - x) ≠ 0 := by omega
  by_cases hpA : p ∣ y - x
  · -- `p` divides the difference, so it cannot divide the sum
    have hpB : ¬ p ∣ y + x := by
      intro hB'
      have h2 : p ∣ (y - x) + (y + x) := Nat.dvd_add hpA hB'
      have h3 : (y - x) + (y + x) = 2 * y := by omega
      rw [h3] at h2
      rcases (hp.dvd_mul).mp h2 with h4 | h4
      · exact hodd2 h4
      · exact hy h4
    have hcop : (p ^ e).Coprime (y + x) :=
      (hp.coprime_pow_of_not_dvd hpB).symm
    have hd : p ^ e ∣ y - x := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
    have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · -- `p` does not divide the difference, so it must divide the sum
    have hcop : (p ^ e).Coprime (y - x) :=
      (hp.coprime_pow_of_not_dvd hpA).symm
    have hd : p ^ e ∣ y + x := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have hsum : y + x = p ^ e := by
      obtain ⟨t, ht⟩ := hd
      have ht1 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; omega
      have htge : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht1
      have hlt2 : y + x < 2 * p ^ e := by omega
      have htlt : t < 2 := by
        rw [ht] at hlt2
        exact Nat.lt_of_mul_lt_mul_left (by linarith : p ^ e * t < p ^ e * 2)
      have ht1' : t = 1 := by omega
      rw [ht1', mul_one] at ht
      exact ht
    exact Or.inr (by omega)

/-- For an odd prime `p` the congruence `x ^ 2 ≡ c [MOD p ^ e]` with `p ∤ c` has at most two
solutions `x < p ^ e`. -/
private lemma wpsi_card_sq_modEq_prime_pow_le_two {p e c : ℕ} (hp : p.Prime) (hpo : p ≠ 2)
    (_he : 1 ≤ e) (hc : ¬ p ∣ c) :
    ({x ∈ Finset.range (p ^ e) | x ^ 2 ≡ c [MOD p ^ e]}).card ≤ 2 := by
  classical
  set S : Finset ℕ := {x ∈ Finset.range (p ^ e) | x ^ 2 ≡ c [MOD p ^ e]} with hS
  have hmem : ∀ x ∈ S, x < p ^ e ∧ x ^ 2 ≡ c [MOD p ^ e] := by
    intro x hx
    rw [hS] at hx
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hpx : ∀ x ∈ S, ¬ p ∣ x := by
    intro x hx hd
    obtain ⟨hlt, hmod⟩ := hmem x hx
    have hmodp : x ^ 2 ≡ c [MOD p] := hmod.of_dvd (dvd_pow_self p (by omega))
    have h1 : p ∣ x ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hd x
    have h2 : x ^ 2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h1
    exact hc (Nat.modEq_zero_iff_dvd.mp (hmodp.symm.trans h2))
  rcases S.eq_empty_or_nonempty with hE | ⟨y, hy⟩
  · rw [hE]; simp
  · obtain ⟨hylt, hymod⟩ := hmem y hy
    have hsub : S ⊆ {y, p ^ e - y} := by
      intro x hx
      obtain ⟨hxlt, hxmod⟩ := hmem x hx
      have hmod : x ^ 2 ≡ y ^ 2 [MOD p ^ e] := hxmod.trans hymod.symm
      rcases le_total x y with hxy | hxy
      · have := wpsi_key_pair hp hpo _he (hpx x hx) (hpx y hy) hmod hxy hylt
        rcases this with h1 | h1
        · simp [h1]
        · have : x = p ^ e - y := by omega
          simp [this]
      · have hmod' : y ^ 2 ≡ x ^ 2 [MOD p ^ e] := hmod.symm
        have := wpsi_key_pair hp hpo _he (hpx y hy) (hpx x hx) hmod' hxy hxlt
        rcases this with h1 | h1
        · simp [h1.symm]
        · have : x = p ^ e - y := by omega
          simp [this]
    calc S.card ≤ (insert y ({p ^ e - y} : Finset ℕ)).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        have h3 := Finset.card_insert_le y ({p ^ e - y} : Finset ℕ)
        have h4 : ({p ^ e - y} : Finset ℕ).card = 1 := Finset.card_singleton _
        omega

/-! ## Assembling the count over the prime factors

A residue modulo `m * n` is determined by its residues modulo `m` and modulo `n` when the
two are coprime, so the solutions of `x ^ 2 ≡ c` inject into the pairs of solutions. Applied
over the prime factorisation this bounds the number of solutions modulo `q` by the product
of the counts modulo the prime powers. -/

/-- The solutions of `x ^ 2 ≡ c [MOD m * n]` inject into the pairs of solutions modulo `m` and
modulo `n` when `m` and `n` are coprime: a residue modulo `m * n` is determined by its residues
modulo `m` and modulo `n`. -/
private lemma wpsi_card_sq_modEq_coprime_mul {m n c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    ({x ∈ Finset.range (m * n) | x ^ 2 ≡ c [MOD m * n]}).card
      ≤ ({x ∈ Finset.range m | x ^ 2 ≡ c [MOD m]}).card
        * ({x ∈ Finset.range n | x ^ 2 ≡ c [MOD n]}).card := by
  classical
  set S : Finset ℕ := {x ∈ Finset.range (m * n) | x ^ 2 ≡ c [MOD m * n]} with hS
  set Tm : Finset ℕ := {x ∈ Finset.range m | x ^ 2 ≡ c [MOD m]} with hTm
  set Tn : Finset ℕ := {x ∈ Finset.range n | x ^ 2 ≡ c [MOD n]} with hTn
  have hmemS : ∀ x ∈ S, x < m * n ∧ x ^ 2 ≡ c [MOD m * n] := by
    intro x hx
    rw [hS] at hx
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hmap : ∀ x ∈ S, (x % m, x % n) ∈ Tm ×ˢ Tn := by
    intro x hx
    obtain ⟨hlt, hmod⟩ := hmemS x hx
    rw [Finset.mem_product, hTm, hTn]
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      have h1 : x % m ≡ x [MOD m] := by simp [Nat.ModEq]
      have h2 : (x % m) ^ 2 ≡ x ^ 2 [MOD m] := h1.pow 2
      have h3 : x ^ 2 ≡ c [MOD m] := hmod.of_dvd (dvd_mul_right m n)
      exact h2.trans h3
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      have h1 : x % n ≡ x [MOD n] := by simp [Nat.ModEq]
      have h2 : (x % n) ^ 2 ≡ x ^ 2 [MOD n] := h1.pow 2
      have h3 : x ^ 2 ≡ c [MOD n] := hmod.of_dvd (dvd_mul_left n m)
      exact h2.trans h3
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (x % m, x % n) = (y % m, y % n) → x = y := by
    intro x hx y hy heq
    obtain ⟨hxs, hxm⟩ := hmemS x hx
    obtain ⟨hys, hym⟩ := hmemS y hy
    have h1 : x % m = y % m := congrArg Prod.fst heq
    have h2 : x % n = y % n := congrArg Prod.snd heq
    have hm' : x ≡ y [MOD m] := h1
    have hn' : x ≡ y [MOD n] := h2
    rcases le_total x y with hle | hle
    · have hdm : m ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hm'
      have hdn : n ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hn'
      have hd : m * n ∣ y - x := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdm hdn
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hdm : m ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hm'.symm
      have hdn : n ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hn'.symm
      have hd : m * n ∣ x - y := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdm hdn
      have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  calc S.card ≤ (Tm ×ˢ Tn).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = Tm.card * Tn.card := Finset.card_product Tm Tn

/-- The same injection for a whole family of pairwise coprime factors. -/
private lemma wpsi_card_sq_modEq_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j)) (c : ℕ) :
    ({x ∈ Finset.range (∏ i ∈ s, a i) | x ^ 2 ≡ c [MOD ∏ i ∈ s, a i]}).card
      ≤ ∏ i ∈ s, ({x ∈ Finset.range (a i) | x ^ 2 ≡ c [MOD a i]}).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Nat.ModEq, Nat.mod_one]
  | insert i s hi ih =>
    have hpos_i : 0 < a i := hpos i (Finset.mem_insert_self i s)
    have hpos_s : ∀ j ∈ s, 0 < a j := fun j hj => hpos j (Finset.mem_insert_of_mem hj)
    have hcop_s : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Nat.Coprime (a j) (a k) :=
      fun j hj k hk hjk => hcop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have hcop_is : Nat.Coprime (a i) (∏ j ∈ s, a j) := by
      refine Nat.Coprime.prod_right (fun j hj => ?_)
      exact hcop i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    have hpos_prod : 0 < ∏ j ∈ s, a j := Finset.prod_pos hpos_s
    have hstep := wpsi_card_sq_modEq_coprime_mul hpos_i hpos_prod hcop_is (c := c)
    have hih := ih hpos_s hcop_s
    have hP : (∏ j ∈ insert i s, a j) = a i * ∏ j ∈ s, a j := Finset.prod_insert hi
    have hQ : (∏ j ∈ insert i s, ({x ∈ Finset.range (a j) | x ^ 2 ≡ c [MOD a j]}).card)
        = ({x ∈ Finset.range (a i) | x ^ 2 ≡ c [MOD a i]}).card
          * ∏ j ∈ s, ({x ∈ Finset.range (a j) | x ^ 2 ≡ c [MOD a j]}).card :=
      Finset.prod_insert hi
    rw [hP, hQ]
    exact hstep.trans (mul_le_mul_of_nonneg_left hih (by positivity))

/-! ## The count modulo a power of two

For an odd residue the congruence `x ^ 2 ≡ c` modulo `2 ^ e` has at most four solutions:
of the two halves `(x - y) / 2` and `(x + y) / 2` exactly one is even, so the whole power
of `2` sits in one factor and `x ≡ ± y` modulo `2 ^ (e - 1)`. -/

/-- For odd `y ≤ x` with `x ^ 2 ≡ y ^ 2 [MOD 2 ^ e]`, `e ≥ 3`: `x ≡ ± y` modulo `2 ^ (e - 1)`. -/
private lemma wpsi_two_pow_modEq_split_ge {e x y : ℕ} (he : 3 ≤ e) (hyx : y ≤ x)
    (hx2 : x ^ 2 ≡ y ^ 2 [MOD 2 ^ e]) (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) :
    x ≡ y [MOD 2 ^ (e - 1)] ∨ (x + y) % 2 ^ (e - 1) = 0 := by
  have hxodd : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hx
    · exact h
  have hyodd : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hy
    · exact h
  have hxm : x = 2 * (x / 2) + 1 := by
    have h := Nat.div_add_mod x 2
    rw [hxodd] at h; omega
  have hym : y = 2 * (y / 2) + 1 := by
    have h := Nat.div_add_mod y 2
    rw [hyodd] at h; omega
  have hxy2 : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hyx 2
  have hdvd : 2 ^ e ∣ (x + y) * (x - y) := by
    have h := (Nat.modEq_iff_dvd' hxy2).mp hx2.symm
    rw [Nat.sq_sub_sq] at h
    exact h
  have hdiff : x - y = 2 * (x / 2 - y / 2) := by rw [hxm, hym]; omega
  have hsum : x + y = 2 * (x / 2 + y / 2 + 1) := by rw [hxm, hym]; omega
  rw [hsum, hdiff] at hdvd
  have hfac : 2 * (x / 2 + y / 2 + 1) * (2 * (x / 2 - y / 2))
      = 4 * ((x / 2 + y / 2 + 1) * (x / 2 - y / 2)) := by ring
  rw [hfac] at hdvd
  have h2e : 2 ^ e = 4 * 2 ^ (e - 2) := by
    have h1 : e = (e - 2) + 2 := by omega
    rw [h1, pow_add]; norm_num; ring
  rw [h2e] at hdvd
  have hAB : 2 ^ (e - 2) ∣ (x / 2 + y / 2 + 1) * (x / 2 - y / 2) :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) hdvd
  have hBA : (x / 2 + y / 2 + 1) - (x / 2 - y / 2) = y := by rw [hym]; omega
  have hpow : 2 * 2 ^ (e - 2) = 2 ^ (e - 1) := by
    have h1 : e - 1 = e - 2 + 1 := by omega
    rw [h1, pow_succ]; ring
  by_cases ha : 2 ∣ x / 2 - y / 2
  · have hb : ¬ 2 ∣ (x / 2 + y / 2 + 1) := by
      intro hb'
      have h2 : 2 ∣ (x / 2 + y / 2 + 1) - (x / 2 - y / 2) := Nat.dvd_sub hb' ha
      rw [hBA] at h2
      exact hy h2
    have hcb : (x / 2 + y / 2 + 1).Coprime (2 ^ (e - 2)) :=
      Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hb
    have hA : 2 ^ (e - 2) ∣ (x / 2 - y / 2) :=
      Nat.Coprime.dvd_of_dvd_mul_left hcb.symm hAB
    obtain ⟨t, ht⟩ := hA
    have hxy : x - y = 2 ^ (e - 1) * t := by rw [hdiff, ht, ← mul_assoc, hpow]
    exact Or.inl (((Nat.modEq_iff_dvd' hyx).mpr ⟨t, hxy⟩).symm)
  · have hca : (x / 2 - y / 2).Coprime (2 ^ (e - 2)) :=
      Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two ha
    have hB : 2 ^ (e - 2) ∣ (x / 2 + y / 2 + 1) :=
      Nat.Coprime.dvd_of_dvd_mul_right hca.symm hAB
    obtain ⟨t, ht⟩ := hB
    refine Or.inr (Nat.dvd_iff_mod_eq_zero.mp ⟨t, ?_⟩)
    rw [hsum, ht, ← mul_assoc, hpow]

/-- `x ≡ ± y` modulo `2 ^ (e - 1)` for odd solutions of `x ^ 2 ≡ y ^ 2`, without the ordering. -/
private lemma wpsi_two_pow_modEq_split {e x y : ℕ} (he : 3 ≤ e) (hx2 : x ^ 2 ≡ y ^ 2 [MOD 2 ^ e])
    (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) :
    x ≡ y [MOD 2 ^ (e - 1)] ∨ (x + y) % 2 ^ (e - 1) = 0 := by
  rcases le_total y x with hle | hle
  · exact wpsi_two_pow_modEq_split_ge he hle hx2 hx hy
  · rcases wpsi_two_pow_modEq_split_ge he hle hx2.symm hy hx with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [Nat.add_comm]; exact h)

/-- A set of pairwise congruent naturals all below `2 * m` has at most two elements. -/
private lemma wpsi_card_le_two_of_pairwise_modEq {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hlt : ∀ x ∈ S, x < 2 * m) (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD m]) : S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]; simp
  · have hsub : S ⊆ {x0 % m, x0 % m + m} := by
      intro x hx
      have h2 : x % m = x0 % m := hpair x hx x0 hx0
      have h6 : x / m < 2 := by
        rw [Nat.div_lt_iff_lt_mul hm]
        have h8 := hlt x hx
        linarith
      have h7 : m * (x / m) + x % m = x := Nat.div_add_mod x m
      have h8 : x / m = 0 ∨ x / m = 1 := by interval_cases x / m <;> simp
      rcases h8 with h8 | h8
      · rw [h8] at h7
        simp only [Nat.mul_zero, Nat.zero_add] at h7
        simp [show x = x0 % m by omega]
      · rw [h8] at h7
        simp only [Nat.mul_one] at h7
        simp [show x = x0 % m + m by omega]
    calc S.card ≤ ({x0 % m, x0 % m + m} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        have h3 := Finset.card_insert_le (x0 % m) ({x0 % m + m} : Finset ℕ)
        have h4 : ({x0 % m + m} : Finset ℕ).card = 1 := Finset.card_singleton _
        omega

/-- For odd `c` the congruence `x ^ 2 ≡ c [MOD 2 ^ e]` has at most four solutions below `2 ^ e`. -/
private lemma wpsi_card_sq_modEq_two_pow_le_four {e c : ℕ} (hc : ¬ 2 ∣ c) :
    ({x ∈ Finset.range (2 ^ e) | x ^ 2 ≡ c [MOD 2 ^ e]}).card ≤ 4 := by
  classical
  rcases Nat.lt_or_ge e 3 with he | he
  · have h1 : (Finset.range (2 ^ e)).card ≤ 4 := by
      rw [Finset.card_range]
      interval_cases e <;> norm_num
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) h1
  · set S : Finset ℕ := {x ∈ Finset.range (2 ^ e) | x ^ 2 ≡ c [MOD 2 ^ e]} with hS
    have hmem : ∀ x ∈ S, x < 2 ^ e ∧ x ^ 2 ≡ c [MOD 2 ^ e] := by
      intro x hx
      rw [hS] at hx
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hodd : ∀ x ∈ S, ¬ 2 ∣ x := by
      intro x hx hd
      obtain ⟨-, hmod⟩ := hmem x hx
      have hmod2 : x ^ 2 ≡ c [MOD 2] := hmod.of_dvd (dvd_pow_self 2 (by omega))
      have h1 : 2 ∣ x ^ 2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hd x
      have h2 : x ^ 2 ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr h1
      exact hc (Nat.modEq_zero_iff_dvd.mp (hmod2.symm.trans h2))
    rcases S.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE]; simp
    · obtain ⟨hylt, hymod⟩ := hmem y hy
      have hm : 2 * 2 ^ (e - 1) = 2 ^ e := by
        conv_rhs => rw [show e = (e - 1) + 1 by omega]
        rw [pow_succ]; ring
      set m : ℕ := 2 ^ (e - 1) with hmdef
      have hmpos : 0 < m := pow_pos (by norm_num) _
      have hsub : S ⊆ {x ∈ Finset.range (2 ^ e) | x ≡ y [MOD m]} ∪
          {x ∈ Finset.range (2 ^ e) | (x + y) % m = 0} := by
        intro x hx
        obtain ⟨hxlt, hxmod⟩ := hmem x hx
        have hxy : x ^ 2 ≡ y ^ 2 [MOD 2 ^ e] := hxmod.trans hymod.symm
        rcases wpsi_two_pow_modEq_split he hxy (hodd x hx) (hodd y hy) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, h⟩)
      have hcardA : ({x ∈ Finset.range (2 ^ e) | x ≡ y [MOD m]}).card ≤ 2 := by
        refine wpsi_card_le_two_of_pairwise_modEq hmpos (fun x hx => ?_) (fun x hx x' hx' => ?_)
        · rw [hm]
          exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
      have hcardB : ({x ∈ Finset.range (2 ^ e) | (x + y) % m = 0}).card ≤ 2 := by
        refine wpsi_card_le_two_of_pairwise_modEq hmpos (fun x hx => ?_) (fun x hx x' hx' => ?_)
        · rw [hm]; exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        · have h1 : x + y ≡ 0 [MOD m] :=
            Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hx).2)
          have h2 : x' + y ≡ 0 [MOD m] :=
            Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hx').2)
          exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl y) (h1.trans h2.symm)
      calc S.card ≤ (({x ∈ Finset.range (2 ^ e) | x ≡ y [MOD m]} ∪
            {x ∈ Finset.range (2 ^ e) | (x + y) % m = 0})).card := Finset.card_le_card hsub
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ 2 + 2 := by omega

/-- The number of square roots of a residue modulo a prime power, per prime: at most `2` at an odd
prime and at most `4` at `2`. -/
private lemma wpsi_card_sq_modEq_prime_pow_le {p e c : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) :
    ({x ∈ Finset.range (p ^ e) | x ^ 2 ≡ c [MOD p ^ e]}).card
      ≤ if p = 2 then 4 else 2 := by
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    subst hp2
    exact wpsi_card_sq_modEq_two_pow_le_four hc
  · rw [if_neg hp2]
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have h1 : Finset.range (p ^ 0) = {0} := by simp
      rw [h1]
      have h2 : ({x ∈ ({0} : Finset ℕ) | x ^ 2 ≡ c [MOD p ^ 0]}).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb
        rw [ha.1, hb.1]
      omega
    · exact wpsi_card_sq_modEq_prime_pow_le_two hp hp2 he hc

/-- `∏_{p ∈ s} (if p = 2 then 4 else 2) ≤ 2 * 2 ^ #s`: at most one prime factor is `2`. -/
private lemma wpsi_prod_two_indicator_le (s : Finset ℕ) :
    ∏ p ∈ s, (if p = 2 then 4 else 2) ≤ 2 * 2 ^ s.card := by
  classical
  have hstep : ∀ p ∈ s, (if p = 2 then 4 else 2) = 2 * (if p = 2 then 2 else 1) := by
    intro p _
    split_ifs <;> norm_num
  have h1 : ∏ p ∈ s, (if p = 2 then (2:ℕ) else 1) ≤ 2 := by
    by_cases h2 : 2 ∈ s
    · rw [← Finset.mul_prod_erase s (fun p => (if p = 2 then (2:ℕ) else 1)) h2]
      rw [if_pos rfl]
      have h3 : ∏ p ∈ s.erase 2, (if p = 2 then (2:ℕ) else 1) = 1 := by
        refine Finset.prod_eq_one (fun p hp => ?_)
        rw [Finset.mem_erase] at hp
        rw [if_neg hp.1]
      rw [h3, mul_one]
    · rw [Finset.prod_eq_one (fun p hp => ?_)]
      · norm_num
      · rw [if_neg (by intro h; exact h2 (h ▸ hp))]
  calc ∏ p ∈ s, (if p = 2 then 4 else 2)
      = ∏ p ∈ s, (2 * (if p = 2 then 2 else 1)) := Finset.prod_congr rfl hstep
    _ = 2 ^ s.card * ∏ p ∈ s, (if p = 2 then 2 else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ s.card * 2 := Nat.mul_le_mul_left _ h1
    _ = 2 * 2 ^ s.card := by ring

/-! ## Assembling the count over the prime factors of `q`

The count is multiplicative over the prime powers of `q`, and `q` is their product. -/

/-- `q` is the product of its prime power factors. -/
private lemma wpsi_eq_prod_primeFactors_pow_factorization {q : ℕ} (hq0 : q ≠ 0) :
    q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
  have hdef : q.factorization.prod (fun x1 x2 => x1 ^ x2)
      = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
    simp only [Finsupp.prod, Nat.support_factorization]
  have hf : ∀ p ∈ q.factorization.support, Nat.Prime p := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact (Nat.mem_primeFactors.mp hp).1
  have h := Nat.factorization_prod_pow_eq_self hf
  have hP : q.factorization.prod (fun x1 x2 => x1 ^ x2) ≠ 0 := by
    rw [hdef]
    exact (Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)).ne'
  exact (Nat.factorization_inj hP hq0 h).symm.trans hdef

/-- The solutions of `x ^ 2 ≡ c [MOD q]` with `c` coprime to `q` number at most `2 * 2 ^ #q`,
`#q` being the number of distinct prime factors of `q`: the count is multiplicative over the prime
powers of `q`, at most `4` at the prime `2` and at most `2` at every odd prime. -/
private lemma wpsi_card_sq_modEq_le_two_mul_two_pow {q c : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime c q) :
    ({x ∈ Finset.range q | x ^ 2 ≡ c [MOD q]}).card ≤ 2 * 2 ^ q.primeFactors.card := by
  classical
  rcases Nat.eq_or_lt_of_le hq with h1 | hq2
  · subst h1
    have h2 : Finset.range 1 = ({0} : Finset ℕ) := by simp
    rw [h2]
    have h3 : ({x ∈ ({0} : Finset ℕ) | x ^ 2 ≡ c [MOD 1]}).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb
      rw [ha.1, hb.1]
    have h4 : (1 : ℕ).primeFactors = ∅ := by simp
    rw [h4]
    have h5 : 2 ^ (∅ : Finset ℕ).card = 1 := by simp
    rw [h5]
    omega
  · have hq0 : q ≠ 0 := by omega
    have hfac : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) :=
      wpsi_eq_prod_primeFactors_pow_factorization hq0
    have hpos : ∀ p ∈ q.primeFactors, 0 < p ^ (q.factorization p) := fun p hp =>
      pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have hcop : ∀ p ∈ q.primeFactors, ∀ r ∈ q.primeFactors, p ≠ r →
        Nat.Coprime (p ^ (q.factorization p)) (r ^ (q.factorization r)) := by
      intro p hp r hr hpr
      have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hr' : r.Prime := (Nat.mem_primeFactors.mp hr).1
      have hnd : ¬ p ∣ r := fun h => hpr ((Nat.dvd_prime hr').mp h |>.resolve_left hp'.ne_one)
      exact Nat.Coprime.pow _ _ (hp'.coprime_iff_not_dvd.mpr hnd)
    have hkey := wpsi_card_sq_modEq_prod_le q.primeFactors
      (fun p => p ^ (q.factorization p)) hpos hcop c
    rw [← hfac] at hkey
    refine hkey.trans ?_
    have hstep : ∏ p ∈ q.primeFactors, ({x ∈ Finset.range (p ^ (q.factorization p)) |
        x ^ 2 ≡ c [MOD p ^ (q.factorization p)]}).card
        ≤ ∏ p ∈ q.primeFactors, (if p = 2 then 4 else 2) := by
      apply Finset.prod_le_prod
      intro p hp
      have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
      have hpc : ¬ p ∣ c := by
        intro hd
        have hgcd : p ∣ Nat.gcd c q := Nat.dvd_gcd hd hpq
        have h1 : p ∣ 1 := by rw [← hc.gcd_eq_one]; exact hgcd
        exact hp'.ne_one (Nat.dvd_one.mp h1)
      exact wpsi_card_sq_modEq_prime_pow_le hp' hpc
    exact hstep.trans (wpsi_prod_two_indicator_le q.primeFactors)

/-! ## The two harmonic sums over the moduli

`∑_{q ≤ Q} d(q) ≤ Q (1 + log Q)` and `∑_{q ≤ Q} d(q) / q ≤ (1 + log Q) ^ 2`, by counting the
multiples of `d` in `[1, Q]` and swapping the order of summation. -/

/-- The multiples of `d` in `[1, Q]` reindexed as `m ↦ d * m`, `m ∈ [1, Q / d]`. -/
private lemma wpsi_sum_inv_of_dvd_le {Q d : ℕ} (hd : 1 ≤ d) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ))
      ≤ (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdnat : 0 < d := by omega
  have himg : (Finset.Icc 1 Q).filter (fun q => d ∣ q)
      = (Finset.Icc 1 (Q / d)).image (fun m => d * m) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, hm⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, hm.symm⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; rw [Nat.mul_zero] at hm; omega
        · exact h
      · rw [hm] at h2
        exact (Nat.le_div_iff_mul_le hdnat).mpr (by rw [Nat.mul_comm]; exact h2)
    · rintro ⟨m, ⟨hm1, hm2⟩, hm⟩
      refine ⟨⟨?_, ?_⟩, ⟨m, hm.symm⟩⟩
      · rw [← hm]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · rw [← hm]
        calc d * m = m * d := Nat.mul_comm d m
          _ ≤ Q := (Nat.le_div_iff_mul_le hdnat).mp hm2
  rw [himg, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hdnat hab)]
  calc ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / ((d * m : ℕ) : ℝ)
      = (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        push_cast
        field_simp
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (wpsi_sum_inv_Icc_le (Q / d)) (by positivity)

/-- `∑_{q = 1}^{Q} d(q) ≤ Q (1 + log Q)`, where `d(q)` is the number of divisors. -/
private lemma wpsi_sum_card_divisors_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ) ≤ (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
  classical
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hcard : ∀ q ∈ Finset.Icc 1 Q, q.divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ q) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
        le_trans (Nat.le_of_dvd (show 0 < q by omega) hdvd) hq2⟩, hdvd⟩
    · rintro ⟨⟨-, hle⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
  have hterm : ∀ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ)
      = ∑ d ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) else 0) := by
    intro q hq
    rw [hcard q hq, Finset.card_filter]
    push_cast
    rfl
  calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hterm
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have h1 : (∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) else 0))
            = (((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          rfl
        rw [h1]
        have e1 : (Finset.Icc 1 Q) = Finset.Ioc 0 Q := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [e1, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        calc ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 Q, (Q : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
              refine Finset.sum_le_sum (fun d hd => ?_)
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have hle : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := Nat.cast_div_le
              have hmul : ((Q / d : ℕ) : ℝ) * (d : ℝ) ≤ (Q : ℝ) := by
                calc ((Q / d : ℕ) : ℝ) * (d : ℝ) ≤ ((Q : ℝ) / (d : ℝ)) * (d : ℝ) :=
                      mul_le_mul_of_nonneg_right hle hdpos.le
                  _ = (Q : ℝ) := div_mul_cancel₀ (Q : ℝ) hdpos.ne'
              rw [mul_one_div, le_div_iff₀ hdpos]
              exact hmul
          _ = (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) := by rw [Finset.mul_sum]
          _ ≤ (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (wpsi_sum_inv_Icc_le Q) (by linarith)

/-! ## Summing the square-root count over `q`

`2 ^ ω(q) ≤ d(q)` and the divisor sums turn the pointwise bound into summable ones. -/

/-- `2 ^ ω(q) ≤ d(q)` for `q ≥ 1`: `d(q)` is the product over the prime factors of
`q.factorization p + 1`, and each such factor is at least `2`. -/
private lemma wpsi_two_pow_primeFactors_card_le_card_divisors {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rcases Nat.eq_or_lt_of_le hq with h1 | hq2
  · subst h1
    have h2 : (1 : ℕ).primeFactors = ∅ := by simp
    rw [h2]
    simp
  · have hq0 : q ≠ 0 := by omega
    rw [Nat.card_divisors hq0]
    have hterm : ∀ p ∈ q.primeFactors, (2 : ℕ) ≤ q.factorization p + 1 := by
      intro p hp
      have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
      have h1 : 1 ≤ q.factorization p := hpp.dvd_iff_one_le_factorization hq0 |>.mp hpq
      omega
    have hstep : ∏ _p ∈ q.primeFactors, (2 : ℕ) ≤ ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
      Finset.prod_le_prod hterm
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℕ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ q.primeFactors, (q.factorization p + 1) := hstep

/-- The divisors of `q ∈ [1, Q]` as the indicator of divisibility. -/
private lemma wpsi_card_divisors_eq_sum_ite {Q q : ℕ} (hq : q ∈ Finset.Icc 1 Q) :
    ((q.divisors.card : ℕ) : ℝ)
      = ∑ d ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) else 0) := by
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  have hcard : q.divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ q) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), le_trans (Nat.le_of_dvd (by omega) hdvd) hqQ⟩, hdvd⟩
    · rintro ⟨⟨-, hle⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [hcard, Finset.card_filter]
  push_cast
  rfl

/-- `∑_{q ≤ Q} d(q) / q ≤ (1 + log Q)^2`, by the divisor swap and the harmonic bound. -/
private lemma wpsi_sum_card_divisors_div_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ) / (q : ℝ)
      ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
  classical
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hterm : ∀ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ) / (q : ℝ)
      = ∑ d ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := by
    intro q hq
    rw [wpsi_card_divisors_eq_sum_ite hq, Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> ring
  calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ) / (q : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
          (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := Finset.sum_congr rfl hterm
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ q ∈ Finset.Icc 1 Q,
          (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 Q,
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        exact wpsi_sum_inv_of_dvd_le (Finset.mem_Icc.mp hd).1
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdQ : d ≤ Q := (Finset.mem_Icc.mp hd).2
        have hqd1 : 1 ≤ Q / d := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
          omega
        have hqdpos : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast hqd1
        have hlog : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
          refine Real.log_le_log hqdpos ?_
          exact_mod_cast Nat.div_le_self Q d
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) := by
        rw [mul_comm (1 + Real.log (Q : ℝ)), Finset.sum_mul]
    _ ≤ (1 + Real.log (Q : ℝ)) * (1 + Real.log (Q : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (wpsi_sum_inv_Icc_le Q) ?_
        have : (0 : ℝ) ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
        linarith
    _ = (1 + Real.log (Q : ℝ)) ^ 2 := by ring

/-- Summed in `q`: the number of square roots of a fixed residue class modulo `q` is at most
`2 * Q * (1 + log Q)`. -/
private lemma wpsi_sum_card_sq_modEq_le {Q : ℕ} (hQ : 1 ≤ Q) {c : ℕ → ℕ}
    (hc : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (c q) q) :
    ∑ q ∈ Finset.Icc 1 Q,
        (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
      ≤ 2 * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
        ≤ 2 * ((q.divisors.card : ℕ) : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have h1 : ({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card
        ≤ 2 * 2 ^ q.primeFactors.card := wpsi_card_sq_modEq_le_two_mul_two_pow hq1 (hc q hq)
    have h2 : 2 ^ q.primeFactors.card ≤ q.divisors.card :=
      wpsi_two_pow_primeFactors_card_le_card_divisors hq1
    have h3 : (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
        ≤ 2 * (2 : ℝ) ^ q.primeFactors.card := by
      have hA : (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
          ≤ ((2 * 2 ^ q.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast h1
      simpa using hA
    have h4 : (2 : ℝ) ^ q.primeFactors.card ≤ ((q.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  calc ∑ q ∈ Finset.Icc 1 Q, (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, 2 * ((q.divisors.card : ℕ) : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * ((Q : ℝ) * (1 + Real.log (Q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (wpsi_sum_card_divisors_le hQ) (by norm_num)
    _ = 2 * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by ring

/-- The same weighted by `1 / q`: at most `2 * (1 + log Q) ^ 2`. -/
private lemma wpsi_sum_card_sq_modEq_div_le {Q : ℕ} (hQ : 1 ≤ Q) {c : ℕ → ℕ}
    (hc : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (c q) q) :
    ∑ q ∈ Finset.Icc 1 Q,
        (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ) / (q : ℝ)
      ≤ 2 * (1 + Real.log (Q : ℝ)) ^ 2 := by
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ) / (q : ℝ)
        ≤ 2 * (((q.divisors.card : ℕ) : ℝ) / (q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1 : ({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card
        ≤ 2 * 2 ^ q.primeFactors.card := wpsi_card_sq_modEq_le_two_mul_two_pow hq1 (hc q hq)
    have h2 : 2 ^ q.primeFactors.card ≤ q.divisors.card :=
      wpsi_two_pow_primeFactors_card_le_card_divisors hq1
    have h3 : (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
        ≤ 2 * ((q.divisors.card : ℕ) : ℝ) := by
      have h4 : (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
          ≤ 2 * (2 : ℝ) ^ q.primeFactors.card := by
        have hA : (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ)
            ≤ ((2 * 2 ^ q.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast h1
        simpa using hA
      have h5 : (2 : ℝ) ^ q.primeFactors.card ≤ ((q.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have h6 := div_le_div_of_nonneg_right h3 hqpos.le
    refine h6.trans (le_of_eq ?_)
    rw [mul_div_assoc]
  calc ∑ q ∈ Finset.Icc 1 Q,
        (({x ∈ Finset.range q | x ^ 2 ≡ c q [MOD q]}).card : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, 2 * (((q.divisors.card : ℕ) : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ q ∈ Finset.Icc 1 Q, (((q.divisors.card : ℕ) : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (1 + Real.log (Q : ℝ)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (wpsi_sum_card_divisors_div_le hQ) (by norm_num)

/-! ## The `small_l` count for the prime squares

The `l` are at most `x^(1/3)`, so there are at most `x^(1/3)` of them; the `p` in a window of length
`h / (2 √(l z))` with `l p^2 ≡ a [MOD q]` number at most `2 * 2 ^ ω(q)` times the length over `q`
plus one; and `∑ 1/√l ≤ 2 √L` over the `l`. -/


/-- `∑_{l ≤ L} 1 / √l ≤ 2 √L`, by telescoping `2 (√l - √(l-1))`. -/
private lemma wpsi_sum_inv_sqrt_le (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, (1 : ℝ) / Real.sqrt (l : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
  have hterm : ∀ l ∈ Finset.Icc 1 L,
      (1 : ℝ) / Real.sqrt (l : ℝ) ≤ 2 * (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ)) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hsqrt : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hlpos
    have hprev_le : Real.sqrt ((l - 1 : ℕ) : ℝ) ≤ Real.sqrt (l : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have hle : (l - 1 : ℕ) ≤ l := Nat.sub_le _ _
      exact_mod_cast hle
    have hsq : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) := Real.mul_self_sqrt hlpos.le
    have hsq' : Real.sqrt ((l - 1 : ℕ) : ℝ) * Real.sqrt ((l - 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub hl1]; norm_num
    have hprod : (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ)) *
        (Real.sqrt (l : ℝ) + Real.sqrt ((l - 1 : ℕ) : ℝ)) = 1 := by
      nlinarith [hsq, hsq', hcast]
    have hsumle : Real.sqrt (l : ℝ) + Real.sqrt ((l - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (l : ℝ) := by
      linarith
    have hdiffnn : 0 ≤ Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ) := by linarith
    have h1 : (1 : ℝ) ≤ (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (l : ℝ)) := by
      calc (1 : ℝ) = (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ)) *
            (Real.sqrt (l : ℝ) + Real.sqrt ((l - 1 : ℕ) : ℝ)) := hprod.symm
        _ ≤ (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (l : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hsumle hdiffnn
    rw [div_le_iff₀ hsqrt]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hIcc : Finset.Icc 1 L = (Finset.range L).image (fun i : ℕ => i + 1) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨l - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have htel : ∑ l ∈ Finset.Icc 1 L, 2 * (Real.sqrt (l : ℝ) - Real.sqrt ((l - 1 : ℕ) : ℝ))
      = 2 * Real.sqrt (L : ℝ) := by
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega : ∀ a ∈ Finset.range L,
      ∀ b ∈ Finset.range L, a + 1 = b + 1 → a = b)]
    rw [← Finset.mul_sum]
    have h := Finset.sum_range_sub (fun i : ℕ => Real.sqrt (i : ℝ)) L
    have hcast : ∀ i : ℕ, ((i + 1 - 1 : ℕ) : ℝ) = (i : ℝ) := by
      intro i; simp
    -- rewrite each term
    have h1 : ∑ i ∈ Finset.range L, (Real.sqrt (((i + 1 : ℕ)) : ℝ) -
        Real.sqrt (((i + 1 - 1 : ℕ)) : ℝ)) = ∑ i ∈ Finset.range L,
          (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show i + 1 - 1 = i by omega]
    rw [h1, h]
    simp
  rw [← htel]
  exact hsum

/-- Counting lemma: if every `p ∈ T` lies in a fixed interval `(A, A + Δ]` of length `Δ`, and
`l * p ^ 2 ≡ a [MOD q]` with `l` and `a` invertible modulo `q`, then `T` has at most
`#{x < q | x ^ 2 ≡ l * a [MOD q]} * (Δ / q + 1)` elements. The map `p ↦ (l * p) % q` sends `T`
into the roots of `x ^ 2 ≡ l * a`, and each fibre is a single residue class modulo `q`. -/
private lemma wpsi_count_p_sq_modEq_le {q l a : ℕ} {A Δ : ℝ} (T : Finset ℕ)
    (hq : 1 ≤ q) (hlq : Nat.Coprime l q) (haq : Nat.Coprime a q)
    (hΔ : 0 ≤ Δ) (hA : 0 < A)
    (hint : ∀ p ∈ T, A < (p : ℝ) ∧ (p : ℝ) ≤ A + Δ ∧ l * p ^ 2 ≡ a [MOD q]) :
    (T.card : ℝ) ≤ ({x ∈ Finset.range q | x ^ 2 ≡ l * a [MOD q]}).card * (Δ / q + 1) := by
  classical
  set R : Finset ℕ := {x ∈ Finset.range q | x ^ 2 ≡ l * a [MOD q]} with hR
  set f : ℕ → ℕ := fun p => (l * p) % q with hf
  have hmap : Set.MapsTo f ↑T ↑R := by
    intro p hp
    obtain ⟨-, -, hmod⟩ := hint p hp
    have h1 : f p ≡ l * p [MOD q] := Nat.mod_modEq (l * p) q
    have h2 : (f p) ^ 2 ≡ (l * p) ^ 2 [MOD q] := h1.pow 2
    have h3 : (l * p) ^ 2 = l * (l * p ^ 2) := by ring
    have h4 : l * (l * p ^ 2) ≡ l * a [MOD q] := hmod.mul_left l
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [h3] at h2
    exact h2.trans h4
  have hfiber : ∀ r ∈ R, (T.filter (fun p => f p = r)).card ≤ Δ / q + 1 := by
    intro r hr
    have hpair : ∀ p ∈ T.filter (fun p => f p = r),
        ∀ p' ∈ T.filter (fun p => f p = r), p ≡ p' [MOD q] := by
      intro p hp p' hp'
      have h1 : f p = r := (Finset.mem_filter.mp hp).2
      have h2 : f p' = r := (Finset.mem_filter.mp hp').2
      have hmod1 : l * p ≡ r [MOD q] := by
        rw [← h1]; exact (Nat.mod_modEq (l * p) q).symm
      have hmod2 : l * p' ≡ r [MOD q] := by
        rw [← h2]; exact (Nat.mod_modEq (l * p') q).symm
      have h3 : l * p ≡ l * p' [MOD q] := hmod1.trans hmod2.symm
      have hgl : q.gcd l = 1 := by rw [Nat.gcd_comm]; exact hlq.gcd_eq_one
      exact Nat.ModEq.cancel_left_of_coprime hgl h3
    have hmem : ∀ p ∈ T.filter (fun p => f p = r),
        A < (p : ℝ) ∧ (p : ℝ) ≤ A + Δ := by
      intro p hp
      obtain ⟨h1, h2, -⟩ := hint p (Finset.mem_filter.mp hp).1
      exact ⟨h1, h2⟩
    have := wpsi_card_le_div_of_modEq (T.filter (fun p => f p = r)) q A Δ hA hΔ hq hmem hpair
    exact this
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  rw [hsum]
  push_cast
  calc ∑ r ∈ R, ((T.filter (fun p => f p = r)).card : ℝ)
      ≤ ∑ r ∈ R, (Δ / q + 1) := Finset.sum_le_sum hfiber
    _ = (R.card : ℝ) * (Δ / q + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ({x ∈ Finset.range q | x ^ 2 ≡ l * a [MOD q]}).card * (Δ / q + 1) := rfl

/-- The same with the root count bounded by `2 * 2 ^ ω(q)`. -/
private lemma wpsi_count_p_sq_modEq_le' {q l a : ℕ} {A Δ : ℝ} (T : Finset ℕ)
    (hq : 1 ≤ q) (hlq : Nat.Coprime l q) (haq : Nat.Coprime a q)
    (hΔ : 0 ≤ Δ) (hA : 0 < A)
    (hint : ∀ p ∈ T, A < (p : ℝ) ∧ (p : ℝ) ≤ A + Δ ∧ l * p ^ 2 ≡ a [MOD q]) :
    (T.card : ℝ) ≤ (2 * 2 ^ q.primeFactors.card : ℕ) * (Δ / q + 1) := by
  have h1 := wpsi_count_p_sq_modEq_le T hq hlq haq hΔ hA hint
  have h2 : ({x ∈ Finset.range q | x ^ 2 ≡ l * a [MOD q]}).card
      ≤ 2 * 2 ^ q.primeFactors.card :=
    wpsi_card_sq_modEq_le_two_mul_two_pow hq (Nat.coprime_mul_iff_left.mpr ⟨hlq, haq⟩)
  have h3 : (({x ∈ Finset.range q | x ^ 2 ≡ l * a [MOD q]}).card : ℝ)
      ≤ (2 * 2 ^ q.primeFactors.card : ℕ) := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ Δ / q + 1 := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right h3 h4)

/-- Per-`q` bound for the `small_l` sum: for `l ≤ x ^ (1/3)` the `p` in the window
`z < l p^2 ≤ z + h` with `l p^2 ≡ a [MOD q]` number at most `2 * 2 ^ ω(q)` times
`h / (2 √z √l q) + 1`, and summing the geometric `1/√l` factor over `l ≤ x^(1/3)` gives
`x ^ (θ - 1/3) / q + x ^ (1/3)`. -/
private lemma wpsi_small_l_per_q {θ ε x : ℝ} {q : ℕ} {g : ℕ → ℝ} {a : ℕ → ℕ} {h z : ℕ → ℝ}
    (hθ1 : θ ≤ 1) (hε : 0 < ε) (hx2 : 2 ≤ x) (hq1 : 1 ≤ q) (hac : (a q).Coprime q)
    (hg : ∀ n, |g n| ≤ 1)
    (hh : 0 ≤ h q ∧ h q ≤ x ^ θ) (hz : x / 2 < z q ∧ z q ≤ x) :
    |∑ l ∈ (((Finset.Icc 1 (⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊)).filter (fun l : ℕ => l.Coprime q)).filter
        (fun l : ℕ => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))),
        g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
          (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ)) := by
  classical
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hzpos : 0 < z q := by linarith [hz.1]
  have hh0 : 0 ≤ h q := hh.1
  have hxθle : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    rwa [Real.rpow_one] at h
  have hhle : h q ≤ x := le_trans hh.2 hxθle
  have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  set Lq : Finset ℕ :=
    ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l : ℕ => l.Coprime q)).filter
      (fun l : ℕ => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)) with hLq
  set P : ℕ → Finset ℕ := fun l => (Finset.range (⌊z q + h q⌋₊ + 1)).filter
      (fun p => p.Prime ∧ z q < ((l * p ^ 2 : ℕ) : ℝ) ∧ ((l * p ^ 2 : ℕ) : ℝ) ≤ z q + h q ∧
        l * p ^ 2 ≡ a q [MOD q]) with hP
  have hL1 : ∀ l ∈ Lq, 1 ≤ l := by
    intro l hl
    rw [hLq] at hl
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
  have hLcop : ∀ l ∈ Lq, Nat.Coprime l q := by
    intro l hl
    rw [hLq] at hl
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
  have hL13 : ∀ l ∈ Lq, (l : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    intro l hl
    rw [hLq] at hl
    exact (Finset.mem_filter.mp hl).2
  -- expand the weight into the sum of `log p` over the prime squares in the window
  have step1 : |∑ l ∈ Lq, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lq, ∑ p ∈ P l, Real.log p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul]
    have h3 := wpsi_abs_wuWDiff_wuPPw2_le (z q) (h q) q (a q) l hh0 (hL1 l hl)
    have h4 : |g l| * |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
        ≤ |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| := by
      calc |g l| * |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
          ≤ 1 * |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| :=
            mul_le_mul_of_nonneg_right (hg l) (abs_nonneg _)
        _ = |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| := one_mul _
    exact h4.trans h3
  have hPmem : ∀ l ∈ Lq, ∀ p ∈ P l, p.Prime ∧ z q < ((l * p ^ 2 : ℕ) : ℝ) ∧
      ((l * p ^ 2 : ℕ) : ℝ) ≤ z q + h q ∧ l * p ^ 2 ≡ a q [MOD q] ∧ p ≤ ⌊z q + h q⌋₊ := by
    intro l hl p hp
    rw [hP] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, by omega⟩
  have hp_le_2x : ∀ l ∈ Lq, ∀ p ∈ P l, (p : ℝ) ≤ 2 * x := by
    intro l hl p hp
    obtain ⟨hpp, hlt, hle, -, -⟩ := hPmem l hl p hp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
    have hp2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hL1 l hl
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at hle
    have hsq : (p : ℝ) ^ 2 ≤ (l : ℝ) * (p : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hl1
    have hzq : z q ≤ x := hz.2
    linarith
  have hlogbound : ∀ l ∈ Lq, ∀ p ∈ P l, Real.log p ≤ Real.log (2 * x) := by
    intro l hl p hp
    have hpp : p.Prime := (hPmem l hl p hp).1
    refine Real.log_le_log (by exact_mod_cast hpp.pos) ?_
    exact hp_le_2x l hl p hp
  -- the cardinality bound for each `l`
  have hcard : ∀ l ∈ Lq, ((P l).card : ℝ)
      ≤ (2 * 2 ^ q.primeFactors.card : ℕ) *
          (h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) / (q : ℝ) + 1) := by
    intro l hl
    have hl1 : 1 ≤ l := hL1 l hl
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hsqrl : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hlpos
    have hsqrtz : 0 < Real.sqrt (z q) := Real.sqrt_pos.mpr hzpos
    have hA : 0 < Real.sqrt (z q / (l : ℝ)) := Real.sqrt_pos.mpr (div_pos hzpos hlpos)
    have hΔnn : 0 ≤ Real.sqrt ((z q + h q) / (l : ℝ)) - Real.sqrt (z q / (l : ℝ)) := by
      refine sub_nonneg.mpr (Real.sqrt_le_sqrt ?_)
      refine div_le_div_of_nonneg_right ?_ hlpos.le
      linarith [hh0]
    have hint : ∀ p ∈ P l, Real.sqrt (z q / (l : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.sqrt (z q / (l : ℝ)) +
            (Real.sqrt ((z q + h q) / (l : ℝ)) - Real.sqrt (z q / (l : ℝ))) ∧
        l * p ^ 2 ≡ a q [MOD q] := by
      intro p hp
      obtain ⟨hpp, hlt, hle, hmod, -⟩ := hPmem l hl p hp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at hlt hle
      refine ⟨?_, ?_, hmod⟩
      · have h1 : z q / (l : ℝ) < (p : ℝ) ^ 2 := by
          rw [div_lt_iff₀ hlpos]; linarith
        have h2 : Real.sqrt (z q / (l : ℝ)) < Real.sqrt ((p : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (div_pos hzpos hlpos).le h1
        rwa [Real.sqrt_sq hppos.le] at h2
      · have h1 : (p : ℝ) ^ 2 ≤ (z q + h q) / (l : ℝ) := by
          rw [le_div_iff₀ hlpos]; linarith
        have h2 : Real.sqrt ((p : ℝ) ^ 2) ≤ Real.sqrt ((z q + h q) / (l : ℝ)) :=
          Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq hppos.le] at h2
        linarith
    have hcnt := wpsi_count_p_sq_modEq_le' (P l) hq1 (hLcop l hl) hac hΔnn hA hint
    refine hcnt.trans ?_
    have hΔb : Real.sqrt ((z q + h q) / (l : ℝ)) - Real.sqrt (z q / (l : ℝ))
        ≤ h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) := by
      have hdiv1 : Real.sqrt ((z q + h q) / (l : ℝ)) = Real.sqrt (z q + h q) / Real.sqrt (l : ℝ) :=
        Real.sqrt_div (by linarith [hh0]) _
      have hdiv2 : Real.sqrt (z q / (l : ℝ)) = Real.sqrt (z q) / Real.sqrt (l : ℝ) :=
        Real.sqrt_div hzpos.le _
      rw [hdiv1, hdiv2, ← sub_div]
      have hsqz : Real.sqrt (z q + h q) * Real.sqrt (z q + h q) = z q + h q :=
        Real.mul_self_sqrt (by linarith [hh0])
      have hsqz0 : Real.sqrt (z q) * Real.sqrt (z q) = z q := Real.mul_self_sqrt hzpos.le
      have hprod : (Real.sqrt (z q + h q) - Real.sqrt (z q)) *
          (Real.sqrt (z q + h q) + Real.sqrt (z q)) = h q := by nlinarith [hsqz, hsqz0]
      have hsle : Real.sqrt (z q) ≤ Real.sqrt (z q + h q) :=
        Real.sqrt_le_sqrt (by linarith [hh0])
      have hsum2 : 2 * Real.sqrt (z q) ≤ Real.sqrt (z q + h q) + Real.sqrt (z q) := by linarith
      have hdiff : Real.sqrt (z q + h q) - Real.sqrt (z q) ≤ h q / (2 * Real.sqrt (z q)) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (z q))]
        calc (Real.sqrt (z q + h q) - Real.sqrt (z q)) * (2 * Real.sqrt (z q))
            ≤ (Real.sqrt (z q + h q) - Real.sqrt (z q)) *
                (Real.sqrt (z q + h q) + Real.sqrt (z q)) :=
              mul_le_mul_of_nonneg_left hsum2 (by linarith)
          _ = h q := hprod
      calc (Real.sqrt (z q + h q) - Real.sqrt (z q)) / Real.sqrt (l : ℝ)
          ≤ (h q / (2 * Real.sqrt (z q))) / Real.sqrt (l : ℝ) :=
            div_le_div_of_nonneg_right hdiff hsqrl.le
        _ = h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) := by
            field_simp
    have hbrd : (Real.sqrt ((z q + h q) / (l : ℝ)) - Real.sqrt (z q / (l : ℝ))) / (q : ℝ) + 1
        ≤ h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) / (q : ℝ) + 1 :=
      add_le_add_left (div_le_div_of_nonneg_right hΔb hqpos.le) 1
    exact mul_le_mul_of_nonneg_left hbrd (by positivity)
  -- sum over `l`
  have hcard_sum : ∑ l ∈ Lq, ((P l).card : ℝ)
      ≤ (2 * 2 ^ q.primeFactors.card : ℕ) *
          (h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ)) := by
    have hsum_le : ∑ l ∈ Lq, ((P l).card : ℝ)
        ≤ ∑ l ∈ Lq, (2 * 2 ^ q.primeFactors.card : ℕ) *
            (h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) / (q : ℝ) + 1) :=
      Finset.sum_le_sum hcard
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- split the sum
    have hsplit : ∑ l ∈ Lq, (h q / (2 * Real.sqrt (z q) * Real.sqrt (l : ℝ)) / (q : ℝ) + 1)
        = (h q / (2 * Real.sqrt (z q) * (q : ℝ))) * (∑ l ∈ Lq, (1 : ℝ) / Real.sqrt (l : ℝ))
          + (Lq.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hL1 l hl
      have hsq : Real.sqrt (l : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hlpos).ne'
      field_simp
    rw [hsplit]
    have hsqsum : (∑ l ∈ Lq, (1 : ℝ) / Real.sqrt (l : ℝ)) ≤ 2 * x ^ (1 / 6 : ℝ) := by
      have hsub : Lq ⊆ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
        intro l hl
        refine Finset.mem_Icc.mpr ⟨hL1 l hl, ?_⟩
        exact Nat.le_floor (by exact_mod_cast hL13 l hl)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => by positivity)).trans
        ((wpsi_sum_inv_sqrt_le ⌊x ^ (1 / 3 : ℝ)⌋₊).trans ?_)
      have hfl : (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hsqrtle : Real.sqrt (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (x ^ (1 / 3 : ℝ)) :=
        Real.sqrt_le_sqrt hfl
      have hsqrtpow : Real.sqrt (x ^ (1 / 3 : ℝ)) = x ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
        norm_num
      rw [hsqrtpow] at hsqrtle
      linarith
    have hLq_card : (Lq.card : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      have hsub : Lq ⊆ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
        intro l hl
        refine Finset.mem_Icc.mpr ⟨hL1 l hl, ?_⟩
        exact Nat.le_floor (by exact_mod_cast hL13 l hl)
      have hc : Lq.card ≤ ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
        have := Finset.card_le_card hsub
        have hcardIcc : (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).card = ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
          rw [Nat.card_Icc]
          omega
        rw [hcardIcc] at this
        exact this
      exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
    have hcnonneg : (0 : ℝ) ≤ h q / (2 * Real.sqrt (z q) * (q : ℝ)) := by positivity
    nlinarith [hLq_card, hsqsum, hcnonneg]
  -- combine
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hstep2 : ∑ l ∈ Lq, ∑ p ∈ P l, Real.log p
      ≤ (∑ l ∈ Lq, ((P l).card : ℝ)) * Real.log (2 * x) := by
    calc ∑ l ∈ Lq, ∑ p ∈ P l, Real.log p
        ≤ ∑ l ∈ Lq, ((P l).card : ℝ) * Real.log (2 * x) := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          calc ∑ p ∈ P l, Real.log p ≤ ∑ p ∈ P l, Real.log (2 * x) :=
                Finset.sum_le_sum (fun p hp => hlogbound l hl p hp)
            _ = ((P l).card : ℝ) * Real.log (2 * x) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ l ∈ Lq, ((P l).card : ℝ)) * Real.log (2 * x) := by rw [Finset.sum_mul]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hbr : h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ)
      ≤ Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ) := by
    have h1 : h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ))
        = h q / Real.sqrt (z q) * x ^ (1 / 6 : ℝ) / (q : ℝ) := by
      field_simp
    rw [h1]
    have h2 : h q / Real.sqrt (z q) ≤ Real.sqrt 2 * x ^ (θ - 1 / 2 : ℝ) := by
      have hsqrtz_ge : Real.sqrt (x / 2) ≤ Real.sqrt (z q) :=
        Real.sqrt_le_sqrt (by linarith [hz.1])
      have hz2 : Real.sqrt x / Real.sqrt 2 ≤ Real.sqrt (z q) := by
        have h3 : Real.sqrt (x / 2) = Real.sqrt x / Real.sqrt 2 := Real.sqrt_div hxpos.le 2
        rwa [h3] at hsqrtz_ge
      have h4 : h q / Real.sqrt (z q) ≤ x ^ θ / (Real.sqrt x / Real.sqrt 2) :=
        div_le_div₀ (by positivity) hh.2 (by positivity) hz2
      have h5 : x ^ θ / (Real.sqrt x / Real.sqrt 2) = Real.sqrt 2 * x ^ (θ - 1 / 2 : ℝ) := by
        have hsqrtx : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
        rw [hsqrtx, div_div_eq_mul_div]
        rw [show x ^ θ * Real.sqrt 2 / x ^ (1 / 2 : ℝ)
            = Real.sqrt 2 * (x ^ θ / x ^ (1 / 2 : ℝ)) by field_simp]
        rw [← Real.rpow_sub hxpos]
      linarith [h4, h5]
    have h3 : h q / Real.sqrt (z q) * x ^ (1 / 6 : ℝ) / (q : ℝ)
        ≤ (Real.sqrt 2 * x ^ (θ - 1 / 2 : ℝ)) * x ^ (1 / 6 : ℝ) / (q : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hqpos.le
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h3' : h q / Real.sqrt (z q) * x ^ (1 / 6 : ℝ) / (q : ℝ)
        ≤ Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) := by
      refine h3.trans (le_of_eq ?_)
      congr 1
      rw [mul_assoc, ← Real.rpow_add hxpos]
      congr 1
      ring
    exact add_le_add_left h3' _
  have hmain : ∑ l ∈ Lq, ∑ p ∈ P l, Real.log p
      ≤ (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
          (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ)) := by
    have m1 : (∑ l ∈ Lq, ((P l).card : ℝ)) * Real.log (2 * x)
        ≤ ((2 * 2 ^ q.primeFactors.card : ℕ) *
            (h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ)))
            * Real.log (2 * x) := mul_le_mul_of_nonneg_right hcard_sum hlog2x_nn
    have m2 : ((2 * 2 ^ q.primeFactors.card : ℕ) *
            (h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ)))
            * Real.log (2 * x)
        = (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
            (h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ)) := by
      ring
    have m3 : (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
          (h q / (2 * Real.sqrt (z q) * (q : ℝ)) * (2 * x ^ (1 / 6 : ℝ)) + x ^ (1 / 3 : ℝ))
        ≤ (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
          (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    refine hstep2.trans ?_
    refine m1.trans ?_
    rw [m2]
    exact m3
  exact step1.trans hmain

/-- LEAF: the prime squares in the prime power part of display 1.5 against display 1.7, Wu 1993
page 111, for l at most x^(1/3). For p^2 = c mod q there are at most 2^(omega(q) + 2) residue
classes of p, so the count per q and l is at most that times (Delta_l / q + 1), Delta_l the length
of the p interval, at most h / (2 sqrt (l z)); summed, O(x^(theta - 1/6) log^3 x). Every B. Class MEDIUM. -/
private theorem wpsi_leaf_split118_wu_pp_square_small_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨C1, hC1pos, x1, hxC1⟩ :=
    wpsi_pow_saving_log_le 3 (θ := θ) (δ := 1 / 6) (A := A) (by norm_num) hA
  obtain ⟨C2, hC2pos, x2, hxC2⟩ :=
    wpsi_pow_saving_log_le 2 (θ := θ) (δ := 1 / 6) (A := A) (by norm_num) hA
  refine ⟨16 * Real.sqrt 2 * C1 + 8 * C2, by positivity,
    max x1 (max x2 (max 2 (Real.exp 1))), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1m : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2m : x2 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx2 : (2 : ℝ) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  have hlog2x_nn : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  set Q : ℕ := ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ with hQdef
  have hQnn : (0 : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := by positivity
  have hQle : (Q : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := Nat.floor_le hQnn
  have hlogB1 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hlogBpos : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
  have hQx : (Q : ℝ) ≤ x := by
    have h1 : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (θ - 1 / 2) := by
      rw [div_le_iff₀ hlogBpos]
      have h3 : 0 < x ^ (θ - 1 / 2) := Real.rpow_pos_of_pos hxpos _
      nlinarith
    have h2 : x ^ (θ - 1 / 2) ≤ x := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
      rwa [Real.rpow_one] at h
    linarith
  have hlogQ : Real.log (Q : ℝ) ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast hpos) hQx
  have h1logQ_nn : 0 ≤ 1 + Real.log (Q : ℝ) := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; norm_num
    · have hq : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
      linarith
  have h1logQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log x := by linarith
  -- the per-`q` bound
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      |∑ l ∈ (((Finset.Icc 1 (⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊)).filter
          (fun l : ℕ => l.Coprime q)).filter (fun l : ℕ => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))),
          g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
        ≤ (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
            (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact wpsi_small_l_per_q hθ1 hε hx2 hq1 (ha q) hg (hh q) (hz q)
  -- the two sums over the moduli
  have hSQd : ∑ q ∈ Finset.Icc 1 Q, ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ))
      ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
      positivity
    · refine le_trans ?_ (wpsi_sum_card_divisors_div_le hpos)
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have h2 : ((2 : ℝ) ^ q.primeFactors.card) ≤ ((q.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast wpsi_two_pow_primeFactors_card_le_card_divisors hq1
      exact div_le_div_of_nonneg_right h2 (by positivity)
  have hSQs : ∑ q ∈ Finset.Icc 1 Q, ((2 : ℝ) ^ q.primeFactors.card)
      ≤ (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, Nat.cast_zero,
        zero_mul]
      norm_num
    · refine le_trans ?_ (wpsi_sum_card_divisors_le hpos)
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      exact_mod_cast wpsi_two_pow_primeFactors_card_le_card_divisors hq1
  -- summing the per-`q` bound
  have hsum_bd : ∑ q ∈ Finset.Icc 1 Q,
        (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
            (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ))
      ≤ Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2
          + 2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ)))) := by
    have hterm : ∀ q ∈ Finset.Icc 1 Q,
        (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
            (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ))
          = Real.log (2 * x) *
              (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ))
                + 2 * x ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ q.primeFactors.card)) := by
      intro q hq
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∀ q ∈ Finset.Icc 1 Q,
        Real.log (2 * x) *
              (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ))
                + 2 * x ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ q.primeFactors.card))
          = Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) *
                ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ)))
            + Real.log (2 * x) * (2 * x ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ q.primeFactors.card)) := by
      intro q hq; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ hlog2x_nn
      exact mul_le_mul_of_nonneg_left hSQd (by positivity)
    · refine mul_le_mul_of_nonneg_left ?_ hlog2x_nn
      exact mul_le_mul_of_nonneg_left hSQs (by positivity)
  -- the final numerical bound
  have hAbs : Real.log (2 * x) *
        (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2
          + 2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ))))
      ≤ (16 * Real.sqrt 2 * C1 + 8 * C2) * x ^ θ / Real.log x ^ A := by
    have hsq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ h1logQ_nn h1logQ 2
    have hA' : Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2)
        ≤ 16 * Real.sqrt 2 * C1 * x ^ θ / Real.log x ^ A := by
      have hstep1 : Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2)
          ≤ (2 * Real.log x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (2 * Real.log x) ^ 2) := by
        refine mul_le_mul hlog2x ?_ (by positivity) (by linarith) <;>
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hstep2 : (2 * Real.log x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (2 * Real.log x) ^ 2)
          = 16 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (Real.log x) ^ 3 := by ring
      rw [hstep2] at hstep1
      have hstep3 : 16 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (Real.log x) ^ 3
          ≤ 16 * Real.sqrt 2 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 3 := by
        have hxpow : x ^ (θ - 1 / 3 : ℝ) ≤ x ^ (θ - 1 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have h4 : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (Real.log x) ^ 3 := by positivity
        nlinarith [hxpow, h4]
      have hstep4 : 16 * Real.sqrt 2 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 3
          ≤ 16 * Real.sqrt 2 * (C1 * (x ^ θ / Real.log x ^ A)) := by
        have h1 := hxC1 x hx1m
        have h5 : (0 : ℝ) ≤ 16 * Real.sqrt 2 := by positivity
        calc 16 * Real.sqrt 2 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 3
            = 16 * Real.sqrt 2 * (x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 3) := by ring
          _ ≤ 16 * Real.sqrt 2 * (C1 * (x ^ θ / Real.log x ^ A)) :=
              mul_le_mul_of_nonneg_left h1 h5
      have hstep5 : 16 * Real.sqrt 2 * (C1 * (x ^ θ / Real.log x ^ A))
          = 16 * Real.sqrt 2 * C1 * x ^ θ / Real.log x ^ A := by ring
      linarith [hstep1, hstep3, hstep4, hstep5]
    have hB' : Real.log (2 * x) * (2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ))))
        ≤ 8 * C2 * x ^ θ / Real.log x ^ A := by
      have hstep1 : Real.log (2 * x) * (2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ))))
          ≤ (2 * Real.log x) * (2 * x ^ (1 / 3 : ℝ) *
              ((x ^ (θ - 1 / 2) / Real.log x ^ B) * (2 * Real.log x))) := by
        have hQ' : (Q : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := hQle
        have hnn : (0 : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by positivity
        have hprod : (Q : ℝ) * (1 + Real.log (Q : ℝ))
            ≤ (x ^ (θ - 1 / 2) / Real.log x ^ B) * (2 * Real.log x) := by
          have a1 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
          have b1 : (Q : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := hQ'
          have b2 : (1 + Real.log (Q : ℝ)) ≤ 2 * Real.log x := h1logQ
          have b1nn : (0 : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := hQnn
          exact mul_le_mul b1 b2 (by linarith [hlogpos]) b1nn
        have h2 : (2 * x ^ (1 / 3 : ℝ)) * ((Q : ℝ) * (1 + Real.log (Q : ℝ)))
            ≤ (2 * x ^ (1 / 3 : ℝ)) * ((x ^ (θ - 1 / 2) / Real.log x ^ B) * (2 * Real.log x)) :=
          mul_le_mul_of_nonneg_left hprod hnn
        exact mul_le_mul hlog2x h2 (by positivity) (by linarith)
      have hstep2 : (2 * Real.log x) * (2 * x ^ (1 / 3 : ℝ) *
              ((x ^ (θ - 1 / 2) / Real.log x ^ B) * (2 * Real.log x)))
          = 8 * (x ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 2)) * (Real.log x) ^ 2 / Real.log x ^ B := by
        have hne : Real.log x ^ B ≠ 0 := hlogBpos.ne'
        field_simp
        ring
      rw [hstep2] at hstep1
      have hpow : x ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 2) = x ^ (θ - 1 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      rw [hpow] at hstep1
      have hstep3 : 8 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2 / Real.log x ^ B
          ≤ 8 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2 := by
        have h6 : (0 : ℝ) ≤ 8 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2 := by positivity
        rw [div_le_iff₀ hlogBpos]
        exact le_mul_of_one_le_right h6 hlogB1
      have hstep4 : 8 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2 ≤ 8 * C2 * x ^ θ / Real.log x ^ A := by
        have h1 := hxC2 x hx2m
        calc 8 * x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2
            = 8 * (x ^ (θ - 1 / 6 : ℝ) * (Real.log x) ^ 2) := by ring
          _ ≤ 8 * (C2 * (x ^ θ / Real.log x ^ A)) := by
              refine mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 8 * C2 * x ^ θ / Real.log x ^ A := by ring
      linarith [hstep1, hstep3, hstep4]
    have htot : Real.log (2 * x) *
          (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2
            + 2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ))))
        = Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2)
          + Real.log (2 * x) * (2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ)))) := by ring
    rw [htot]
    have hcomb : 16 * Real.sqrt 2 * C1 * x ^ θ / Real.log x ^ A
        + 8 * C2 * x ^ θ / Real.log x ^ A
        = (16 * Real.sqrt 2 * C1 + 8 * C2) * x ^ θ / Real.log x ^ A := by ring
    linarith [hA', hB', hcomb]
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
            (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
          g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          (2 * 2 ^ q.primeFactors.card : ℕ) * Real.log (2 * x) *
            (Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) / (q : ℝ) + x ^ (1 / 3 : ℝ)) :=
        Finset.sum_le_sum hper
    _ ≤ Real.log (2 * x) * (2 * Real.sqrt 2 * x ^ (θ - 1 / 3 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 2
          + 2 * x ^ (1 / 3 : ℝ) * ((Q : ℝ) * (1 + Real.log (Q : ℝ)))) := hsum_bd
    _ ≤ (16 * Real.sqrt 2 * C1 + 8 * C2) * x ^ θ / Real.log x ^ A := hAbs


section LargeLHeartbeat
set_option maxHeartbeats 900000

/-- LEAF: the prime squares in the same passage for l above x^(1/3). Count by p, which is at
least sqrt (x / (2 L)) = x^(epsilon / 2) up to constants and at most sqrt (2 x / x^(1/3)): for each
p and q at most h / (p^2 q) + 1 values of l in the class l = a p^(-2) mod q. Summed over p and q,
O(x^(theta - min(epsilon / 2, 1/6)) log^2 x). Every B. Class MEDIUM. -/

private theorem wpsi_leaf_split118_wu_pp_square_large_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  set δ1 : ℝ := (5 - 5 * θ) / 4 + ε / 2 with hδ1def
  have hδ1pos : 0 < δ1 := by
    have h1 : 0 ≤ (5 - 5 * θ) / 4 := by nlinarith
    rw [hδ1def]; linarith
  set δ : ℝ := min δ1 (1 / 6) with hδdef
  have hδpos : 0 < δ := lt_min hδ1pos (by norm_num)
  have hδle : δ ≤ δ1 := min_le_left _ _
  have hδ6 : δ ≤ 1 / 6 := min_le_right _ _
  obtain ⟨C₀, hC₀pos, xC, hxC⟩ := wpsi_pow_saving_log_le 3 (θ := θ) (δ := δ) (A := A) hδpos hA
  refine ⟨40 * Real.sqrt 2 * C₀, by positivity,
    max xC (max 2 (max (Real.exp 1) ((2 * Real.sqrt 2) ^ (2 / ε)))), ?_⟩
  intro x hx g hg a h z ha hh hz
  -- shrink the two big terms of the statement
  set Lset : ℕ → Finset ℕ := fun q =>
    ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
      (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) with hLset
  set Qf : ℕ := ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ with hQfdef
  have hxC' : xC ≤ x := le_trans (le_max_left _ _) hx
  have hxbig : max 2 (max (Real.exp 1) ((2 * Real.sqrt 2) ^ (2 / ε))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hxbig
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hxbig)
  have hxbig2 : (2 * Real.sqrt 2) ^ (2 / ε) ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hxbig)
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  have hlog2x_nn : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  set Pp : ℝ := x ^ ((5 - 5 * θ) / 4 + ε / 2) / Real.sqrt 2 with hPpdef
  set Np : ℕ := ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ with hNpdef
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hPp2 : 2 ≤ Pp := by
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have hpow : 2 * Real.sqrt 2 ≤ x ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 * Real.sqrt 2) ^ (2 / ε)) hxbig2 hε2.le
      have h2 : ((2 * Real.sqrt 2) ^ (2 / ε)) ^ (ε / 2) = 2 * Real.sqrt 2 := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
        have h3 : 2 / ε * (ε / 2) = 1 := by field_simp
        rw [h3, Real.rpow_one]
      linarith [h1, h2]
    have hδ1ge : ε / 2 ≤ δ1 := by
      have h3 : 0 ≤ (5 - 5 * θ) / 4 := by nlinarith
      rw [hδ1def]; linarith
    have hxpow : x ^ (ε / 2) ≤ x ^ δ1 := Real.rpow_le_rpow_of_exponent_le hx1 hδ1ge
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hPpdef, le_div_iff₀ hsqrt2]
    nlinarith [hpow, hxpow, hsq]
  have hper : ∀ q ∈ Finset.Icc 1 Qf,
      |∑ l ∈ Lset q, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
        ≤ Real.log (2 * x) *
            ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact wpsi_large_l_per_q hPpdef hNpdef hPp2 hθ1 hε hx2 hq1 (ha q) hg (hh q).1 (hh q).2 (hz q).1 (hz q).2
  have hQfnn : (0 : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := by positivity
  have hQfle : (Qf : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := Nat.floor_le hQfnn
  have hlogB : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hlogBpos : (0 : ℝ) < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
  have hSQ : ∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log x := by
    refine (wpsi_sum_inv_Icc_le Qf).trans ?_
    rcases Nat.eq_zero_or_pos Qf with h0 | hpos
    · rw [h0]; push_cast; rw [Real.log_zero]; linarith
    · have hQx : (Qf : ℝ) ≤ x := by
        have h1 : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (θ - 1 / 2) := by
          rw [div_le_iff₀ hlogBpos]
          have h3 := Real.rpow_pos_of_pos hxpos (θ - 1 / 2)
          nlinarith
        have h2 : x ^ (θ - 1 / 2) ≤ x := by
          have h3 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
          rwa [Real.rpow_one] at h3
        linarith
      have h1 : Real.log (Qf : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hpos) hQx
      linarith
  have hQf_x : (Qf : ℝ) ≤ x ^ (θ - 1 / 2) := by
    have h1 : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (θ - 1 / 2) := by
      rw [div_le_iff₀ hlogBpos]
      have h3 := Real.rpow_pos_of_pos hxpos (θ - 1 / 2)
      nlinarith
    exact hQfle.trans h1
  have hNp_le : (Np : ℝ) + 1 ≤ 3 * x ^ (1 / 3 : ℝ) := by
    have h1 : (Np : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
      rw [hNpdef]; exact Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hND : 1 + Real.log (Np : ℝ) ≤ 4 * Real.log x := by
    rcases Nat.eq_zero_or_pos Np with h0 | hpos
    · rw [h0]; push_cast; rw [Real.log_zero]; linarith
    · have hNpos : (0 : ℝ) < (Np : ℝ) := by exact_mod_cast hpos
      have hNx : (Np : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
        rw [hNpdef]; exact Nat.floor_le (by positivity)
      have hx13 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have h1 : Real.log (Np : ℝ) ≤ Real.log (2 * x ^ (1 / 3 : ℝ)) := by
        refine Real.log_le_log hNpos ?_
        linarith
      have h2 : Real.log (2 * x ^ (1 / 3 : ℝ)) = Real.log 2 + (1 / 3) * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hxpos]
      have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      linarith
  have h2Pp : 2 / Pp ≤ 2 * Real.sqrt 2 * x ^ (-δ1) := by
    rw [hPpdef, div_eq_mul_inv, inv_div, hδ1def, Real.rpow_neg hxpos.le]
    have hh : 2 * (Real.sqrt 2 / x ^ ((5 - 5 * θ) / 4 + ε / 2))
        = 2 * Real.sqrt 2 * (x ^ ((5 - 5 * θ) / 4 + ε / 2))⁻¹ := by ring
    rw [hh]
  have hscale : x ^ θ * (2 / Pp) ≤ 2 * Real.sqrt 2 * x ^ (θ - δ) := by
    have h1 := mul_le_mul_of_nonneg_left h2Pp (Real.rpow_pos_of_pos hxpos θ).le
    have h2 : x ^ θ * x ^ (-δ1) = x ^ (θ - δ1) := by
      rw [← Real.rpow_add hxpos]; ring_nf
    have h3 : x ^ (θ - δ1) ≤ x ^ (θ - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc x ^ θ * (2 / Pp) ≤ x ^ θ * (2 * Real.sqrt 2 * x ^ (-δ1)) := h1
      _ = 2 * Real.sqrt 2 * (x ^ θ * x ^ (-δ1)) := by ring
      _ = 2 * Real.sqrt 2 * x ^ (θ - δ1) := by rw [h2]
      _ ≤ 2 * Real.sqrt 2 * x ^ (θ - δ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hQN : (Qf : ℝ) * ((Np : ℝ) + 1) ≤ 3 * x ^ (θ - δ) := by
    have hQnn : (0 : ℝ) ≤ (Qf : ℝ) := Nat.cast_nonneg Qf
    have hx13nn : (0 : ℝ) ≤ x ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hxpos _).le
    have hNnn : (0 : ℝ) ≤ (Np : ℝ) + 1 := by positivity
    have hxr : (0 : ℝ) ≤ x ^ (θ - 1 / 2) := (Real.rpow_pos_of_pos hxpos _).le
    have h1 : (Qf : ℝ) * ((Np : ℝ) + 1) ≤ x ^ (θ - 1 / 2) * (3 * x ^ (1 / 3 : ℝ)) :=
      mul_le_mul hQf_x hNp_le hNnn hxr
    have h2 : x ^ (θ - 1 / 2) * (3 * x ^ (1 / 3 : ℝ)) = 3 * x ^ (θ - 1 / 6) := by
      rw [mul_comm (x ^ (θ - 1 / 2)) (3 * x ^ (1 / 3 : ℝ)), mul_assoc, ← Real.rpow_add hxpos,
        show (1 / 3 : ℝ) + (θ - 1 / 2) = θ - 1 / 6 by ring]
    have h3 : x ^ (θ - 1 / 6) ≤ x ^ (θ - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hT1 : x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x)
      ≤ 16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 := by
    have hB' : (0 : ℝ) ≤ 1 + Real.log (Np : ℝ) := by
      rcases Nat.eq_zero_or_pos Np with h0 | hpos
      · rw [h0]; push_cast; rw [Real.log_zero]; norm_num
      · have := Real.log_nonneg (show (1 : ℝ) ≤ (Np : ℝ) by exact_mod_cast hpos); linarith
    have h1 : x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) ≤
        (2 * Real.sqrt 2 * x ^ (θ - δ)) * (4 * Real.log x) :=
      mul_le_mul hscale hND hB' (by positivity)
    have hR : (0 : ℝ) < x ^ (θ - δ) := Real.rpow_pos_of_pos hxpos (θ - δ)
    have hL : (0 : ℝ) < Real.log x := hlogpos
    nlinarith [h1, hR, hL]
  have hLAST : Real.log (2 * x) *
      (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
        (Qf : ℝ) * ((Np : ℝ) + 1)) ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := by
    have hSnn : (0 : ℝ) ≤ x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
        (Qf : ℝ) * ((Np : ℝ) + 1) := by positivity
    have s1 := mul_le_mul_of_nonneg_right hlog2x_le hSnn
    have s2 : (2 * Real.log x) *
        (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
          (Qf : ℝ) * ((Np : ℝ) + 1))
        ≤ (2 * Real.log x) *
          (16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 + 3 * x ^ (θ - δ)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hT1 hQN) ?_
      have := hlogpos; linarith
    have s3 : (2 * Real.log x) *
        (16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 + 3 * x ^ (θ - δ))
        ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := by
      set R := x ^ (θ - δ) with hRdef
      set L := Real.log x with hLdef
      have hL1 : (1 : ℝ) ≤ L := hlog1
      have hR : (0 : ℝ) ≤ R := (Real.rpow_pos_of_pos hxpos _).le
      have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have h34 : (3 : ℝ) ≤ 4 * Real.sqrt 2 := by nlinarith
      have hmid : (3 : ℝ) * R ≤ 4 * Real.sqrt 2 * R * L ^ 2 := by
        have h1 : (3 : ℝ) * R ≤ (4 * Real.sqrt 2) * R := mul_le_mul_of_nonneg_right h34 hR
        have h8 : (0 : ℝ) ≤ 4 * Real.sqrt 2 * R := by positivity
        have h2 : (4 * Real.sqrt 2) * R ≤ (4 * Real.sqrt 2) * R * L ^ 2 := by
          calc (4 * Real.sqrt 2) * R = (4 * Real.sqrt 2 * R) * 1 := by ring
            _ ≤ (4 * Real.sqrt 2 * R) * L ^ 2 := mul_le_mul_of_nonneg_left hL2 h8
        linarith [h1, h2]
      have hsum : 16 * Real.sqrt 2 * R * L ^ 2 + 3 * R ≤ 20 * Real.sqrt 2 * R * L ^ 2 := by
        linarith [hmid]
      have hLnn : (0 : ℝ) ≤ 2 * L := by linarith
      calc (2 * L) * (16 * Real.sqrt 2 * R * L ^ 2 + 3 * R)
          ≤ (2 * L) * (20 * Real.sqrt 2 * R * L ^ 2) := mul_le_mul_of_nonneg_left hsum hLnn
        _ = 40 * Real.sqrt 2 * R * L ^ 3 := by ring
    exact le_trans s1 (le_trans s2 s3)
  calc ∑ q ∈ Finset.Icc 1 Qf, |∑ l ∈ Lset q, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|
      ≤ ∑ q ∈ Finset.Icc 1 Qf, Real.log (2 * x) *
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) :=
        Finset.sum_le_sum hper
    _ = Real.log (2 * x) * ∑ q ∈ Finset.Icc 1 Qf,
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (2 * x) * ∑ q ∈ Finset.Icc 1 Qf,
          ((x ^ θ / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q hq => ?_)) hlog2x_nn
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hle : h q / (q : ℝ) ≤ x ^ θ / (q : ℝ) := by
          rw [div_le_div_iff₀ hqpos hqpos]
          nlinarith [(hh q).2]
        have hC : (0 : ℝ) ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by positivity
        nlinarith [hle, hC]
    _ = Real.log (2 * x) *
          (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) *
              (∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ)) + (Qf : ℝ) * ((Np : ℝ) + 1)) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [div_eq_mul_inv]; ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.Icc 1 Qf).card = Qf := by
            rw [show Finset.Icc 1 Qf = (Finset.range Qf).image (fun i => i + 1) from ?_]
            · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
            · ext q
              simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨ha, hb⟩; exact ⟨q - 1, by omega, by omega⟩
              · rintro ⟨i, _, rfl⟩; omega
          rw [hc]
    _ ≤ Real.log (2 * x) *
          (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
            (Qf : ℝ) * ((Np : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hlog2x_nn
        have hC : (0 : ℝ) ≤ x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hSQ hC]
    _ ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := hLAST
    _ ≤ 40 * Real.sqrt 2 * C₀ * x ^ θ / Real.log x ^ A := by
        have h1 := hxC x hxC'
        have hK : (0 : ℝ) < 40 * Real.sqrt 2 := by positivity
        calc 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3
            = 40 * Real.sqrt 2 * (x ^ (θ - δ) * (Real.log x) ^ 3) := by ring
          _ ≤ 40 * Real.sqrt 2 * (C₀ * (x ^ θ / Real.log x ^ A)) :=
              mul_le_mul_of_nonneg_left h1 hK.le
          _ = 40 * Real.sqrt 2 * C₀ * x ^ θ / Real.log x ^ A := by ring

end LargeLHeartbeat


/-! ## Helpers for `wpsi_leaf_split118_wu_pp_higher`

The prime powers `p ^ k` with `k ≥ 3`: `wuPPw3` on them, the counting of `l` for each of them,
and the two summatory bounds `∑_{p ^ k ≤ N} log p` and `∑_{Y < p ^ k ≤ N} log p / p ^ k`. -/

private lemma wpsi_wuPPw3_nonneg' (n : ℕ) : 0 ≤ (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n := by
  dsimp only
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

private lemma wpsi_wuPPw3_apply_prime' {p : ℕ} (hp : p.Prime) : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) p = 0 := by
  dsimp only
  simp [hp]

private lemma wpsi_wuPPw3_apply_sq' {p : ℕ} (hp : p.Prime) : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (p ^ 2) = 0 := by
  dsimp only
  have hnp : ¬ (p ^ 2).Prime := by
    intro hs
    have h1 : 2 = 1 := Nat.Prime.eq_one_of_pow hs
    omega
  rw [if_neg hnp, if_pos ⟨p, hp, rfl⟩]

private lemma wpsi_wuPPw3_pow' {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (p ^ k) = Real.log p := by
  dsimp only
  have hnp : ¬ (p ^ k).Prime := by
    intro hs
    have h1 : k = 1 := Nat.Prime.eq_one_of_pow hs
    omega
  have hnsq : ¬ ∃ q, q.Prime ∧ p ^ k = q ^ 2 := by
    rintro ⟨q, hq, heq⟩
    have hdvd : q ∣ p ^ k := by
      rw [heq]
      exact ⟨q, by rw [pow_two]⟩
    have h2 : q ∣ p := hq.dvd_of_dvd_pow hdvd
    have h3 : p = q := (Nat.Prime.dvd_iff_eq hp hq.ne_one).mp h2
    rw [← h3] at heq
    have h4 : p ^ 2 < p ^ k := Nat.pow_lt_pow_of_lt hp.one_lt hk
    omega
  rw [if_neg hnp, if_neg hnsq, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- `wuPPw3` vanishes off the prime powers, so `Λ` does. -/
private lemma wpsi_wuPPw3_eq_zero_of_not_isPrimePow' {n : ℕ} (hn : ¬ IsPrimePow n) :
    (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n = 0 := by
  dsimp only
  have hnp : ¬ n.Prime := fun hs => hn hs.isPrimePow
  have hnsq : ¬ ∃ q, q.Prime ∧ n = q ^ 2 := by
    rintro ⟨q, hq, heq⟩
    exact hn ⟨q, 2, hq.prime, by norm_num, by rw [heq]⟩
  rw [if_neg hnp, if_neg hnsq, ArithmeticFunction.vonMangoldt_apply, if_neg hn]

/-- The prime powers `p ^ k` with `k ≥ 3` in `0 < n ≤ N`, as a double sum over `k ≥ 3` and `p`.
The terms `k = 1` and `k = 2` of the prime power decomposition vanish for a weight `f` that
kills primes and prime squares, as `wuPPw3` does. -/
private lemma wpsi_sum_isPrimePow_eq' {f : ℕ → ℝ}
    (h1 : ∀ p : ℕ, p.Prime → f p = 0) (h2 : ∀ p : ℕ, p.Prime → f (p ^ 2) = 0) (N : ℕ) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsPrimePow n), f n
      = ∑ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
          ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter
            (fun p => p.Prime), f (p ^ k) := by
  have hmain := Chebyshev.sum_PrimePow_eq_sum_sum (R := ℝ) (f := f) (x := (N : ℝ)) (by positivity)
  rw [Nat.floor_natCast (R := ℝ) N] at hmain
  rw [hmain]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hx3
    simp only [Finset.mem_Icc] at hx hx3
    have hxlt : ¬ (3 ≤ x) := fun h => hx3 ⟨h, hx.2⟩
    have hxge : 1 ≤ x := hx.1
    have hxle : x ≤ 2 := by omega
    interval_cases x
    · simp only [pow_one]
      exact Finset.sum_eq_zero (fun p hp => h1 p (Finset.mem_filter.mp hp).2)
    · exact Finset.sum_eq_zero (fun p hp => h2 p (Finset.mem_filter.mp hp).2)

/-- `∑_{k ∈ [3, K]} θ (N ^ (1/k)) ≤ log 4 * (2 log (2 N)) * N ^ (1/3)`, with `K` the number of
prime power exponents below `N`. -/
private lemma wpsi_theta_sum_le' (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
        Chebyshev.theta ((N : ℝ) ^ (1 / (k : ℝ)))
      ≤ Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  set K : ℕ := ⌊Real.log (N : ℝ) / Real.log 2⌋₊ with hK
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hKle : (K : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
    have h1 : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
    have h2 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      nlinarith [Real.log_two_gt_d9, hlogN]
    have h3 : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have h4 : (0 : ℝ) < Real.log 2 := hlog2pos
      linarith
    linarith
  have hstep1 : ∀ k ∈ Finset.Icc 3 K,
      Chebyshev.theta ((N : ℝ) ^ (1 / (k : ℝ))) ≤ Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hexp : (N : ℝ) ^ (1 / (k : ℝ)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      push_cast
      linarith
    calc Chebyshev.theta ((N : ℝ) ^ (1 / (k : ℝ)))
        ≤ Real.log 4 * (N : ℝ) ^ (1 / (k : ℝ)) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left hexp ?_
          have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
          linarith
  have hcard : ((Finset.Icc 3 K).card : ℝ) ≤ (K : ℝ) := by
    rcases Nat.lt_or_ge K 3 with h | h
    · rw [Finset.Icc_eq_empty (by omega)]
      simp
    · have hc : (Finset.Icc 3 K).card = K + 1 - 3 := Nat.card_Icc 3 K
      rw [hc]
      have h1 : K + 1 - 3 ≤ K := by omega
      exact_mod_cast h1
  calc ∑ k ∈ Finset.Icc 3 K, Chebyshev.theta ((N : ℝ) ^ (1 / (k : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 3 K, Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) := Finset.sum_le_sum hstep1
    _ = (Finset.Icc 3 K).card * (Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ)) := by
        have hc : (0 : ℝ) ≤ Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hcard hc
    _ ≤ (2 * Real.log (2 * (N : ℝ))) * (Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ)) := by
        have hc : (0 : ℝ) ≤ Real.log 4 * (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hKle hc
    _ = Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by ring

/-- `∑_{p ^ k ≤ N, k ≥ 3} log p` is `O (N ^ (1/3) log N)`. -/
private lemma wpsi_wuPPw3_sum_le' (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsPrimePow n), (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n
      ≤ Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  rw [wpsi_sum_isPrimePow_eq' (f := (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))) (fun p hp => wpsi_wuPPw3_apply_prime' hp)
    (fun p hp => wpsi_wuPPw3_apply_sq' hp) N]
  refine le_trans (le_of_eq ?_) (wpsi_theta_sum_le' N hN)
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Chebyshev.theta.eq_1]
  exact Finset.sum_congr rfl (fun p hp => wpsi_wuPPw3_pow' (Finset.mem_filter.mp hp).2 hk3)

/-- The same bound with the cut `n > Y` inserted, which can only decrease the sum. -/
private lemma wpsi_wuPPw3_sum_le_of_lt' (N : ℕ) (Y : ℝ) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsPrimePow n),
        (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0)
      ≤ Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  refine (Finset.sum_le_sum (fun n _ => ?_)).trans (wpsi_wuPPw3_sum_le' N hN)
  by_cases h : Y < (n : ℝ)
  · rw [if_pos h]
  · rw [if_neg h]
    exact wpsi_wuPPw3_nonneg' n

/-- For `N ≥ 1`, `∑_{p ≤ N} log p / p ≤ log (2N) * ∑_{m ≤ N} 1/m ≤ 2 (1 + log (2N)) ^ 2`. -/
private lemma wpsi_sum_log_div_le' (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) / (m : ℝ) ≤ 2 * (1 + Real.log (2 * (N : ℝ))) ^ 2 := by
  set t : ℝ := 1 + Real.log (2 * (N : ℝ)) with ht
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht1 : (1 : ℝ) ≤ t := by
    rw [ht]
    have : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by linarith)
    linarith
  have hstep : ∀ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) / (m : ℝ) ≤ t * (1 / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlogm : Real.log (m : ℝ) ≤ t := by
      rw [ht]
      have h2 : Real.log (m : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
        refine Real.log_le_log (by linarith) ?_
        have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        linarith
      linarith
    rw [div_le_iff₀ hmpos, one_div, mul_assoc, inv_mul_cancel₀ hmpos.ne', mul_one]
    exact hlogm
  calc ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 N, t * (1 / (m : ℝ)) := Finset.sum_le_sum hstep
    _ = t * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ t * (1 + Real.log (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (wpsi_sum_inv_Icc_le N) (by linarith)
    _ ≤ t * t := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [ht]
        have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2 : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
          rw [Real.log_mul (by norm_num) hNpos.ne']
          linarith
        linarith
    _ ≤ 2 * (1 + Real.log (2 * (N : ℝ))) ^ 2 := by
        rw [← ht]
        nlinarith [sq_nonneg t]

/-- The tail `∑_{Y < p ^ k ≤ N, k ≥ 3} log p / p ^ k` with the `Y`-saving: the `k`-th term is at
most `Y ^ (-(k-1)/k)` times `∑_{p ≤ N ^ (1/k)} log p / p`, and `(k-1)/k ≥ 2/3`. -/
private lemma wpsi_wuPPw3_div_sum_le' (N : ℕ) (Y : ℝ) (hN : 1 ≤ N) (hY1 : 1 ≤ Y) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsPrimePow n),
        (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0)
      ≤ 4 * (1 + Real.log (2 * (N : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ) := by
  rw [wpsi_sum_isPrimePow_eq' (f := fun n => if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0)
    (fun p hp => by rw [wpsi_wuPPw3_apply_prime' hp]; simp)
    (fun p hp => by rw [wpsi_wuPPw3_apply_sq' hp]; simp) N]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hYpos : (0 : ℝ) < Y := by linarith
  set t : ℝ := 1 + Real.log (2 * (N : ℝ)) with htdef
  have ht1 : (1 : ℝ) ≤ t := by
    rw [htdef]
    have h2 : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hstep : ∀ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
      ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter (fun p => p.Prime),
          (if Y < ((p ^ k : ℕ) : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (p ^ k) / ((p ^ k : ℕ) : ℝ) else 0)
        ≤ (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (2 * t ^ 2) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      push_cast
      ring
    have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hepos : 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [hcast]
      apply div_pos _ hkpos
      linarith
    have hterm : ∀ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter (fun p => p.Prime),
        (if Y < ((p ^ k : ℕ) : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (p ^ k) / ((p ^ k : ℕ) : ℝ) else 0)
          ≤ (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hpS
      have hpp : p.Prime := (Finset.mem_filter.mp hpS).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      rw [wpsi_wuPPw3_pow' hpp hk3]
      push_cast
      by_cases hY : Y < (p : ℝ) ^ k
      · rw [if_pos hY]
        have hkey : ((p : ℝ) ^ k) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = (p : ℝ) ^ (k - 1) := by
          rw [← Real.rpow_natCast ((p : ℝ)) k, ← Real.rpow_mul hppos.le]
          have hke : (k : ℝ) * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = ((k - 1 : ℕ) : ℝ) := by
            field_simp
          rw [hke, Real.rpow_natCast]
        have h2 : Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) < (p : ℝ) ^ (k - 1) := by
          rw [← hkey]
          exact Real.rpow_lt_rpow hYpos.le hY hepos
        have hpos1 : (0 : ℝ) < Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hYpos _
        have hpos2 : (0 : ℝ) < (p : ℝ) ^ (k - 1) := pow_pos hppos _
        have h3 : 1 / ((p : ℝ) ^ (k - 1)) < 1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) :=
          one_div_lt_one_div_of_lt hpos1 h2
        have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
          have h1 : (p : ℝ) ^ (k - 1 + 1) = (p : ℝ) ^ (k - 1) * (p : ℝ) := pow_succ _ _
          rwa [Nat.sub_add_cancel hk1] at h1
        have hsplit : Real.log (p : ℝ) / (p : ℝ) ^ k
            = (1 / (p : ℝ) ^ (k - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          rw [hpk, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul]
          ring
        rw [hsplit]
        calc (1 / (p : ℝ) ^ (k - 1)) * (Real.log (p : ℝ) / (p : ℝ))
            ≤ (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
              refine mul_le_mul_of_nonneg_right h3.le ?_
              positivity
          _ = (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := rfl
      · rw [if_neg hY]
        have h1 : (0 : ℝ) ≤ Real.log (p : ℝ) / (p : ℝ) := div_nonneg hlogp.le hppos.le
        have hpos1 : (0 : ℝ) < Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hYpos _
        have h2 : (0 : ℝ) ≤ 1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by positivity
        exact mul_nonneg h2 h1
    refine (Finset.sum_le_sum hterm).trans ?_
    have hSsub : (Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter (fun p => p.Prime)
        ⊆ Finset.Icc 1 N := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      simp only [Finset.mem_Icc]
      refine ⟨hp.1.1, ?_⟩
      have hb : (p : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) :=
        le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by positivity))
      have hle1 : (N : ℝ) ^ (1 / (k : ℝ)) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / (k : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
              rw [div_le_one hkpos]
              exact_mod_cast hk1
          _ = (N : ℝ) := Real.rpow_one _
      have hpN : (p : ℝ) ≤ (N : ℝ) := le_trans hb hle1
      exact_mod_cast hpN
    have hSsum : ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter (fun p => p.Prime),
        Real.log (p : ℝ) / (p : ℝ) ≤ 2 * t ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun x hx _ => ?_)).trans
        (wpsi_sum_log_div_le' N hN)
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have : (0 : ℝ) ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
      positivity
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hSsum (by positivity)
  refine (Finset.sum_le_sum hstep).trans ?_
  have hkey : ∀ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
      (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) ≤ 1 / Y ^ (2 / 3 : ℝ) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      push_cast
      ring
    have he3 : (2 / 3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [hcast, le_div_iff₀ hkpos]
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    have hmono : Y ^ (2 / 3 : ℝ) ≤ Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 he3
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hYpos _) hmono
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hKle : ((⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ 2 * t := by
    have h1 : ((⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      Nat.floor_le (by positivity)
    have h2 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      nlinarith [Real.log_two_gt_d9]
    have h3 : Real.log (N : ℝ) ≤ t := by
      rw [htdef]
      have h4 : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        linarith
      linarith
    linarith
  have hcard2 : ((Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊).card : ℝ) ≤ 2 * t := by
    rcases Nat.lt_or_ge ⌊Real.log (N : ℝ) / Real.log 2⌋₊ 3 with h | h
    · rw [Finset.Icc_eq_empty (by omega)]
      simp
      linarith
    · have hc : (Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊).card
          = ⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1 - 3 := Nat.card_Icc 3 _
      rw [hc]
      have h1 : ⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1 - 3 ≤ ⌊Real.log (N : ℝ) / Real.log 2⌋₊ := by
        omega
      exact le_trans (by exact_mod_cast h1) hKle
  calc ∑ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
        (1 / Y ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (2 * t ^ 2)
      ≤ ∑ k ∈ Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
          (1 / Y ^ (2 / 3 : ℝ)) * (2 * t ^ 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        exact mul_le_mul_of_nonneg_right (hkey k hk) (by positivity)
    _ = ((Finset.Icc 3 ⌊Real.log (N : ℝ) / Real.log 2⌋₊).card : ℝ)
          * ((1 / Y ^ (2 / 3 : ℝ)) * (2 * t ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * t) * ((1 / Y ^ (2 / 3 : ℝ)) * (2 * t ^ 2)) := by
        refine mul_le_mul_of_nonneg_right hcard2 (by positivity)
    _ = 4 * t ^ 3 / Y ^ (2 / 3 : ℝ) := by
        have hne : Y ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
        field_simp
        ring
    _ = 4 * (1 + Real.log (2 * (N : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ) := by rw [htdef]

private lemma wpsi_wuPPw3_zero' : (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) 0 = 0 := by
  have h : ¬ IsPrimePow (0 : ℕ) := by
    rintro ⟨p, k, hp, hk, hpk⟩
    have h1 : 0 < p ^ k := pow_pos (Nat.pos_of_ne_zero hp.1) k
    omega
  exact wpsi_wuPPw3_eq_zero_of_not_isPrimePow' h

/-- A sum over `range (N + 1)` of a weight that vanishes at `0` and off the prime powers is a sum
over the prime powers up to `N`. -/
private lemma wpsi_sum_range_eq' {f : ℕ → ℝ} (h0 : f 0 = 0)
    (hIP : ∀ n, ¬ IsPrimePow n → f n = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), f n = ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsPrimePow n), f n := by
  have h1 : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [h1, Finset.sum_insert (by simp), h0, zero_add]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro n hn hnf
  exact hIP n (fun h => hnf (Finset.mem_filter.mpr ⟨hn, h⟩))

/-- The count of `l` for a fixed `n`: the congruence `l n = a mod q` with `a` coprime to `q` puts
`l` in one residue class modulo `q`, so a window of length `h / n` holds at most `h / (n q) + 1`. -/
private lemma wpsi_higher_count_le' {q n : ℕ} {a : ℕ} {z h : ℝ} {Xl : ℕ}
    (hq1 : 1 ≤ q) (hac : Nat.Coprime a q) (hn : 1 ≤ n) (hz : 0 < z) (hh : 0 ≤ h) :
    (((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
        (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
          l * n ≡ a [MOD q])).card
      ≤ h / ((n : ℝ) * (q : ℝ)) + 1 := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hcop : Nat.Coprime n q
  · have hmem : ∀ l ∈ ((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
          (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            l * n ≡ a [MOD q]),
        z / (n : ℝ) < (l : ℝ) ∧ (l : ℝ) ≤ z / (n : ℝ) + h / (n : ℝ) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      obtain ⟨⟨hl1, hl2⟩, h1, h2, h3⟩ := hl
      have hln : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
      constructor
      · rw [div_lt_iff₀ hnpos]
        linarith [hln ▸ h1]
      · have h4 : (l : ℝ) ≤ (z + h) / (n : ℝ) := by
          rw [le_div_iff₀ hnpos]
          linarith [hln ▸ h2]
        have heq : (z + h) / (n : ℝ) = z / (n : ℝ) + h / (n : ℝ) := by field_simp
        exact heq ▸ h4
    have hmod : ∀ l ∈ ((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
          (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            l * n ≡ a [MOD q]),
        ∀ m ∈ ((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
          (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            l * n ≡ a [MOD q]), l ≡ m [MOD q] := by
      intro l hl m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl hm
      have h1 : l * n ≡ a [MOD q] := hl.2.2.2
      have h2 : m * n ≡ a [MOD q] := hm.2.2.2
      have hg1 : Nat.gcd q n = 1 := by rw [Nat.gcd_comm]; exact hcop.gcd_eq_one
      exact Nat.ModEq.cancel_right_of_coprime hg1 (h1.trans h2.symm)
    have := wpsi_card_le_div_of_modEq
      (((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
        (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
          l * n ≡ a [MOD q])) q (z / (n : ℝ)) (h / (n : ℝ))
      (by positivity) (by positivity) hq1 hmem hmod
    refine this.trans (le_of_eq ?_)
    rw [div_div]
  · have hempty : ((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
        (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
          l * n ≡ a [MOD q]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      obtain ⟨⟨hl1, hl2⟩, h1, h2, h3⟩ := hl
      have hgcd1 : Nat.gcd n q ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
      have hgcdpos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_left q (by omega)
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n q ≠ 1)
      have hpn : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left n q)
      have hpq : p ∣ q := hpdvd.trans (Nat.gcd_dvd_right n q)
      have h4 : l * n ≡ a [MOD p] := h3.of_dvd hpq
      have h5 : l * n ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpn l)
      have h6 : a ≡ 0 [MOD p] := h4.symm.trans h5
      have hpa : p ∣ a := Nat.modEq_zero_iff_dvd.mp h6
      have hg : p ∣ Nat.gcd a q := Nat.dvd_gcd hpa hpq
      have hcop2 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp hac
      rw [hcop2] at hg
      have hle1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hg
      have hp2 := hp.two_le
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ h / ((n : ℝ) * (q : ℝ)) := by positivity
    linarith

/-- The `q`-th term of the `higher` sum: the count of `l` for each prime power `p ^ k` gives a
`h / (p ^ k q) + 1` bound, summed with the two prime power tails. -/
private lemma wpsi_higher_per_q' {θ ε x Y : ℝ} {q N Xl : ℕ} {g : ℕ → ℝ} {a : ℕ → ℕ} {h z : ℕ → ℝ}
    (hY : Y = x ^ ε / 2) (hXl : Xl = ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊) (hN : N = ⌊z q + h q⌋₊)
    (hε : 0 < ε) (hθ1 : θ ≤ 1) (hx1 : 1 ≤ x) (hx2 : 2 ≤ x) (hY1 : 1 ≤ Y)
    (hq1 : 1 ≤ q) (hac : (a q).Coprime q)
    (hg : ∀ n, |g n| ≤ 1)
    (hh0 : 0 ≤ h q) (hh1 : h q ≤ x ^ θ)
    (hz1 : x / 2 < z q) (hz2 : z q ≤ x) :
    |∑ l ∈ (Finset.Icc 1 Xl).filter (fun l => l.Coprime q),
        g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
      ≤ (h q / (q : ℝ)) * (4 * (1 + Real.log (2 * (N : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
        + Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hxpos : (0 : ℝ) < x := by linarith
  have hzpos : 0 < z q := by linarith
  have hYpos : (0 : ℝ) < Y := by rw [hY]; positivity
  have hN1 : 1 ≤ N := by
    rw [hN]
    refine Nat.le_floor ?_
    push_cast
    linarith
  set Lset : Finset ℕ := (Finset.Icc 1 Xl).filter (fun l => l.Coprime q) with hLset
  have step1 : |∑ l ∈ Lset, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lset, ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul]
    have hl1 : 1 ≤ l := by
      rw [hLset] at hl
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    have h3 := wpsi_abs_wuWDiff_le (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) (h q) q (a q) l hh0 hl1
    have h4 : ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
        (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
          l * n ≡ a q [MOD q] then |(fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n| else 0)
        = ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hc : z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
          l * n ≡ a q [MOD q]
      · rw [if_pos hc, if_pos hc, abs_of_nonneg (wpsi_wuPPw3_nonneg' n)]
      · rw [if_neg hc, if_neg hc]
    calc |g l| * |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
        ≤ 1 * |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)| :=
          mul_le_mul_of_nonneg_right (hg l) (abs_nonneg _)
      _ = |(wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)| := by ring
      _ ≤ ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
            (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
              l * n ≡ a q [MOD q] then |(fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n| else 0) := h3
      _ = ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
            (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
              l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := h4
  have step2 : ∑ l ∈ Lset, ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
        (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
          l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0)
      = ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1), ∑ l ∈ Lset,
        (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
          l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := Finset.sum_comm
  have step3 : ∀ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
      ∑ l ∈ Lset, (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
          l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0)
        ≤ (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n * (h q / ((n : ℝ) * (q : ℝ)) + 1) else 0) := by
    intro n _
    by_cases hYn : Y < (n : ℝ)
    · rw [if_pos hYn]
      have hkey : ∑ l ∈ Lset, (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0)
          = ((Lset.filter (fun l => z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
              l * n ≡ a q [MOD q])).card : ℝ) * (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hkey]
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        rw [wpsi_wuPPw3_zero']
        have h1 : (0:ℝ) ≤ h q / ((0:ℝ) * (q:ℝ)) + 1 := by positivity
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        nlinarith [h1]
      · have hc := wpsi_higher_count_le' (q := q) (n := n) (a := a q) (z := z q) (h := h q)
          (Xl := Xl) hq1 hac hnpos hzpos hh0
        have hL : Lset.filter (fun l => z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q])
            = ((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
              (fun l => z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
                l * n ≡ a q [MOD q]) := by rw [hLset]
        have hnn : (0:ℝ) ≤ (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n := wpsi_wuPPw3_nonneg' n
        calc ((Lset.filter (fun l => z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
                l * n ≡ a q [MOD q])).card : ℝ) * (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n
            = ((((Finset.Icc 1 Xl).filter (fun l => l.Coprime q)).filter
                (fun l => z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
                  l * n ≡ a q [MOD q])).card : ℝ) * (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n := by rw [hL]
          _ ≤ (h q / ((n : ℝ) * (q : ℝ)) + 1) * (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n :=
              mul_le_mul_of_nonneg_right hc hnn
          _ = (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n * (h q / ((n : ℝ) * (q : ℝ)) + 1) := by ring
    · rw [if_neg hYn]
      refine le_of_eq (Finset.sum_eq_zero (fun l hl => ?_))
      rw [if_neg]
      intro hc
      obtain ⟨hc1, hc2, hc3⟩ := hc
      have hlX : (l : ℝ) ≤ (Xl : ℝ) := by
        rw [hLset] at hl
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
      have hnY : (n : ℝ) ≤ Y := not_lt.mp hYn
      have hln : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hXY : (Xl : ℝ) * Y ≤ x / 2 := by
        have hXl0 : (Xl : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
          rw [hXl]
          exact Nat.floor_le (by positivity)
        have hexp : (5 * θ - 3) / 2 - ε ≤ 1 - ε := by linarith
        have h1 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hexp
        have h3 : x ^ (1 - ε) * x ^ ε = x := by
          rw [← Real.rpow_add hxpos]
          have h4 : 1 - ε + ε = 1 := by ring
          rw [h4, Real.rpow_one]
        have h2 : x ^ (1 - ε) * (x ^ ε / 2) = x / 2 := by
          have h5 : x ^ (1 - ε) * (x ^ ε / 2) = (x ^ (1 - ε) * x ^ ε) / 2 := by ring
          rw [h5, h3]
        have h4 : (Xl : ℝ) * Y ≤ x ^ (1 - ε) * (x ^ ε / 2) := by
          rw [hY]
          exact mul_le_mul (le_trans hXl0 h1) le_rfl (by positivity) (by positivity)
        rwa [h2] at h4
      have hle : ((l * n : ℕ) : ℝ) ≤ x / 2 := by
        rw [hln]
        exact le_trans (mul_le_mul hlX hnY hn0 (by positivity)) hXY
      linarith [hz1]
  have step4 : ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
        (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n * (h q / ((n : ℝ) * (q : ℝ)) + 1) else 0)
      = (h q / (q : ℝ)) * (∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0))
        + ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1), (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hYn : Y < (n : ℝ)
    · rw [if_pos hYn, if_pos hYn, if_pos hYn]
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        simp [wpsi_wuPPw3_zero']
      · have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
        rw [mul_add, mul_one, div_eq_mul_inv, mul_inv]
        ring
    · rw [if_neg hYn, if_neg hYn, if_neg hYn]
      ring
  have step5 : (∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
        (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0))
      ≤ 4 * (1 + Real.log (2 * (N : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ) := by
    rw [wpsi_sum_range_eq'
      (f := fun n => if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0)
      (by simp only [Nat.cast_zero]; exact if_neg (by linarith))
      (fun n hn => by rw [wpsi_wuPPw3_eq_zero_of_not_isPrimePow' hn]; simp)
      (⌊z q + h q⌋₊), ← hN]
    exact wpsi_wuPPw3_div_sum_le' N Y hN1 hY1
  have step6 : (∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
        (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0))
      ≤ Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [wpsi_sum_range_eq' (f := fun n => if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0)
      (by simp only [Nat.cast_zero]; exact if_neg (by linarith))
      (fun n hn => by rw [wpsi_wuPPw3_eq_zero_of_not_isPrimePow' hn]; simp)
      (⌊z q + h q⌋₊), ← hN]
    exact wpsi_wuPPw3_sum_le_of_lt' N Y hN1
  calc |∑ l ∈ Lset, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
      ≤ ∑ l ∈ Lset, ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := step1
    _ = ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1), ∑ l ∈ Lset,
          (if z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q ∧
            l * n ≡ a q [MOD q] then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := step2
    _ ≤ ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n * (h q / ((n : ℝ) * (q : ℝ)) + 1) else 0) :=
        Finset.sum_le_sum step3
    _ = (h q / (q : ℝ)) * (∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1),
          (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n / (n : ℝ) else 0))
        + ∑ n ∈ Finset.range (⌊z q + h q⌋₊ + 1), (if Y < (n : ℝ) then (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) n else 0) := step4
    _ ≤ (h q / (q : ℝ)) * (4 * (1 + Real.log (2 * (N : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
        + Real.log 4 * (2 * Real.log (2 * (N : ℝ))) * (N : ℝ) ^ (1 / 3 : ℝ) := by
        have hq' : (0 : ℝ) ≤ h q / (q : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left step5 hq', step6]

/-- LEAF: the prime powers p^k with k at least 3 in the same passage, for every l. There are
O(x^(1/3) log x) pairs (p, k) with p^k at most 2 x, the count per pair and q is at most
h / (p^k q) + 1, and p^k at least z / L is at least x^epsilon / 2, so the sum over q at most
x^(theta - 1/2) and the tail over p is O(x^(theta - 1/6) log x) plus a power saving.
Every B. Class MEDIUM. -/
private theorem wpsi_leaf_split118_wu_pp_higher :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨C₁, hC₁pos, xC₁, hxC₁⟩ :=
    wpsi_pow_saving_log_le 4 (θ := θ) (δ := 2 * ε / 3) (A := A) (by linarith) hA
  obtain ⟨C₂, hC₂pos, xC₂, hxC₂⟩ :=
    wpsi_pow_saving_log_le 1 (θ := θ) (δ := 1 / 6) (A := A) (by norm_num) hA
  refine ⟨512 * 2 ^ (2 / 3 : ℝ) * C₁ + 6 * 2 ^ (1 / 3 : ℝ) * Real.log 4 * C₂,
    by positivity, max xC₁ (max xC₂ (max 2 (max (Real.exp 1) (2 ^ (1 / ε) + 4)))), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hxC₁' : xC₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxC₂' : xC₂ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx2 : (2 : ℝ) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hx)))
  have hxE : 2 ^ (1 / ε) + 4 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hx)))
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  set Y : ℝ := x ^ ε / 2 with hYdef
  have hYpos : (0 : ℝ) < Y := by rw [hYdef]; positivity
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hYdef, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 ^ (1 / ε) ≤ x := by linarith
    have h2 : (2 : ℝ) ^ ((1 / ε) * ε) ≤ x ^ ε := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow (by positivity) h1 hε.le
    have h3 : (1 / ε) * ε = 1 := by
      rw [one_div]
      exact inv_mul_cancel₀ hε.ne'
    rw [h3, Real.rpow_one] at h2
    linarith
  set Xl : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hXldef
  set Qf : ℕ := ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ with hQfdef
  have hper : ∀ q ∈ Finset.Icc 1 Qf,
      |∑ l ∈ (Finset.Icc 1 Xl).filter (fun l => l.Coprime q),
          g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
        ≤ (h q / (q : ℝ)) *
            (4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
          + Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
              * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact wpsi_higher_per_q' (Y := Y) (N := ⌊z q + h q⌋₊) (Xl := Xl) hYdef hXldef rfl
      hε hθ1 hx1 hx2 hY1 hq1 (ha q) hg (hh q).1 (hh q).2 (hz q).1 (hz q).2
  have hNle : ∀ q : ℕ, ((⌊z q + h q⌋₊ : ℕ) : ℝ) ≤ 2 * x := by
    intro q
    have h1 : ((⌊z q + h q⌋₊ : ℕ) : ℝ) ≤ z q + h q :=
      Nat.floor_le (by linarith [(hz q).1, (hh q).1])
    have h2 : z q + h q ≤ x + x ^ θ := by linarith [(hz q).2, (hh q).2]
    have h3 : x ^ θ ≤ x := by
      have h4 := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
      rwa [Real.rpow_one] at h4
    linarith
  have hNq1 : ∀ q : ℕ, 1 ≤ ⌊z q + h q⌋₊ := by
    intro q
    refine Nat.le_floor ?_
    push_cast
    have h1 := (hz q).1
    have h2 := (hh q).1
    linarith
  have hNqpos : ∀ q : ℕ, (0 : ℝ) < ((⌊z q + h q⌋₊ : ℕ) : ℝ) :=
    fun q => by exact_mod_cast hNq1 q
  have hNq2 : ∀ q : ℕ, (1 : ℝ) ≤ 2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ) := by
    intro q
    have h1 : (1 : ℝ) ≤ ((⌊z q + h q⌋₊ : ℕ) : ℝ) := by exact_mod_cast hNq1 q
    linarith
  have hlogN : ∀ q : ℕ, Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) ≤ 3 * Real.log x := by
    intro q
    have h2x : (2 : ℝ) * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ≤ 4 * x := by linarith [hNle q]
    have h1 : Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) ≤ Real.log (4 * x) :=
      Real.log_le_log (by linarith [hNqpos q]) h2x
    have h2 : Real.log (4 * x) = Real.log 4 + Real.log x :=
      Real.log_mul (by norm_num) hxpos.ne'
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h4 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  have hYpow : Y ^ (2 / 3 : ℝ) = x ^ (2 * ε / 3) / 2 ^ (2 / 3 : ℝ) := by
    rw [hYdef, Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hA1b : ∀ q : ℕ,
      4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ)
        ≤ 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 / x ^ (2 * ε / 3) := by
    intro q
    have hp2 : (0 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hxp : (0 : ℝ) < x ^ (2 * ε / 3) := Real.rpow_pos_of_pos hxpos _
    have hcube : (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 ≤ 64 * (Real.log x) ^ 3 := by
      have hbase : (0 : ℝ) ≤ 1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) := by
        have h5 : (0 : ℝ) ≤ Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) :=
          Real.log_nonneg (by linarith [hNq2 q])
        linarith
      have hle : 1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) ≤ 4 * Real.log x := by
        linarith [hlogN q]
      calc (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3
          ≤ (4 * Real.log x) ^ 3 := pow_le_pow_left₀ hbase hle 3
        _ = 64 * (Real.log x) ^ 3 := by ring
    have hLHS : 4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ)
        = 4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 * 2 ^ (2 / 3 : ℝ)
            / x ^ (2 * ε / 3) := by
      rw [hYpow, div_div_eq_mul_div]
    rw [hLHS]
    refine div_le_div_of_nonneg_right ?_ hxp.le
    nlinarith [hcube, hp2]
  have hA2b : ∀ q : ℕ,
      Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
          * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)
        ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ) := by
    intro q
    have hN0 : (0 : ℝ) ≤ ((⌊z q + h q⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow : ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) := by
      calc ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (2 * x) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hN0 (hNle q) (by norm_num)
        _ = x ^ (1 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hxpos.le]
            ring
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
    have h1 : Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
        ≤ Real.log 4 * (2 * (3 * Real.log x)) := by
      refine mul_le_mul_of_nonneg_left ?_ hlog4
      linarith [hlogN q]
    have h2 : (0 : ℝ) ≤ ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg hN0 _
    calc Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
          * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)
        ≤ (Real.log 4 * (2 * (3 * Real.log x)))
            * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (Real.log 4 * (2 * (3 * Real.log x))) * (x ^ (1 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left hpow ?_
          have h3 : (0 : ℝ) ≤ Real.log x := hlogpos.le
          have h5 : (0 : ℝ) ≤ Real.log 4 := hlog4
          positivity
      _ = 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ) := by ring
  have hSQ : ∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log x := by
    refine (wpsi_sum_inv_Icc_le Qf).trans ?_
    rcases Nat.eq_zero_or_pos Qf with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith [hlog1]
    · have hQx : (Qf : ℝ) ≤ x := by
        rw [hQfdef]
        refine (Nat.floor_le (by positivity)).trans ?_
        have hlogBpos : (0 : ℝ) < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
        have h5 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
        have h6 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
        rw [Real.rpow_one] at h6
        rw [div_le_iff₀ hlogBpos]
        calc x ^ (θ - 1 / 2) ≤ x := h6
          _ = x * 1 := by ring
          _ ≤ x * Real.log x ^ B := mul_le_mul_of_nonneg_left h5 (by linarith)
      have h1 : Real.log (Qf : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hpos) hQx
      linarith
  have hsub : x ^ θ * (x ^ (2 * ε / 3))⁻¹ = x ^ (θ - 2 * ε / 3) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hxpos]
  have hCC : x ^ θ * (256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 / x ^ (2 * ε / 3))
      = 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * x ^ (θ - 2 * ε / 3) := by
    rw [div_eq_mul_inv,
      show x ^ θ * (256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * (x ^ (2 * ε / 3))⁻¹)
          = 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * (x ^ θ * (x ^ (2 * ε / 3))⁻¹) from by ring,
      hsub]
  have hbig1 : ∑ q ∈ Finset.Icc 1 Qf,
        (h q / (q : ℝ)) *
          (4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
      ≤ 512 * 2 ^ (2 / 3 : ℝ) * x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4 := by
    have hstep : ∀ q ∈ Finset.Icc 1 Qf,
        (h q / (q : ℝ)) *
            (4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
          ≤ (x ^ θ / (q : ℝ)) *
              (256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 / x ^ (2 * ε / 3)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hle : h q / (q : ℝ) ≤ x ^ θ / (q : ℝ) := by
        rw [div_le_div_iff₀ hqpos hqpos]
        nlinarith [(hh q).2]
      have hA1q : (0 : ℝ) ≤
          4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ) := by
        have h7 : (0 : ℝ) ≤ Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) :=
          Real.log_nonneg (by linarith [hNq2 q])
        have h6 : (0 : ℝ) < Y ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hYpos _
        have h8 : (0 : ℝ) ≤ 1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)) := by linarith
        positivity
      have hxq : (0 : ℝ) ≤ x ^ θ / (q : ℝ) := by
        have h8 : (0 : ℝ) < x ^ θ := Real.rpow_pos_of_pos hxpos θ
        positivity
      exact (mul_le_mul_of_nonneg_right hle hA1q).trans
        (mul_le_mul_of_nonneg_left (hA1b q) hxq)
    have hfact : ∑ q ∈ Finset.Icc 1 Qf,
          (x ^ θ / (q : ℝ)) * (256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 / x ^ (2 * ε / 3))
        = (x ^ θ * (256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 / x ^ (2 * ε / 3)))
            * ∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      field_simp
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [hfact, hCC]
    have h0 : (0 : ℝ) ≤ 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * x ^ (θ - 2 * ε / 3) := by
      have h6 : (0 : ℝ) < x ^ (θ - 2 * ε / 3) := Real.rpow_pos_of_pos hxpos _
      positivity
    calc 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * x ^ (θ - 2 * ε / 3)
          * (∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ))
        ≤ 256 * 2 ^ (2 / 3 : ℝ) * (Real.log x) ^ 3 * x ^ (θ - 2 * ε / 3) * (2 * Real.log x) :=
          mul_le_mul_of_nonneg_left hSQ h0
      _ = 512 * 2 ^ (2 / 3 : ℝ) * x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4 := by ring
  have hbig2 : ∑ q ∈ Finset.Icc 1 Qf,
        Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
          * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)
      ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 6) * (Real.log x) := by
    have hstep : ∀ q ∈ Finset.Icc 1 Qf,
        Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
          * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)
          ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ) :=
        fun q _ => hA2b q
    refine (Finset.sum_le_sum (fun q hq => hstep q hq)).trans ?_
    have hQf_x : (Qf : ℝ) ≤ x ^ (θ - 1 / 2) := by
      rw [hQfdef]
      refine (Nat.floor_le (by positivity)).trans ?_
      have hlogBpos : (0 : ℝ) < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
      have h5 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
      have h3 : (0 : ℝ) < x ^ (θ - 1 / 2) := Real.rpow_pos_of_pos hxpos _
      rw [div_le_iff₀ hlogBpos]
      calc x ^ (θ - 1 / 2) = x ^ (θ - 1 / 2) * 1 := by ring
        _ ≤ x ^ (θ - 1 / 2) * Real.log x ^ B := mul_le_mul_of_nonneg_left h5 h3.le
    have hcard : ((Finset.Icc 1 Qf).card : ℝ) ≤ x ^ (θ - 1 / 2) := by
      have hc : (Finset.Icc 1 Qf).card ≤ Qf := by
        rcases Nat.lt_or_ge Qf 1 with h | h
        · rw [Finset.Icc_eq_empty (by omega)]
          simp
        · have h2 : (Finset.Icc 1 Qf).card = Qf + 1 - 1 := Nat.card_Icc 1 Qf
          rw [h2]
          omega
      exact le_trans (by exact_mod_cast hc) hQf_x
    have hstep2 : ∑ q ∈ Finset.Icc 1 Qf,
          6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ)
        = ((Finset.Icc 1 Qf).card : ℝ) *
            (6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hstep2]
    have hC0 : (0 : ℝ) ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ) := by
      have h6 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have h7 : (0 : ℝ) < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hxpos _
      have h8 : (0 : ℝ) ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
      positivity
    refine (mul_le_mul_of_nonneg_right hcard hC0).trans (le_of_eq ?_)
    have hsum' : θ - 1 / 2 + 1 / 3 = θ - 1 / 6 := by ring
    calc x ^ (θ - 1 / 2) * (6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (1 / 3 : ℝ))
        = 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * (x ^ (θ - 1 / 2) * x ^ (1 / 3 : ℝ)) := by
          ring
      _ = 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (Real.log x) * x ^ (θ - 1 / 6) := by
          rw [← Real.rpow_add hxpos, hsum']
      _ = 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 6) * (Real.log x) := by ring
  have hlast1 : 512 * 2 ^ (2 / 3 : ℝ) * x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4
      ≤ 512 * 2 ^ (2 / 3 : ℝ) * (C₁ * (x ^ θ / Real.log x ^ A)) := by
    have h0 : (0 : ℝ) ≤ 512 * 2 ^ (2 / 3 : ℝ) := by positivity
    have h1 := hxC₁ x hxC₁'
    calc 512 * 2 ^ (2 / 3 : ℝ) * x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4
        = (512 * 2 ^ (2 / 3 : ℝ)) * (x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4) := by ring
      _ ≤ (512 * 2 ^ (2 / 3 : ℝ)) * (C₁ * (x ^ θ / Real.log x ^ A)) :=
          mul_le_mul_of_nonneg_left h1 h0
  have hlast2 : 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 6) * (Real.log x)
      ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (C₂ * (x ^ θ / Real.log x ^ A)) := by
    have h0 : (0 : ℝ) ≤ 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) := by positivity
    have h1 := hxC₂ x hxC₂'
    simp only [pow_one] at h1
    calc 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 6) * (Real.log x)
        = (6 * Real.log 4 * 2 ^ (1 / 3 : ℝ)) * (x ^ (θ - 1 / 6) * (Real.log x)) := by ring
      _ ≤ (6 * Real.log 4 * 2 ^ (1 / 3 : ℝ)) * (C₂ * (x ^ θ / Real.log x ^ A)) :=
          mul_le_mul_of_nonneg_left h1 h0
  have hfinal := hbig1.trans hlast1
  have hfinal2 := hbig2.trans hlast2
  calc ∑ q ∈ Finset.Icc 1 Qf,
        |∑ l ∈ (Finset.Icc 1 Xl).filter (fun l => l.Coprime q),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|
      ≤ ∑ q ∈ Finset.Icc 1 Qf,
          ((h q / (q : ℝ)) *
              (4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ))
            + Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
                * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := Finset.sum_le_sum hper
    _ = (∑ q ∈ Finset.Icc 1 Qf,
            (h q / (q : ℝ)) *
              (4 * (1 + Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ))) ^ 3 / Y ^ (2 / 3 : ℝ)))
          + ∑ q ∈ Finset.Icc 1 Qf,
              Real.log 4 * (2 * Real.log (2 * ((⌊z q + h q⌋₊ : ℕ) : ℝ)))
                * ((⌊z q + h q⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Finset.sum_add_distrib
    _ ≤ 512 * 2 ^ (2 / 3 : ℝ) * x ^ (θ - 2 * ε / 3) * (Real.log x) ^ 4
          + 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * x ^ (θ - 1 / 6) * (Real.log x) := by
        linarith [hbig1, hbig2]
    _ ≤ 512 * 2 ^ (2 / 3 : ℝ) * (C₁ * (x ^ θ / Real.log x ^ A))
          + 6 * Real.log 4 * 2 ^ (1 / 3 : ℝ) * (C₂ * (x ^ θ / Real.log x ^ A)) := by
        linarith [hfinal, hfinal2]
    _ = (512 * 2 ^ (2 / 3 : ℝ) * C₁ + 6 * 2 ^ (1 / 3 : ℝ) * Real.log 4 * C₂)
          * x ^ θ / Real.log x ^ A := by ring



/-- LEAF: the prime powers in the passage from display 1.5 to display 1.7, Wu 1993 page 111,
"Le theoreme suivant est equivalent au Theoreme 1". The n = p^k, k at least 2, counted by psi
and not by the prime count satisfy the bound of display 1.5 for every B, with room. The sum
over l does not cancel, so g = 1 is the worst case. The per q and l count 2^(omega(q) + 2)
times (interval length / q + 1) suffices only up to theta = 4/5 + 2 epsilon / 5; for larger
theta use the hyperbola split at l = x^(1/3), counting by p when l is larger, giving
x^(theta - min(epsilon/2, 1/6) + o(1)). Class MEDIUM. -/
theorem leaf_split118_wu_prime_power_negligible :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuPPDiff (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := wpsi_leaf_split118_wu_pp_square_small_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := wpsi_leaf_split118_wu_pp_square_large_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K3, hK3, x3, H3⟩ := wpsi_leaf_split118_wu_pp_higher θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2 + K3, by positivity, max x1 (max x2 x3), fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x (((le_max_left _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  have e3 := H3 x (((le_max_right _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  calc _ ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        ((|∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)| +
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)|) +
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l)|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        set T := (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hT
        have hsplit : ∑ l ∈ T, g l * wuPPDiff (z q) (h q) q (a q) l =
            (∑ l ∈ T.filter (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l) +
              ∑ l ∈ T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)) +
            ∑ l ∈ T, g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) (z q) q (a q) l) := by
          rw [Finset.sum_filter_add_sum_filter_not T (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))
            (fun l => g l * (wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ((z q) + (h q)) q (a q) l - wuWSum (fun n : ℕ => if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (z q) q (a q) l)), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [wpsi_wuPPDiff_eq_split]; ring
        have hfil : T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)) =
            T.filter (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) :=
          Finset.filter_congr (fun l _ => not_le)
        rw [hsplit, hfil]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A + K3 * x ^ θ / log x ^ A := by
        linarith
    _ = (K1 + K2 + K3) * x ^ θ / log x ^ A := by ring
end WuPsiPPProof

section WuPsiThetaProof
open MeasureTheory

private theorem wpsi_t_wu_main_term_identity (z h l : ℝ) (hl : 0 < l) (hz : l < z) (hh : 0 ≤ h) :
    (h / l) / Real.log ((z + h) / l) +
      ∫ t in (0 : ℝ)..h, (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2) =
    ∫ s in z / l..(z + h) / l, 1 / Real.log s := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t => t / Real.log ((z + t) / l))
      (1 / Real.log ((z + t) / l) - t / ((z + t) * Real.log ((z + t) / l) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hh] at ht
    have h0 := ht.1
    have hg : HasDerivAt (fun t : ℝ => (z + t) / l) (1 / l) t := by
      simpa using ((hasDerivAt_id t).const_add z).div_const l
    have hlog := hg.log (by have := hgt t h0; linarith)
    have hd := (hasDerivAt_id' t).div hlog (hL t h0).ne'
    refine hd.congr_deriv ?_
    have : (z + t) ≠ 0 := (hzt t h0).ne'
    have : Real.log ((z + t) / l) ≠ 0 := (hL t h0).ne'
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log ((z + t) / l) -
      t / ((z + t) * Real.log ((z + t) / l) ^ 2)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.Icc 0 h) :=
      ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
    refine ContinuousOn.sub (continuousOn_const.div hlogc (fun t ht => (hL t ht.1).ne')) ?_
    refine continuousOn_id.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
      (hlogc.pow 2)) (fun t ht => ?_)
    exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log ((z + t) / l)) volume 0 h :=
    (continuousOn_const.div hlogc (fun t ht => by
      rw [Set.uIcc_of_le hh] at ht; exact (hL t ht.1).ne')).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => t / ((z + t) * Real.log ((z + t) / l) ^ 2))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
      (hlogc.pow 2)) (fun t ht => ?_)
    rw [Set.uIcc_of_le hh] at ht
    exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  simp only [zero_div, sub_zero] at hftc
  have hsub : ∫ t in (0 : ℝ)..h, 1 / Real.log ((z + t) / l) =
      l * ∫ s in z / l..(z + h) / l, 1 / Real.log s := by
    have := intervalIntegral.integral_comp_div_add (a := 0) (b := h) (fun s : ℝ => 1 / Real.log s)
      hl.ne' (z / l)
    simp only [zero_div, zero_add, smul_eq_mul] at this
    have e : ∀ t : ℝ, t / l + z / l = (z + t) / l := fun t => by ring
    simp only [e] at this
    rw [this, add_div]
  have hc : ∫ t in (0 : ℝ)..h, (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      (1 / l) * ∫ t in (0 : ℝ)..h, t / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hc]
  have : (h / l) / Real.log ((z + h) / l) = (1 / l) * (h / Real.log ((z + h) / l)) := by ring
  rw [this, ← mul_add]
  have h3 : h / Real.log ((z + h) / l) + ∫ t in (0 : ℝ)..h,
      t / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      ∫ t in (0 : ℝ)..h, 1 / Real.log ((z + t) / l) := by linarith
  rw [h3, hsub]
  field_simp

/-- The weight of the main term of the partial summation is interval integrable, being
continuous on [0, h] for l below z. -/
private theorem wpsi_t_wu_main_integrable (z h l : ℝ) (hl : 0 < l) (hz : l < z) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t : ℝ => (t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2))
      MeasureTheory.volume 0 h := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_id.div_const l).div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
    (hlogc.pow 2)) (fun t ht => ?_)
  rw [Set.uIcc_of_le hh] at ht
  exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'

/-- `wuWSum` is unchanged when the range of n is extended to any N at least the floor of z, for 1 at most l, since l n at most z forces n at most z. -/
private theorem wpsi_t_wuWSum_extend (w : ℕ → ℝ) (z : ℝ) (q a l N : ℕ) (hl : 1 ≤ l)
    (hN : ⌊z⌋₊ ≤ N) :
    wuWSum w z q a l =
      ∑ n ∈ (range (N + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]), w n := by
  unfold wuWSum
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  · intro n hn hn'
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hn hn'
    exfalso
    have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hl
    have h2 : n ≤ ⌊z⌋₊ := Nat.le_floor (h1.trans hn.2.1)
    exact hn' (by omega) hn.2.1 hn.2.2


/-- The prime weighted count between z and z + t as a sum over the primes p with z < l p at most z + h and l p = a mod q of log p for those with l p at most z + t, for t in [0, h]. -/
private theorem wpsi_t_wu_D_eq (z h t : ℝ) (q a l : ℕ) (hl : 1 ≤ l) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
        wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l =
      ∑ p ∈ (range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q]),
        if ((l * p : ℕ) : ℝ) ≤ z + t then Real.log p else 0 := by
  have hN1 : ⌊z + t⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hN0 : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  rw [wpsi_t_wuWSum_extend _ (z + t) q a l _ hl hN1,
    wpsi_t_wuWSum_extend _ z q a l _ hl hN0, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hp : n.Prime <;> by_cases hm : l * n ≡ a [MOD q] <;>
    by_cases h1 : (((l * n : ℕ) : ℝ)) ≤ z <;> by_cases h2 : (((l * n : ℕ) : ℝ)) ≤ z + t <;>
    by_cases h4 : (((l * n : ℕ) : ℝ)) ≤ z + h <;>
    simp only [hp, hm, h1, h2, h4, true_and, and_true, true_or, ite_true, ite_false, and_false,
      false_and, not_true, not_false_eq_true, sub_zero, zero_sub, sub_self, not_le, ite_self, neg_zero,
      lt_iff_not_ge] <;> first | rfl | (exfalso; linarith) | skip


/-- The integral of 1 / ((z + t) log^2 ((z + t) / l)) over [tp, h] is 1 / log at tp minus 1 / log at h, since d/dt [1 / log ((z + t) / l)] = -1 / ((z + t) log^2). -/
private theorem wpsi_t_wu_inv_log_ftc (z l tp h : ℝ) (hl : 0 < l) (hz : l < z) (h0 : 0 ≤ tp) (hth : tp ≤ h) :
    ∫ t in tp..h, 1 / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      1 / Real.log ((z + tp) / l) - 1 / Real.log ((z + h) / l) := by
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hderiv : ∀ t ∈ Set.uIcc tp h, HasDerivAt (fun t => (Real.log ((z + t) / l))⁻¹)
      (-(1 / ((z + t) * Real.log ((z + t) / l) ^ 2))) t := by
    intro t ht
    rw [Set.uIcc_of_le hth] at ht
    have h0' : 0 ≤ t := h0.trans ht.1
    have hg : HasDerivAt (fun t : ℝ => (z + t) / l) (1 / l) t := by
      simpa using ((hasDerivAt_id t).const_add z).div_const l
    have hlog := hg.log (by have := hgt t h0'; linarith)
    have hd := hlog.inv (hL t h0').ne'
    refine hd.congr_deriv ?_
    have : (z + t) ≠ 0 := (hzt t h0').ne'
    have : Real.log ((z + t) / l) ≠ 0 := (hL t h0').ne'
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => -(1 / ((z + t) * Real.log ((z + t) / l) ^ 2)))
      (Set.uIcc tp h) := by
    rw [Set.uIcc_of_le hth]
    have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.Icc tp h) :=
      ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t (h0.trans ht.1); linarith)
    refine ContinuousOn.neg (continuousOn_const.div ((by fun_prop : ContinuousOn
      (fun t : ℝ => z + t) _).mul (hlogc.pow 2)) (fun t ht => ?_))
    exact (mul_pos (hzt t (h0.trans ht.1)) (pow_pos (hL t (h0.trans ht.1)) 2)).ne'
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at this
  simp only [one_div] at this ⊢
  linarith


/-- Abel summation for one prime p with z < l p at most z + h: log p / log ((z + h) / l) plus the integral of the jump at t = l p - z against 1 / ((z + t) log^2) is 1, since log ((l p) / l) = log p. -/
private theorem wpsi_t_wu_abel_prime (z h : ℝ) (l p : ℕ) (hl : 1 ≤ l) (hlz : (l : ℝ) < z) (hp : p.Prime)
    (hc1 : z < ((l * p : ℕ) : ℝ)) (hc2 : ((l * p : ℕ) : ℝ) ≤ z + h) :
    Real.log p / Real.log ((z + h) / l) +
      ∫ t in (0 : ℝ)..h, (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
        (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t = 1 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hcast : (((l * p : ℕ)) : ℝ) = (l : ℝ) * p := by push_cast; ring
  set tp : ℝ := ((l * p : ℕ) : ℝ) - z with htp
  have htp0 : 0 < tp := by rw [htp]; linarith
  have htph : tp ≤ h := by rw [htp]; linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hLtp : Real.log ((z + tp) / l) = Real.log p := by
    have : (z + tp) / l = p := by
      rw [htp, hcast]; field_simp; ring
    rw [this]
  have hh : 0 ≤ h := by linarith
  rw [intervalIntegral.integral_of_le hh, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hs : Set.Ioc (0 : ℝ) h ∩ Set.Ici tp = Set.Icc tp h := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hs, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htph]
  have h1 : ∫ t in tp..h, Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      Real.log p * ∫ t in tp..h, 1 / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [h1, wpsi_t_wu_inv_log_ftc z l tp h hl0 hlz htp0.le htph, hLtp]
  field_simp
  ring


/-- The Abel summation formula for primes, Wu 1993 page 111: for 1 at most l, l below z and h at least zero, with D(t) the sum of log p over the primes p with z < l p at most z + t and l p = a mod q, the number of primes p with z < l p at most z + h is D(h) / log ((z + h) / l) plus the integral over t in [0, h] of D(t) / ((z + t) log^2 ((z + t) / l)) dt, and the integrand is interval integrable. By the per prime identity `wpsi_t_wu_abel_prime` summed over the primes. -/
private theorem wpsi_t_wu_prime_abel_sum :
    ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      IntervalIntegrable (fun t : ℝ =>
        (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2)) MeasureTheory.volume 0 h ∧
      ((((range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q])).card : ℕ) : ℝ) =
        (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          Real.log ((z + h) / l) +
        ∫ t in (0 : ℝ)..h,
          (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
            wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
            ((z + t) * Real.log ((z + t) / l) ^ 2) := by
  intro z h q a l hh hl hlz
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set S := (range (⌊z + h⌋₊ + 1)).filter (fun p => p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧
          ((l * p : ℕ) : ℝ) ≤ z + h ∧ l * p ≡ a [MOD q]) with hS
  have hgt : ∀ t : ℝ, 0 ≤ t → 1 < (z + t) / l := fun t ht => (one_lt_div hl0).2 (by linarith)
  have hL : ∀ t : ℝ, 0 ≤ t → 0 < Real.log ((z + t) / l) := fun t ht => Real.log_pos (hgt t ht)
  have hzt : ∀ t : ℝ, 0 ≤ t → 0 < z + t := fun t ht => by linarith
  have hz0 : 0 ≤ z := by have : (0 : ℝ) ≤ l := hl0.le; linarith
  let f : ℕ → ℝ → ℝ := fun p t => (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
    (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t
  have hlogc : ContinuousOn (fun t : ℝ => Real.log ((z + t) / l)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact ContinuousOn.log (by fun_prop) (fun t ht => by have := hgt t ht.1; linarith)
  have hfi : ∀ p ∈ S, IntervalIntegrable (f p) volume 0 h := by
    intro p _
    have hg : IntervalIntegrable (fun t : ℝ => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2))
        volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div ((by fun_prop : ContinuousOn (fun t : ℝ => z + t) _).mul
        (hlogc.pow 2)) (fun t ht => ?_)
      rw [Set.uIcc_of_le hh] at ht
      exact (mul_pos (hzt t ht.1) (pow_pos (hL t ht.1) 2)).ne'
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hg ⊢
    exact hg.indicator measurableSet_Ici
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h,
      (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2) = ∑ p ∈ S, f p t := by
    intro t ht
    rw [wpsi_t_wu_D_eq z h t q a l hl ht.1 ht.2, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hiff : (((l * p : ℕ) : ℝ) - z ≤ t ↔ ((l * p : ℕ) : ℝ) ≤ z + t) := by
      constructor <;> intro h <;> linarith
    show _ = (Set.Ici (((l * p : ℕ) : ℝ) - z)).indicator
      (fun t => Real.log p / ((z + t) * Real.log ((z + t) / l) ^ 2)) t
    by_cases hc : ((l * p : ℕ) : ℝ) ≤ z + t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.2 hc)), if_pos hc]
    · rw [Set.indicator_of_notMem (fun hm => hc (hiff.1 (Set.mem_Ici.mp hm))), if_neg hc, zero_div]
  have hsumint : IntervalIntegrable (fun t => ∑ p ∈ S, f p t) volume 0 h :=
    by convert IntervalIntegrable.sum S hfi using 1; ext t; simp [Finset.sum_apply]
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hsumint ⊢
    exact hsumint.congr_fun (fun t ht => (hpt t ⟨ht.1.le, ht.2⟩).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_congr (g := fun t => ∑ p ∈ S, f p t)
      (fun t ht => hpt t (by rwa [Set.uIcc_of_le hh] at ht)),
      intervalIntegral.integral_finset_sum hfi]
    have hDh : wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
        wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l =
        ∑ p ∈ S, Real.log p := by
      rw [wpsi_t_wu_D_eq z h h q a l hl hh le_rfl]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [if_pos (Finset.mem_filter.mp hp).2.2.2.1]
    rw [hDh, Finset.sum_div, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hm := (Finset.mem_filter.mp hp).2
    push_cast
    exact (wpsi_t_wu_abel_prime z h l p hl hlz hm.1 hm.2.1 hm.2.2.1).symm

/-- Partial summation, Wu 1993 page 111, "Le theoreme suivant est equivalent au Theoreme 1": the
exact statement of the identity for H1, from the Abel summation and the main term lemma. -/
private theorem wpsi_t_wu_partial_sum_identity :
    ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      wuH1 z h q a l = wuThetaH z h q a l / Real.log ((z + h) / l) +
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) := by
  intro z h q a l hh hl hlz
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hint, habel⟩ := wpsi_t_wu_prime_abel_sum z h q a l hh hl hlz
  have hmain := wpsi_t_wu_main_term_identity z h l hl0 hlz hh
  have hmint := wpsi_t_wu_main_integrable z h l hl0 hlz hh
  have hpt : ∀ t : ℝ, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      (wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l -
          wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) /
          ((z + t) * Real.log ((z + t) / l) ^ 2) -
        1 / (q.totient : ℝ) * ((t / l) / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
    intro t
    unfold wuThetaH
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_sub hint (hmint.const_mul _), intervalIntegral.integral_const_mul]
  unfold wuH1 wuThetaH
  rw [habel, ← hmain]
  ring

/-- On the range of `l` in the Wu sum the weight `log (x / l)` is at least one: for `x` at least
`exp (1 / ε)` the exponent `(5 θ - 3) / 2 - ε` is at most `1 - ε`, so `l` is at most `x ^ (1 - ε)`
and `log (x / l)` is at least `ε log x`, which is at least one. -/
private theorem wpsi_t_wu_range_log_ge {θ ε x : ℝ} (hε : 0 < ε) (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hxe : Real.exp (1 / ε) ≤ x) :
    ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, 1 ≤ Real.log (x / (l : ℝ)) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hεlog : 1 ≤ ε * Real.log x := by
    have h1 : 1 / ε ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div, div_self hε.ne'] at h2
  intro l hl
  rw [Finset.mem_Icc] at hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
  have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
  have hl2 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    (Nat.cast_le.mpr hl.2).trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
  have hmono : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlogl : Real.log (l : ℝ) ≤ (1 - ε) * Real.log x := by
    have h := Real.log_le_log hlpos (hl2.trans hmono)
    rwa [Real.log_rpow hxpos] at h
  rw [Real.log_div hxpos.ne' hlpos.ne']
  linarith

/-- The shift `c = log ((z + h) / x)` of the weight `log ((z + h) / l)` against `log (x / l)` is
at most `log 2` in absolute value, because `x / 2 < z ≤ x` and `0 ≤ h ≤ x ^ θ ≤ x`. -/
private theorem wpsi_t_wu_shift_log_le {θ x z h : ℝ} (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x ^ θ) :
    |Real.log ((z + h) / x)| ≤ Real.log 2 := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxθ : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    rwa [Real.rpow_one] at h
  have hle : (z + h) / x ≤ 2 := by
    rw [div_le_iff₀ hxpos]; linarith [hz.2, hh.2, hxθ]
  have hge : (1 : ℝ) / 2 ≤ (z + h) / x := by
    rw [le_div_iff₀ hxpos]; linarith [hz.1, hh.1]
  have h1 : Real.log ((z + h) / x) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
  have h2 : Real.log ((1 : ℝ) / 2) ≤ Real.log ((z + h) / x) :=
    Real.log_le_log (by norm_num) hge
  rw [one_div, Real.log_inv] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The algebraic split of the log weight `1 / (L + c) = 1 / L - c / (L (L + c))` at one term. -/
private theorem wpsi_t_wu_log_split_term (G v L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) :
    G * (v / (L + c)) = (G / L) * v - c * ((G / L) * (v / (L + c))) := by
  field_simp
  ring

/-- Bootstrap for the log weight: if the theta sum over `q` with a coefficient function in the unit
ball is bounded by `Kb`, then the same sum with the extra weight `1 / log ((z q + h q) / l)` is
bounded by `Kb / (1 - log 2)`. The weight splits as `1 / (L + c) = 1 / L - c / (L (L + c))` with
`L = log (x / l)` independent of `q` and `c = log ((z q + h q) / x)` of absolute value at most
`log 2`; the first term is the theta sum for the rescaled coefficients `g / max (log (x / l)) 1`,
the second is a multiple of the same weighted sum, so the supremum `U` over the unit ball satisfies
`U ≤ Kb + (log 2) U`. -/
private theorem wpsi_t_wu_log_weight_bootstrap {θ ε x : ℝ} (hε : 0 < ε) (hθ1 : θ ≤ 1) (hx3 : 3 ≤ x)
    (hxe : Real.exp (1 / ε) ≤ x) (Q : ℕ) (z h : ℕ → ℝ) (a : ℕ → ℕ) (Kb : ℝ)
    (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) (hh : ∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ)
    (hHb : ∀ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) →
      ∑ q ∈ Icc 1 Q, |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
        g' l * wuThetaH (z q) (h q) q (a q) l| ≤ Kb)
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    ∑ q ∈ Icc 1 Q, |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| ≤
      Kb / (1 - Real.log 2) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlrange := wpsi_t_wu_range_log_ge (θ := θ) (ε := ε) (x := x) hε hθ1 hx3 hxe
  have hcbd : ∀ q, |Real.log ((z q + h q) / x)| ≤ Real.log 2 :=
    fun q => wpsi_t_wu_shift_log_le hθ1 hx3 (hz q) (hh q)
  set Lset : ℕ → Finset ℕ := fun q =>
    (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hLset
  set S : Set ℝ := {y : ℝ | ∃ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) ∧
    (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
      g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) = y} with hS
  have hSne : S.Nonempty := by
    rw [hS]
    exact ⟨0, 0, fun n => by simp, by simp⟩
  have hSbdd : BddAbove S := by
    rw [hS]
    refine ⟨∑ q ∈ Icc 1 Q, ∑ l ∈ Lset q,
      |wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l)|, ?_⟩
    rintro y ⟨g', hg', rfl⟩
    refine Finset.sum_le_sum (fun q _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg' l)
  have hstep : ∀ g' : ℕ → ℝ, (∀ n, |g' n| ≤ 1) →
      (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
        g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|)
      ≤ Kb + Real.log 2 * sSup S := by
    intro g' hg'
    set gm : ℕ → ℝ := fun n => g' n / max (Real.log (x / n)) 1 with hgm
    have hgm_bd : ∀ n, |gm n| ≤ 1 := by
      intro n
      have h4 : (0 : ℝ) < max (Real.log (x / n)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hv : gm n = g' n / max (Real.log (x / n)) 1 := by rw [hgm]
      rw [hv, abs_div, abs_of_pos h4, div_le_iff₀ h4]
      nlinarith [hg' n, le_max_right (Real.log (x / n)) 1]
    have hH := hHb gm hgm_bd
    have hgml : ∀ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊),
        gm l = g' l / Real.log (x / (l : ℝ)) := by
      intro l hl
      have h1 : 1 ≤ Real.log (x / (l : ℝ)) := hlrange l hl
      have hv : gm l = g' l / max (Real.log (x / l)) 1 := by rw [hgm]
      rw [hv, max_eq_left h1]
    have hq : ∀ q ∈ Icc 1 Q,
        |∑ l ∈ Lset q, g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|
        ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
          + Real.log 2 * |∑ l ∈ Lset q,
              gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
      intro q _
      have hc : |Real.log ((z q + h q) / x)| ≤ Real.log 2 := hcbd q
      have hid : ∑ l ∈ Lset q,
            g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))
          = ∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l
            - Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hlin := hl
        rw [hLset, Finset.mem_filter, Finset.mem_Icc] at hl
        obtain ⟨⟨hl1, hl2⟩, _⟩ := hl
        have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
        have hLl : 1 ≤ Real.log (x / (l : ℝ)) :=
          hlrange l (by rw [Finset.mem_Icc]; exact ⟨hl1, hl2⟩)
        have hLlpos : (0 : ℝ) < Real.log (x / (l : ℝ)) := by linarith
        have hzh : (0 : ℝ) < z q + h q := by
          have h1 := (hz q).1
          have h2 := (hh q).1
          linarith
        have hW : Real.log ((z q + h q) / (l : ℝ)) =
            Real.log (x / (l : ℝ)) + Real.log ((z q + h q) / x) := by
          have h1 : (0 : ℝ) < x / (l : ℝ) := div_pos hxpos hlpos
          have h2 : (0 : ℝ) < (z q + h q) / x := div_pos hzh hxpos
          rw [← Real.log_mul h1.ne' h2.ne']
          congr 1
          field_simp
        have hgl := hgml l (by rw [Finset.mem_Icc]; exact ⟨hl1, hl2⟩)
        rw [hW, hgl]
        refine wpsi_t_wu_log_split_term (g' l) (wuThetaH (z q) (h q) q (a q) l)
          (Real.log (x / (l : ℝ))) (Real.log ((z q + h q) / x)) (ne_of_gt hLlpos) ?_
        have hc' := abs_le.mp hc
        linarith [hc'.1, hLl, hlog2]
      rw [hid]
      have hB : (0 : ℝ) ≤ |∑ l ∈ Lset q,
          gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := abs_nonneg _
      calc |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l
              - Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|
          ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + |Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            have hab := abs_add_le (∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l)
              (-(Real.log ((z q + h q) / x) * ∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))))
            simpa [sub_eq_add_neg] using hab
        _ = |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + |Real.log ((z q + h q) / x)| * |∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            rw [abs_mul]
        _ ≤ |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
              + Real.log 2 * |∑ l ∈ Lset q,
                  gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))| := by
            have h1 := mul_le_mul_of_nonneg_right hc hB
            linarith
    calc (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
          g' l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|)
        ≤ ∑ q ∈ Icc 1 Q, (|∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|
            + Real.log 2 * |∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) :=
          Finset.sum_le_sum hq
      _ = (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q, gm l * wuThetaH (z q) (h q) q (a q) l|)
            + Real.log 2 * (∑ q ∈ Icc 1 Q, |∑ l ∈ Lset q,
                gm l * (wuThetaH (z q) (h q) q (a q) l / Real.log ((z q + h q) / l))|) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Kb + Real.log 2 * sSup S := by
          refine add_le_add hH ?_
          refine mul_le_mul_of_nonneg_left ?_ hlog2pos.le
          refine le_csSup hSbdd ?_
          rw [hS]
          exact ⟨gm, hgm_bd, rfl⟩
  have hSbound : sSup S ≤ Kb + Real.log 2 * sSup S := by
    refine csSup_le hSne ?_
    rintro y hy
    rw [hS] at hy
    obtain ⟨g', hg', rfl⟩ := hy
    exact hstep g' hg'
  have hfin : sSup S ≤ Kb / (1 - Real.log 2) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - Real.log 2)]
    linarith
  refine le_trans (le_csSup hSbdd ?_) hfin
  rw [hS]
  exact ⟨g, hg, rfl⟩

/-- LEAF: the term Theta_H(z, h) / log ((z + h) / l) of the partial summation, Wu 1993 page 111,
same B. Expand 1 / (log (x / l) + c) in powers of c = log ((z + h) / x), |c| at most log 2, which
depends on q only; the rescaled coefficients g(l) (epsilon log x)^(k+1) / log (x / l)^(k+1), zero
off the l range, are admissible; truncate at depth A + 3. Tail and details in the notes
file, notes/burst-20261209/Cai2002-S4-01-p5.md. Class MEDIUM. -/
private theorem wpsi_t_leaf_split118_wu_theta_log_weight :
    WuSumBound wuThetaH →
      WuSumBound (fun z h q a l => wuThetaH z h q a l / Real.log ((z + h) / l)) := by
  intro h0 θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K, hK, x0, H⟩ := h0 θ ε A hε hθ hθ1 hA
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨B, hB, K / (1 - Real.log 2), div_pos hK (by linarith),
    max x0 (max 3 (Real.exp (1 / ε))), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := ((le_max_left _ (Real.exp (1 / ε))).trans (le_max_right x0 _)).trans hx
  have hxe : Real.exp (1 / ε) ≤ x :=
    ((le_max_right _ (Real.exp (1 / ε))).trans (le_max_right x0 _)).trans hx
  have hb := wpsi_t_wu_log_weight_bootstrap (θ := θ) (ε := ε) (x := x) hε hθ1 hx3 hxe
    ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ z h a (K * x ^ θ / Real.log x ^ A) hz hh
    (fun g' hg' => H x hx0 g' hg' a h z ha hh hz) g hg
  refine hb.trans (le_of_eq ?_)
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : (0 : ℝ) < Real.log x := by
    have h3 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hxθ : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hxpos θ).ne'
  have hlogA : Real.log x ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogpos A).ne'
  have h1m : (1 - Real.log 2) ≠ 0 := by linarith
  field_simp


private theorem wpsi_t_wu_geom_inv_trunc (L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) (m : ℕ) :
    1 / (L + c) = (∑ k ∈ range m, (-c) ^ k / L ^ (k + 1)) + (-c) ^ m / (L ^ m * (L + c)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : (-c) ^ m / (L ^ m * (L + c)) =
        (-c) ^ m / L ^ (m + 1) + (-c) ^ (m + 1) / (L ^ (m + 1) * (L + c)) := by
      field_simp
      ring
    linarith


/-- The remainder of the truncated geometric series is at most (|c| / L)^m / (L - |c|) for |c| below L, so for L at least epsilon log x and |c| at most log 2 it decays like log x to the minus m. -/
private theorem wpsi_t_wu_geom_tail_le (L c : ℝ) (hL : 0 < L) (hc : |c| < L) (m : ℕ) :
    |(-c) ^ m / (L ^ m * (L + c))| ≤ (|c| / L) ^ m / (L - |c|) := by
  have hLc : 0 < L + c := by have := neg_abs_le c; linarith
  have hpos : 0 < L - |c| := by linarith
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_pow, abs_of_pos hL, abs_of_pos hLc, div_pow,
    div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have := neg_abs_le c
  have h2 : 0 ≤ L ^ m := by positivity
  nlinarith [pow_pos hL m]

/-- `WuSumBound` is closed under sums of kernels: take B the larger of the two, since a larger B
shrinks the range of q and all terms are nonnegative. -/
private theorem wpsi_t_wuSumBound_add (F G : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ)
    (hF : WuSumBound F) (hG : WuSumBound G) :
    WuSumBound (fun z h q a l => F z h q a l + G z h q a l) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, K1, hK1, x1, H1⟩ := hF θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, K2, hK2, x2, H2⟩ := hG θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, K1 + K2, by positivity,
    max (max x1 x2) 3, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : x2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hQ : ∀ B : ℝ, B ≤ max B1 B2 → ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊ ≤
      ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ := by
    intro B hB
    refine Nat.floor_le_floor ?_
    have h1 : Real.log x ^ B ≤ Real.log x ^ max B1 B2 :=
      Real.rpow_le_rpow_of_exponent_le hlog hB
    have h2 : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
    have h3 : 0 ≤ x ^ (θ - 1 / 2) := (Real.rpow_pos_of_pos (by linarith) _).le
    exact div_le_div_of_nonneg_left h3 h2 h1
  have e1 := H1 x hx1 g hg a h z ha hh hz
  have e2 := H2 x hx2 g hg a h z ha hh hz
  have hsub : ∀ B : ℝ, B ≤ max B1 B2 → ∀ T : ℕ → ℝ, (∀ q, 0 ≤ T q) →
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊, T q ≤
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊, T q := by
    intro B hB T hT
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hT q)
    exact Finset.Icc_subset_Icc le_rfl (hQ B hB)
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * (F (z q) (h q) q (a q) l + G (z q) (h q) q (a q) l)|
      ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
        (|∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * F (z q) (h q) q (a q) l| +
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * G (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        have : ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * (F (z q) (h q) q (a q) l + G (z q) (h q) q (a q) l) =
            (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * F (z q) (h q) q (a q) l) +
            ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * G (z q) (h q) q (a q) l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun l _ => by ring)
        rw [this]
        exact abs_add_le _ _
    _ = ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * F (z q) (h q) q (a q) l| +
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ max B1 B2⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * G (z q) (h q) q (a q) l| := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / Real.log x ^ A + K2 * x ^ θ / Real.log x ^ A := by
        refine add_le_add ((hsub B1 (le_max_left _ _) _ (fun q => abs_nonneg _)).trans e1)
          ((hsub B2 (le_max_right _ _) _ (fun q => abs_nonneg _)).trans e2)
    _ = (K1 + K2) * x ^ θ / Real.log x ^ A := by ring

/-- `WuSumBound` transfers along a pointwise identity of kernels that holds for 1 at most l,
l below z and h at least zero: for x large and l at most x^((5 theta - 3)/2 - epsilon), which is
at most x^(1 - epsilon) below x / 2 below z, those conditions hold at every term. -/
private theorem wpsi_t_wuSumBound_congr (F F' : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ) (hF : WuSumBound F)
    (hid : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z → F' z h q a l = F z h q a l) :
    WuSumBound F' := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K, hK, x1, H1⟩ := hF θ ε A hε hθ hθ1 hA
  refine ⟨B, hB, K, hK, max (max x1 3) ((3 : ℝ) ^ (1 / ε)), fun x hx g hg a h z ha hh hz => ?_⟩
  have hx1 : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxe : (3 : ℝ) ^ (1 / ε) ≤ x := (le_max_right _ _).trans hx
  have hxe2 : 3 ≤ x ^ ε := by
    have h0 : (0 : ℝ) ≤ 3 ^ (1 / ε) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have := Real.rpow_le_rpow h0 hxe hε.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
  have hx0 : (0 : ℝ) < x := by linarith
  have hlt : ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, (l : ℝ) < x / 2 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have h1 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      (Nat.cast_le.mpr hl.2).trans (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
    have h2 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : x ^ (1 - ε) = x / x ^ ε := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
    have h4 : x / x ^ ε ≤ x / 3 := div_le_div_of_nonneg_left hx0.le (by norm_num) hxe2
    linarith
  have e1 := H1 x hx1 g hg a h z ha hh hz
  refine le_trans (le_of_eq ?_) e1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' := Finset.mem_filter.mp hl
  have hlz : (l : ℝ) < z q := by
    have := hlt l hl'.1
    have := (hz q).1
    linarith
  rw [hid (z q) (h q) q (a q) l (hh q).1 (Finset.mem_Icc.mp hl'.1).1 hlz]


private theorem wpsi_t_wu_geom_sq_trunc (L c : ℝ) (hL : L ≠ 0) (hLc : L + c ≠ 0) (m : ℕ) :
    1 / (L + c) ^ 2 = (∑ k ∈ range m, ((k : ℝ) + 1) * (-c) ^ k / L ^ (k + 2)) +
      (-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2) := by
  induction m with
  | zero =>
    simp
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have key : (-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2) =
        ((m : ℝ) + 1) * (-c) ^ m / L ^ (m + 2) +
        (-c) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) + 1) * L + ((m + 1 : ℕ) : ℝ) * c) /
          (L ^ (m + 1 + 1) * (L + c) ^ 2) := by
      push_cast
      field_simp
      ring
    linarith

/-- Bound on the remainder of the truncated expansion of `1 / (L + c)^2`. -/
private theorem wpsi_t_wu_geom_sq_tail_le (L c : ℝ) (hL : 0 < L) (hc : |c| < L) (m : ℕ) :
    |(-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2)| ≤
      2 * ((m : ℝ) + 1) * (|c| / L) ^ m / (L - |c|) ^ 2 := by
  have hpos : 0 < L - |c| := by linarith
  have hLc : 0 < L + c := by have := neg_abs_le c; linarith
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN : |((m : ℝ) + 1) * L + m * c| ≤ 2 * ((m : ℝ) + 1) * L := by
    rw [abs_le]
    have h2 := neg_abs_le c
    have h3 := le_abs_self c
    constructor <;> nlinarith [mul_nonneg hm hc0, mul_nonneg hm hL.le]
  have hsq : (L - |c|) ^ 2 ≤ (L + c) ^ 2 := by
    have := neg_abs_le c
    nlinarith
  have hden : 0 < L ^ (m + 1) * (L + c) ^ 2 := by positivity
  have hden2 : 0 < L ^ (m + 1) * (L - |c|) ^ 2 := by positivity
  calc |(-c) ^ m * (((m : ℝ) + 1) * L + m * c) / (L ^ (m + 1) * (L + c) ^ 2)|
      = |c| ^ m * |((m : ℝ) + 1) * L + m * c| / (L ^ (m + 1) * (L + c) ^ 2) := by
        rw [abs_div, abs_of_pos hden, abs_mul, abs_pow, abs_neg]
    _ ≤ |c| ^ m * (2 * ((m : ℝ) + 1) * L) / (L ^ (m + 1) * (L - |c|) ^ 2) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN (by positivity)) hden2
          (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = 2 * ((m : ℝ) + 1) * (|c| / L) ^ m / (L - |c|) ^ 2 := by
        rw [div_pow]
        field_simp
        ring

/-- Expansion of a weighted sum with kernel `1 / (L l + c)` into `m` main terms plus a tail. -/
private theorem wpsi_t_wu_weight_expand_abs (S : Finset ℕ) (g F L : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (hL : ∀ l ∈ S, 0 < L l) (hc : ∀ l ∈ S, |c| < L l) :
    |∑ l ∈ S, g l * (F l / (L l + c))| ≤
      ∑ k ∈ range m, |c| ^ k * |∑ l ∈ S, (g l / L l ^ (k + 1)) * F l| +
        ∑ l ∈ S, |g l| * |F l| * ((|c| / L l) ^ m / (L l - |c|)) := by
  have hterm : ∀ l ∈ S, g l * (F l / (L l + c)) =
      (∑ k ∈ range m, (-c) ^ k * ((g l / L l ^ (k + 1)) * F l)) +
        g l * F l * ((-c) ^ m / (L l ^ m * (L l + c))) := by
    intro l hl
    have h0 : L l ≠ 0 := (hL l hl).ne'
    have h1 : L l + c ≠ 0 := by
      have := neg_abs_le c
      have := hc l hl
      have := hL l hl
      linarith
    have := wpsi_t_wu_geom_inv_trunc (L l) c h0 h1 m
    calc g l * (F l / (L l + c)) = g l * F l * (1 / (L l + c)) := by ring
      _ = _ := by
        rw [this, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [← Finset.mul_sum, abs_mul, abs_pow, abs_neg]
  · refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (wpsi_t_wu_geom_tail_le (L l) c (hL l hl) (hc l hl) m)
      (by positivity)

/-- Expansion of a weighted sum with kernel `1 / (L l + c)^2` into `m` main terms plus a tail. -/
private theorem wpsi_t_wu_weight_expand_sq_abs (S : Finset ℕ) (g F L : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (hL : ∀ l ∈ S, 0 < L l) (hc : ∀ l ∈ S, |c| < L l) :
    |∑ l ∈ S, g l * (F l / (L l + c) ^ 2)| ≤
      ∑ k ∈ range m, ((k : ℝ) + 1) * |c| ^ k * |∑ l ∈ S, (g l / L l ^ (k + 2)) * F l| +
        ∑ l ∈ S, |g l| * |F l| * (2 * ((m : ℝ) + 1) * (|c| / L l) ^ m / (L l - |c|) ^ 2) := by
  have hterm : ∀ l ∈ S, g l * (F l / (L l + c) ^ 2) =
      (∑ k ∈ range m, ((k : ℝ) + 1) * (-c) ^ k * ((g l / L l ^ (k + 2)) * F l)) +
        g l * F l * ((-c) ^ m * (((m : ℝ) + 1) * L l + m * c) /
          (L l ^ (m + 1) * (L l + c) ^ 2)) := by
    intro l hl
    have h0 : L l ≠ 0 := (hL l hl).ne'
    have h1 : L l + c ≠ 0 := by
      have := neg_abs_le c
      have := hc l hl
      have := hL l hl
      linarith
    have := wpsi_t_wu_geom_sq_trunc (L l) c h0 h1 m
    calc g l * (F l / (L l + c) ^ 2) = g l * F l * (1 / (L l + c) ^ 2) := by ring
      _ = _ := by
        rw [this, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
    rw [← Finset.mul_sum, abs_mul, abs_mul, abs_pow, abs_neg]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  · refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (wpsi_t_wu_geom_sq_tail_le (L l) c (hL l hl) (hc l hl) m)
      (by positivity)

private theorem wpsi_t_wu_sum_integral_le_of_choice (Q : Finset ℕ) (f : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (R M : ℝ)
    (hM : 0 ≤ M) (hH : ∀ q ∈ Q, 0 ≤ H q ∧ H q ≤ M)
    (hf0 : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0 : ℝ) (H q), 0 ≤ f q t)
    (hint : ∀ q ∈ Q, IntervalIntegrable (f q) volume 0 (H q))
    (hR : ∀ t : ℕ → ℝ, (∀ q ∈ Q, t q ∈ Set.Icc (0 : ℝ) (H q)) → ∑ q ∈ Q, f q (t q) ≤ R) :
    ∑ q ∈ Q, ∫ s in (0 : ℝ)..H q, f q s ≤ M * R := by
  classical
  have h0mem : ∀ q ∈ Q, (0:ℝ) ∈ Set.Icc (0:ℝ) (H q) := fun q hq => ⟨le_rfl, (hH q hq).1⟩
  have hbdd1 : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0:ℝ) (H q), f q t ≤ R := by
    intro q hq t ht
    have hmem : ∀ q' ∈ Q, Function.update (fun _ => (0:ℝ)) q t q' ∈ Set.Icc (0:ℝ) (H q') := by
      intro q' hq'
      by_cases h : q' = q
      · subst h; simpa using ht
      · rw [Function.update_of_ne h]; exact h0mem q' hq'
    have h1 := hR _ hmem
    have h2 : f q (Function.update (fun _ => (0:ℝ)) q t q) ≤
        ∑ q' ∈ Q, f q' (Function.update (fun _ => (0:ℝ)) q t q') :=
      Finset.single_le_sum (f := fun q' => f q' (Function.update (fun _ => (0:ℝ)) q t q'))
        (fun q' hq' => hf0 q' hq' _ (hmem q' hq')) hq
    simpa using h2.trans h1
  set s : ℕ → ℝ := fun q => sSup (f q '' Set.Icc (0:ℝ) (H q)) with hs
  have hbdd : ∀ q ∈ Q, BddAbove (f q '' Set.Icc (0:ℝ) (H q)) := by
    intro q hq
    refine ⟨R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hbdd1 q hq t ht
  have hle_s : ∀ q ∈ Q, ∀ t ∈ Set.Icc (0:ℝ) (H q), f q t ≤ s q := by
    intro q hq t ht
    exact le_csSup (hbdd q hq) ⟨t, ht, rfl⟩
  have hs0 : ∀ q ∈ Q, 0 ≤ s q := by
    intro q hq
    exact (hf0 q hq 0 (h0mem q hq)).trans (hle_s q hq 0 (h0mem q hq))
  have hsumS : ∑ q ∈ Q, s q ≤ R := by
    refine le_of_forall_pos_le_add ?_
    intro η hη
    have hc : (0:ℝ) < (Q.card : ℝ) + 1 := by positivity
    have hδ : 0 < η / ((Q.card : ℝ) + 1) := div_pos hη hc
    have hex : ∀ q, ∃ t : ℝ, q ∈ Q → t ∈ Set.Icc (0:ℝ) (H q) ∧
        s q - η / ((Q.card : ℝ) + 1) < f q t := by
      intro q
      by_cases hq : q ∈ Q
      · have hne : (f q '' Set.Icc (0:ℝ) (H q)).Nonempty := ⟨f q 0, 0, h0mem q hq, rfl⟩
        obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
          (show s q - η / ((Q.card : ℝ) + 1) < sSup (f q '' Set.Icc (0:ℝ) (H q)) by
            have : s q = sSup (f q '' Set.Icc (0:ℝ) (H q)) := rfl
            linarith)
        exact ⟨t, fun _ => ⟨ht, hlt⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose t ht using hex
    have h1 := hR t (fun q hq => (ht q hq).1)
    have h2 : ∑ q ∈ Q, (s q - η / ((Q.card : ℝ) + 1)) ≤ ∑ q ∈ Q, f q (t q) :=
      Finset.sum_le_sum (fun q hq => ((ht q hq).2).le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (Q.card : ℝ) * (η / ((Q.card : ℝ) + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ hc]
      nlinarith
    linarith
  calc ∑ q ∈ Q, ∫ s in (0 : ℝ)..H q, f q s
      ≤ ∑ q ∈ Q, M * s q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hHq := hH q hq
        have hI : ∫ x in (0 : ℝ)..H q, f q x ≤ ∫ x in (0 : ℝ)..H q, s q :=
          intervalIntegral.integral_mono_on hHq.1 (hint q hq) intervalIntegrable_const
            (fun x hx => hle_s q hq x hx)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
        exact hI.trans (mul_le_mul_of_nonneg_right hHq.2 (hs0 q hq))
    _ = M * ∑ q ∈ Q, s q := by rw [Finset.mul_sum]
    _ ≤ M * R := mul_le_mul_of_nonneg_left hsumS hM

section WuTotient

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The identity `n / φ(n) = ∑_{d ∣ n} μ(d)^2 / φ(d)`. -/
private theorem wpsi_t_wu_totient_ratio (n : ℕ) :
    (n : ℝ) / (n.totient : ℝ) = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (d.totient : ℝ) := by
  let G : ArithmeticFunction ℝ :=
    ⟨fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ), by simp⟩
  let H : ArithmeticFunction ℝ :=
    ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩
  have hG_apply : ∀ n, G n = ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := fun n => rfl
  have hH_apply : ∀ n, H n = (n : ℝ) / (n.totient : ℝ) := fun n => rfl
  have hG_mult : ArithmeticFunction.IsMultiplicative G := by
    refine ⟨by simp [hG_apply], ?_⟩
    intro m n h
    rw [hG_apply, hG_apply, hG_apply, isMultiplicative_moebius.map_mul_of_coprime h,
      Nat.totient_mul h]
    push_cast
    rw [mul_pow, mul_div_mul_comm]
  have hH_mult : ArithmeticFunction.IsMultiplicative H := by
    refine ⟨by simp [hH_apply], ?_⟩
    intro m n h
    rw [hH_apply, hH_apply, hH_apply, Nat.totient_mul h]
    push_cast
    rw [mul_div_mul_comm]
  have hG_prime_pow : ∀ p k : ℕ, p.Prime →
      ∑ x ∈ range (k + 2), G (p ^ x) = (p : ℝ) / ((p : ℝ) - 1) := by
    intro p k hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
    induction k with
    | zero =>
      simp only [zero_add, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]
      rw [hG_apply, hG_apply, Nat.totient_prime hp, moebius_apply_prime hp]
      simp only [moebius_apply_one, Nat.totient_one]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp
      ring
    | succ k ih =>
      rw [sum_range_succ, ih, hG_apply, moebius_apply_prime_pow hp (by omega)]
      simp
  have key : H = (ζ : ArithmeticFunction ℝ) * G := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hH_mult _
      (isMultiplicative_zeta.natCast.mul hG_mult)]
    intro p i hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    rcases i with _ | k
    · simp [hG_mult.map_one, hH_mult.map_one]
    · rw [hG_prime_pow p k hp, hH_apply, Nat.totient_prime_pow_succ hp]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      push_cast [Nat.cast_sub hp.one_le]
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
  have := congrArg (fun f => f n) key
  simp only [coe_zeta_mul_apply, hH_apply, hG_apply] at this
  exact this

/-- Swapping a divisor sum: a weighted sum over `q ≤ Q` of `q⁻ᵏ ∑_{e ∣ q} g e` is at most the
product of the two one-variable sums. -/
private theorem wpsi_t_wu_swap (k : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ k) * ∑ e ∈ q.divisors, g e ≤
      (∑ e ∈ Icc 1 Q, g e / (e : ℝ) ^ k) * ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ k := by
  calc ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ k) * ∑ e ∈ q.divisors, g e
      = ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors, g e / (q : ℝ) ^ k := by
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        ring
    _ = ∑ x ∈ (Icc 1 Q).sigma (fun q => q.divisors), g x.2 / (x.1 : ℝ) ^ k :=
        (sum_sigma' (Icc 1 Q) (fun q => q.divisors) (fun q e => g e / (q : ℝ) ^ k))
    _ ≤ ∑ x ∈ (Icc 1 Q ×ˢ Icc 1 Q).image
          (fun y : ℕ × ℕ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ)), g x.2 / (x.1 : ℝ) ^ k := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => ?_)
        · rintro ⟨q, e⟩ hx
          rw [mem_sigma, mem_Icc, Nat.mem_divisors] at hx
          dsimp only at hx
          obtain ⟨⟨hq1, hqQ⟩, hd, hq0⟩ := hx
          have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd (by omega)
          have heq : e ≤ q := Nat.le_of_dvd (by omega) hd
          have hr0 : 0 < q / e := Nat.div_pos heq he0
          have hrq : q / e ≤ q := Nat.div_le_self q e
          rw [mem_image]
          refine ⟨(e, q / e), ?_, ?_⟩
          · rw [mem_product, mem_Icc, mem_Icc]
            refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          · simp [Nat.mul_div_cancel' hd]
        · exact div_nonneg (hg _) (by positivity)
    _ = ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y.1 / ((y.1 : ℝ) * y.2) ^ k := by
        rw [sum_image]
        · refine sum_congr rfl fun y _ => ?_
          push_cast
          rfl
        · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
          simp only [mem_coe, mem_product, mem_Icc] at ha hc
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          obtain ⟨h1, h2⟩ := h
          subst h2
          have : b = d := Nat.eq_of_mul_eq_mul_left (by omega) h1
          subst this
          rfl
    _ = (∑ e ∈ Icc 1 Q, g e / (e : ℝ) ^ k) * ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ k := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun e _ => sum_congr rfl fun r _ => ?_
        rw [mul_pow]
        field_simp

/-- The weight function `μ(n)^2 / φ(n)` is nonnegative. -/
private theorem wpsi_t_wu_g_nonneg (n : ℕ) : 0 ≤ ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := by positivity

/-- The weight function `μ(n)^2 / φ(n)` is at most `1`. -/
private theorem wpsi_t_wu_g_le_one (n : ℕ) : ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    have h2 : ((μ n : ℤ) : ℝ) ^ 2 ≤ 1 := by
      have := abs_moebius_le_one (n := n)
      have h3 : |((μ n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg ((μ n : ℤ) : ℝ), sq_abs ((μ n : ℤ) : ℝ)]
    rw [div_le_one (by linarith)]
    linarith

/-- The harmonic sum is at most `1 + log Q`. -/
private theorem wpsi_t_wu_harmonic_le (Q : ℕ) : ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 1 ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  simpa using h

/-- The sum of inverse squares is at most `2`. -/
private theorem wpsi_t_wu_sq_le (Q : ℕ) : ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := Q) one_ne_zero hQ
    have hs : Icc 1 Q = insert 1 (Ioc 1 Q) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hs, sum_insert (by simp)]
    have : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := by positivity
    simp only [one_div] at h ⊢
    norm_num at h ⊢
    linarith

/-- The sum of `μ(e)^2 / (e φ(e))` over `e ≤ Q` is at most `4`. -/
private theorem wpsi_t_wu_inv_sum_bound (Q : ℕ) :
    ∑ e ∈ Icc 1 Q, ((μ e : ℤ) : ℝ) ^ 2 / (e.totient : ℝ) / (e : ℝ) ^ 1 ≤ 4 := by
  set gg : ℕ → ℝ := fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) with hgg
  have hg0 : ∀ n, 0 ≤ gg n := wpsi_t_wu_g_nonneg
  have hg1 : ∀ n, gg n ≤ 1 := wpsi_t_wu_g_le_one
  have step1 : ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 1 ≤
      ∑ e ∈ Icc 1 Q, (1 / (e : ℝ) ^ 2) * ∑ d ∈ e.divisors, gg d := by
    refine sum_le_sum fun e he => ?_
    rw [mem_Icc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he.1
    have ht : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he.1
    have hr := wpsi_t_wu_totient_ratio e
    have : ∑ d ∈ e.divisors, gg d = (e : ℝ) / e.totient := hr.symm
    rw [this]
    have hge : gg e ≤ 1 / (e.totient : ℝ) := by
      rw [hgg]
      simp only
      rw [div_le_div_iff_of_pos_right ht]
      have := wpsi_t_wu_g_le_one e
      have h3 : ((μ e : ℤ) : ℝ) ^ 2 ≤ 1 := by
        rcases Nat.eq_zero_or_pos e with h | h
        · omega
        · have := abs_moebius_le_one (n := e)
          have h3 : |((μ e : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
          nlinarith [abs_nonneg ((μ e : ℤ) : ℝ), sq_abs ((μ e : ℤ) : ℝ)]
      exact h3
    calc gg e / (e : ℝ) ^ 1 ≤ (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1 := by gcongr
      _ = (1 / (e : ℝ) ^ 2) * ((e : ℝ) / e.totient) := by
        field_simp
  have step2 := wpsi_t_wu_swap 2 gg hg0 Q
  have step3 : ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 ≤ 2 := by
    calc ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 ≤ ∑ e ∈ Icc 1 Q, 1 / (e : ℝ) ^ 2 := by
          refine sum_le_sum fun e _ => ?_
          gcongr
          exact hg1 e
      _ ≤ 2 := wpsi_t_wu_sq_le Q
  have step4 := wpsi_t_wu_sq_le Q
  have hS0 : 0 ≤ ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 2 := sum_nonneg fun e _ => by
    have := hg0 e; positivity
  calc ∑ e ∈ Icc 1 Q, gg e / (e : ℝ) ^ 1 ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ 2 * 2 := mul_le_mul step3 step4 (sum_nonneg fun r _ => by positivity) (by norm_num)
    _ = 4 := by norm_num

private theorem wpsi_t_wu_sum_inv_totient :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, ∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ) ≤ C * (1 + Real.log Q) := by
  refine ⟨4, by norm_num, fun Q => ?_⟩
  set gg : ℕ → ℝ := fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) with hgg
  have hg0 : ∀ n, 0 ≤ gg n := wpsi_t_wu_g_nonneg
  have h1 : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) =
      ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 1) * ∑ e ∈ q.divisors, gg e := by
    refine sum_congr rfl fun q hq => ?_
    rw [mem_Icc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
    have : ∑ d ∈ q.divisors, gg d = (q : ℝ) / q.totient := (wpsi_t_wu_totient_ratio q).symm
    rw [this]
    field_simp
  rw [h1]
  have h2 := wpsi_t_wu_swap 1 gg hg0 Q
  have h3 := wpsi_t_wu_inv_sum_bound Q
  have h4 := wpsi_t_wu_harmonic_le Q
  have h5 : 0 ≤ ∑ r ∈ Icc 1 Q, 1 / (r : ℝ) ^ 1 := sum_nonneg fun r _ => by positivity
  refine h2.trans ?_
  exact mul_le_mul h3 h4 h5 (by norm_num)

end WuTotient

/-- Harmonic sum over `Icc 1 N`. -/
private theorem wpsi_t_wu_harm_Icc (N : ℕ) : ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [← e]; exact h

/-- `log x ≥ 1` for `x ≥ 3`. -/
private theorem wpsi_t_wu_one_le_log (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `1 + log N ≤ 2 log x` when `N ≤ x`, `x ≥ 3`. -/
private theorem wpsi_t_wu_one_add_log_le (x : ℝ) (hx : 3 ≤ x) (N : ℕ) (hN : (N : ℝ) ≤ x) :
    1 + Real.log N ≤ 2 * Real.log x := by
  have h1 := wpsi_t_wu_one_le_log x hx
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp; linarith
  · have : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast hpos) hN
    linarith

/-- The window difference of the weighted sum is nonnegative and bounded by `log R` times the
number of primes in `wuB`. -/
private theorem wpsi_t_wu_diff_le (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a l : ℕ) (hl : 1 ≤ l) :
    0 ≤ wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l ∧
    wuWSum (fun n => if n.Prime then Real.log n else 0) (z + h) q a l -
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l ≤
    Real.log R * ((((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card : ℝ) := by
  unfold wuWSum
  set w : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0 with hw
  set A' := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hA'
  set A := (range (⌊z⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) with hA
  have hsub : A ⊆ A' := by
    intro n hn
    rw [hA, Finset.mem_filter, Finset.mem_range] at hn
    rw [hA', Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
    have := Nat.floor_le_floor (show z ≤ z + h by linarith)
    omega
  have hs := Finset.sum_sdiff hsub (f := w)
  have hwnn : ∀ n, 0 ≤ w n := by
    intro n; simp only [hw]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_refl _
  have hD : ∑ n ∈ A', w n - ∑ n ∈ A, w n = ∑ n ∈ A' \ A, w n := by linarith
  rw [hD]
  refine ⟨Finset.sum_nonneg (fun n _ => hwnn n), ?_⟩
  have hBsub : (A' \ A).filter Nat.Prime ⊆ ((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q])) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_sdiff] at hn
    obtain ⟨⟨hn1, hn2⟩, hp⟩ := hn
    rw [hA', Finset.mem_filter] at hn1

    rw [Finset.mem_filter]
    refine ⟨hn1.1, hp, ?_, hn1.2.1, hn1.2.2⟩
    by_contra hcon
    push_neg at hcon
    apply hn2
    rw [hA, Finset.mem_filter, Finset.mem_range]
    have hnl : n ≤ l * n := Nat.le_mul_of_pos_left n hl
    have hnz : (n : ℝ) ≤ z := le_trans (by exact_mod_cast hnl) hcon
    refine ⟨?_, hcon, hn1.2.2⟩
    have := Nat.le_floor hnz
    omega
  calc ∑ n ∈ A' \ A, w n = ∑ n ∈ (A' \ A).filter Nat.Prime, w n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hp : n.Prime
        · simp [hp, hw]
        · simp [hp, hw]
    _ ≤ ∑ n ∈ (A' \ A).filter Nat.Prime, Real.log R := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_filter, Finset.mem_sdiff] at hn
        obtain ⟨⟨hn1, _⟩, hp⟩ := hn
        rw [hA', Finset.mem_filter, Finset.mem_range] at hn1
        have h1 : n ≤ ⌊z + h⌋₊ := by omega
        have h2 : (n : ℝ) ≤ z + h := le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
        simp only [hw, if_pos hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by linarith)
    _ = Real.log R * (((A' \ A).filter Nat.Prime).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Real.log R * ((((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hR1)
        exact_mod_cast Finset.card_le_card hBsub

/-- Number of integers in `(u, v]` in a residue class mod `q`. -/
private theorem wpsi_t_wu_card_mod (q a : ℕ) (hq : 0 < q) (u v : ℕ) (huv : u ≤ v) :
    (((Ioc u v).filter (fun m => m ≡ a [MOD q])).card : ℝ) ≤ ((v : ℝ) - u) / q + 2 := by
  have hcard : ((Ioc u v).filter (fun m => m ≡ a [MOD q])).card ≤ (Icc (u / q) (v / q)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / q)
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hm
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hm.1.1.le, Nat.div_le_div_right hm.1.2⟩
    · intro m hm m' hm' hmm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hm hm'
      have h1 : m % q = a % q := hm.2
      have h2 : m' % q = a % q := hm'.2
      have e1 := Nat.div_add_mod m q
      have e2 := Nat.div_add_mod m' q
      simp only at hmm
      rw [hmm] at e1
      omega
  rw [Nat.card_Icc] at hcard
  have hle : u / q ≤ v / q := Nat.div_le_div_right huv
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((v / q : ℕ) : ℝ) ≤ (v : ℝ) / q := Nat.cast_div_le
  have h2 : (u : ℝ) < q * (((u / q : ℕ) : ℝ) + 1) := by
    have := Nat.lt_mul_div_succ u hq
    exact_mod_cast this
  have h3 : (u : ℝ) / q < ((u / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq']; linarith
  have hc : (((Ioc u v).filter (fun m => m ≡ a [MOD q])).card : ℝ) ≤
      ((v / q + 1 - u / q : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub (by omega)] at hc
  push_cast at hc
  have : ((v : ℝ) - u) / q = (v : ℝ) / q - (u : ℝ) / q := by ring
  linarith

/-- A positive integer `m ≤ R` has at most `log R / log 2` distinct prime factors. -/
private theorem wpsi_t_wu_omega_le (m : ℕ) (R : ℝ) (hm : 0 < m) (hmR : (m : ℝ) ≤ R) :
    (m.primeFactors.card : ℝ) ≤ Real.log R / Real.log 2 := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h3 : (2 : ℝ) ^ m.primeFactors.card ≤ R :=
    le_trans (by exact_mod_cast le_trans h1 h2) hmR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at this
  linarith

/-- Counting pairs `(l, n)` with `l n` in a short window and fixed residue class. -/
private theorem wpsi_t_wu_B_count (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    ((∑ l ∈ S, (((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card : ℕ) : ℝ) ≤ (Real.log R / Real.log 2) * (h / q + 3) := by
  set T := S.sigma (fun l => ((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))) with hT
  have hTcard : T.card = ∑ l ∈ S, (((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card := Finset.card_sigma _ _
  rw [← hTcard]
  set M := (Ioc ⌊z⌋₊ ⌊z + h⌋₊).filter (fun m => m ≡ a [MOD q]) with hM
  set f : (Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 * p.2 with hf
  have hmem : ∀ p ∈ T, p.2.Prime ∧ z < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ z + h ∧
      p.1 * p.2 ≡ a [MOD q] := by
    intro p hp
    rw [hT, Finset.mem_sigma] at hp
    have := hp.2
    rw [Finset.mem_filter] at this
    exact this.2
  have himg : T.image f ⊆ M := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    obtain ⟨_, h1, h2, h3⟩ := hmem p hp
    rw [hM, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor h2⟩, h3⟩
    exact (Nat.floor_lt hz).2 h1
  have hfib : ∀ m ∈ T.image f, (T.filter (fun p => f p = m)).card ≤
      ⌊Real.log R / Real.log 2⌋₊ := by
    intro m hm
    have hmM := himg hm
    rw [hM, Finset.mem_filter, Finset.mem_Ioc] at hmM
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmM.1.1
    have hmR : (m : ℝ) ≤ R := by
      rw [Finset.mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      obtain ⟨_, _, h2, _⟩ := hmem p hp
      exact le_trans h2 hR
    apply Nat.le_floor
    refine le_trans ?_ (wpsi_t_wu_omega_le m R hm0 hmR)
    have : (T.filter (fun p => f p = m)).card ≤ m.primeFactors.card := by
      apply Finset.card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
        obtain ⟨hpT, hpm⟩ := hp
        have hp2 := (hmem p hpT).1
        simp only [Finset.mem_coe]
        rw [Nat.mem_primeFactors]
        refine ⟨hp2, ?_, hm0.ne'⟩
        rw [← hpm]
        exact Dvd.intro_left _ rfl
      · intro p hp p' hp' hpp
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hp'
        have hp2 := (hmem p hp.1).1
        have e : p.1 * p.2 = p'.1 * p'.2 := hp.2.trans hp'.2.symm
        simp only at hpp
        rw [hpp] at e
        have : p.1 = p'.1 := Nat.eq_of_mul_eq_mul_right (hmem p' hp'.1).1.pos e
        rcases p with ⟨l, n⟩; rcases p' with ⟨l', n'⟩
        simp only at this hpp
        subst this; subst hpp; rfl
    exact_mod_cast this
  have h1 := Finset.card_le_mul_card_image T ⌊Real.log R / Real.log 2⌋₊ hfib
  have h2 : (T.image f).card ≤ M.card := Finset.card_le_card himg
  have h3 := wpsi_t_wu_card_mod q a hq ⌊z⌋₊ ⌊z + h⌋₊ (Nat.floor_le_floor (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl : (⌊Real.log R / Real.log 2⌋₊ : ℝ) ≤ Real.log R / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hR1) hlog2.le)
  have h4 : ((⌊z + h⌋₊ : ℕ) : ℝ) - ⌊z⌋₊ ≤ h + 1 := by
    have := Nat.floor_le (show 0 ≤ z + h by linarith)
    have := Nat.lt_floor_add_one z
    linarith
  have h5 : (((⌊z + h⌋₊ : ℕ) : ℝ) - ⌊z⌋₊) / q ≤ (h + 1) / q :=
    div_le_div_of_nonneg_right h4 hq'.le
  have h6 : (h + 1) / q ≤ h / q + 1 := by
    rw [add_div]; have : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hq']; exact_mod_cast hq
    linarith
  have hMnn : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
  have hMle : (M.card : ℝ) ≤ h / q + 3 := by linarith
  have h7 : (T.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) * (T.image f).card := by exact_mod_cast h1
  calc (T.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) * (T.image f).card := h7
    _ ≤ (Real.log R / Real.log 2) * (h / q + 3) := by
      apply mul_le_mul hfl
      · exact le_trans (by exact_mod_cast h2) hMle
      · positivity
      · exact div_nonneg (Real.log_nonneg hR1) hlog2.le

/-- Per-modulus bound: the sum over `l` of `|θH|` is controlled by the window count plus the
main term. -/
private theorem wpsi_t_wu_theta_q_sum (z h R : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hR : z + h ≤ R) (hR1 : 1 ≤ R)
    (q a : ℕ) (hq : 0 < q) (S : Finset ℕ) (hS : ∀ l ∈ S, 1 ≤ l) :
    ∑ l ∈ S, |wuThetaH z h q a l| ≤
      Real.log R * ((Real.log R / Real.log 2) * (h / q + 3)) +
        ∑ l ∈ S, (h / l) / (q.totient : ℝ) := by
  have hB := wpsi_t_wu_B_count z h R hz hh hR hR1 q a hq S
  calc ∑ l ∈ S, |wuThetaH z h q a l|
      ≤ ∑ l ∈ S, (Real.log R * ((((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card : ℝ) + (h / l) / (q.totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨h0, h1⟩ := wpsi_t_wu_diff_le z h R hz hh hR hR1 q a l (hS l hl)
        have hm : 0 ≤ (h / l) / (q.totient : ℝ) := by positivity
        unfold wuThetaH
        rw [abs_le]; constructor <;> linarith
    _ = Real.log R * ((∑ l ∈ S, (((Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => n.Prime ∧ z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]))).card : ℕ) : ℝ) +
          ∑ l ∈ S, (h / l) / (q.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hB (Real.log_nonneg hR1)
        linarith

private theorem wpsi_t_wu_theta_trivial_sum :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 →
      ∃ K x0 : ℝ, 0 < K ∧ ∀ x : ℝ, x0 ≤ x → ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ),
        (∀ q, (a q).Coprime q) → (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2)⌋₊,
          ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            |wuThetaH (z q) (h q) q (a q) l| ≤ K * x ^ θ * Real.log x ^ 3 := by
  intro θ ε hε hθ1 hθ2
  obtain ⟨C, hC, hCb⟩ := wpsi_t_wu_sum_inv_totient
  refine ⟨40 + 4 * C, 3, by positivity, ?_⟩
  intro x hx a h z ha hh hz
  have hx0 : 0 < x := by linarith
  have hL1 := wpsi_t_wu_one_le_log x hx
  set L := Real.log x with hL
  set Q := ⌊x ^ (θ - 1 / 2)⌋₊ with hQ
  set N := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hN
  have hθ0 : 0 < θ := by linarith
  have hxθ : 0 < x ^ θ := by positivity
  have hxθx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
      _ = x := Real.rpow_one x
  have hQθ : (Q : ℝ) ≤ x ^ θ :=
    le_trans (Nat.floor_le (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQx : (Q : ℝ) ≤ x := le_trans hQθ hxθx
  have hNx : (N : ℝ) ≤ x := by
    refine le_trans (Nat.floor_le (by positivity)) ?_
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hlogR : Real.log (2 * x) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogR0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hratio : Real.log (2 * x) / Real.log 2 ≤ 4 * L := by
    rw [div_le_iff₀ hlog2]; nlinarith
  have hH : ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) ≤ 2 * L :=
    le_trans (wpsi_t_wu_harm_Icc N) (wpsi_t_wu_one_add_log_le x hx N hNx)
  have hS1 : ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 2 * L :=
    le_trans (wpsi_t_wu_harm_Icc Q) (wpsi_t_wu_one_add_log_le x hx Q hQx)
  have hS2 : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ C * (2 * L) :=
    le_trans (hCb Q) (mul_le_mul_of_nonneg_left (wpsi_t_wu_one_add_log_le x hx Q hQx) hC.le)
  have hHnn : 0 ≤ ∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ) := Finset.sum_nonneg (fun l _ => by positivity)
  have hper : ∀ q ∈ Icc 1 Q,
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (h q) q (a q) l| ≤
        8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq0 : 0 < q := hq.1
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hphi : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
    have hzq := hz q
    have hhq := hh q
    have hR : z q + h q ≤ 2 * x := by linarith [hzq.2, hhq.2]
    have key := wpsi_t_wu_theta_q_sum (z q) (h q) (2 * x) (by linarith [hzq.1]) hhq.1 hR (by linarith) q
      (a q) hq0 ((Icc 1 N).filter (fun l => l.Coprime q))
      (fun l hl => (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1)
    have hhq' : h q / q ≤ x ^ θ * (1 / (q : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hhq.2 hqr.le
    have hA : Real.log (2 * x) * (Real.log (2 * x) / Real.log 2 * (h q / q + 3)) ≤
        8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) := by
      have h1 : Real.log (2 * x) * (Real.log (2 * x) / Real.log 2) ≤ 2 * L * (4 * L) :=
        mul_le_mul hlogR hratio (div_nonneg hlogR0 hlog2.le) (by linarith)
      have h2 : h q / q + 3 ≤ x ^ θ * (1 / (q : ℝ)) + 3 := by linarith
      have h3 : 0 ≤ h q / q + 3 := by have := hhq.1; positivity
      calc Real.log (2 * x) * (Real.log (2 * x) / Real.log 2 * (h q / q + 3))
          = (Real.log (2 * x) * (Real.log (2 * x) / Real.log 2)) * (h q / q + 3) := by ring
        _ ≤ (2 * L * (4 * L)) * (x ^ θ * (1 / (q : ℝ)) + 3) :=
          mul_le_mul h1 h2 h3 (by positivity)
        _ = 8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) := by ring
    have hB : ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), (h q / l) / (q.totient : ℝ) ≤
        x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
      calc ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), (h q / l) / (q.totient : ℝ)
          ≤ ∑ l ∈ Icc 1 N, (h q / l) / (q.totient : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro l _ _
            have := (hh q).1
            positivity
        _ ≤ ∑ l ∈ Icc 1 N, x ^ θ * ((1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
            apply Finset.sum_le_sum
            intro l hl
            have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 hl).1
            have hlr : (0 : ℝ) < l := by linarith
            have : h q / l ≤ x ^ θ * (1 / (l : ℝ)) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right (hh q).2 hlr.le
            rw [← div_eq_mul_one_div]
            exact div_le_div_of_nonneg_right this hphi.le
        _ = x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  calc ∑ q ∈ Icc 1 Q, ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Icc 1 Q, (8 * L ^ 2 * (x ^ θ * (1 / (q : ℝ)) + 3) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * (1 / (q.totient : ℝ))) :=
        Finset.sum_le_sum hper
    _ = 8 * L ^ 2 * (x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) + 3 * Q) +
          x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        simp [mul_comm]
    _ ≤ (40 + 4 * C) * x ^ θ * L ^ 3 := by
        have e1 : x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ x ^ θ * (2 * L) :=
          mul_le_mul_of_nonneg_left hS1 hxθ.le
        have e2 : 8 * L ^ 2 * (x ^ θ * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) + 3 * Q) ≤
            8 * L ^ 2 * (x ^ θ * (2 * L) + 3 * x ^ θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        have e3 : x ^ θ * (∑ l ∈ Icc 1 N, (1 : ℝ) / (l : ℝ)) *
            ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ x ^ θ * (2 * L) * (C * (2 * L)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hH hxθ.le
          · exact hS2
          · exact Finset.sum_nonneg (fun q _ => by positivity)
          · positivity
        have hL2 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
        have e4 : 8 * L ^ 2 * (x ^ θ * (2 * L) + 3 * x ^ θ) ≤ 40 * x ^ θ * L ^ 3 := by
          have : 3 * x ^ θ ≤ 3 * x ^ θ * L := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg L) hxθ.le]
        have e5 : x ^ θ * (2 * L) * (C * (2 * L)) ≤ 4 * C * x ^ θ * L ^ 3 := by
          have : 0 ≤ C * x ^ θ * L ^ 2 := by positivity
          nlinarith
        nlinarith


private theorem wpsi_t_wuWSum_mono_of_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (q a l : ℕ) {z z' : ℝ}
    (hzz : z ≤ z') : wuWSum w z q a l ≤ wuWSum w z' q a l := by
  unfold wuWSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hw n)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨lt_of_lt_of_le hn.1 (Nat.succ_le_succ (Nat.floor_le_floor hzz)),
    le_trans hn.2.1 hzz, hn.2.2⟩

/-- `t` goes to `wuThetaH z t q a l` is interval integrable: a monotone step function minus a linear one. -/
private theorem wpsi_t_wu_theta_integrable_t (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => wuThetaH z t q a l) MeasureTheory.volume 0 h := by
  have hw : ∀ n : ℕ, 0 ≤ (if n.Prime then Real.log n else 0) := fun n => by
    split_ifs
    · exact Real.log_natCast_nonneg n
    · exact le_rfl
  have hmono : Monotone (fun t : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l) :=
    fun s t hst => wpsi_t_wuWSum_mono_of_nonneg _ hw q a l (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l)
      MeasureTheory.volume 0 h := hmono.intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ => (t / l) / (q.totient : ℝ)) MeasureTheory.volume 0 h :=
    (by fun_prop : Continuous (fun t : ℝ => (t / l) / (q.totient : ℝ))).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) MeasureTheory.volume 0 h :=
    intervalIntegrable_const
  have h3 := (h1.sub h0).sub h2
  exact h3

/-- The integrand of the integral term of the partial summation is interval integrable, from the Abel summation
`wpsi_t_wu_prime_abel_sum` and the main term weight `wpsi_t_wu_main_integrable`. -/
private theorem wpsi_t_wu_theta_integrand_integrable (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l)
    (hlz : (l : ℝ) < z) :
    IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
      MeasureTheory.volume 0 h := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hint, -⟩ := wpsi_t_wu_prime_abel_sum z h q a l hh hl hlz
  have hmint := wpsi_t_wu_main_integrable z h l hl0 hlz hh
  have h3 := hint.sub (hmint.const_mul (1 / (q.totient : ℝ)))
  refine h3.congr ?_
  intro t _
  simp only []
  unfold wuThetaH
  ring

/-- Integral-term helper: the continuous weight expansion at a fixed point, for the weight
`1 / (z0 log^2 (z0 / l))` with `z0` within a factor 2 of `x`. -/
private theorem wpsi_t_wu_int_pointwise (S : Finset ℕ) (g F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (x z0 u : ℝ) (m : ℕ)
    (hx : 0 < x) (hu : 2 * Real.log 2 ≤ u)
    (hg : ∀ l ∈ S, |g l| ≤ 1)
    (hG : ∀ k, ∀ l ∈ S, G k l = g l * (u / Real.log (x / l)) ^ (k + 2))
    (hS : ∀ l ∈ S, 1 ≤ l ∧ u ≤ Real.log (x / l))
    (hz0 : x / 2 ≤ z0 ∧ z0 ≤ 2 * x) :
    |∑ l ∈ S, g l * (F l / (z0 * Real.log (z0 / l) ^ 2))| ≤
      (2 / x) * (∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
          |∑ l ∈ S, G k l * F l| +
        (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) * ∑ l ∈ S, |F l|) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : 0 < u := by linarith
  have hz0pos : 0 < z0 := by linarith [hz0.1]
  set c := Real.log (z0 / x) with hc
  have hcabs : |c| ≤ Real.log 2 := by
    rw [abs_le]; constructor
    · have : Real.log (1/2) ≤ Real.log (z0 / x) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hx]; linarith [hz0.1])
      rw [one_div, Real.log_inv] at this; linarith
    · exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hx]; linarith [hz0.2])
  have hLpos : ∀ l ∈ S, 0 < Real.log (x / l) := fun l hl => lt_of_lt_of_le hu0 (hS l hl).2
  have hlogeq : ∀ l ∈ S, Real.log (z0 / l) = Real.log (x / l) + c := by
    intro l hl
    have hl1 : (0:ℝ) < l := by exact_mod_cast (hS l hl).1
    rw [hc, Real.log_div hz0pos.ne' hl1.ne', Real.log_div hz0pos.ne' hx.ne',
      Real.log_div hx.ne' hl1.ne']; ring
  have hrew : ∑ l ∈ S, g l * (F l / (z0 * Real.log (z0 / l) ^ 2)) =
      (1 / z0) * ∑ l ∈ S, g l * (F l / (Real.log (x / l) + c) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hlogeq l hl]
    generalize Real.log (x / l) + c = D
    ring
  have hexp := wpsi_t_wu_weight_expand_sq_abs S g F (fun l => Real.log (x / l)) c m hLpos
    (fun l hl => lt_of_le_of_lt hcabs (lt_of_lt_of_le (by linarith) (hS l hl).2))
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / z0)]
  have h1z : 1 / z0 ≤ 2 / x := by rw [div_le_div_iff₀ hz0pos hx]; linarith [hz0.1]
  refine mul_le_mul h1z (hexp.trans ?_) (abs_nonneg _) (by positivity)
  refine add_le_add (Finset.sum_le_sum (fun k hk => ?_)) ?_
  · have hsum : ∑ l ∈ S, (g l / Real.log (x / l) ^ (k + 2)) * F l =
        (1 / u ^ (k + 2)) * ∑ l ∈ S, G k l * F l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [hG k l hl, div_pow]
      have := (hLpos l hl).ne'
      field_simp
    rw [hsum, abs_mul, abs_of_pos (by positivity : 0 < 1 / u ^ (k + 2))]
    have hck : |c| ^ k ≤ (Real.log 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) hcabs k
    have e : ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) * |∑ l ∈ S, G k l * F l| =
        ((k : ℝ) + 1) * (Real.log 2) ^ k * (1 / u ^ (k + 2) * |∑ l ∈ S, G k l * F l|) := by ring
    rw [e]
    gcongr
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hL := (hS l hl).2
    have hLp := hLpos l hl
    have h_d : u / 2 ≤ Real.log (x / l) - |c| := by linarith
    have hP : 2 * ((m : ℝ) + 1) * (|c| / Real.log (x / l)) ^ m / (Real.log (x / l) - |c|) ^ 2 ≤
        2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2 := by
      gcongr
    calc |g l| * |F l| * (2 * ((m : ℝ) + 1) * (|c| / Real.log (x / l)) ^ m / (Real.log (x / l) - |c|) ^ 2)
        ≤ 1 * |F l| * (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) := by
          have := hg l hl
          gcongr
      _ = _ := by ring

private theorem wpsi_t_wu_int_logbound (x ε θ : ℝ) (l : ℕ) (hx : 1 ≤ x) (hθ : θ ≤ 1)
    (hl : l ∈ Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊) (hε : 0 < ε) :
    ε * Real.log x ≤ Real.log (x / l) := by
  rw [Finset.mem_Icc] at hl
  have hx0 : 0 < x := by linarith
  have hl1 : (0:ℝ) < l := by exact_mod_cast hl.1
  have hlx : (l:ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    (Nat.le_floor_iff (by positivity)).1 hl.2
  have h1 : Real.log l ≤ ((5 * θ - 3) / 2 - ε) * Real.log x := by
    have := Real.log_le_log hl1 hlx
    rwa [Real.log_rpow hx0] at this
  rw [Real.log_div hx0.ne' hl1.ne']
  have h2 : 0 ≤ (1 - (5 * θ - 3) / 2) * Real.log x :=
    mul_nonneg (by linarith) (Real.log_nonneg hx)
  nlinarith

private theorem wpsi_t_wu_int_Fint_nonneg (N : ℕ) (G : ℕ → ℕ → ℝ) (u : ℝ) (m : ℕ) (z : ℝ) (q a : ℕ) (t : ℝ)
    (hu : 0 < u) : 0 ≤ (∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), G k l * wuThetaH z t q a l| +
    (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH z t q a l|) := by

  positivity

private theorem wpsi_t_wu_int_isum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext t
  simp [Finset.sum_apply]

private theorem wpsi_t_wu_int_Fint_integrable
    (hI4 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h)
    (N : ℕ) (G : ℕ → ℕ → ℝ) (u : ℝ) (m : ℕ) (z h : ℝ) (q a : ℕ) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => (∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), G k l * wuThetaH z t q a l| +
    (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH z t q a l|)) volume 0 h := by
  have hθ : ∀ l, IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h :=
    fun l => hI4 z h q a l hh

  refine IntervalIntegrable.add ?_ ?_
  · refine wpsi_t_wu_int_isum (range m) _ _ _ (fun k hk => ?_)
    refine IntervalIntegrable.const_mul ?_ _
    refine IntervalIntegrable.abs ?_
    exact wpsi_t_wu_int_isum _ _ _ _ (fun l hl => (hθ l).const_mul _)
  · refine IntervalIntegrable.const_mul ?_ _
    exact wpsi_t_wu_int_isum _ _ _ _ (fun l hl => (hθ l).abs)

/-- Per-`q` bound: the sum over `l` of the integrals is bounded by `2 / x` times the integral of
the dominating function. -/
private theorem wpsi_t_wu_int_perq
    (hI3 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
        volume 0 h)
    (hI4 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h)
    (N : ℕ) (G : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (x u : ℝ) (m : ℕ) (z h : ℝ) (q a : ℕ)
    (hx : 0 < x) (hu : 2 * Real.log 2 ≤ u)
    (hg : ∀ l, |g l| ≤ 1)
    (hG : ∀ k, ∀ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
      G k l = g l * (u / Real.log (x / l)) ^ (k + 2))
    (hS : ∀ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), 1 ≤ l ∧ u ≤ Real.log (x / l))
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x) :
    |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        g l * ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)| ≤
      (2 / x) * ∫ t in (0 : ℝ)..h, (∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), G k l * wuThetaH z t q a l| +
    (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH z t q a l|) := by
  set S := (Icc 1 N).filter (fun l => l.Coprime q) with hSdef
  have hu0 : 0 < u := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hlz : ∀ l ∈ S, (l : ℝ) < z := by
    intro l hl
    have h1 := (hS l hl).2
    have hl1 : (0 : ℝ) < l := by exact_mod_cast (hS l hl).1
    have h4 : Real.log 4 ≤ Real.log (x / l) := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have h5 : (4 : ℝ) ≤ x / l := (Real.log_le_log_iff (by norm_num) (by positivity)).1 h4
    rw [le_div_iff₀ hl1] at h5
    linarith [hz.1]
  have hint1 : ∀ l ∈ S, IntervalIntegrable
      (fun t => g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))) volume 0 h :=
    fun l hl => (hI3 z h q a l hh.1 (hS l hl).1 (hlz l hl)).const_mul (g l)
  have hsumint : IntervalIntegrable (fun t => ∑ l ∈ S,
      g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))) volume 0 h :=
    wpsi_t_wu_int_isum S _ _ _ hint1
  have step1 : ∑ l ∈ S, g l * ∫ t in (0 : ℝ)..h,
        wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      ∫ t in (0 : ℝ)..h, ∑ l ∈ S,
        g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
    rw [intervalIntegral.integral_finset_sum hint1]
    exact Finset.sum_congr rfl fun l hl => (intervalIntegral.integral_const_mul _ _).symm
  rw [step1]
  refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh.1 hsumint.abs
    ((wpsi_t_wu_int_Fint_integrable hI4 N G u m z h q a hh.1).const_mul _) ?_
  intro t ht
  have := wpsi_t_wu_int_pointwise S g (fun l => wuThetaH z t q a l) G x (z + t) u m hx hu
    (fun l _ => hg l) hG hS ⟨by linarith [hz.1, ht.1], by linarith [hz.2, ht.2, hh.2]⟩
  exact this

private theorem wpsi_t_wu_int_beta_le (ε L A : ℝ) (n : ℕ) (hε : 0 < ε) (hL : 1 ≤ L) (hA : A ≤ n) :
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / (ε * L)) ^ (n + 4) / ((ε * L) / 2) ^ 2) * L ^ 3
      ≤ (8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2) / L ^ A := by
  have hL0 : 0 < L := by linarith
  have key : (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / (ε * L)) ^ (n + 4) / ((ε * L) / 2) ^ 2) * L ^ 3
      = (8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2) / L ^ (n + 3) := by
    rw [div_pow, div_pow, mul_pow, div_pow, mul_pow]
    field_simp
    ring
  rw [key]
  have hC : 0 ≤ 8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  refine div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hL0 A) ?_
  have : L ^ A ≤ L ^ (((n + 3 : ℕ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  rwa [Real.rpow_natCast] at this

private theorem wpsi_t_wu_int_alpha_le (ε L : ℝ) (m : ℕ) (hε : 0 < ε) (hL : 1 ≤ L) :
    ∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / (ε * L) ^ (k + 2) ≤
      ∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / ε ^ (k + 2) := by
  refine Finset.sum_le_sum (fun k hk => ?_)
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : ε ^ (k + 2) ≤ (ε * L) ^ (k + 2) :=
    pow_le_pow_left₀ hε.le (by nlinarith) _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- Final arithmetic of the integral term: constants collected. -/
private theorem wpsi_t_wu_int_final (x P D L sα β C1 C2 K K1 : ℝ) (hx : 0 < x) (hP : 0 ≤ P) (hPx : P ≤ x)
    (hD : 0 < D) (hsα : sα ≤ C1) (hβL : β * L ^ 3 ≤ C2 / D) (hK : 0 ≤ K) (hK1 : 0 ≤ K1)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    (2 / x) * (P * (sα * (K * P / D) + β * (K1 * P * L ^ 3))) ≤
      (2 * (C1 * K + C2 * K1) + 1) * P / D := by
  have h1 : sα * (K * P / D) ≤ C1 * (K * P / D) :=
    mul_le_mul_of_nonneg_right hsα (by positivity)
  have h2 : β * (K1 * P * L ^ 3) ≤ C2 / D * (K1 * P) := by
    calc β * (K1 * P * L ^ 3) = (β * L ^ 3) * (K1 * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβL (by positivity)
  have hE : 0 ≤ C1 * K + C2 * K1 := by positivity
  have h3 : sα * (K * P / D) + β * (K1 * P * L ^ 3) ≤ (C1 * K + C2 * K1) * P / D := by
    have : C1 * (K * P / D) + C2 / D * (K1 * P) = (C1 * K + C2 * K1) * P / D := by ring
    linarith
  have h5 : P / x ≤ 1 := (div_le_one hx).2 hPx
  calc (2 / x) * (P * (sα * (K * P / D) + β * (K1 * P * L ^ 3)))
      ≤ (2 / x) * (P * ((C1 * K + C2 * K1) * P / D)) := by gcongr
    _ = 2 * (C1 * K + C2 * K1) * (P / x) * (P / D) := by field_simp
    _ ≤ 2 * (C1 * K + C2 * K1) * 1 * (P / D) := by gcongr
    _ ≤ (2 * (C1 * K + C2 * K1) + 1) * P / D := by
      have : 0 ≤ P / D := by positivity
      have e : (2 * (C1 * K + C2 * K1) + 1) * P / D = 2 * (C1 * K + C2 * K1) * (P / D) + P / D := by ring
      rw [e]; linarith

/-- Wu 1993 page 111, the integral term of the partial summation: the weight 1 / ((z + t) log^2 ((z + t) / l)) is expanded as in the log weight case, the supremum over t at each q is replaced by a nearly maximising t_q (an admissible choice of h at q for the theta bound) via the choice lemma, and the t range of length at most x^theta is paid against the weight 1 / (z + t) at most 2 / x. -/
private theorem wpsi_t_wuSumBound_integral_of_triv :
    WuSumBound wuThetaH → type_of% wpsi_t_wu_theta_trivial_sum →
      (∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
        IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
          volume 0 h) →
      (∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h) →
      WuSumBound (fun z h q a l =>
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
  intro hWu hTriv hI3 hI4 θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, K, hK, x0, hx0⟩ := hWu θ ε A hε hθ1 hθ2 hA
  obtain ⟨K1, x1, hK1, hx1⟩ := hTriv θ ε hε hθ1 hθ2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈A⌉₊ := ⟨_, rfl⟩
  have hAn : A ≤ n := by rw [hn]; exact Nat.le_ceil A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / ε ^ (k + 2) :=
    ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ,
      C2 = 8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2 := ⟨_, rfl⟩
  have hC1nn : 0 ≤ C1 := by rw [hC1]; positivity
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨B, hB, 2 * (C1 * K + C2 * K1) + 1, by have := mul_nonneg hC1nn hK.le; have := mul_nonneg hC2nn hK1.le; linarith,
    max (max x0 x1) (Real.exp (1 + 2 / ε)), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxx1 : x1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hL : 1 + 2 / ε ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := by
    have : 0 ≤ 2 / ε := by positivity
    linarith
  have hx1' : 1 < x := by
    have h0 : 0 < 2 / ε := by positivity
    have h1 := Real.add_one_lt_exp (show 1 + 2 / ε ≠ 0 by positivity)
    exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hxθ : x ^ θ ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1'.le hθ2
    rwa [Real.rpow_one] at this
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = ε * Real.log x := ⟨_, rfl⟩
  have hu : 2 * Real.log 2 ≤ u := by
    have h1 : ε * (1 + 2 / ε) ≤ u := by rw [hudef]; exact mul_le_mul_of_nonneg_left hL hε.le
    have h2 : ε * (1 + 2 / ε) = ε + 2 := by field_simp
    linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ := ⟨_, rfl⟩
  obtain ⟨Gk, hGk⟩ : ∃ Gk : ℕ → ℕ → ℝ, Gk = fun k l =>
      if l ∈ Icc 1 N then g l * (u / Real.log (x / l)) ^ (k + 2) else 0 := ⟨_, rfl⟩
  have hlb : ∀ l ∈ Icc 1 N, u ≤ Real.log (x / l) := by
    intro l hl
    rw [hudef]
    exact wpsi_t_wu_int_logbound x ε θ l hx1'.le hθ2 (by rw [← hN]; exact hl) hε
  have hGb : ∀ k l, |Gk k l| ≤ 1 := by
    intro k l
    rw [hGk]
    dsimp only
    split_ifs with hl
    · have hLl := hlb l hl
      have h0 : 0 ≤ u / Real.log (x / l) := div_nonneg hu0.le (by linarith)
      have h1 : u / Real.log (x / l) ≤ 1 := (div_le_one (by linarith)).2 hLl
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      calc |g l| * (u / Real.log (x / l)) ^ (k + 2) ≤ 1 * 1 :=
            mul_le_mul (hg l) (pow_le_one₀ h0 h1) (pow_nonneg h0 _) zero_le_one
        _ = 1 := by norm_num
    · simp
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ := ⟨_, rfl⟩
  have hperq : ∀ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        g l * ∫ t in (0 : ℝ)..h q, wuThetaH (z q) t q (a q) l /
          ((z q + t) * Real.log ((z q + t) / l) ^ 2)| ≤
      (2 / x) * ∫ t in (0 : ℝ)..h q, (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) t q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) t q (a q) l|) := by
    intro q hq
    refine wpsi_t_wu_int_perq hI3 hI4 N Gk g x u (n + 4) (z q) (h q) q (a q) hxpos hu hg ?_ ?_
      ⟨(hz q).1, (hz q).2⟩ ⟨(hh q).1, (hh q).2.trans hxθ⟩
    · intro k l hl
      rw [hGk]
      dsimp only
      rw [if_pos (Finset.mem_filter.1 hl).1]
    · intro l hl
      exact ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1, hlb l (Finset.mem_filter.1 hl).1⟩
  have hQsub : Q ⊆ Icc 1 ⌊x ^ (θ - 1 / 2)⌋₊ := by
    rw [hQ]
    refine Finset.Icc_subset_Icc_right (Nat.floor_le_floor ?_)
    have h1 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
    exact div_le_self (by positivity) h1
  have hxθpos : 0 ≤ x ^ θ := by positivity
  have hD : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
  obtain ⟨sα, hsα⟩ : ∃ sα : ℝ, sα = ∑ k ∈ range (n + 4),
      ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β = 2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2 := ⟨_, rfl⟩
  have hβnn : 0 ≤ β := by rw [hβ]; positivity
  have hα_le : sα ≤ C1 := by
    rw [hsα, hC1, hudef]; exact wpsi_t_wu_int_alpha_le ε (Real.log x) (n + 4) hε hL1
  have hβL : β * Real.log x ^ 3 ≤ C2 / Real.log x ^ A := by
    rw [hβ, hC2, hudef]; exact wpsi_t_wu_int_beta_le ε (Real.log x) A n hε hL1 hAn
  have hR : ∀ t : ℕ → ℝ, (∀ q ∈ Q, t q ∈ Set.Icc (0 : ℝ) (h q)) →
      ∑ q ∈ Q, (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) (t q) q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (t q) q (a q) l|) ≤
        sα * (K * x ^ θ / Real.log x ^ A) + β * (K1 * x ^ θ * Real.log x ^ 3) := by
    intro t ht
    obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ, t' = fun q => if q ∈ Q then t q else 0 := ⟨_, rfl⟩
    have ht'b : ∀ q, 0 ≤ t' q ∧ t' q ≤ x ^ θ := by
      intro q; rw [ht']; dsimp only
      split_ifs with hq
      · exact ⟨(ht q hq).1, (ht q hq).2.trans (hh q).2⟩
      · exact ⟨le_refl _, hxθpos⟩
    have hsum_eq : ∑ q ∈ Q, (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) (t q) q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (t q) q (a q) l|) =
        ∑ q ∈ Q, (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) (t' q) q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) (t' q) q (a q) l|) :=
      Finset.sum_congr rfl (fun q hq => by rw [ht']; dsimp only; rw [if_pos hq])
    rw [hsum_eq]
    have hmain : ∀ k, ∑ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        Gk k l * wuThetaH (z q) (t' q) q (a q) l| ≤ K * x ^ θ / Real.log x ^ A := by
      intro k
      have := hx0 x hxx0 (Gk k) (hGb k) a t' z ha ht'b hz
      rw [← hN] at this
      rw [hQ]; exact this
    have htail : ∑ q ∈ Q, ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (t' q) q (a q) l| ≤ K1 * x ^ θ * Real.log x ^ 3 := by
      have := hx1 x hxx1 a t' z ha ht'b hz
      rw [← hN] at this
      refine le_trans ?_ this
      exact Finset.sum_le_sum_of_subset_of_nonneg hQsub
        (fun q _ _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))

    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      calc ∑ k ∈ range (n + 4), ∑ q ∈ Q, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) (t' q) q (a q) l|
          = ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            ∑ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
              Gk k l * wuThetaH (z q) (t' q) q (a q) l| :=
            Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
        _ ≤ ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            (K * x ^ θ / Real.log x ^ A) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hmain k) (by positivity))
        _ = sα * (K * x ^ θ / Real.log x ^ A) := by rw [hsα, Finset.sum_mul]
    · rw [← Finset.mul_sum, ← hβ]
      exact mul_le_mul_of_nonneg_left htail hβnn
  have hchoice := wpsi_t_wu_sum_integral_le_of_choice Q
    (fun q t => (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) t q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) t q (a q) l|)) h
    (sα * (K * x ^ θ / Real.log x ^ A) + β * (K1 * x ^ θ * Real.log x ^ 3)) (x ^ θ) hxθpos
    (fun q _ => hh q)
    (fun q _ t _ => wpsi_t_wu_int_Fint_nonneg _ _ _ _ _ _ _ _ hu0)
    (fun q _ => wpsi_t_wu_int_Fint_integrable hI4 N Gk u (n + 4) (z q) (h q) q (a q) (hh q).1) hR
  beta_reduce
  rw [← hQ, ← hN]
  refine (Finset.sum_le_sum hperq).trans ?_
  rw [← Finset.mul_sum]
  calc (2 / x) * ∑ q ∈ Q, ∫ t in (0 : ℝ)..h q, (∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) t q (a q) l| +
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH (z q) t q (a q) l|)
      ≤ (2 / x) * (x ^ θ * (sα * (K * x ^ θ / Real.log x ^ A) +
          β * (K1 * x ^ θ * Real.log x ^ 3))) :=
        mul_le_mul_of_nonneg_left hchoice (by positivity)
    _ ≤ (2 * (C1 * K + C2 * K1) + 1) * x ^ θ / Real.log x ^ A :=
        wpsi_t_wu_int_final x (x ^ θ) (Real.log x ^ A) (Real.log x) sα β C1 C2 K K1 hxpos hxθpos hxθ hD
          hα_le hβL hK.le hK1.le hC1nn hC2nn



/-- The exact statement of `leaf_split118_wu_theta_integral_kernel` proved from the
integral-kernel helpers. -/
private theorem wpsi_t_theta_integral_kernel_proved :
    WuSumBound wuThetaH →
      WuSumBound (fun z h q a l =>
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) :=
  fun hθ => wpsi_t_wuSumBound_integral_of_triv hθ wpsi_t_wu_theta_trivial_sum
    (fun z h q a l hh hl hlz => wpsi_t_wu_theta_integrand_integrable z h q a l hh hl hlz)
    (fun z h q a l hh => wpsi_t_wu_theta_integrable_t z h q a l hh)

/-- LEAF: partial summation in the passage from display 1.5 to display 1.7, Wu 1993 page 111.
H1 equals H_theta(z, h) / log((z + h)/l) plus the integral over h' in [0, h] of H_theta(z, h')
dh' / ((z + h') log^2((z + h')/l)); the main terms match exactly and H_theta(z, 0) = 0 handles
the choice of h' at each q. The weights depend on q through z and h', so the theta bound is
applied after writing log((z + h')/l) = log(x/l) + c, |c| at most log 2, and expanding in
powers of c / log(x/l) to a depth depending on A. Same B. Class MEDIUM. -/
theorem leaf_split118_wu_theta_imp_thm2_bdd :
    WuSumBound wuThetaH → WuSumBound wuH1 := by
  
  intro hθ
  exact wpsi_t_wuSumBound_congr _ _
    (wpsi_t_wuSumBound_add _ _
      (wpsi_t_leaf_split118_wu_theta_log_weight hθ)
      (wpsi_t_theta_integral_kernel_proved hθ))
    (fun z h q a l hh hl hlz => wpsi_t_wu_partial_sum_identity z h q a l hh hl hlz)
end WuPsiThetaProof
/-- Display 1.5 for theta from display 1.5 for psi and the prime power bound: psi equals
theta plus the prime power part, term by term in the weight, so H = H_theta + the prime power
difference, and the triangle inequality gives the bound with K = K1 + K2. -/
theorem wuThm1Theta_of_psi_pp (h1 : WuSumBound wuPsiH)
    (h2 : ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuPPDiff (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A) :
    WuSumBound wuThetaH := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K1, hK1, x1, H1⟩ := h1 θ ε A hε hθ hθ1 hA
  obtain ⟨K2, hK2, x2, H2⟩ := h2 θ ε A B hε hθ hθ1 hA hB
  refine ⟨B, hB, K1 + K2, by positivity, max x1 x2, fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg a h z ha hh hz
  have hsplit : ∀ z' h' : ℝ, ∀ q a' l : ℕ,
      wuThetaH z' h' q a' l = wuPsiH z' h' q a' l - wuPPDiff z' h' q a' l := by
    intro z' h' q a' l
    have hw : ∀ z'' : ℝ, wuWSum (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) z'' q a' l =
        wuWSum (fun n => if n.Prime then Real.log n else 0) z'' q a' l +
        wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
          z'' q a' l := by
      intro z''
      unfold wuWSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hn : n.Prime
      · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
      · simp [hn]
    unfold wuThetaH wuPsiH wuPPDiff
    rw [hw (z' + h'), hw z']
    ring
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuThetaH (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        (|∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuPsiH (z q) (h q) q (a q) l| +
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuPPDiff (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        have : ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuThetaH (z q) (h q) q (a q) l =
            (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuPsiH (z q) (h q) q (a q) l) -
            ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuPPDiff (z q) (h q) q (a q) l := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hsplit]; ring
        rw [this]
        exact abs_sub _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring


/-- Display 1.5 for psi from display 1.5 for theta and the prime power bound: the converse of
`wuThm1Theta_of_psi_pp`, using the proved `leaf_split118_wu_prime_power_negligible` directly. -/
private theorem wpsi_of_theta_pp (h1 : WuSumBound wuThetaH) : WuSumBound wuPsiH := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K1, hK1, x1, H1⟩ := h1 θ ε A hε hθ hθ1 hA
  obtain ⟨K2, hK2, x2, H2⟩ :=
    leaf_split118_wu_prime_power_negligible θ ε A B hε hθ hθ1 hA hB
  refine ⟨B, hB, K1 + K2, by positivity, max x1 x2, fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg a h z ha hh hz
  have hsplit : ∀ z' h' : ℝ, ∀ q a' l : ℕ,
      wuPsiH z' h' q a' l = wuThetaH z' h' q a' l + wuPPDiff z' h' q a' l := by
    intro z' h' q a' l
    have hw : ∀ z'' : ℝ, wuWSum (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) z'' q a' l =
        wuWSum (fun n => if n.Prime then Real.log n else 0) z'' q a' l +
        wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
          z'' q a' l := by
      intro z''
      unfold wuWSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hn : n.Prime
      · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
      · simp [hn]
    unfold wuThetaH wuPsiH wuPPDiff
    rw [hw (z' + h'), hw z']
    ring
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuPsiH (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        (|∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuThetaH (z q) (h q) q (a q) l| +
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuPPDiff (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        have : ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuPsiH (z q) (h q) q (a q) l =
            (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuThetaH (z q) (h q) q (a q) l) +
            ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuPPDiff (z q) (h q) q (a q) l := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hsplit]
          ring
        rw [this]
        exact abs_add_le _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

/-- The psi form and the theta form of Wu 1993 display 1.5 are equivalent, given the proved
prime power bound `leaf_split118_wu_prime_power_negligible`. -/
private theorem wuSumBound_wuPsiH_iff_wuThetaH : WuSumBound wuPsiH ↔ WuSumBound wuThetaH :=
  ⟨fun h => wuThm1Theta_of_psi_pp h leaf_split118_wu_prime_power_negligible,
   fun h => wpsi_of_theta_pp h⟩

/-- The bounded coefficient form of Wu 1993 display 1.7 from the three LEAFs of this file. -/
theorem wuThm2Bdd_of_split : WuSumBound wuH1 :=
  leaf_split118_wu_theta_imp_thm2_bdd
    (wuThm1Theta_of_psi_pp leaf_split118_wu_thm1_psi_bdd
      leaf_split118_wu_prime_power_negligible)

/-- The exact statement of `leaf_split118_wu_theorem2_bdd`, assembled from the three LEAFs of
this file. CONDITIONAL ON them. -/
theorem leaf_split118_wu_theorem2_bdd_of_split :
    type_of% leaf_split118_wu_theorem2_bdd :=
  wuThm2Bdd_of_split

section WuPsiCharProof
open scoped ComplexConjugate
open Classical

/-- The conjugate of a Dirichlet character value at a unit is the value at the inverse. -/
private theorem wpsi_c_wu_conj_char_apply_inv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {a : ZMod q}
    (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  have h1 : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).2 rfl, map_one]
  have h2 : χ a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h3 : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [h3]
  have := MulChar.star_apply' χ a
  rw [MulChar.inv_apply_eq_inv'] at this
  simpa using this

/-- For h at least 0 and l at least 1, H of Wu page 111 is the von Mangoldt sum over
z < l n <= z + h with l n = a mod q, minus the main term. -/
private theorem wpsi_c_wuPsiH_eq_filter (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    wuPsiH z h q a l =
      (∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => l * n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ)) - (h / l) / (q.totient : ℝ) := by
  unfold wuPsiH wuWSum
  set F1 := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hF1
  set F0 := (range (⌊z⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) with hF0
  have hsub : F0 ⊆ F1 := by
    intro n hn
    simp only [hF0, hF1, mem_filter, mem_range] at hn ⊢
    obtain ⟨h1, h2, h3⟩ := hn
    refine ⟨?_, h2.trans (by linarith), h3⟩
    have := Nat.floor_le_floor (show z ≤ z + h by linarith)
    omega
  have hset : F1 \ F0 = ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
        (fun n => l * n ≡ a [MOD q]) := by
    ext n
    rw [Finset.mem_sdiff]
    simp only [hF0, hF1, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, ?_, h2⟩, h3⟩
      by_contra hc
      push Not at hc
      apply h4
      refine ⟨?_, hc, h3⟩
      have hn : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hl
      have : n ≤ ⌊z⌋₊ := Nat.le_floor (hn.trans hc)
      omega
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, h3, h4⟩, ?_⟩
      rintro ⟨_, h6, _⟩
      linarith
  have := Finset.sum_sdiff hsub (f := fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
  rw [hset] at this
  linarith

open Classical in
/-- Wu 1993 relation 3.1, page 116, for one l coprime to q: phi(q) times H equals E for the
principal character plus the sum over the non principal characters of conj(chi(a)) chi(l) E.
By orthogonality, Mathlib `DirichletCharacter.sum_char_inv_mul_char_eq`. PROVED. -/
private theorem wpsi_c_wu_key_identity (z h : ℝ) (q a l : ℕ) [NeZero q] (hh : 0 ≤ h) (ha : a.Coprime q)
    (hl : l.Coprime q) (hl1 : 1 ≤ l) :
    ((q.totient : ℝ) : ℂ) * ((wuPsiH z h q a l : ℝ) : ℂ) = ((((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q), (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l) : ℝ) : ℂ) +
      ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
  have hq0 : (q.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q)); positivity
  have hA := wpsi_c_wuPsiH_eq_filter z h q a l hh hl1
  have haU : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hlU : IsUnit (l : ZMod q) := (ZMod.isUnit_iff_coprime l q).2 hl
  generalize hS : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) = S at hA ⊢
  have hfull : ∑ χ : DirichletCharacter ℂ q, conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
      ((q.totient : ℝ) : ℂ) *
        ((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) := by
    calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (χ (a : ZMod q)⁻¹ * χ ((l * n : ℕ) : ZMod q)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [wpsi_c_wu_conj_char_apply_inv q χ haU, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast
          rw [map_mul]; ring
      _ = ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ ((l * n : ℕ) : ZMod q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (if (a : ZMod q) = ((l * n : ℕ) : ZMod q) then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ haU]
      _ = _ := by
          rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hmod : l * n ≡ a [MOD q]
          · have hz : (a : ZMod q) = ((l * n : ℕ) : ZMod q) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod.symm
            rw [if_pos hz, if_pos hmod]
            push_cast
            ring
          · have hz : ¬ (a : ZMod q) = ((l * n : ℕ) : ZMod q) := fun hc =>
              hmod ((ZMod.natCast_eq_natCast_iff _ _ _).1 hc.symm)
            rw [if_neg hz, if_neg hmod]
            simp
  have hprin : conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
        (1 : DirichletCharacter ℂ q) (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)
      = ((∑ n ∈ S.filter (fun n => n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) := by
    rw [MulChar.one_apply haU, MulChar.one_apply hlU]
    simp only [map_one, one_mul]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime q
    · have : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 hc
      simp [MulChar.one_apply this, hc]
    · have : ¬ IsUnit (n : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime n q).1 hu)
      simp [MulChar.map_nonunit _ this, hc]
  have hsplit : ∑ χ : DirichletCharacter ℂ q, conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
      (conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) * (1 : DirichletCharacter ℂ q) (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) +
      ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
    have hpt : ∀ χ : DirichletCharacter ℂ q,
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
        (if χ = 1 then conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
          (1 : DirichletCharacter ℂ q) (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (1 : DirichletCharacter ℂ q) (n : ZMod q) else 0) +
        (if χ = 1 then 0 else conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
      intro χ
      by_cases hχ : χ = 1
      · subst hχ; simp
      · simp [hχ]
    rw [Finset.sum_congr rfl (fun χ _ => hpt χ), Finset.sum_add_distrib]
    simp
  have hE0 : ((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q), (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l) = (∑ n ∈ S.filter (fun n => n.Coprime q),
      (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l := by
    congr 2
    rw [← hS, Finset.filter_filter]
    refine Finset.filter_congr fun n _ => ?_
    simp only [and_assoc]
  rw [hE0, hA]
  have h2 : ((q.totient : ℝ) : ℂ) * ((((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
      (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l / (q.totient : ℝ) : ℝ)) : ℂ) =
      ((q.totient : ℝ) : ℂ) * ((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) - ((h / l : ℝ) : ℂ) := by
    push_cast
    have h3 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hq0
    have h4 : (l : ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    field_simp
  rw [h2, ← hfull, hsplit, hprin]
  push_cast
  ring

/-- Wu 1993 relations 3.1 and 3.2 in pointwise form, with `wuE0` and `wuR2Inner` written out
inline: the sum over l of g(l) H is bounded by 1/phi(q) times the absolute value of the
g weighted principal part plus the norm of the non principal part. -/
private theorem wpsi_c_wu_display31_pointwise
    (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ) [NeZero q] (hh : 0 ≤ h) (hq : 0 < q)
    (ha : a.Coprime q) :
    |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| ≤
      1 / (q.totient : ℝ) *
        (|∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * ((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q), (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l)| +
          ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
              conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hcomplex : ((q.totient : ℝ) : ℂ) *
        ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l : ℝ) : ℂ) =
      ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * ((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q), (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l) : ℝ) : ℂ) +
      ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    have hk := wpsi_c_wu_key_identity z h q a l hh ha hl2 (Finset.mem_Icc.1 hl1).1
    push_cast
    rw [mul_left_comm]
    push_cast at hk
    rw [hk]
    ring
  have hnorm : (q.totient : ℝ) *
      |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| ≤
      |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * ((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q), (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l)| +
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
    have e : ‖((q.totient : ℝ) : ℂ) *
        ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l : ℝ) : ℂ)‖ =
        (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hφ]
    rw [← e, hcomplex]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hφ]
  linarith

end WuPsiCharProof

#print axioms wuThm1Theta_of_psi_pp
#print axioms wuThm2Bdd_of_split
#print axioms leaf_split118_wu_theorem2_bdd_of_split

end LeanLab.Cai2002
