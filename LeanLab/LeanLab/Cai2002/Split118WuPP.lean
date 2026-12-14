/-
Second level split of the MEDIUM LEAF `leaf_split118_wu_prime_power_negligible`,
Split118WuPsi.lean: the prime powers p^k with k at least 2 counted by psi and not by the prime
count, in the passage from J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, display 1.5 to
display 1.7, page 111. ROUTE BURST burst-20261209, session S4, KEEP GOING on target Cai2002,
part p4 of claude/Cai2002-S4-01.

The falsifier review of the S4 split showed that the count per q and l of 2^(omega(q) + 2)
times (interval length / q + 1) suffices only up to theta = 4/5 + 2 epsilon / 5, and that for all
theta up to 1 the bound needs a hyperbola split at l = x^(1/3). The split is made here:

* LEAF `leaf_split118_wu_pp_square_small_l`, class MEDIUM: prime squares p^2, l at most x^(1/3):
  per q and l at most 2^(omega(q) + 2) (Delta_l / q + 1) values of p, total O(x^(theta - 1/6) log^3 x).
* LEAF `leaf_split118_wu_pp_square_large_l`, class MEDIUM: prime squares p^2, l above x^(1/3):
  count by p at least sqrt(x / (2 L)), at most h / (p^2 q) + 1 values of l for each p and q,
  total O(x^(theta - min(epsilon / 2, 1/6)) log^2 x).
* LEAF `leaf_split118_wu_pp_higher`, class MEDIUM: prime powers p^k with k at least 3, every l:
  O(x^(1/3) log x) pairs (p, k), total O(x^(theta - 1/6) log x) plus a tail.
* PROVED `wuPP_negligible_of_split`: the exact statement of
  `leaf_split118_wu_prime_power_negligible` from the three LEAFs, by splitting the weight
  Lambda on non primes into prime squares and the rest, and the l sum at x^(1/3).

Definitions added: `wuWDiff`, `wuPPw2`, `wuPPw3`. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPsi

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The weighted difference of `wuWSum`, the weight w over n with z < l n at most z + h and
l n = a mod q, as in the von Mangoldt sums of Wu 1993 page 111. -/
def wuWDiff (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) : ℝ :=
  wuWSum w (z + h) q a l - wuWSum w z q a l

open Classical in
/-- The von Mangoldt weight on prime squares p^2, zero elsewhere. -/
def wuPPw2 (n : ℕ) : ℝ :=
  if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0

open Classical in
/-- The von Mangoldt weight on non primes that are not prime squares, that is p^k with k at
least 3, zero elsewhere. -/
def wuPPw3 (n : ℕ) : ℝ :=
  if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)

theorem wuPPDiff_eq_split (z h : ℝ) (q a l : ℕ) :
    wuPPDiff z h q a l = wuWDiff wuPPw2 z h q a l + wuWDiff wuPPw3 z h q a l := by
  have hw : ∀ z'' : ℝ, wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
      z'' q a l = wuWSum wuPPw2 z'' q a l + wuWSum wuPPw3 z'' q a l := by
    intro z''
    unfold wuWSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold wuPPw2 wuPPw3
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hs : ∃ p, p.Prime ∧ n = p ^ 2 <;> simp [hp, hs]
  unfold wuPPDiff wuWDiff
  rw [hw (z + h), hw z]
  ring

-- ============================================================================
-- Helper lemmas for the three LEAF proofs
-- ============================================================================

-- Helper: tau(q) / q as a sum over factorizations q = d e of 1 / (d e).
theorem wuPP_card_divisors_div_eq (q : ℕ) (_hq : q ≠ 0) :
    (q.divisors.card : ℝ) / q =
      ∑ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) := by
  have h1 : ∀ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) = 1 / q := by
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    rw [← hp.1]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.map_div_right_divisors, card_map,
    nsmul_eq_mul]
  ring

-- Helper: the sum of tau(q) / q over q at most N is at most the square of the harmonic sum.
theorem wuPP_sum_card_divisors_div_le (N : ℕ) :
    ∑ q ∈ Icc 1 N, (q.divisors.card : ℝ) / q ≤ (∑ d ∈ Icc 1 N, (1 : ℝ) / d) ^ 2 := by
  have h1 : ∑ q ∈ Icc 1 N, (q.divisors.card : ℝ) / q =
      ∑ q ∈ Icc 1 N, ∑ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    exact wuPP_card_divisors_div_eq q this
  rw [h1, ← Finset.sum_biUnion]
  · rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [one_div_mul_one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
      obtain ⟨q, ⟨hq1, hqN⟩, hpq, hq0⟩ := hp
      simp only [Finset.mem_product, Finset.mem_Icc]
      have h1 : p.1 ≠ 0 := by rintro h; rw [h] at hpq; omega
      have h2 : p.2 ≠ 0 := by rintro h; rw [h] at hpq; omega
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · have : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
        omega
      · have : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
        omega
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
      exact hab (hpa.1.symm.trans hpb.1)
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
    exact hab (hpa.1.symm.trans hpb.1)

-- Helper: the harmonic sum up to N is at most 1 + log N.
theorem wuPP_harmonic_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, (1 : ℝ) / d ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this

-- Helper: eventually (log x)^3 * (log x)^A ≤ x^(1/6).
theorem wuPP_log_pow_le_rpow (A : ℝ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → 1 ≤ Real.log x →
      Real.log x ^ 3 * Real.log x ^ A ≤ x ^ (1 / 6 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 + A) (by norm_num : (0 : ℝ) < 1 / 6)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x1 1, fun x hx hl => ?_⟩
  have hx' := hx1 x ((le_max_left _ _).trans hx)
  have hx0 : 0 ≤ x := by linarith [le_max_right x1 1]
  have hlpos : 0 < Real.log x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] at hx'
  rw [Real.rpow_add hlpos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx'
  exact hx'

-- Helper: at most H / q + 1 naturals in a half open interval of length H, pairwise congruent mod q.
theorem wuPP_card_le_of_modEq (S : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) (A H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ l ∈ S, A < (l : ℝ) ∧ (l : ℝ) ≤ A + H)
    (hmod : ∀ l1 ∈ S, ∀ l2 ∈ S, l1 ≡ l2 [MOD q]) :
    (S.card : ℝ) ≤ H / q + 1 := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · simp [hS0]; positivity
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : S.card ≤ (range (⌊H / q⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun l => (l - m) / q) ?_ ?_
    · intro l hl
      simp only [coe_range, Set.mem_Iio]
      rw [Nat.lt_succ_iff]
      apply Nat.le_floor
      have hml : m ≤ l := S.min'_le l hl
      have h1 : (((l - m) / q : ℕ) : ℝ) ≤ ((l - m : ℕ) : ℝ) / q := Nat.cast_div_le
      have h2 : ((l - m : ℕ) : ℝ) = (l : ℝ) - m := by push_cast [hml]; ring
      have h3 := hS l hl
      have h4 := hS m hmS
      refine h1.trans ?_
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith) hqpos.le
    · intro l1 hl1 l2 hl2 heq
      have hm1 : m ≤ l1 := S.min'_le l1 hl1
      have hm2 : m ≤ l2 := S.min'_le l2 hl2
      have hd1 : q ∣ l1 - m := (Nat.modEq_iff_dvd' hm1).mp (hmod m hmS l1 hl1)
      have hd2 : q ∣ l2 - m := (Nat.modEq_iff_dvd' hm2).mp (hmod m hmS l2 hl2)
      have e1 := Nat.mul_div_cancel' hd1
      have e2 := Nat.mul_div_cancel' hd2
      beta_reduce at heq
      rw [heq] at e1
      omega
  rw [card_range] at hcard
  have hf : (⌊H / q⌋₊ : ℝ) ≤ H / q := Nat.floor_le (by positivity)
  have : (S.card : ℝ) ≤ (⌊H / q⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

-- Helper: the difference of two `wuWSum` as one sum over the set difference.
theorem wuPP_wuWDiff_eq_sdiff (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) :
    wuWDiff w z h q a l =
      ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
        (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]), w n := by
  unfold wuWDiff wuWSum
  have hsub : (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) ⊆
      (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
    have : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_mono (by linarith)
    omega
  rw [← Finset.sum_sdiff hsub]
  ring

-- Helper: membership in the set difference: z < l n at most z + h, l n = a mod q.
theorem wuPP_mem_sdiff {z h : ℝ} {q a l n : ℕ} (hl : 1 ≤ l)
    (hn : n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
        (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q])) :
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q] := by
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨⟨_, h1, h2⟩, h3⟩ := hn
  refine ⟨?_, h1, h2⟩
  by_contra hc
  replace hc := not_lt.mp hc
  apply h3
  refine ⟨?_, hc, h2⟩
  have hnl : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have : n ≤ ⌊z⌋₊ := Nat.le_floor (hnl.trans hc)
  omega

-- ============================================================================
-- LEAF 1: square_small_l
-- ============================================================================

/-- LEAF: Wu 1993 page 111, prime squares with l at most x^(1/3), the count for one q.
Each l contributes the sum of log p over primes p with z < l p^2 at most z + h and
l p^2 = a mod q. Fixing one such p0, every other p has d = gcd(p - p0, q) with p = p0 mod d
and p = -p0 mod q/d, one class modulo lcm(d, q/d) which is at least q/2 since gcd(d, q/d)
divides 2 p0; so at most tau(q) (2 Delta / q + 1) primes, Delta at most h / (2 sqrt z)
at most x^(theta - 1/2), each log p at most log (2 x). At most x^(1/3) values of l.
Class MEDIUM. -/
theorem leaf_wu_pp_square_small_l_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 z h q a l| ≤
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) := by sorry

-- Helper: the window sets of `wuWSum` are nested for h at least 0.
theorem wuWSum_window_subset (z h : ℝ) (hh : 0 ≤ h) (q a l : ℕ) :
    (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) ⊆
      (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
  have : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  omega

-- Helper: Wu 1993 page 111, prime squares, one q and one l. `wuWDiff wuPPw2 z h q a l` is the
-- sum of Lambda(p^2) = log p over primes p with z < l p^2 at most z + h and l p^2 = a mod q,
-- since the window sets of `wuWSum` are nested for h at least 0; each log p is at most log (2 x)
-- as p^2 at most z + h at most 2 x, and p at most 2 x. Class EASY.
theorem leaf_wu_pp2_diff_le_count :
    ∀ x : ℝ, 2 ≤ x → ∀ q a l : ℕ, 1 ≤ l → ∀ h z : ℝ, 0 ≤ h → h ≤ x → 0 < z → z ≤ x →
      |wuWDiff wuPPw2 z h q a l| ≤ log (2 * x) *
        (((Icc 1 ⌊2 * x⌋₊).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q])).card : ℝ) := by sorry

-- Auxiliary: wuS1_key
theorem wuS1_key (q x0 A B : ℤ) (hq : q ≠ 0) (hc : IsCoprime x0 q)
    (hA : q ∣ A * (A + 2 * x0)) (hB : q ∣ B * (B + 2 * x0))
    (hg : Int.gcd A q = Int.gcd B q) : q ∣ 2 * (A - B) := by sorry

-- Auxiliary: wuS1_mod
theorem wuS1_mod (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ (q : ℝ) ≤ 2 * m ∧ ∀ X : ℤ, (q : ℤ) ∣ 2 * X → (m : ℤ) ∣ X := by sorry

-- Helper: Wu 1993 page 111, the count of square roots in a window. The p with
-- z < l p^2 at most z + h lie in an interval of length (sqrt(z + h) - sqrt z) / sqrt l, at most
-- Delta = sqrt(z + h) - sqrt z. Fix one p0 in the set, prime to q since a is. For each other p,
-- q divides (p - p0)(p + p0) since l is prime to q; with d = gcd(p - p0, q), q/d divides p + p0,
-- so p lies in one class modulo lcm(d, q/d), and gcd(d, q/d) divides 2 p0 and q, hence 2, so
-- lcm(d, q/d) is at least q/2. At most 2 Delta / q + 1 values of p for each of the tau(q)
-- divisors d. Class MEDIUM.
theorem leaf_wu_sq_class_count :
    ∀ (N q a l : ℕ), 1 ≤ q → 1 ≤ l → l.Coprime q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → 0 < z →
      (((Icc 1 N).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q])).card : ℝ) ≤
        (q.divisors.card : ℝ) * (2 * (√(z + h) - √z) / q + 1) := by sorry

-- Helper: The window length: for x/2 < z at most x and 0 at most h at most x^theta,
-- sqrt(z + h) - sqrt z is at most x^(theta - 1/2).
theorem wu_sqrt_window_le (x θ h z : ℝ) (hx : 0 < x) (hh0 : 0 ≤ h) (hh : h ≤ x ^ θ)
    (hz : x / 2 < z) : √(z + h) - √z ≤ x ^ (θ - 1 / 2) := by sorry

-- The exact statement of `leaf_wu_pp_square_small_l_count` from the two LEAFs of this section.
theorem wuPP_square_small_l_count_of_parts : type_of% leaf_wu_pp_square_small_l_count := by sorry

-- Helper: Proved here, formerly a LEAF: the sum over q at most Q = x^(theta - 1/2) / log x ^ B of the
-- bound of `leaf_wu_pp_square_small_l_count`, Wu 1993 page 111. With the sum of tau(q) / q at
-- most (1 + log Q)^2 and the sum of tau(q) at most Q (1 + log Q), the total is
-- O(x^(theta - 1/6) log^3 x), below K x^theta / log x ^ A. Every B. Class EASY to MEDIUM.
theorem leaf_wu_pp_square_small_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) ≤ K * x ^ θ / log x ^ A := by sorry

-- The exact statement of `leaf_split118_wu_pp_square_small_l` from the count and the q sum.
theorem wuPP_square_small_l_of_parts : type_of% leaf_split118_wu_pp_square_small_l := by sorry

-- ============================================================================
-- LEAF 2: square_large_l
-- ============================================================================

-- Helper: one prime square term: if x^epsilon is below 2 p^2, then 1 / p^2 is at most
-- 2 x^(-epsilon/4) / p^(3/2).
theorem wuLQ_inv_sq (x ε : ℝ) (hx : 1 ≤ x) (p : ℕ) (hp : 1 ≤ p)
    (h : x ^ ε < 2 * (p : ℝ) ^ 2) :
    ((p : ℝ) ^ 2)⁻¹ ≤ 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by sorry

/-- LEAF: Wu 1993 page 111, prime squares with l above x^(1/3), the count for one q, by p.
The prime p satisfies x / (2 L) < p^2, L = x^((5 theta - 3)/2 - epsilon), since z < l p^2 and
l at most L, and p at most 2 x^(1/3) since l p^2 at most 2 x and l above x^(1/3). For each p,
p prime to q, the l lie in the interval (z / p^2, (z + h) / p^2] and in the class
a p^(-2) mod q, at most h / (p^2 q) + 1 of them; log p at most log (2 x). Class MEDIUM. -/
theorem leaf_wu_pp_square_large_l_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 z h q a l| ≤
          log (2 * x) * ∑ p ∈ (Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).filter
              (fun (p : ℕ) => x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ 2),
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) := by sorry

-- Helper: A finite sum of n^(-s), s above 1, is at most the full series.
theorem wuLQ_sum_le_tsum (s : ℝ) (hs : 1 < s) (S : Finset ℕ) :
    ∑ n ∈ S, ((n : ℝ) ^ s)⁻¹ ≤ ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ := by sorry

-- Helper: The harmonic sum up to Q at most x is at most x^eta times zeta(1 + eta).
theorem wuLQ_harmonic (x η : ℝ) (hx : 1 ≤ x) (hη : 0 < η) (Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ x ^ η * ∑' n : ℕ, ((n : ℝ) ^ (1 + η))⁻¹ := by sorry

-- Helper: Proved here, formerly a LEAF: the sum over q at most Q of the bound of
-- `leaf_wu_pp_square_large_l_count`, Wu 1993 page 111. Since p^2 is above x / (2 L), at least
-- x^epsilon / 2 for theta at most 1, the sum of 1 / p^2 is O(x^(-epsilon/2)); the count of p is
-- at most 2 x^(1/3) and Q x^(1/3) is x^(theta - 1/6) / log x ^ B. Total
-- O(x^(theta - min(epsilon / 2, 1/6)) log^2 x). Every B. Class EASY to MEDIUM.
theorem leaf_wu_pp_square_large_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ p ∈ (Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).filter
              (fun (p : ℕ) => x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ 2),
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) ≤ K * x ^ θ / log x ^ A := by sorry

-- The exact statement of `leaf_split118_wu_pp_square_large_l` from the count and the q sum.
theorem wuPP_square_large_l_of_parts : type_of% leaf_split118_wu_pp_square_large_l := by sorry

-- ============================================================================
-- LEAF 3: higher
-- ============================================================================

-- Helper: at most H / (n * q) + 1 naturals l in a half open interval of length H/n,
-- pairwise congruent mod q, with n coprime to q.
theorem wuPP_class_count_le (S : Finset ℕ) (z h : ℝ) (q a n : ℕ) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hn : 1 ≤ n) (hh : 0 ≤ h) :
    ((S.filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
        l * n ≡ a [MOD q])).card : ℝ) ≤ h / (n * q) + 1 := by sorry

-- Helper: the difference of two `wuWSum` as one sum over the range with an ite.
theorem wuWDiff_eq_sum_ite (w : ℕ → ℝ) (z h : ℝ) (hh : 0 ≤ h) (q a l : ℕ) (hl : 1 ≤ l) :
    wuWDiff w z h q a l = ∑ n ∈ range (⌊z + h⌋₊ + 1),
      if (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q])
        then w n else 0 := by sorry

-- Helper: wuPPw3 is nonnegative.
theorem wuPPw3_nonneg (n : ℕ) : 0 ≤ wuPPw3 n := by sorry

-- Helper: if wuPPw3 n ≠ 0, then n = p^k for some prime p and k ≥ 3.
theorem wuPPw3_ne_zero (n : ℕ) (hn : wuPPw3 n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p ^ k = n ∧ wuPPw3 n = Real.log p := by sorry

/-- LEAF: Wu 1993 page 111, prime powers n = p^k with k at least 3, the count for one q, by the
pair p, k. Here n at most 2 x, so 2^k at most 2 x and k at most log_2 (2 x), and n above
x / (2 L) since z < l n with l at most L. For each pair the l lie in (z / n, (z + h) / n] and in
the class a n^(-1) mod q, at most h / (n q) + 1 of them, with weight log p at most log (2 x).
The sum over p runs over every integer p at least 2, a majorant of the primes. Class MEDIUM. -/
theorem leaf_wu_pp_higher_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 z h q a l| ≤
          log (2 * x) * ∑ k ∈ Icc 3 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) := by sorry

-- Helper: x^(-epsilon/4) * p^(-k) <= 2 * x^(-epsilon/4) * p^(-3/2) for k >= 2
theorem wuS1_inv_pow (x ε : ℝ) (hx : 1 ≤ x) (p k : ℕ) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (h : x ^ ε < 2 * (p : ℝ) ^ k) :
    ((p : ℝ) ^ k)⁻¹ ≤ 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by sorry

-- Helper: a finite sum of n^(-s) is bounded
theorem wuS1_card (x : ℝ) (hx : 0 < x) (k M : ℕ) (hk : 3 ≤ k) (R : ℕ → Prop) [DecidablePred R] :
    (((Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ R p)).card : ℝ) ≤
      2 * x ^ (1 / 3 : ℝ) := by sorry

-- Helper: log bound for Nat.log 2
theorem wuS1_log_le (x : ℝ) (hx : 2 ≤ x) :
    ((Nat.log 2 ⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 4 * Real.log x := by sorry

-- Helper: per-k bound for higher leaf
theorem wuS1_perk (x θ ε Lr : ℝ) (hx : 1 ≤ x) (hLr : 0 < Lr) (hεL : x ^ ε * Lr ≤ x)
    (q : ℕ) (hq : 1 ≤ q) (k M : ℕ) (hk : 3 ≤ k) :
    ∑ p ∈ (Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ x / (2 * Lr) < (p : ℝ) ^ k),
        (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤
      x ^ θ / q * (2 * x ^ (-(ε / 4)) * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
        2 * x ^ (1 / 3 : ℝ) := by sorry

-- Helper: Proved here, formerly a LEAF: the sum over q at most Q of the bound of `leaf_wu_pp_higher_count`,
-- Wu 1993 page 111. For each k at least 3 the sum of 1 / p^k over p^k above P = x / (2 L),
-- at least x^epsilon / 2, is O(P^(-2/3)), and the number of pairs p, k is O(x^(1/3) log x);
-- with at most log_2 (2 x) values of k the total is O(x^(theta - min(2 epsilon / 3, 1/6)) log^3 x).
-- Every B. Class EASY to MEDIUM.
theorem leaf_wu_pp_higher_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ k ∈ Icc 3 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤ K * x ^ θ / log x ^ A := by sorry

-- The exact statement of `leaf_split118_wu_pp_higher` from the count and the q sum.
theorem wuPP_higher_of_parts : type_of% leaf_split118_wu_pp_higher := by sorry

-- ============================================================================
-- Main theorem proofs (replacing sorries)
-- ============================================================================

/-- LEAF: the prime squares in the prime power part of display 1.5 against display 1.7, Wu 1993
page 111, for l at most x^(1/3). For p^2 = c mod q there are at most 2^(omega(q) + 2) residue
classes of p, so the count per q and l is at most that times (Delta_l / q + 1), Delta_l the length
of the p interval, at most h / (2 sqrt (l z)); summed, O(x^(theta - 1/6) log^3 x). Every B. Class MEDIUM. -/
theorem leaf_split118_wu_pp_square_small_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by sorry

/-- LEAF: the prime squares in the same passage for l above x^(1/3). Count by p, which is at
least sqrt (x / (2 L)) = x^(epsilon / 2) up to constants and at most sqrt (2 x / x^(1/3)): for each
p and q at most h / (p^2 q) + 1 values of l in the class l = a p^(-2) mod q. Summed over p and q,
O(x^(theta - min(epsilon / 2, 1/6)) log^2 x). Every B. Class MEDIUM. -/
theorem leaf_split118_wu_pp_square_large_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by sorry

/-- LEAF: the prime powers p^k with k at least 3 in the same passage, for every l. There are
O(x^(1/3) log x) pairs (p, k) with p^k at most 2 x, the count per pair and q is at most
h / (p^k q) + 1, and p^k at least z / L is at least x^epsilon / 2, so the sum over q at most
x^(theta - 1/2) and the tail over p is O(x^(theta - 1/6) log x) plus a power saving.
Every B. Class MEDIUM. -/
theorem leaf_split118_wu_pp_higher :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by sorry

/-- The exact statement of `leaf_split118_wu_prime_power_negligible` from the three LEAFs of
this file. -/
theorem wuPP_negligible_of_split : type_of% leaf_split118_wu_prime_power_negligible := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_pp_square_small_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_split118_wu_pp_square_large_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K3, hK3, x3, H3⟩ := leaf_split118_wu_pp_higher θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2 + K3, by positivity, max x1 (max x2 x3), fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x (((le_max_left _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  have e3 := H3 x (((le_max_right _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  calc _ ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        ((|∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| +
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|) +
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        set T := (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hT
        have hsplit : ∑ l ∈ T, g l * wuPPDiff (z q) (h q) q (a q) l =
            (∑ l ∈ T.filter (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l +
              ∑ l ∈ T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l) +
            ∑ l ∈ T, g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l := by
          rw [Finset.sum_filter_add_sum_filter_not T (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))
            (fun l => g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [wuPPDiff_eq_split]; ring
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

#print axioms wuPPDiff_eq_split
#print axioms wuPP_negligible_of_split

end LeanLab.Cai2002
