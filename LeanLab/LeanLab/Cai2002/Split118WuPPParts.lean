/-
Third level split of the three MEDIUM LEAFs of Split118WuPP.lean, the prime powers p^k with
k at least 2 in the passage from J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, display 1.5
to display 1.7, page 111. ROUTE BURST burst-20261210, session S1, unit S1-01, part p1 of
claude/Cai2002-S1-b1210, stacked on claude/Cai2002-S4-01-p5.

Each MEDIUM LEAF of Split118WuPP.lean is a sum over q at most Q of a sum over l. It is cut
along the two halves of its own proof sketch: a counting bound for each q, uniform in a, h, z
and g, and the sum over q of that bound. The counting half is combinatorics of residue classes
in intervals; the second half is real analysis of explicit sums and holds no arithmetic weight.

* LEAF `leaf_wu_pp_square_small_l_count`, MEDIUM: for l at most x^(1/3), at most
  2 tau(q) (2 Delta / q + 1) primes p with l p^2 in the window and in the class, Delta the
  length of the p interval, at most x^(theta - 1/2).
* LEAF `leaf_wu_pp_square_small_l_qsum`, EASY to MEDIUM: the sum over q of that bound.
* LEAF `leaf_wu_pp_square_large_l_count`, MEDIUM: for l above x^(1/3), the l count per p and q,
  at most x^theta / (p^2 q) + 1, p between sqrt(x / 2 L) and 2 x^(1/3).
* LEAF `leaf_wu_pp_square_large_l_qsum`, EASY to MEDIUM: the sum over q and p of that bound.
* LEAF `leaf_wu_pp_higher_count`, MEDIUM: for n = p^k with k at least 3, the l count per pair
  p, k and q, at most x^theta / (p^k q) + 1.
* LEAF `leaf_wu_pp_higher_qsum`, EASY to MEDIUM: the sum over q, k and p of that bound.
* PROVED `wuPP_square_small_l_of_parts`, `wuPP_square_large_l_of_parts`,
  `wuPP_higher_of_parts`: the exact statements of the three LEAFs of Split118WuPP.lean.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPP

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 111, display 1.5 against display 1.7, prime squares with l at most
x^(1/3), the count for one q. Each l contributes the sum of log p over primes p with
z < l p^2 at most z + h and l p^2 = a mod q. Fixing one such p0, every other p has
d = gcd(p - p0, q) with p = p0 mod d and p = -p0 mod q/d, one class modulo lcm(d, q/d) which is
at least q/2 since gcd(d, q/d) divides 2 p0; so at most tau(q) (2 Delta / q + 1) primes, Delta at
most h / (2 sqrt z) at most x^(theta - 1/2), each log p at most log (2 x). At most x^(1/3) values
of l. Class MEDIUM. -/
theorem leaf_wu_pp_square_small_l_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 z h q a l| ≤
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) := by
  sorry

/-- LEAF: the sum over q at most Q = x^(theta - 1/2) / log x ^ B of the bound of
`leaf_wu_pp_square_small_l_count`, Wu 1993 page 111. With the sum of tau(q) / q at most
(1 + log Q)^2 and the sum of tau(q) at most Q (1 + log Q), the total is
O(x^(theta - 1/6) log^3 x), below K x^theta / log x ^ A. Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_square_small_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) ≤ K * x ^ θ / log x ^ A := by
  sorry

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
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) := by
  sorry

/-- LEAF: the sum over q at most Q of the bound of `leaf_wu_pp_square_large_l_count`, Wu 1993
page 111. Since p^2 is above x / (2 L), at least x^epsilon / 2 for theta at most 1, the sum of
1 / p^2 is O(x^(-epsilon/2)); the count of p is at most 2 x^(1/3) and Q x^(1/3) is
x^(theta - 1/6) / log x ^ B. Total O(x^(theta - min(epsilon / 2, 1/6)) log^2 x).
Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_square_large_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ p ∈ (Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).filter
              (fun (p : ℕ) => x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ 2),
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) ≤ K * x ^ θ / log x ^ A := by
  sorry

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
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) := by
  sorry

/-- LEAF: the sum over q at most Q of the bound of `leaf_wu_pp_higher_count`, Wu 1993 page 111.
For each k at least 3 the sum of 1 / p^k over p^k above P = x / (2 L), at least x^epsilon / 2,
is O(P^(-2/3)), and the number of pairs p, k is O(x^(1/3) log x); with at most log_2 (2 x) values
of k the total is O(x^(theta - min(2 epsilon / 3, 1/6)) log^3 x). Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_higher_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ k ∈ Icc 3 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- The exact statement of `leaf_split118_wu_pp_square_small_l` from the count and the q sum. -/
theorem wuPP_square_small_l_of_parts : type_of% leaf_split118_wu_pp_square_small_l := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_square_small_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_square_small_l_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

/-- The exact statement of `leaf_split118_wu_pp_square_large_l` from the count and the q sum. -/
theorem wuPP_square_large_l_of_parts : type_of% leaf_split118_wu_pp_square_large_l := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_square_large_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_square_large_l_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

/-- The exact statement of `leaf_split118_wu_pp_higher` from the count and the q sum. -/
theorem wuPP_higher_of_parts : type_of% leaf_split118_wu_pp_higher := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_higher_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_higher_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

#print axioms wuPP_square_small_l_of_parts
#print axioms wuPP_square_large_l_of_parts
#print axioms wuPP_higher_of_parts

end LeanLab.Cai2002
