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
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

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
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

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
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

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
