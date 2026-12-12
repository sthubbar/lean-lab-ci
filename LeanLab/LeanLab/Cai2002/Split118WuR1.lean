/-
Third level split of the MEDIUM LEAF `leaf_split118_wu_R1_principal`, Split118WuChar.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the bound
R1(Q, x, y) << y L^(-A) of the principal character part. ROUTE BURST burst-20261209,
session S4, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S4-01.

Wu derives 3.3 from "le theoreme des nombres premiers": E(z, h, l; chi_0) << (h/l) L^(-A') + L^2.
That bound needs an interval of length h/l, so it is available only for h not too small. The
review of the S4 split found that the statement is true by splitting on h at y / log^(A+3) x,
not on l, and the split is made here, one LEAF for each range of h at each modulus q:

* LEAF `leaf_split118_wu_R1_small_h`, class MEDIUM: the moduli q with h q below y / log^(A+3) x.
  Elementary: the interval contains at most h/l + 1 integers, Lambda is at most log (2 x), so
  |E0| is at most log (2 x) (h/l + 1) + h/l, and the sums over l and over q with weight 1/phi(q)
  give y log^(3 - (A+3)) x plus L log^3 x.
* LEAF `leaf_split118_wu_R1_large_h`, class HARD, cited: the moduli q with h q at least
  y / log^(A+3) x. For every l at most L the interval of length h/l is at least (z/l)^(7/12 + epsilon),
  so Huxley's short interval prime number theorem with a logarithmic power saving applies, the
  input already cited in Cai 2002 display 4.13, and the coprimality to q removes at most
  3 omega(q) log (2 x) per l.
* PROVED `wuR1_of_small_large`: the exact statement of `leaf_split118_wu_R1_principal` from the
  two LEAFs, by splitting the sum over q according to the size of h q.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 display 3.3, page 117, the moduli q at which h q is below y / log^(A+3) x,
y = x^theta. The interval z < l n <= z + h contains at most h/l + 1 integers n, each with
Lambda(n) at most log (2 x), so |E(z, h, l; chi_0)| is at most log (2 x) (h/l + 1) + h/l; sum
over l at most L = x^((5 theta - 3)/2 - epsilon), with weight 1/phi(q) and the sum of 1/phi(q)
at most a constant times log x over q at most x^(theta - 1/2). Class MEDIUM. -/
theorem leaf_split118_wu_R1_small_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- LEAF: Wu 1993 display 3.3, page 117, the moduli q at which h q is at least
y / log^(A+3) x, y = x^theta. Then h/l is at least (z/l)^(7/12 + eps') for every l at most L and
a fixed eps' below epsilon / 10: the exponent gap is (1 - theta)/24 + 5 epsilon / 12 at the worst
l = L, the epsilon in L supplying the margin at theta = 1. Huxley's short interval prime number
theorem with a logarithmic power saving, as cited for Cai 2002 display 4.13, gives
E(z, h, l; chi_0) << (h/l) log^(-A-2) x, plus the loss of at most omega(q) log (2 x) per l from
removing the n not coprime to q. Class HARD, a cited input. -/
theorem leaf_split118_wu_R1_large_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => x ^ θ / log x ^ (A + 3) ≤ h q), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- The exact statement of `leaf_split118_wu_R1_principal` from the two LEAFs of this file: the
sum over q splits according to whether h q is below y / log^(A+3) x. -/
theorem wuR1_of_small_large : type_of% leaf_split118_wu_R1_principal := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_R1_small_h θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_split118_wu_R1_large_h θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2, by positivity, max x1 x2, fun x hx g hg h z hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg h z hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg h z hh hz
  rw [← Finset.sum_filter_add_sum_filter_not
    (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊) (fun q => h q < x ^ θ / log x ^ (A + 3))]
  have hfil : (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => ¬ h q < x ^ θ / log x ^ (A + 3)) =
      (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => x ^ θ / log x ^ (A + 3) ≤ h q) :=
    Finset.filter_congr (fun q _ => not_lt)
  rw [hfil]
  calc _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

#print axioms wuR1_of_small_large

end LeanLab.Cai2002
