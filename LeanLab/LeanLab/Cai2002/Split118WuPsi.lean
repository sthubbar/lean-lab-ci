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
  sorry

/-- LEAF: partial summation in the passage from display 1.5 to display 1.7, Wu 1993 page 111.
H1 equals H_theta(z, h) / log((z + h)/l) plus the integral over h' in [0, h] of H_theta(z, h')
dh' / ((z + h') log^2((z + h')/l)); the main terms match exactly and H_theta(z, 0) = 0 handles
the choice of h' at each q. The weights depend on q through z and h', so the theta bound is
applied after writing log((z + h')/l) = log(x/l) + c, |c| at most log 2, and expanding in
powers of c / log(x/l) to a depth depending on A. Same B. Class MEDIUM. -/
theorem leaf_split118_wu_theta_imp_thm2_bdd :
    WuSumBound wuThetaH → WuSumBound wuH1 := by
  sorry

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

#print axioms wuThm1Theta_of_psi_pp
#print axioms wuThm2Bdd_of_split
#print axioms leaf_split118_wu_theorem2_bdd_of_split

end LeanLab.Cai2002
