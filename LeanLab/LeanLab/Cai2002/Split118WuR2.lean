/-
Split of the HARD LEAF `leaf_split118_wu_R2_nonprincipal`, Split118WuChar.lean: the non
principal part R2 of J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 117 to 119.
ROUTE BURST burst-20261210, session S1, KEEP GOING on target Cai2002, part p7 of
claude/Cai2002-S1-b1210.

Wu passes to primitive characters chi mod f, f | q, f > 1, with
E_m(z, h, chi) = sum over l at most L, (l, m) = 1, of g(l) chi(l) times the sum over
z < l n at most z + h, (n, m) = 1, of Lambda(n) chi(n), page 117, and splits the f range at
F = log x ^ r, display 3.4. The top display of page 118 puts the max over m outside the sum over
f and chi, though each q enters with m = q; see the QUESTION in
notes/burst-20261210/Cai2002-S1-b1210-p6.md. The split here states the reduction honestly,
with a choice of m, h and z for each pair f, chi:

* LEAF `leaf_wu_R2_primitive_reduction`, class MEDIUM: page 117, R2 at most K log x times the
  sum over 1 < f at most Q of 1/phi(f) times the sum over primitive chi mod f of |E_m(z, h, chi)|
  for some m at most Q, h at most y, z in (x/2, x] chosen for each chi.
* LEAF `leaf_wu_R2_small_conductor`, class HARD, a CITED wall, Wu Lemma 2.5: relations 3.5 and
  3.6, f at most log x ^ r, for every choice of m, h, z; the bound does not depend on m.
* LEAF `leaf_wu_R2_large_conductor`, class HARD: relations 3.7 to 3.17, f above log x ^ r, for
  every choice. Wu proves this for m fixed only; with m depending on chi it needs a repair, the
  QUESTION above.
* PROVED `wuR2_of_split`: the exact statement of `leaf_split118_wu_R2_nonprincipal`.

Definition added, for the reviewer: `wuEm`, Wu page 117. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- E_m(z, h, chi) of Wu 1993 page 117: the sum over l at most L with (l, m) = 1 of
g(l) chi(l) times the sum of Lambda(n) chi(n) over z < l n at most z + h with (n, m) = 1. -/
def wuEm (g : ℕ → ℝ) (L m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ) : ℂ :=
  ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)

open Classical in
/-- LEAF: Wu 1993 page 117, the reduction of R2 to primitive characters. A non principal chi mod
q is induced by a primitive chi* mod f, f | q, f > 1; chi(n) = chi*(n) for (n, q) = 1 and
chi(n) = 0 otherwise, so the inner sum of `wuR2Inner` is E_q(z, h, chi*), and |chi(a)| = 1.
Swapping the sums over q and f, the sum of 1/phi(q) over q at most Q with f | q is at most
(1/phi(f)) times the sum of 1/phi(r) over r at most Q, O(log x / phi(f)). For each f, chi* take
m, h, z from the q with f | q giving the largest |E_q|. This is the honest form of the top
display of page 118, with the choice of m inside the sum. Class MEDIUM. -/
theorem leaf_wu_R2_primitive_reduction :
    ∀ θ ε B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∃ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
          (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
            0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) ∧
          ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
              wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q) ≤
            K * log x * ∑ f ∈ Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ := by
  sorry

open Classical in
/-- LEAF: Wu 1993 page 118, relations 3.5 and 3.6, small conductors f at most F = log x ^ r:
(3.5) removes (n, m) = 1 at cost O(log^2 x), then Lemma 2.5, the prime number theorem for
primitive characters of small conductor in the short intervals (z/l, (z + h)/l], valid since
l at most x^((5 theta - 3)/2 - epsilon) gives y/l at least (x/l)^((3 + epsilon)/5); Cauchy
Schwarz on g. The bound does not depend on m, so it holds for every choice of m, h, z for each
chi. Every r and B. Class HARD, a CITED wall: Wu Lemma 2.5. -/
theorem leaf_wu_R2_small_conductor :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 pages 119 to 128, relations 3.7 to 3.17, large conductors f above
F = log x ^ r, r = 3A + lambda + 34 as on page 118, with B as on page 117: dyadic ranges
(Q', 2Q'] with the bound 3.8, by Perelli, Pintz and Salerno when L at most x^(1/2 + epsilon) and
by Ricci otherwise, through the hybrid large sieve and Heath-Brown's identity. Here m, h, z may
depend on chi; Wu proves 3.8 for each fixed m only, with coefficients g(l) 1_{(l, m) = 1},
so this LEAF needs a repair of that step, the QUESTION of part p6. Class HARD. -/
theorem leaf_wu_R2_large_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => log x ^ r < (f : ℝ)),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

/-- The exact statement of `leaf_split118_wu_R2_nonprincipal` from the three LEAFs: split the
f sum at log x ^ r, display 3.4, and log x / log x ^ (A + 1) = 1 / log x ^ A. -/
theorem wuR2_of_split : type_of% leaf_split118_wu_R2_nonprincipal := by
  classical
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, r, hr, K2, hK2, x2, H2⟩ := leaf_wu_R2_large_conductor θ ε A hε hθ hθ1 hA
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_conductor θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K0, hK0, x0, H0⟩ := leaf_wu_R2_primitive_reduction θ ε B hε hθ hθ1 hB
  refine ⟨B, hB, K0 * (K1 + K2), by positivity, max (max x0 x1) (max x2 3),
    fun x hx g hg a h z ha hh hz => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨M, H, Z, hMHZ, e0⟩ :=
    H0 x ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) g hg a h z ha hh hz
  have e1 := H1 x ((le_max_right _ _).trans ((le_max_left _ _).trans hx)) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) g hg M H Z hMHZ
  have hlog : 0 < log x := Real.log_pos (by linarith)
  set S := ∑ f ∈ Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (f.totient : ℝ) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ with hS
  have hsplit : S ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := by
    rw [hS, ← Finset.sum_filter_add_sum_filter_not _ (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r)]
    have hfil : (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
        (fun (f : ℕ) => ¬ (f : ℝ) ≤ log x ^ r) =
        (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => log x ^ r < (f : ℝ)) :=
      Finset.filter_congr (fun f _ => not_le)
    rw [hfil]
    exact add_le_add e1 e2
  have hpow : log x ^ (A + 1) = log x ^ A * log x := by
    rw [Real.rpow_add hlog, Real.rpow_one]
  have hA0 : 0 < log x ^ A := Real.rpow_pos_of_pos hlog A
  calc _ ≤ K0 * log x * S := e0
    _ ≤ K0 * log x * (K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1)) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = K0 * (K1 + K2) * x ^ θ / log x ^ A := by
        rw [hpow]; field_simp

#print axioms wuR2_of_split

end LeanLab.Cai2002
