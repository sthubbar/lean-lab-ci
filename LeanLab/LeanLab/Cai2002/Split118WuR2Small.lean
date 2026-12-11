/-
Split of the HARD LEAF `leaf_wu_R2_small_conductor`, Split118WuR2.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, page 118, relations 3.5 and 3.6. ROUTE BURST burst-20261210,
session S1, KEEP GOING on target Cai2002, part p11 of claude/Cai2002-S1-b1210.

* LEAF `leaf_wu_R2_coprime_removal`, class EASY to MEDIUM: relation 3.5, dropping (n, m) = 1
  from E_m changes it by at most L times 2 log^2 (2 x).
* LEAF `leaf_wu_R2_small_unrestricted`, class HARD, a CITED wall, Wu Lemma 2.5: the small
  conductor sum with the unrestricted inner sum, relation 3.6.
* LEAF `leaf_wu_R2_small_removal_budget`, class EASY: the total cost of 3.5 over f at most
  log x ^ r and primitive chi, at most K y / log x ^ (A + 1).
* PROVED `wu_R2_small_conductor_of_parts`: the exact statement of `leaf_wu_R2_small_conductor`.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 118, relation 3.5. The n with (n, m) > 1 and Lambda(n) nonzero are the
powers p^k of the primes p | m; with z < l n at most z + h at most 2 x there are at most
log (2 x) / log p of them for each p, each of weight log p, so at most omega(m) log (2 x), at
most 2 log^2 (2 x) for m at most x; each l has |g(l) chi(l)| at most 1. For large x, since m is at
most Q at most x. Class EASY to MEDIUM. -/
theorem leaf_wu_R2_coprime_removal :
    ∀ θ B : ℝ, 3 / 5 ≤ θ → θ ≤ 1 → 0 < B → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → ∀ (L m f : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
        1 ≤ m → (m : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B → 0 ≤ h → h ≤ x ^ θ →
        x / 2 < z → z ≤ x →
        ‖wuEm g L m χ z h -
          ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          (L : ℝ) * (2 * log (2 * x) ^ 2) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 page 118, relation 3.6 by Lemma 2.5: for primitive chi of conductor f at most
log x ^ r the sums over n of Lambda(n) chi(n) in (z/l, (z + h)/l] are O((h/l) exp(-c sqrt(log)))
plus a power saving, since l at most x^((5 theta - 3)/2 - epsilon) gives y/l at least
(x/l)^((3 + epsilon)/5); Cauchy Schwarz on g. For every choice of m, h, z. Every r and B.
Class HARD, a CITED wall: Wu Lemma 2.5, with Siegel's theorem behind it. -/
theorem leaf_wu_R2_small_unrestricted :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- LEAF: the cost of relation 3.5 summed, Wu 1993 page 118: at most log x ^ r conductors, at
most phi(f) primitive characters mod f, each costing L 2 log^2 (2 x), L at most
x^((5 theta - 3)/2 - epsilon), a power below x^theta for theta at most 1. Class EASY. -/
theorem leaf_wu_R2_small_removal_budget :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) * (2 * log (2 * x) ^ 2) ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- The exact statement of `leaf_wu_R2_small_conductor` from the three LEAFs of this file. -/
theorem wu_R2_small_conductor_of_parts : type_of% leaf_wu_R2_small_conductor := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_unrestricted θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_wu_R2_small_removal_budget θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨x3, H3⟩ := leaf_wu_R2_coprime_removal θ B (by linarith) hθ1 hB
  refine ⟨K1 + K2, by positivity, max x1 (max x2 x3), fun x hx g hg M H Z hMHZ => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hx3 : x3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  set Lr := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLr
  set c : ℝ := (Lr : ℝ) * (2 * log (2 * x) ^ 2) with hc
  have hpt : ∀ f (χ : DirichletCharacter ℂ f),
      ‖wuEm g Lr (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + c := by
    intro f χ
    obtain ⟨hm1, hmQ, hh0, hh, hz1, hz2⟩ := hMHZ f χ
    have := H3 x hx3 g hg Lr (M f χ) f χ (Z f χ) (H f χ) hm1 hmQ hh0 hh hz1 hz2
    have t := norm_sub_norm_le (wuEm g Lr (M f χ) χ (Z f χ) (H f χ))
      (∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    linarith
  calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
        (1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
         1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hpt f χ)) (by positivity)
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ (A + 1) := by ring

#print axioms wu_R2_small_conductor_of_parts

end LeanLab.Cai2002
