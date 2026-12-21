/-
Split of the leaf `leaf_wu_R2_large_dyadic_pps` of Split118WuR2Large.lean, the dyadic
conductor block of the large-conductor case whose l sum has length at most
x^(1/2 + eps).

Three steps along the printed route of the block estimate:

* the coprimality condition on the inner von Mangoldt index is removed at an additive
  cost bounded by K Q' x^theta / log x^(A + 5) over the whole conductor block;
* one binary logarithm block of the unrestricted inner sum carries the estimate with one
  extra logarithm in the denominator, separately for prime and for higher prime power
  inner indices;
* the assembly partitions the l sum into binary logarithm blocks, splits each block into
  the prime and the prime power part by the triangle inequality, and budgets the one
  extra logarithm against the number of blocks, which is at most three times log x.

No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.Split118WuR2Large

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitPPS_wuEm_congr {g g' : ℕ → ℝ} {L : ℕ} (hgg : ∀ l ∈ Icc 1 L, g l = g' l)
    (m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

private lemma splitPPS_norm_cut {S : Finset ℕ} {u p q : ℕ → ℂ}
    (h : ∀ l ∈ S, u l = p l + q l) :
    ‖∑ l ∈ S, u l‖ ≤ ‖∑ l ∈ S, p l‖ + ‖∑ l ∈ S, q l‖ := by
  have hsum : ∑ l ∈ S, u l = ∑ l ∈ S, p l + ∑ l ∈ S, q l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => h l hl)
  rw [hsum]
  exact norm_add_le _ _

open Classical in
private lemma splitPPS_norm_blocks (LL J : ℕ) (m : ℕ)
    (hJ : ∀ l : ℕ, l ≤ LL → Nat.log 2 l < J) (c : ℕ → ℂ) :
    ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), c l‖ ≤
      ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = j), c l‖ := by
  have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), Nat.log 2 l ∈ range J := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    exact hJ l hl.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.filter_filter]

open Classical in
private lemma splitPPS_inner_cut {f : ℕ} (χ : DirichletCharacter ℂ f) (z hh : ℝ) (l : ℕ) :
    ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
      ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
          (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
  classical
  have hsplit : ∀ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) +
        (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
    intro n hn
    by_cases hp : n.Prime
    · rw [if_pos hp, if_neg (not_not.mpr hp), add_zero]
    · rw [if_neg hp, if_pos hp, zero_add]
  calc ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
      = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) + (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) :=
        Finset.sum_congr rfl (fun n hn => (hsplit n hn).symm)
    _ = (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) +
        (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) := Finset.sum_add_distrib
    _ = ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
    _ = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [Finset.filter_filter, Finset.filter_filter]

open Classical in
/-- LEAF: removal of the coprimality condition on the inner von Mangoldt index. For the
dyadic conductor block, the sum of the restricted exponential sums over primitive
characters is at most the same sum with the inner restriction dropped, plus a constant
times Q' x^theta / log x^(A + 5) collecting the non-coprime inner indices over the whole
block. The l sum may be assumed supported below x^(1/2 + eps), which holds here because
the block length x^((5 theta - 3)/2 - eps) is at most x^(1/2 + eps). -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- LEAF: the prime part of one binary logarithm block. For a fixed binary logarithm j of
the l index, with 2^j at most the block length, the conductor block sum over primitive
characters of that l block, with the inner weight supported at primes only, carries the
estimate with one extra logarithm in the denominator. This is the main character sum
step of the block: the l indices form a dyadic range and the estimate is the hybrid
large sieve step of the block argument. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
private lemma ppsPart_sum_prime_square_cut (R : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (w : ℕ → ℂ) :
    ∑ n ∈ R.filter (fun n => P n ∧ ¬ n.Prime), w n =
      (∑ n ∈ R.filter (fun n => P n ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n) +
      ∑ n ∈ R.filter (fun n => P n ∧ ¬ n.Prime ∧
        ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n := by
  let s := R.filter (fun n => P n ∧ ¬ n.Prime)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2) w
  have hsq : s.filter (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      R.filter (fun n => P n ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) := by
    ext n
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnR, hP, hnp⟩, hsq⟩
      exact ⟨hnR, hP, hsq⟩
    · rintro ⟨hnR, hP, p, hp, hn⟩
      refine ⟨⟨hnR, hP, ?_⟩, ⟨p, hp, hn⟩⟩
      rw [hn]
      exact Nat.Prime.not_prime_pow (by norm_num)
  have hhi : s.filter (fun n : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      R.filter (fun n => P n ∧ ¬ n.Prime ∧
        ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) := by
    ext n
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnR, hP, hnp⟩, hnsq⟩
      exact ⟨hnR, hP, hnp, hnsq⟩
    · rintro ⟨hnR, hP, hnp, hnsq⟩
      exact ⟨⟨hnR, hP, hnp⟩, hnsq⟩
  change ∑ n ∈ s, w n = _
  rw [← hsq, ← hhi]
  exact hsplit.symm

open Classical in
private theorem splitPPS3_prime_square_cut
    (θ ε : ℝ) (x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (Q' : ℝ) (j : ℕ) :
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
  classical
  calc
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ¬ n.Prime)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      apply Finset.sum_le_sum
      intro f hf
      apply Finset.sum_le_sum
      intro χ hχ
      have hdecomp :
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ¬ n.Prime)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
          ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        rw [← mul_add]
        congr 1
        exact ppsPart_sum_prime_square_cut _ _ _
      rw [hdecomp]
      exact norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]

open Classical in
private lemma ppsPart_prime_square_sum_reindex (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (w : ℕ → ℂ) :
    ∑ n ∈ (range (N + 1)).filter (fun n => P n ∧
        ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n =
      ∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ p ^ 2 < N + 1 ∧ P (p ^ 2)),
        w (p ^ 2) := by
  have h : (range (N + 1)).filter (fun n => P n ∧
        ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      ((range (N + 1)).filter (fun p => p.Prime ∧ p ^ 2 < N + 1 ∧ P (p ^ 2))).image
        (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hnN, hP, p, hp, rfl⟩
      have hpN : p < N + 1 := by
        have hle : p ≤ p ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_of_pos_left p hp.pos
        omega
      exact ⟨p, ⟨hpN, hp, hnN, hP⟩, rfl⟩
    · rintro ⟨p, ⟨hpN, hp, hpsq, hP⟩, rfl⟩
      exact ⟨hpsq, hP, p, hp, rfl⟩
  rw [h, Finset.sum_image (f := w) (g := fun p => p ^ 2)
    (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) hxy)]

private lemma ppsPart_vonMangoldt_prime_square {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.vonMangoldt (p ^ 2) : ℂ) = (Real.log p : ℂ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2 : ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

private lemma ppsPart_char_mul_nat {f : ℕ} (χ : DirichletCharacter ℂ f) (a b : ℕ) : χ (a : ZMod f) * χ (b : ZMod f) = χ ((a * b : ℕ) : ZMod f) := by
      rw [← map_mul]
      push_cast
      rfl
private lemma ppsPart_sum_moebius_divisors (g : ℕ) (hg : 1 ≤ g) : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ)) = if g = 1 then 1 else 0 := by
      have h := ArithmeticFunction.coe_mul_zeta_apply (R := ℤ)
        (f := ArithmeticFunction.moebius) (x := g)
      rw [ArithmeticFunction.moebius_mul_coe_zeta] at h; rw [← h, ArithmeticFunction.one_apply]
private lemma ppsPart_coprime_indicator (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) : (if Nat.Coprime l m then (1 : ℂ) else 0) = ∑ d ∈ m.divisors, if d ∣ l then (ArithmeticFunction.moebius d : ℂ) else 0 := by
        set g := Nat.gcd l m with hgdef
        have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left m (by omega)
        have hm0 : m ≠ 0 := by omega
        have hg0 : g ≠ 0 := by omega
        have h1 : (∑ d ∈ m.divisors, if d ∣ l then (ArithmeticFunction.moebius d : ℂ) else 0) = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) := by
              rw [← Finset.sum_filter]
              congr 1
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors, hm0, hg0, and_true, hgdef, Nat.dvd_gcd_iff]; tauto
        rw [h1]; have h2 := ppsPart_sum_moebius_divisors g hg; have h3 : ((∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) := by push_cast; rfl
        rw [← h3, h2]; by_cases hcop : Nat.Coprime l m
        · have hg1 : g = 1 := by rw [hgdef]; exact Nat.coprime_iff_gcd_eq_one.mp hcop
          simp [hg1, hcop]
        · have hg1 : g ≠ 1 := by
            intro h; exact hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
          simp [hg1, hcop]
private lemma ppsPart_vonMangoldt_abs_le_log {n : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hn : (n : ℝ) ≤ X) : |ArithmeticFunction.vonMangoldt n| ≤ Real.log X := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
      by_cases hn0 : n = 0
      · subst n
        simp [Real.log_nonneg hX]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        exact Real.log_le_log hnpos hn
private lemma ppsPart_linear_le_geometric (a : ℝ) (ha : 1 < a) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ C * a ^ k := by
      let C : ℝ := max 1 ((a - 1)⁻¹)
      have hC : 1 ≤ C := le_max_left _ _; have hCd : 1 ≤ C * (a - 1) := by
        have hh := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((a - 1)⁻¹))
          (show 0 ≤ a - 1 by linarith)
        rw [inv_mul_cancel₀ (show a - 1 ≠ 0 by linarith)] at hh
        exact hh
      refine ⟨C, hC, fun k => ?_⟩
      have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ a by linarith) k
      have hk := mul_le_mul_of_nonneg_left hCd (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      calc
        (k : ℝ) + 1 ≤ C + (k : ℝ) * (C * (a - 1)) := by linarith
        _ = C * (1 + (k : ℝ) * (a - 1)) := by ring
        _ ≤ C * a ^ k := mul_le_mul_of_nonneg_left hb (by linarith)
private lemma ppsPart_divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K * (n : ℝ) ^ ε := by
      classical
      obtain ⟨C, hC, hCk⟩ := ppsPart_linear_le_geometric ((2 : ℝ) ^ ε)
        (Real.one_lt_rpow (by norm_num) hε)
      obtain ⟨P, hP⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
      refine ⟨C ^ (P + 1), by positivity, fun n hn => ?_⟩
      let S := n.primeFactors
      let B := S.filter (fun p => p ≤ P)
      have hpoint : ∀ p ∈ S, (n.factorization p : ℝ) + 1 ≤ (if p ≤ P then C else 1) * (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
            intro p hp; have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp; have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
            rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]; by_cases hsmall : p ≤ P
            · rw [ite_eq_left hsmall]
              have h2p := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp2 hε.le
              exact (hCk (n.factorization p)).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2p _) (by linarith))
            · rw [ite_eq_right hsmall, one_mul]
              have ht : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
                have hbase : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := hP.trans (by exact_mod_cast (by omega : P ≤ p))
                have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / ε)) hbase hε.le
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at hh
                exact hh
              have hb : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
                simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
                  one_add_mul_sub_le_pow (a := (2 : ℝ)) (by norm_num) (n.factorization p)
              exact hb.trans (pow_le_pow_left₀ (by norm_num) ht _)
      have htau : (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p : ℝ) + 1) := by
        rw [Nat.card_divisors hn, Nat.cast_prod]; simp only [Nat.cast_add, Nat.cast_one]; rfl
      have hprod := Finset.prod_le_prod₀
        (fun p (_hp : p ∈ S) => show 0 ≤ (n.factorization p : ℝ) + 1 by positivity) hpoint
      rw [Finset.prod_mul_distrib] at hprod; have hB : (∏ p ∈ S, if p ≤ P then C else 1) = C ^ B.card := by
        rw [← Finset.prod_filter]; simp [B]
      have hBc : B.card ≤ P + 1 := by
        calc
          B.card ≤ (Finset.range (P + 1)).card := by
            apply Finset.card_le_card
            intro p hp; have hh := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
          _ = P + 1 := Finset.card_range _
      have hCP : C ^ B.card ≤ C ^ (P + 1) := pow_le_pow_right₀ hC hBc; have hrec : (∏ p ∈ S, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
      have hpow : (∏ p ∈ S, (p : ℝ) ^ (ε * (n.factorization p : ℝ))) = (n : ℝ) ^ ε := by
        have hterm : ∀ p : ℕ, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) = ((p : ℝ) ^ n.factorization p) ^ ε := by
              intro p; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
              congr 1
              ring
        simp_rw [hterm]
        rw [Real.finsetProd_rpow S (fun p => (p : ℝ) ^ n.factorization p) (fun _ _ => by positivity) ε, hrec]
      rw [← htau, hB, hpow] at hprod; exact hprod.trans (mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg (Nat.cast_nonneg n) ε))
private lemma ppsPart_divisors_card_le_of_le {δ : ℝ} (hδ : 0 < δ) : ∃ X0 : ℝ, 0 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (m.divisors.card : ℝ) ≤ x ^ δ := by
        obtain ⟨K, hK, hKle⟩ := ppsPart_divisors_card_le_rpow (δ / 2) (by positivity)
        refine ⟨max 1 (max 1 K ^ (2 / δ)), by positivity, fun x hx m hm1 hmx => ?_⟩
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx; have hxK : max 1 K ^ (2 / δ) ≤ x := le_trans (le_max_right _ _) hx; have hKpow : K ≤ x ^ (δ / 2) := by
          rcases le_or_gt K 1 with hK1 | hK1
          · exact hK1.trans (Real.one_le_rpow hx1 (by positivity))
          · have hmax : max 1 K = K := max_eq_right hK1.le
            rw [hmax] at hxK; have h := Real.rpow_le_rpow (by positivity) hxK (by positivity : (0 : ℝ) ≤ δ / 2)
            rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ K), show (2 / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one] at h
        have hm0 : m ≠ 0 := by omega
        have h1 := hKle m hm0; have h2 : (m : ℝ) ^ (δ / 2) ≤ x ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hmx (by positivity)
        have h3 : K * (m : ℝ) ^ (δ / 2) ≤ x ^ δ := by
          calc K * (m : ℝ) ^ (δ / 2) ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
                mul_le_mul hKpow h2 (by positivity) (by positivity)
            _ = (x ^ (δ / 2)) ^ (2 : ℕ) := by ring
            _ = x ^ δ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ x by linarith)]
                congr 1
                ring
        exact h1.trans h3
private lemma ppsPart_sum_prod_swap
    (A B C : Finset ℕ) (u : ℕ → ℕ → ℂ) (w : ℕ → ℂ) : (∑ m ∈ C, (∑ l ∈ A, ∑ n ∈ B, if m = l * n then u l n else 0) * w m) = ∑ l ∈ A, ∑ n ∈ B, if l * n ∈ C then u l n * w (l * n) else 0 := by
        classical
        calc
          (∑ m ∈ C, (∑ l ∈ A, ∑ n ∈ B, if m = l * n then u l n else 0) * w m) = ∑ m ∈ C, ∑ l ∈ A, ∑ n ∈ B, (if m = l * n then u l n else 0) * w m := by
                apply Finset.sum_congr rfl; intro m hm
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro l hl
                rw [Finset.sum_mul]
          _ = ∑ l ∈ A, ∑ n ∈ B, ∑ m ∈ C, (if m = l * n then u l n else 0) * w m := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l hl
                rw [Finset.sum_comm]
          _ = ∑ l ∈ A, ∑ n ∈ B, if l * n ∈ C then u l n * w (l * n) else 0 := by
                apply Finset.sum_congr rfl; intro l hl
                apply Finset.sum_congr rfl; intro n hn
                by_cases h : l * n ∈ C
                · rw [if_pos h]
                  rw [Finset.sum_eq_single (l * n)]
                  · simp
                  · intro m hm hmn; simp [hmn]
                  · intro hnot; exact absurd h hnot
                · rw [if_neg h]
                  apply Finset.sum_eq_zero
                  intro m hm; have hne : m ≠ l * n := by
                    intro heq; apply h; rw [← heq]; exact hm
                  simp [hne]
private theorem ppsPart_sum_Ioc_int {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M L : ℕ) : (∑ k ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), f k.toNat) = ∑ n ∈ Finset.Ioc M (M + L), f n := by
        apply Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun n : ℕ => (n : ℤ))
        · intro a ha
          simp only [Finset.mem_Ioc] at ha ⊢; omega
        · intro a ha
          simp only [Finset.mem_Ioc] at ha ⊢; omega
        · intro a ha
          simp only [Finset.mem_Ioc] at ha; omega
        · intro a ha
          simp
        · intro a ha
          simp
private lemma ppsPart_char_int_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {k : ℤ} (hk : 0 ≤ k) : χ k = χ ((k.toNat : ℕ) : ZMod q) := by
      have hkz : (k : ZMod q) = ((k.toNat : ℕ) : ZMod q) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hk]
        push_cast
        rfl
      rw [hkz]
private theorem ppsPart_mul_sieve_nat (Q : ℕ) (hQ : 1 ≤ Q) (c : ℕ → ℂ) (M L : ℕ) : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod q)‖ ^ 2 ≤ ((L : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + L), ‖c n‖ ^ 2 := by
        classical
        have hmain := LeanLab.PNTPort.LargeSieve.multiplicative_large_sieve (Q := Q) hQ
          (fun k : ℤ => c k.toNat) (M : ℤ) L
        have hchi : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), (∑ k ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), (fun k : ℤ => c k.toNat) k * χ k) = ∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod q) := by
                intro q χ; rw [show (∑ k ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), (fun k : ℤ => c k.toNat) k * χ k) = ∑ k ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), c k.toNat * χ ((k.toNat : ℕ) : ZMod q) from by
                  apply Finset.sum_congr rfl
                  intro k hk; simp only [Finset.mem_Ioc] at hk; have hk0 : (0 : ℤ) ≤ k := by omega
                  rw [ppsPart_char_int_eq (q := q) χ (k := k) hk0]]
                exact ppsPart_sum_Ioc_int (fun n => c n * χ (n : ZMod q)) M L
        have hnorm : (∑ k ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), ‖(fun k : ℤ => c k.toNat) k‖ ^ 2) = ∑ n ∈ Finset.Ioc M (M + L), ‖c n‖ ^ 2 := by
              simpa only using ppsPart_sum_Ioc_int (fun n => ‖c n‖ ^ 2) M L
        have heq1 : (∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) / ((k + 1).totient : ℝ) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + L), (fun k : ℤ => c k.toNat) n * χ n‖ ^ 2) = ∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) / ((k + 1).totient : ℝ) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
                  (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod (k + 1))‖ ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro k hk; rw [Finset.sum_congr rfl (fun χ hχ => by rw [hchi])]
        rw [heq1, hnorm] at hmain; have himg : (Finset.range Q).image (fun k => k + 1) = Finset.Icc 1 Q := by
          ext q
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]; constructor
          · rintro ⟨k, hk, rfl⟩; omega
          · rintro ⟨h1, h2⟩; exact ⟨q - 1, by omega, by omega⟩
        have hreindex : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod q)‖ ^ 2) = ∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) / ((k + 1).totient : ℝ) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
                  (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod (k + 1))‖ ^ 2 := by
                  rw [← himg]; exact Finset.sum_image (f := fun q : ℕ => ((q : ℝ) / (q.totient : ℝ)) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod q)‖ ^ 2)
                    (g := fun k => k + 1) (by intro x hx y hy hxy; have h2 : x + 1 = y + 1 := hxy; omega)
        rw [← hreindex] at hmain; exact hmain
private lemma ppsPart_blk_sieve
    (Q : ℕ) (hQ : 1 ≤ Q) (c : ℕ → ℂ) (M L : ℕ) (Blk : Finset ℕ)
    (hBlk : ∀ f ∈ Blk, 1 ≤ f ∧ f ≤ Q) : ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod f)‖ ^ 2 ≤ ((L : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + L), ‖c n‖ ^ 2 := by
      classical
      have hmain := ppsPart_mul_sieve_nat Q hQ c M L; have hstep1 : ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod f)‖ ^ 2 ≤ ∑ f ∈ Blk, ((f : ℝ) / (f.totient : ℝ)) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Ioc M (M + L), c n * χ (n : ZMod f)‖ ^ 2 := by
                apply Finset.sum_le_sum
                intro f hf; have hf1 : 1 ≤ f := (hBlk f hf).1; have hφpos : (0 : ℝ) < (f.totient : ℝ) := by
                  exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < f))
                have hφle : (f.totient : ℝ) ≤ f := by exact_mod_cast Nat.totient_le f
                have hw : (1 : ℝ) ≤ (f : ℝ) / (f.totient : ℝ) := (le_div_iff₀ hφpos).mpr (by simpa using hφle)
                exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => by positivity)) hw
      refine hstep1.trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans hmain
      intro f hf; exact Finset.mem_Icc.mpr (hBlk f hf)
private lemma ppsPart_card_block_le (L j d : ℕ) (hd : 1 ≤ d) : (((Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j)).card : ℝ) ≤ 2 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by
        classical
        set T : ℕ := 2 ^ j with hTdef
        set S : Finset ℕ := (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) with hS
        set K : ℕ := 2 * T / d with hKdef
        have hdpos : 0 < d := by omega
        have hmaps : Set.MapsTo (fun l : ℕ => l / d) (S : Set ℕ) (Finset.Icc 1 K : Set ℕ) := by
          intro l hl; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hl; obtain ⟨⟨hl1, hlL⟩, hdl, hlog⟩ := hl
          have hlpos : l ≠ 0 := by omega
          have hTle : T ≤ l := by
            rw [hTdef, ← hlog]; exact Nat.pow_log_le_self 2 hlpos
          have hlt : l < 2 * T := by
            have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) l
            rw [hlog] at hpow; have hpow' : 2 ^ (j + 1) = 2 * T := by
              rw [hTdef, Nat.pow_succ]; ring
            rw [hpow'] at hpow; exact hpow
          obtain ⟨k, hk⟩ := hdl
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have hkz : k = 0 := by omega
            rw [hkz, mul_zero] at hk; omega
          have hkl : k * d < 2 * T := by
            have : d * k = k * d := Nat.mul_comm d k; rw [← this, ← hk]; exact hlt
          have hkle : k ≤ K := by
            rw [hKdef, Nat.le_div_iff_mul_le hdpos]; exact le_of_lt hkl
          have hdiv : l / d = k := by
            rw [hk, Nat.mul_div_cancel_left k hdpos]
          simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, by rw [hdiv]; exact hkle⟩
        have hinj : Set.InjOn (fun l : ℕ => l / d) (S : Set ℕ) := by
          intro l1 hl1 l2 hl2 heq; simp only [S, Finset.mem_coe, Finset.mem_filter] at hl1 hl2; obtain ⟨k1, hk1⟩ := hl1.2.1
          obtain ⟨k2, hk2⟩ := hl2.2.1
          change l1 / d = l2 / d at heq; rw [hk1, Nat.mul_div_cancel_left k1 hdpos] at heq; rw [hk2, Nat.mul_div_cancel_left k2 hdpos] at heq; rw [hk1, hk2, heq]
        have hle := Finset.card_le_card_of_injOn (fun l : ℕ => l / d) hmaps hinj; have hcard : (Finset.Icc 1 K).card = K := by simp
        rw [hcard] at hle; have hKle : (K : ℝ) ≤ 2 * T / (d : ℝ) := by
          rw [hKdef]; have h := Nat.cast_div_le (α := ℝ) (m := 2 * T) (n := d); have h2 : ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
          rw [h2] at h; exact h
        have hTcast : (T : ℝ) = (((2 : ℕ) ^ j : ℕ) : ℝ) := by rw [hTdef]
        calc (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
          _ ≤ 2 * T / (d : ℝ) := hKle
          _ = 2 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by rw [hTcast]
private lemma ppsPart_count_sq
    (x : ℝ) (hx : 1 ≤ x) (L j d : ℕ) (hd : 1 ≤ d)
    (Q : Finset (ℕ × ℕ))
    (hQ : ∀ p ∈ Q, p.1 ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) ∧ (∃ q : ℕ, q.Prime ∧ p.2 = q ^ 2) ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x) : (Q.card : ℝ) ≤ 8 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + 4 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by
        classical
        set T : ℕ := 2 ^ j with hTdef
        set S : Finset ℕ := (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) with hS
        have hdpos : 0 < d := by omega
        have hTpos : 0 < T := by rw [hTdef]; positivity
        have hQeq : (Q.card : ℝ) = ∑ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ) := by
          have h := Finset.card_eq_sum_card_fiberwise (s := Q) (t := S) (f := Prod.fst)
            (fun p hp => (hQ p hp).1)
          rw [h]
          push_cast
          rfl
        have hfiber : ∀ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) + 1 := by
              intro l hl; have hl1 : 1 ≤ l := by
                have := (Finset.mem_filter.mp hl).1; exact (Finset.mem_Icc.mp this).1
              have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
              set Pl := Q.filter (fun p => p.1 = l) with hPl
              have hmaps : Set.MapsTo (fun p : ℕ × ℕ => Nat.sqrt p.2) (Pl : Set (ℕ × ℕ))
                  (Finset.range (⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ + 1) : Set ℕ) := by
                    intro p hp; simp only [Pl, Finset.mem_coe, Finset.mem_filter] at hp; obtain ⟨hpQ, hp1⟩ := hp
                    obtain ⟨_, ⟨q, hqprime, hqeq⟩, hlt, hle⟩ := hQ p hpQ
                    have hsqrt : Nat.sqrt p.2 = q := by rw [hqeq]; exact Nat.sqrt_eq' q
                    rw [Finset.mem_coe, Finset.mem_range]; change Nat.sqrt p.2 < ⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ + 1; rw [hsqrt]; have hqle : (q : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) := by
                      apply Real.le_sqrt_of_sq_le
                      have hle' : ((l * p.2 : ℕ) : ℝ) ≤ 2 * x := by simpa [hp1] using hle
                      have hq2l : (q : ℝ) ^ 2 * (l : ℝ) ≤ 2 * x := by
                        have : ((l * p.2 : ℕ) : ℝ) = (l : ℝ) * (q : ℝ) ^ 2 := by
                          rw [hqeq]; push_cast; ring
                        linarith
                      rw [le_div_iff₀ hlpos]; linarith
                    exact Nat.lt_succ_of_le (Nat.le_floor hqle)
              have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.sqrt p.2) (Pl : Set (ℕ × ℕ)) := by
                intro p hp p' hp' heq; simp only [Pl, Finset.mem_coe, Finset.mem_filter] at hp hp'; obtain ⟨hpQ, hp1⟩ := hp
                obtain ⟨hp'Q, hp'1⟩ := hp'
                obtain ⟨_, ⟨q, hqprime, hqeq⟩, _⟩ := hQ p hpQ
                obtain ⟨_, ⟨q', hq'prime, hq'eq⟩, _⟩ := hQ p' hp'Q
                change Nat.sqrt p.2 = Nat.sqrt p'.2 at heq; have hsq : Nat.sqrt p.2 = q := by rw [hqeq]; exact Nat.sqrt_eq' q
                have hsq' : Nat.sqrt p'.2 = q' := by rw [hq'eq]; exact Nat.sqrt_eq' q'
                rw [hsq, hsq'] at heq; have h2 : p.2 = p'.2 := by rw [hqeq, hq'eq, heq]
                exact Prod.ext (by rw [hp1, hp'1]) h2
              have hcardle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => Nat.sqrt p.2) hmaps hinj; have hrange : (Finset.range (⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ + 1)).card = ⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ + 1 := Finset.card_range _; rw [hrange] at hcardle; have hfloorle : (⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
              calc (Pl.card : ℝ) ≤ ((⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by
                    exact_mod_cast hcardle
                _ = (⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ : ℝ) + 1 := by push_cast; ring
                _ ≤ Real.sqrt (2 * x / (l : ℝ)) + 1 := by linarith
        have hSle : (S.card : ℝ) ≤ 2 * T / (d : ℝ) := by
          simpa [hS, hTdef] using ppsPart_card_block_le L j d hd
        have hmain : (Q.card : ℝ) ≤ (S.card : ℝ) * (Real.sqrt (2 * x / (T : ℝ)) + 1) := by
          rw [hQeq]
          calc ∑ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ)
              ≤ ∑ l ∈ S, (Real.sqrt (2 * x / (l : ℝ)) + 1) := Finset.sum_le_sum (fun l hl => hfiber l hl)
            _ ≤ ∑ l ∈ S, (Real.sqrt (2 * x / (T : ℝ)) + 1) := by
                apply Finset.sum_le_sum
                intro l hl; have hl1 : 1 ≤ l := by
                  have := (Finset.mem_filter.mp hl).1; exact (Finset.mem_Icc.mp this).1
                have hTle : T ≤ l := by
                  have hlog := (Finset.mem_filter.mp hl).2.2; rw [hTdef, ← hlog]; exact Nat.pow_log_le_self 2 (by omega)
                have hTleR : (T : ℝ) ≤ (l : ℝ) := by exact_mod_cast hTle
                have hTposR : (0 : ℝ) < T := by exact_mod_cast hTpos
                have hsqrtle : Real.sqrt (2 * x / (l : ℝ)) ≤ Real.sqrt (2 * x / (T : ℝ)) := by
                  apply Real.sqrt_le_sqrt
                  exact div_le_div_of_nonneg_left (by positivity) hTposR hTleR
                linarith
            _ = (S.card : ℝ) * (Real.sqrt (2 * x / (T : ℝ)) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hbound : (S.card : ℝ) * (Real.sqrt (2 * x / (T : ℝ)) + 1) ≤ 8 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 4 * (T : ℝ) / (d : ℝ) := by
              have hTposR : (0 : ℝ) < T := by exact_mod_cast hTpos
              have hsqrtpos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTposR; have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTposR.le; have hroot : Real.sqrt (2 * x / (T : ℝ)) = Real.sqrt (2 * x) / Real.sqrt (T : ℝ) := by
                rw [Real.sqrt_div (by positivity)]
              have hsqrt2x : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
                have h : 2 * x ≤ (2 * Real.sqrt x) ^ 2 := by
                  rw [show (2 * Real.sqrt x) ^ 2 = 4 * x by
                    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring]
                  linarith
                have hle := Real.sqrt_le_sqrt h
                rwa [Real.sqrt_sq (by positivity)] at hle
              have h1 : Real.sqrt (2 * x / (T : ℝ)) + 1 ≤ 2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1 := by
                    rw [hroot]; have := div_le_div_of_nonneg_right hsqrt2x (le_of_lt hsqrtpos); linarith
              have hstep := mul_le_mul hSle h1 (by positivity) (by positivity)
              have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
              have hdivT : (T : ℝ) / Real.sqrt (T : ℝ) = Real.sqrt (T : ℝ) := by
                field_simp [ne_of_gt hsqrtpos]
                nlinarith [hsqT]
              have heq : (2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1) = 4 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 2 * T / (d : ℝ) := by
                    calc (2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1)
                        = 4 * Real.sqrt x * ((T : ℝ) / Real.sqrt (T : ℝ)) / (d : ℝ) + 2 * T / (d : ℝ) := by
                          field_simp [ne_of_gt hsqrtpos, ne_of_gt hdposR]; ring
                      _ = 4 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 2 * T / (d : ℝ) := by rw [hdivT]
              have htarget : 4 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 2 * T / (d : ℝ) ≤ 8 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 4 * (T : ℝ) / (d : ℝ) := by
                    have he : 8 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 4 * (T : ℝ) / (d : ℝ) = (4 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 2 * T / (d : ℝ)) + (4 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + 2 * T / (d : ℝ)) := by ring
                    rw [he]; exact le_add_of_nonneg_right (by positivity)
              have := hstep.trans (le_of_eq heq); exact this.trans htarget
        have hTcast : (T : ℝ) = (((2 : ℕ) ^ j : ℕ) : ℝ) := by rw [hTdef]
        have hbound' : (S.card : ℝ) * (Real.sqrt (2 * x / (T : ℝ)) + 1) ≤ 8 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + 4 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by
                simpa [hTcast] using hbound
        exact hmain.trans hbound'
private lemma ppsPart_higher_exists_pow {n : ℕ}
    (hn : ArithmeticFunction.vonMangoldt n ≠ 0) (hnp : ¬ n.Prime)
    (hnsq : ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) : ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k := by
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hn; rw [isPrimePow_nat_iff] at hn; obtain ⟨p, k, hp, hk0, hnk⟩ := hn
      have hk3 : 3 ≤ k := by
        by_contra hklt
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl
        · apply hnp
          rw [← hnk, pow_one]; exact hp
        · apply hnsq
          exact ⟨p, hp, by rw [← hnk]⟩
      exact ⟨p, k, hp, hk3, hnk.symm⟩
private lemma ppsPart_prime_pow_unique {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 0 < k) (hl : 0 < l) (h : p ^ k = q ^ l) : p = q ∧ k = l := by
      exact Nat.Prime.pow_inj' hp hq (by omega) (by omega) h
private lemma ppsPart_nat_log_le_log (N : ℕ) (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hpowR : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
      have hlog := Real.log_le_log (by positivity) hpowR
      rw [Real.log_pow] at hlog; have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _; nlinarith
private lemma ppsPart_count_higher
    (x : ℝ) (hx : 3 ≤ x) (L j d : ℕ) (hd : 1 ≤ d)
    (Q : Finset (ℕ × ℕ))
    (hQ : ∀ p ∈ Q, p.1 ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) ∧ (∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ p.2 = q ^ k) ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x) : (Q.card : ℝ) ≤ 32 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 + 32 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := by
        classical
        set T : ℕ := 2 ^ j with hTdef
        set S : Finset ℕ := (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) with hS
        set Mmax : ℕ := ⌊2 * x⌋₊ with hMmax
        set Kexp : ℕ := Nat.log 2 Mmax with hKexp
        have hdpos : 0 < d := by omega
        have hTpos : 0 < T := by rw [hTdef]; positivity
        have hlogx1 : (1 : ℝ) ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          have := Real.exp_one_lt_three; linarith
        have hKexp_le : (Kexp : ℝ) ≤ 8 * Real.log x := by
          have hM1 : 1 ≤ Mmax := by
            have h2x : ((2 : ℕ) : ℝ) ≤ 2 * x := by norm_num; linarith
            exact le_trans (by norm_num) (Nat.le_floor h2x)
          have hMle : (Mmax : ℝ) ≤ 2 * x := by
            rw [hMmax]; exact Nat.floor_le (by linarith)
          have hMpos : (0 : ℝ) < Mmax := by exact_mod_cast hM1
          have h1 := ppsPart_nat_log_le_log Mmax hM1; have h2 : Real.log (Mmax : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hMpos hMle; have h3 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
          have h4 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
          rw [hKexp]; nlinarith
        have hQeq : (Q.card : ℝ) = ∑ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ) := by
          have h := Finset.card_eq_sum_card_fiberwise (s := Q) (t := S) (f := Prod.fst)
            (fun p hp => (hQ p hp).1)
          rw [h]
          push_cast
          rfl
        have hfiber : ∀ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ) ≤ (8 * Real.log x) * (Real.sqrt (2 * x / (l : ℝ)) + 1) := by
              intro l hl; have hl1 : 1 ≤ l := by
                have := (Finset.mem_filter.mp hl).1; exact (Finset.mem_Icc.mp this).1
              have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
              set Pl := Q.filter (fun p => p.1 = l) with hPl
              let f : ℕ × ℕ → ℕ × ℕ := fun p => if h : ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ p.2 = q ^ k then
                  (h.choose, h.choose_spec.choose)
                else (0, 0)
              have hf_spec : ∀ p ∈ Pl, (f p).1.Prime ∧ 3 ≤ (f p).2 ∧ p.2 = (f p).1 ^ (f p).2 := by
                intro p hp; simp only [Pl, Finset.mem_filter] at hp; obtain ⟨hpQ, hp1⟩ := hp
                have hex := (hQ p hpQ).2.1; simp only [f, dif_pos hex]; exact ⟨hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2⟩
              have hf_injOn : Set.InjOn (fun p : ℕ × ℕ => f p) (Pl : Set (ℕ × ℕ)) := by
                intro p1 hp1 p2 hp2 heq; simp only [Pl, Finset.mem_coe, Finset.mem_filter] at hp1 hp2; have hs1 := hf_spec p1 (by simp [Pl, hp1.1, hp1.2])
                have hs2 := hf_spec p2 (by simp [Pl, hp2.1, hp2.2])
                have hqeq : (f p1).1 = (f p2).1 := congrArg Prod.fst heq; have hkeq : (f p1).2 = (f p2).2 := congrArg Prod.snd heq; have hprod : p1.2 = p2.2 := by
                  rw [hs1.2.2, hs2.2.2, hqeq, hkeq]
                exact Prod.ext (by rw [hp1.2, hp2.2]) hprod
              let Pmax : ℕ := ⌊Real.sqrt (2 * x / (l : ℝ))⌋₊
              have hmaps : Set.MapsTo (fun p : ℕ × ℕ => f p) (Pl : Set (ℕ × ℕ))
                  ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 3 Kexp) : Finset (ℕ × ℕ)) := by
                    intro p hp; simp only [Pl, Finset.mem_coe, Finset.mem_filter] at hp; obtain ⟨hpQ, hp1⟩ := hp
                    obtain ⟨hS', ⟨q, k, hqprime, hk3, hqk⟩, hlt, hle⟩ := hQ p hpQ
                    have hs := hf_spec p (by simp [Pl, hpQ, hp1])
                    have heqpow : q ^ k = (f p).1 ^ (f p).2 := by
                      rw [← hqk, hs.2.2]
                    have huniq := ppsPart_prime_pow_unique hqprime hs.1 (by omega) (by omega) heqpow
                    have hq_f : q = (f p).1 := huniq.1; have hk_f : k = (f p).2 := huniq.2; have hle' : (l : ℝ) * (p.2 : ℝ) ≤ 2 * x := by
                      have : ((p.1 * p.2 : ℕ) : ℝ) = (l : ℝ) * (p.2 : ℝ) := by
                        rw [hp1]; push_cast; ring
                      linarith
                    have hp2R : (p.2 : ℝ) ≤ 2 * x / (l : ℝ) := by
                      rw [le_div_iff₀ hlpos]; linarith
                    have hq3_le : q ^ 3 ≤ p.2 := by
                      rw [hqk]; exact Nat.pow_le_pow_right hqprime.pos hk3
                    have hq3R : (q : ℝ) ^ 3 ≤ (p.2 : ℝ) := by exact_mod_cast hq3_le
                    have hq_ge1R : (1 : ℝ) ≤ q := by
                      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hqprime.two_le)
                    have hq2_le : (q : ℝ) ^ 2 ≤ 2 * x / (l : ℝ) := by
                      have hq2q3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
                        nlinarith [sq_nonneg (q : ℝ), hq_ge1R]
                      linarith
                    have hqle : (q : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) := Real.le_sqrt_of_sq_le hq2_le; have hqPmax : q ≤ Pmax := Nat.le_floor hqle; have hp2_le_Mmax : p.2 ≤ Mmax := by
                      apply Nat.le_floor
                      have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
                      have hpp : (p.2 : ℝ) ≤ (l : ℝ) * (p.2 : ℝ) := le_mul_of_one_le_left (by positivity) hl1R
                      have : (p.2 : ℝ) ≤ 2 * x := by linarith
                      simpa [hMmax] using this
                    have h2k_le : 2 ^ k ≤ Mmax := by
                      calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hqprime.two_le k
                        _ = p.2 := hqk.symm
                        _ ≤ Mmax := hp2_le_Mmax
                    have hkK : k ≤ Kexp := by
                      rw [hKexp]; exact Nat.le_log_of_pow_le (by norm_num) h2k_le
                    have hfst : (f p).1 ∈ Finset.Icc 2 Pmax := by
                      rw [← hq_f]; exact Finset.mem_Icc.mpr ⟨hqprime.two_le, hqPmax⟩
                    have hsnd : (f p).2 ∈ Finset.Icc 3 Kexp := by
                      rw [← hk_f]; exact Finset.mem_Icc.mpr ⟨hk3, hkK⟩
                    exact Finset.mem_product.mpr ⟨hfst, hsnd⟩
              have hcardle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => f p) hmaps hf_injOn; have hprodcard : ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 3 Kexp)).card ≤ Pmax * Kexp := by
                rw [Finset.card_product]; have h1 : (Finset.Icc 2 Pmax).card ≤ Pmax := by
                  rw [Nat.card_Icc]; omega
                have h2 : (Finset.Icc 3 Kexp).card ≤ Kexp := by
                  rw [Nat.card_Icc]; omega
                exact Nat.mul_le_mul h1 h2
              have hPmax_le : (Pmax : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) + 1 := by
                have hfl : (Pmax : ℝ) ≤ Real.sqrt (2 * x / (l : ℝ)) := by
                  rw [show Pmax = ⌊Real.sqrt (2 * x / (l : ℝ))⌋₊ from rfl]; exact Nat.floor_le (Real.sqrt_nonneg _)
                linarith
              have hPlcard : (Pl.card : ℝ) ≤ (Real.sqrt (2 * x / (l : ℝ)) + 1) * (8 * Real.log x) := by
                    have h1 : (Pl.card : ℝ) ≤ ((Finset.Icc 2 Pmax ×ˢ Finset.Icc 3 Kexp).card : ℝ) := by
                      exact_mod_cast hcardle
                    have h2 : ((Finset.Icc 2 Pmax ×ˢ Finset.Icc 3 Kexp).card : ℝ) ≤ (Pmax : ℝ) * (Kexp : ℝ) := by
                      exact_mod_cast hprodcard
                    have h3 : (Pmax : ℝ) * (Kexp : ℝ) ≤ (Real.sqrt (2 * x / (l : ℝ)) + 1) * (8 * Real.log x) := by
                          apply mul_le_mul hPmax_le hKexp_le (by positivity) (by positivity)
                    exact h1.trans (h2.trans h3)
              linarith
        have hSle : (S.card : ℝ) ≤ 2 * T / (d : ℝ) := by
          simpa [hS, hTdef] using ppsPart_card_block_le L j d hd
        have hmain : (Q.card : ℝ) ≤ (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) := by
              rw [hQeq]
              calc ∑ l ∈ S, ((Q.filter (fun p => p.1 = l)).card : ℝ)
                  ≤ ∑ l ∈ S, ((8 * Real.log x) * (Real.sqrt (2 * x / (l : ℝ)) + 1)) := Finset.sum_le_sum (fun l hl => hfiber l hl)
                _ ≤ ∑ l ∈ S, ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) := by
                    apply Finset.sum_le_sum
                    intro l hl; have hl1 : 1 ≤ l := by
                      have := (Finset.mem_filter.mp hl).1; exact (Finset.mem_Icc.mp this).1
                    have hTle : T ≤ l := by
                      have hlog := (Finset.mem_filter.mp hl).2.2; rw [hTdef, ← hlog]; exact Nat.pow_log_le_self 2 (by omega)
                    have hTleR : (T : ℝ) ≤ (l : ℝ) := by exact_mod_cast hTle
                    have hTposR : (0 : ℝ) < T := by exact_mod_cast hTpos
                    have hsqrtle : Real.sqrt (2 * x / (l : ℝ)) ≤ Real.sqrt (2 * x / (T : ℝ)) := by
                      apply Real.sqrt_le_sqrt
                      exact div_le_div_of_nonneg_left (by positivity) hTposR hTleR
                    have hfac : 0 ≤ 8 * Real.log x := by linarith
                    nlinarith
                _ = (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
        have hbound : (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) ≤ 32 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 + 32 * (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := by
                have hTposR : (0 : ℝ) < T := by exact_mod_cast hTpos
                have hsqrtpos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTposR; have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTposR.le; have hroot : Real.sqrt (2 * x / (T : ℝ)) = Real.sqrt (2 * x) / Real.sqrt (T : ℝ) := by
                  rw [Real.sqrt_div (by positivity)]
                have hsqrt2x : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
                  have h : 2 * x ≤ (2 * Real.sqrt x) ^ 2 := by
                    rw [show (2 * Real.sqrt x) ^ 2 = 4 * x by
                      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring]
                    linarith
                  have hle := Real.sqrt_le_sqrt h
                  rwa [Real.sqrt_sq (by positivity)] at hle
                have h1 : Real.sqrt (2 * x / (T : ℝ)) + 1 ≤ 2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1 := by
                      rw [hroot]; have := div_le_div_of_nonneg_right hsqrt2x (le_of_lt hsqrtpos); linarith
                have hstep0 := mul_le_mul hSle h1 (by positivity) (by positivity)
                have hstep : (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) ≤ (8 * Real.log x) * ((2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1)) := by
                        have := mul_le_mul_of_nonneg_left hstep0 (show 0 ≤ 8 * Real.log x by linarith)
                        calc (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1))
                            = (8 * Real.log x) * ((S.card : ℝ) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) := by ring
                          _ ≤ (8 * Real.log x) * ((2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1)) := this
                have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
                have heq : (8 * Real.log x) * ((2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1)) = 32 * Real.log x * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) + 16 * Real.log x * ((T : ℝ) / (d : ℝ)) := by
                        have hsq : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := by rw [sq, hsqT]
                        field_simp [ne_of_gt hsqrtpos, ne_of_gt hdposR]
                        ring_nf; rw [hsq]; ring
                have hlogsq : (Real.log x) ^ 2 ≥ Real.log x := by nlinarith
                have hnonneg1 : 0 ≤ Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) := by positivity
                have hnonneg2 : 0 ≤ (T : ℝ) / (d : ℝ) := by positivity
                have hfin1 : 32 * Real.log x * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) ≤ 32 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := by
                      have hA : 0 ≤ 32 * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) := by positivity
                      have := mul_le_mul_of_nonneg_left hlogsq hA; have e1 : 32 * Real.log x * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) = 32 * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) * Real.log x := by ring
                      have e2 : 32 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 = 32 * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by ring
                      rwa [e1, e2]
                have hfin2 : 16 * Real.log x * ((T : ℝ) / (d : ℝ)) ≤ 32 * (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := by
                      have hA : 0 ≤ 16 * ((T : ℝ) / (d : ℝ)) := by positivity
                      have hle := mul_le_mul_of_nonneg_left hlogsq hA; have hA2 : 0 ≤ (T : ℝ) / (d : ℝ) := by positivity
                      have e1 : 16 * Real.log x * ((T : ℝ) / (d : ℝ)) = 16 * ((T : ℝ) / (d : ℝ)) * Real.log x := by ring
                      have e2 : 32 * (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 = 32 * ((T : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by ring
                      rw [e1, e2]; nlinarith [hle, hA2, sq_nonneg (Real.log x)]
                calc (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1))
                    ≤ (8 * Real.log x) * ((2 * T / (d : ℝ)) * (2 * Real.sqrt x / Real.sqrt (T : ℝ) + 1)) := hstep
                  _ = 32 * Real.log x * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ)) + 16 * Real.log x * ((T : ℝ) / (d : ℝ)) := heq
                  _ ≤ 32 * Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 + 32 * (T : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := add_le_add hfin1 hfin2
        have hTcast : (T : ℝ) = (((2 : ℕ) ^ j : ℕ) : ℝ) := by rw [hTdef]
        have hbound' : (S.card : ℝ) * ((8 * Real.log x) * (Real.sqrt (2 * x / (T : ℝ)) + 1)) ≤ 32 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 + 32 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 := by
                simpa [hTcast] using hbound
        exact hmain.trans hbound'
private lemma ppsPart_fourier_orth (a M0 j m : ℕ) (hM0 : 0 < M0)
    (hj : j ∈ Finset.Ioc a (a + M0)) (hm : m ∈ Finset.Ioc a (a + M0)) : (1 / (((M0 + 1 : ℕ) : ℂ))) * ∑ c ∈ Finset.range (M0 + 1), LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (((M0 + 1 : ℕ) : ℝ))) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (((M0 + 1 : ℕ) : ℝ))) = if m = j then 1 else 0 := by
        classical
        set P : ℕ := M0 + 1 with hPdef
        have hPpos : 0 < P := by omega
        have hsum : ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ)) = ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (((m : ℝ) - (j : ℝ)) * (c : ℝ) / (P : ℝ)) := by
                apply Finset.sum_congr rfl
                intro c hc; rw [← LeanLab.PNTPort.LargeSieve.e_add]
                congr 1
                ring
        rw [hsum]; have horth := LeanLab.PNTPort.LargeSieve.sum_e_mul_div (((m : ℤ) - (j : ℤ))) hPpos; have hrewrite : (∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (((m : ℝ) - (j : ℝ)) * (c : ℝ) / (P : ℝ))) = if (P : ℤ) ∣ ((m : ℤ) - (j : ℤ)) then (P : ℂ) else 0 := by
              rw [← horth]; apply Finset.sum_congr rfl
              intro c hc
              congr 1
              push_cast
              ring
        rw [hrewrite]; have hbound : |((m : ℤ) - (j : ℤ))| < (P : ℤ) := by
          simp only [Finset.mem_Ioc] at hj hm; rw [abs_lt]; omega
        have hPposZ : (0 : ℤ) < P := by exact_mod_cast hPpos
        have hiff : ((P : ℤ) ∣ ((m : ℤ) - (j : ℤ))) ↔ m = j := by
          constructor
          · intro h
            obtain ⟨t, ht⟩ := h
            have htabs : |((m : ℤ) - (j : ℤ))| < (P : ℤ) := hbound; rw [ht, abs_mul, abs_of_pos hPposZ] at htabs; have htz : |t| < 1 := by
              by_contra hge
              push_neg at hge
              nlinarith [htabs, hPposZ, hge]
            have ht0 : t = 0 := by
              have := abs_lt.mp htz; omega
            rw [ht0, mul_zero] at ht; omega
          · intro h; subst h; simp
        by_cases h : m = j
        · rw [if_pos (hiff.mpr h), if_pos h]
          have hPne : ((P : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
          field_simp [hPne]
        · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h, mul_zero]
private lemma ppsPart_fourier_window_eq
    (a M0 : ℕ) (hM0 : 0 < M0) (d : ℕ → ℂ) (W : Finset ℕ)
    (hWsub : W ⊆ Finset.Ioc a (a + M0)) : (∑ m ∈ W, d m) = (1 / (((M0 + 1 : ℕ) : ℂ))) * ∑ c ∈ Finset.range (M0 + 1), (∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (((M0 + 1 : ℕ) : ℝ)))) * (∑ m ∈ Finset.Ioc a (a + M0), d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (((M0 + 1 : ℕ) : ℝ)))) := by
                  classical
                  set P : ℕ := M0 + 1 with hPdef
                  have hRHS : (1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, (∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))) * (∑ m ∈ Finset.Ioc a (a + M0), d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) = ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), d m * ((1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) := by
                    have e1 : (1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, (∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))) * (∑ m ∈ Finset.Ioc a (a + M0), d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) = ∑ c ∈ Finset.range P, ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ)))) := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c hc
                      rw [Finset.sum_mul_sum]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
                      rw [Finset.mul_sum]
                    have e2 : (∑ c ∈ Finset.range P, ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))))) = ∑ j ∈ W, ∑ c ∈ Finset.range P, ∑ m ∈ Finset.Ioc a (a + M0), (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ)))) := Finset.sum_comm; have e3 : (∑ j ∈ W, ∑ c ∈ Finset.range P, ∑ m ∈ Finset.Ioc a (a + M0), (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))))) = ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), ∑ c ∈ Finset.range P, (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ)))) := by
                      apply Finset.sum_congr rfl; intro j hj
                      exact Finset.sum_comm
                    have e4 : (∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), ∑ c ∈ Finset.range P, (1 / ((P : ℂ))) * (LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * (d m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))))) = ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), d m * ((1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) := by
                      apply Finset.sum_congr rfl; intro j hj
                      apply Finset.sum_congr rfl; intro m hm
                      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c hc
                      ring
                    exact e1.trans (e2.trans (e3.trans e4))
                  rw [hRHS]; have hstep : ∀ j ∈ W, ∀ m ∈ Finset.Ioc a (a + M0), d m * ((1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) = if m = j then d m else 0 := by
                        intro j hj m hm; rw [ppsPart_fourier_orth a M0 j m hM0 (hWsub hj) hm]; by_cases h : m = j
                        · simp [h]
                        · simp [h]
                  calc (∑ m ∈ W, d m)
                      = ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), if m = j then d m else 0 := by
                          apply Finset.sum_congr rfl
                          intro j hj; rw [Finset.sum_ite_eq' (Finset.Ioc a (a + M0)) j (fun m => d m)]; rw [if_pos (hWsub hj)]
                      _ = ∑ j ∈ W, ∑ m ∈ Finset.Ioc a (a + M0), d m * ((1 / ((P : ℂ))) * ∑ c ∈ Finset.range P, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (c : ℝ) / (P : ℝ))) := by
                                apply Finset.sum_congr rfl; intro j hj
                                apply Finset.sum_congr rfl; intro m hm
                                rw [hstep j hj m hm]
private lemma ppsPart_fourier_interval_norm (l L c P : ℕ) (hP : 0 < P) (hL : 0 < L)
    (hc0 : 0 < c) (hcP : c < P) : ‖∑ j ∈ Finset.Icc l (l + L - 1), LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ 1 / (2 * LeanLab.PNTPort.LargeSieve.dist0 ((c : ℝ) / (P : ℝ))) := by
        classical
        have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
        have hdistpos : 0 < LeanLab.PNTPort.LargeSieve.dist0 ((c : ℝ) / (P : ℝ)) := by
          unfold LeanLab.PNTPort.LargeSieve.dist0; have hne : (c : ℝ) / (P : ℝ) ≠ round ((c : ℝ) / (P : ℝ)) := by
            intro h; have hq : ((c : ℝ) / (P : ℝ)) = ((round ((c : ℝ) / (P : ℝ)) : ℤ) : ℝ) := by
              simpa using h
            have : (c : ℝ) = (P : ℝ) * (round ((c : ℝ) / (P : ℝ)) : ℝ) := by
              field_simp [ne_of_gt hPposR] at hq ⊢
              linarith
            have hcInt : (c : ℤ) = (P : ℤ) * round ((c : ℝ) / (P : ℝ)) := by
              exact_mod_cast this
            have hdvd : (P : ℤ) ∣ (c : ℤ) := ⟨round ((c : ℝ) / (P : ℝ)), by linarith⟩
            have hPposZ : (0 : ℤ) < P := by exact_mod_cast hP
            have hlt : (c : ℤ) < P := by exact_mod_cast hcP
            obtain ⟨t, ht⟩ := hdvd
            have : (P : ℤ) * t < (P : ℤ) := by omega
            have : t < 1 := by
              have hpos := hPposZ; nlinarith
            have hcpos : (0 : ℤ) < c := by exact_mod_cast hc0
            have : 0 < t := by nlinarith
            omega
          rw [abs_sub_comm]; exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
        have hreindex : (∑ j ∈ Finset.Icc l (l + L - 1), LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))) = LeanLab.PNTPort.LargeSieve.e (-(l : ℝ) * (c : ℝ) / (P : ℝ)) * ∑ t ∈ Finset.range L, LeanLab.PNTPort.LargeSieve.e ((t : ℝ) * (-((c : ℝ) / (P : ℝ)))) := by
                  rw [Finset.mul_sum]; have himg : (Finset.range L).image (fun t : ℕ => l + t) = Finset.Icc l (l + L - 1) := by
                    ext j
                    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]; constructor
                    · rintro ⟨t, ht, rfl⟩
                      exact ⟨by omega, by omega⟩
                    · rintro ⟨hj1, hj2⟩
                      refine ⟨j - l, ?_, ?_⟩
                      · rw [Nat.sub_lt_iff_lt_add hj1]
                        have h1 : j < l + L := lt_of_le_of_lt hj2 (Nat.sub_lt (by omega) one_pos)
                        simpa [add_comm] using h1
                      · rw [add_comm]
                        exact Nat.sub_add_cancel hj1
                  rw [← himg, Finset.sum_image (by intro a ha b hb hab; exact Nat.add_left_cancel hab)]
                  apply Finset.sum_congr rfl
                  intro t ht; rw [← LeanLab.PNTPort.LargeSieve.e_add]
                  congr 1
                  push_cast
                  ring
        rw [hreindex, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul]; have hgeom := LeanLab.PNTPort.LargeSieve.norm_geom_le L (θ := -((c : ℝ) / (P : ℝ)))
          (by rwa [LeanLab.PNTPort.LargeSieve.dist0_neg])
        simpa [LeanLab.PNTPort.LargeSieve.dist0_neg] using hgeom
private lemma ppsPart_dist0_rat_eq (c P : ℕ) (hP : 0 < P) (hc0 : 0 < c) (hcP : c < P) : LeanLab.PNTPort.LargeSieve.dist0 ((c : ℝ) / (P : ℝ)) = (min c (P - c) : ℝ) / (P : ℝ) := by
        unfold LeanLab.PNTPort.LargeSieve.dist0; have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
        have hcposR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
        have hcP' : (c : ℝ) < (P : ℝ) := by exact_mod_cast hcP
        have hx0 : 0 < (c : ℝ) / (P : ℝ) := by positivity
        have hx1 : (c : ℝ) / (P : ℝ) < 1 := by
          rw [div_lt_one hPposR]; exact hcP'
        by_cases hhalf : 2 * c < P
        · have hround : round ((c : ℝ) / (P : ℝ)) = 0 := by
            rw [round_eq_zero_iff]; refine ⟨by linarith, ?_⟩
            rw [div_lt_div_iff₀ hPposR (by norm_num : (0:ℝ) < 2)]
            have hge : ((2 * c : ℕ) : ℝ) < (P : ℝ) := by exact_mod_cast hhalf
            push_cast at hge
            linarith
          rw [hround]; have hmin : min c (P - c) = c := by omega
          have hminR : min (c : ℝ) ((P : ℝ) - (c : ℝ)) = (c : ℝ) := by
            rw [← Nat.cast_sub hcP.le, ← Nat.cast_min, hmin]
          rw [hminR]; simp [abs_of_pos hx0]
        · have hround : round ((c : ℝ) / (P : ℝ)) = 1 := by
            rw [round_eq_iff]; constructor
            · have : (P : ℝ) ≤ 2 * (c : ℝ) := by
                have hge : P ≤ 2 * c := by omega
                exact_mod_cast hge
              rw [le_div_iff₀ hPposR]; linarith
            · rw [div_lt_iff₀ hPposR]; linarith
          rw [hround]; have hmin : min c (P - c) = P - c := by omega
          have hminR : min (c : ℝ) ((P : ℝ) - (c : ℝ)) = ((P - c : ℕ) : ℝ) := by
            rw [← Nat.cast_sub hcP.le, ← Nat.cast_min, hmin]
          rw [hminR]; have hnonpos : (c : ℝ) / (P : ℝ) - ((1 : ℤ) : ℝ) ≤ 0 := by
            push_cast
            rw [sub_nonpos, div_le_one hPposR]; exact le_of_lt hcP'
          rw [abs_of_nonpos hnonpos]; have : (c : ℝ) / (P : ℝ) - ((1 : ℤ) : ℝ) = -(((P - c : ℕ) : ℝ) / (P : ℝ)) := by
            have hcast : ((P - c : ℕ) : ℝ) = (P : ℝ) - (c : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            push_cast
            rw [hcast]; field_simp [ne_of_gt hPposR]
            ring
          rw [this, neg_neg]
private lemma ppsPart_harmonic_range_le (N : ℕ) (hN : 1 ≤ N) : (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      have hh := harmonic_le_one_add_log N; have hcast : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [harmonic, Rat.cast_sum]; apply Finset.sum_congr rfl
        intro k hk; rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, one_div]
      rw [← hcast]; exact hh
private lemma ppsPart_sum_fourier_w_le (P : ℕ) (hP : 3 ≤ P) : (∑ c ∈ Finset.range P, (if c = 0 then (1 : ℝ) else 1 / (2 * (min c (P - c) : ℝ)))) ≤ 6 * Real.log (P : ℝ) := by
          have hP1 : 1 ≤ P - 1 := by omega
          have hsplit : Finset.range P = insert 0 (Finset.image (fun k : ℕ => k + 1) (Finset.range (P - 1))) := by
            ext c
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]; constructor
            · intro hc
              by_cases h0 : c = 0
              · left; exact h0
              · right
                refine ⟨c - 1, ?_, by omega⟩
                omega
            · rintro (rfl | ⟨k, hk, rfl⟩)
              · omega
              · omega
          have hzero_notmem : (0 : ℕ) ∉ Finset.image (fun k : ℕ => k + 1) (Finset.range (P - 1)) := by
            simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨k, hk, hk0⟩
            omega
          rw [hsplit, Finset.sum_insert hzero_notmem, Finset.sum_image (by intro a ha b hb hab; dsimp at hab; omega)]
          simp only [if_pos rfl, if_true]; have hrest : (∑ x ∈ Finset.range (P - 1), (if x + 1 = 0 then (1 : ℝ) else 1 / (2 * min (((x + 1 : ℕ) : ℝ)) ((P : ℝ) - ((x + 1 : ℕ) : ℝ))))) ≤ ∑ x ∈ Finset.range (P - 1), ((1 : ℝ) / (((x + 1 : ℕ)) : ℝ) + 1 / ((P - (x + 1) : ℕ) : ℝ)) := by
                    apply Finset.sum_le_sum
                    intro x hx; have hxne : x + 1 ≠ 0 := by omega
                    rw [if_neg hxne]; have hxP : x + 1 < P := by
                      have := Finset.mem_range.mp hx; omega
                    have hpos1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + 1)
                    have hpos2 : (0 : ℝ) < ((P - (x + 1) : ℕ) : ℝ) := by
                      have : 0 < P - (x + 1) := by omega
                      exact_mod_cast this
                    by_cases hcase : x + 1 ≤ P - (x + 1)
                    · have hmin : min (x + 1) (P - (x + 1)) = x + 1 := min_eq_left hcase
                      have hminR : min ((x + 1 : ℕ) : ℝ) ((P : ℝ) - ((x + 1 : ℕ) : ℝ)) = ((x + 1 : ℕ) : ℝ) := by
                        rw [← Nat.cast_sub (by omega : x + 1 ≤ P), ← Nat.cast_min, hmin]
                      rw [hminR]; have hle : 1 / (2 * ((x + 1 : ℕ) : ℝ)) ≤ 1 / ((x + 1 : ℕ) : ℝ) := by
                        apply one_div_le_one_div_of_le hpos1
                        rw [Nat.cast_add, Nat.cast_one]; linarith
                      linarith [one_div_pos.mpr hpos2]
                    · have hgt : P - (x + 1) < x + 1 := by omega
                      have hmin : min (x + 1) (P - (x + 1)) = P - (x + 1) := min_eq_right (le_of_lt hgt); have hminR : min ((x + 1 : ℕ) : ℝ) ((P : ℝ) - ((x + 1 : ℕ) : ℝ)) = ((P - (x + 1) : ℕ) : ℝ) := by
                        rw [← Nat.cast_sub (by omega : x + 1 ≤ P), ← Nat.cast_min, hmin]
                      rw [hminR]; have hle : 1 / (2 * ((P - (x + 1) : ℕ) : ℝ)) ≤ 1 / ((P - (x + 1) : ℕ) : ℝ) := by
                        apply one_div_le_one_div_of_le hpos2
                        linarith
                      linarith [one_div_pos.mpr hpos1]
          have hsum1 : (∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ)) ≤ 1 + Real.log ((P - 1 : ℕ) : ℝ) := ppsPart_harmonic_range_le (P - 1) hP1; have hsum2 : (∑ x ∈ Finset.range (P - 1), (1 : ℝ) / ((P - (x + 1) : ℕ) : ℝ)) = ∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ) := by
                have h := Finset.sum_range_reflect (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (P - 1); rw [← h]; apply Finset.sum_congr rfl
                intro x hx; have hxlt : x + 1 < P := by have := Finset.mem_range.mp hx; omega
                have heq : P - (x + 1) = (P - 1) - 1 - x + 1 := by omega
                rw [heq]
          have hlogP : 1 ≤ Real.log (P : ℝ) := by
            rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < P))]
            have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
            linarith
          have hlogle : Real.log ((P - 1 : ℕ) : ℝ) ≤ Real.log (P : ℝ) := by
            apply Real.log_le_log (by exact_mod_cast (by omega : 0 < P - 1))
            exact_mod_cast (by omega : P - 1 ≤ P)
          have hstep : (∑ x ∈ Finset.range (P - 1), ((1 : ℝ) / (((x + 1 : ℕ)) : ℝ) + 1 / ((P - (x + 1) : ℕ) : ℝ))) ≤ (1 + Real.log ((P - 1 : ℕ) : ℝ)) + ∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ) := by
                rw [Finset.sum_add_distrib, hsum2]; exact add_le_add_left hsum1 _
          have : (1 : ℝ) + (∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ)) + ∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ) ≤ 1 + 2 * (1 + Real.log (P : ℝ)) := by
                have := hsum1; nlinarith
          have hfinal : 1 + (∑ x ∈ Finset.range (P - 1), ((1 : ℝ) / (((x + 1 : ℕ)) : ℝ) + 1 / ((P - (x + 1) : ℕ) : ℝ))) = 1 + (∑ x ∈ Finset.range (P - 1), (1 : ℝ) / (((x + 1 : ℕ)) : ℝ)) + ∑ x ∈ Finset.range (P - 1), (1 : ℝ) / ((P - (x + 1) : ℕ) : ℝ) := by
                  rw [Finset.sum_add_distrib]; ring
          have hb : 1 + ∑ x ∈ Finset.range (P - 1), ((1 : ℝ) / (((x + 1 : ℕ)) : ℝ) + 1 / ((P - (x + 1) : ℕ) : ℝ)) ≤ 1 + (1 + 2 * (1 + Real.log (P : ℝ))) := by
                rw [hfinal, hsum2]; nlinarith [hsum1, hlogle]
          refine (add_le_add_right hrest 1).trans ?_
          refine hb.trans ?_
          nlinarith [hlogP]
private lemma ppsPart_fourier_weight_bounds (P : ℕ) (hP : 3 ≤ P) (W : Finset ℕ)
    (hW : ∃ l u : ℕ, l ≤ u ∧ W = Finset.Icc l u ∧ u + 1 - l ≤ P - 1) : (∀ c ∈ Finset.range P, ‖(1 / ((P : ℂ))) * ∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ if c = 0 then 1 else 1 / (2 * (min c (P - c) : ℝ))) ∧ (∑ c ∈ Finset.range P, ‖(1 / ((P : ℂ))) * ∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖) ≤ 6 * Real.log (P : ℝ) := by
        classical
        obtain ⟨l, u, hlu, rfl, hlen⟩ := hW
        have hPpos : 0 < P := by omega
        have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
        have hcard : (Finset.Icc l u).card = u + 1 - l := by simp
        have hc0_bound : ‖(1 / ((P : ℂ))) * ∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ))‖ ≤ 1 := by
                have hsum : (∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ))) = ((u + 1 - l : ℕ) : ℂ) := by
                      simp only [Nat.cast_zero, mul_zero, zero_div, LeanLab.PNTPort.LargeSieve.e_zero]; rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
                rw [hsum, norm_mul]; have hnorm : ‖(1 / ((P : ℂ)))‖ = 1 / (P : ℝ) := by
                  rw [norm_div, norm_one, Complex.norm_natCast]
                rw [hnorm, Complex.norm_natCast]; have hle : ((u + 1 - l : ℕ) : ℝ) ≤ (P : ℝ) := by
                  exact_mod_cast (by omega : u + 1 - l ≤ P)
                calc (1 / (P : ℝ)) * ((u + 1 - l : ℕ) : ℝ) ≤ (1 / (P : ℝ)) * (P : ℝ) := by
                      apply mul_le_mul_of_nonneg_left hle (by positivity)
                  _ = 1 := by field_simp
        have hc_bound : ∀ c ∈ Finset.range P, c ≠ 0 → ‖(1 / ((P : ℂ))) * ∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ 1 / (2 * (min c (P - c) : ℝ)) := by
                intro c hc hcne; have hcpos : 0 < c := Nat.pos_of_ne_zero hcne; have hcP : c < P := Finset.mem_range.mp hc; have hsum_bd := ppsPart_fourier_interval_norm l (u + 1 - l) c P hPpos (by omega) hcpos hcP
                have hidx : l + (u + 1 - l) - 1 = u := by omega
                rw [hidx] at hsum_bd; have hnorm : ‖(1 / ((P : ℂ))) * ∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ = (1 / (P : ℝ)) * ‖∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ := by
                        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
                rw [hnorm]; have hdist := ppsPart_dist0_rat_eq c P hPpos hcpos hcP; have hdist' : LeanLab.PNTPort.LargeSieve.dist0 ((c : ℝ) / (P : ℝ)) = ((min c (P - c) : ℕ) : ℝ) / (P : ℝ) := by
                      rw [hdist, Nat.cast_min, Nat.cast_sub hcP.le]
                rw [hdist'] at hsum_bd; have hstep : (1 / (P : ℝ)) * ‖∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ (1 / (P : ℝ)) * (1 / (2 * (((min c (P - c) : ℕ) : ℝ) / (P : ℝ)))) := by
                      apply mul_le_mul_of_nonneg_left hsum_bd (by positivity)
                refine hstep.trans ?_
                have hmin : 0 < min c (P - c) := by omega
                have hminR : ((min c (P - c) : ℕ) : ℝ) = min (c : ℝ) ((P : ℝ) - (c : ℝ)) := by
                  rw [Nat.cast_min, Nat.cast_sub hcP.le]
                have hminposR : (0 : ℝ) < min (c : ℝ) ((P : ℝ) - (c : ℝ)) := by
                  rw [← hminR]; exact_mod_cast hmin
                have : (1 / (P : ℝ)) * (1 / (2 * (((min c (P - c) : ℕ) : ℝ) / (P : ℝ)))) = 1 / (2 * (min c (P - c) : ℝ)) := by
                      rw [hminR]; field_simp [ne_of_gt hPposR, ne_of_gt hminposR]
                rw [this]
        constructor
        · intro c hc
          by_cases hc0 : c = 0
          · subst c; simpa using hc0_bound
          · rw [if_neg hc0]; exact hc_bound c hc hc0
        ·
          have hsum_w := ppsPart_sum_fourier_w_le P hP
          calc ∑ c ∈ Finset.range P,
                ‖(1 / ((P : ℂ))) * ∑ j ∈ Finset.Icc l u, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ ∑ c ∈ Finset.range P, (if c = 0 then (1 : ℝ) else 1 / (2 * (min c (P - c) : ℝ))) := by
                    apply Finset.sum_le_sum
                    intro c hc; by_cases hc0 : c = 0
                    · subst c; simpa using hc0_bound
                    · rw [if_neg hc0]; exact hc_bound c hc hc0
            _ ≤ 6 * Real.log (P : ℝ) := hsum_w
private lemma ppsPart_swap_fchi_c {α : Type*} [AddCommMonoid α]
    (Blk : Finset ℕ) (prim : (f : ℕ) → Finset (DirichletCharacter ℂ f)) (K : Finset ℕ)
    (F : (f : ℕ) → DirichletCharacter ℂ f → ℕ → α) : (∑ f ∈ Blk, ∑ χ ∈ prim f, ∑ cidx ∈ K, F f χ cidx) = ∑ cidx ∈ K, ∑ f ∈ Blk, ∑ χ ∈ prim f, F f χ cidx := by
        calc (∑ f ∈ Blk, ∑ χ ∈ prim f, ∑ cidx ∈ K, F f χ cidx)
            = ∑ f ∈ Blk, ∑ cidx ∈ K, ∑ χ ∈ prim f, F f χ cidx := by
              apply Finset.sum_congr rfl; intro f hf
              exact Finset.sum_comm
          _ = ∑ cidx ∈ K, ∑ f ∈ Blk, ∑ χ ∈ prim f, F f χ cidx := Finset.sum_comm
private lemma ppsPart_fourier_cs (s : Finset ℕ) (a b : ℕ → ℂ) : ‖∑ c ∈ s, a c * b c‖ ^ 2 ≤ (∑ c ∈ s, ‖a c‖) * (∑ c ∈ s, ‖a c‖ * ‖b c‖ ^ 2) := by
        classical
        have h1 : ‖∑ c ∈ s, a c * b c‖ ≤ ∑ c ∈ s, ‖a c‖ * ‖b c‖ := by
          simpa [norm_mul] using norm_sum_le s (fun c => a c * b c)
        have h2 : (∑ c ∈ s, ‖a c‖ * ‖b c‖) ^ 2 ≤ (∑ c ∈ s, ‖a c‖) * (∑ c ∈ s, ‖a c‖ * ‖b c‖ ^ 2) := by
              have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x * Real.sqrt x = x := fun x hx => Real.mul_self_sqrt hx; have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun c => Real.sqrt (‖a c‖))
                (fun c => Real.sqrt (‖a c‖) * ‖b c‖)
              have hleft : ∑ c ∈ s, Real.sqrt (‖a c‖) * (Real.sqrt (‖a c‖) * ‖b c‖) = ∑ c ∈ s, ‖a c‖ * ‖b c‖ := by
                    apply Finset.sum_congr rfl; intro c hc
                    rw [← mul_assoc, hsq _ (norm_nonneg _)]
              have hright1 : ∑ c ∈ s, (Real.sqrt (‖a c‖)) ^ 2 = ∑ c ∈ s, ‖a c‖ := by
                apply Finset.sum_congr rfl; intro c hc
                rw [sq, hsq _ (norm_nonneg _)]
              have hright2 : ∑ c ∈ s, (Real.sqrt (‖a c‖) * ‖b c‖) ^ 2 = ∑ c ∈ s, ‖a c‖ * ‖b c‖ ^ 2 := by
                    apply Finset.sum_congr rfl; intro c hc
                    rw [mul_pow, sq, hsq _ (norm_nonneg _)]
              rw [hleft, hright1, hright2] at h; exact h
        calc ‖∑ c ∈ s, a c * b c‖ ^ 2 ≤ (∑ c ∈ s, ‖a c‖ * ‖b c‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := h2
private lemma ppsPart_window_Icc_or_empty (a M0 : ℕ) (z h : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) : (Finset.Ioc a (a + M0)).filter (fun m : ℕ => z < (m : ℝ) ∧ (m : ℝ) ≤ z + h) = ∅ ∨ ∃ l u : ℕ, l ≤ u ∧ (Finset.Ioc a (a + M0)).filter (fun m : ℕ => z < (m : ℝ) ∧ (m : ℝ) ≤ z + h) = Finset.Icc l u ∧ u + 1 - l ≤ M0 := by
            classical
            have hlt_iff : ∀ m : ℕ, z < (m : ℝ) ↔ ⌊z⌋₊ < m := by
              intro m; constructor
              · intro h
                have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz; have h2 : (⌊z⌋₊ : ℝ) < (m : ℝ) := lt_of_le_of_lt h1 h; exact_mod_cast h2
              · intro h
                have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌊z⌋₊ + 1 ≤ m)
                have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z; linarith
            have hle_iff : ∀ m : ℕ, (m : ℝ) ≤ z + h ↔ m ≤ ⌊z + h⌋₊ := by
              intro m; exact (Nat.le_floor_iff (by linarith)).symm
            set l : ℕ := max (a + 1) (⌊z⌋₊ + 1) with hl
            set u : ℕ := min (a + M0) ⌊z + h⌋₊ with hu
            have hWeq : (Finset.Ioc a (a + M0)).filter (fun m : ℕ => z < (m : ℝ) ∧ (m : ℝ) ≤ z + h) = Finset.Icc l u := by
                  ext m
                  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, hl, hu]; constructor
                  · rintro ⟨⟨ham, hma⟩, hzm, hmh⟩
                    have h1 : ⌊z⌋₊ < m := (hlt_iff m).mp hzm; have h2 : m ≤ ⌊z + h⌋₊ := (hle_iff m).mp hmh; exact ⟨max_le (by omega) (by omega), le_min (by omega) (by omega)⟩
                  · rintro ⟨h1, h2⟩
                    have h3 : a + 1 ≤ m := le_trans (le_max_left _ _) h1; have h4 : ⌊z⌋₊ + 1 ≤ m := le_trans (le_max_right _ _) h1; have h5 : m ≤ a + M0 := le_trans h2 (min_le_left _ _); have h6 : m ≤ ⌊z + h⌋₊ := le_trans h2 (min_le_right _ _); exact ⟨⟨by omega, by omega⟩, (hlt_iff m).mpr (by omega), (hle_iff m).mpr h6⟩
            by_cases hlu : l ≤ u
            · right
              refine ⟨l, u, hlu, hWeq, ?_⟩
              have hl1 : a + 1 ≤ l := le_max_left _ _; have hu1 : u ≤ a + M0 := le_trans (min_le_left _ _) (le_refl _); omega
            · left
              rw [hWeq]; exact Finset.Icc_eq_empty (by omega)
private lemma ppsPart_fourier_weight_pointwise (P : ℕ) (hP : 3 ≤ P) (W : Finset ℕ)
    (hW : W = ∅ ∨ ∃ l u : ℕ, l ≤ u ∧ W = Finset.Icc l u ∧ u + 1 - l ≤ P - 1) : (∀ c ∈ Finset.range P, ‖(1 / ((P : ℂ))) * ∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖ ≤ if c = 0 then 1 else 1 / (2 * (min c (P - c) : ℝ))) ∧ (∑ c ∈ Finset.range P, ‖(1 / ((P : ℂ))) * ∑ j ∈ W, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (c : ℝ) / (P : ℝ))‖) ≤ 6 * Real.log (P : ℝ) := by
        rcases hW with rfl | hWint
        · constructor
          · intro c hc
            simp only [Finset.sum_empty, mul_zero, norm_zero]; by_cases hc0 : c = 0
            · simp [hc0]
            · rw [if_neg hc0]
              have hcP : c < P := Finset.mem_range.mp hc; have hmin : 0 < min c (P - c) := by omega
              have hminR : (0 : ℝ) < min (c : ℝ) ((P : ℝ) - (c : ℝ)) := by
                rw [← Nat.cast_sub (by omega : c ≤ P), ← Nat.cast_min]
                exact_mod_cast hmin
              exact div_nonneg zero_le_one (by linarith)
          · simp only [Finset.sum_empty, mul_zero, norm_zero, Finset.sum_const_zero]
            have hlog : 1 ≤ Real.log (P : ℝ) := by
              rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < P))]
              have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
              linarith
            linarith
        · exact ppsPart_fourier_weight_bounds P hP W hWint
private lemma ppsPart_window_cell_bounds
    (x θ z h : ℝ) (hx : 3 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hz1 : x / 2 < z) (hz2 : z ≤ x) (hh0 : 0 ≤ h) (hh : h ≤ x ^ θ) : let M0 : ℕ := ⌊x ^ θ⌋₊ + 1
    let Mmax : ℕ := ⌊2 * x⌋₊
    let k0 : ℕ := ⌊z⌋₊ / M0
    ∀ m : ℕ, z < (m : ℝ) → (m : ℝ) ≤ z + h → m ≤ Mmax ∧ k0 * M0 < m ∧ m ≤ (k0 + 2) * M0 := by
        classical
        intro M0 Mmax k0 m hzm hmh; have hxpos : 0 < x := by linarith
        have hx1 : (1 : ℝ) ≤ x := by linarith
        have hxθ_lt : x ^ θ < (M0 : ℝ) := by
          have h := Nat.lt_floor_add_one (x ^ θ); simpa [M0] using h
        have hM0pos : 0 < M0 := by
          have hxθ1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow hx1 hθ0.le; have hfl1 : 1 ≤ ⌊x ^ θ⌋₊ := Nat.le_floor (by simpa using hxθ1)
          have hM0eq : M0 = ⌊x ^ θ⌋₊ + 1 := rfl; omega
        have hz0 : 0 ≤ z := by linarith
        have hqle : k0 * M0 ≤ ⌊z⌋₊ := by
          rw [show k0 = ⌊z⌋₊ / M0 from rfl]; exact Nat.div_mul_le_self _ _
        have hqadd : ⌊z⌋₊ < k0 * M0 + M0 := by
          have h := Nat.lt_div_mul_add (a := ⌊z⌋₊) (b := M0) hM0pos; rw [show ⌊z⌋₊ / M0 = k0 from rfl] at h; exact h
        have hz_lt : z < ((k0 + 1) * M0 : ℝ) := by
          have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z; have h2 : (⌊z⌋₊ : ℝ) + 1 ≤ ((k0 + 1) * M0 : ℝ) := by
            have h3 : (k0 + 1) * M0 = k0 * M0 + M0 := by ring
            exact_mod_cast (by omega : ⌊z⌋₊ + 1 ≤ (k0 + 1) * M0)
          linarith
        have hzfloor_lt_m : ⌊z⌋₊ < m := by
          have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz0; have h2 : (⌊z⌋₊ : ℝ) < (m : ℝ) := lt_of_le_of_lt h1 hzm; exact_mod_cast h2
        refine ⟨?_, ?_, ?_⟩
        · have hxθ_le : x ^ θ ≤ x := by
            have := Real.rpow_le_rpow_of_exponent_le hx1 hθ1; simpa using this
          have hmle2x : (m : ℝ) ≤ 2 * x := by linarith
          rw [show Mmax = ⌊2 * x⌋₊ from rfl]; exact Nat.le_floor hmle2x
        · exact lt_of_le_of_lt hqle hzfloor_lt_m
        · have hlt : (m : ℝ) < ((k0 + 2) * M0 : ℝ) := by
            have hzlt : z + h < ((k0 + 1) * M0 : ℝ) + (M0 : ℝ) := by
              have hM0posR : (0 : ℝ) < M0 := by exact_mod_cast hM0pos
              linarith
            have hcast : ((k0 + 1) * M0 : ℕ) + M0 = (k0 + 2) * M0 := by ring
            have hcastR : ((k0 + 1) * M0 : ℝ) + (M0 : ℝ) = ((k0 + 2) * M0 : ℝ) := by
              exact_mod_cast hcast
            linarith
          have hmle : (m : ℝ) ≤ ((k0 + 2) * M0 : ℝ) := le_of_lt hlt; exact_mod_cast hmle
private lemma ppsPart_cell_fourier_l2
    (x θ : ℝ) (hx : 3 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (Q : ℕ) (hQ : 1 ≤ Q) (Blk : Finset ℕ)
    (hBlk : ∀ f ∈ Blk, 1 ≤ f ∧ f ≤ Q)
    (M0 k : ℕ) (hM0 : 2 ≤ M0)
    (c : ℕ → ℂ)
    (Z Hf : (f : ℕ) → DirichletCharacter ℂ f → ℝ)
    (hZ1 : ∀ f χ, x / 2 < Z f χ) (hZ2 : ∀ f χ, Z f χ ≤ x)
    (hH0 : ∀ f χ, 0 ≤ Hf f χ) (hH1 : ∀ f χ, Hf f χ ≤ x ^ θ) : (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ m ∈ (Finset.Ioc (k * M0) (k * M0 + M0)).filter (fun m : ℕ => Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ), c m * χ (m : ZMod f)‖ ^ 2) ≤ 64 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), ‖c m‖ ^ 2) := by
              classical
              set P : ℕ := M0 + 1 with hPdef
              have hP3 : 3 ≤ P := by omega
              have hPpos : 0 < P := by omega
              have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
              have hlogP1 : (1 : ℝ) ≤ Real.log (P : ℝ) := by
                rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < P))]
                have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; have hP3R : (3 : ℝ) ≤ P := by exact_mod_cast hP3
                linarith
              let cell : Finset ℕ := Finset.Ioc (k * M0) (k * M0 + M0)
              let W : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ := fun f χ => cell.filter (fun m : ℕ => Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ)
              let beta : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ cidx => (1 / ((P : ℂ))) * ∑ j ∈ W f χ, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (cidx : ℝ) / (P : ℝ))
              let Sc : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ cidx => ∑ m ∈ cell, c m * χ (m : ZMod f) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (cidx : ℝ) / (P : ℝ))
              have hWsub : ∀ f χ, W f χ ⊆ cell := by
                intro f χ; exact Finset.filter_subset _ _
              have hWform : ∀ f χ, W f χ = ∅ ∨ ∃ l u : ℕ, l ≤ u ∧ W f χ = Finset.Icc l u ∧ u + 1 - l ≤ P - 1 := by
                    intro f χ; have hz0 : 0 ≤ Z f χ := by linarith [hZ1 f χ]
                    have hh0 : 0 ≤ Hf f χ := hH0 f χ; have h := ppsPart_window_Icc_or_empty (k * M0) M0 (Z f χ) (Hf f χ) hz0 hh0; simpa [W, cell, P, hPdef] using h
              have hfourier : ∀ f χ, (∑ m ∈ W f χ, c m * χ (m : ZMod f)) = ∑ cidx ∈ Finset.range P, beta f χ cidx * Sc f χ cidx := by
                      intro f χ; have h := ppsPart_fourier_window_eq (k * M0) M0 (by omega) (fun m => c m * χ (m : ZMod f))
                        (W f χ) (hWsub f χ)
                      change (∑ m ∈ W f χ, c m * χ (m : ZMod f)) = (1 / ((P : ℂ))) * ∑ cidx ∈ Finset.range P, (∑ j ∈ W f χ, LeanLab.PNTPort.LargeSieve.e (-(j : ℝ) * (cidx : ℝ) / (P : ℝ))) * (∑ m ∈ cell, (c m * χ (m : ZMod f)) * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (cidx : ℝ) / (P : ℝ))) at h; rw [h]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
                      intro cidx hcidx; simp only [beta, Sc]; ring
              have hbeta_bounds : ∀ f χ, (∀ cidx ∈ Finset.range P, ‖beta f χ cidx‖ ≤ if cidx = 0 then 1 else 1 / (2 * (min cidx (P - cidx) : ℝ))) ∧ (∑ cidx ∈ Finset.range P, ‖beta f χ cidx‖) ≤ 6 * Real.log (P : ℝ) := by
                    intro f χ; exact ppsPart_fourier_weight_pointwise P hP3 (W f χ) (hWform f χ)
              have hterm : ∀ f ∈ Blk, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
                  (fun χ => χ.IsPrimitive), ‖∑ m ∈ W f χ, c m * χ (m : ZMod f)‖ ^ 2 ≤ 6 * Real.log (P : ℝ) * ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * ‖Sc f χ cidx‖ ^ 2 := by
                              intro f hf χ hχ; have hcs := ppsPart_fourier_cs (Finset.range P) (beta f χ) (Sc f χ); rw [← hfourier f χ] at hcs; refine hcs.trans ?_
                              have hbb := hbeta_bounds f χ; have h1 : (∑ cidx ∈ Finset.range P, ‖beta f χ cidx‖) ≤ 6 * Real.log (P : ℝ) := hbb.2; have h2 : (∑ cidx ∈ Finset.range P, ‖beta f χ cidx‖ * ‖Sc f χ cidx‖ ^ 2) ≤ ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * ‖Sc f χ cidx‖ ^ 2 := by
                                          apply Finset.sum_le_sum
                                          intro cidx hcidx; have hle := hbb.1 cidx hcidx; have hnonneg : 0 ≤ ‖Sc f χ cidx‖ ^ 2 := sq_nonneg _; exact mul_le_mul_of_nonneg_right hle hnonneg
                              have hsum_nonneg : 0 ≤ ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * ‖Sc f χ cidx‖ ^ 2 := by
                                      apply Finset.sum_nonneg; intro cidx hcidx
                                      split_ifs with h0
                                      · positivity
                                      · have hcP : cidx < P := Finset.mem_range.mp hcidx
                                        have hmin : 0 < min cidx (P - cidx) := by omega
                                        have hminR : (0 : ℝ) < min (cidx : ℝ) ((P : ℝ) - (cidx : ℝ)) := by
                                          rw [← Nat.cast_sub (by omega : cidx ≤ P), ← Nat.cast_min]
                                          exact_mod_cast hmin
                                        exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _)
                              exact mul_le_mul h1 h2 (by positivity) (by positivity)
              have hcellbound : ∀ cidx ∈ Finset.range P, (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖Sc f χ cidx‖ ^ 2) ≤ ((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2 := by
                        intro cidx hcidx; let c' : ℕ → ℂ := fun m => c m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (cidx : ℝ) / (P : ℝ))
                        have h := ppsPart_blk_sieve Q hQ c' (k * M0) M0 Blk hBlk; have hSc_eq : ∀ f χ, Sc f χ cidx = ∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), c' m * χ (m : ZMod f) := by
                              intro f χ; simp only [Sc, c', cell]; apply Finset.sum_congr rfl; intro m hm
                              ring
                        have hnorm : (∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), ‖c' m‖ ^ 2) = ∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), ‖c m‖ ^ 2 := by
                              apply Finset.sum_congr rfl; intro m hm
                              simp only [c', norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one]
                        have heq : (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖Sc f χ cidx‖ ^ 2) = ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
                              (fun χ => χ.IsPrimitive), ‖∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), c' m * χ (m : ZMod f)‖ ^ 2 := by
                                apply Finset.sum_congr rfl; intro f hf
                                apply Finset.sum_congr rfl; intro χ hχ
                                rw [hSc_eq f χ]
                        rw [heq, ← hnorm]; exact h
              calc (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                    ‖∑ m ∈ cell.filter (fun m : ℕ => Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ), c m * χ (m : ZMod f)‖ ^ 2) = ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ m ∈ W f χ, c m * χ (m : ZMod f)‖ ^ 2 := by rfl
                _ ≤ ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), 6 * Real.log (P : ℝ) * ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * ‖Sc f χ cidx‖ ^ 2 := by
                              apply Finset.sum_le_sum; intro f hf
                              apply Finset.sum_le_sum; intro χ hχ
                              exact hterm f hf χ hχ
                _ = 6 * Real.log (P : ℝ) * ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖Sc f χ cidx‖ ^ 2) := by
                            rw [Finset.mul_sum]
                            simp_rw [Finset.mul_sum]
                            exact ppsPart_swap_fchi_c Blk
                              (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive))
                              (Finset.range P)
                              (fun f χ cidx => 6 * Real.log (P : ℝ) * ((if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * ‖Sc f χ cidx‖ ^ 2))
                _ ≤ 6 * Real.log (P : ℝ) * ∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) := by
                          apply mul_le_mul_of_nonneg_left _ (by linarith)
                          apply Finset.sum_le_sum
                          intro cidx hcidx; have hw0 : 0 ≤ (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ))) := by
                                split_ifs with h0
                                · norm_num
                                · have hcP : cidx < P := Finset.mem_range.mp hcidx
                                  have hmin : 0 < min cidx (P - cidx) := by omega
                                  have hminR : (0 : ℝ) < min (cidx : ℝ) ((P : ℝ) - (cidx : ℝ)) := by
                                    rw [← Nat.cast_sub (by omega : cidx ≤ P), ← Nat.cast_min]
                                    exact_mod_cast hmin
                                  exact div_nonneg zero_le_one (by linarith)
                          exact mul_le_mul_of_nonneg_left (hcellbound cidx hcidx) hw0
                _ = 6 * Real.log (P : ℝ) * (∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ)))) * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) := by
                        rw [Finset.mul_sum]
                        conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                _ ≤ 64 * (Real.log (P : ℝ)) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) := by
                        have hsumw := ppsPart_sum_fourier_w_le P hP3
                        calc 6 * Real.log (P : ℝ) *
                              (∑ cidx ∈ Finset.range P, (if cidx = 0 then (1 : ℝ) else 1 / (2 * (min cidx (P - cidx) : ℝ)))) * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) ≤ 6 * Real.log (P : ℝ) * (6 * Real.log (P : ℝ)) * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) := by
                                apply mul_le_mul_of_nonneg_right _ (by positivity)
                                apply mul_le_mul_of_nonneg_left hsumw (by linarith [hlogP1])
                            _ ≤ 64 * (Real.log (P : ℝ)) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) := by
                                have hpos : 0 ≤ (Real.log (P : ℝ)) ^ 2 := sq_nonneg _; have hconst : 6 * Real.log (P : ℝ) * (6 * Real.log (P : ℝ)) ≤ 64 * (Real.log (P : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.log (P : ℝ)), hlogP1]
                                have hmul := mul_le_mul_of_nonneg_right hconst
                                  (show 0 ≤ (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell, ‖c m‖ ^ 2) by positivity)
                                exact hmul
private lemma ppsPart_cells_disjoint (M0 : ℕ) {k k' : ℕ} (hne : k ≠ k') : Disjoint (Finset.Ioc (k * M0) (k * M0 + M0))
      (Finset.Ioc (k' * M0) (k' * M0 + M0)) := by
        rw [Finset.disjoint_left]; intro m hm hm'; simp only [Finset.mem_Ioc] at hm hm'; rcases lt_or_gt_of_ne hne with hkk | hkk
        · have h1 : k + 1 ≤ k' := by omega
          have h2 : (k + 1) * M0 ≤ k' * M0 := Nat.mul_le_mul_right M0 h1; have h3 : (k + 1) * M0 = k * M0 + M0 := by ring
          omega
        · have h1 : k' + 1 ≤ k := by omega
          have h2 : (k' + 1) * M0 ≤ k * M0 := Nat.mul_le_mul_right M0 h1; have h3 : (k' + 1) * M0 = k' * M0 + M0 := by ring
          omega
private lemma ppsPart_mem_cells (Mmax M0 m : ℕ) (hM0 : 0 < M0)
    (hm1 : 1 ≤ m) (hmM : m ≤ Mmax) : ∃ k ∈ Finset.range (Mmax / M0 + 1), m ∈ Finset.Ioc (k * M0) (k * M0 + M0) := by
      classical
      set k : ℕ := (m - 1) / M0 with hk
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hdiv : (m - 1) / M0 ≤ (Mmax - 1) / M0 := by
          apply Nat.div_le_div_right
          omega
        have hle : (Mmax - 1) / M0 ≤ Mmax / M0 := by
          apply Nat.div_le_div_right
          omega
        omega
      · simp only [Finset.mem_Ioc]
        have hlt : k * M0 ≤ m - 1 := Nat.div_mul_le_self _ _; have hlt2 : m - 1 < k * M0 + M0 := by
          have h := Nat.lt_div_mul_add (a := m - 1) (b := M0) hM0; rw [show (m - 1) / M0 = k from rfl] at h; exact h
        omega
private lemma ppsPart_sum_cells_eq {α : Type*} [AddCommMonoid α]
    (Mmax M0 : ℕ) (hM0 : 0 < M0) (f : ℕ → α)
    (hf0 : ∀ m, Mmax < m → f m = 0) : ∑ k ∈ Finset.range (Mmax / M0 + 1), ∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), f m = ∑ m ∈ Finset.Icc 1 Mmax, f m := by
        classical
        set K : ℕ := Mmax / M0 + 1 with hK
        have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
            (fun k => Finset.Ioc (k * M0) (k * M0 + M0)) := by
              intro k hk k' hk' hne; exact ppsPart_cells_disjoint M0 hne
        have hunion : (Finset.range K).biUnion (fun k => Finset.Ioc (k * M0) (k * M0 + M0)) = Finset.Icc 1 (K * M0) := by
              ext m
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]; constructor
              · rintro ⟨k, hk, hmk⟩
                simp only [Finset.mem_Ioc] at hmk; constructor
                · have hk0 : 0 ≤ k := Nat.zero_le k
                  nlinarith [Nat.mul_le_mul_right M0 (show k + 1 ≤ K by omega)]
                · have hk1 : k + 1 ≤ K := by omega
                  have := Nat.mul_le_mul_right M0 hk1; have h3 : (k + 1) * M0 = k * M0 + M0 := by ring
                  omega
              · rintro ⟨hm1, hmK⟩
                refine ⟨(m - 1) / M0, ?_, ?_⟩
                · rw [hK]
                  rw [Nat.div_lt_iff_lt_mul hM0]; have h3 : (Mmax / M0 + 1) * M0 = Mmax / M0 * M0 + M0 := by ring
                  have h := Nat.div_add_mod Mmax M0; have hmod : Mmax % M0 < M0 := Nat.mod_lt Mmax hM0; have hlt : m - 1 < (Mmax / M0 + 1) * M0 := by rw [← hK]; omega
                  linarith
                · simp only [Finset.mem_Ioc]
                  have hlt : ((m - 1) / M0) * M0 ≤ m - 1 := Nat.div_mul_le_self _ _; have hlt2 : m - 1 < ((m - 1) / M0) * M0 + M0 := by
                    have h := Nat.lt_div_mul_add (a := m - 1) (b := M0) hM0; rw [show (m - 1) / M0 = (m - 1) / M0 from rfl] at h; exact h
                  omega
        have hsum_bi : ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Ioc (k * M0) (k * M0 + M0), f m = ∑ m ∈ (Finset.range K).biUnion (fun k => Finset.Ioc (k * M0) (k * M0 + M0)), f m := by
              rw [Finset.sum_biUnion hdisj]
        rw [hsum_bi, hunion]; have hKM : Mmax < K * M0 := by
          have h := Nat.div_add_mod Mmax M0; have hmod : Mmax % M0 < M0 := Nat.mod_lt Mmax hM0; rw [hK]; have h2 : (Mmax / M0 + 1) * M0 = Mmax / M0 * M0 + M0 := by ring
          linarith
        have hsub : Finset.Icc 1 Mmax ⊆ Finset.Icc 1 (K * M0) := by
          intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        rw [Finset.sum_subset hsub]
        · intro m hm hmnot
          apply hf0
          simp only [Finset.mem_Icc] at hm hmnot; omega
private lemma ppsPart_norm_sum_sq_le_two (K k0 : ℕ) (a : ℕ → ℂ)
    (h : ∀ k ∈ Finset.range K, k ≠ k0 → k ≠ k0 + 1 → a k = 0) : ‖∑ k ∈ Finset.range K, a k‖ ^ 2 ≤ 2 * ∑ k ∈ Finset.range K, ‖a k‖ ^ 2 := by
      classical
      set S : Finset ℕ := (Finset.range K).filter (fun k => a k ≠ 0) with hS
      have hsum_eq : ∑ k ∈ Finset.range K, a k = ∑ k ∈ S, a k := by
        rw [hS, Finset.sum_filter]; apply Finset.sum_congr rfl
        intro k hk; by_cases hk0 : a k = 0
        · simp [hk0]
        · simp [hk0]
      have hSsub : S ⊆ {k0, k0 + 1} := by
        intro k hk; simp only [hS, Finset.mem_filter, Finset.mem_range] at hk; by_cases h1 : k = k0
        · simp [h1]
        · by_cases h2 : k = k0 + 1
          · simp [h2]
          · exfalso; exact hk.2 (h k (Finset.mem_range.mpr hk.1) h1 h2)
      have hScard : S.card ≤ 2 := by
        have := Finset.card_le_card hSsub; simpa using this
      have hnorm : ‖∑ k ∈ S, a k‖ ≤ ∑ k ∈ S, ‖a k‖ := norm_sum_le S a; have hCS : (∑ k ∈ S, ‖a k‖) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖a k‖ ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : ℕ => (1 : ℝ)) (fun k => ‖a k‖); simpa using this
      have hsquare : ‖∑ k ∈ S, a k‖ ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖a k‖ ^ 2 := by
        calc ‖∑ k ∈ S, a k‖ ^ 2 ≤ (∑ k ∈ S, ‖a k‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ ≤ (S.card : ℝ) * ∑ k ∈ S, ‖a k‖ ^ 2 := hCS
      have hScardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
      have hSsum_le : ∑ k ∈ S, ‖a k‖ ^ 2 ≤ ∑ k ∈ Finset.range K, ‖a k‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; exact (Finset.mem_filter.mp hk).1
        · intro k hk hkS; positivity
      have hsum_sq_nonneg : 0 ≤ ∑ k ∈ S, ‖a k‖ ^ 2 := by positivity
      have h1 : ‖∑ k ∈ S, a k‖ ^ 2 ≤ 2 * ∑ k ∈ S, ‖a k‖ ^ 2 := by
        calc ‖∑ k ∈ S, a k‖ ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖a k‖ ^ 2 := hsquare
          _ ≤ 2 * ∑ k ∈ S, ‖a k‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right hScardR hsum_sq_nonneg
      rw [hsum_eq]; exact h1.trans (by
        have := mul_le_mul_of_nonneg_left hSsum_le (by norm_num : (0 : ℝ) ≤ 2)
        linarith)
private lemma ppsPart_window_l2_global
    (x θ : ℝ) (hx : 3 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (Q : ℕ) (hQ : 1 ≤ Q) (Blk : Finset ℕ)
    (hBlk : ∀ f ∈ Blk, 1 ≤ f ∧ f ≤ Q)
    (Mmax M0 : ℕ) (hMmax : Mmax = ⌊2 * x⌋₊) (hM0eq : M0 = ⌊x ^ θ⌋₊ + 1)
    (c : ℕ → ℂ) (hcsupp : ∀ m, Mmax < m → c m = 0)
    (Z Hf : (f : ℕ) → DirichletCharacter ℂ f → ℝ)
    (hZ1 : ∀ f χ, x / 2 < Z f χ) (hZ2 : ∀ f χ, Z f χ ≤ x)
    (hH0 : ∀ f χ, 0 ≤ Hf f χ) (hH1 : ∀ f χ, Hf f χ ≤ x ^ θ) : (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)‖ ^ 2) ≤ 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 Mmax, ‖c m‖ ^ 2) := by
            classical
            set K0 : ℕ := Mmax / M0 + 1 with hK0
            have hM0pos : 0 < M0 := by
              rw [hM0eq]; have hxθ1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow (by linarith) hθ0.le
              have hfl : 1 ≤ ⌊x ^ θ⌋₊ := Nat.le_floor (by simpa using hxθ1)
              omega
            let cell : ℕ → Finset ℕ := fun k => Finset.Ioc (k * M0) (k * M0 + M0)
            let A : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ k => ∑ m ∈ (cell k).filter (fun m : ℕ => Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ), c m * χ (m : ZMod f)
            have hBsum : ∀ f χ, (∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)) = ∑ k ∈ Finset.range K0, A f χ k := by
                    intro f χ; have hf0 : ∀ m, Mmax < m → c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0) = 0 := by
                            intro m hmM; rw [hcsupp m hmM]; ring
                    have h := ppsPart_sum_cells_eq Mmax M0 hM0pos
                      (fun m => c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)) hf0
                    calc (∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) *
                          (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)) = ∑ k ∈ Finset.range K0, ∑ m ∈ cell k, c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0) := h.symm
                      _ = ∑ k ∈ Finset.range K0, A f χ k := by
                          apply Finset.sum_congr rfl
                          intro k hk; simp only [A, cell]; rw [Finset.sum_filter]; apply Finset.sum_congr rfl
                          intro m hm; by_cases hwin : Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ
                          · simp [hwin]
                          · simp [hwin]
            have hzero_cells : ∀ f χ, ∀ k ∈ Finset.range K0, k ≠ ⌊Z f χ⌋₊ / M0 → k ≠ ⌊Z f χ⌋₊ / M0 + 1 → A f χ k = 0 := by
                  intro f χ k hk hk0 hk1; simp only [A, cell]; apply Finset.sum_eq_zero
                  intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm; obtain ⟨⟨hmk1, hmk2⟩, hwin⟩ := hm
                  have hb := ppsPart_window_cell_bounds x θ (Z f χ) (Hf f χ) hx hθ0 hθ1
                    (hZ1 f χ) (hZ2 f χ) (hH0 f χ) (hH1 f χ) m hwin.1 hwin.2
                  rw [← hMmax, ← hM0eq] at hb; rcases hb with ⟨_, hk0m, hmk0⟩
                  exfalso
                  rcases le_or_gt k (⌊Z f χ⌋₊ / M0) with hkle | hkgt
                  · have h1 : k + 1 ≤ ⌊Z f χ⌋₊ / M0 := by omega
                    have h2 : (k + 1) * M0 ≤ (⌊Z f χ⌋₊ / M0) * M0 := Nat.mul_le_mul_right M0 h1; have h3 : (k + 1) * M0 = k * M0 + M0 := by ring
                    omega
                  · rcases eq_or_lt_of_le (by omega : ⌊Z f χ⌋₊ / M0 + 1 ≤ k) with heq | hlt
                    · exact hk1 heq.symm
                    · have h2 : (⌊Z f χ⌋₊ / M0 + 2) * M0 ≤ k * M0 := by
                        apply Nat.mul_le_mul_right
                        omega
                      have h3 : (⌊Z f χ⌋₊ / M0 + 2) * M0 = (⌊Z f χ⌋₊ / M0) * M0 + 2 * M0 := by ring
                      nlinarith [hM0pos]
            have hterm : ∀ f ∈ Blk, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
                (fun χ => χ.IsPrimitive), ‖∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)‖ ^ 2 ≤ 2 * ∑ k ∈ Finset.range K0, ‖A f χ k‖ ^ 2 := by
                    intro f hf χ hχ; rw [hBsum f χ]; exact ppsPart_norm_sum_sq_le_two K0 (⌊Z f χ⌋₊ / M0) (A f χ)
                      (hzero_cells f χ)
            have hcellbound : ∀ k ∈ Finset.range K0, (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖A f χ k‖ ^ 2) ≤ 64 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell k, ‖c m‖ ^ 2) := by
                          intro k hk; have hM02 : 2 ≤ M0 := by
                            rw [hM0eq]; have hxθ1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow (by linarith) hθ0.le
                            have hfl1 : 1 ≤ ⌊x ^ θ⌋₊ := Nat.le_floor (by simpa using hxθ1)
                            omega
                          have h := ppsPart_cell_fourier_l2 x θ hx hθ0 hθ1 Q hQ Blk hBlk M0 k hM02 c Z Hf
                            hZ1 hZ2 hH0 hH1
                          simpa [A, cell] using h
            calc (∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                  ‖∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + Hf f χ then (1 : ℂ) else 0)‖ ^ 2) ≤ ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), 2 * ∑ k ∈ Finset.range K0, ‖A f χ k‖ ^ 2 := by
                      apply Finset.sum_le_sum; intro f hf
                      apply Finset.sum_le_sum; intro χ hχ
                      exact hterm f hf χ hχ
              _ = 2 * ∑ k ∈ Finset.range K0, ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
                      (fun χ => χ.IsPrimitive), ‖A f χ k‖ ^ 2 := by
                        rw [Finset.mul_sum]
                        simp_rw [Finset.mul_sum]
                        exact ppsPart_swap_fchi_c Blk
                          (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive))
                          (Finset.range K0) (fun f χ k => 2 * ‖A f χ k‖ ^ 2)
              _ ≤ 2 * ∑ k ∈ Finset.range K0, (64 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ cell k, ‖c m‖ ^ 2)) := by
                        apply mul_le_mul_of_nonneg_left _ (by norm_num)
                        apply Finset.sum_le_sum
                        intro k hk; exact hcellbound k hk
              _ = 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ k ∈ Finset.range K0, ∑ m ∈ cell k, ‖c m‖ ^ 2) := by
                      rw [Finset.mul_sum]
                      simp_rw [← Finset.mul_sum]
                      ring
              _ ≤ 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 Mmax, ‖c m‖ ^ 2) := by
                      have hsumcells := ppsPart_sum_cells_eq (α := ℝ) Mmax M0 hM0pos
                        (fun m => ‖c m‖ ^ 2) (fun m hm => by
                          rw [hcsupp m hm]; norm_num)
                      rw [hsumcells]
private lemma ppsPart_energy_R
    (x : ℝ) (hx : 3 ≤ x) (Mmax : ℕ) (hMmax : Mmax = ⌊2 * x⌋₊)
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hτ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * x → (m.divisors.card : ℝ) ≤ x ^ δ)
    (R : Finset (ℕ × ℕ))
    (hRpos : ∀ p ∈ R, 1 ≤ p.1)
    (hRgt : ∀ p ∈ R, x / 2 < ((p.1 * p.2 : ℕ) : ℝ))
    (hRle : ∀ p ∈ R, ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x)
    (c : ℕ → ℂ)
    (hc : ∀ m, c m = if x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x then ∑ p ∈ R, if p.1 * p.2 = m then (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) else 0 else 0) : ∑ m ∈ Finset.Icc 1 Mmax, ‖c m‖ ^ 2 ≤ (R.card : ℝ) * (2 * x ^ δ * Real.log (2 * x)) ^ 2 := by
        classical
        have hxpos : 0 < x := by linarith
        have h2x1 : (1 : ℝ) ≤ 2 * x := by linarith
        have hlog2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg h2x1; set B : ℝ := 2 * x ^ δ * Real.log (2 * x) with hBdef
        have hBnonneg : 0 ≤ B := by rw [hBdef]; positivity
        have hcm_bound : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * x → ‖c m‖ ≤ B := by
          intro m hm1 hm2; by_cases hwin : x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x
          · set Rep : Finset (ℕ × ℕ) := R.filter (fun p => p.1 * p.2 = m) with hRep
            have hcm_eq : c m = ∑ p ∈ Rep, (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) := by
                  rw [hc m, if_pos hwin]; simp only [Rep]; rw [Finset.sum_filter]
            have hnle : ‖c m‖ ≤ ∑ p ∈ Rep, ‖(g p.1 : ℂ)‖ * ‖(ArithmeticFunction.vonMangoldt p.2 : ℂ)‖ := by
                  rw [hcm_eq]; simpa [norm_mul] using norm_sum_le Rep
                    (fun p : ℕ × ℕ => (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ))
            have hterm : ∀ p ∈ Rep, ‖(g p.1 : ℂ)‖ * ‖(ArithmeticFunction.vonMangoldt p.2 : ℂ)‖ ≤ Real.log (2 * x) := by
                  intro p hp; simp only [Rep, Finset.mem_filter] at hp; obtain ⟨hpR, hpm⟩ := hp
                  have hp1 : 1 ≤ p.1 := hRpos p hpR; have hp2le : (p.2 : ℝ) ≤ 2 * x := by
                    have hprod : ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
                    have h1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp1
                    have hle := hRle p hpR; have h2 : (p.2 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := le_mul_of_one_le_left (by positivity) h1
                    linarith
                  have hnorm_g : ‖(g p.1 : ℂ)‖ ≤ 1 := by
                    rw [Complex.norm_real, Real.norm_eq_abs]; exact hg p.1
                  have hnorm_Λ : ‖(ArithmeticFunction.vonMangoldt p.2 : ℂ)‖ ≤ Real.log (2 * x) := by
                    rw [Complex.norm_real, Real.norm_eq_abs]; exact ppsPart_vonMangoldt_abs_le_log h2x1 hp2le
                  simpa using mul_le_mul hnorm_g hnorm_Λ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
            have hRepcard : (Rep.card : ℝ) ≤ x ^ δ := by
              have hmpos : 0 < m := by omega
              have hm0 : m ≠ 0 := by omega
              have hinj : Set.InjOn Prod.fst (Rep : Set (ℕ × ℕ)) := by
                intro p hp q hq heq; simp only [Rep, Finset.mem_coe, Finset.mem_filter] at hp hq; have hp1q1 : p.1 = q.1 := heq; have hprod : p.1 * p.2 = q.1 * q.2 := by rw [hp.2, hq.2]
                have hpos : 0 < p.1 := by have := hRpos p hp.1; omega
                have h2 : p.2 = q.2 := by
                  rw [← hp1q1] at hprod; exact Nat.mul_left_cancel hpos hprod
                exact Prod.ext heq h2
              have hmaps : Set.MapsTo Prod.fst (Rep : Set (ℕ × ℕ)) (m.divisors : Set ℕ) := by
                intro p hp; simp only [Rep, Finset.mem_coe, Finset.mem_filter] at hp; obtain ⟨hpR, hpm⟩ := hp
                rw [Finset.mem_coe, Nat.mem_divisors]; refine ⟨?_, hm0⟩
                exact ⟨p.2, by rw [← hpm]⟩
              have hcardle := Finset.card_le_card_of_injOn Prod.fst hmaps hinj; have h1 : (Rep.card : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast hcardle
              exact h1.trans (hτ m hm1 hm2)
            calc ‖c m‖ ≤ ∑ p ∈ Rep,
                  ‖(g p.1 : ℂ)‖ * ‖(ArithmeticFunction.vonMangoldt p.2 : ℂ)‖ := hnle
              _ ≤ ∑ p ∈ Rep, Real.log (2 * x) := Finset.sum_le_sum hterm
              _ = (Rep.card : ℝ) * Real.log (2 * x) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ x ^ δ * Real.log (2 * x) := by
                  exact mul_le_mul_of_nonneg_right hRepcard hlog2x0
              _ ≤ B := by
                  rw [hBdef]; have hxδ : 0 ≤ x ^ δ := by positivity
                  nlinarith [hlog2x0, hxδ]
          · rw [hc m, if_neg hwin]
            simp only [norm_zero]; exact hBnonneg
        set Im : Finset ℕ := R.image (fun p : ℕ × ℕ => p.1 * p.2) with hIm
        set S : Finset ℕ := (Finset.Icc 1 Mmax).filter (fun m => c m ≠ 0) with hS
        have hSsub : S ⊆ Im := by
          intro m hm; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm; obtain ⟨⟨hm1, hmM⟩, hcmne⟩ := hm
          have hwin : x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x := by
            by_contra hno
            exact hcmne (by rw [hc m, if_neg hno])
          have hsumne : (∑ p ∈ R, if p.1 * p.2 = m then (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) else 0) ≠ 0 := by
                intro h0; apply hcmne
                rw [hc m, if_pos hwin, h0]
          have hex : ∃ p ∈ R, p.1 * p.2 = m := by
            by_contra hno
            apply hsumne
            apply Finset.sum_eq_zero
            intro p hp; have hne : p.1 * p.2 ≠ m := fun he => hno ⟨p, hp, he⟩; simp [hne]
          obtain ⟨p, hpR, hpm⟩ := hex
          simp only [Im, Finset.mem_image]; exact ⟨p, hpR, hpm⟩
        have hsum_support : ∑ m ∈ Finset.Icc 1 Mmax, ‖c m‖ ^ 2 = ∑ m ∈ S, ‖c m‖ ^ 2 := by
          rw [hS, Finset.sum_filter]; apply Finset.sum_congr rfl
          intro m hm; by_cases hc0 : c m = 0
          · simp [hc0]
          · simp [hc0]
        have hsum_le : ∑ m ∈ S, ‖c m‖ ^ 2 ≤ ∑ m ∈ Im, ‖c m‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
          intro m hm hmS; positivity
        have hIm_bound : ∀ m ∈ Im, ‖c m‖ ^ 2 ≤ B ^ 2 := by
          intro m hm; obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp hm
          have hm1 : 1 ≤ p.1 * p.2 := by
            have hgt := hRgt p hpR; have hxpos : (0 : ℝ) < x := by linarith
            have : (1 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          have hle := hRle p hpR; have := hcm_bound (p.1 * p.2) hm1 hle; exact pow_le_pow_left₀ (norm_nonneg _) this 2
        calc ∑ m ∈ Finset.Icc 1 Mmax, ‖c m‖ ^ 2
            = ∑ m ∈ S, ‖c m‖ ^ 2 := hsum_support
          _ ≤ ∑ m ∈ Im, ‖c m‖ ^ 2 := hsum_le
          _ ≤ ∑ m ∈ Im, B ^ 2 := Finset.sum_le_sum hIm_bound
          _ = (Im.card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (R.card : ℝ) * B ^ 2 := by
              have hcard : (Im.card : ℝ) ≤ (R.card : ℝ) := by
                exact_mod_cast Finset.card_image_le
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
private lemma ppsPart_Bd_eq
    (x : ℝ) (hx : 3 ≤ x) (Mmax : ℕ) (hMmax : Mmax = ⌊2 * x⌋₊)
    (L j d : ℕ) (g : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hPpos : ∀ n, P n → 1 ≤ n)
    (A0 B0 : Finset ℕ)
    (hA0 : A0 = (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j))
    (hB0 : B0 = (Finset.range (Mmax + 1)).filter P)
    (R : Finset (ℕ × ℕ))
    (hR : R = (A0 ×ˢ B0).filter (fun p => x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x))
    (c : ℕ → ℂ)
    (hc : ∀ m, c m = if x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x then ∑ p ∈ R, if p.1 * p.2 = m then (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) else 0 else 0)
    {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ)
    (hz1 : x / 2 < z) (hz2 : z ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) : (∑ l ∈ A0, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ P n), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) = ∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0) := by
  classical
  have hzh : z + h ≤ 2 * x := by linarith
  let u : ℕ → ℕ → ℂ := fun l n => (g l : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hLHS : (∑ l ∈ A0, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ P n), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) = ∑ l ∈ A0, ∑ n ∈ B0, if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
            u l n * χ ((l * n : ℕ) : ZMod f) else 0 := by
    apply Finset.sum_congr rfl
    intro l hl; have hl1 : 1 ≤ l := by
      have hmem : l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) := by
        rwa [← hA0]
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    have hNset : (Finset.range (⌊z + h⌋₊ + 1)).filter
          (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ P n) = B0.filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) := by
      rw [hB0]
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]; have hfloor_le : ⌊z + h⌋₊ ≤ Mmax := by
        rw [hMmax]; apply Nat.floor_mono
        linarith
      have hnR_aux : ∀ n : ℕ, z < ((l * n : ℕ) : ℝ) → (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
        intro n _; rw [Nat.cast_mul]; have h1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        have := mul_le_mul_of_nonneg_left h1R (Nat.cast_nonneg n); simpa [mul_comm] using this
      constructor
      · rintro ⟨hnr, ⟨h1, h2⟩, hPn⟩
        have hnle_zh : n ≤ ⌊z + h⌋₊ := by
          apply Nat.le_floor
          have h1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
          have hnR : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := hnR_aux n h1; linarith
        exact ⟨⟨by omega, hPn⟩, h1, h2⟩
      · rintro ⟨⟨hnr, hPn⟩, h1, h2⟩
        have hnle_zh : n ≤ ⌊z + h⌋₊ := by
          apply Nat.le_floor
          have h1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
          have hnR : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := hnR_aux n h1; linarith
        exact ⟨by omega, ⟨h1, h2⟩, hPn⟩
    calc (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter
            (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ P n), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) = ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter
            (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ P n), u l n * χ ((l * n : ℕ) : ZMod f) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl
          intro n hn; simp only [u]; rw [← ppsPart_char_mul_nat χ l n]; ring
      _ = ∑ n ∈ B0.filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), u l n * χ ((l * n : ℕ) : ZMod f) := by rw [hNset]
      _ = ∑ n ∈ B0, if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
            u l n * χ ((l * n : ℕ) : ZMod f) else 0 := by
          rw [Finset.sum_filter]
  let G : ℕ → ℂ := fun m => ∑ p ∈ A0 ×ˢ B0, if p.1 * p.2 = m then u p.1 p.2 else 0
  have hcw : ∀ m, c m * χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0) = G m * (χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0)) := by
    intro m; by_cases hzn : z < (m : ℝ) ∧ (m : ℝ) ≤ z + h
    · have hglo : x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x := by
        constructor
        · linarith [hzn.1]
        · linarith [hzn.2, hzh]
      have hcm : c m = G m := by
        rw [hc m, if_pos hglo]; simp only [G]; rw [hR]; rw [Finset.sum_filter]; apply Finset.sum_congr rfl
        intro p hp; by_cases hpm : p.1 * p.2 = m
        · have hzwp : x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x := by rw [hpm]; exact hglo
          simp [u, hpm, hglo]
        · simp [u, hpm]
      rw [hcm]; simp only [if_pos hzn]; ring
    · simp [hzn]
  have hRHS : (∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0)) = ∑ l ∈ A0, ∑ n ∈ B0, if l * n ∈ Finset.Icc 1 Mmax then
          u l n * (χ ((l * n : ℕ) : ZMod f) * (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then (1 : ℂ) else 0)) else 0 := by
    have h1 : (∑ m ∈ Finset.Icc 1 Mmax, c m * χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0)) = ∑ m ∈ Finset.Icc 1 Mmax, G m * (χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0)) := by
      apply Finset.sum_congr rfl; intro m hm
      exact hcw m
    rw [h1]; have hG : ∀ m, G m = ∑ l ∈ A0, ∑ n ∈ B0, if m = l * n then u l n else 0 := by
      intro m; simp only [G]; rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro l hl
      apply Finset.sum_congr rfl; intro n hn
      by_cases h : l * n = m
      · rw [if_pos h, if_pos h.symm]
      · have h' : ¬ m = l * n := fun hh => h hh.symm
        rw [if_neg h, if_neg h']
    have h2 : (∑ m ∈ Finset.Icc 1 Mmax, G m * (χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0))) = ∑ m ∈ Finset.Icc 1 Mmax, (∑ l ∈ A0, ∑ n ∈ B0, if m = l * n then u l n else 0) * (χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0)) := by
      apply Finset.sum_congr rfl; intro m hm
      rw [hG m]
    rw [h2]; exact ppsPart_sum_prod_swap A0 B0 (Finset.Icc 1 Mmax) u
      (fun m => χ (m : ZMod f) * (if z < (m : ℝ) ∧ (m : ℝ) ≤ z + h then (1 : ℂ) else 0))
  rw [hLHS]; refine Eq.trans ?_ hRHS.symm
  apply Finset.sum_congr rfl
  intro l hl; apply Finset.sum_congr rfl
  intro n hn; have hl1 : 1 ≤ l := by
    have hmem : l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) := by
      rwa [← hA0]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  have hn1 : 1 ≤ n := by
    have hmem : n ∈ (Finset.range (Mmax + 1)).filter P := by rwa [← hB0]
    exact hPpos n (Finset.mem_filter.mp hmem).2
  have hln1 : 1 ≤ l * n := Nat.mul_pos (by omega) (by omega)
  by_cases hC : l * n ∈ Finset.Icc 1 Mmax
  · rw [if_pos hC]
    by_cases hz : z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h
    · simp only [if_pos hz]
      ring
    · simp only [if_neg hz, mul_zero]
  · rw [if_neg hC]
    have hzfalse : ¬ (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) := by
      intro hz; apply hC
      rw [Finset.mem_Icc]; constructor
      · omega
      · have hle : ((l * n : ℕ) : ℝ) ≤ z + h := hz.2
        have hM : ⌊z + h⌋₊ ≤ Mmax := by
          rw [hMmax]; apply Nat.floor_mono; linarith
        exact (Nat.le_floor (by simpa using hle)).trans hM
    simp only [if_neg hzfalse]
private lemma ppsPart_rpow_log_le_rpow {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) : ∃ X : ℝ, 0 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ p ≤ x ^ s := by
      classical
      set X : ℝ := max 1 (Real.exp ((2 * p / s + 1) ^ 2)) with hXdef
      refine ⟨X, le_trans (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
      have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx; have hxpos : (0 : ℝ) < x := by linarith
      have hXexp : Real.exp ((2 * p / s + 1) ^ 2) ≤ x := le_trans (le_max_right _ _) hx; set y : ℝ := Real.log x with hydef
      have hy1 : (1 : ℝ) ≤ y := by
        have hsq1 : (1 : ℝ) ≤ (2 * p / s + 1) ^ 2 := by
          have h0 : (0 : ℝ) ≤ 2 * p / s := by positivity
          nlinarith
        have h2 : Real.exp 1 ≤ Real.exp ((2 * p / s + 1) ^ 2) := Real.exp_le_exp.mpr hsq1; have hxe : Real.exp 1 ≤ x := h2.trans hXexp
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hxe
      have hypos : 0 < y := by linarith
      have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hypos); have hlogy : Real.log y ≤ 2 * Real.sqrt y := by
        have h := Real.log_le_self (Real.sqrt_nonneg y); have hlogsq : Real.log y = 2 * Real.log (Real.sqrt y) := by
          have hspos : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hypos)
          calc Real.log y = Real.log (Real.sqrt y * Real.sqrt y) := by rw [hsqy]
            _ = Real.log (Real.sqrt y) + Real.log (Real.sqrt y) := Real.log_mul hspos hspos
            _ = 2 * Real.log (Real.sqrt y) := by ring
        rw [hlogsq]; linarith
      have hysq : (2 * p / s + 1) ^ 2 ≤ y := by
        have h := Real.log_le_log (Real.exp_pos _) hXexp
        rwa [Real.log_exp, ← hydef] at h
      have hsqrt_ge : 2 * p / s + 1 ≤ Real.sqrt y := by
        apply Real.le_sqrt_of_sq_le
        have h0 : 0 ≤ 2 * p / s + 1 := by positivity
        nlinarith
      have h2p_le : 2 * p ≤ s * Real.sqrt y := by
        have h := mul_le_mul_of_nonneg_right hsqrt_ge hs.le; have hmul : (2 * p / s + 1) * s = 2 * p + s := by
          field_simp [ne_of_gt hs]
        have h' : 2 * p + s ≤ Real.sqrt y * s := by rwa [hmul] at h
        rw [mul_comm (Real.sqrt y) s] at h'; linarith
      have h2psy : 2 * p * Real.sqrt y ≤ s * y := by
        have := mul_le_mul_of_nonneg_right h2p_le (Real.sqrt_nonneg y); nlinarith [hsqy]
      have hp_le : p * Real.log y ≤ s * y := by
        have hlog' : p * Real.log y ≤ 2 * p * Real.sqrt y := by
          calc p * Real.log y ≤ p * (2 * Real.sqrt y) := mul_le_mul_of_nonneg_left hlogy hp
            _ = 2 * p * Real.sqrt y := by ring
        linarith [h2psy, hlog']
      rw [Real.rpow_def_of_pos hypos, Real.rpow_def_of_pos hxpos, ← hydef]; apply Real.exp_le_exp.mpr
      nlinarith [hp_le]
private lemma ppsPart_absorb_log (θ A C p s : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hs : 0 < s) (hA6 : 0 ≤ p + A + 6) : ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → C * x ^ (θ - s) * (Real.log x) ^ p ≤ K * x ^ θ / (Real.log x) ^ (A + 6) := by
        classical
        obtain ⟨X, hX0, hX⟩ := ppsPart_rpow_log_le_rpow (p := p + A + 6) (s := s / 2) hA6 (by positivity)
        have h1le : (1 : ℝ) ≤ max X 3 := by
          have h13 : (1 : ℝ) ≤ 3 := by norm_num
          exact h13.trans (le_max_right X 3)
        refine ⟨C + 1, by linarith, max X 3, h1le, fun x hx => ?_⟩
        have hxX : X ≤ x := le_trans (le_max_left _ _) hx; have hx2 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx; have hx1 : (1 : ℝ) ≤ x := by linarith
        have hxpos : (0 : ℝ) < x := by linarith
        have hlog1 : (1 : ℝ) ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; linarith
        have hlogpos : 0 < Real.log x := by linarith
        have hLpow : 0 < (Real.log x) ^ (A + 6) := Real.rpow_pos_of_pos hlogpos _; rw [le_div_iff₀ hLpow]; have hbound := hX x hxX; have hpowL : (Real.log x) ^ p * (Real.log x) ^ (A + 6) = (Real.log x) ^ (p + A + 6) := by
              rw [← Real.rpow_add hlogpos]
              congr 1; ring
        have hmain : C * x ^ (θ - s) * (Real.log x) ^ p * (Real.log x) ^ (A + 6) ≤ C * (x ^ (θ - s) * x ^ (s / 2)) := by
              have h1 : C * x ^ (θ - s) * (Real.log x) ^ p * (Real.log x) ^ (A + 6) = C * (x ^ (θ - s) * ((Real.log x) ^ p * (Real.log x) ^ (A + 6))) := by ring
              rw [h1, hpowL]; apply mul_le_mul_of_nonneg_left _ hC
              exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hxpos.le _)
        have h2 : x ^ (θ - s) * x ^ (s / 2) = x ^ (θ - s / 2) := by
          rw [← Real.rpow_add hxpos]; congr 1; try ring
        have h3 : x ^ (θ - s / 2) = x ^ θ * x ^ (-(s / 2)) := by
          rw [← Real.rpow_add hxpos]; congr 1; try ring
        have h4 : x ^ (-(s / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
        have hxθpos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ; have h5 : C * (x ^ (θ - s) * x ^ (s / 2)) ≤ C * x ^ θ := by
          rw [h2, h3]; have h6 := mul_le_mul_of_nonneg_left h4 hxθpos.le; have h6' : x ^ θ * x ^ (-(s / 2)) ≤ x ^ θ := by simpa using h6
          exact mul_le_mul_of_nonneg_left h6' hC
        calc C * x ^ (θ - s) * (Real.log x) ^ p * (Real.log x) ^ (A + 6)
            ≤ C * (x ^ (θ - s) * x ^ (s / 2)) := hmain
          _ ≤ C * x ^ θ := h5
          _ ≤ (C + 1) * x ^ θ := by nlinarith [hxθpos]
private lemma ppsPart_sum_inv_Icc_le (D : ℕ) : (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (D : ℝ) := by
      by_cases hD : D = 0
      · subst D; simp [Real.log_zero]
      · have hDpos : 1 ≤ D := by omega
        have hh := harmonic_le_one_add_log D; have hcast : ((harmonic D : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; apply Finset.sum_congr rfl
          intro d hd; rw [Rat.cast_inv, Rat.cast_natCast, one_div]
        rw [← hcast]; exact hh
private lemma ppsPart_prim_card_le (f : ℕ) (hf : 1 ≤ f) : (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (f : ℝ) := by
        haveI : NeZero f := ⟨by omega⟩
        have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f))
          (fun χ => χ.IsPrimitive)
        have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
        have h3 : f.totient ≤ f := Nat.totient_le f
        calc (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ)
            ≤ ((univ : Finset (DirichletCharacter ℂ f)).card : ℝ) := by exact_mod_cast h1
          _ = (f.totient : ℝ) := by rw [h2]
          _ ≤ (f : ℝ) := by exact_mod_cast h3
private lemma ppsPart_cs_pairs (Blk : Finset ℕ)
    (prim : (f : ℕ) → Finset (DirichletCharacter ℂ f))
    (u : (f : ℕ) → DirichletCharacter ℂ f → ℂ) : (∑ f ∈ Blk, ∑ χ ∈ prim f, ‖u f χ‖) ^ 2 ≤ (∑ f ∈ Blk, ∑ χ ∈ prim f, (1 : ℝ)) * (∑ f ∈ Blk, ∑ χ ∈ prim f, ‖u f χ‖ ^ 2) := by
          classical
          let S := Blk.sigma (fun f => prim f)
          have h := Finset.sum_mul_sq_le_sq_mul_sq S
            (fun _ : Σ f : ℕ, DirichletCharacter ℂ f => (1 : ℝ))
            (fun x : Σ f : ℕ, DirichletCharacter ℂ f => ‖u x.1 x.2‖)
          have h1 : (∑ x ∈ S, (1 : ℝ) * ‖u x.1 x.2‖) = ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖u f χ‖ := by
                simp only [S, Finset.sum_sigma, one_mul]
          have h2 : (∑ x ∈ S, (1 : ℝ) ^ 2) = ∑ f ∈ Blk, ∑ χ ∈ prim f, (1 : ℝ) := by
            simp only [S, Finset.sum_sigma, one_pow]
          have h3 : (∑ x ∈ S, ‖u x.1 x.2‖ ^ 2) = ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖u f χ‖ ^ 2 := by
                simp only [S, Finset.sum_sigma]
          rw [h1, h2, h3] at h; simpa using h
private lemma ppsPart_cs_divisors (M : ℕ) (B : ℕ → ℂ) : (∑ d ∈ M.divisors, ‖B d‖) ^ 2 ≤ (M.divisors.card : ℝ) * ∑ d ∈ M.divisors, ‖B d‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq M.divisors (fun _ : ℕ => (1 : ℝ))
          (fun d : ℕ => ‖B d‖)
        simpa using h
private lemma ppsPart_coprime_sum_eq (L j M : ℕ) (hM : 1 ≤ M) (term : ℕ → ℂ) : (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime M ∧ Nat.log 2 l = j), term l) = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j), term l := by
            classical
            set S : Finset ℕ := (Finset.Icc 1 L).filter (fun l => Nat.log 2 l = j) with hS
            have hLHS : (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime M ∧ Nat.log 2 l = j), term l) = ∑ l ∈ S, (if l.Coprime M then (1 : ℂ) else 0) * term l := by
                  simp only [hS, Finset.sum_filter]; apply Finset.sum_congr rfl
                  intro l hl; by_cases hlog : Nat.log 2 l = j
                  · by_cases hcop : l.Coprime M <;> simp [hlog, hcop]
                  · simp [hlog]
            have hRHS : (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j), term l) = ∑ l ∈ S, (∑ d ∈ M.divisors, if d ∣ l then (ArithmeticFunction.moebius d : ℂ) else 0) * term l := by
                      have hsub : ∀ d ∈ M.divisors, (∑ l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j), term l) = ∑ l ∈ S, if d ∣ l then term l else 0 := by
                              intro d hd; simp only [hS, Finset.sum_filter]; apply Finset.sum_congr rfl
                              intro l hl; by_cases hlog : Nat.log 2 l = j
                              · by_cases hdl : d ∣ l <;> simp [hlog, hdl]
                              · simp [hlog]
                      calc (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) *
                            ∑ l ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j), term l) = ∑ d ∈ M.divisors, ∑ l ∈ S, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ l then term l else 0) := by
                                apply Finset.sum_congr rfl
                                intro d hd; rw [hsub d hd, Finset.mul_sum]
                        _ = ∑ l ∈ S, ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ l then term l else 0) := by
                                rw [Finset.sum_comm]
                        _ = ∑ l ∈ S, (∑ d ∈ M.divisors, if d ∣ l then (ArithmeticFunction.moebius d : ℂ) else 0) * term l := by
                                apply Finset.sum_congr rfl
                                intro l hl; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
                                intro d hd; by_cases hdl : d ∣ l <;> simp [hdl]
            rw [hLHS, hRHS]; apply Finset.sum_congr rfl
            intro l hl; have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1; rw [ppsPart_coprime_indicator l M hl1 hM]
private lemma ppsPart_pair_card_le (Q' : ℝ) (hQ' : 1 ≤ Q') : (∑ f ∈ (Finset.Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (1 : ℝ)) ≤ 4 * Q' ^ 2 := by
          classical
          set Q : ℕ := ⌊2 * Q'⌋₊ with hQdef
          set Blk : Finset ℕ := (Finset.Icc 2 Q).filter (fun f : ℕ => Q' < (f : ℝ)) with hBlk
          have hQ2 : 2 ≤ Q := by
            rw [hQdef]; exact Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ 2 * Q' by norm_num; linarith)
          have hQle : (Q : ℝ) ≤ 2 * Q' := by
            rw [hQdef]; exact Nat.floor_le (by linarith)
          have hcard_each : ∀ f ∈ Blk, (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (Q : ℝ) := by
                  intro f hf; have hfI : f ∈ Finset.Icc 2 Q := (Finset.mem_filter.mp hf).1; have hfQ : f ≤ Q := (Finset.mem_Icc.mp hfI).2; have hf1 : 1 ≤ f := le_trans (by norm_num) (Finset.mem_Icc.mp hfI).1
                  have h1 := ppsPart_prim_card_le f hf1; exact h1.trans (by exact_mod_cast hfQ)
          have hBlkcard_nat : Blk.card ≤ Q := by
            have hsub : Blk ⊆ Finset.Icc 2 Q := Finset.filter_subset _ _; have h1 := Finset.card_le_card hsub; have h2 : (Finset.Icc 2 Q).card = Q - 1 := by
              rw [Nat.card_Icc]; omega
            omega
          calc (∑ f ∈ Blk,
                ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (1 : ℝ)) ≤ ∑ f ∈ Blk, (Q : ℝ) := by
                apply Finset.sum_le_sum
                intro f hf; rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hcard_each f hf
            _ = (Blk.card : ℝ) * (Q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Q : ℝ) * (Q : ℝ) := by
                apply mul_le_mul_of_nonneg_right
                · exact_mod_cast hBlkcard_nat
                · positivity
            _ = (Q : ℝ) ^ 2 := by ring
            _ ≤ 4 * Q' ^ 2 := by
                have hQnn : 0 ≤ (Q : ℝ) := by positivity
                calc (Q : ℝ) ^ 2 ≤ (2 * Q') ^ 2 := pow_le_pow_left₀ hQnn hQle 2
                  _ = 4 * Q' ^ 2 := by ring
set_option maxHeartbeats 8000000 in
private lemma ppsPart_main_bound
    (θ ε : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1)
    (hle : (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε)
    (P : ℕ → Prop) [DecidablePred P] (hPpos : ∀ n, P n → 1 ≤ n)
    (hcount : ∀ (x : ℝ), 3 ≤ x → ∀ (L j d : ℕ), 1 ≤ d → ∀ (Q : Finset (ℕ × ℕ)), (∀ p ∈ Q, p.1 ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) ∧ P p.2 ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x) → (Q.card : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2)
    (x : ℝ) (hx : 3 ≤ x)
    (hτx : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * x → (m.divisors.card : ℝ) ≤ x ^ (1 / 100 : ℝ))
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ)
    (hMHZ : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ (1 : ℝ) ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x)
    (Q' : ℝ) (hQ1 : Real.log x ^ (1 : ℝ) ≤ Q')
    (hQ2 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ (1 : ℝ))
    (j : ℕ) (hj : 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊) : (∑ f ∈ (Finset.Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 := by
        classical
        let a : ℝ := (5 * θ - 3) / 2 - ε
        let L : ℕ := ⌊x ^ a⌋₊
        let Q : ℕ := ⌊2 * Q'⌋₊
        let Blk : Finset ℕ := (Finset.Icc 2 Q).filter (fun f : ℕ => Q' < (f : ℝ))
        let prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) := fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)
        change (∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7; have hx1 : (1 : ℝ) ≤ x := by linarith
        have hxpos : (0 : ℝ) < x := by linarith
        have hlog1 : (1 : ℝ) ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; linarith
        have hlogpos : 0 < Real.log x := by linarith
        have hQ1' : Real.log x ≤ Q' := by simpa [Real.rpow_one] using hQ1
        have hQge1 : (1 : ℝ) ≤ Q' := hlog1.trans hQ1'; have hQpos : (0 : ℝ) < Q' := lt_of_lt_of_le zero_lt_one hQge1; have hQge2 : 2 ≤ Q := by
          rw [show Q = ⌊2 * Q'⌋₊ from rfl]; apply Nat.le_floor
          have h2q : (2 : ℝ) ≤ 2 * Q' := by
            have := mul_le_mul_of_nonneg_left hQge1 (by norm_num : (0 : ℝ) ≤ 2)
            simpa using this
          simpa using h2q
        have hQle : (Q : ℝ) ≤ 2 * Q' := by
          rw [show Q = ⌊2 * Q'⌋₊ from rfl]; exact Nat.floor_le (by positivity)
        have hQposR : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
        have hjL : 2 ^ j ≤ L := by
          simp only [L, a]; exact hj
        have ha_lt1 : a < 1 := by
          simp only [a]; nlinarith
        have ha_pos : 0 < a := by
          simp only [a]; nlinarith
        set T : ℕ := 2 ^ j with hTdef
        have hTpos : 0 < T := by rw [hTdef]; positivity
        have hTcast : (T : ℝ) = (((2 : ℕ) ^ j : ℕ) : ℝ) := by rw [hTdef]
        have hTle : (T : ℝ) ≤ x := by
          have hTL : T ≤ L := hjL; have hLle : (L : ℝ) ≤ x ^ a := Nat.floor_le (Real.rpow_nonneg (by linarith) a)
          have hxale : x ^ a ≤ x := by
            calc x ^ a ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (le_of_lt ha_lt1)
              _ = x := Real.rpow_one x
          have : (T : ℝ) ≤ x ^ a := (by exact_mod_cast hTL : (T : ℝ) ≤ (L : ℝ)).trans hLle
          linarith
        have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hTpos)
        have hsqrtT_le : Real.sqrt (T : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hTle; set Mmax : ℕ := ⌊2 * x⌋₊ with hMmax_def
        set M0 : ℕ := ⌊x ^ θ⌋₊ + 1 with hM0_def
        have hMmax_eq : Mmax = ⌊2 * x⌋₊ := rfl; have hM0_eq : M0 = ⌊x ^ θ⌋₊ + 1 := rfl; have hxθ_ge1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow hx1 (by linarith)
        have hxθ_le_x : x ^ θ ≤ x := by
          calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
            _ = x := Real.rpow_one x
        have hM0_le : (M0 : ℝ) ≤ 2 * x ^ θ := by
          have h := Nat.lt_floor_add_one (x ^ θ); have hle : (⌊x ^ θ⌋₊ : ℝ) + 1 ≤ x ^ θ + 1 := by linarith [Nat.floor_le (Real.rpow_nonneg (by linarith) θ : (0:ℝ) ≤ x ^ θ)]
          have : (M0 : ℝ) = (⌊x ^ θ⌋₊ : ℝ) + 1 := by rw [hM0_def]; push_cast; ring
          linarith
        have hM0_pos : 0 < M0 := by
          have : 0 ≤ ⌊x ^ θ⌋₊ := Nat.zero_le _; simp only [M0]; omega
        let A0 : ℕ → Finset ℕ := fun d => (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j)
        let B0 : Finset ℕ := (Finset.range (Mmax + 1)).filter P
        let R : ℕ → Finset (ℕ × ℕ) := fun d => (A0 d ×ˢ B0).filter (fun p => x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x)
        let c : ℕ → ℕ → ℂ := fun d m => if x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x then
            ∑ p ∈ R d, if p.1 * p.2 = m then
              (g p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) else 0
          else 0
        have hRprops : ∀ d p, p ∈ R d → 1 ≤ p.1 ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x := by
              intro d p hp; simp only [R, A0, Finset.mem_filter, Finset.mem_product] at hp; obtain ⟨⟨hpA, hpB⟩, hpwin⟩ := hp
              have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpA.1).1; exact ⟨hp1, hpwin.1, hpwin.2⟩
        have hRcard : ∀ d : ℕ, 1 ≤ d → ((R d).card : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by
                  intro d hd; apply hcount x hx L j d hd (R d)
                  intro p hp; simp only [R, A0, B0, Finset.mem_filter, Finset.mem_product] at hp; obtain ⟨⟨hpA, hpB⟩, hpwin⟩ := hp
                  exact ⟨Finset.mem_filter.mpr hpA, hpB.2, hpwin.1, hpwin.2⟩
        have hEnergy : ∀ d : ℕ, 1 ≤ d → ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 ≤ ((R d).card : ℝ) * (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 := by
                intro d hd; exact ppsPart_energy_R x hx Mmax hMmax_eq g hg (1 / 100) (by norm_num) hτx (R d)
                  (fun p hp => (hRprops d p hp).1) (fun p hp => (hRprops d p hp).2.1)
                  (fun p hp => (hRprops d p hp).2.2) (c d) (fun m => rfl)
        let D : ℕ := ⌊x ^ (θ - 1 / 2)⌋₊
        have hdiv_le_D : ∀ f χ, ∀ d ∈ (M f χ).divisors, d ≤ D := by
          intro f χ d hd; have hdvd : d ∣ M f χ := (Nat.mem_divisors.mp hd).1; have hdM : d ≤ M f χ := Nat.le_of_dvd (by have := (hMHZ f χ).1; omega) hdvd
          have hMbound : (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) := by
            have hM := (hMHZ f χ).2.1; have hxpow_eq : x ^ (θ - 1 / 2) / Real.log x ^ (1 : ℝ) = x ^ (θ - 1 / 2) / Real.log x := by rw [Real.rpow_one]
            rw [hxpow_eq] at hM; have hxpow_nonneg : 0 ≤ x ^ (θ - 1 / 2) := Real.rpow_nonneg (by linarith) _
            rw [le_div_iff₀ hlogpos] at hM; have : (M f χ : ℝ) ≤ (M f χ : ℝ) * Real.log x := by
              have h1 : (1 : ℝ) ≤ Real.log x := hlog1; nlinarith [show (0 : ℝ) ≤ (M f χ : ℝ) by positivity]
            linarith
          rw [show D = ⌊x ^ (θ - 1 / 2)⌋₊ from rfl]; apply Nat.le_floor
          have hdM' : (d : ℝ) ≤ (M f χ : ℝ) := by exact_mod_cast hdM
          linarith
        have hsumR : (∑ d ∈ Finset.Icc 1 D, ((R d).card : ℝ)) ≤ 128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3 := by
              have hDle' : (D : ℝ) ≤ x := by
                rw [show D = ⌊x ^ (θ - 1 / 2)⌋₊ from rfl]; refine (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans ?_
                calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                  _ = x := Real.rpow_one x
              have hsum_inv := ppsPart_sum_inv_Icc_le D; have hlogD_le : Real.log (D : ℝ) ≤ Real.log x := by
                by_cases hD0 : D = 0
                · rw [hD0]; simp [Real.log_zero]; linarith [hlogpos]
                · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) hDle'
              have hsum_inv_le : ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.log x := by
                have := hsum_inv; linarith
              have hterm : ∀ d ∈ Finset.Icc 1 D, ((R d).card : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + (T : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by
                        intro d hd; have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; have h := hRcard d hd1; simpa [hTcast] using h
              calc (∑ d ∈ Finset.Icc 1 D, ((R d).card : ℝ))
                  ≤ ∑ d ∈ Finset.Icc 1 D, 32 * (Real.sqrt x * Real.sqrt (T : ℝ) / (d : ℝ) + (T : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := Finset.sum_le_sum hterm
                _ = 32 * (Real.sqrt x * Real.sqrt (T : ℝ) + (T : ℝ)) * (Real.log x) ^ 2 * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) := by
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl
                        intro d hd; have hdne : (d : ℝ) ≠ 0 := by
                          have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : d ≠ 0)
                        field_simp [hdne]
                _ ≤ 32 * (Real.sqrt x * Real.sqrt (T : ℝ) + (T : ℝ)) * (Real.log x) ^ 2 * (2 * Real.log x) := by
                        apply mul_le_mul_of_nonneg_left hsum_inv_le
                        positivity
                _ ≤ 128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3 := by
                    have hTle_sqrt : (T : ℝ) ≤ Real.sqrt x * Real.sqrt (T : ℝ) := by
                      have hxT : Real.sqrt x * Real.sqrt (T : ℝ) = Real.sqrt (x * (T : ℝ)) := by
                        rw [Real.sqrt_mul (le_of_lt hxpos)]
                      rw [hxT]; apply Real.le_sqrt_of_sq_le
                      nlinarith [hTle, show (0 : ℝ) ≤ T by positivity]
                    have hsum_le : Real.sqrt x * Real.sqrt (T : ℝ) + (T : ℝ) ≤ 2 * (Real.sqrt x * Real.sqrt (T : ℝ)) := by linarith
                    have h1 : 32 * (Real.sqrt x * Real.sqrt (T : ℝ) + (T : ℝ)) * (Real.log x) ^ 2 * (2 * Real.log x) ≤ 32 * (2 * (Real.sqrt x * Real.sqrt (T : ℝ))) * (Real.log x) ^ 2 * (2 * Real.log x) := by
                            apply mul_le_mul_of_nonneg_right _ (by positivity)
                            apply mul_le_mul_of_nonneg_right _ (by positivity)
                            apply mul_le_mul_of_nonneg_left _ (by norm_num)
                            exact hsum_le
                    have h2 : 32 * (2 * (Real.sqrt x * Real.sqrt (T : ℝ))) * (Real.log x) ^ 2 * (2 * Real.log x) = 128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3 := by
                          ring
                    linarith
        have hEsum : ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 ≤ 2048 * x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.sqrt (T : ℝ) * (Real.log x) ^ 5 := by
                  calc ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2
                      ≤ ∑ d ∈ Finset.Icc 1 D, ((R d).card : ℝ) * (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 := by
                            apply Finset.sum_le_sum; intro d hd
                            exact hEnergy d (Finset.mem_Icc.mp hd).1
                    _ = (∑ d ∈ Finset.Icc 1 D, ((R d).card : ℝ)) * (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 := by
                            rw [Finset.sum_mul]
                    _ ≤ (128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3) * (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 := by
                            apply mul_le_mul_of_nonneg_right hsumR (by positivity)
                    _ ≤ 2048 * x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.sqrt (T : ℝ) * (Real.log x) ^ 5 := by
                            have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
                              rw [Real.log_mul (by norm_num) (by linarith)]
                              have h2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
                              linarith
                            have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
                            have hlogsq : (Real.log (2 * x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
                              nlinarith [hlog2x, hlog2x_nn, hlog1]
                            have hxpowhalf : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
                              rw [← Real.rpow_add hxpos]; norm_num
                            have hsx : Real.sqrt x = x ^ (1 / 2 : ℝ) := by
                              rw [Real.sqrt_eq_rpow]
                            have hfactor : (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 ≤ 16 * x ^ (2 * (1 / 100 : ℝ)) * (Real.log x) ^ 2 := by
                                  have hsq : (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 = 4 * (x ^ (1 / 100 : ℝ)) ^ 2 * (Real.log (2 * x)) ^ 2 := by ring
                                  rw [hsq]; have hx2 : (x ^ (1 / 100 : ℝ)) ^ 2 = x ^ (2 * (1 / 100 : ℝ)) := by
                                    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
                                  rw [hx2]; nlinarith [hlogsq, show 0 ≤ x ^ (2 * (1 / 100 : ℝ)) by positivity]
                            calc (128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3) *
                                  (2 * x ^ (1 / 100 : ℝ) * Real.log (2 * x)) ^ 2 ≤ (128 * Real.sqrt x * Real.sqrt (T : ℝ) * (Real.log x) ^ 3) * (16 * x ^ (2 * (1 / 100 : ℝ)) * (Real.log x) ^ 2) := by
                                      apply mul_le_mul_of_nonneg_left hfactor
                                      positivity
                              _ = 2048 * x ^ (2 * (1 / 100 : ℝ)) * (Real.sqrt x * Real.sqrt (T : ℝ)) * (Real.log x) ^ 5 := by ring
                              _ = 2048 * x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.sqrt (T : ℝ) * (Real.log x) ^ 5 := by rw [← hsx]; ring
        have hnQ : 1 ≤ Q := by omega
        have hBlk_bounds : ∀ f ∈ Blk, 1 ≤ f ∧ f ≤ Q := by
          intro f hf; have hfI := (Finset.mem_filter.mp hf).1; exact ⟨le_trans (by norm_num) (Finset.mem_Icc.mp hfI).1, (Finset.mem_Icc.mp hfI).2⟩
        have hsecond : ∀ d ∈ Finset.Icc 1 D, (∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2) ≤ 6144 * x ^ θ * (Real.log x) ^ 2 * ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := by
                  intro d hd; have hcsupp : ∀ m : ℕ, Mmax < m → c d m = 0 := by
                    intro m hmM; have hnot : ¬ (x / 2 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x) := by
                      intro hw; have hmle : m ≤ Mmax := by
                        rw [hMmax_eq]; exact Nat.le_floor hw.2
                      omega
                    simp only [c, hnot, if_false]
                  have h := ppsPart_window_l2_global x θ hx (by linarith) hθ2 Q hnQ Blk hBlk_bounds
                    Mmax M0 hMmax_eq hM0_eq (c d) hcsupp Z H
                    (fun f χ => (hMHZ f χ).2.2.2.2.1) (fun f χ => (hMHZ f χ).2.2.2.2.2)
                    (fun f χ => (hMHZ f χ).2.2.1) (fun f χ => (hMHZ f χ).2.2.2.1)
                  have hpref : 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * (((M0 : ℝ) + 2 * (Q : ℝ) ^ 2)) ≤ 6144 * x ^ θ * (Real.log x) ^ 2 := by
                          have hM0p1 : (((M0 + 1 : ℕ) : ℝ)) ≤ 3 * x ^ θ := by
                            have hM0R : (M0 : ℝ) ≤ 2 * x ^ θ := hM0_le
                            push_cast
                            linarith
                          have hM0p1_pos : 0 < (((M0 + 1 : ℕ) : ℝ)) := by positivity
                          have hlogP : Real.log (((M0 + 1 : ℕ) : ℝ)) ≤ 2 * Real.log x := by
                            have hle : (((M0 + 1 : ℕ) : ℝ)) ≤ 3 * x := by
                              have := hM0p1; have hxθ := hxθ_le_x; linarith
                            have h := Real.log_le_log hM0p1_pos hle; have h3x : Real.log (3 * x) = Real.log 3 + Real.log x := by
                              rw [Real.log_mul (by norm_num) (by linarith)]
                            have h3log : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
                            linarith
                          have hlogP_sq : (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
                            have hlogP_nn : 0 ≤ Real.log (((M0 + 1 : ℕ) : ℝ)) := by
                              apply Real.log_nonneg
                              push_cast
                              linarith [hM0_pos]
                            have h1' : (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlogP_nn hlogP 2; nlinarith [h1']
                          have hQle_sq : 2 * (Q : ℝ) ^ 2 ≤ 8 * x ^ θ := by
                            have hQle2 : (Q : ℝ) ≤ 2 * Q' := hQle; have hQ'bound : Q' ≤ x ^ (θ - 1 / 2) / Real.log x := by
                              have := hQ2
                              rwa [Real.rpow_one] at this
                            have hQ'le : Q' ≤ x ^ (θ - 1 / 2) := by
                              have hxpow_nonneg : 0 ≤ x ^ (θ - 1 / 2) := Real.rpow_nonneg (by linarith) _
                              have hdiv : x ^ (θ - 1 / 2) / Real.log x ≤ x ^ (θ - 1 / 2) := by
                                rw [div_le_iff₀ hlogpos]; have h1 : x ^ (θ - 1 / 2) ≤ x ^ (θ - 1 / 2) * Real.log x := by
                                  nlinarith [hxpow_nonneg, hlog1]
                                exact h1
                              linarith [hQ'bound, hdiv]
                            have h1 : (Q : ℝ) ≤ 2 * x ^ (θ - 1 / 2) := by linarith [hQle2, hQ'le]
                            have hQnn : 0 ≤ (Q : ℝ) := by positivity
                            have hsq := pow_le_pow_left₀ hQnn h1 2; have h2 : (2 * x ^ (θ - 1 / 2)) ^ 2 = 4 * x ^ (2 * θ - 1) := by
                              rw [show (2 * x ^ (θ - 1 / 2)) ^ 2 = 4 * (x ^ (θ - 1 / 2)) ^ 2 by ring]
                              congr 1
                              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
                              congr 1; push_cast; ring
                            have hxpow_le : x ^ (2 * θ - 1) ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                            linarith [hsq, h2, hxpow_le]
                          have hM0le2 : (M0 : ℝ) + 2 * (Q : ℝ) ^ 2 ≤ 12 * x ^ θ := by
                            have := hM0_le; linarith [hQle_sq, show (M0 : ℝ) ≤ 2 * x ^ θ from hM0_le]
                          have hpref2 : 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * ((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) ≤ 128 * (4 * (Real.log x) ^ 2) * (12 * x ^ θ) := by
                                  have hmul := mul_le_mul hlogP_sq hM0le2
                                    (by positivity : 0 ≤ (M0 : ℝ) + 2 * (Q : ℝ) ^ 2)
                                    (by positivity : 0 ≤ 4 * (Real.log x) ^ 2)
                                  have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 128)
                                  simpa [mul_assoc] using h2
                          nlinarith [hpref2]
                  calc (∑ f ∈ Blk, ∑ χ ∈ prim f,
                      ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2) ≤ 128 * (Real.log (((M0 + 1 : ℕ) : ℝ))) ^ 2 * ((M0 : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := by simpa [mul_assoc] using h
                    _ ≤ 6144 * x ^ θ * (Real.log x) ^ 2 * ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := by
                            apply mul_le_mul_of_nonneg_right hpref
                            positivity
        let Bd : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ d => ∑ l ∈ A0 d, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => (Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
        have hAeq : ∀ f χ, (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) = ∑ d ∈ (M f χ).divisors, (ArithmeticFunction.moebius d : ℂ) * Bd f χ d := by
                intro f χ; have hM1 : 1 ≤ M f χ := (hMHZ f χ).1; have h := ppsPart_coprime_sum_eq L j (M f χ) hM1
                  (fun l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
                simpa [Bd, A0] using h
        have hBd_window : ∀ f χ d, Bd f χ d = ∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0) := by
                intro f χ d; have hz := (hMHZ f χ).2.2.2.2; have hz1 : x / 2 < Z f χ := hz.1; have hz2 : Z f χ ≤ x := hz.2; have hh0 : 0 ≤ H f χ := (hMHZ f χ).2.2.1; have hhx : H f χ ≤ x := (hMHZ f χ).2.2.2.1.trans hxθ_le_x; simpa only [Bd] using (ppsPart_Bd_eq x hx Mmax hMmax_eq L j d g P hPpos (A0 d) B0 (by rfl) (by rfl) (R d) (by rfl) (c d) (fun m => rfl) χ (Z f χ) (H f χ) hz1 hz2 hh0 hhx)
        have hA_bound : ∀ f ∈ Blk, ∀ χ ∈ prim f, ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ Real.sqrt ((M f χ).divisors.card : ℝ) * Real.sqrt (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2) := by
                  intro f hf χ hχ; rw [hAeq f χ]; have hcs := ppsPart_cs_divisors (M f χ) (fun d => (ArithmeticFunction.moebius d : ℂ) * Bd f χ d); have hnorm : ‖∑ d ∈ (M f χ).divisors, (ArithmeticFunction.moebius d : ℂ) * Bd f χ d‖ ≤ ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ := by
                        calc ‖∑ d ∈ (M f χ).divisors, (ArithmeticFunction.moebius d : ℂ) * Bd f χ d‖
                            ≤ ∑ d ∈ (M f χ).divisors, ‖(ArithmeticFunction.moebius d : ℂ) * Bd f χ d‖ := norm_sum_le _ _
                          _ ≤ ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ := by
                              apply Finset.sum_le_sum; intro d hd
                              rw [norm_mul]; have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
                                rw [Complex.norm_intCast, ← Int.cast_abs]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
                              nlinarith [norm_nonneg (Bd f χ d)]
                  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; have hcs' := hcs; have hrewrite : (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖) ^ 2 ≤ ((M f χ).divisors.card : ℝ) * ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2 := by
                        have h2 := ppsPart_cs_divisors (M f χ) (fun d => Bd f χ d); exact h2
                  have hdivpos : 0 ≤ ((M f χ).divisors.card : ℝ) := by positivity
                  have hsum_nonneg : 0 ≤ ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2 := by positivity
                  calc ‖∑ d ∈ (M f χ).divisors, (ArithmeticFunction.moebius d : ℂ) * Bd f χ d‖
                      ≤ ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ := hnorm
                    _ ≤ Real.sqrt ((M f χ).divisors.card : ℝ) * Real.sqrt (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2) := by
                            rw [← Real.sqrt_mul hdivpos]; exact Real.le_sqrt_of_sq_le hrewrite
        let S_orig : ℝ := ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (Finset.range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        let T1 : ℝ := ∑ f ∈ Blk, ∑ χ ∈ prim f, ((M f χ).divisors.card : ℝ)
        let T2 : ℝ := ∑ f ∈ Blk, ∑ χ ∈ prim f, ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2
        have hS_sq : S_orig ^ 2 ≤ T1 * T2 := by
          let S : Finset (Σ f : ℕ, DirichletCharacter ℂ f) := Blk.sigma (fun f => prim f)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
            (fun x : Σ f : ℕ, DirichletCharacter ℂ f => Real.sqrt (((M x.1 x.2).divisors.card : ℝ)))
            (fun x : Σ f : ℕ, DirichletCharacter ℂ f => Real.sqrt (∑ d ∈ (M x.1 x.2).divisors, ‖Bd x.1 x.2 d‖ ^ 2))
          have hleft : (∑ x ∈ S, Real.sqrt (((M x.1 x.2).divisors.card : ℝ)) * Real.sqrt (∑ d ∈ (M x.1 x.2).divisors, ‖Bd x.1 x.2 d‖ ^ 2)) = ∑ f ∈ Blk, ∑ χ ∈ prim f, Real.sqrt (((M f χ).divisors.card : ℝ)) * Real.sqrt (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2) := by
                    simp only [S, Finset.sum_sigma]
          have hright1 : (∑ x ∈ S, (Real.sqrt (((M x.1 x.2).divisors.card : ℝ))) ^ 2) = T1 := by
                simp only [S, Finset.sum_sigma, T1]; apply Finset.sum_congr rfl; intro f hf
                apply Finset.sum_congr rfl; intro χ hχ
                rw [Real.sq_sqrt (by positivity)]
          have hright2 : (∑ x ∈ S, (Real.sqrt (∑ d ∈ (M x.1 x.2).divisors, ‖Bd x.1 x.2 d‖ ^ 2)) ^ 2) = T2 := by
                simp only [S, Finset.sum_sigma, T2]; apply Finset.sum_congr rfl; intro f hf
                apply Finset.sum_congr rfl; intro χ hχ
                rw [Real.sq_sqrt (by positivity)]
          rw [hleft, hright1, hright2] at hcs; have hsum_le : S_orig ≤ ∑ f ∈ Blk, ∑ χ ∈ prim f, Real.sqrt (((M f χ).divisors.card : ℝ)) * Real.sqrt (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2) := by
                  apply Finset.sum_le_sum; intro f hf
                  apply Finset.sum_le_sum; intro χ hχ
                  exact hA_bound f hf χ hχ
          have hSnonneg : 0 ≤ S_orig := by
            apply Finset.sum_nonneg; intro f hf
            apply Finset.sum_nonneg; intro χ hχ
            exact norm_nonneg _
          calc S_orig ^ 2 ≤ (∑ f ∈ Blk, ∑ χ ∈ prim f,
              Real.sqrt (((M f χ).divisors.card : ℝ)) * Real.sqrt (∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2)) ^ 2 := pow_le_pow_left₀ hSnonneg hsum_le 2
            _ ≤ T1 * T2 := hcs
        have hT1 : T1 ≤ 4 * Q' ^ 2 * x ^ (1 / 100 : ℝ) := by
          have hMle2x : ∀ f χ, (M f χ : ℝ) ≤ 2 * x := by
            intro f χ; have hM := (hMHZ f χ).2.1; rw [Real.rpow_one] at hM; have hxpow_nonneg : 0 ≤ x ^ (θ - 1 / 2) := Real.rpow_nonneg (by linarith) _
            have hxpow_le : x ^ (θ - 1 / 2) ≤ x := by
              calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                _ = x := Real.rpow_one x
            have : x ^ (θ - 1 / 2) / Real.log x ≤ x ^ (θ - 1 / 2) := by
              rw [div_le_iff₀ hlogpos]; exact le_mul_of_one_le_right hxpow_nonneg hlog1
            linarith
          calc T1 = ∑ f ∈ Blk, ∑ χ ∈ prim f, ((M f χ).divisors.card : ℝ) := rfl
            _ ≤ ∑ f ∈ Blk, ∑ χ ∈ prim f, x ^ (1 / 100 : ℝ) := by
              apply Finset.sum_le_sum; intro f hf
              apply Finset.sum_le_sum; intro χ hχ
              exact hτx (M f χ) (hMHZ f χ).1 (hMle2x f χ)
            _ = (∑ f ∈ Blk, ∑ χ ∈ prim f, (1 : ℝ)) * x ^ (1 / 100 : ℝ) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro f hf
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro χ hχ
              ring
            _ ≤ (4 * Q' ^ 2) * x ^ (1 / 100 : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa [Blk, prim, Q] using ppsPart_pair_card_le Q' hQge1
        have hT2 : T2 ≤ 6144 * x ^ θ * (Real.log x) ^ 2 * ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := by
              have hT2_le : T2 ≤ ∑ d ∈ Finset.Icc 1 D, ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2 := by
                        calc T2 = ∑ f ∈ Blk, ∑ χ ∈ prim f,
                              ∑ d ∈ (M f χ).divisors, ‖Bd f χ d‖ ^ 2 := rfl
                          _ = ∑ f ∈ Blk, ∑ χ ∈ prim f, ∑ d ∈ (M f χ).divisors, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2 := by
                                    apply Finset.sum_congr rfl; intro f hf
                                    apply Finset.sum_congr rfl; intro χ hχ
                                    apply Finset.sum_congr rfl; intro d hd
                                    rw [hBd_window f χ d]
                          _ ≤ ∑ f ∈ Blk, ∑ χ ∈ prim f, ∑ d ∈ Finset.Icc 1 D, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2 := by
                                    apply Finset.sum_le_sum; intro f hf
                                    apply Finset.sum_le_sum; intro χ hχ
                                    apply Finset.sum_le_sum_of_subset_of_nonneg
                                    · intro d hd
                                      have hdvd : d ∣ M f χ := (Nat.mem_divisors.mp hd).1; have hMpos : 0 < M f χ := by have := (hMHZ f χ).1; omega
                                      have hdne : d ≠ 0 := by
                                        intro h0; subst d
                                        have hzero : M f χ = 0 := Nat.eq_zero_of_zero_dvd hdvd; omega
                                      exact Finset.mem_Icc.mpr ⟨by omega, hdiv_le_D f χ d hd⟩
                                    · intro d hd hnot; positivity
                          _ = ∑ d ∈ Finset.Icc 1 D, ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2 := by
                                    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro f hf
                                    rw [Finset.sum_comm]
              calc T2 ≤ ∑ d ∈ Finset.Icc 1 D,
                    ∑ f ∈ Blk, ∑ χ ∈ prim f, ‖∑ m ∈ Finset.Icc 1 Mmax, c d m * χ (m : ZMod f) * (if Z f χ < (m : ℝ) ∧ (m : ℝ) ≤ Z f χ + H f χ then (1 : ℂ) else 0)‖ ^ 2 := hT2_le
                _ ≤ ∑ d ∈ Finset.Icc 1 D, 6144 * x ^ θ * (Real.log x) ^ 2 * ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := Finset.sum_le_sum hsecond
                _ = 6144 * x ^ θ * (Real.log x) ^ 2 * ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 := by
                        rw [Finset.mul_sum]
        have hsaving : (1 / 50 : ℝ) ≤ (1 - θ) / 8 + ε / 4 := by
          have h1 : (1 / 40 : ℝ) ≤ (1 - θ) / 8 + ε / 4 := by
            by_cases hε4 : (1 / 4 : ℝ) ≤ ε
            · have : 0 ≤ (1 - θ) / 8 := by nlinarith
              nlinarith
            · have hθle : θ ≤ 4 / 5 + 4 * ε / 5 := by
                have : (5 * θ - 3) / 2 ≤ 1 / 2 + 2 * ε := by linarith
                linarith
              nlinarith
          linarith
        have hexp_le : θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200 ≤ θ - 1 / 200 := by
          have ha : a = (5 * θ - 3) / 2 - ε := rfl; linarith [hsaving, ha]
        have hlog_ge_one : (1 : ℝ) ≤ Real.log x := hlog1; have hT1_nonneg : 0 ≤ T1 := by
          apply Finset.sum_nonneg; intro f hf
          apply Finset.sum_nonneg; intro χ hχ
          exact Nat.cast_nonneg _
        have hT2_nonneg : 0 ≤ T2 := by
          apply Finset.sum_nonneg; intro f hf
          apply Finset.sum_nonneg; intro χ hχ
          apply Finset.sum_nonneg; intro d hd
          exact sq_nonneg _
        have hfinal_sq : S_orig ^ 2 ≤ (2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7) ^ 2 := by
              have hT2' : T2 ≤ 2048 * 6144 * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) * (Real.log x) ^ 7 := by
                    refine hT2.trans ?_
                    calc 6144 * x ^ θ * (Real.log x) ^ 2 *
                          ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc 1 Mmax, ‖c d m‖ ^ 2 ≤ 6144 * x ^ θ * (Real.log x) ^ 2 * (2048 * x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.sqrt (T : ℝ) * (Real.log x) ^ 5) := by
                                apply mul_le_mul_of_nonneg_left hEsum; positivity
                      _ = 2048 * 6144 * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) * (Real.log x) ^ 7 := by
                              have hxadd : x ^ θ * (x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ)) = x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) := by
                                    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
                              calc 6144 * x ^ θ * (Real.log x) ^ 2 *
                                  (2048 * x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ) * Real.sqrt (T : ℝ) * (Real.log x) ^ 5) = 2048 * 6144 * (x ^ θ * (x ^ (2 * (1 / 100 : ℝ)) * x ^ (1 / 2 : ℝ))) * Real.sqrt (T : ℝ) * ((Real.log x) ^ 2 * (Real.log x) ^ 5) := by ring
                                _ = 2048 * 6144 * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * Real.sqrt (T : ℝ) * (Real.log x) ^ 7 := by
                                        rw [hxadd]; congr 1; ring_nf
              have hTquarter : Real.sqrt (T : ℝ) ≤ x ^ (a / 2) := by
                have hTL : (T : ℝ) ≤ x ^ a := by
                  have hTL' : T ≤ L := hjL; have hLle : (L : ℝ) ≤ x ^ a := Nat.floor_le (Real.rpow_nonneg (by linarith) a)
                  exact (by exact_mod_cast hTL' : (T : ℝ) ≤ (L : ℝ)).trans hLle
                have h1 : Real.sqrt (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
                rw [h1]
                calc (T : ℝ) ^ (1 / 2 : ℝ) ≤ (x ^ a) ^ (1 / 2 : ℝ) :=
                      Real.rpow_le_rpow (by positivity) hTL (by norm_num)
                  _ = x ^ (a / 2) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
              have hT2_sqrt : Real.sqrt T2 ≤ Real.sqrt (2048 * 6144) * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4) * (Real.log x) ^ (7 / 2 : ℝ) := by
                have hT2_final : T2 ≤ 2048 * 6144 * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * x ^ (a / 2) * (Real.log x) ^ 7 := by
                  refine hT2'.trans ?_
                  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hlogpos) 7)
                  apply mul_le_mul_of_nonneg_left hTquarter
                  positivity
                have hroot := Real.sqrt_le_sqrt hT2_final; have hprod : (2048 * 6144 : ℝ) * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * x ^ (a / 2) * (Real.log x) ^ 7 = (2048 * 6144) * ((x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4)) ^ 2) * (((Real.log x) ^ (7 / 2 : ℝ)) ^ 2) := by
                  have hxpow : (x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4)) ^ 2 = x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2 + a / 2) := by
                    rw [← Real.rpow_mul_natCast hxpos.le (θ / 2 + 1 / 4 + 1 / 100 + a / 4) 2]
                    congr 1
                    push_cast
                    ring
                  have hxsplit : x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2 + a / 2) = x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * x ^ (a / 2) := by
                    rw [← Real.rpow_add hxpos]
                  have hlogpow2 : ((Real.log x) ^ (7 / 2 : ℝ)) ^ 2 = (Real.log x) ^ 7 := by
                    rw [← Real.rpow_mul_natCast (le_of_lt hlogpos) (7 / 2) 2]; rw [show 7 / 2 * ((2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num]
                    rw [Real.rpow_natCast]
                  rw [hxpow, hlogpow2, hxsplit]; ring
                have heq : Real.sqrt (2048 * 6144 * x ^ (θ + 2 * (1 / 100 : ℝ) + 1 / 2) * x ^ (a / 2) * (Real.log x) ^ 7) = Real.sqrt (2048 * 6144) * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4) * (Real.log x) ^ (7 / 2 : ℝ) := by
                  rw [hprod]; rw [Real.sqrt_mul (by positivity)]
                  rw [Real.sqrt_mul (by positivity)]
                  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
                exact hroot.trans (le_of_eq heq)
              have hT1_sqrt : Real.sqrt T1 ≤ 2 * Q' * x ^ (1 / 200 : ℝ) := by
                have hsq : T1 ≤ (2 * Q' * x ^ (1 / 200 : ℝ)) ^ 2 := by
                  have hxpow : (x ^ (1 / 200 : ℝ)) ^ 2 = x ^ (1 / 100 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
                  refine hT1.trans (le_of_eq ?_)
                  calc 4 * Q' ^ 2 * x ^ (1 / 100 : ℝ)
                      = (2 * Q') ^ 2 * (x ^ (1 / 200 : ℝ)) ^ 2 := by rw [hxpow]; ring
                    _ = (2 * Q' * x ^ (1 / 200 : ℝ)) ^ 2 := by ring
                have h := Real.sqrt_le_sqrt hsq
                rwa [Real.sqrt_sq (by positivity)] at h
              have hS_le : S_orig ≤ Real.sqrt T1 * Real.sqrt T2 := by
                have h := Real.sqrt_le_sqrt hS_sq; rw [Real.sqrt_mul hT1_nonneg T2] at h
                calc S_orig ≤ |S_orig| := le_abs_self S_orig
                  _ = Real.sqrt (S_orig ^ 2) := (Real.sqrt_sq_eq_abs S_orig).symm
                  _ ≤ Real.sqrt T1 * Real.sqrt T2 := h
              have hb_nonneg : 0 ≤ 2 * Q' * x ^ (1 / 200 : ℝ) := by
                exact mul_nonneg (mul_nonneg (by norm_num) hQpos.le) (Real.rpow_nonneg hxpos.le _)
              have h1 := mul_le_mul hT1_sqrt hT2_sqrt (Real.sqrt_nonneg T2) hb_nonneg; have h2 : S_orig ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) * (Real.log x) ^ (7 / 2 : ℝ) := by
                    refine hS_le.trans (h1.trans (le_of_eq ?_))
                    have hxadd : x ^ (1 / 200 : ℝ) * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4) = x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) := by
                          rw [← Real.rpow_add hxpos]; congr 1; ring
                    calc (2 * Q' * x ^ (1 / 200 : ℝ)) *
                          (Real.sqrt (2048 * 6144) * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4) * (Real.log x) ^ (7 / 2 : ℝ)) = 2 * Real.sqrt (2048 * 6144) * Q' * (x ^ (1 / 200 : ℝ) * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4)) * (Real.log x) ^ (7 / 2 : ℝ) := by ring
                      _ = _ := by rw [hxadd]
              have hlog_le : (Real.log x) ^ (7 / 2 : ℝ) ≤ (Real.log x) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
              have hpow_le : x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) ≤ x ^ (θ - 1 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le; have h3 : 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) * (Real.log x) ^ (7 / 2 : ℝ) ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200 : ℝ) * (Real.log x) ^ (7 : ℝ) := by
                      have hstep1 : 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) * (Real.log x) ^ (7 / 2 : ℝ) ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ / 2 + 1 / 4 + 1 / 100 + a / 4 + 1 / 200) * (Real.log x) ^ (7 : ℝ) := by
                              apply mul_le_mul_of_nonneg_left hlog_le
                              positivity
                      refine hstep1.trans ?_
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      apply mul_le_mul_of_nonneg_left hpow_le
                      positivity
              have h4 : 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200 : ℝ) * (Real.log x) ^ (7 : ℝ) = 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 := by
                    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have hS : S_orig ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200 : ℝ) * (Real.log x) ^ (7 : ℝ) := h2.trans h3; have hS0 : 0 ≤ S_orig := by
                apply Finset.sum_nonneg
                intro f hf; apply Finset.sum_nonneg
                intro χ hχ; exact norm_nonneg _
              rw [h4] at hS; exact pow_le_pow_left₀ hS0 hS 2
        have hfinal : S_orig ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 := by
          have hS0 : 0 ≤ S_orig := by
            apply Finset.sum_nonneg
            intro f hf; apply Finset.sum_nonneg
            intro χ hχ; exact norm_nonneg _
          have h := Real.sqrt_le_sqrt hfinal_sq; rw [Real.sqrt_sq hS0, Real.sqrt_sq (show 0 ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 by positivity)] at h
          exact h
        simpa [S_orig, Blk, prim, L, a] using hfinal
open Classical in
private lemma ppsPart_higher_inner_eq {f : ℕ} (χ : DirichletCharacter ℂ f) (l : ℕ) (z h : ℝ) : (∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) = ∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n => (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ (ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        classical
        rw [Finset.sum_filter, Finset.sum_filter]; apply Finset.sum_congr rfl
        intro n hn; by_cases hbase : (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
        · obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hbase
          by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
          · simp [ha, hb, hc, hd, hΛ]
          · simp [ha, hb, hc, hd, hΛ]
        · have hnot : ¬ ((z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ (ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)) := by
                  tauto
          rw [if_neg hbase, if_neg hnot]
private theorem ppsPart_main_generic
    (P : ℕ → Prop) [DecidablePred P] (hPpos : ∀ n, P n → 1 ≤ n)
    (hcount : ∀ (x : ℝ), 3 ≤ x → ∀ (L j d : ℕ), 1 ≤ d → ∀ (Q : Finset (ℕ × ℕ)), (∀ p ∈ Q, p.1 ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) ∧ P p.2 ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x) → (Q.card : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2) : ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B → ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ K * Q' * x ^ θ / log x ^ (A + 6) := by
            intro θ ε A hε hθ1 hθ2 hA hle; obtain ⟨Xτ, hXτnn, hτ0⟩ := ppsPart_divisors_card_le_of_le (δ := 1 / 200) (by norm_num)
            obtain ⟨Kabs, hKabs, Xabs, hXabs1, hXabs⟩ := ppsPart_absorb_log θ A (2 * Real.sqrt (2048 * 6144)) 7 (1 / 200)
                (by positivity) (by norm_num) (by norm_num) (by linarith)
            refine ⟨1, one_pos, 1, one_pos, Kabs, hKabs, max (max 3 Xabs) (Xτ / 2), ?_⟩
            intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj; have hx3 : 3 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx); have hXabs_le : Xabs ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx); have hXτ_le : Xτ ≤ 2 * x := by
              have h : Xτ / 2 ≤ x := le_trans (le_max_right _ _) hx; linarith
            have hx2 : (2 : ℝ) ≤ x := by linarith
            have hτx : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * x → (m.divisors.card : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
              intro m hm1 hm2; have h := hτ0 (2 * x) hXτ_le m hm1 hm2; have hsplit : (2 * x : ℝ) ^ (1 / 200 : ℝ) = (2 : ℝ) ^ (1 / 200 : ℝ) * x ^ (1 / 200 : ℝ) := by
                    rw [Real.mul_rpow (by norm_num) (by linarith)]
              rw [hsplit] at h; have h2le : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ x ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by norm_num) hx2 (by norm_num)
              have hxnn : 0 ≤ x ^ (1 / 200 : ℝ) := Real.rpow_nonneg (by linarith) _
              have hprod : (2 : ℝ) ^ (1 / 200 : ℝ) * x ^ (1 / 200 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
                calc (2 : ℝ) ^ (1 / 200 : ℝ) * x ^ (1 / 200 : ℝ)
                    ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_right h2le hxnn
                  _ = x ^ (1 / 100 : ℝ) := by
                      rw [← Real.rpow_add (by linarith)]
                      congr 1
                      norm_num
              exact h.trans hprod
            have hQ1' : Real.log x ≤ Q' := by
              simpa [Real.rpow_one] using hQ1
            have hQ2' : Q' ≤ x ^ (θ - 1 / 2) / Real.log x := by
              simpa [Real.rpow_one] using hQ2
            have hmain := ppsPart_main_bound θ ε hε hθ1 hθ2 hle P hPpos hcount x hx3 hτx
              g hg M H Z hMHZ Q' hQ1 hQ2 j hj
            have hQ'nonneg : 0 ≤ Q' := by
              have hlog1 : 1 ≤ Real.log x := by
                rw [Real.le_log_iff_exp_le (by linarith)]
                have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; linarith
              exact (show (0 : ℝ) ≤ 1 by norm_num).trans (hlog1.trans hQ1')
            have habs := hXabs x hXabs_le; have habs' : 2 * Real.sqrt (2048 * 6144) * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 ≤ Kabs * x ^ θ / (Real.log x) ^ (A + 6) := by
                  simpa [Real.rpow_natCast] using habs
            calc (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
                  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                        (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤ 2 * Real.sqrt (2048 * 6144) * Q' * x ^ (θ - 1 / 200) * (Real.log x) ^ 7 := hmain
              _ = Q' * (2 * Real.sqrt (2048 * 6144) * x ^ (θ - 1 / 200) * (Real.log x) ^ 7) := by ring
              _ ≤ Q' * (Kabs * x ^ θ / (Real.log x) ^ (A + 6)) := by
                  apply mul_le_mul_of_nonneg_left habs' hQ'nonneg
              _ = Kabs * Q' * x ^ θ / (Real.log x) ^ (A + 6) := by ring
open Classical in
private theorem ppsPart_proof_squares : ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B → ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ K * Q' * x ^ θ / log x ^ (A + 6) := by
            classical
            refine ppsPart_main_generic (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2) ?_ ?_
            · intro n hn
              obtain ⟨p, hp, rfl⟩ := hn
              have hpos : 0 < p ^ 2 := pow_pos hp.pos 2; omega
            · intro x hx L j d hd Q hQ
              have hx1 : (1 : ℝ) ≤ x := by linarith
              have hlog1 : (1 : ℝ) ≤ Real.log x := by
                rw [Real.le_log_iff_exp_le (by linarith)]
                have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; linarith
              have hbase := ppsPart_count_sq x hx1 L j d hd Q hQ; have hA : 0 ≤ Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by positivity
              have hB : 0 ≤ (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by positivity
              have hlogsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
              have hAB : 8 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + 4 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by
                      have h1 : 8 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + 4 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) := by
                              have hA0 : 0 ≤ Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by positivity
                              have hB0 : 0 ≤ (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) := by positivity
                              have hlhs : 8 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + 4 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) = 8 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) + 4 * ((((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) := by ring
                              rw [hlhs]; have hexp : 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) = 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) + 32 * ((((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) := by ring
                              rw [hexp]; linarith [hA0, hB0]
                      have h2 : 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by
                              have := mul_le_mul_of_nonneg_left hlogsq (by positivity : 0 ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)))
                              simpa using this
                      linarith
              exact hbase.trans hAB
open Classical in
private theorem ppsPart_proof_higher : ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B → ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ K * Q' * x ^ θ / log x ^ (A + 6) := by
            classical
            intro θ ε A hε hθ1 hθ2 hA hle; let P : ℕ → Prop := fun n => ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
            have hPpos : ∀ n, P n → 1 ≤ n := by
              intro n hn; have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := hn.1; rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ; rw [isPrimePow_nat_iff] at hΛ; obtain ⟨p, k, hp, hk0, hnk⟩ := hΛ
              have hpos : 0 < p ^ k := pow_pos hp.pos k; omega
            have hcount : ∀ (x : ℝ), 3 ≤ x → ∀ (L j d : ℕ), 1 ≤ d → ∀ (Q : Finset (ℕ × ℕ)), (∀ p ∈ Q, p.1 ∈ (Finset.Icc 1 L).filter (fun l => d ∣ l ∧ Nat.log 2 l = j) ∧ P p.2 ∧ x / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * x) → (Q.card : ℝ) ≤ 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by
                      intro x hx L j d hd Q hQ; have h := ppsPart_count_higher x hx L j d hd Q (by
                        intro p hp; obtain ⟨hS, hP, hwin1, hwin2⟩ := hQ p hp
                        obtain ⟨hΛ, hnprime, hnsq⟩ := hP
                        obtain ⟨q, k, hq, hk3, hqk⟩ := ppsPart_higher_exists_pow hΛ hnprime hnsq
                        exact ⟨hS, ⟨q, k, hq, hk3, hqk⟩, hwin1, hwin2⟩)
                      have hfac : 32 * Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 + 32 * (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) * (Real.log x) ^ 2 = 32 * (Real.sqrt x * Real.sqrt (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ) + (((2 : ℕ) ^ j : ℕ) : ℝ) / (d : ℝ)) * (Real.log x) ^ 2 := by ring
                      rw [← hfac]; exact h
            have hgeneric := ppsPart_main_generic P hPpos hcount θ ε A hε hθ1 hθ2 hA hle; obtain ⟨B, hB, r, hr, K, hK, x0, hx0⟩ := hgeneric
            refine ⟨B, hB, r, hr, K, hK, x0, ?_⟩
            intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj; have heq : (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) = (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ P n)), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
                          apply Finset.sum_congr rfl; intro f hf
                          apply Finset.sum_congr rfl; intro χ hχ
                          congr 1
                          apply Finset.sum_congr rfl; intro l hl
                          rw [ppsPart_higher_inner_eq χ l (Z f χ) (H f χ)]
            rw [heq]; exact hx0 x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj

open Classical in
/-- LEAF: the higher prime power part of one binary logarithm block. Same block, same
bound and same one extra logarithm as the prime part, for the complementary inner
indices, where the von Mangoldt weight is supported on proper prime powers. The inner
indices zero and one contribute nothing, so this is the smaller prime power error step
of the block argument. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    ppsPart_proof_squares
      θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    ppsPart_proof_higher
      θ ε A hε hθ1 hθ2 hA hle
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1, K1 + K2,
    by positivity, max (max x1 x2) 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxa : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxb : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx3)
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨hM1, hMB, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    exact ⟨hM1, hMB.trans (hdiv _ _ (le_max_left _ _)), hH0, hHy, hZ1, hZ2⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨hM1, hMB, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    exact ⟨hM1, hMB.trans (hdiv _ _ (le_max_right _ _)), hH0, hHy, hZ1, hZ2⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have hcut := splitPPS3_prime_square_cut
    θ ε x g M H Z Q' j
  have key1 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12 j hj
  have key2 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22 j hj
  have hfin : K1 * Q' * x ^ θ / Real.log x ^ (A + 6) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 6) := by ring
  exact hcut.trans ((add_le_add key1 key2).trans hfin.le)

open Classical in
/-- Assembly of the split: the coprime removal leaf, the two block part leaves, and the
logarithmic budget of one extra logarithm against the number of binary logarithm blocks
of the l sum. -/
theorem leaf_wu_R2_large_dyadic_pps_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, H1⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, H2⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_power_part θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨K3, hK3, x3, H3⟩ :=
    leaf_wu_R2_large_dyadic_pps_coprime_removal θ ε A hε hθ1 hθ2 hA hle (max B1 B2)
      (lt_max_of_lt_left hB1)
  have hK12 : (0 : ℝ) < K1 + K2 := add_pos hK1 hK2
  have hKpos : (0 : ℝ) < K3 + 3 * (K1 + K2) :=
    add_pos hK3 (mul_pos (by norm_num : (0 : ℝ) < 3) hK12)
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    K3 + 3 * (K1 + K2), hKpos, max (max (max x1 x2) x3) 3, ?_⟩
  intro x hx g hg M H Z hMHZ Q' hFQ' hQQ
  have hx3 : 3 ≤ x := by
    linarith [hx, le_max_right (max (max x1 x2) x3) 3]
  have hxa : x1 ≤ x := by
    linarith [hx, le_max_left x1 x2, le_max_left (max x1 x2) x3,
      le_max_left (max (max x1 x2) x3) 3]
  have hxb : x2 ≤ x := by
    linarith [hx, le_max_right x1 x2, le_max_left (max x1 x2) x3,
      le_max_left (max (max x1 x2) x3) 3]
  have hxc : x3 ≤ x := by
    linarith [hx, le_max_right (max x1 x2) x3, le_max_left (max (max x1 x2) x3) 3]
  have hx1 : 1 ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogx0 : Real.log x ≠ 0 := ne_of_gt hlogpos
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c', d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c', d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hFQ'
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 := hQQ.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hFQ'
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 := hQQ.trans (hdiv _ _ (le_max_right _ _))
  have hQ1 : 1 ≤ Q' := (Real.one_le_rpow hlog hr1.le).trans hQ11
  have hQ'0 : (0 : ℝ) < Q' := lt_of_lt_of_le zero_lt_one hQ1
  have hxθ0 : (0 : ℝ) < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hP6 : (0 : ℝ) < Real.log x ^ (A + 6) := Real.rpow_pos_of_pos hlogpos (A + 6)
  have hP5 : (0 : ℝ) < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hlogpos (A + 5)
  have hL5z : Real.log x ^ (A + 5) ≠ 0 := ne_of_gt hP5
  have hR6 : (0 : ℝ) ≤ (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) :=
    div_nonneg (mul_nonneg (mul_nonneg hK12.le hQ'0.le) hxθ0.le) hP6.le
  set g' : ℕ → ℝ := fun l => if (l : ℝ) ≤ x ^ (1 / 2 + ε) then g l else 0 with hg'
  have hg'1 : ∀ n, |g' n| ≤ 1 := by
    intro n
    simp only [hg']
    split_ifs
    · exact hg n
    · simp
  have hg'2 : ∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g' l = 0 := by
    intro l hl
    simp only [hg']
    rw [if_neg (not_le.mpr hl)]
  have hgg : ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, g l = g' l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have h1 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      le_trans (Nat.cast_le.mpr hl.2) (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h2 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hle
    simp only [hg']
    rw [if_pos (le_trans h1 h2)]
  simp only [splitPPS_wuEm_congr hgg]
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 LL + 1 with hJ
  set Sn : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSn
  set SnP : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          (Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
            n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSnP
  set SnN : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          (Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
            ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSnN
  have hrem := H3 x hxc g' hg'1 hg'2 M H Z hMHZ Q' hQ1 hQQ
  have hblock : ∀ (j : ℕ) (f : ℕ) (χ : DirichletCharacter ℂ f) (l : ℕ),
      l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) →
        Sn f χ l = SnP f χ l + SnN f χ l := by
    intro j f χ l hl
    simp only [hSn, hSnP, hSnN]
    rw [splitPPS_inner_cut χ (Z f χ) (H f χ) l]
    ring
  have hcut : ∀ (j : ℕ) (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ ≤ ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖ :=
    fun j f χ => splitPPS_norm_cut (fun l hl => hblock j f χ l hl)
  have hj : ∀ j ∈ range J,
      ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
        (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) := by
    intro j hjr
    by_cases h2j : 2 ^ j ≤ LL
    · have key1 := H1 x hxa g' hg'1 hg'2 M H Z hMHZ1 Q' hQ11 hQ12 j h2j
      have key2 := H2 x hxb g' hg'1 hg'2 M H Z hMHZ2 Q' hQ21 hQ22 j h2j
      calc ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖)
          = ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ +
            ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖ := by
            simp only [Finset.sum_add_distrib]
        _ ≤ K1 * Q' * x ^ θ / log x ^ (A + 6) + K2 * Q' * x ^ θ / log x ^ (A + 6) := add_le_add key1 key2
        _ = (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) := by ring
    · have hSje : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
        (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) = ∅ := by
        intro f χ
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        exfalso
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        have hl0 : l ≠ 0 := by omega
        have hpp : 2 ^ Nat.log 2 l ≤ l := Nat.pow_log_le_self 2 hl0
        rw [hl.2.2] at hpp
        exact h2j (hpp.trans hl.1.2)
      rw [Finset.sum_eq_zero]
      · exact hR6
      · intro f _
        refine Finset.sum_eq_zero (fun χ _ => ?_)
        rw [hSje f χ]
        simp
  have hL2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hJle : (J : ℝ) ≤ 3 * Real.log x := by
    rcases Nat.eq_zero_or_pos LL with h0 | hpos
    · rw [hJ, h0, Nat.log_zero_right]
      push_cast
      linarith
    · have hp : 2 ^ Nat.log 2 LL ≤ LL := Nat.pow_log_le_self 2 (by omega)
      have hLLx : (LL : ℝ) ≤ x := by
        refine (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans ?_
        calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = x := Real.rpow_one x
      have h2x : ((2 : ℝ) ^ Nat.log 2 LL) ≤ x := by
        exact_mod_cast (show ((2 ^ Nat.log 2 LL : ℕ) : ℝ) ≤ x from
          (Nat.cast_le.mpr hp).trans hLLx)
      have hL2L : (Nat.log 2 LL : ℝ) * Real.log 2 ≤ Real.log x := by
        have hlogpow := Real.log_le_log
          (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 LL)) h2x
        rwa [Real.log_pow] at hlogpow
      have hhalf : (1 / 2 : ℝ) * (Nat.log 2 LL : ℝ) ≤ Real.log x := by
        have h1 : (Nat.log 2 LL : ℝ) * (1 / 2) ≤ (Nat.log 2 LL : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hL2half (Nat.cast_nonneg (Nat.log 2 LL))
        linarith
      have hres : (Nat.log 2 LL : ℝ) ≤ 2 * Real.log x := by linarith
      rw [hJ]
      push_cast
      linarith
  have hpow : Real.log x ^ (A + 6) = Real.log x ^ (A + 5) * Real.log x := by
    rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hlogpos, Real.rpow_one]
  have hmain : ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
      ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) := by
    calc _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ =>
            splitPPS_norm_blocks LL J (M f χ) (fun l hl => by
              rw [hJ]
              have hm := Nat.log_mono_right (b := 2) hl
              omega) (Sn f χ)))
      _ = ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun f _ =>
            Finset.sum_le_sum (fun χ _ => hcut j f χ)))
  have hb4 : ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
      3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) := by
    have h2 : ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
        J * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) := by
      refine le_trans (Finset.sum_le_sum hj) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : J * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) ≤
        3 * Real.log x * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) :=
      mul_le_mul_of_nonneg_right hJle hR6
    have h4 : 3 * Real.log x * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) =
        3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) := by
      rw [hpow]
      field_simp
    exact le_trans (le_trans h2 h3) (le_of_eq h4)
  have hfin : ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ + K3 * Q' * x ^ θ / log x ^ (A + 5) ≤
      (K3 + 3 * (K1 + K2)) * Q' * x ^ θ / log x ^ (A + 5) := by
    have h1 := add_le_add (le_trans hmain hb4)
      (le_refl (K3 * Q' * x ^ θ / log x ^ (A + 5)))
    calc _ ≤ 3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) + K3 * Q' * x ^ θ / log x ^ (A + 5) := h1
      _ = (K3 + 3 * (K1 + K2)) * Q' * x ^ θ / log x ^ (A + 5) := by ring
  refine hrem.trans ?_
  exact hfin

#print axioms leaf_wu_R2_large_dyadic_pps_split

end LeanLab.Cai2002
