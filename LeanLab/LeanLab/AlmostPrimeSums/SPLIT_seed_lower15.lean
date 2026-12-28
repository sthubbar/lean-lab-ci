import LeanLab.AlmostPrimeSums.Decomp616

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-fifteen lower seed of Decomp616 into smaller leaves:
the strict-cutoff set identity, the half-range lower count on the first half of
the finite sifted sequence, and the reflection identity that pairs its two halves.
No existing statement is changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- LEAF. Strict cutoff conversion. The sifted set at exponent fifteen is the
coprime interval filtered by the absence of every prime divisor p with
p at most N to the one fifteenth. This is the exact finite set identity that
translates the strict integer cutoff into the prime condition. -/
theorem leaf_sifted_fifteen_as_aset (N : ℕ) :
    Finite616.sifted N (cutoff N (15 : ℝ)) =
      (TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n)) := by
  sorry

/-- LEAF. Lower count on the first half of the sifted sequence. On indices with
2 n < N, the count of surviving pairs is at least half the printed coefficient
112.49985 times the main scale, up to any positive relative error. This is the
analytic lower sieve estimate restricted to the first half of the pair range. -/
theorem leaf_lower15_low (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      112.49985 * M T N ≤
        ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
              ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) +
          η * M T N := by
  sorry

/-- LEAF. Reflection symmetry of the two halves. For every even N at least four,
the map n to N minus n pairs the surviving indices with 2 n < N and those with
not 2 n < N in the filtered set, so the two half-cardinalities are equal. -/
theorem leaf_sifted_fifteen_half_reflect {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) := by
  sorry

/-- The exponent-fifteen lower seed follows from the three leaves: rewrite the
strict sifted set through the cutoff leaf, split the finite set into its two
half-ranges, use the reflection leaf to equalize their cardinalities, and add
the two half-coefficients of the low-half count. -/
theorem seed_lower15_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Lower T 15 224.9997 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  filter_upwards [leaf_lower15_low T hT hTpaper (η / 2) hη2,
    eventually_ge_atTop 4] with N hlow hN4 he
  have hlowN := hlow he
  rw [leaf_sifted_fifteen_as_aset N]
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
      ¬ p ∣ n * (N - n))
  change (224.9997 : ℝ) * M T N ≤ (S.card : ℝ) + η * M T N
  have href := leaf_sifted_fifteen_half_reflect he hN4
  have hsplit : ((S.filter (fun n => 2 * n < N)).card : ℝ) +
      ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun n => 2 * n < N))
  have hrefS : ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) =
      ((S.filter (fun n => 2 * n < N)).card : ℝ) := by
    simpa only [S] using href
  rw [hrefS] at hsplit
  have hlowS : (112.49985 : ℝ) * M T N ≤
      ((S.filter (fun n => 2 * n < N)).card : ℝ) + η / 2 * M T N := by
    simpa only [S] using hlowN
  have hdouble : (224.9997 : ℝ) * M T N =
      112.49985 * M T N + 112.49985 * M T N := by ring
  rw [hdouble, ← hsplit]
  linarith

end LeanLab.AlmostPrimeSums.Decomp616
