import LeanLab.AlmostPrimeSums.Decomp616

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-fourteen upper seed of Decomp616 into smaller leaves:
the strict-cutoff set identity, the half-range upper count on the first half of
the finite sifted sequence, and the reflection identity that pairs its two halves.
No existing statement is changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- LEAF. Strict cutoff conversion. The sifted set at exponent fourteen is the
coprime interval filtered by the absence of every prime divisor p with
p at most N to the one fourteenth. This is the exact finite set identity that
translates the strict integer cutoff into the prime condition. -/
theorem leaf_sifted_fourteen_aset (N : ℕ) :
    Finite616.sifted N (cutoff N (14 : ℝ)) =
      (TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n)) := by
  sorry

/-- LEAF. Upper count on the first half of the sifted sequence. On indices with
2 n < N, the count of surviving pairs is at most half the printed coefficient
98.0011 times the main scale, up to any positive relative error. This is the
analytic upper sieve estimate restricted to the first half of the pair range. -/
theorem leaf_upper14_low (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
            ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) ≤
        (98.0011 + η) * M T N := by
  sorry

/-- LEAF. Reflection symmetry of the two halves. For every even N at least four,
the map n to N minus n pairs the surviving indices with 2 n < N and those with
not 2 n < N in the filtered set, so the two half-cardinalities are equal. -/
theorem leaf_sifted_fourteen_half_reflect {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n))).filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) := by
  sorry

/-- The exponent-fourteen upper seed follows from the three leaves: rewrite the
strict sifted set through the cutoff leaf, split the finite set into its two
half-ranges, use the reflection leaf to equalize their cardinalities, and double
the half-range coefficient from 98.0011 to 196.0022. -/
theorem seed_upper14_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Upper T 14 196.0022 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  filter_upwards [leaf_upper14_low T hT hTpaper (η / 2) hη2,
    eventually_ge_atTop 4] with N hup hN4 he
  have hupN := hup he
  rw [leaf_sifted_fourteen_aset N]
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
      ¬ p ∣ n * (N - n))
  change (S.card : ℝ) ≤ (196.0022 + η) * M T N
  have href := leaf_sifted_fourteen_half_reflect he hN4
  have hsplit : ((S.filter (fun n => 2 * n < N)).card : ℝ) +
      ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun n => 2 * n < N))
  rw [href] at hsplit
  have hupS : (((S.filter (fun n => 2 * n < N)).card : ℝ)) ≤
      (98.0011 + η / 2) * M T N := by
    simpa only [S] using hupN
  have h2 : (S.card : ℝ) = 2 * ((S.filter (fun n => 2 * n < N)).card : ℝ) := by
    rw [← hsplit]
    ring
  have hcoef : 2 * (98.0011 + η / 2) = (196.0022 + η) := by ring
  rw [h2]
  have hstep : 2 * (((S.filter (fun n => 2 * n < N)).card : ℝ)) ≤
      2 * ((98.0011 + η / 2) * M T N) := by linarith
  calc 2 * (((S.filter (fun n => 2 * n < N)).card : ℝ))
      ≤ 2 * ((98.0011 + η / 2) * M T N) := hstep
    _ = (196.0022 + η) * M T N := by
        rw [← mul_assoc, hcoef]

end LeanLab.AlmostPrimeSums.Decomp616
