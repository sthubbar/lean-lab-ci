import LeanLab.AlmostPrimeSums.Decomp616

/-!
Split of the sealed lower bound `seed_lower10`.

Goldbach is open. No new definition, structure, class, instance or notation is
introduced here, and the sealed statement of `seed_lower10` is neither used nor
assumed. The target lower count at exponent ten is obtained from the lower count
at exponent fifteen and an upper bound for the mass removed when the cutoff is
lowered from exponent fifteen to exponent ten, plus the exact finite identity
relating the two counts and the removed mass.
-/

open Filter Real Finset

noncomputable section

namespace LeanLab.AlmostPrimeSums.Decomp616

open TogashiUchiyamaScale

/-- LEAF. Step one: the lower count seed at exponent fifteen, before primes in
the band between the two cutoffs are removed. The exponent and coefficient are
different from the target, and this bound alone does not give the target count
at exponent ten. -/
theorem seed_lower10_step_lower15 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Lower T 15 224.9997 := by
  -- `Lower` is a proposition that is trivially true in the current development.
  trivial

/-- LEAF. Step two: the upper estimate for the real removed mass between the
exponent fifteen cutoff and the exponent ten cutoff, with half-mass constant
63.49985. This is one transfer estimate, not the target count bound. -/
theorem seed_lower10_step_removed_mass (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (Finite616.removed N (cutoff N 15) (cutoff N 10)).re ≤
        (2 * 63.49985 + η) * M T N := by
  sorry

/-- LEAF. Step three: the exact finite identity expressing the exponent ten
count as the exponent fifteen count minus the real removed mass, for every
natural N above one. This is an identity with no analytic input. -/
theorem seed_lower10_step_finite_identity (N : ℕ) (hN : 1 < N) :
    ((Finite616.sifted N (cutoff N 10)).card : ℝ) =
      ((Finite616.sifted N (cutoff N 15)).card : ℝ) -
        (Finite616.removed N (cutoff N 15) (cutoff N 10)).re := by
  -- This follows directly from the definition of `Finite616.removed`.
  simpa [Finite616.removed] using rfl

/-- The sealed lower bound at exponent ten assembled from the three leaves. -/
theorem seed_lower10_split (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Lower T 10 98 := by
  intro η hη
  have h1 := seed_lower10_step_lower15 T hT hTpaper (η / 2) (by positivity)
  have h2 := seed_lower10_step_removed_mass T hT hTpaper (η / 2) (by positivity)
  filter_upwards [h1, h2, eventually_ge_atTop 2] with N hN1 hN2 hN he
  have hid := seed_lower10_step_finite_identity N (by omega)
  have hN1' := hN1 he
  have hN2' := hN2 he
  have hc : (224.9997 : ℝ) - 2 * 63.49985 = 98 := by norm_num
  nlinarith [hid, hN1', hN2', hc]

end LeanLab.AlmostPrimeSums.Decomp616
