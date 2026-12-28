import LeanLab.AlmostPrimeSums.Decomp616

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-twelve upper seed of Decomp616 into three smaller
leaves: the exponent-fourteen upper endpoint input, the lower removed-mass
estimate on the band between the exponent-fourteen and exponent-twelve integer
cutoffs, and the exact finite count identity that subtracts that band. The three
combine into the sealed statement by ordinary algebra. No existing statement is
changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- LEAF. Upper endpoint input at exponent fourteen. The exponent-fourteen
sifted count is at most 196.0022 times the main scale up to any positive
relative error. This is the larger-exponent endpoint that the transfer step
starts from and subtracts the removed mass from. -/
theorem leaf_seed_upper14 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Upper T 14 196.0022 := by
  sorry

/-- LEAF. Lower removed-mass estimate on the band from exponent fourteen to
exponent twelve. The mass removed between the integer cutoffs for exponents
fourteen and twelve is at least 51.8694 times the main scale up to any positive
relative error. This is the band piece subtracted in the transfer from exponent
fourteen down to exponent twelve. -/
theorem leaf_removed_lower_14_12 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (51.8694 - η) * M T N ≤
        (Finite616.removed N (cutoff N (14 : ℝ)) (cutoff N (12 : ℝ))).re := by
  sorry

/-- LEAF. Exact finite count identity for the two cutoffs. For every natural N
above one the exponent-twelve sifted count is the exponent-fourteen sifted count
minus the real removed mass on the band between the two integer cutoffs. This is
the finite sieve count identity that turns the transfer into ordinary algebra,
with no asymptotic input of its own. -/
theorem leaf_twelve_count_eq_fourteen_sub_removed {N : ℕ} (hN : 1 < N) :
    ((Finite616.sifted N (cutoff N (12 : ℝ))).card : ℝ) =
      ((Finite616.sifted N (cutoff N (14 : ℝ))).card : ℝ) -
        (Finite616.removed N (cutoff N (14 : ℝ)) (cutoff N (12 : ℝ))).re := by
  sorry

/-- The exponent-twelve upper seed follows from the three leaves: take the
exponent-fourteen upper endpoint input and the lower removed-mass band estimate
with half of the relative error each, rewrite the exponent-twelve count through
the exact finite count identity, and subtract. -/
theorem seed_upper12_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Upper T 12 144.1328 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  have hup := leaf_seed_upper14 T hT hTpaper (η / 2) hη2
  have hrem := leaf_removed_lower_14_12 T hT hTpaper (η / 2) hη2
  filter_upwards [hup, hrem, eventually_ge_atTop 2] with N hupN hremN hN he
  have hid := leaf_twelve_count_eq_fourteen_sub_removed (N := N) (by omega : 1 < N)
  have hupN' := hupN he
  have hremN' := hremN he
  have hcomb : (144.1328 + η) * M T N =
      (196.0022 + η / 2) * M T N - (51.8694 - η / 2) * M T N := by ring
  rw [hid, hcomb]
  linarith

end LeanLab.AlmostPrimeSums.Decomp616
