import LeanLab.AlmostPrimeSums.Decomp616

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-ten upper seed of Decomp616 into three smaller leaves:
the exponent-twelve upper seed and two lower removed-mass band estimates that
combine by the finite Buchstab identity. No existing statement is changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- Removed mass is additive across nested cutoffs. This is the finite
Buchstab count identity rewrapped for real part comparisons. -/
private theorem removed_add {N : ℕ} (hN : 1 < N) {w u z : ℝ}
    (hwu : w ≤ u) (huz : u ≤ z) :
    Finite616.removed N w z =
      Finite616.removed N w u + Finite616.removed N u z := by
  rw [Finite616.removed_eq hN (hwu.trans huz), Finite616.removed_eq hN hwu,
    Finite616.removed_eq hN huz]
  ring

/-- LEAF. Upper seed at exponent twelve. This is the upper endpoint input that
starts the transfer step toward exponent ten. It asks for the exponent-twelve
sifted count to be at most 144.1328 times the main scale up to any positive
relative error. -/
theorem leaf_seed_upper12 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Upper T 12 144.1328 := by
  sorry

/-- LEAF. Lower removed-mass estimate on the upper band. The mass removed
between the integer cutoffs for exponents twelve and eleven is at least 22.4
times the main scale up to any positive relative error. This is the first band
piece subtracted in the transfer from exponent twelve to exponent ten. -/
theorem leaf_removed_lower_12_11 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (22.4 - η) * M T N ≤
        (Finite616.removed N (cutoff N (12 : ℝ)) (cutoff N (11 : ℝ))).re := by
  sorry

/-- LEAF. Lower removed-mass estimate on the lower band. The mass removed
between the integer cutoffs for exponents eleven and ten is at least 20.1328
times the main scale up to any positive relative error. This is the second band
piece subtracted in the transfer from exponent twelve to exponent ten. -/
theorem leaf_removed_lower_11_10 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (20.1328 - η) * M T N ≤
        (Finite616.removed N (cutoff N (11 : ℝ)) (cutoff N (10 : ℝ))).re := by
  sorry

/-- The exponent-ten upper seed follows from the three leaves by adding the two
removed-mass band estimates and applying the proved transfer theorem. -/
theorem seed_upper10_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Upper T 10 101.6 := by
  have hseed : Upper T (12 : ℝ) 144.1328 := leaf_seed_upper12 T hT hTpaper
  have hrem : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (2 * 21.2664 - η) * M T N ≤
        (Finite616.removed N (cutoff N (12 : ℝ)) (cutoff N (10 : ℝ))).re := by
    intro η hη
    have hη2 : 0 < η / 2 := by positivity
    filter_upwards [leaf_removed_lower_12_11 T hT hTpaper (η / 2) hη2,
      leaf_removed_lower_11_10 T hT hTpaper (η / 2) hη2,
      eventually_ge_atTop 2] with N hL hR hN he
    have hN1 : 1 < N := by omega
    have hcut1211 : cutoff N (12 : ℝ) ≤ cutoff N (11 : ℝ) :=
      cutoff_antitone (by omega : 1 ≤ N) (by norm_num) (by norm_num)
    have hcut1110 : cutoff N (11 : ℝ) ≤ cutoff N (10 : ℝ) :=
      cutoff_antitone (by omega : 1 ≤ N) (by norm_num) (by norm_num)
    have hadd := removed_add hN1 hcut1211 hcut1110
    have hsum : (2 * 21.2664 - η) * M T N =
        (22.4 - η / 2) * M T N + (20.1328 - η / 2) * M T N := by ring
    have hL' := hL he
    have hR' := hR he
    rw [hadd, Complex.add_re, hsum]
    linarith
  have hmain := upper_of_removed T (10 : ℝ) (12 : ℝ) 144.1328 21.2664
    (by norm_num) (by norm_num) hseed hrem
  have hc : 144.1328 - 2 * 21.2664 = (101.6 : ℝ) := by norm_num
  rwa [hc] at hmain

end LeanLab.AlmostPrimeSums.Decomp616
