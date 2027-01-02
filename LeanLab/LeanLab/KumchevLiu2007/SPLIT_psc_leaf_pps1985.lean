import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

/-!
Split of the fixed-window progression-error bound over the modulus range up to
x to the power one fortieth into three modulus-range estimates.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.Halupczok2012 LeanLab.Halupczok2012.ShortSiegelWalfisz Finset

/-- LEAF: small-modulus step. Bounds the sum of the progression errors over the
smallest moduli, those q with q at most log x, inside the range from one to
the floor of x to the power one fortieth. -/
theorem psc_small_moduli_sum_estimate :
    ∀ θ A : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 < A →
      ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
          (∀ q, 0 < h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∑ q ∈ (Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊).filter
              (fun q : ℕ => (q : ℝ) ≤ Real.log x),
              ppsTerm (z q) (h q) q (a q) ≤
            C * x ^ θ * Real.log x ^ (-A) := by
  sorry

/-- LEAF: middle-modulus step. Bounds the sum of the progression errors over the
intermediate moduli, those q strictly above log x and at most x to the power one
eightieth, inside the range up to x to the power one fortieth. -/
theorem psc_middle_moduli_sum_estimate :
    ∀ θ A : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 < A →
      ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
          (∀ q, 0 < h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∑ q ∈ (Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊).filter
              (fun q : ℕ => ¬ (q : ℝ) ≤ Real.log x ∧ (q : ℝ) ≤ x ^ (1 / 80 : ℝ)),
              ppsTerm (z q) (h q) q (a q) ≤
            C * x ^ θ * Real.log x ^ (-A) := by
  sorry

/-- LEAF: large-modulus step. Bounds the sum of the progression errors over the
largest moduli, those q strictly above x to the power one eightieth and at most
the floor of x to the power one fortieth. -/
theorem psc_large_moduli_sum_estimate :
    ∀ θ A : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 < A →
      ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
          (∀ q, 0 < h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∑ q ∈ (Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊).filter
              (fun q : ℕ => ¬ (q : ℝ) ≤ Real.log x ∧ ¬ (q : ℝ) ≤ x ^ (1 / 80 : ℝ)),
              ppsTerm (z q) (h q) q (a q) ≤
            C * x ^ θ * Real.log x ^ (-A) := by
  sorry

/-- Assembly of the three modulus-range estimates into the full fixed-window
sum over all moduli from one to the floor of x to the power one fortieth. -/
theorem psc_leaf_pps1985_split : PPS1985Printed := by
  intro θ A hθ hθ1 hA
  obtain ⟨Cs, hCs, hsmall⟩ := psc_small_moduli_sum_estimate θ A hθ hθ1 hA
  obtain ⟨Cm, hCm, hmiddle⟩ := psc_middle_moduli_sum_estimate θ A hθ hθ1 hA
  obtain ⟨Cl, hCl, hlarge⟩ := psc_large_moduli_sum_estimate θ A hθ hθ1 hA
  obtain ⟨Ts, hTs⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨Tm, hTm⟩ := Filter.eventually_atTop.mp hmiddle
  obtain ⟨Tl, hTl⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨Cs + Cm + Cl, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max Ts (max Tm Tl))] with x hx
  have hxTs : Ts ≤ x := le_trans (le_max_left _ _) hx
  have hxTm : Tm ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxTl : Tl ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  intro a h z hgcd hh hz
  have hs := hTs x hxTs a h z hgcd hh hz
  have hm := hTm x hxTm a h z hgcd hh hz
  have hl := hTl x hxTl a h z hgcd hh hz
  let P₁ : ℕ → Prop := fun q => (q : ℝ) ≤ Real.log x
  let P₂ : ℕ → Prop := fun q => (q : ℝ) ≤ x ^ (1 / 80 : ℝ)
  let S : Finset ℕ := Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊
  let f : ℕ → ℝ := fun q => ppsTerm (z q) (h q) q (a q)
  have hsplit₁ : (∑ q ∈ S, f q) =
      (∑ q ∈ S.filter P₁, f q) + (∑ q ∈ S.filter (fun q => ¬ P₁ q), f q) :=
    (Finset.sum_filter_add_sum_filter_not S P₁ f).symm
  have hsplit₂ : (∑ q ∈ S.filter (fun q => ¬ P₁ q), f q) =
      (∑ q ∈ S.filter (fun q => ¬ P₁ q ∧ P₂ q), f q) +
      (∑ q ∈ S.filter (fun q => ¬ P₁ q ∧ ¬ P₂ q), f q) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (S.filter (fun q => ¬ P₁ q)) P₂ f
    simpa only [Finset.filter_filter, and_assoc] using h.symm
  calc
    ∑ q ∈ S, f q
        = (∑ q ∈ S.filter P₁, f q) + (∑ q ∈ S.filter (fun q => ¬ P₁ q), f q) := hsplit₁
    _ = (∑ q ∈ S.filter P₁, f q) +
          ((∑ q ∈ S.filter (fun q => ¬ P₁ q ∧ P₂ q), f q) +
           (∑ q ∈ S.filter (fun q => ¬ P₁ q ∧ ¬ P₂ q), f q)) := by rw [hsplit₂]
    _ ≤ Cs * x ^ θ * Real.log x ^ (-A) +
          (Cm * x ^ θ * Real.log x ^ (-A) + Cl * x ^ θ * Real.log x ^ (-A)) :=
        add_le_add hs (add_le_add hm hl)
    _ = (Cs + Cm + Cl) * x ^ θ * Real.log x ^ (-A) := by ring

end LeanLab.KumchevLiu2007.Task556a
