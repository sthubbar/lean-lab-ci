import LeanLab.Pintz2018.MiddleFrequencyArithmetic847

/-!
# Soundness lemmas for the Pintz middle-frequency checker

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequencyArithmetic847

/-- Every terminal rectangle of a successful check satisfies the supplied local criterion.
The two gluing hypotheses extend that criterion to the complete rectangle. -/
theorem checkBox_induction (kx kt : Int) (P : Int → Int → Int → Int → Prop)
    (hCorners : ∀ l r b t, checkCorners kx kt l r b t = true → P l r b t)
    (hX : ∀ l r b t, P l ((l + r) / 2) b t → P ((l + r) / 2) r b t → P l r b t)
    (hT : ∀ l r b t, P l r b ((b + t) / 2) → P l r ((b + t) / 2) t → P l r b t) :
    ∀ fuel l r b t, checkBox kx kt fuel l r b t = true → P l r b t := by
  intro fuel
  induction fuel with
  | zero =>
      intro l r b t h
      simp [checkBox] at h
  | succ fuel ih =>
      intro l r b t h
      rw [checkBox] at h
      split at h
      next hlocal => exact hCorners l r b t hlocal
      next =>
        split at h
        · dsimp only at h
          split at h
          · rw [Bool.and_eq_true] at h
            exact hX l r b t (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)
          · contradiction
        · rw [Bool.and_eq_true] at h
          exact hT l r b t (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)

/-- Conversion of a rational number rounds outwards after clearing a positive denominator. -/
theorem enclose_bounds (n d : Int) (hd : d ≠ 0) :
    let numerator := if d < 0 then -n else n
    let denominator := if d < 0 then -d else d
    (enclose n d).1 * denominator ≤ numerator * scale ∧
      numerator * scale ≤ (enclose n d).2 * denominator := by
  have rounds (m e : Int) (he : e ≠ 0) :
      (m / e) * e ≤ m ∧ m ≤ (-((-m) / e)) * e := by
    refine ⟨Int.ediv_mul_le m he, ?_⟩
    simpa only [Int.neg_neg, Int.neg_mul] using Int.neg_le_neg (Int.ediv_mul_le (-m) he)
  by_cases h : d < 0
  · have hnd : -d ≠ 0 := by omega
    simpa only [enclose, ite_eq_left h, Int.neg_mul, Int.neg_neg] using
      rounds (-n * scale) (-d) hnd
  · simpa only [enclose, ite_eq_right h] using rounds (n * scale) d hd

/-- The quadratic term loses at most a quarter of the squared interval width. -/
theorem quadratic_chord_bound {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (l r w : R) :
    (1 - w) * l ^ 2 + w * r ^ 2 - ((1 - w) * l + w * r) ^ 2 ≤ (r - l) ^ 2 / 4 := by
  have hs : 0 ≤ (w - 1 / 2) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  have hc : w * (1 - w) ≤ 1 / 4 := by grind
  have hd : 0 ≤ (r - l) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  calc
    _ = (w * (1 - w)) * (r - l) ^ 2 := by grind
    _ ≤ (1 / 4) * (r - l) ^ 2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc hd
    _ = _ := by grind

/-- Lower bounds on the four corners propagate with the sum of the two interpolation losses. -/
theorem bilinear_lower {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (s w d kx kt x0 x1 x00 x01 x10 x11 value : R)
    (hs : 0 ≤ s ∧ s ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (h00 : d ≤ x00) (h01 : d ≤ x01) (h10 : d ≤ x10) (h11 : d ≤ x11)
    (ht0 : (1 - w) * x00 + w * x01 ≤ x0 + kt) (ht1 : (1 - w) * x10 + w * x11 ≤ x1 + kt)
    (hx : (1 - s) * x0 + s * x1 ≤ value + kx) :
    d ≤ value + (kx + kt) := by
  have hw' : 0 ≤ 1 - w := by grind
  have hs' : 0 ≤ 1 - s := by grind
  have mix (u c0 c1 : R) (hc0 : d ≤ c0) (hc1 : d ≤ c1)
      (h : (1 - w) * c0 + w * c1 ≤ u + kt) : d ≤ u + kt := by
    have h0 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hc0 hw'
    have h1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hc1 hw.1
    grind
  have h0 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (mix x0 x00 x01 h00 h01 ht0) hs'
  have h1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (mix x1 x10 x11 h10 h11 ht1) hs.1
  grind

/-- The derivative enclosure at frequency two has strictly negative upper endpoint. -/
theorem frequency_two_slope_enclosure : (frequencyTerms 1024).2.2.2.2 < 0 := by
  decide +kernel

/-- Exact rational budgets for the analytic interpolation and Taylor error allowances. -/
theorem middle_frequency_budgets :
    let m0 : Rat := 8 / 9
    let m1 : Rat := 16 / 35
    let m2 : Rat := 16 / 45
    let m3 : Rat := 64 / 189
    let kx := 2 * m0 * m3 / 3
    let kt := m0 * m3 + m1 * m2
    13 * kx < 3 ∧ 13 * kt < 7 ∧ kx < 1 / 4 ∧ kt < 1 / 2 ∧
      ((11 / 4 : Rat) ^ 5 < 13 ^ 2) ∧
      3 * 10 ^ (25 : Nat) < factorial 26 ∧ 3 * 10 ^ (25 : Nat) < factorial 27 := by
  decide +kernel

end LeanLab.Pintz2018.MiddleFrequencyArithmetic847
