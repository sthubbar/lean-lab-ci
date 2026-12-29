
/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212, primality certification.
Binary Goldbach is open.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open WeierstrassCurve

namespace LeanLab.DtRS1998.Task933

/-- The short Weierstrass curve with coefficients a and b. -/
def shortCurve {R : Type} [Zero R] (a b : R) : Affine R := ⟨0, 0, 0, a, b⟩

/-- A Jacobian triple represents the affine coordinates X / Z² and Y / Z³ for nonzero Z. -/
abbrev JacobianTriple (R : Type) := R × R × R

/-- A Jacobian addition step with the second abscissa scaled by Z² and the slope r / (Z * d). -/
def chord {R : Type} [CommRing R] (P : JacobianTriple R) (u d r : R) :
    JacobianTriple R :=
  let x := r ^ 2 - (P.1 + u) * d ^ 2
  (x, r * (P.1 * d ^ 2 - x) - P.2.1 * d ^ 3, P.2.2 * d)

/-- Doubling in Jacobian coordinates on a short Weierstrass curve. -/
def double {R : Type} [CommRing R] (a : R) (P : JacobianTriple R) :
    JacobianTriple R :=
  chord P P.1 (2 * P.2.1) (3 * P.1 ^ 2 + a * P.2.2 ^ 4)

/-- Add the affine point Q to the Jacobian point P. -/
def addAffine {R : Type} [CommRing R] (P : JacobianTriple R) (Q : R × R) :
    JacobianTriple R :=
  let u := Q.1 * P.2.2 ^ 2
  chord P u (P.1 - u) (P.2.1 - Q.2 * P.2.2 ^ 3)

/-- Positive scalar multiplication by successive halving. A zero last coordinate rejects the result. -/
def mulJacobian {R : Type} [CommRing R] (a : R) (Q : R × R) :
    ℕ → ℕ → JacobianTriple R
  | 0, _ => (0, 0, 0)
  | fuel + 1, k =>
    if k = 0 then (0, 0, 0)
    else if k = 1 then (Q.1, Q.2, 1)
    else
      let D := double a (mulJacobian a Q fuel (k / 2))
      if k % 2 = 0 then D else addAffine D Q

private theorem chord_x {F : Type} [Field F] (P : JacobianTriple F) (u d r : F)
    (hz : P.2.2 ≠ 0) (hd : d ≠ 0) :
    (chord P u d r).1 / (chord P u d r).2.2 ^ 2 =
      (r / (P.2.2 * d)) ^ 2 - P.1 / P.2.2 ^ 2 - u / P.2.2 ^ 2 := by
  dsimp [chord]
  field_simp
  ring

private theorem chord_y {F : Type} [Field F] (P : JacobianTriple F) (u d r : F)
    (hz : P.2.2 ≠ 0) (hd : d ≠ 0) :
    (chord P u d r).2.1 / (chord P u d r).2.2 ^ 3 =
      r / (P.2.2 * d) *
        (P.1 / P.2.2 ^ 2 - (chord P u d r).1 / (chord P u d r).2.2 ^ 2) -
      P.2.1 / P.2.2 ^ 3 := by
  dsimp [chord]
  field_simp

private theorem chord_affine {F : Type} [Field F] [DecidableEq F]
    (a b : F) (P : JacobianTriple F) (u d r : F) (x₂ y₂ : F)
    (hz : P.2.2 ≠ 0) (hd : d ≠ 0)
    (hu : u / P.2.2 ^ 2 = x₂)
    (hs : (shortCurve a b).slope (P.1 / P.2.2 ^ 2) x₂ (P.2.1 / P.2.2 ^ 3) y₂ =
      r / (P.2.2 * d))
    (hP : (shortCurve a b).Nonsingular (P.1 / P.2.2 ^ 2) (P.2.1 / P.2.2 ^ 3))
    (hQ : (shortCurve a b).Nonsingular x₂ y₂)
    (hxy : ¬ (P.1 / P.2.2 ^ 2 = x₂ ∧ P.2.1 / P.2.2 ^ 3 = (shortCurve a b).negY x₂ y₂)) :
    let C := chord P u d r
    ∃ hC : (shortCurve a b).Nonsingular (C.1 / C.2.2 ^ 2) (C.2.1 / C.2.2 ^ 3),
      Affine.Point.some _ _ hC = Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ := by
  dsimp only
  let W := shortCurve a b
  let x := P.1 / P.2.2 ^ 2
  let y := P.2.1 / P.2.2 ^ 3
  let slope := W.slope x x₂ y y₂
  have hx : (chord P u d r).1 / (chord P u d r).2.2 ^ 2 = W.addX x x₂ slope := by
    rw [chord_x P u d r hz hd, hu, ← hs]
    change slope ^ 2 - x - x₂ = W.addX x x₂ slope
    simp [W, shortCurve]
  have hy : (chord P u d r).2.1 / (chord P u d r).2.2 ^ 3 = W.addY x x₂ y slope := by
    rw [chord_y P u d r hz hd, hx, ← hs]
    change slope * (x - W.addX x x₂ slope) - y = W.addY x x₂ y slope
    simp only [Affine.addY, Affine.negAddY, Affine.negY, W, shortCurve, zero_mul, sub_zero]
    ring
  simp only [hx, hy]
  exact ⟨Affine.nonsingular_add hP hQ hxy, (Affine.Point.add_some hxy).symm⟩

private theorem double_affine {F : Type} [Field F] [DecidableEq F]
    (a b : F) (P : JacobianTriple F) (hz : (double a P).2.2 ≠ 0)
    (hP : (shortCurve a b).Nonsingular (P.1 / P.2.2 ^ 2) (P.2.1 / P.2.2 ^ 3)) :
    let D := double a P
    ∃ hD : (shortCurve a b).Nonsingular (D.1 / D.2.2 ^ 2) (D.2.1 / D.2.2 ^ 3),
      Affine.Point.some _ _ hD = Affine.Point.some _ _ hP + Affine.Point.some _ _ hP := by
  have hdz : P.2.2 * (2 * P.2.1) ≠ 0 := hz
  have hz₁ := (mul_ne_zero_iff.mp hdz).1
  have hd := (mul_ne_zero_iff.mp hdz).2
  have hne : P.2.1 / P.2.2 ^ 3 ≠
      (shortCurve a b).negY (P.1 / P.2.2 ^ 2) (P.2.1 / P.2.2 ^ 3) := by
    simp only [Affine.negY, shortCurve, zero_mul, sub_zero]
    intro h
    apply hd
    field_simp [hz₁] at h
    linear_combination h
  refine chord_affine a b P P.1 (2 * P.2.1) (3 * P.1 ^ 2 + a * P.2.2 ^ 4) _ _
    hz₁ hd rfl ?_ hP hP (fun h => hne h.2)
  rw [Affine.slope_of_Y_ne rfl hne]
  simp only [shortCurve, Affine.negY, mul_zero, zero_mul, sub_zero]
  rw [sub_neg_eq_add]
  have hden : (P.2.1 / P.2.2 ^ 3 + P.2.1 / P.2.2 ^ 3) ≠ 0 := by
    rw [← add_div, ← two_mul]
    exact div_ne_zero hd (pow_ne_zero _ hz₁)
  field_simp
  ring

private theorem add_affine {F : Type} [Field F] [DecidableEq F]
    (a b : F) (P : JacobianTriple F) (Q : F × F) (hz : (addAffine P Q).2.2 ≠ 0)
    (hP : (shortCurve a b).Nonsingular (P.1 / P.2.2 ^ 2) (P.2.1 / P.2.2 ^ 3))
    (hQ : (shortCurve a b).Nonsingular Q.1 Q.2) :
    let C := addAffine P Q
    ∃ hC : (shortCurve a b).Nonsingular (C.1 / C.2.2 ^ 2) (C.2.1 / C.2.2 ^ 3),
      Affine.Point.some _ _ hC = Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ := by
  have hdz : P.2.2 * (P.1 - Q.1 * P.2.2 ^ 2) ≠ 0 := hz
  have hz₁ := (mul_ne_zero_iff.mp hdz).1
  have hd := (mul_ne_zero_iff.mp hdz).2
  have hx : P.1 / P.2.2 ^ 2 ≠ Q.1 := by
    intro he
    apply hd
    rw [div_eq_iff (pow_ne_zero _ hz₁)] at he
    rw [he, sub_self]
  refine chord_affine a b P (Q.1 * P.2.2 ^ 2) (P.1 - Q.1 * P.2.2 ^ 2)
    (P.2.1 - Q.2 * P.2.2 ^ 3) _ _ hz₁ hd ?_ ?_ hP hQ (fun h => hx h.1)
  · exact mul_div_cancel_right₀ _ (pow_ne_zero _ hz₁)
  · rw [Affine.slope_of_X_ne hx]
    have hden := sub_ne_zero.mpr hx
    field_simp


/-- The affine point group over a finite field has at most twice the field size plus two points. -/
theorem affine_card_le {F : Type} [Field F] [Fintype F] (W : Affine F) :
    Nat.card W.Point ≤ 2 * Fintype.card F + 2 := by
  classical
  let : Fintype W.Point := Fintype.ofEquiv
    (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) W.nonsingularPointEquiv.symm
  let xcoord : W.Point → Option F
    | .zero => none
    | .some x _ _ => some x
  have hx (P Q : W.Point) (h : xcoord P = xcoord Q) : P.xRep = Q.xRep := by
    cases P <;> cases Q <;> simp_all [xcoord, Affine.Point.xRep]
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset W.Point)) (t := (Finset.univ : Finset (Option F)))
    (f := xcoord) (by simp) 2
    (fun x _ => by
      let fiber := (Finset.univ : Finset W.Point).filter fun P => xcoord P = x
      change fiber.card ≤ 2
      rcases Finset.eq_empty_or_nonempty fiber with h | ⟨P, hP⟩
      · simp [h]
      have hsub : fiber ⊆ {P, -P} := by
        intro Q hQ
        have hp : xcoord P = x := (Finset.mem_filter.mp hP).2
        have hq : xcoord Q = x := (Finset.mem_filter.mp hQ).2
        have hQP := Affine.Point.xRep_eq_xRep_iff.mp (hx Q P (hq.trans hp.symm))
        simpa using hQP
      exact (Finset.card_le_card hsub).trans (by
        simpa using Finset.card_insert_le P ({-P} : Finset W.Point)))
  simpa [Nat.card_eq_fintype_card, Nat.mul_add] using hcard

/-- CONDITIONAL on an order-q point over each prime divisor field and the stated size bound. -/
theorem prime_of_point_order {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (hsize : 2 * n.sqrt + 2 < q)
    (hpoints : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ n →
      let : Fact p.Prime := ⟨hp⟩
      ∃ (W : Affine (ZMod p)) (P : W.Point), P ≠ 0 ∧ q • P = 0) : n.Prime := by
  classical
  by_contra h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpSmall : p ≤ n.sqrt := Nat.le_sqrt.mpr (by
    simpa [p, pow_two] using Nat.minFac_sq_le_self (by omega) h)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨W, P, hP, hqP⟩ := hpoints p hp (Nat.minFac_dvd n)
  let : Fintype W.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2}) W.nonsingularPointEquiv.symm
  have horder : addOrderOf P = q := addOrderOf_eq_prime hqP hP
  have hcard : q ≤ Nat.card W.Point := by
    rw [Nat.card_eq_fintype_card, ← horder]
    exact addOrderOf_le_card_univ
  have hbound := affine_card_le W
  rw [ZMod.card] at hbound
  omega


private theorem mulJacobian_sound {F : Type} [Field F] [DecidableEq F]
    (a b : F) (Q : F × F) (hQ : (shortCurve a b).Nonsingular Q.1 Q.2) (fuel k : ℕ) :
    let C := mulJacobian a Q fuel k
    C.2.2 ≠ 0 →
      ∃ hC : (shortCurve a b).Nonsingular (C.1 / C.2.2 ^ 2) (C.2.1 / C.2.2 ^ 3),
        Affine.Point.some _ _ hC = k • Affine.Point.some _ _ hQ := by
  induction fuel generalizing k with
  | zero => simp [mulJacobian]
  | succ fuel ih =>
    by_cases hk0 : k = 0
    · simp [hk0, mulJacobian]
    by_cases hk1 : k = 1
    · subst k
      simp only [mulJacobian, one_ne_zero, ite_false, ite_true, one_pow, div_one, one_nsmul]
      exact fun _ => ⟨hQ, trivial⟩
    let P := mulJacobian a Q fuel (k / 2)
    let D := double a P
    dsimp only
    rw [mulJacobian, ite_eq_right hk0, ite_eq_right hk1]
    by_cases he : k % 2 = 0
    · rw [ite_eq_left he]
      intro hz
      have hzP : P.2.2 ≠ 0 := (mul_ne_zero_iff.mp (show P.2.2 * (2 * P.2.1) ≠ 0 from hz)).1
      obtain ⟨hP, hmul⟩ := ih (k / 2) hzP
      obtain ⟨hD, hdbl⟩ := double_affine a b P hz hP
      refine ⟨hD, ?_⟩
      rw [hdbl, hmul, ← add_nsmul, show k / 2 + k / 2 = k by omega]
    · rw [ite_eq_right he]
      intro hz
      have hzD : D.2.2 ≠ 0 := (mul_ne_zero_iff.mp
        (show D.2.2 * (D.1 - Q.1 * D.2.2 ^ 2) ≠ 0 from hz)).1
      have hzP : P.2.2 ≠ 0 := (mul_ne_zero_iff.mp (show P.2.2 * (2 * P.2.1) ≠ 0 from hzD)).1
      obtain ⟨hP, hmul⟩ := ih (k / 2) hzP
      obtain ⟨hD, hdbl⟩ := double_affine a b P hzD hP
      obtain ⟨hC, hadd⟩ := add_affine a b D Q hz hD hQ
      refine ⟨hC, ?_⟩
      rw [hadd, hdbl, hmul, ← add_nsmul, ← succ_nsmul, show k / 2 + k / 2 + 1 = k by omega]

private theorem mulJacobian_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (Q : R × R) (fuel k : ℕ) :
    Prod.map f (Prod.map f f) (mulJacobian a Q fuel k) =
      mulJacobian (f a) (Prod.map f f Q) fuel k := by
  have dbl (P : JacobianTriple R) :
      Prod.map f (Prod.map f f) (double a P) = double (f a) (Prod.map f (Prod.map f f) P) := by
    norm_num [double, chord, map_ofNat]
  have add (P : JacobianTriple R) :
      Prod.map f (Prod.map f f) (addAffine P Q) =
        addAffine (Prod.map f (Prod.map f f) P) (Prod.map f f Q) := by
    simp [addAffine, chord]
  induction fuel generalizing k with
  | zero => simp [mulJacobian]
  | succ fuel ih =>
    simp only [mulJacobian]
    split
    · simp
    split
    · simp
    split <;> simp only [dbl, add, ih]

/-- Check one elliptic curve certificate step with the certified point of order q. -/
def stepOK (n q a b x y : ℕ) : Bool :=
  let A : ZMod n := a
  let B : ZMod n := b
  let X : ZMod n := x
  let Y : ZMod n := y
  let C := mulJacobian A (X, Y) (q.log2 + 1) (q - 1)
  decide (2 ≤ n ∧ 2 * n.sqrt + 2 < q ∧
    (shortCurve A B).Δ.val.Coprime n ∧ Y ^ 2 = X ^ 3 + A * X + B ∧
    C.2.2.val.Coprime n ∧ C.1 = X * C.2.2 ^ 2 ∧ C.2.1 = -Y * C.2.2 ^ 3)

/-- CONDITIONAL on an accepted elliptic curve step and a prime chain successor. -/
theorem stepOK_sound {n q a b x y : ℕ} (hq : q.Prime)
    (h : stepOK n q a b x y = true) : n.Prime := by
  classical
  let A : ZMod n := a
  let B : ZMod n := b
  let X : ZMod n := x
  let Y : ZMod n := y
  let W := shortCurve A B
  let C := mulJacobian A (X, Y) (q.log2 + 1) (q - 1)
  have checks : 2 ≤ n ∧ 2 * n.sqrt + 2 < q ∧
      W.Δ.val.Coprime n ∧ Y ^ 2 = X ^ 3 + A * X + B ∧
      C.2.2.val.Coprime n ∧ C.1 = X * C.2.2 ^ 2 ∧ C.2.1 = -Y * C.2.2 ^ 3 :=
    of_decide_eq_true h
  obtain ⟨hn, hsize, hΔ, hcurve, hz, hx, hy⟩ := checks
  apply prime_of_point_order hn hq hsize
  intro p hp hpn
  let : NeZero n := ⟨by omega⟩
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpn (ZMod p)
  have unit_ne (v : ZMod n) (hcop : v.val.Coprime n) : f v ≠ 0 := by
    have hu : IsUnit (v.val : ZMod n) := (ZMod.isUnit_iff_coprime v.val n).2 hcop
    rw [ZMod.natCast_zmod_val] at hu
    exact (hu.map f).ne_zero
  let V := shortCurve (f A) (f B)
  have hWV : W.map f = V := by simp [W, V, shortCurve, WeierstrassCurve.map]
  have hΔV : V.Δ ≠ 0 := by
    rw [← hWV, WeierstrassCurve.map_Δ]
    exact unit_ne _ hΔ
  have hQ : V.Nonsingular (f X) (f Y) := by
    apply (V.equation_iff_nonsingular_of_Δ_ne_zero hΔV).mp
    rw [Affine.equation_iff]
    simpa [V, shortCurve] using congrArg f hcurve
  let P : V.Point := .some _ _ hQ
  let D := mulJacobian (f A) (f X, f Y) (q.log2 + 1) (q - 1)
  have hmap : Prod.map f (Prod.map f f) C = D := mulJacobian_map f A (X, Y) _ _
  have hzD : D.2.2 ≠ 0 := by
    rw [← hmap]
    exact unit_ne _ hz
  obtain ⟨hD, hmul⟩ := mulJacobian_sound (f A) (f B) (f X, f Y) hQ _ _ hzD
  have hxD : D.1 / D.2.2 ^ 2 = f X := by
    apply (div_eq_iff (pow_ne_zero _ hzD)).2
    rw [← hmap]
    simpa using congrArg f hx
  have hyD : D.2.1 / D.2.2 ^ 3 = -f Y := by
    apply (div_eq_iff (pow_ne_zero _ hzD)).2
    rw [← hmap]
    simpa using congrArg f hy
  have hneg : (q - 1) • P = -P := by
    rw [show (q - 1) • P = Affine.Point.some _ _ hD from hmul.symm]
    rw [Affine.Point.neg_some hQ]
    change Affine.Point.some (D.1 / D.2.2 ^ 2) (D.2.1 / D.2.2 ^ 3) hD = _
    simp [hxD, hyD, V, shortCurve, Affine.negY]
  refine ⟨V, P, ?_, ?_⟩
  · simp [P, Affine.Point.zero_def]
  · rw [show q = (q - 1) + 1 by have := hq.pos; omega, succ_nsmul, hneg, neg_add_cancel]

#print axioms chord_x
#print axioms chord_y
#print axioms chord_affine
#print axioms double_affine
#print axioms add_affine
#print axioms affine_card_le
#print axioms prime_of_point_order
#print axioms mulJacobian_sound
#print axioms mulJacobian_map
#print axioms stepOK_sound
end LeanLab.DtRS1998.Task933
