
/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212, primality certification.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Curve
import Mathlib.Tactic.Linarith

namespace LeanLab.DtRS1998.Task933

/-- Subtraction of residues without truncating the negative difference. -/
def subMod (n x y : ℕ) : ℕ := (x + n - y % n) % n

private theorem subMod_cast {n : ℕ} (hn : 0 < n) (x y : ℕ) :
    (subMod n x y : ZMod n) = (x : ZMod n) - y := by
  have h : y % n ≤ x + n := by have := Nat.mod_lt y hn; omega
  simp [subMod, Nat.cast_sub h]

/-- The Jacobian chord formulas evaluated on natural residues. -/
def chordMod (n : ℕ) (P : JacobianTriple ℕ) (u d r : ℕ) : JacobianTriple ℕ :=
  let x := subMod n (r ^ 2) ((P.1 + u) * d ^ 2)
  (x, subMod n (r * subMod n (P.1 * d ^ 2) x) (P.2.1 * d ^ 3), (P.2.2 * d) % n)

/-- Natural residue evaluation of the same scalar multiplication formulas. -/
def mulJacobianMod (n a : ℕ) (Q : ℕ × ℕ) : ℕ → ℕ → JacobianTriple ℕ
  | 0, _ => (0, 0, 0)
  | fuel + 1, k =>
    if k = 0 then (0, 0, 0)
    else if k = 1 then (Q.1, Q.2, 1)
    else
      let P := mulJacobianMod n a Q fuel (k / 2)
      let D := chordMod n P P.1 (2 * P.2.1) (3 * P.1 ^ 2 + a * P.2.2 ^ 4)
      if k % 2 = 0 then D
      else
        let u := Q.1 * D.2.2 ^ 2
        chordMod n D u (subMod n D.1 u) (subMod n D.2.1 (Q.2 * D.2.2 ^ 3))

private theorem eval_cast {n : ℕ} (hn : 0 < n) (a : ℕ) (Q : ℕ × ℕ) (fuel k : ℕ) :
    let C := mulJacobianMod n a Q fuel k
    ((C.1 : ZMod n), (C.2.1 : ZMod n), (C.2.2 : ZMod n)) =
      mulJacobian (a : ZMod n) ((Q.1 : ZMod n), (Q.2 : ZMod n)) fuel k := by
  have hchord (P : JacobianTriple ℕ) (u d r : ℕ) :
      let C := chordMod n P u d r
      ((C.1 : ZMod n), (C.2.1 : ZMod n), (C.2.2 : ZMod n)) =
        chord ((P.1 : ZMod n), (P.2.1 : ZMod n), (P.2.2 : ZMod n))
          (u : ZMod n) (d : ZMod n) (r : ZMod n) := by
    simp [chordMod, chord, subMod_cast hn]
  induction fuel generalizing k with
  | zero => simp [mulJacobianMod, mulJacobian]
  | succ fuel ih =>
    simp only [mulJacobianMod, mulJacobian]
    split
    · simp
    split
    · simp
    let P := mulJacobianMod n a Q fuel (k / 2)
    let D := chordMod n P P.1 (2 * P.2.1) (3 * P.1 ^ 2 + a * P.2.2 ^ 4)
    have hd : ((D.1 : ZMod n), (D.2.1 : ZMod n), (D.2.2 : ZMod n)) =
        double (a : ZMod n) ((P.1 : ZMod n), (P.2.1 : ZMod n), (P.2.2 : ZMod n)) := by
      simp only [D, hchord, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, double]
    split
    · rw [← ih (k / 2)]
      exact hd
    · rw [← ih (k / 2), ← hd]
      let C := chordMod n D (Q.1 * D.2.2 ^ 2)
        (subMod n D.1 (Q.1 * D.2.2 ^ 2)) (subMod n D.2.1 (Q.2 * D.2.2 ^ 3))
      change ((C.1 : ZMod n), (C.2.1 : ZMod n), (C.2.2 : ZMod n)) = _
      simp only [C]
      simp only [hchord, subMod_cast hn, Nat.cast_mul, Nat.cast_pow, addAffine]

/-- The curve checker with its scalar multiplication evaluated using natural residues. -/
def stepOKFast (n q a b x y : ℕ) : Bool :=
  let A : ZMod n := a
  let B : ZMod n := b
  let X : ZMod n := x
  let Y : ZMod n := y
  let c := mulJacobianMod n a (x, y) (q.log2 + 1) (q - 1)
  let cx : ZMod n := c.1
  let cy : ZMod n := c.2.1
  let cz : ZMod n := c.2.2
  decide (2 ≤ n ∧ 4 * n < (q - 2) ^ 2 ∧
    (shortCurve A B).Δ.val.Coprime n ∧ Y ^ 2 = X ^ 3 + A * X + B ∧
    cz.val.Coprime n ∧ cx = X * cz ^ 2 ∧ cy = -Y * cz ^ 3)

/-- CONDITIONAL on the accepted natural residue check and a prime chain successor. -/
theorem stepOKFast_sound {n q a b x y : ℕ} (hq : q.Prime)
    (h : stepOKFast n q a b x y = true) : n.Prime := by
  have checks := of_decide_eq_true h
  rcases checks with ⟨hn, hbound, hΔ, hp, hz, hx, hy⟩
  have hsize : 2 * n.sqrt + 2 < q := by
    by_contra! hle
    have hsub : q - 2 ≤ 2 * n.sqrt := by omega
    have hsq := Nat.pow_le_pow_left hsub 2
    nlinarith only [hsq, Nat.sqrt_le' n, hbound]
  have he := eval_cast (Nat.zero_lt_of_lt hn) a (x, y) (q.log2 + 1) (q - 1)
  apply stepOK_sound (a := a) (b := b) (x := x) (y := y) hq
  unfold stepOK
  apply decide_eq_true
  dsimp only at he ⊢
  rw [← he]
  exact ⟨hn, hsize, hΔ, hp, hz, hx, hy⟩

#print axioms subMod_cast
#print axioms eval_cast
#print axioms stepOKFast_sound

end LeanLab.DtRS1998.Task933
