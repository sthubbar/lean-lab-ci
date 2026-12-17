import Lean

/-!
# Arithmetic certificate for Pintz 2018, display 6.28

The integer endpoints represent closed intervals in units of 10^(-50).
The checker compares enclosed corner values with the bilinear interpolation loss.
The analytic interpretation of the checker is described in STATEMENTS.md.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequencyArithmetic847

abbrev Enclosure := Int × Int

def scale : Int := 10 ^ (50 : Nat)

def grid : Int := 512

def enclose (numerator denominator : Int) : Enclosure :=
  let n := numerator * scale
  if denominator < 0 then
    ((-n) / (-denominator), -(n / (-denominator)))
  else
    (n / denominator, -((-n) / denominator))

def plus (a b : Enclosure) : Enclosure := (a.1 + b.1, a.2 + b.2)

def minus (a b : Enclosure) : Enclosure := (a.1 - b.2, a.2 - b.1)

def times (a b : Enclosure) : Enclosure :=
  let p := a.1 * b.1
  let q := a.1 * b.2
  let r := a.2 * b.1
  let s := a.2 * b.2
  (min (min p q) (min r s) / scale, -((-max (max p q) (max r s)) / scale))

def power (a : Enclosure) : Nat → Enclosure
  | 0 => enclose 1 1
  | n + 1 => times a (power a n)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def polynomial (u : Enclosure) (coefficients : List Enclosure) : Enclosure :=
  coefficients.foldr (fun c p => plus c (times u p)) (0, 0)

def taylorError : Enclosure :=
  let radius := scale / 10 ^ (25 : Nat)
  (-radius, radius)

def expCoefficients : List Enclosure :=
  (List.range 26).map (fun k => enclose 1 (factorial k))

def trigCoefficients (offset : Nat) : List Enclosure :=
  (List.range 13).map (fun k => enclose (if k % 2 = 0 then 1 else -1)
    (factorial (2 * k + offset)))

def realTerms (x : Int) : Enclosure × Enclosure :=
  let expSmall := plus (polynomial (enclose (-x) (16 * grid)) expCoefficients) taylorError
  let e := (List.range 5).foldl (fun y _ => times y y) expSmall
  if x = 0 then (e, enclose 8 9) else
    let w := enclose grid x
    let p := minus (times (enclose 16 15) w) (times (enclose 8 3) (power w 3))
    let q := times (times e (power (plus w (enclose 1 1)) 2)) (power w 4)
    (e, plus p (times (enclose 4 1) (plus (minus (power w 4) (power w 6)) q)))

def doubleAngle (trig : Enclosure × Enclosure) : Enclosure × Enclosure :=
  let (c, s) := trig
  (minus (times c c) (times s s), times (enclose 2 1) (times c s))

def frequencyTerms (t : Int) : Enclosure × Enclosure × Enclosure × Enclosure :=
  let reduced := enclose t (16 * grid)
  let sq := power reduced 2
  let small := (plus (polynomial sq (trigCoefficients 0)) taylorError,
    plus (times reduced (polynomial sq (trigCoefficients 1))) taylorError)
  let (c, s) := (List.range 4).foldl (fun pair _ => doubleAngle pair) small
  let (c2, s2) := doubleAngle (c, s)
  let w := enclose grid t
  let w2 := power w 2
  let g0 := times (enclose 8 1)
    (times (power (minus s (times (enclose t grid) c)) 2) (power w 6))
  let p := times c2 (minus (enclose 1 1) (times (enclose 6 1) w2))
  let q := times s2 (minus (times (enclose 3 1) (power w 3)) (times (enclose 4 1) w))
  let slope := plus (times (enclose 16 15) w2)
    (times (times (enclose 8 1) (power w 4)) (minus (enclose 1 1) (plus p q)))
  (c2, s2, g0, slope)

def complexTimes (a b : Enclosure × Enclosure) : Enclosure × Enclosure :=
  (minus (times a.1 b.1) (times a.2 b.2), plus (times a.1 b.2) (times a.2 b.1))

def cornerEnclosure (x t : Int) : Enclosure :=
  let (c, s, g0, slope) := frequencyTerms t
  if x = 0 then
    plus (times (enclose 8 9) slope) (times (enclose 16 35) g0)
  else
    let (e, gr) := realTerms x
    let norm := x*x + t*t
    let inv := (enclose (x * grid) norm, enclose (-t * grid) norm)
    let inv2 := complexTimes inv inv
    let inv3 := complexTimes inv2 inv
    let inv4 := complexTimes inv2 inv2
    let inv6 := complexTimes inv3 inv3
    let shift := (plus (enclose 1 1) inv.1, inv.2)
    let oscillation := complexTimes (c, (-s.2, -s.1))
      (complexTimes (complexTimes shift shift) inv4)
    let gz := plus (minus (times (enclose 16 15) inv.1) (times (enclose 8 3) inv3.1))
      (times (enclose 4 1) (plus (minus inv4.1 inv6.1) (times e oscillation.1)))
    times (minus (times (enclose 8 9) gz) (times gr g0)) (enclose grid x)

def cornerLower (x t : Int) : Int := (cornerEnclosure x t).1

def checkCorners (kx kt l r b t : Int) : Bool :=
  let dx := r - l
  let dt := t - b
  let loss := (enclose (kx * dx * dx + kt * dt * dt) (32 * grid * grid)).2
  let margin := min (min (cornerLower l b) (cornerLower l t))
    (min (cornerLower r b) (cornerLower r t))
  decide (loss < margin)

def splitX (kx kt l r b t : Int) : Bool :=
  let dx := r - l
  let dt := t - b
  decide ((kt * dt * dt ≤ kx * dx * dx ∧ 1 < dx) ∨ dt ≤ 1)

def checkBox (kx kt : Int) : Nat → Int → Int → Int → Int → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, l, r, b, t =>
    if checkCorners kx kt l r b t then true
    else if splitX kx kt l r b t then
      let m := (l + r) / 2
      if l < m then checkBox kx kt fuel l m b t && checkBox kx kt fuel m r b t
      else false
    else
      let m := (b + t) / 2
      checkBox kx kt fuel l r b m && checkBox kx kt fuel l r m t

/-- A successful pair of horizontal children implies success at their common parent. -/
private theorem checkBox_join_x (kx kt : Int) (fuel : Nat) (l r b t : Int)
    (hsplit : splitX kx kt l r b t = true)
    (hm : l < (l + r) / 2)
    (hl : checkBox kx kt fuel l ((l + r) / 2) b t = true)
    (hr : checkBox kx kt fuel ((l + r) / 2) r b t = true) :
    checkBox kx kt (fuel + 1) l r b t = true := by
  rw [checkBox, hsplit]
  simp [hm, hl, hr]

/-- A successful pair of vertical children implies success at their common parent. -/
private theorem checkBox_join_t (kx kt : Int) (fuel : Nat) (l r b t : Int)
    (hsplit : splitX kx kt l r b t = false)
    (hb : checkBox kx kt fuel l r b ((b + t) / 2) = true)
    (ht : checkBox kx kt fuel l r ((b + t) / 2) t = true) :
    checkBox kx kt (fuel + 1) l r b t = true := by
  rw [checkBox, hsplit]
  simp [hb, ht]

set_option maxHeartbeats 8000000 in
/-- The rectangle arithmetic succeeds for the left half of display 6.28. -/
theorem left_boxes : checkBox 12 28 24 (-640) 0 768 4096 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem right_lower_left : checkBox 1 2 22 0 3328 768 2432 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem right_upper_left : checkBox 1 2 22 0 3328 2432 4096 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem right_lower_right : checkBox 1 2 22 3328 6656 768 2432 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem right_upper_right : checkBox 1 2 22 3328 6656 2432 4096 = true := by
  decide +kernel

/-- The rectangle arithmetic succeeds for the right half of display 6.28. -/
theorem right_boxes : checkBox 1 2 24 0 6656 768 4096 = true := by
  refine checkBox_join_x 1 2 23 0 6656 768 4096 (by decide) (by decide) ?_ ?_
  · exact checkBox_join_t 1 2 22 0 3328 768 4096 (by decide)
      right_lower_left right_upper_left
  · exact checkBox_join_t 1 2 22 3328 6656 768 4096 (by decide)
      right_lower_right right_upper_right

/-- The cross-product comparison at frequency 5 decreases from minus 5/4 to minus 9/8. -/
theorem left_side_monotonicity_obstruction :
    let left := times (times (enclose (-640) grid) (cornerEnclosure (-640) 2560))
      (realTerms (-576)).2
    let right := times (times (enclose (-576) grid) (cornerEnclosure (-576) 2560))
      (realTerms (-640)).2
    0 < (minus left right).1 := by
  decide +kernel

end LeanLab.Pintz2018.MiddleFrequencyArithmetic847
