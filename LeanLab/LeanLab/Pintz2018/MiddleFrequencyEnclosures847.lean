import LeanLab.Pintz2018.MiddleFrequencyBounds847

/-!
# Soundness of fixed-point operations for the Pintz rectangle checker

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequencyArithmetic847

open Lean.Grind in
/-- The least and greatest corner products also bound every product inside the box. -/
private theorem product_between {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    {a b c d x y lo hi : R}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : lo ≤ a * c ∧ a * c ≤ hi) (had : lo ≤ a * d ∧ a * d ≤ hi)
    (hbc : lo ≤ b * c ∧ b * c ≤ hi) (hbd : lo ≤ b * d ∧ b * d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  have segment (l r z k : R) (hz : l ≤ z ∧ z ≤ r)
      (hl : lo ≤ l * k ∧ l * k ≤ hi) (hr : lo ≤ r * k ∧ r * k ≤ hi) :
      lo ≤ z * k ∧ z * k ≤ hi := by
    rcases Std.le_total (a := 0) (b := k) with hk | hk
    · exact ⟨Std.le_trans hl.1 (OrderedRing.mul_le_mul_of_nonneg_right hz.1 hk),
        Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hz.2 hk) hr.2⟩
    · exact ⟨Std.le_trans hr.1 (OrderedRing.mul_le_mul_of_nonpos_right hz.2 hk),
        Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_right hz.1 hk) hl.2⟩
  have left : lo ≤ a * y ∧ a * y ≤ hi := by
    rw [CommSemiring.mul_comm a y]
    apply segment c d y a hy
    · simpa only [CommSemiring.mul_comm c a] using hac
    · simpa only [CommSemiring.mul_comm d a] using had
  have right : lo ≤ b * y ∧ b * y ≤ hi := by
    rw [CommSemiring.mul_comm b y]
    apply segment c d y b hy
    · simpa only [CommSemiring.mul_comm c b] using hbc
    · simpa only [CommSemiring.mul_comm d b] using hbd
  exact segment a b x y hx left right

open Lean.Grind in
/-- Casting integers into an ordered ring preserves their order. -/
private theorem integer_cast_le {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (u v : Int) (h : u ≤ v) :
    letI := Ring.intCast (α := R)
    (u : R) ≤ (v : R) := by
  letI := Ring.intCast (α := R)
  have hsub : (0 : R) ≤ ((v - u : Int) : R) :=
    OrderedRing.nonneg_intCast_of_nonneg (v - u) (by omega)
  rw [Ring.intCast_sub] at hsub
  grind

open Lean.Grind in
/-- The rounded product interval encloses the product in any linearly ordered ring. -/
theorem times_encloses {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a b : Enclosure) (x y : R) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    ((a.1 : R) ≤ S * x ∧ S * x ≤ (a.2 : R)) →
    ((b.1 : R) ≤ S * y ∧ S * y ≤ (b.2 : R)) →
    ((times a b).1 : R) ≤ S * (x * y) ∧ S * (x * y) ≤ ((times a b).2 : R) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx hy
  let S : R := scale
  have hsInt : 0 < scale := by decide
  have hs : 0 < S := OrderedRing.pos_intCast_of_pos scale hsInt
  let p := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  let q := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  have corner (u v : Int) (hl : p ≤ u * v) (hh : u * v ≤ q) :
      (p : R) ≤ (u : R) * (v : R) ∧ (u : R) * (v : R) ≤ (q : R) := by
    rw [← Ring.intCast_mul]
    exact ⟨integer_cast_le p (u * v) hl, integer_cast_le (u * v) q hh⟩
  have h11 := corner a.1 b.1
    (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
    (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))
  have h12 := corner a.1 b.2
    (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
    (Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _))
  have h21 := corner a.2 b.1
    (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
    (Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _))
  have h22 := corner a.2 b.2
    (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
    (Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _))
  have hprod := product_between hx hy h11 h12 h21 h22
  have hlow : (times a b).1 * scale ≤ p := Int.ediv_mul_le p (Int.ne_of_gt hsInt)
  have hhigh : q ≤ (times a b).2 * scale := by
    simpa only [Int.neg_mul, Int.neg_neg, times] using
      Int.neg_le_neg (Int.ediv_mul_le (-q) (Int.ne_of_gt hsInt))
  have hl := integer_cast_le (R := R) _ _ hlow
  have hh := integer_cast_le (R := R) _ _ hhigh
  rw [Ring.intCast_mul] at hl hh
  have cancel (u v : R) (h : u * S ≤ v * S) : u ≤ v := by
    by_cases huv : u ≤ v
    · exact huv
    · have hlt : v < u := by grind
      have := OrderedRing.mul_lt_mul_of_pos_right hlt hs
      grind
  constructor
  · apply cancel
    calc
      _ ≤ (p : R) := hl
      _ ≤ (S * x) * (S * y) := hprod.1
      _ = _ := by grind
  · apply cancel
    calc
      _ = (S * x) * (S * y) := by grind
      _ ≤ (q : R) := hprod.2
      _ ≤ _ := hh

open Lean.Grind in
/-- Adding or subtracting the input intervals encloses the corresponding exact value. -/
theorem plus_minus_encloses {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a b : Enclosure) (x y : R) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    ((a.1 : R) ≤ S * x ∧ S * x ≤ (a.2 : R)) →
    ((b.1 : R) ≤ S * y ∧ S * y ≤ (b.2 : R)) →
    (((plus a b).1 : R) ≤ S * (x + y) ∧ S * (x + y) ≤ ((plus a b).2 : R)) ∧
    (((minus a b).1 : R) ≤ S * (x - y) ∧ S * (x - y) ≤ ((minus a b).2 : R)) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx hy
  simp only [plus, minus, Ring.intCast_add, Ring.intCast_sub]
  grind

open Lean.Grind in
/-- The rational input interval encloses the quotient in any linearly ordered field. -/
theorem enclose_fraction {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (n d : Int) (hd : d ≠ 0) :
    letI := Ring.intCast (α := R)
    ((enclose n d).1 : R) ≤ (scale : R) * ((n : R) / (d : R)) ∧
      (scale : R) * ((n : R) / (d : R)) ≤ ((enclose n d).2 : R) := by
  letI := Ring.intCast (α := R)
  let p := if d < 0 then -n else n
  let q := if d < 0 then -d else d
  have hqInt : 0 < q := by dsimp [q]; split <;> omega
  have hq : 0 < (q : R) := OrderedRing.pos_intCast_of_pos q hqInt
  have hratio : (p : R) = ((n : R) / (d : R)) * (q : R) := by
    by_cases h : d < 0
    · have hdR := OrderedRing.neg_intCast_of_neg (R := R) d h
      simp only [p, q, ite_eq_left h, Ring.intCast_neg]
      have hnz : (d : R) ≠ 0 := by grind
      rw [Field.div_eq_mul_inv, Ring.mul_neg, Semiring.mul_assoc,
        Field.inv_mul_cancel hnz, Semiring.mul_one]
    · have hdR : 0 < (d : R) := OrderedRing.pos_intCast_of_pos d (by omega)
      simp only [p, q, ite_eq_right h]
      have hnz : (d : R) ≠ 0 := by grind
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hnz, Semiring.mul_one]
  have h := enclose_bounds n d hd
  have hl := integer_cast_le (R := R) _ _ h.1
  have hr := integer_cast_le (R := R) _ _ h.2
  simp only [Ring.intCast_mul] at hl hr
  have hscaled : (p : R) * (scale : R) = (scale : R) * ((n : R) / (d : R)) * (q : R) := by
    rw [hratio]
    grind
  rw [hscaled] at hl hr
  exact ⟨(Field.IsOrdered.mul_le_mul_iff_of_pos_right hq).mp hl,
    (Field.IsOrdered.mul_le_mul_iff_of_pos_right hq).mp hr⟩

open Lean.Grind in
/-- Powers of an enclosed field element stay in the checker power interval. -/
theorem power_encloses {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a : Enclosure) (x : R) (n : Nat) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    ((a.1 : R) ≤ S * x ∧ S * x ≤ (a.2 : R)) →
    ((power a n).1 : R) ≤ S * x ^ n ∧ S * x ^ n ≤ ((power a n).2 : R) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx
  induction n with
  | zero =>
      have h := enclose_fraction (R := R) 1 1 (by decide)
      have unit : (1 : R) / 1 = 1 := by grind
      simpa only [power, Semiring.pow_zero, Ring.intCast_one, unit] using h
  | succ n ih =>
      have h := times_encloses a (power a n) x (x ^ n) hx ih
      simpa only [power, Semiring.pow_succ, CommSemiring.mul_comm (x ^ n) x] using h

open Lean.Grind in
/-- Horner evaluation with enclosed coefficients encloses the exact polynomial value. -/
theorem polynomial_encloses {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a : Enclosure) (x : R) (coefficients : List (Enclosure × R)) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let bounds := polynomial a (coefficients.map Prod.fst)
    let value := coefficients.foldr (fun c v => c.2 + x * v) 0
    ((a.1 : R) ≤ S * x ∧ S * x ≤ (a.2 : R)) →
    (∀ c ∈ coefficients, (c.1.1 : R) ≤ S * c.2 ∧ S * c.2 ≤ (c.1.2 : R)) →
    (bounds.1 : R) ≤ S * value ∧ S * value ≤ (bounds.2 : R) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx hc
  induction coefficients with
  | nil => simp [polynomial, Ring.intCast_zero, Semiring.mul_zero]
  | cons c cs ih =>
      let tail := polynomial a (cs.map Prod.fst)
      let v := cs.foldr (fun c v => c.2 + x * v) 0
      have htail := ih (fun pair hp => hc pair (List.mem_cons_of_mem c hp))
      have hmul := times_encloses a tail x v hx htail
      have hhead := hc c List.mem_cons_self
      exact (plus_minus_encloses c.1 (times a tail) c.2 (x * v) hhead hmul).1

open Lean.Grind in
/-- A successful corner test yields positivity under the local interpolation bounds. -/
theorem checkCorners_positive {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (kx kt l r b t : Int) (checked : checkCorners kx kt l r b t = true)
    (s w dx dt x0 x1 x00 x01 x10 x11 value : R)
    (hs : 0 ≤ s ∧ s ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (ht0 : (1 - w) * x00 + w * x01 ≤ x0 + dt)
    (ht1 : (1 - w) * x10 + w * x11 ≤ x1 + dt)
    (hx : (1 - s) * x0 + s * x1 ≤ value + dx) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let loss := (enclose (kx * (r - l) * (r - l) + kt * (t - b) * (t - b))
      (32 * grid * grid)).2
    ((cornerLower l b : R) ≤ S * x00) →
    ((cornerLower l t : R) ≤ S * x01) →
    ((cornerLower r b : R) ≤ S * x10) →
    ((cornerLower r t : R) ≤ S * x11) →
    S * (dx + dt) ≤ (loss : R) →
    0 < value := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro h00 h01 h10 h11 hLoss
  let S : R := scale
  let loss := (enclose (kx * (r - l) * (r - l) + kt * (t - b) * (t - b))
    (32 * grid * grid)).2
  let margin := min (min (cornerLower l b) (cornerLower l t))
    (min (cornerLower r b) (cornerLower r t))
  have hgood : loss < margin := of_decide_eq_true checked
  have hS : 0 < S := OrderedRing.pos_intCast_of_pos scale (by decide)
  have hCast : (loss : R) < (margin : R) := by
    have hdiff : (0 : R) < ((margin - loss : Int) : R) :=
      OrderedRing.pos_intCast_of_pos _ (by omega)
    rw [Ring.intCast_sub] at hdiff
    grind
  have hbudget : S * dx + S * dt < (margin : R) := by
    rw [← Semiring.left_distrib]
    exact Std.lt_of_le_of_lt hLoss hCast
  have bound_corner (c : Int) (a : R) (hm : margin ≤ c) (hc : (c : R) ≤ S * a) :
      (margin : R) ≤ S * a := Std.le_trans (integer_cast_le _ _ hm) hc
  have h00' := bound_corner _ _ (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)) h00
  have h01' := bound_corner _ _ (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)) h01
  have h10' := bound_corner _ _ (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)) h10
  have h11' := bound_corner _ _ (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)) h11
  have interp (a c0 c1 v D : R) (h : (1 - a) * c0 + a * c1 ≤ v + D) :
      (1 - a) * (S * c0) + a * (S * c1) ≤ S * v + S * D := by
    calc
      _ = S * ((1 - a) * c0 + a * c1) := by grind
      _ ≤ S * (v + D) := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hS)
      _ = _ := Semiring.left_distrib ..
  have hb := bilinear_lower s w (margin : R) (S * dx) (S * dt)
    (S * x0) (S * x1) (S * x00) (S * x01) (S * x10) (S * x11) (S * value)
    hs hw h00' h01' h10' h11' (interp _ _ _ _ _ ht0) (interp _ _ _ _ _ ht1) (interp _ _ _ _ _ hx)
  have hValue : 0 < S * value := by grind
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hS).mp
    (by simpa only [Semiring.mul_zero] using hValue)

open Lean.Grind in
/-- The pair of checker intervals encloses both coordinates of the exact complex product. -/
theorem complexTimes_encloses {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a b : Enclosure × Enclosure) (x y : R × R) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let product := complexTimes a b
    ((a.1.1 : R) ≤ S * x.1 ∧ S * x.1 ≤ (a.1.2 : R)) →
    ((a.2.1 : R) ≤ S * x.2 ∧ S * x.2 ≤ (a.2.2 : R)) →
    ((b.1.1 : R) ≤ S * y.1 ∧ S * y.1 ≤ (b.1.2 : R)) →
    ((b.2.1 : R) ≤ S * y.2 ∧ S * y.2 ≤ (b.2.2 : R)) →
    (((product.1.1 : R) ≤ S * (x.1 * y.1 - x.2 * y.2)) ∧
      S * (x.1 * y.1 - x.2 * y.2) ≤ (product.1.2 : R)) ∧
    (((product.2.1 : R) ≤ S * (x.1 * y.2 + x.2 * y.1)) ∧
      S * (x.1 * y.2 + x.2 * y.1) ≤ (product.2.2 : R)) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx1 hx2 hy1 hy2
  have h11 := times_encloses a.1 b.1 x.1 y.1 hx1 hy1
  have h12 := times_encloses a.1 b.2 x.1 y.2 hx1 hy2
  have h21 := times_encloses a.2 b.1 x.2 y.1 hx2 hy1
  have h22 := times_encloses a.2 b.2 x.2 y.2 hx2 hy2
  have hre := (plus_minus_encloses (times a.1 b.1) (times a.2 b.2)
    (x.1 * y.1) (x.2 * y.2) h11 h22).2
  have him := (plus_minus_encloses (times a.1 b.2) (times a.2 b.1)
    (x.1 * y.2) (x.2 * y.1) h12 h21).1
  exact ⟨hre, him⟩

open Lean.Grind in
/-- The double-angle operation preserves enclosures of both trigonometric coordinates. -/
theorem doubleAngle_encloses {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a b : Enclosure) (c s : R) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let result := doubleAngle (a, b)
    ((a.1 : R) ≤ S * c ∧ S * c ≤ (a.2 : R)) →
    ((b.1 : R) ≤ S * s ∧ S * s ≤ (b.2 : R)) →
    (((result.1.1 : R) ≤ S * (c * c - s * s)) ∧ S * (c * c - s * s) ≤ (result.1.2 : R)) ∧
    (((result.2.1 : R) ≤ S * (2 * (c * s))) ∧ S * (2 * (c * s)) ≤ (result.2.2 : R)) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hc hs
  have hcc := times_encloses a a c c hc hc
  have hss := times_encloses b b s s hs hs
  have hcs := times_encloses a b c s hc hs
  have htwo := enclose_fraction (R := R) 2 1 (by decide)
  have castTwo : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  have hTwo : ((2 : Int) : R) / ((1 : Int) : R) = 2 := by
    rw [castTwo, Ring.intCast_one]
    grind
  rw [hTwo] at htwo
  exact ⟨(plus_minus_encloses (times a a) (times b b) (c * c) (s * s) hcc hss).2,
    times_encloses (enclose 2 1) (times a b) 2 (c * s) htwo hcs⟩

open Lean.Grind in
/-- The fixed Taylor error interval encloses every error of magnitude at most 10^(-25). -/
theorem taylorError_encloses {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (e : R) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let q : R := (10 ^ (25 : Nat) : Int)
    (-(1 / q) ≤ e ∧ e ≤ 1 / q) →
    (taylorError.1 : R) ≤ S * e ∧ S * e ≤ (taylorError.2 : R) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro he
  have hs : 0 ≤ (scale : R) := Std.le_of_lt (OrderedRing.pos_intCast_of_pos scale (by decide))
  let d : Int := 10 ^ (25 : Nat)
  have hl : taylorError.1 = (enclose (-1) d).1 := by decide +kernel
  have hr : taylorError.2 = (enclose 1 d).2 := by decide +kernel
  have low := (enclose_fraction (R := R) (-1) d (by decide)).1
  have high := (enclose_fraction (R := R) 1 d (by decide)).2
  simp only [Ring.intCast_neg, Ring.intCast_one, Field.div_eq_mul_inv,
    Ring.neg_mul, Semiring.one_mul] at low high
  simp only [Field.div_eq_mul_inv, Semiring.one_mul] at he
  rw [hl, hr]
  exact ⟨Std.le_trans low (OrderedRing.mul_le_mul_of_nonneg_left he.1 hs),
    Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left he.2 hs) high⟩

open Lean.Grind in
/-- Horner evaluation encloses polynomials whose coefficients have factorial denominators. -/
theorem factorial_polynomial_encloses {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a : Enclosure) (x : R) (n : Nat) (num : Nat → Int) (order : Nat → Nat) :
    letI := Ring.intCast (α := R)
    let S : R := scale
    let value := (List.range n).foldr
      (fun j v => (num j : R) / ((factorial (order j) : Int) : R) + x * v) 0
    let bounds := polynomial a ((List.range n).map (fun j => enclose (num j) (factorial (order j))))
    ((a.1 : R) ≤ S * x ∧ S * x ≤ (a.2 : R)) →
    (bounds.1 : R) ≤ S * value ∧ S * value ≤ (bounds.2 : R) := by
  dsimp only
  letI := Ring.intCast (α := R)
  intro hx
  have hfac (j : Nat) : 0 < factorial j := by
    induction j with
    | zero => decide
    | succ j ih => exact Nat.mul_pos (Nat.succ_pos j) ih
  let entries : List (Enclosure × R) := (List.range n).map fun j =>
    (enclose (num j) (factorial (order j)), (num j : R) / ((factorial (order j) : Int) : R))
  have hcoeff (c : Enclosure × R) (hc : c ∈ entries) :
      (c.1.1 : R) ≤ (scale : R) * c.2 ∧ (scale : R) * c.2 ≤ (c.1.2 : R) := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hpos := hfac (order j)
    exact enclose_fraction (num j) (factorial (order j)) (by omega)
  simpa only [entries, List.map_map, List.foldr_map, Function.comp_def] using
    polynomial_encloses a x entries hx hcoeff

end LeanLab.Pintz2018.MiddleFrequencyArithmetic847
