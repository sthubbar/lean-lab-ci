/-
Split of `prime_batch0` in `LeanLab.DtRS1998.Decomp455a`.

The target asserts that `10 ^ 300 - a` is prime for each of the 71 offsets in the
first primality batch of the fixed list `offsets`. This file cuts that batch into
eight consecutive blocks of 9, 9, 9, 9, 9, 9, 9 and 8 entries, one leaf per block,
and regroups them with the list identity proved inside `prime_batch0_split`.

Each leaf is the same primality assertion on a strictly shorter block and says
nothing about the offsets outside its block, so no leaf restates the target.
71 = 7 * 9 + 8, so eight blocks is the finest cut this target allows.

All eight blocks have checked certificates. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp455a
import LeanLab.DtRS1998.BigCert

namespace LeanLab.DtRS1998.Decomp455a

set_option maxRecDepth 100000

/-! ### An elliptic curve (Goldwasser-Kilian) chain checker for `prime_batch0_block0`

Affine points modulo `N` are followed in Jacobian coordinates, with the point at infinity
kept apart; `w` collects every `Z` coordinate and one gcd at the end certifies them all.
Only the trivial count `#E(F_p) <= 2p + 1` is used, not Hasse's bound. AI-written Lean. -/

namespace Ec

open WeierstrassCurve.Affine

/-- Jacobian point `(X, Y, Z)`; `none` is infinity. -/
abbrev Pt := Option (ℕ × ℕ × ℕ)

def sb (N a b : ℕ) : ℕ := (a + (N - b % N)) % N

def dbl (N a : ℕ) : Pt → ℕ → Pt × ℕ
  | none, w => (none, w)
  | some (X, Y, Z), w =>
    let YY := Y * Y % N
    let ZZ := Z * Z % N
    let M := (3 * X * X + a * ZZ * ZZ) % N
    let S := 4 * X * YY % N
    let X3 := sb N (M * M) (2 * S)
    let Y3 := sb N (M * sb N S X3) (8 * YY * YY)
    let Z3 := 2 * Y * Z % N
    (some (X3, Y3, Z3), w * Z3 % N)

def add (N : ℕ) : Pt → Pt → ℕ → Option (Pt × ℕ)
  | none, Q, w => some (Q, w)
  | some P, none, w => some (some P, w)
  | some (X1, Y1, Z1), some (X2, Y2, Z2), w =>
    let ZZ1 := Z1 * Z1 % N
    let ZZ2 := Z2 * Z2 % N
    let U1 := X1 * ZZ2 % N
    let U2 := X2 * ZZ1 % N
    let S1 := Y1 * ZZ2 * Z2 % N
    let S2 := Y2 * ZZ1 * Z1 % N
    let H := sb N U2 U1
    if H = 0 then
      if (S1 + S2) % N = 0 then some (none, w) else none
    else
      let R := sb N S2 S1
      let HH := H * H % N
      let X3 := sb N (R * R) (H * HH + 2 * U1 * HH)
      let Y3 := sb N (R * sb N (U1 * HH) X3) (S1 * H * HH)
      let Z3 := H * Z1 * Z2 % N
      some (some (X3, Y3, Z3), w * Z3 % N)

def mul (N a : ℕ) (P : Pt) : ℕ → ℕ → ℕ → Option (Pt × ℕ)
  | 0, k, w => if k = 0 then some (none, w) else none
  | f + 1, k, w =>
    if k = 0 then some (none, w) else
    match mul N a P f (k / 2) w with
    | none => none
    | some (R, w1) =>
      if k % 2 = 1 then add N (dbl N a R w1).1 P (dbl N a R w1).2
      else some (dbl N a R w1)

structure Step where
  N : ℕ
  a : ℕ
  x : ℕ
  y : ℕ
  s : ℕ
  q : ℕ

/-- The coefficient `b`, read off from the point. -/
def Step.b (c : Step) : ℕ := sb c.N (c.y * c.y) (c.x * c.x * c.x + c.a * c.x)

/-- `[s]P` is affine, `[q][s]P` is infinity, and all denominators are units. -/
def run (c : Step) : Bool :=
  match mul c.N c.a (some (c.x, c.y, 1)) (c.s.log2 + 1) c.s 1 with
  | some (some Q, w) =>
    match mul c.N c.a (some Q) (c.q.log2 + 1) c.q w with
    | some (none, w') => Nat.gcd w' c.N == 1
    | _ => false
  | _ => false

def stepOK (c : Step) : Bool :=
  decide (2 ≤ c.N) && (Nat.gcd (2 * (4 * c.a ^ 3 + 27 * c.b ^ 2)) c.N == 1) &&
    decide (4 * c.N < (c.q - 1) ^ 2) && run c

def chainE : List ℕ → List Step → Bool
  | _, [] => true
  | known, c :: t => known.contains c.q && stepOK c && chainE (c.N :: known) t

def W (p a b : ℕ) : WeierstrassCurve.Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (a : ZMod p), a₆ := (b : ZMod p) }

section
variable {p N a b : ℕ} [Fact p.Prime]

/-- The point modulo `N` reduces to `T`, with `Z` a unit. -/
def Rel (p a b : ℕ) [Fact p.Prime] : Pt → (W p a b).Point → Prop
  | none, T => T = 0
  | some (X, Y, Z), T =>
    (Z : ZMod p) ≠ 0 ∧ ∃ h : (W p a b).Nonsingular ((X : ZMod p) / (Z : ZMod p) ^ 2)
      ((Y : ZMod p) / (Z : ZMod p) ^ 3), T = Point.some _ _ h

theorem cmod (h : p ∣ N) (x : ℕ) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd x h

theorem csb (h : p ∣ N) (hN : 0 < N) (x y : ℕ) :
    ((sb N x y : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have h0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hle : y % N ≤ N := (Nat.mod_lt _ hN).le
  rw [sb, cmod h, Nat.cast_add, Nat.cast_sub hle, cmod h, h0]
  ring

theorem eqn_of (x y : ZMod p) (h : y ^ 2 = x ^ 3 + (a : ZMod p) * x + b) :
    (W p a b).Equation x y := by
  rw [equation_iff]
  simpa [W] using h

theorem of_eqn {x y : ZMod p} (h : (W p a b).Equation x y) :
    y ^ 2 = x ^ 3 + (a : ZMod p) * x + b := by
  rw [equation_iff] at h
  simpa [W] using h

theorem ns_of (hΔ : (W p a b).Δ ≠ 0) {x y : ZMod p} (h : (W p a b).Equation x y) :
    (W p a b).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h

theorem dbl_spec (hN : 0 < N) (hp : p ∣ N) (h2 : (2 : ZMod p) ≠ 0) (P : Pt) (w : ℕ)
    (hw : ((dbl N a P w).2 : ZMod p) ≠ 0) :
    (w : ZMod p) ≠ 0 ∧ ∀ T : (W p a b).Point, Rel p a b P T →
      Rel p a b (dbl N a P w).1 (T + T) := by
  match P with
  | none =>
    refine ⟨hw, fun T hT => ?_⟩
    change T = 0 at hT
    change T + T = 0
    simp [hT]
  | some (X, Y, Z) =>
    simp only [dbl] at hw ⊢
    rw [cmod hp, Nat.cast_mul] at hw
    have hw0 := left_ne_zero_of_mul hw
    have hZ3 := right_ne_zero_of_mul hw
    refine ⟨hw0, fun T hT => ?_⟩
    obtain ⟨hZ, hns, rfl⟩ := hT
    have hY : (Y : ZMod p) ≠ 0 := by
      intro h
      apply hZ3
      rw [cmod hp]
      push_cast
      rw [h]
      ring
    set x : ZMod p := (X : ZMod p) / (Z : ZMod p) ^ 2 with hx
    set y : ZMod p := (Y : ZMod p) / (Z : ZMod p) ^ 3 with hy
    have hy0 : y ≠ 0 := div_ne_zero hY (pow_ne_zero _ hZ)
    have hneg : y ≠ (W p a b).negY x y := by
      intro h
      have h' : y = -y := by simpa [negY, W] using h
      have : (2 : ZMod p) * y = 0 := by linear_combination h'
      exact mul_ne_zero h2 hy0 this
    rw [Point.add_self_of_Y_ne hneg]
    have hsl : (W p a b).slope x x y y = (3 * x ^ 2 + (a : ZMod p)) / (2 * y) := by
      rw [slope_of_Y_ne rfl hneg]
      simp only [negY, W]
      congr 1 <;> ring
    have hns' := nonsingular_add hns hns (fun h => hneg h.2)
    refine ⟨hZ3, ?_⟩
    have ex : (W p a b).addX x x ((W p a b).slope x x y y) =
        ((sb N (((3 * X * X + a * (Z * Z % N) * (Z * Z % N)) % N) *
            ((3 * X * X + a * (Z * Z % N) * (Z * Z % N)) % N))
          (2 * (4 * X * (Y * Y % N) % N)) : ℕ) : ZMod p) /
          ((2 * Y * Z % N : ℕ) : ZMod p) ^ 2 := by
      rw [hsl]
      simp only [csb hp hN, cmod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, addX, W, hx, hy]
      field_simp
      ring
    have ey : (W p a b).addY x x y ((W p a b).slope x x y y) =
        ((sb N (((3 * X * X + a * (Z * Z % N) * (Z * Z % N)) % N) *
            sb N (4 * X * (Y * Y % N) % N)
              (sb N (((3 * X * X + a * (Z * Z % N) * (Z * Z % N)) % N) *
                  ((3 * X * X + a * (Z * Z % N) * (Z * Z % N)) % N))
                (2 * (4 * X * (Y * Y % N) % N))))
          (8 * (Y * Y % N) * (Y * Y % N)) : ℕ) : ZMod p) /
          ((2 * Y * Z % N : ℕ) : ZMod p) ^ 3 := by
      rw [hsl]
      simp only [csb hp hN, cmod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, addY, negY,
        negAddY, addX, W, hx, hy]
      field_simp
      ring
    rw [ex, ey] at hns'
    exact ⟨hns', by simp only [ex, ey]⟩

theorem add_spec (hN : 0 < N) (hp : p ∣ N) (P Q R : Pt) (w w' : ℕ)
    (h : add N P Q w = some (R, w')) (hw : (w' : ZMod p) ≠ 0) :
    (w : ZMod p) ≠ 0 ∧ ∀ T U : (W p a b).Point, Rel p a b P T → Rel p a b Q U →
      Rel p a b R (T + U) := by
  match P, Q with
  | none, Q =>
    simp only [add, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hw, fun T U hT hU => ?_⟩
    change T = 0 at hT
    rw [hT, zero_add]; exact hU
  | some P, none =>
    simp only [add, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hw, fun T U hT hU => ?_⟩
    change U = 0 at hU
    rw [hU, add_zero]; exact hT
  | some (X1, Y1, Z1), some (X2, Y2, Z2) =>
    simp only [add] at h
    split_ifs at h with hH hS
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hw, fun T U hT hU => ?_⟩
      obtain ⟨hZ1, h1, rfl⟩ := hT
      obtain ⟨hZ2, h2', rfl⟩ := hU
      have eH := congrArg (fun n : ℕ => (n : ZMod p)) hH
      simp only [csb hp hN, cmod hp, Nat.cast_mul, Nat.cast_zero] at eH
      have eS := congrArg (fun n : ℕ => (n : ZMod p)) hS
      simp only [cmod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at eS
      change _ = 0
      apply Point.add_of_Y_eq
      · field_simp
        linear_combination -eH
      · simp only [negY, W]
        field_simp
        linear_combination eS
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [cmod hp, Nat.cast_mul] at hw
      have hw0 := left_ne_zero_of_mul hw
      have hZ3 := right_ne_zero_of_mul hw
      refine ⟨hw0, fun T U hT hU => ?_⟩
      obtain ⟨hZ1, h1, rfl⟩ := hT
      obtain ⟨hZ2, h2', rfl⟩ := hU
      set x1 : ZMod p := (X1 : ZMod p) / (Z1 : ZMod p) ^ 2 with hx1
      set x2 : ZMod p := (X2 : ZMod p) / (Z2 : ZMod p) ^ 2 with hx2
      set y1 : ZMod p := (Y1 : ZMod p) / (Z1 : ZMod p) ^ 3 with hy1
      set y2 : ZMod p := (Y2 : ZMod p) / (Z2 : ZMod p) ^ 3 with hy2
      have hHne : (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - X1 * (Z2 : ZMod p) ^ 2 ≠ 0 := by
        intro h0
        apply hZ3
        simp only [csb hp hN, cmod hp, Nat.cast_mul]
        have : (X2 : ZMod p) * ((Z1 : ZMod p) * Z1) - X1 * ((Z2 : ZMod p) * Z2) = 0 := by
          linear_combination h0
        rw [this]; ring
      have hxne : x1 ≠ x2 := by
        intro h0
        apply hHne
        rw [hx1, hx2, div_eq_div_iff (pow_ne_zero _ hZ1) (pow_ne_zero _ hZ2)] at h0
        linear_combination -h0
      rw [Point.add_of_X_ne hxne]
      have hsl : (W p a b).slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := slope_of_X_ne hxne
      have hns' := nonsingular_add h1 h2' (fun h => hxne h.1)
      have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hxne
      have hd' : (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 - (Z1 : ZMod p) ^ 2 * X2 ≠ 0 := by
        intro h0; apply hHne; linear_combination -h0
      obtain ⟨h, hh⟩ : ∃ t : ZMod p, t = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - X1 * (Z2 : ZMod p) ^ 2 := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ t : ZMod p, t = (Y2 : ZMod p) * (Z1 : ZMod p) ^ 3 - Y1 * (Z2 : ZMod p) ^ 3 := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ t : ZMod p, t = (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ t : ZMod p, t = (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3 := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ t : ZMod p, t = h * (Z1 : ZMod p) * (Z2 : ZMod p) := ⟨_, rfl⟩
      have hz0 : z ≠ 0 := by rw [hz, hh]; exact mul_ne_zero (mul_ne_zero hHne hZ1) hZ2
      have cH : (((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) : ℕ) : ZMod p) = h := by
        simp only [csb hp hN, cmod hp, Nat.cast_mul, hh]; ring
      have cR : (((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) : ℕ) : ZMod p) = r := by
        simp only [csb hp hN, cmod hp, Nat.cast_mul, hr]; ring
      have cU : (((X1 * (Z2 * Z2 % N) % N) : ℕ) : ZMod p) = u := by
        simp only [cmod hp, Nat.cast_mul, hu]; ring
      have cS : (((Y1 * (Z2 * Z2 % N) * Z2 % N) : ℕ) : ZMod p) = s := by
        simp only [cmod hp, Nat.cast_mul, hs]; ring
      have cHH : ((((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) : ℕ) : ZMod p) = h ^ 2 := by
        rw [cmod hp, Nat.cast_mul, cH]; ring
      have cZ : ((((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * Z1 * Z2 % N) : ℕ) : ZMod p) = z := by
        rw [cmod hp, Nat.cast_mul, Nat.cast_mul, cH, hz]
      have gX : ∀ R' H' HH' U' : ℕ, ((sb N (R' * R') (H' * HH' + 2 * U' * HH') : ℕ) : ZMod p) =
          (R' : ZMod p) * R' - ((H' : ZMod p) * HH' + 2 * U' * HH') := by
        intro _ _ _ _; rw [csb hp hN]; push_cast; ring
      have gY : ∀ R' H' HH' U' S' X' : ℕ,
          ((sb N (R' * sb N (U' * HH') X') (S' * H' * HH') : ℕ) : ZMod p) =
          (R' : ZMod p) * ((U' : ZMod p) * HH' - X') - (S' : ZMod p) * H' * HH' := by
        intro _ _ _ _ _ _
        rw [csb hp hN, Nat.cast_mul, csb hp hN]; push_cast; ring
      have cX : (((sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N))) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) + 2 * (X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N))) : ℕ) : ZMod p) = r ^ 2 - (h ^ 3 + 2 * u * h ^ 2) := by
        refine (gX (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) (X1 * (Z2 * Z2 % N) % N)).trans ?_
        rw [cR, cH, cHH, cU]; ring
      have cY : (((sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * sb N ((X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N)) (sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N))) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) + 2 * (X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N)))) ((Y1 * (Z2 * Z2 % N) * Z2 % N) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N))) : ℕ) : ZMod p) =
          r * (u * h ^ 2 - (r ^ 2 - (h ^ 3 + 2 * u * h ^ 2))) - s * h ^ 3 := by
        refine (gY (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) (X1 * (Z2 * Z2 % N) % N) (Y1 * (Z2 * Z2 % N) * Z2 % N) (sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N))) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) + 2 * (X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N)))).trans ?_
        rw [cR, cH, cHH, cU, cS, cX]; ring
      have e1 : x1 = u * h ^ 2 / z ^ 2 := by
        rw [hx1, div_eq_div_iff (pow_ne_zero _ hZ1) (pow_ne_zero _ hz0), hu, hz]; ring
      have e2 : x2 = (u + h) * h ^ 2 / z ^ 2 := by
        have : u + h = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 := by rw [hh, hu]; ring
        rw [this, hx2, div_eq_div_iff (pow_ne_zero _ hZ2) (pow_ne_zero _ hz0), hz]; ring
      have e3 : y1 = s * h ^ 3 / z ^ 3 := by
        rw [hy1, div_eq_div_iff (pow_ne_zero _ hZ1) (pow_ne_zero _ hz0), hs, hz]; ring
      have e4 : y2 = (s + r) * h ^ 3 / z ^ 3 := by
        have : s + r = (Y2 : ZMod p) * (Z1 : ZMod p) ^ 3 := by rw [hr, hs]; ring
        rw [this, hy2, div_eq_div_iff (pow_ne_zero _ hZ2) (pow_ne_zero _ hz0), hz]; ring
      have esl : (W p a b).slope x1 x2 y1 y2 = r / z := by
        rw [hsl, div_eq_div_iff hd hz0, e1, e2, e3, e4]
        have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
        linear_combination (-(h ^ 3 * z⁻¹ ^ 2 * r)) * hzz
      have ex : (W p a b).addX x1 x2 ((W p a b).slope x1 x2 y1 y2) =
          (((sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N))) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) + 2 * (X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N))) : ℕ) : ZMod p) / ((((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * Z1 * Z2 % N) : ℕ) : ZMod p) ^ 2 := by
        rw [esl, cX, cZ, e1, e2]
        simp only [addX, W]
        ring
      have ey : (W p a b).addY x1 x2 y1 ((W p a b).slope x1 x2 y1 y2) =
          (((sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * sb N ((X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N)) (sb N ((sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N)) * (sb N (Y2 * (Z1 * Z1 % N) * Z1 % N) (Y1 * (Z2 * Z2 % N) * Z2 % N))) ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N) + 2 * (X1 * (Z2 * Z2 % N) % N) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N)))) ((Y1 * (Z2 * Z2 % N) * Z2 % N) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * ((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * (sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) % N))) : ℕ) : ZMod p) / ((((sb N (X2 * (Z1 * Z1 % N) % N) (X1 * (Z2 * Z2 % N) % N)) * Z1 * Z2 % N) : ℕ) : ZMod p) ^ 3 := by
        rw [esl, cY, cZ, e1, e2, e3]
        simp only [addY, negY, negAddY, addX, W]
        ring
      refine ⟨hZ3, ?_⟩
      rw [ex, ey] at hns'
      exact ⟨hns', by congr 1 <;> first | exact ex | exact ey⟩
theorem mul_spec (hN : 0 < N) (hp : p ∣ N) (h2 : (2 : ZMod p) ≠ 0) (P : Pt) :
    ∀ (f k w : ℕ) (R : Pt) (w' : ℕ), mul N a P f k w = some (R, w') → (w' : ZMod p) ≠ 0 →
      (w : ZMod p) ≠ 0 ∧ ∀ T : (W p a b).Point, Rel p a b P T → Rel p a b R (k • T) := by
  intro f
  induction f with
  | zero =>
    intro k w R w' h hw
    simp only [mul] at h
    split_ifs at h with hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hw, fun T _ => by rw [hk]; exact zero_nsmul T⟩
  | succ f ih =>
    intro k w R w' h hw
    simp only [mul] at h
    split_ifs at h with hk hodd
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hw, fun T _ => by rw [hk]; exact zero_nsmul T⟩
    · cases hm : mul N a P f (k / 2) w with
      | none => rw [hm] at h; simp at h
      | some r =>
        obtain ⟨R1, w1⟩ := r
        rw [hm] at h
        have hA := add_spec (a := a) (b := b) hN hp _ _ _ _ _ h hw
        have hD := dbl_spec (a := a) (b := b) hN hp h2 R1 w1 hA.1
        have hI := ih (k / 2) w R1 w1 hm hD.1
        refine ⟨hI.1, fun T hT => ?_⟩
        have hk' : k = k / 2 + k / 2 + 1 := by omega
        have key : k • T = (k / 2) • T + (k / 2) • T + T := by
          conv_lhs => rw [hk']
          rw [add_nsmul, add_nsmul, one_nsmul]
        rw [key]
        exact hA.2 _ _ (hD.2 _ (hI.2 T hT)) hT
    · cases hm : mul N a P f (k / 2) w with
      | none => rw [hm] at h; simp at h
      | some r =>
        obtain ⟨R1, w1⟩ := r
        rw [hm] at h
        simp only [Option.some.injEq] at h
        have e1 : R = (dbl N a R1 w1).1 := by rw [h]
        have e2 : w' = (dbl N a R1 w1).2 := by rw [h]
        have hD := dbl_spec (a := a) (b := b) hN hp h2 R1 w1 (e2 ▸ hw)
        have hI := ih (k / 2) w R1 w1 hm hD.1
        refine ⟨hI.1, fun T hT => ?_⟩
        have hk' : k = k / 2 + k / 2 := by omega
        have key : k • T = (k / 2) • T + (k / 2) • T := by
          conv_lhs => rw [hk']
          rw [add_nsmul]
        rw [key, e1]
        exact hD.2 _ (hI.2 T hT)

/-- Injective code of a point: `x` and which of the two square roots `y` is. -/
def code : (W p a b).Point → Option (ZMod p × Bool)
  | Point.zero => none
  | Point.some x y _ => some (x, decide (y.val ≤ (-y).val))

theorem code_inj : Function.Injective (code (p := p) (a := a) (b := b)) := by
  intro P Q hPQ
  cases P with
  | zero => cases Q with
    | zero => rfl
    | some _ _ _ => simp [code] at hPQ
  | some x1 y1 h1 => cases Q with
    | zero => simp [code] at hPQ
    | some x2 y2 h2 =>
      simp only [code, Option.some.injEq, Prod.mk.injEq] at hPQ
      obtain ⟨rfl, hb⟩ := hPQ
      have e1 := of_eqn h1.1
      have e2 := of_eqn h2.1
      have hsq : (y1 - y2) * (y1 + y2) = 0 := by linear_combination e1 - e2
      have hy : y1 = y2 := by
        rcases mul_eq_zero.mp hsq with h0 | h0
        · exact sub_eq_zero.mp h0
        · have hy : y2 = -y1 := by linear_combination h0
          subst hy
          rw [neg_neg] at hb
          have hiff := decide_eq_decide.mp hb
          have hv : y1.val = (-y1).val := by
            rcases le_total y1.val (-y1).val with hle | hle
            · exact le_antisymm hle (hiff.mp hle)
            · exact le_antisymm (hiff.mpr hle) hle
          exact ZMod.val_injective p hv
      subst hy
      rfl

theorem card_le : Finite (W p a b).Point ∧ Nat.card (W p a b).Point ≤ 2 * p + 1 := by
  have hinj := code_inj (p := p) (a := a) (b := b)
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc Nat.card (W p a b).Point ≤ Nat.card (Option (ZMod p × Bool)) :=
        Nat.card_le_card_of_injective _ hinj
    _ = 2 * p + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, ZMod.card,
          Fintype.card_bool]
        ring

end

theorem stepOK_sound (c : Step) (h : stepOK c = true) (hq : c.q.Prime) : c.N.Prime := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h2, hgcd⟩, hsize⟩, hrun⟩ := h
  by_contra hN
  have hp : c.N.minFac.Prime := Nat.minFac_prime (by omega)
  haveI := Fact.mk hp
  set p := c.N.minFac with hpdef
  have hpN : p ∣ c.N := Nat.minFac_dvd c.N
  have hp2 : p ^ 2 ≤ c.N := Nat.minFac_sq_le_self (by omega) hN
  have hN0 : 0 < c.N := by omega
  have unit : ∀ m, Nat.gcd m c.N = 1 → (m : ZMod p) ≠ 0 := by
    intro m hm h0
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have : p ∣ Nat.gcd m c.N := Nat.dvd_gcd hd hpN
    rw [hm] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hu := unit _ hgcd
  push_cast at hu
  have h2ne : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul hu
  have hD := right_ne_zero_of_mul hu
  have hΔ : (W p c.a c.b).Δ ≠ 0 := by
    have e : (W p c.a c.b).Δ = -(2 ^ 4) * (4 * (c.a : ZMod p) ^ 3 + 27 * (c.b : ZMod p) ^ 2) := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2ne)) hD
  have hE : (W p c.a c.b).Equation (c.x : ZMod p) (c.y : ZMod p) := by
    apply eqn_of
    have hb : (c.b : ZMod p) = (c.y : ZMod p) * c.y -
        ((c.x : ZMod p) * c.x * c.x + c.a * c.x) := by
      rw [Step.b, csb hpN hN0]
      push_cast
      ring
    rw [hb]; ring
  have hns := ns_of hΔ hE
  have hR0 : Rel p c.a c.b (some (c.x, c.y, 1)) (Point.some _ _ hns) := by
    have ex : ((c.x : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 2 = c.x := by simp
    have ey : ((c.y : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 3 = c.y := by simp
    refine ⟨by simp, by rw [ex, ey]; exact hns, by simp only [ex, ey]⟩
  unfold run at hrun
  split at hrun
  case h_2 => simp at hrun
  rename_i Q w hm1
  split at hrun
  case h_2 => simp at hrun
  rename_i w' hm2
  have hw' := unit w' (by simpa using hrun)
  have M2 := mul_spec (b := c.b) hN0 hpN h2ne (some Q) _ _ _ _ _ hm2 hw'
  have M1 := mul_spec (b := c.b) hN0 hpN h2ne (some (c.x, c.y, 1)) _ _ _ _ _ hm1 M2.1
  have hQ := M1.2 _ hR0
  have h0 := M2.2 _ hQ
  change _ = (0 : (W p c.a c.b).Point) at h0
  have hne : c.s • (Point.some _ _ hns : (W p c.a c.b).Point) ≠ 0 := by
    obtain ⟨X, Y, Z⟩ := Q
    obtain ⟨_, hQns, hT⟩ := hQ
    rw [hT]; exact Point.some_ne_zero _
  obtain ⟨hfin, hcard⟩ := card_le (p := p) (a := c.a) (b := c.b)
  haveI := hfin
  haveI := Fact.mk hq
  have ho := addOrderOf_eq_prime h0 hne
  have hdvd := addOrderOf_dvd_natCard (c.s • (Point.some _ _ hns : (W p c.a c.b).Point))
  rw [ho] at hdvd
  have hle : c.q ≤ 2 * p + 1 := le_trans (Nat.le_of_dvd Nat.card_pos hdvd) hcard
  have h1 : c.q - 1 ≤ 2 * p := by omega
  have h3 : (c.q - 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : (2 * p) ^ 2 = 4 * p ^ 2 := by ring
  omega

theorem chainE_sound : ∀ (C : List Step) (known : List ℕ), (∀ k ∈ known, k.Prime) →
    chainE known C = true → ∀ c ∈ C, c.N.Prime := by
  intro C
  induction C with
  | nil => intro _ _ _ c hc; simp at hc
  | cons c t ih =>
    intro known hk h c' hc'
    simp only [chainE, Bool.and_eq_true, List.contains_iff_mem] at h
    have hc : c.N.Prime := stepOK_sound c h.1.2 (hk _ h.1.1)
    have hk' : ∀ k ∈ c.N :: known, k.Prime := by
      intro k hk2
      rcases List.mem_cons.mp hk2 with rfl | hk2
      · exact hc
      · exact hk k hk2
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hc
    · exact ih _ hk' h.2 c' hc'

theorem prime_of {S : List LeanLab.DtRS1998.Big.Cert} (hS : LeanLab.DtRS1998.Big.chainB [] S = true)
    {C : List Step} (hC : chainE (S.map Prod.fst) C = true) {n : ℕ}
    (hn : (C.map Step.N).contains n = true) : n.Prime := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hn)
  exact chainE_sound C _ (LeanLab.DtRS1998.Big.all_prime hS) hC c hc

end Ec

namespace Ec

/-- Lucas certificates for the small primes that end the chains. Generated with PARI. -/
def small : List LeanLab.DtRS1998.Big.Cert := [
  (3369869, 2, [(2, 2), (23, 1), (36629, 1)]),
  (107835809, 3, [(2, 5), (3369869, 1)]),
  (672895448161, 7, [(2, 5), (3, 1), (5, 1), (13, 1), (107835809, 1)]),
  (3030823045097, 3, [(2, 3), (7, 1), (11, 1), (373, 1), (577, 1), (22861, 1)]),
  (2418596789987407, 3, [(2, 1), (3, 1), (7, 1), (19, 1), (3030823045097, 1)]),
  (8054341, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (127, 1), (151, 1)]),
  (50505454022509, 2, [(2, 2), (3, 3), (58061, 1), (8054341, 1)]),
  (1943288425069, 2, [(2, 2), (3, 1), (29, 1), (71, 1), (191, 1), (509, 1), (809, 1)]),
  (280880441, 3, [(2, 3), (5, 1), (89, 1), (257, 1), (307, 1)]),
  (561760883, 2, [(2, 1), (280880441, 1)]),
  (43566474328304563, 3, [(2, 1), (3, 2), (373, 1), (11551, 1), (561760883, 1)]),
  (152717, 2, [(2, 2), (73, 1), (523, 1)]),
  (3970643, 2, [(2, 1), (13, 1), (152717, 1)]),
  (306968233401151393, 5, [(2, 5), (3, 1), (7, 1), (41, 1), (47, 1), (227, 1), (263, 1), (3970643, 1)]),
  (211247, 5, [(2, 1), (7, 1), (79, 1), (191, 1)]),
  (109808303071, 17, [(2, 1), (3, 1), (5, 1), (17327, 1), (211247, 1)]),
  (73791179663713, 5, [(2, 5), (3, 1), (7, 1), (109808303071, 1)]),
  (107077, 2, [(2, 2), (3, 1), (8923, 1)]),
  (1196901555382147, 2, [(2, 1), (3, 1), (79, 1), (1511, 1), (15607, 1), (107077, 1)]),
  (2235767, 5, [(2, 1), (13, 1), (85991, 1)]),
  (120731419, 2, [(2, 1), (3, 3), (2235767, 1)]),
  (1369577217137, 3, [(2, 4), (709, 1), (120731419, 1)]),
  (2184719446078165387, 2, [(2, 1), (3, 2), (13, 1), (17, 1), (401, 1), (1369577217137, 1)])]

/-- PARI `primecert` chain for `10 ^ 300 - 69`, smallest step first. -/
def chain69 : List Step := [
  ⟨742446373158385693933,
   0,
   539018885215183479027,
   299008725010185329258,
   1103360671,
   672895448161⟩,
  ⟨296954258548379370496370966787376861,
   0,
   136140616631776625307829798572197432,
   140765074839157946537410147710457164,
   399967282869372,
   742446373158385693933⟩,
  ⟨1060423657276262731982237719353593759863,
   0,
   295226896507625084934504683478459431531,
   329164051015692577214535396433852454620,
   3571,
   296954258548379370496370966787376861⟩,
  ⟨396266535216594791526218663029130194370358313,
   0,
   382219220512389447097095344686587492067328035,
   100567823213071002609612384210278453002528113,
   373687,
   1060423657276262731982237719353593759863⟩,
  ⟨1430002686704238241637958575037288294347333599792687,
   0,
   853590171832733481314135313121960396290461170109413,
   135372797968799008776070264791046354915828565570436,
   3608689,
   396266535216594791526218663029130194370358313⟩,
  ⟨7934075975028263037579773163544088474141454518388198648661944973,
   7934075975028263037579773163544088474141389516676216591566776973,
   4732142617762241260787769354769581100728609407041161842486478392,
   2624006887588734210547865307289054120869783945016347378322080278,
   5548294453428,
   1430002686704238241637958575037288294347333599792687⟩,
  ⟨559336488087542487623298848483531124124294339788699304828440483109009,
   424875947566835146382957138025546285423002016771523969574718523317603,
   468138681775860753040882970213352710067664657273727751762173250058092,
   2950878023468322176389632420017061249973231982106291215530193607620,
   70498,
   7934075975028263037579773163544088474141454518388198648661944973⟩,
  ⟨316226279108657296191777416679029014688818172063917965968199644732358048956289990279871883,
   316226279108657296191777416679029014688818172063917965968199644732358048956289990129343883,
   180659188195866446914304461145469275988568260014680794135928445355397249232702590182361936,
   17928412515641150429966700596994111383975092215793747057318966702425515492757284431848026,
   565359646372943769666,
   559336488087542487623298848483531124124294339788699304828440483109009⟩,
  ⟨1897357674651943777150664500074174088132909035116176187530189049494940974013287383306673211,
   1897357674651943777150664500074174088132909035116176187530189049494940974013287383156145211,
   1052877904381649368373268910194552091103288631425678660969135148760575134595534434221125965,
   780671112403874771026695873488770122952315698102767466925092472560480160515354023508491527,
   6,
   316226279108657296191777416679029014688818172063917965968199644732358048956289990279871883⟩,
  ⟨7589430698607775108602658000296696352531636137759898703775849568041344146412578261567720439,
   372282778942801103485788687319345504987003923321661395804397214573962394594889973519230412,
   4735118337428414514919344015550444736198302410909477925467929611612704012922391328877250104,
   1457610740020143609310438997414308422169109033815825521486887493098144786840249602498060337,
   4,
   1897357674651943777150664500074174088132909035116176187530189049494940974013287383306673211⟩,
  ⟨3559262460269588044180363162110639531524503326048900512837073112984080167415284525129824612698219643,
   774062842774595200378329347333104594576674563083091474214681392039676758697454605787853050181242811,
   3165493021691029871413438900786273773145377641310281727945043045514895803831047269812581425134628372,
   49746034766542979440274553387198859843904031347619168624287199512649494404398138055313381767548552,
   468976212,
   7589430698607775108602658000296696352531636137759898703775849568041344146412578261567720439⟩,
  ⟨1636633255107839733568306321627593051415700949193131768619886783055660814841602885754352579739416079459911139,
   834637027259301952100586956907912311409187536333376434756075777897660409927018981913747670033935578577788037,
   1339518087228480170569680372340696378887551206882963577138907805030716377482132089620102288381249540187830891,
   274613051186052782747517139998861379269865400664941512224557951176712822012430798174218937082588907563033250,
   459823706,
   3559262460269588044180363162110639531524503326048900512837073112984080167415284525129824612698219643⟩,
  ⟨99869010953001529244789488598487928611181898946321687198023648096912848859015780029327483894477036012304012856733021,
   21047196460218367106940097817173993513647147767765571958998853613396716452419198761127271602979767725912130694148157,
   36869963309577906178833120963925446333578086292605692048464445726274368063284094788012795873582576522541658781990644,
   20077702107989400024500034700640180909483772314470278943926832648485914739267446474225935059787459163611190062614741,
   61021008,
   1636633255107839733568306321627593051415700949193131768619886783055660814841602885754352579739416079459911139⟩,
  ⟨16977731862010259971614213061742947863900922820874686823664040348692950339244090657795018562760687970994844180758892097,
   6091074176696035505884639533220236905664074932314275074553276536081588650911527493587614644874216371618166509982904427,
   10872312171884767221074691260592524443206555818848629776895205045053994954362806657263378340490646560371191488748760365,
   4580165512642868135334585778964575448838558512773413692194634527611956853814242385223179161980479517693560724391434869,
   170,
   99869010953001529244789488598487928611181898946321687198023648096912848859015780029327483894477036012304012856733021⟩,
  ⟨170580130509066237270856316154283844905165616189459810773617422360221447947389597408034431297734606399922068270579540746710286677161,
   0,
   126424742976497220308146198328349449083764580380214861035898285419125297805915426315212178326856845104519508257976033707063233283640,
   61431277526657172853280197249199197172007395734021161293013128138914303052675917443288740325429485411696084175288444337638991101568,
   10047286168464,
   16977731862010259971614213061742947863900922820874686823664040348692950339244090657795018562760687970994844180758892097⟩,
  ⟨261964512086296765365260357838669866284675276253790546819935163188995748892207326190798722396369355885112193044704455972928875275308475069,
   0,
   159685951155126404922908231589816288929336608594207250091946154990673372447208038977699700029829057682873113287759765900453959950501281047,
   20422324932397874878869765065883633926590946754916693422536744070477211481652477092552771154579070603928614807199753744998163707969769245,
   1535727,
   170580130509066237270856316154283844905165616189459810773617422360221447947389597408034431297734606399922068270579540746710286677161⟩,
  ⟨1427154840167103164648269577394029533424432007377611641503772304659577515899057294230590154693330467953101887035635942222108682198860154215369988339,
   1427154840167103164648269577394029533424432007377611641503772304659577515899057294230590154693330467953101887035635942222108617197148172158274820339,
   1156485836384796668899087075024592775844154741952705533214867447698877031461880208927664732567240704417388910253414587622969376821845753056801628403,
   155384341045446426262808962957396857967280715640111155332870990412172182540754622022497897118355948747198650500429593874507439576195973341196595272,
   5447893796,
   261964512086296765365260357838669866284675276253790546819935163188995748892207326190798722396369355885112193044704455972928875275308475069⟩,
  ⟨22005468403751493671418912999985866186559149625245373747546298850373521762300005362600514189138232582258603938468449373725416419738326596840187065039731623526350571,
   22005468403751493671418912999985866186559149625245373747546298850373521762300005362600514189138232582258603938468449373725416419738326596840187062691453667966926571,
   14705619923325355531901636322731267354466598852803811025164869753218375398531202579890463822200583251515180788396266263658433938717331678002088325005857401917442593,
   3360370581961941636140209708080424547824013945296046868731600231613327031757485626742253106775684787336898460006160166293371963973002478992506523354354193130521764,
   15419117662926407,
   1427154840167103164648269577394029533424432007377611641503772304659577515899057294230590154693330467953101887035635942222108682198860154215369988339⟩,
  ⟨4729196356866076470049669101497060679419797125500703720071544826071961689423914746420551046229847001551537969573112328507062097749742521083386263880710467261389257149366487651,
   4729196356866076470049669101497060679419797125500703720071544826071961689423914746420551046229847001551537969573112328507062097749742521083386263880710467261389257149215959651,
   2718654266941124854361449368612748714335306784215514718793875934643182982473816343722945623814060607948652658175274340214533936189421660345429432400087012443253644724032896542,
   1523313083881561648189797800591658717550829457435452715444911963304108866908258394374027717542559622608269073903872491481301067684823386753326048610875362904290573939312800303,
   214910051906,
   22005468403751493671418912999985866186559149625245373747546298850373521762300005362600514189138232582258603938468449373725416419738326596840187065039731623526350571⟩,
  ⟨2849938356247255393598693754434394440736035121401499904712207486818484359878243397812152810653722698937631989525379560429191312983495371634140547094476900908112650203457545768403537873641,
   1445878214236759628037432033819868146361942643099649148910247500840447199164111382034086037575642206145702705229077741998562643697457418791896465219049670822741661839205877999460635258806,
   849889590859481276204076604813161360880947426290118065363567157588245065872760757017594153427066271351959182782671189433129291327301126273449547715657041652057501312068999316382618623792,
   685243581621392036314958204596467561264627439988151920795658275712855403922878345462185074355644424887425979810584697349780882795098779139563722861361484179454084526536256088737217460274,
   602626353653,
   4729196356866076470049669101497060679419797125500703720071544826071961689423914746420551046229847001551537969573112328507062097749742521083386263880710467261389257149366487651⟩,
  ⟨147303421515485727209128831462284369385148227291753356196813748349733954523804170009345833187158063590235414394706336846675246236562478269982981618570277977263458246238783909847941682016670833579289,
   33160760224392529727593650659357908383559503793572711772439665402781177018488052326949176273646090255381965472322964847104805360636740531404576323669820462746438078235049651964373933102129388383967,
   23131713105790236835062691634163054486153052108656569809248430526356902136745997505864940329437847336063277804424159950993788756597476394923842432411004131979197054481730511294473298778579312388652,
   54868468222767069957219096104554014080386465518531467797797219952287803089359615826891766556722574847796621274338584328605862524676453677789128220183198515030767029726915313960948562729895378614991,
   51686529006,
   2849938356247255393598693754434394440736035121401499904712207486818484359878243397812152810653722698937631989525379560429191312983495371634140547094476900908112650203457545768403537873641⟩,
  ⟨538541309060615818676575007826111654472101918978650270255551063966627337739028045554168366132249880517175557965717218179811126351280749902841549415141688976132627298843971089440481442014477595102026947,
   197442760474388637594949854489496775013076350215026223597955238839538855761357644549241366663316082855180291902323872579897007993162507438480805510576352465241212749532366268607506610889484789930425205,
   275317648461234421376852610503104330405766826209696906973742626599826236578837374335855826173220255586560404461529822477539560862028632143015459832599016506138926489081385600567524927660825105179107311,
   124710298548143625140292655581892737676356577423137650549473253215510875036318420212418959827019674016721836870473614252519080808672635195904455923782920403037763081492765940589755688532645419575630516,
   3656,
   147303421515485727209128831462284369385148227291753356196813748349733954523804170009345833187158063590235414394706336846675246236562478269982981618570277977263458246238783909847941682016670833579289⟩,
  ⟨25849982834909559296475600375653359414660892110975212972266451070398112211473346186600081574347994264835564376400514835410444262261171507434142563578188152198464049663727877683448897012973054292194789409,
   11665551157904412169845884681987051427323681609785238613569353674705574990158184929627291072888600425962915388083471470365189862734584690422267769502703656432041412719203348936121115339225734171536344932,
   25028257388612496323286402047049892652432213295935091843799591916202839807969047803096637354876182759758104865350209537058298018199627216304844465156406403056800875108286927281898945487686762730748316321,
   1157368407741310031190649709372670857819090831622017660680868270251804781321315557830907364644444612768509561337052855250437327615198079954193116576820700162728540813190126814841228789324789339909523613,
   48,
   538541309060615818676575007826111654472101918978650270255551063966627337739028045554168366132249880517175557965717218179811126351280749902841549415141688976132627298843971089440481442014477595102026947⟩,
  ⟨516999656698191185929512007513067188293217842219504259445329021407962244229466923732001631486959885296720978977985895615830270424000165161837223051343469290232819037346031958710537747724524509656535663797,
   349624012478994653871726118928686141342809123069707776963445635948864115533248416660411577388904300593369042623802887779345051777550454694941084811080426234064834627631761516642864628536709356019869639094,
   324569474818925329328645471389842966004123705171275830873533847283158772460771053001422717357425779590162509227999937381966950539724189265308900685074487895918715451421646828567931103986555065093986205980,
   202128730920195647808726361109805752388540711680553098321172857076903460766870044788924794106424171513808311222972373129956439399521705149302331462574135596759600724035700000128576420204046929080272961879,
   20,
   25849982834909559296475600375653359414660892110975212972266451070398112211473346186600081574347994264835564376400514835410444262261171507434142563578188152198464049663727877683448897012973054292194789409⟩,
  ⟨141770094860807892432032994164210745172201317039905799512319788263427182725871731425018291381459678866411368276311248268673784998447516077210457977187227970208383682625611362902155516501318862548182099438111311,
   24892521090118140279820230806457373464054207380970981510906054509714764505415149157395964021785170298822940510685256908303842615150695983396332035711925487604800676515430946206272987410973620890438298051550149,
   73905017820640343040015128932070465005585940465714190092728782302373233772152571839715307853659890748939368289479531209962240426242178928643451308085766576597484079309195369670434931720061774490344312194752495,
   28144195730092685153829061015741563748766098117894990183116109311563463869099654272297579365684339753514936344888454670807399289349091141738025025263452379129290142890595481361949897351312429564953857388557727,
   274217,
   516999656698191185929512007513067188293217842219504259445329021407962244229466923732001631486959885296720978977985895615830270424000165161837223051343469290232819037346031958710537747724524509656535663797⟩,
  ⟨97254285074514214208374633996648571188130103489375378465451374748711047349948007757562547887681339702358184524349350673261166427848523220276608803125442154706874143464325553111596619715144693727959987597797470067,
   26777155330920461247630239253493260121118233658688694449360421268766235577800613630972993329533340570157970019276145029025742113879575323056775152936482046823293905601868348826534010655247765191493302951763879211,
   67932608610408351815338840545279890971680989782819002653858634800319761843259131474737058782530224418801290467233828589206965024555450474503417938132514073215683781306039258830458996545826200711650437832264740778,
   17391969005354375531371839560277683315182980733077956786632695687144540804174587885544949441207277299911758460027712104847433917693391980446654653518151656361144278261522485287803525525941315544540566037613929711,
   686,
   141770094860807892432032994164210745172201317039905799512319788263427182725871731425018291381459678866411368276311248268673784998447516077210457977187227970208383682625611362902155516501318862548182099438111311⟩,
  ⟨38028361894205176407993584840027098604259797322836349933152113129068641099493455847989417051974395446776863802508995876780319541213131385054211174195792645691789674804237189418718486312371283810356987684056848017636548207,
   10367919366207546357275410746672089668730135064057438134907835248283942302399278251751045374859943419264894071247322149501812035885855603115327643371682972450450718499010588691892544690086133066493053832089169714611105719,
   32693337732355985692506630183786492778471434822389923980394246676517791326754490068898822161015171814405269784990095040756414664968691430262779620088008522991441406453782558057369190755469498180274134839416429735235105716,
   2225677125908240703556890280723529815251937308784678871407371741559522233172638739358592943019186178891705855657027910739256930988120945112548467917983090967413271817038438656191239092059853182747491580604130572956062524,
   391019911,
   97254285074514214208374633996648571188130103489375378465451374748711047349948007757562547887681339702358184524349350673261166427848523220276608803125442154706874143464325553111596619715144693727959987597797470067⟩,
  ⟨1362160776353886957012566905124928889211211863426724368887330317796579416144105660231516664616911043501840810181019635061642752599527868627753436614094545441753203722646218942121318004301244202077047144128404922242083930908900736331,
   0,
   1123334529321719505231888252829989631932655750206791203507311544561356455968243708516410539676548317048775227635504305596489840270029900185544476600854160943837984003353529354335556950824678365661541097720671798480980210062621750196,
   443569677959564269157269731727974459488125065388681864968407654631391416861557727579088469542977884545468487293748321187121728179723846947991372001722021472721575092442828377477649887598322895194015236660965216000410104367040728932,
   35819601700,
   38028361894205176407993584840027098604259797322836349933152113129068641099493455847989417051974395446776863802508995876780319541213131385054211174195792645691789674804237189418718486312371283810356987684056848017636548207⟩,
  ⟨12259446987184982613113102146124360002900906770840519319985972860169214745296950942083649981552199391516567291629176910844280112711623375864134754522952265301920386534728450300609043779068727755769710583507481640597137378319543180927,
   4756751332884467141059634490296244628452659289822624916989385353050718319086944481841849615294739194146106794808053639315962652635363809409009276083869357097234859976483611772225591940274867677265309753881564537721328781975247689179,
   7052518598478394806839976186263763129997555603352736743675532912644023217447320258393900056605886161922652504190002123063158671512813612119115794466659269037093743754362974121485302441146137761573245281882568178340237820395837785656,
   3492138045881073393019449714418791964613894915340052036202805332121647753974748409115390561418425008218142438077289771804132761112440459327801974594543801441812987005586391795023230921717956355787244459360335373569939187051299482060,
   9,
   1362160776353886957012566905124928889211211863426724368887330317796579416144105660231516664616911043501840810181019635061642752599527868627753436614094545441753203722646218942121318004301244202077047144128404922242083930908900736331⟩,
  ⟨343264515641179513167166860091482080081225389583534540959607240084738012868314626378342199483461582962463884165616953282967965424778496124547635905370205738607100185588707113166624827960337919716447776493157344490411752104095625689767,
   231033536193759081851055509845557774205619910687963063989728734768954771664269510923522441451804480689105310955102347492977698779304076009664139326790972296184520197051338904592850077733660491016528542031510404775401318771652230684459,
   194824584189387852864516595528404253638854476771379943790782725903704899196337431900122240943867085396034133346581581170884427892389606831664106329672461019985421131631607544671890461695626174867389787520154265193933750283428890828378,
   105309746012664076918741483450622409681305639745981276468482596066635819379258468231845411905196189555266402840601890576046277241924769936480346681821240422651923511303008499895616566201324985323312256566916735637753904065304233834713,
   28,
   12259446987184982613113102146124360002900906770840519319985972860169214745296950942083649981552199391516567291629176910844280112711623375864134754522952265301920386534728450300609043779068727755769710583507481640597137378319543180927⟩,
  ⟨33956021437973444498056982730915946127705765472663668214964114411015997192362762460238922125537775047069858103067095614954342812833449913139718965546738457137146275525560192477227538626481165963113134627455135166430101931972593239274985716379,
   33956021437973444498056982730915946127705765472663668214964114411015997192362762460238922125537775047069858103067095614954342812833449913139718965546738457137146275525560192477227538626481165963113134627455135166430101931970244961319426292379,
   1668559797811989660371967520490862961539139611084792872681767437196977484959562122594436121794033412419275655444630610923514885548914760523783727778087326695883099813488749554889650929213384393769885900283331483053750834402153437384061355467,
   9313684746788132891782411511530948534884964821729592310865443366996979346609997846764935627259466523506062511323587459570278187447162663870375092998152606083910977152250423173464716967134537255801852453276227920907842256995370992892237751805,
   98920861,
   343264515641179513167166860091482080081225389583534540959607240084738012868314626378342199483461582962463884165616953282967965424778496124547635905370205738607100185588707113166624827960337919716447776493157344490411752104095625689767⟩,
  ⟨203736128627840666988341896385495676766234592835982009289784686466095983154176574761433532753226650282419148618402573689733217702373633421670273764898963777978201504824083061177312695266647651012315395122590108332269234033031238177201701312573,
   76671961772625586494223189697774521896587919051690283904411052506039585877752410318339086150549756446083985783467957211799058538855969529282438496677577258407619399067340652615225641516096893064996848538376494809289596493099978143101535776095,
   193949240687580313128719229494053139581787902738156491411569558807818060130617853783556496378745704559296193349968689893188704583509920691218959482465173471871784137549535246903179820065717358000829030812540860778822476150763953065320509603717,
   100462209279876050591194899411099551383966323912741900891287512323253495566313936725036161026357294322814968010390862809327415887986928282723812061981094984059521997168208973715973729038873300034254451989705532763256595046516754721951797164013,
   6,
   33956021437973444498056982730915946127705765472663668214964114411015997192362762460238922125537775047069858103067095614954342812833449913139718965546738457137146275525560192477227538626481165963113134627455135166430101931972593239274985716379⟩,
  ⟨38132516183039637334310729093899375394781709984719604603205661424911868137847311010407121832262838859182717724465065314117050489654694824590759641116253673482283687004995869507435345766610799823629963584741541174955933835536556013901884757775888531743,
   29895566705260285958484781600676333736903181599810077138211678794077108295801385042621685177224243566185073569007242379234662763454501401181664387102662485934896307406193990176859550890548022149300761046564169169610796132811131591620824144481467154619,
   6643456594464960907953078495504075123956349486387122958058107487152235802171342175427620762520884555166310239343926901863706722990482892735765030612813736039384071273175029946730580125231910429150332133689442981755969345724464371996520092906310810342,
   15561457674167601245283638114097305223136305265169191979600697648459232422309647061101537632186751329779496677871064036977626380945880339329908655375111055221398423472349834620410048251512399712554603081505670160789229320897060934083019436756885512477,
   187166196,
   203736128627840666988341896385495676766234592835982009289784686466095983154176574761433532753226650282419148618402573689733217702373633421670273764898963777978201504824083061177312695266647651012315395122590108332269234033031238177201701312573⟩,
  ⟨997794624421045964965472885750029406314867060795350917862412205820499858506066520626365495555599966419846163382692873981843112562460276973959693739477576674163202255445320501901026983576111072666928809098092677892950123136101300600647118118750597514243673265469,
   0,
   719427580197072795046063935994723184062557019483651932837138462123120441820518412976413715570376384443183393975545517562322215926820554795397111145377971816348915850945271324388078460959220465537422775727899909511596108496521881327408855900663830209173921007160,
   273848354080903614254216796424530396182830135533282332888064686922572321442998027281028811343681619073929794746119157515782263650510455727381046923482237280187231438697247855211266272146260051420197052920031549499057026626486924868752597129972047982615332485791,
   26166503664,
   38132516183039637334310729093899375394781709984719604603205661424911868137847311010407121832262838859182717724465065314117050489654694824590759641116253673482283687004995869507435345766610799823629963584741541174955933835536556013901884757775888531743⟩,
  ⟨2309617889415506790567170806085265957232035364509004601165370369828175168597006132383439938063734759469360319717426241187069364751714020292294325345506496006947284444106886372341644902182032044763780811571465530932479929921200667297169522413670209059487500505833645089741777294853,
   1813404708711635551588428975671557552133353215323278540022311653988879622689221269176704136465839863416953925035763532374641996713274685019019469014462135640589096875163070416313161578711566692754926849142746137525985453737084840341192529073992984697009339435886680324585811506240,
   2304637747194628232729374536651478431706487824937962497881796295542899760891194712645688960238128771054046662657465863881262148915282788890678265267466842737451526901085258440161693181148793875819359254439075480661539104892783210963162822888187106825562209477250122906740035683981,
   135177550867039602798433394803921740477014961900267561718756254296781136907375016749003990064581956205581074995562420431688282986527699239697640663838861554342715174559903250603324948573941082454110239306078100622285137120524977997651597607074257751935797059289399951689286875902,
   2314722722379492524,
   997794624421045964965472885750029406314867060795350917862412205820499858506066520626365495555599966419846163382692873981843112562460276973959693739477576674163202255445320501901026983576111072666928809098092677892950123136101300600647118118750597514243673265469⟩,
  ⟨1062249224764416331880363715132903647554624881890502540239430867677297957065747888547719413498331024045711234699870442124904681165882482459709803695606186060094739521848352478857979610420759250386002340528754021543552719471118769502296130812343589437457557335444076099969197963192980961243,
   889824825730932898548242737679932334468705401923679407106395560585941500638541578367205673735778823120428883148411810557330059271680734305481835812326740401164605047378653597366074504925937336840741124610264885593959307714131443924385407972015426272821020915510049981861791648444130983769,
   447267892463825058546912598439578336246657115794965269870706628118482929182094917998154653239478990890328407563111785553192344486085141389486570049297163954621833395321669595408618347320744785965071111770780261402060343509015913573723735151130791739103853862716504460818728055320366942770,
   303939458283036384490732935173629030823135836034573016854388021739658632196154183722959028912746567408556760514590566821225041217764539359455118757067680135046129319245445730437960523937868542490326633361856100432582998118233372134061597277707121534051492407486582631437422319639943848380,
   459924228,
   2309617889415506790567170806085265957232035364509004601165370369828175168597006132383439938063734759469360319717426241187069364751714020292294325345506496006947284444106886372341644902182032044763780811571465530932479929921200667297169522413670209059487500505833645089741777294853⟩,
  ⟨1236458097625780610308743364414699845753583362520544956838697529976374822024530542269545397312057311989207877190649194633389048877087209583102211497735146824320334238147832674453627667407541021540571023570691394407636869138642695814429945251247851307410823428169095548690609689509038951904103,
   0,
   59618215237859447630675496145759258376635112999491571160673835699048587175128914633382778632767629598528230497396092153922548282395639434997053018572843178990083653213325781287189481677743171854320687776260275249164643472087330113813036808314710070746950531173225651761063127559863710844472,
   34167537607305375702640700991605198132368256802665678306514988869748766491843593739081055918795122287019884885039731121175035907352161418093219435944070867658968308407905015349090714375774444024404461801587056931094403563383767730279001341216952811609753545809853091988153897950439959054824,
   1164,
   1062249224764416331880363715132903647554624881890502540239430867677297957065747888547719413498331024045711234699870442124904681165882482459709803695606186060094739521848352478857979610420759250386002340528754021543552719471118769502296130812343589437457557335444076099969197963192980961243⟩,
  ⟨560115518224478616469860744079859030126373263221806865447929981079297794377112335648104064982361962331111168367364085168925239141320505941145301807045798353987328812139350456992267185691775752827790670913857348982582661067242768983185082996402227340515380739584834521376744811705121145163100743,
   0,
   162072324774167730208424453643220302909588389592191596402917615851376742505556773812299078810838998866493301891951849464287401005683817923855148340214525842406342841659569981637288360778366218979033633363904209850902253309115573998557461900033515035189476584029420925720957955709630608963911560,
   155711006367374436054598297809529482752992067683062532455285986697312270103572433716291039980194728074786790113749137115725080031519823506401702847492193714276553586294604985774791869999074960219897045467791627391042025985554461765144116426873628171493838976860455846758013890529254287808456069,
   453,
   1236458097625780610308743364414699845753583362520544956838697529976374822024530542269545397312057311989207877190649194633389048877087209583102211497735146824320334238147832674453627667407541021540571023570691394407636869138642695814429945251247851307410823428169095548690609689509038951904103⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931,
   234872835404680435226626214129913396639426705281940089692787172119921363820354902905711432825513049058920377580857848805622017645212682560360596944730421244094703821414143911310999306850851145786320490863232865491756615510023543904514005668794049574632828575461166790478971962692831742913162630927743,
   782782921421392371959881859561759699458418250738746540147393453866516450004362269549736972736879212419620203148570990078544654265903859423689511411627037849197558796750078640284262299613624944317509886681319482607600809026198119943099994363522379459859715363560605580087563809174914523067787062059251,
   129370902903457667329928984186448907340097054518377578297578274793261588004534356595105661530968191301861911971358375402017501897803762388689121014151004807048034106852132010135979762706270466598427253299682290134646256954771324436179399334726694119039518066045109129972826377789805751922192705510684,
   1785346,
   560115518224478616469860744079859030126373263221806865447929981079297794377112335648104064982361962331111168367364085168925239141320505941145301807045798353987328812139350456992267185691775752827790670913857348982582661067242768983185082996402227340515380739584834521376744811705121145163100743⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 347`, smallest step first. -/
def chain347 : List Step := [
  ⟨430535948398137344952957925153,
   0,
   343933984891227791716762614671,
   56910662923658943709258703853,
   178010634174528,
   2418596789987407⟩,
  ⟨409724271188519782555113289043106151,
   0,
   178380183790529108175769877643800078,
   63776076134926306894616149710607456,
   951661,
   430535948398137344952957925153⟩,
  ⟨6217063083605039386496156319042119797669597,
   0,
   3118654244281675725992570811335344932839962,
   2376509353279957498083406941872415765272983,
   15173773,
   409724271188519782555113289043106151⟩,
  ⟨172289190702868824198702508516232271188032946083613729,
   1,
   143781413142558254360105861802313869369864860633041118,
   62422915907662371609005110242934274853249332957899742,
   27712311808,
   6217063083605039386496156319042119797669597⟩,
  ⟨29204008081758630664271743217576872418694413854084030537556291569,
   29204008081758630664271743217576872418694413854084030537405763569,
   866936394398285704179536091322532294179633622785139573562756978,
   183394775722643493962718875076405385016624958134212394340335511,
   169505747648,
   172289190702868824198702508516232271188032946083613729⟩,
  ⟨16794378131585017494733415643875149730353193228315738398912782892564213,
   0,
   14724529937508625756235524868867793386526483582491713664917649707760902,
   5946928291875913934148331442842129530539788843425672611439794798937248,
   575071,
   29204008081758630664271743217576872418694413854084030537556291569⟩,
  ⟨1010416965908680992553141218798104508378695997859423002816570369771634709561,
   944024417310821363474814371048488181548181414637343565915608193906347867688,
   641830369104510063926005711320563009496325165430806507831635529327256091243,
   375719585338425413849831822946727905290729113629693757776400166089773511204,
   60164,
   16794378131585017494733415643875149730353193228315738398912782892564213⟩,
  ⟨237488403667176380489690312066306483649300633232712304072273314478833696666275849,
   1,
   55738323116923439413670937687317579764499726400694612397763112789631710468078479,
   23160896290865290575405943107756360713832379700051958841727491654014117395532457,
   235040,
   1010416965908680992553141218798104508378695997859423002816570369771634709561⟩,
  ⟨21373956330045874244072128085967583528437347817868624352429268288037851432405587113,
   21086351773515394427212197186172789937046544069958866306756851936900648856558341824,
   3570491399826419235300744616641030334742656840941548293251458617765826847558695823,
   7567170989897697824410907923258958786232521510496768478710072815019630199773941118,
   90,
   237488403667176380489690312066306483649300633232712304072273314478833696666275849⟩,
  ⟨1375189299939728915146616535760933878978974754562371404022202067648198107259907679054431073,
   0,
   763788477015087073322107182550378829137759823022353908868154521906393759637743708389326333,
   487856122476331392637283673216531541352601054676282506833699376626245756381037308926020786,
   64339483,
   21373956330045874244072128085967583528437347817868624352429268288037851432405587113⟩,
  ⟨601184761402197175844548640952589780222148313885964714348396835718813144549492925798296822603347702569,
   1,
   522945632555188460660709680506241860577290989323769909992092750313772223545669523753400060882569212852,
   25442672914693734953736885362887146527480630785055666492412604500698368440445830944391029653095289123,
   437165095328,
   1375189299939728915146616535760933878978974754562371404022202067648198107259907679054431073⟩,
  ⟨34267531399925239023139272534297617472662453891499998109356486491675187220036400765713116451436465603111,
   0,
   9398319073695924936956411093433981302516073131000961252604783364387676794182708154122093560778658006848,
   16219257849138231714702025777766506203713154114904592653283705149580388661839283722373068051600968059285,
   57,
   601184761402197175844548640952589780222148313885964714348396835718813144549492925798296822603347702569⟩,
  ⟨4824662815921074103023870737193898754446037533199850737667690834871198768495811128477271342752727862364437583,
   1518303370454222531890000504563255437972945011061258651690866116818047124844611373113011817272281834700038059,
   4797932370432295780909938105233815710176215649544290415506945547570864951192385720484564219101233986892689741,
   1346211674562157195871069140883615361593763574401675992398660026468125599227398048644074420454338363322353802,
   140794,
   34267531399925239023139272534297617472662453891499998109356486491675187220036400765713116451436465603111⟩,
  ⟨223343589213510891548765298714839094138366557534379372634239390282933818378931376161185917009537720535542276699604271200032663,
   0,
   174939348343445064674341133361984961967819744076869296679789231656669132211050658359330337739139172752894844031536997015571334,
   4379456580419010035276872404121496770182272313619261283149613321621829487741935386048024401157462293455418106341340959996565,
   46292061794762433,
   4824662815921074103023870737193898754446037533199850737667690834871198768495811128477271342752727862364437583⟩,
  ⟨524121298543265940349188451385849528112587691021712196133731713229099210131564743461757342436283142618435906359141978617651326603995520115354849,
   0,
   276859400026030650291407746169104971170336518696729395229051891861993557151504180468576913041061381267075521770399211532257072773213898122385972,
   16019531692623168214697126725846714641758043307941185403588120411755048141733363413073965911734184345034271970335647914973641994705404580606996,
   2346704019528490128,
   223343589213510891548765298714839094138366557534379372634239390282933818378931376161185917009537720535542276699604271200032663⟩,
  ⟨2096485194173063761396753805543398112450350764086848784534926852916396843419682053919995236440150208704007088234894104613594796621047236988937009,
   312318079777011226865344326351774279826478111496535456235254058407885812959521856807484929068921425738448050492968869175865197286705411951997280,
   1835903393506161849423538541750570118270041316654082836471702914819026529157408039077440119009560349176937815702076015921648359429514938523975198,
   605593214951017271020594082508332138724211465403377921687754613499478326805868507346161965457759097374114958045281334601783966882534776162623062,
   4,
   524121298543265940349188451385849528112587691021712196133731713229099210131564743461757342436283142618435906359141978617651326603995520115354849⟩,
  ⟨193881768339475423046010364167507130962873016664920830611075557658963335231614497294442083378761771941436749894772095694361860546501333339915608368064769,
   166563825739827860546841820758962427198783396273868876412972697998414600965247238028552894184953104284730399768584891649142067195399703721751178342638742,
   123205391163423423580335367206525931075086781942862796120622640268559283069959430835102510011111188312541884113863923436404183272868154775092304855039518,
   91108075306468594775402345680094417241851989454031339067786133176130809294905060511602981733387773297908192276845703666471950884213982953385160974472851,
   92479436,
   2096485194173063761396753805543398112450350764086848784534926852916396843419682053919995236440150208704007088234894104613594796621047236988937009⟩,
  ⟨21960257660316598909915081040828702978166847707806064871145627976863608822980106567370793663865001412490813321164175307799624703968934065802688948984845063134352974727,
   0,
   21336749767569329709966114591867918613416124395649246573555094420334147335434812690336172794628782785875566482790971778297132326462872917372532318748575498153233489549,
   9505227709536050652457244822806206766821355900401451799461912841578577125275886225545727494214975528639281919115897051549928374371671180747072206132634229818879860646,
   113266233583477,
   193881768339475423046010364167507130962873016664920830611075557658963335231614497294442083378761771941436749894772095694361860546501333339915608368064769⟩,
  ⟨6674007786319798524509022024361373608203621187422464593184481235332549948218353127209399430849059715951401055512516738776679320386480376678813092976411178634688493251031201,
   0,
   2608467230080256756682860773375046114607219100578413846958089041297898242058084273651364089307343064388514599090765970518837778287880289445098010114192961402477682699538633,
   714627678007577103181460024717795711902464695433253087387282136655498734919424352718348886783277641697690868519802655982737392316296230879939596654497564825605994531535714,
   303913,
   21960257660316598909915081040828702978166847707806064871145627976863608822980106567370793663865001412490813321164175307799624703968934065802688948984845063134352974727⟩,
  ⟨857866556075408029774489981446074984217038277985852407185632443383400086898617838558970884556000921943765534496213684241586090663710201146069153086928808790540879655055705922862883,
   0,
   800987259808173416881970103596520664796238362227510104719224723842011989726022408924739319753148756484407833118839855133483858251630970214655022716243387490473463827440000515843584,
   297590459416073234700456714397419697267189919684497556108486855963706392538179314212032165099415106025222237070856580766105945479955822245941743488057249478723070756204350285367498,
   128538441,
   6674007786319798524509022024361373608203621187422464593184481235332549948218353127209399430849059715951401055512516738776679320386480376678813092976411178634688493251031201⟩,
  ⟨5147199336452448178646939888676449905302229667915114443113794660300400521391707031353825302824969698656799701404338426360942286872515309964819790182585749726813517648356294963904887,
   2960406184301874915378527864161015504986855697664197544171540719289415839829357105856641143935974792210048595839110727363376454168179029807510810707645645596708762357159727092004156,
   1749132855819984663518138246846668407823742302985169026206766858500821052611553131303250180836910737569643943331173490792597416526502305613353349194263948387554175170719189584174829,
   543964574324068489959784939574940955696079470796740454407684533089649315991889206477856461485994669679373769257433598936513713709656195078335189419104478954173159482479247982572154,
   6,
   857866556075408029774489981446074984217038277985852407185632443383400086898617838558970884556000921943765534496213684241586090663710201146069153086928808790540879655055705922862883⟩,
  ⟨5926767382514986427054276440127963890419797801823264518072705807817265622278983741446112643299313654976579709259121994523673306352119760631243055068496726344649088574462167724416388237952521,
   3398647856705771130686969581665934640836025124710949894288165887742914803417439576927614518757712948061901323934302296510312702744753577427352323777968962197272766283287270086729296473812052,
   2337000881445043651124741750958678425235490996036346124986037234414522620462963547061537571783373923883914985512334039112963079509097778041318961056787327156272886125574838829185952846694367,
   283007375573975694401410637521123074914352747959717651512661848094186525691321978289717721768016303210812237012388122414983495754410693604238369346896114355001654881751345025746827562539283,
   1151454800,
   5147199336452448178646939888676449905302229667915114443113794660300400521391707031353825302824969698656799701404338426360942286872515309964819790182585749726813517648356294963904887⟩,
  ⟨309922519966473670243522223607171487757832066652942148179057932102380453920212617807700122343407697988611653396383091213278259745229341912172911835420644755084726558551558584146969189153362616891,
   309922519966473670243522223607171487757832066652942148179057932102380453920212617807700122343407697988611653396383091213278259745229341912172911835420644755084726558551558584146969186800502776379,
   86825546180528785706133853770883004117354918544093599892929118447663267174968026623574719473804395781355498767934599667500109049809057594668240085087228114336229381536813031604701233541716716076,
   45409377791824921511618363490436919279746014836089353422208393012902023000177004868990231773774631317815423463540907997505103419715062795773732876793428624844640083042784626085213352257781122182,
   52292,
   5926767382514986427054276440127963890419797801823264518072705807817265622278983741446112643299313654976579709259121994523673306352119760631243055068496726344649088574462167724416388237952521⟩,
  ⟨121179705306891205065217189430404051713312338061300379938011651452030757482803133562810747836272410083243314467507988604849314462429062916633604087820997049325794795689182655022177017135000516008557,
   121179705306891205065217189430404051713312338061300379938011651452030757482803133562810747836272410083243314467507988604849314462429062916633604087820997049325794795689182655022177017132647656168045,
   23131713105790236835062691634163054486153052108656569809248430526356902136745997505864940329437847336063277804424159950993788756597476394923842432411004131979197054481730511294473298778579312388652,
   45790543063992223906505631410858455937323948820879937635506577925108193873528172341820600008572868301488391221398153055810131644520350583842483016071789843880526710752105559830827005324729920385792,
   391,
   309922519966473670243522223607171487757832066652942148179057932102380453920212617807700122343407697988611653396383091213278259745229341912172911835420644755084726558551558584146969189153362616891⟩,
  ⟨85863684803369193572785470785297788418605571780672793090336192505849816856480594190194572757047593933227884745995187827908473682567074752690182866209920659946566596813633409064678185176997936771178048386983,
   0,
   72172868965470122582085602255747232942529416440467366550440253481718423034357148021045425120764580450238127696521353726854706532073451988374409492756342852720213582793768971927887731206369498724340688510959,
   12262229793081298981932751468784284380182402296026805928613410292670252240221075169795884844088847141575871918713320645089283711199744219556281745044786881176054208692028576081560076781649467742410783621125,
   708564892,
   121179705306891205065217189430404051713312338061300379938011651452030757482803133562810747836272410083243314467507988604849314462429062916633604087820997049325794795689182655022177017135000516008557⟩,
  ⟨49871513019845407547863800736714544679474815451121905439571639149270676483362298831904715572818998221979347232798028577173134173987443219315031283503872510835508126060884415422829169657874392846616157287213479142650951,
   33781298578688017097692072976730157255924047046343859024199065484884478899269612894643924163927915873218456523261126500694360508900142181474898069705618647439506694714379410554640059467678194137087562926488196710778171,
   47887564671099639096065177284835280116713682362096446993677971673632995686737982735737968639283385831791854603064339289748362442281614898349119946534888695206410990694881949447305838622063955686179081969689723436860984,
   23424678474815159450329900169078210393259260671532139838387680314296579841414018605908278761056643453047725816613103604977768180728989867942953685204624896104251641109305511696315792969195235842590825213837162614075854,
   580821952075,
   85863684803369193572785470785297788418605571780672793090336192505849816856480594190194572757047593933227884745995187827908473682567074752690182866209920659946566596813633409064678185176997936771178048386983⟩,
  ⟨701437195143154414629651448752406822173264498665883623232260433039268197152048113130971819298839481445340435163065372708686609938677246549759451043031044535906644266102304283825361881545573741147997187630682648242356407205127,
   99749441928971949674796518309897383402004383982086720724543797831242657256830240765363225257217285636947591737393392189647875525586765427880143639078655897802837302928979929233418838105141542824910957679323368137460558792727,
   24107342633907089730028680992612159377384961249654884994204559841440558696876685795813957458789864125353581207260684011941401465552797066962676097965929878141847474481896519934836877795639737126011724048986403021212647937024,
   215851177034621979424324943189247210365413259585829023867466084084106981930341319998025244939231748907614579214208039609163276487639399998074998512246359484964055880782101087923751299044210337723406137633866710554583967534804,
   14064887,
   49871513019845407547863800736714544679474815451121905439571639149270676483362298831904715572818998221979347232798028577173134173987443219315031283503872510835508126060884415422829169657874392846616157287213479142650951⟩,
  ⟨40938481950608838742745636963625474838189734166282509341262273184201298945682342045160023196532605923502600126513996092579532015497753221257817420223320044894191218711771208096461159807830289222559859088672769167092393934989769169293,
   26239400092530881097606169330420838550682903595529659929270005459351775710511089701627444921344336103320697246469868608305283868313134915390362802931593667426235075375378463843478292752996948441197916538761249406464810201105516038307,
   23545164390219969197090829058437239048311136334661891259613657806893391027488206962092630567045301993465232591292025042212773301955231209092116058494637864748250837833736779684628887484206804015314182818860977248852543266626463993126,
   3352637920174741580304162719080559118785166524872696996701440794532261326884738094641898898372936916819436126787651977318761230105941993490250469302861499108448255043245981296476808835515321724582442895618665216601467306344093411453,
   58363717,
   701437195143154414629651448752406822173264498665883623232260433039268197152048113130971819298839481445340435163065372708686609938677246549759451043031044535906644266102304283825361881545573741147997187630682648242356407205127⟩,
  ⟨14467865646601784927189377827227354662082062339675766033636620598842221500944331189351749578371417475036643720301683217092804294120821366258012139625811861412811696457428230189012911185457393487259758964985229677672040653225907621186946591213,
   2352859840512,
   13058486213190657274481746465722942006779333169557728191031458707197099138153067998386036719768460211871844493709356860115842767655916580253622975257971122658933490532315865869822980921390473276428679276908248609312762732493605413894099721818,
   1886744876645641001995042705753984720584007669327038717131604539381626466461863133134629565021753315947568347746067102045739133339422786252407407680759476138411176781092694283088941751635593894939274509247672509845871465997193288023120544145,
   353405035,
   40938481950608838742745636963625474838189734166282509341262273184201298945682342045160023196532605923502600126513996092579532015497753221257817420223320044894191218711771208096461159807830289222559859088672769167092393934989769169293⟩,
  ⟨7269521460247887901686272021118504719489383855996641027486613569616826096423803938459782787164849817619542793845651496239405023803085214357952275698724671706928840668084693661501549747546918404787475066722578930976415112636359192393788882975439699143993,
   1,
   2679872182907319124707577296024742410794576717170096276385838749762571845964504580943698405233156457830939959168450345056886834436620484114074009172803843844048284229246460890128011556771655372719928085698187892324395129258328306347678613348016423241272,
   3491216654855232494863074412416517023811227354985532621829376206357756925616578554719506284582120667282702102644756094914787544556347836459266084754764546081513633055435085923185096253915188337540730398579562889281374627416804776275879996097038942731860,
   502459840160,
   14467865646601784927189377827227354662082062339675766033636620598842221500944331189351749578371417475036643720301683217092804294120821366258012139625811861412811696457428230189012911185457393487259758964985229677672040653225907621186946591213⟩,
  ⟨535104320598131712690604187907670159381767427666758844414801136850473710628053843433032242977208495196453852799137570071271770063939263070051655016793861491964255435488504272153899403523959320585256018112018206513168930769400757764949806124239245508608262874351,
   0,
   296002487747384055636323403452450552516065581344942875889671540690334684373863711852080403090936777357234070590303075740476248767511977851910940879105909020548303248689574263271207186239613781232699835887971760623855199365796595153119418504353182857419134201421,
   227032506479330970714598640461674277509029535942355450954594761159696907729699458127641768761645463602160463934143643910849825588788578539354085010279638765945617524165546713870473377393628937690480047536049689306109467735204550505191894322116075461777181619803,
   73609291,
   7269521460247887901686272021118504719489383855996641027486613569616826096423803938459782787164849817619542793845651496239405023803085214357952275698724671706928840668084693661501549747546918404787475066722578930976415112636359192393788882975439699143993⟩,
  ⟨807187209179701950247257627520519482312136566310192713757861826501423526849968497041895848467100767123509153970356652912701113173040228725196289099000386218452890517911785110997975413023775914723605696302272536834281051246748631143992906394163232602679995040764406897,
   0,
   680233470892045789804140478781818332817152875474482608582212418457447271404176038430205337998989498246831280796238577235185018515532284176824252743235017184287865877020427047870369431659991225762549778610257628821848502763683500211640182291878266155765274597664341896,
   86242671789846947732770482840205908857841199053956678820467020082462216369626569019708634014756176897824801698408260044215107521212451904186452910286690768761065630558174656219012833871193104754397111643689222491347777081383028371338140256379869370672414598815020551,
   1508467,
   535104320598131712690604187907670159381767427666758844414801136850473710628053843433032242977208495196453852799137570071271770063939263070051655016793861491964255435488504272153899403523959320585256018112018206513168930769400757764949806124239245508608262874351⟩,
  ⟨10311975936025784487573695000230308937083353050370901550298380635480236936512547733491535534407699705694259622678299989363041687985329280103172723582371811471645139278806075973992088593204615472886829553507418232210279184562208264757132722155598716968937981241714833288992146301,
   8941870372734396288749283692740616471522905793547122621390507340112295209163067340162434915615112885833853313663330933963918218339314897775105317064985944576013795498720879026889539723267365698693507372959081934635223207548968516427096889814358189472651508432597891817448106005,
   2023280130994198427793416381597022422601679744189294725470107467807857529606709388346646568441712913069129104061774682981402604894834544686262707795014122626078046597288273473570176795889361697456900903345339804405572113503064954789024305713191664720149535022429800763003466061,
   3893762226159218204665968165365941943005854968362726622930083801159503530005735749706980025231038249649852520916901145336307390293662203325664833804764024537348025881531739580635303909238779775608331334780779192750698153299714700857753417248135778416884421553496253128821591658,
   12775197400,
   807187209179701950247257627520519482312136566310192713757861826501423526849968497041895848467100767123509153970356652912701113173040228725196289099000386218452890517911785110997975413023775914723605696302272536834281051246748631143992906394163232602679995040764406897⟩,
  ⟨639643392981415065454633335239603349100547439300386993609969023361124762690560094579315304522865114168635283380648329426649717304885997341124060198167707343997988992887252748540750564651713525993766766593696804175571855296963696921960127594735103570812531165796657925560648310850211219047,
   639643392981415065454633335239603349100547439300386993609969023361124762690560094579315304522865114168635283380648329426649717304885997341124060198167707343997988992887252748540750564651713525993766766593696804175571855296963696921960127594735103570812531165796657925560648310846820124263,
   143291396182431643738380114041856429241437166274282709968008073541702921364207805034092521817405176879393633986152718474719715652366478698344468041224632920170968204562703041960310820879572778828952623425148710850148576177315925498286087868896637230749471485726514736822417021764107306552,
   238227473906038646210601556732158756995673849169313573128578868757730361453601090127548957916334172671284002262710606401908964461491353856142997405001924851758875237110182726182363307327477941431961812947825519006179949713293537360507868707757598885263040165288061078444521874127935382562,
   62029178205,
   10311975936025784487573695000230308937083353050370901550298380635480236936512547733491535534407699705694259622678299989363041687985329280103172723582371811471645139278806075973992088593204615472886829553507418232210279184562208264757132722155598716968937981241714833288992146301⟩,
  ⟨41145490454246214614878209348255431204739960500329163923633969716919025674786043449637919684002633311389071757735352205398288347597103357472021066489953312114478075141660621302323033277433251015325096178151009207742310450393343274776858773234780300822278508938739471273648223555958204051447708933,
   22699815925458548055760537680939555890402488807550358835365533464648976839795951897750646121076763843162923782224402713908212417270472864404095386614504646419405100180300047038069801305057922622024499233964460165862554206831802328055981106174527486601509131224416525141325105649835533108710733712,
   15622861509265433588614587536230411165516088503290192664914814240763269599776886526117165754898152734932619554547716052515034730139504911385287331775350270266860410985664697275317600595410383569941191855054301768679546687398225702998770725531305894624846679686580508358086561729186975375546675687,
   10343118267981420080281828461690633059657164646175742318564470976764239453498900422204251428768741413388529793835975946093838583840405103401623731067691451271561115759648723659361852147045728099691091771195965399225023536713034274437901942026624700309199815264558855898935874469758375546802397889,
   64325671,
   639643392981415065454633335239603349100547439300386993609969023361124762690560094579315304522865114168635283380648329426649717304885997341124060198167707343997988992887252748540750564651713525993766766593696804175571855296963696921960127594735103570812531165796657925560648310850211219047⟩,
  ⟨2016129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258061074595866149030474046320395787119064329218516914117460109524297247399482473109763149211452702794411044368652594057203401861649221501906204256249237,
   802449077409267217362579265251992076959452669474530489203879170785123606196440353709377754875442790842196683424917390405643542936776423885730936359802229391093553939453134439223646086010640001313022224083194519327563240499359831689073634332361001620995246807727446167792021837547410387063844914134,
   216678164838426372666428626792156830893287226043375939188850127924839718882151772978117330873906179432440163463525212028947504976523806349519194649779271087329856968054322151019634081472789896300003919034210246054313309823883013100309759777862701296936741822141406613112573601408899538846340365070,
   530042481121664987506664192493372278939418308251746439107196021131826597563987319253827853078978068106906928128351380388145222793686508132045607766045933053367362261272951536231522928425450758501082079544442180429785330622980195058172483248521543992730016425652574901659776110242461347138941411554,
   49,
   41145490454246214614878209348255431204739960500329163923633969716919025674786043449637919684002633311389071757735352205398288347597103357472021066489953312114478075141660621302323033277433251015325096178151009207742310450393343274776858773234780300822278508938739471273648223555958204051447708933⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999653,
   202715407075951338622499783520206679413716135444982966101271462136783127599093289737139141422291778345840878836973879559063377765759134321335776085365567404135113218221624915001236835820672229857300215058891220803090542613640917910994138723915185760685623502331840654700114028729239012978022327922322,
   69680955793655708102801118117098502911033474176882400922616350088299574481833193506594930284412491063170500437200544993472281698591084716521929240678594775405794102427688834920189603699535467096968610915566515740881370703526121860964963323971325708877461426260810785350313370554699219436631042885176,
   204622897918447359578533387975265266210388839214367951647392539580339441009251106466817789335230147893433338632291685842025317567802674262897472133240032975037259204356055899182417785581554102214025266922518006346078007731563301702775680356991313763511882641224430589683753365213586216189096143137933,
   496,
   2016129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258064516129032258061074595866149030474046320395787119064329218516914117460109524297247399482473109763149211452702794411044368652594057203401861649221501906204256249237⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 3759`, smallest step first. -/
def chain3759 : List Step := [
  ⟨1535115446710152467569,
   0,
   830680482209715794468,
   753673229655834745223,
   30395043,
   50505454022509⟩,
  ⟨986724448122314548681703698147159,
   0,
   662972042671829724956434394040296,
   118660857914684976186955005183524,
   642768887667,
   1535115446710152467569⟩,
  ⟨43355685526046378962691150055367531033,
   0,
   1400608490663203713070308279382034240,
   13785127532948218360404944992729616039,
   43939,
   986724448122314548681703698147159⟩,
  ⟨8486962153094630774703577430850086857761391,
   8486962153094630774703577430850086806093516,
   5206735451043032928905065748383973031850853,
   2155388554083761257367670255368409379045897,
   195752,
   43355685526046378962691150055367531033⟩,
  ⟨510080454349426374984355580899548432226789918006267,
   0,
   196246029810484914873656477723854234169546718622271,
   92868691005634610633495240272819470549861798721600,
   60101653,
   8486962153094630774703577430850086857761391⟩,
  ⟨5100810154379261593533680636777992116389516947868584610623,
   0,
   3691569706114576380457893684812802887167610451225182983139,
   410733394874975777233575830099072082478649372597867806504,
   10000011,
   510080454349426374984355580899548432226789918006267⟩,
  ⟨577886084820089683716211280382507896811803625894215523205343893,
   0,
   230117928913108929601401779617693865289187855806118932968777216,
   122397012860742037945937562925695058608038746182879580520107431,
   113293,
   5100810154379261593533680636777992116389516947868584610623⟩,
  ⟨2311544339280358734864845121529936133709335505867907846858709089,
   0,
   1680835330318496413088360726889886854014261654004314135116569140,
   967747798879146745241386576925507915799353032963395379580988612,
   4,
   577886084820089683716211280382507896811803625894215523205343893⟩,
  ⟨697742728542658848435353400448132613574859529520421951584591238259339137,
   0,
   639206823334033873320949896648449087068809249695736442470369285253016112,
   63534239193773528190928609975097752739546795683686297117964710060889092,
   301851328,
   2311544339280358734864845121529936133709335505867907846858709089⟩,
  ⟨349646170591011434107945193101533734303807865772009788160169730871081770503049281,
   349646170591011434107945193101533734303807865772009788160169730871079417643208769,
   330686740050156672738883198824869048424833554004483642221263775501834488433803265,
   126666931677383643111950249405809679519454366548486643388273954369163131119405630,
   501110447,
   697742728542658848435353400448132613574859529520421951584591238259339137⟩,
  ⟨67885875324159451083793214707986708000926312456452205910721493044026358107164724937604971,
   67885875324159451083793214707986708000926312456452205703943813935698329406970705724292971,
   14975901688842287769734530938190949610326933033250744246017028927755417260943629029309327,
   21300255164581164951064419258069214507143943198313187289377178756346224646356418063409263,
   194155924,
   349646170591011434107945193101533734303807865772009788160169730871081770503049281⟩,
  ⟨4843083093531160418350830230198066172276528559941077946678002052213434246155255976318694702206689,
   0,
   3629659890578665427027990408310433699207103364300706108186350643966721834817419466229305272284011,
   2021598397311120420108409635570018892228099365060605430086339595098952695991135467201570678284625,
   71341543,
   67885875324159451083793214707986708000926312456452205910721493044026358107164724937604971⟩,
  ⟨9887793422412210107238442224539738235437273556889628617510054775712116755991235092311970540681092225889,
   9403528319394689596787764016913946597198289166386632455809989064715569977628928824588124238754451800703,
   4699160410592138281147857709991203667702810798043459298637911509428440330783653627914877107290712426304,
   2843775699188891981496095525427202341732829460106368495826709360968139849820139633357370894123340566392,
   2041632,
   4843083093531160418350830230198066172276528559941077946678002052213434246155255976318694702206689⟩,
  ⟨3637194074861296698626924068462548030499839468204983803178972468165428407648537467936948947718614987959795227831069,
   206777679108328028700194019213312000,
   3563697124083593547789496690220473438729061842070749040029569465125381136069670594181770412151713090098889323638292,
   1768196885788133427077188583473704485079774606735170923788056705068897292499922530983710213313420763941311289768832,
   367846891564,
   9887793422412210107238442224539738235437273556889628617510054775712116755991235092311970540681092225889⟩,
  ⟨125577855813573327763214599209532567311517998885132446200242240247665870773204117817727280083426241088196108325621817350916773,
   1,
   120568030352777621465644642315161040127115560643126937201198968551561306869828518494565010468357150508365342655810560936969784,
   44925767849255380039586277617285699083694477957208035997127112090812322865201864194965658412648608265819662151900645485465179,
   34526025620,
   3637194074861296698626924068462548030499839468204983803178972468165428407648537467936948947718614987959795227831069⟩,
  ⟨42528387341296128678295838726186998723180977990161838624220424277682776641414956081911450667577513600149715200133685689340357684017897908278857,
   32440961319812248634620729426116730291604057620340008565553255855339559389297808292381973465068191355642763482747812452891729001262822876561305,
   5909242187534105359368111936248682861245634509862348208577512239922871646843098643813067701265453061917221646585084460802155778168299966759439,
   12849286533048844261376508533825427390418255633965591465882789265453303928559688299064022906658143726497270967306064852284008822637089125153035,
   338661518511923540,
   125577855813573327763214599209532567311517998885132446200242240247665870773204117817727280083426241088196108325621817350916773⟩,
  ⟨2000833728205833894925068912943507093158874787034987462375484013363014891109596822346994171707664791697290501468211793099045667484438883068238541464898957,
   2000833728205833894925068912943507093158874787034987462375484013363014891109596822346994171707664791697290501468211793099045667484438883068238541464898956,
   435106314064168396731374885554046367236277595842974450151024112622143401666097973094231704260617273200888129556232422331504592108784176102197005529853226,
   256649330633767279001237874758232621574037605934245829935345453759462601442991413140661971768805868272413849806191368831876770479778629178846589520757812,
   47047016200,
   42528387341296128678295838726186998723180977990161838624220424277682776641414956081911450667577513600149715200133685689340357684017897908278857⟩,
  ⟨200083372820583389492506891294350709315887478703498746237548401336301489110958815685575491856188634937185274188648866868014073798513915998301512345923556313,
   110431687261989177936346560459193369617282784493263694651326317119440128649747126555068425265997623512540976559906250471391992611755280329956979069568159944,
   110781615329488795491886215503346171983699360385704821615273754518572569716747272055431665269142631768679350890670125193120016724990904881977787294310508185,
   9768593436003344674883905264192775597417194124255004470956333650993932820167959959905296123072050784504769424534818876603649184118819825595324395475525517,
   100,
   2000833728205833894925068912943507093158874787034987462375484013363014891109596822346994171707664791697290501468211793099045667484438883068238541464898957⟩,
  ⟨7925302397423308057798197964169231596002303031445585338469292176930901983685078863759763682849105769421079945489389276899803015152435695044587139040069795872417,
   2150844268803367431772825846280046432799217890351247683250397955244578708814680166508320405779609761227653004938341192550664285486016364474208143596912680068702,
   1458299617768760974675484383226136633512357827405541276375246962612152184683562822791943561383141594463031662178497917951013205742717680160354364075082358128055,
   3025226304474784277269674488041640138543191548875869548690173563417462693253113663687158456328349977197987124844594526420197050359135585153719503380120002183186,
   39610,
   200083372820583389492506891294350709315887478703498746237548401336301489110958815685575491856188634937185274188648866868014073798513915998301512345923556313⟩,
  ⟨1497882153113005222923859415227984771644435272943215628970696221439940474916479907314233220882302894987961356280930349119240429713024405655871794519801594112862237,
   0,
   1222874782854988420612053632290578034621910182900593810221836166576329838086876773789080224304403787998667171261280844973981845857765498913070020780449844928800208,
   133296466862947277310875323667508015032576141380650191963191685334084570121069356438365038258333670491662475479108948167227590614284945184495717686205717988521376,
   189,
   7925302397423308057798197964169231596002303031445585338469292176930901983685078863759763682849105769421079945489389276899803015152435695044587139040069795872417⟩,
  ⟨152783979617526532738233660353254446707732397840207994155011014586873928441480950533628067578425928103832805974164002471957613790461773082678421247090583055412021533,
   38477314180716055804546837221944445621312251989173085068780736369036413337250059826209321454024911586421932805038040504558335761484555880694461542608837576794273988,
   127975379318332871023231882028708990796666448526769970642315664773439935094593648336080342922397931937163085376873767042921577196503564330386615543774806957254106861,
   7575481304323218775977570512205919705157820157805765537197302012815124648287004430648264593319052334656534213255083780911073109082663488455279549775474771061530594,
   102,
   1497882153113005222923859415227984771644435272943215628970696221439940474916479907314233220882302894987961356280930349119240429713024405655871794519801594112862237⟩,
  ⟨5262985038984228121862997430164097527518447394585545862704314227018415780901164285131603562921569678427131729625057123224620046911989044151545645072904722757629340333524037,
   0,
   2608467230080256756682860773375046114607219100578413846958089041297898242058084273651364089307343064388514599090765970518837778287880289445098010114192961402477682699538633,
   1389599833167532732361475271309404199378462615900015298505884814393259331544041592835494790355988904020726804869172568572407931013093492206750155068172403954682408181435034,
   34447231,
   152783979617526532738233660353254446707732397840207994155011014586873928441480950533628067578425928103832805974164002471957613790461773082678421247090583055412021533⟩,
  ⟨87726197696934581054976419239626013739879428357834035851133429300912138904345579415823262336192636988659615620149387482652555369972703162039564818648486871086777707631105432959241,
   87726197696934581054976419239626013739879428357834035851133429300912138904345579415823262336192636988659615620149387482652555369972703162039564818648486871086777707631102041864457,
   34007885217477552900655572648412554869751864167890768406179222001945552212614210011076054036559087471130974110541100779715648226155201898245663938882752181301541978939012751280095,
   13645165325223780056471350441031936709507549852363845150068981697944809264461604311957845538658842494439945832091779206560188916417974092562935394182967093964185613693885214358350,
   16668525,
   5262985038984228121862997430164097527518447394585545862704314227018415780901164285131603562921569678427131729625057123224620046911989044151545645072904722757629340333524037⟩,
  ⟨7015727208416949250709629175850611196819377524061061349122693741481846484597229022621633758796648005699083176068359343824682991790676741498278474916367353923148783533222074677344974001,
   5186115838374755599311110078428712721917964880441413006124189593757441620304565305068557851348316099781827694626796691357638048804381524781340676480938850633861538277210571149312187151,
   6370322192418374633163053474511055561142757317196859319912239004583753443294746447355072935608959554384292453951981456638138701007836940095448635527392841636071907935125080374464129584,
   2766880815306297584230541727736764050344964943524250043696285615697915794931286089977021964295686826987735725130953215772499703463373913987940135043302334735858250682664287923627920051,
   79973,
   87726197696934581054976419239626013739879428357834035851133429300912138904345579415823262336192636988659615620149387482652555369972703162039564818648486871086777707631105432959241⟩,
  ⟨136548754369040269666584680122065946467937994123896115448453381246184167845486233413334196553026411231366731225265353128578335953179177809617984027889458865636173671031331404068813944769561699,
   46656962453745378588658097397258433668061133958030373894074540126845025404699067518129077016277468674078614846788690967626399969268755631162860348775117895902265848795104279027706493145994074,
   121933060985838138586136796853022822215589660987732107037749997426378234598895607997083283708205599267644283701812882721125229584386808512915408418141831498841567929573401751040649729040027614,
   38945068384436858941957649759615549978608792419588821338311666583302890814798887317404320340449421567407784914155143829749549749471935784642561377735202378089589616932471590925668504456382860,
   19463236,
   7015727208416949250709629175850611196819377524061061349122693741481846484597229022621633758796648005699083176068359343824682991790676741498278474916367353923148783533222074677344974001⟩,
  ⟨2048231315535604044998770201830989197019069911858441731726800718692762517682293501200012948295397170743261193202365817319463158743588708832389969323388708301066967659390911675655254495496300063,
   2048231315535604044998770201830989197019069911858441731726800718692762517682293501200012948295397170743261193202365817319463158743588708832389969323388708301066967659390911675655254492105205279,
   809260933775681964173016492169476538835694012846700415203663952072025755352729967669667072864894502230135817167809151774864340766548486792920902404511710959983937981769753459656365695131414861,
   779120132890681644105334242398402362833325638927211272523109217953579504305827528186040054151527381175832380605751031686742495913672552740707869304451722056174420243128154165581674268119394481,
   15,
   136548754369040269666584680122065946467937994123896115448453381246184167845486233413334196553026411231366731225265353128578335953179177809617984027889458865636173671031331404068813944769561699⟩,
  ⟨6144693946606812134996310605492967591057209735575325195180402156078287553046880503600038844886187567240874780587637030106792982276864334668340837836582756994006813674247026523903368392450316099,
   6144693946606812134996310605492967591057209735575325195180402156078287553046880503600038844886187567240874780587637030106792982276864334668340837836582756994006813674247026523903368389059221315,
   5222315261466837718471810737049287739873079064664334563287490779672908980437379880712335129011494980296320897357897494281683375621787045509807313431489915207229337080170171883290725173603760307,
   1765015108894302505893876380627856786273981522276269635099713275769936967081374220566772665819649285893193293516275581404865662374572631923056562473623677838762111937147675667760820164322722178,
   3,
   2048231315535604044998770201830989197019069911858441731726800718692762517682293501200012948295397170743261193202365817319463158743588708832389969323388708301066967659390911675655254495496300063⟩,
  ⟨2372007274491806853925942437473418459239465602005073707882870394167937952882546244294514725516930115976167724341301708533591362424689306486979197177257114564848290783525318113035457272252969913012596260119,
   2052226035050007708031359199015125128846040395092245394815598912440405938426808008453844975508602506330373994713261372880992056883887967599554080244269721810232848434553663798959149832737960200418912711014,
   10658512870457652379182258327277307315916490073987986020768960625880323133061732713460145383040822769902585184166019125291711787272350950438042565492748637133021106863409812081662902533318834041461984213,
   547884615665746066859472245748362708510804923818166431656627963155437826982363763946266973137676276838367934360680379701645282406519603139110229915830270612545690011816209876305002696997727720860049769593,
   386025291919,
   6144693946606812134996310605492967591057209735575325195180402156078287553046880503600038844886187567240874780587637030106792982276864334668340837836582756994006813674247026523903368392450316099⟩,
  ⟨118142566320613423973489414983238553199340063239066706168522125722322485619220980789576894933821738286425317709030578091939941318214065332852683872545603798555705326431801670678501279276541481257547382328599637,
   70434392793570963985945126758406696919169828428045656081773980310366789479782033739494928447254949592490627831498163898727563489034009126197271995271701805120301989403863546991198114119055975729598840937421605,
   111786771631704753078285636282321242905796317614354741960453832558336711926238009717076834509741130326104581636610453140573596114868145349462499270561376817273558762736223221367964486925138449312582381778355578,
   47138920283870076531366206611942949988640732108611305273890171204162949704399686753810940388770364895571117206300807378291360645687092115691046353179361411867098204335079310558706514567197550007375040555438757,
   49807,
   2372007274491806853925942437473418459239465602005073707882870394167937952882546244294514725516930115976167724341301708533591362424689306486979197177257114564848290783525318113035457272252969913012596260119⟩,
  ⟨1053004693615627447875711155745605224665717983649801552080037706563060314324116601777498864545153153346908845409963297968077373799324384485251591539881706541296390099490969913377429444126242471493953965133224301639,
   0,
   164484448330788747209809458177331122335768557715245541120086829360462694742173913428077798984335977490806040629298247486590451454376722150800480733462096060285841809947682996315696014252113989401320849711117089360,
   504546497919209011915353148296832988849363483511882425636293201563635975379506742285713903008629288056853685822481286537604508944409835331417823624425782032690619221819823409238242341569704847001619441838013463739,
   8913,
   118142566320613423973489414983238553199340063239066706168522125722322485619220980789576894933821738286425317709030578091939941318214065332852683872545603798555705326431801670678501279276541481257547382328599637⟩,
  ⟨6261959477329663879429867712652556403227354837295896878757086605937148957108493837571440846315245184944542554192681311767737187412979172058165769530653594591711640539428733538587762239920515479406297880338064399882049938831747,
   0,
   6049541151667863009257697260842479069357719263522003233034418063364179228728369725844344029214301834562056023828540323810685572140393447271167213003217875971084208656821290154944336075412187171118765971229725079384246581261760,
   1480363530822098553839004337590738331620722230577413859120716530950893404225997990453389263440960804548145058335122512107664336876733991812548817639799249700416334612620745125982093705566723007723944442304454812131259074795313,
   5946753623508,
   1053004693615627447875711155745605224665717983649801552080037706563060314324116601777498864545153153346908845409963297968077373799324384485251591539881706541296390099490969913377429444126242471493953965133224301639⟩,
  ⟨269264257525175546815484311644059925338776258003723565786554724055297405155665235015571956391555542952615329830284522039323411177994731966294714952070376677043365245311535640162341606040266037542236216599196157850612458490777777,
   82236791384280315018028108212824713636567427792653899063444687079823291768463454565024026803536094531007476984480746900950354249427524310230012492583339734179252341916148228162676134390709894684364805943760574409635895300915052,
   178212393785233619248192601665378830757729850831031040983144248530544779643445505438288173619628403347050253707247759753270589429164814186534705801896928622737018797968120361220647271275387407847676993381207045662522976313870895,
   24520654197114612173994501423387062284259707630227097105962194724640998276842315281501565202236710195952576219995900952395344264008744129655988523343675619067883257499448970875380128932968306318750428420712148623447479185064670,
   43,
   6261959477329663879429867712652556403227354837295896878757086605937148957108493837571440846315245184944542554192681311767737187412979172058165769530653594591711640539428733538587762239920515479406297880338064399882049938831747⟩,
  ⟨414354879314298663637086693614656819568247795642707975698547658119977914247149045916597764945537723272745526771364863349496329710255036992563576796469948890770436723256374196743030745820901228726891429978423194434632811903131800303569,
   0,
   206735065573191395758619669176298627233817221813465235078987618057295183220017254432426483151378015369805006812564524757633380107888808506153427088123174497394336810374401225326993641729002029153544843604342080763737443156700524876174,
   80382905993256736235728696043758818873850154208279399128285218881107155044411716764616608079988208547195361210798711770418181866107776190821368544354002990263358564804190845416133179067035047224344173914578716938022149003906254143529,
   1538841,
   269264257525175546815484311644059925338776258003723565786554724055297405155665235015571956391555542952615329830284522039323411177994731966294714952070376677043365245311535640162341606040266037542236216599196157850612458490777777⟩,
  ⟨7605531874979952429703708163353485223366258205766199448072023296320536533444473407088478300916078593047143782369507545109075737262395460217560231794810103080751894942701491871286059443697369736838828830138718206161037078346016057102075037847,
   0,
   5000356053524917244786141841183159679253517993425689802919387002424093439364707053433131050011604025052493386288550575335350941924165142590696212662473529407822168857488296667624643423988299618314458736233866509807111434270520589189619601266,
   282565622525994361309282712409361466390400759504579207604341542305208531699531990956657307290211376465423641411598523319426240859734194368760102031167484888359665633158615856994598232082635772091608788454893157128034508747305005982785824383,
   18355116,
   414354879314298663637086693614656819568247795642707975698547658119977914247149045916597764945537723272745526771364863349496329710255036992563576796469948890770436723256374196743030745820901228726891429978423194434632811903131800303569⟩,
  ⟨24352652589430153366500461046460681155056828927252339551927921024164505594354006443172061553328433881077299712566904568544855880206303955560893049151243750434288628558980625463265429227287636069003767855981168405544221836088895580959616232293540254461,
   16147503310970745611860114674302378232859201099984405752098766949432894546228675737296021688526335791049340512324219123375807780806481880139762533205092214832002104642751010413312801967748955233035989624869191772391786595213601635457332843615019721251,
   3118056125018483522021661701172928106408413784138627999990624236041989444217875752830890922983937606135930244070157981983188910439838536435980299223231957371027772580501891633062585488712235586085850366508547520276472192467924363016990757138857539374,
   986410290358001572237771280156909360387428517998238870333136626585428626367404361396576905685591160522029089722167815018142480924317223770533153890057784539490120497218903381231006788507873355934601053706002430904834825163401184301381664237547106030,
   3201965752,
   7605531874979952429703708163353485223366258205766199448072023296320536533444473407088478300916078593047143782369507545109075737262395460217560231794810103080751894942701491871286059443697369736838828830138718206161037078346016057102075037847⟩,
  ⟨4286066855739706992504081144177079883290001891196411761139314100252952984606305133998282833385804363069604749411775204063894638647875066354946774312313233605589865817662173854540239193023085343513374726375090056657928434657763382620719532660847016492731,
   4286066855739706992504081144177079883290001891196411761139314100252952984606305133998282833385804363069604749411775204063894638647875066354946774312313233605589865817662173854540239193023085343513374726375090056657928434657763382620719532660846964824856,
   3950248768406778630005583721098567382504919124702274911383308596431680244975926696549345885567360580632761596663267735080435430983654706171296135187082068547402403865626731287106856591789370607545811782991602469746985216242561601589089068601836110094232,
   538663503243516528959196753234124953249687013660818747191797344118502961838857353700672896923304227499530925215172238205977423290261576771799936934573528805351058478049967592910863361991316783134728805946841821985052084787414517438875783493964673651379,
   176,
   24352652589430153366500461046460681155056828927252339551927921024164505594354006443172061553328433881077299712566904568544855880206303955560893049151243750434288628558980625463265429227287636069003767855981168405544221836088895580959616232293540254461⟩,
  ⟨60004935980355897895057136018479118366060026476749764655950397403541341784488271875975959667401261082974466491764852856894524925583787056691190646509357141973998458599306305270227431290395058828422756254670422510192376327995318637947053605874427023135611,
   44573962307099032868478086101558862125555454764741886714408801714630532334559505797157339578160447135746984248697364124605726150030140191494872349405051019506853991507339278181104687919819028939483643029166262976961981559868476015317588341398477722170903,
   1945605079634581838210285285706716392625327705645160137498424072965078446055171776149361234638546238423568478477142234524800582966782136940873980112999096846740349257665554790520950728402951776827909445925356724051923275726521118852345389575595712820058,
   1574246548532239595014344897409406589054591948142611373079695238036419077224610505685948986648094579161451094108399789974466541374290058903447707988789495061017536530451029692466791023495003626307394905748701875024449465398271095974591275429124325421470,
   14,
   4286066855739706992504081144177079883290001891196411761139314100252952984606305133998282833385804363069604749411775204063894638647875066354946774312313233605589865817662173854540239193023085343513374726375090056657928434657763382620719532660847016492731⟩,
  ⟨18781544961851396041152883573783964048576788287222676337312474387308439978544829097180475375896594718971008011922398944207986301446821286177546283266661168490285467733019420786017450929468654834479820509848771650556740679711259491374643421216467130194235069,
   206777679108328028700194019213312000,
   16159614171642827993421912301250013757414489533972922097209776148865339862688634809449773724785493421214341330499248513824568894933820859676919542445650326465752643006985627945569445717012264961947792801066650804494879025394660940320350826615957689675292568,
   8133593340285865907793834861189922523787953235124177432564094713706439220108735293932864182810384127232713817533579699344960579915725357564281601985102798602728303945502197987347175235592592425869134468339887479147759101496969446426092656554547903275694196,
   313,
   60004935980355897895057136018479118366060026476749764655950397403541341784488271875975959667401261082974466491764852856894524925583787056691190646509357141973998458599306305270227431290395058828422756254670422510192376327995318637947053605874427023135611⟩,
  ⟨27949634246057904516367202311355119749948849898823956454753320636881276814462312101252173650459091528294780121639218022552309118847596527599786164986389775773778667614794068098005480561231445305497663310855434171910461743868254505041640836626845457974996903983990177451,
   4646769231872065531070061022490427777757006916768463457894150899018703293443370141125426933242768128565270827437241688934184890420331105757531450279946159111001053840213947412679393234007373769627849455601912790166466589627183612397499316833083389163712590383673293483,
   17767671118380560697789376566756348544485576213316668862066820976904615190323102821311159697708206189251171656537643846946720558915414942793322587585289309221480021219677691643719093588533435084788390102541475784274696518826631138556014428481179560088853908634227974040,
   13132836631692285275171820873337225684713307362140146903757751672106415000062425743200925923146224263948903431250498662982856213192959875629605729956516478617424808991057898454518037112438108905369116767237435553383899893443475870807287998002788636025225553408948680826,
   1488143510176,
   18781544961851396041152883573783964048576788287222676337312474387308439978544829097180475375896594718971008011922398944207986301446821286177546283266661168490285467733019420786017450929468654834479820509848771650556740679711259491374643421216467130194235069⟩,
  ⟨6496892480496159904829556177274497585875610158981628677907409382043052795521764447936067765049215825752121639275036229342284254676123812844890249558816107072878696509725247012909315232139091760087383774350331985476977811180019460703020023555194737740434308347739897850735679,
   458295202018422462194250345632754194768833740579244971528003079698783709057680790306539497004766034246617038413769681610809187449904420677004511393251973848336844587436667271858900892141867615318876742285694259406560724509083954407249560003391563178322293626687554713240423,
   5085434986840561624319211259031892251585782053149145182105993295539664787279842407935748908082089768874642827790355383293075089734116229284474459682861978436157390589858066850923276438117183918023911025209115680862946792233895082499119743539994741258773781181033082757367258,
   2375260924614358805460964930962862125210612633632989315548354931905080886119025425140017146920240912499532536153364348335122338843094837401546724203053249086980358683865302459049382897586892417246380305279846863122535807917208293333252258061683218112871441664113321293216043,
   232450,
   27949634246057904516367202311355119749948849898823956454753320636881276814462312101252173650459091528294780121639218022552309118847596527599786164986389775773778667614794068098005480561231445305497663310855434171910461743868254505041640836626845457974996903983990177451⟩,
  ⟨25987569921984639619318224709097990343502440635926514711629637528172211182087057791744271060196863303008486557100144917369137018704495251585490374687033762312012851512252383328835020146899392459006801629038628125116961155048495761341187762852893926668086402157837076216780309,
   22199587679168169910419324915778195044858914075357509327012149041837554168316716824212426416568196183171771519713858382191853772395607647955418486164639215177425681630047364988391313764352685847904488951450977389558795688009091162372003889590186626222277181131709416876195579,
   938432142852001484841735624995598212456784684044325352621364843318334177459223677143347238474498305655368627334098361319941236697994472070358938496248449278094391929857701742598471043030436050788013291135688578303332719756495963262077540386359886072398406284173114056457725,
   9825744808492146126399681762455817319123187798563184960413687075457764203854964889379667902391260433410473957140655631217580608031426165114486741040193220416594585079056528357890976908413416577543652211032783126534558080354935022506843190780349321358070058124066774867366279,
   4,
   6496892480496159904829556177274497585875610158981628677907409382043052795521764447936067765049215825752121639275036229342284254676123812844890249558816107072878696509725247012909315232139091760087383774350331985476977811180019460703020023555194737740434308347739897850735679⟩,
  ⟨41174230548302960517380927268083325590148710650026881395193532224851206175556957199928045034632856660040351164267519272065112165312942702804933732347804733452943933216736049911572931406667977257192422253371041039003155412256208388971527608579912121806910368692758657497588052539539494269577,
   25174932918180404605233461036365375354217047299734379701919808921910348940325864503220498488789168951255065339180962772061462499119940320141103973671062791903307360546744510428980727112724860957164754314192621061829874018029530706336401937454401421417602254324051285946736615972463149274158,
   33297268189853909097515080880279483217439522535366485459267952522431127900189391430994711459157961999430683544547519552174557005542991396938211958941101868561644962674843804923213902466373243427896631050243998961812934297138772620395637046748386391135645712075154558634879036567361319346387,
   7872723935496604278336976810381582135422560857474967466386085545304533247547866843284534178635055462690287202499110197311287835636848482313588426999791861661992564249612655618289770424394307095374973620089064957996247597569682258623476922830036042925867417690212472782618885961366431080977,
   1584381712946192,
   25987569921984639619318224709097990343502440635926514711629637528172211182087057791744271060196863303008486557100144917369137018704495251585490374687033762312012851512252383328835020146899392459006801629038628125116961155048495761341187762852893926668086402157837076216780309⟩,
  ⟨333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333308659894447417027957727951582390010174451859506110203554226888157112101323820045492216230864019522194738898194020597163019084246540128950537931781503,
   311374563881483022315890646516060409766369769723335754650891499767979293962866909915422740359477788343834867544773249468460412144540737462348267249783462402543200163786226957566115085872670004500966806338207451808285494803519695268869813035689521169493607519165975771112246724053235257014010724722873,
   305596682217894828650242119628756250937553191547911232941099977827233837402461212396841695510200354481318824260296374612092251837410756741997268559176457381366936739764330450245361066835121333626998772699555927080251463199782187019536320320914602458284440346611582886382127338768535770523056609585223,
   52233204974901831280283415902873162562698034926849123338621562660936687328729109465154799333878943744932423929927973574330916069278988277357052933154134984339129958449077983497723085277139404820581221904936032149979195513715928752566757703086732964929390371530966253083749515730199457858035993698790,
   8095678508,
   41174230548302960517380927268083325590148710650026881395193532224851206175556957199928045034632856660040351164267519272065112165312942702804933732347804733452943933216736049911572931406667977257192422253371041039003155412256208388971527608579912121806910368692758657497588052539539494269577⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996241,
   550425246278398212145765855491929668234398765119796558814157316512404316851887065468695449110414896904582949224149821164862880933743126567921844486268549860349407752694119578915727434694967334587004002850359706570212959616523386498681689873953711708053553621204780155418292670648442775827118635441500,
   991161548704190257734035241675422867571933347962173268284702225969039524548737110211451511230065900649327416688012466691199687237556925309264847662240062746018687099143040291404499563705146628966739750040992059991065079693541965708915583770925466678745770060561122628010182453427264758402787695951807,
   101930550522002465643823626728013449796906051778893877421781550264145942276189833576119354059384465290722434886875744158648994274993753868591209453986249848656405993615336848630392705968018869325245173042683727842184159006845592648254037541436910953362451640277322246399401123799451614273294046319820,
   3,
   333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333308659894447417027957727951582390010174451859506110203554226888157112101323820045492216230864019522194738898194020597163019084246540128950537931781503⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 4191`, smallest step first. -/
def chain4191 : List Step := [
  ⟨70331051617070598199,
   0,
   33437826697918906013,
   27399931881434244828,
   36191772,
   1943288425069⟩,
  ⟨131744046626001793723810720519,
   0,
   34784266184660278519046008340,
   26454156618859704655619562844,
   1873198873,
   70331051617070598199⟩,
  ⟨2634880932520037633735744119027,
   2634880932520037631382884278515,
   2367815695867117693899149189363,
   590961654655703635491204302942,
   20,
   131744046626001793723810720519⟩,
  ⟨2295409361187440725603301167819226843373410759047,
   1752310244528630625328397867209415724968637318462,
   1314184199994782154532996324215215044347228287309,
   384343943683714857417144511751591297054091242053,
   871162462355397037,
   2634880932520037633735744119027⟩,
  ⟨875393381847970707201154156403193394303214749044957889,
   0,
   817375608170393973455739546862409148033789438591757896,
   2539639060953191392167933280684191577183331051741652,
   381367,
   2295409361187440725603301167819226843373410759047⟩,
  ⟨1750786763695941414402308311210311432431016635936676013,
   564688321884905132725853756146576541885418224624397833,
   1431256765416457449762505353080806603561492526530343781,
   410302022318113090069529765199394091251286045323095143,
   2,
   875393381847970707201154156403193394303214749044957889⟩,
  ⟨3056516528913319737497892240478170915768979854830107421889547,
   0,
   704831506213111899350223130073372827186053703514081245307123,
   1027828645049095186811796270054120882595683869559051898847846,
   1745796,
   1750786763695941414402308311210311432431016635936676013⟩,
  ⟨308708169420245293487287116288267049101139528766651269231641037,
   2348277955559424000,
   21399378184893366183872883404032206290315613488022906928968628,
   29065801033155019300693001465357056230282068810084162538834838,
   101,
   3056516528913319737497892240478170915768979854830107421889547⟩,
  ⟨90142785470711625698287837956174403588804986722048098676014206509,
   1,
   37857117787893854346475543585241259244805758653643096402938627640,
   33857187099863686613694714305165710173227869167262813542588446548,
   292,
   308708169420245293487287116288267049101139528766651269231641037⟩,
  ⟨603319353160489960984841619292018349906785507539558810909561134434411937,
   319311977583720302900354987847994164826874262316114842323057960594597363,
   45959721233267693467473133916292505686955599478802027451948856063112116,
   66576935388412295644942963831452964114548860828809153525209490287213675,
   6692930,
   90142785470711625698287837956174403588804986722048098676014206509⟩,
  ⟨22909664094667055237394861082655647385260015771945476024047125127986150143815867267,
   22909664094667055237394861082655647385260015771945476024047125127986150140424772483,
   22753764052165716122332449494725531575938288487633550545697525940258278656378208381,
   716146072063657812769131040051355583395882708119806310445701584257476994854415710,
   37972698828,
   603319353160489960984841619292018349906785507539558810909561134434411937⟩,
  ⟨325825799951426192672500317032614478410681269268325682494852295676967843498145308305006669481681,
   281968744649333448270808600070371040396944070959771256824678187807292989993428160014022299487645,
   62813484357024133877183549127438310406888379759950448856365262438718656266075419934319267117967,
   141173148968202982422485501351948791956811000756864898642487674335600623438831471113775155671191,
   14222198920292,
   22909664094667055237394861082655647385260015771945476024047125127986150143815867267⟩,
  ⟨70771318704249477605623103861386060397670435772696464962828468741121161511344039946563750936358791411,
   70771318704249477605623103861386060397670435772696464962828468741121161511344039946563750936208263411,
   48447832090743500489267110691752074826816560704542453815819375980116549359141188458843086229044871203,
   18534324032694110749432900319701784519684869735662750546642880919213993910500960270513493901498776275,
   217206,
   325825799951426192672500317032614478410681269268325682494852295676967843498145308305006669481681⟩,
  ⟨54528593348437180000356545294159345675801094058504898975047293944201246011707527984217140522441025187726291,
   36467498088295291304600622921309405152461265344984702805057704355647013775129173596629751937954410775586049,
   43161881356368089508002457313284342425024967713531378188040491360272342599344473477743577975890524762256218,
   7387880456219477593363106152328681684991878812317963695892359990546682046364624151782089711843775410720576,
   770490,
   70771318704249477605623103861386060397670435772696464962828468741121161511344039946563750936358791411⟩,
  ⟨4283611050547961860176549183224705724633794943521360300036008532757594037721023697362786001050841547562004460397597,
   4283611050547961860176549183224705724633794943521360300036008532757594037721023697362786000985839835579947365229597,
   2672599413709066317061735847792164172892006952001206819949488534962863646898639293848370195209386030347793107535798,
   1869680344684529530229216899677900739677184219836510234136832182739430536030869718080296822549083202679405094847070,
   78557153,
   54528593348437180000356545294159345675801094058504898975047293944201246011707527984217140522441025187726291⟩,
  ⟨3594507020610748897101676055892855835878997509942112742961569355233475851695312360670381066882179705254392110021134896812033,
   0,
   161320845076969890666970914487928088644535133798793464475982357981443264971462724429471556607232100678390973366481650982808,
   1017657067636631597397983577286255914538074317123313737648584969083539038034705993535265967260436242710516436855906773874922,
   839130112,
   4283611050547961860176549183224705724633794943521360300036008532757594037721023697362786001050841547562004460397597⟩,
  ⟨289449784215794632837966165982940969397676099580629454705047747808758812703560627977340370582311173266815791159756165526296681992219,
   289449784215794632837966165982940969397676099580629454705047747808758812703560627977340370582311173266815791159756165526296531464219,
   129735536424195499067457005307187296712594870710370664389924509843519875107730992309438001674690570109201864824191730170284338070235,
   114615672486784947772483744589360668159795990910795340742501950362737173039862112703367029831328001307174431291120171439556525713755,
   80525586,
   3594507020610748897101676055892855835878997509942112742961569355233475851695312360670381066882179705254392110021134896812033⟩,
  ⟨14593688261226094445308413735692990675060132590335292977911285334505469357923403014495231339806520592015175526109711053137222853647133272618751,
   14593688261226094445308413735692990675060132590335292977911285334505469357923403014495231339806520592015175526109711053137222853647133220950876,
   14263273613812980049859319094258923867400359395921805903227449588202999134337594240296141763219645463806466452075497668009533074464648368891392,
   5884047633907568114151258811965837714865985924317139935475008423203208084142697588412634911171058731396964464223211983078693222451613392703404,
   50418722200,
   289449784215794632837966165982940969397676099580629454705047747808758812703560627977340370582311173266815791159756165526296681992219⟩,
  ⟨7938022764275117354096897384440982759973404765678668884075506839482673063965527828376980341637329668428439681134436117854342416487997363026012508051340373,
   51667875,
   7885145034459099135400228873844477482979617389751410251002262035325148046371562526429756771478171260013595826390143588323888216724408109232509907899383326,
   771785623577289209352429254398154768111009657455396762265476462914746639127926861136549521523856586090204857297686759118178464210544817466026170752395291,
   543935338496,
   14593688261226094445308413735692990675060132590335292977911285334505469357923403014495231339806520592015175526109711053137222853647133272618751⟩,
  ⟨1698736871554875113776736040270370310634308619855235141192158463649292035688624278995861886166269808511820689983523225877917282897624731665574859485930766991,
   1508592526094381691709573257703704026251028606219792222550538129691918954544555840007673065760530184018497875172449357110852191361563449923706169715200574275,
   78390059222094277076460321919911557296587673620893117158799580002111225254486745391583474107592818491460389534560614681282528613735515840155083995829274338,
   388227074039948366813580347179322367306981336484089765844231076816749509685411315822314610665553254647716700839552418757999014758244866053006965710265562503,
   214,
   7938022764275117354096897384440982759973404765678668884075506839482673063965527828376980341637329668428439681134436117854342416487997363026012508051340373⟩,
  ⟨4605275658785266433448731405172973912129610668427542467771941594953230708751860303442015848736950139562902485327849385981709366078521341871155872202957011575729,
   4605275658785266433448731405172973912129610668427542467771941594953230708751860303442015848736950139562902485327849385981709366078521341871155872202953620480945,
   2432856228121584747982457071987043044145261804842520394240875378084470227496787722930886535041566480744609693507133591411456915448585328248890975898283311354851,
   45997306541265391432373344651119713825536643960412746568149671940306612491169617878983878614884560304346384336390829825881750799402769481544631594964438978568,
   2711,
   1698736871554875113776736040270370310634308619855235141192158463649292035688624278995861886166269808511820689983523225877917282897624731665574859485930766991⟩,
  ⟨3182245480220619105513073400974524973281560971883431845230411642112682419747535468555175960450332387561167998431968659122935355372342041052748491736084595276160699,
   3182245480220619105513073400974524973281560971883431845230411642112682419747535468555175960450332387561167998431968659122935355372342041052748491736082242416320187,
   3118380741201470570999030710139907879232018709684829493690497531372106623400370392586535004743786452559031328362734370480955209408294394712752154246371069662398008,
   903311494557429888672015889030958702965763502472024612599834980533239851352114858547735771613072122349569134569151492270506805332249720074916440230031660829315908,
   691,
   4605275658785266433448731405172973912129610668427542467771941594953230708751860303442015848736950139562902485327849385981709366078521341871155872202957011575729⟩,
  ⟨661856143958205244041031058228285602042992177176203688898401934973164140388771416891040805247511526567762505501051544210074985203216508226140723054872646188706378057541,
   0,
   107688078934563397664489543864074867017906913093487872801544271670775390175943883209794393835569183547307621613307062108526248915895609359793597390868182057259245582955,
   76150366989082146038521309879354428163683587097020838517776851721956690470353389316920430566731366689482027111451431526774247326969273903384637810459282528040253462417,
   207984,
   3182245480220619105513073400974524973281560971883431845230411642112682419747535468555175960450332387561167998431968659122935355372342041052748491736084595276160699⟩,
  ⟨44454513039526427533104341618253952453057286972868728383728912880435711167604307381070088834540053254014789377290116922546338481021261011792858218415072064644661045741516296099,
   0,
   22267472422909671915842461294451739860079947343115916311861512229570836482357173166344572318367312551224313759687804188093100833509042058607130968511758946647380151745579282765,
   18436550595423416877982807840230001926033622948897129742239336551201130961140638859589157384709656888637577468522533714792454289107160065439125762395446124631873190036452872395,
   67166428,
   661856143958205244041031058228285602042992177176203688898401934973164140388771416891040805247511526567762505501051544210074985203216508226140723054872646188706378057541⟩,
  ⟨2818866531385734509852559440496751827101835404430601960639338625056435215368878132957410231843683585772386561787365350522181697480526405317432272475423208178501097324459319845621936137411,
   545499250710059633492288928706148336944600199937891511460988582574366695880044733211822992061428613935756816115118169442059044559731275707557084185309710083505532646077809620619283110559,
   2355465658508899430808622777150908581686189938156232492525873725930128563416342338822150759838562140365239650411215650197933760850140148701401131593711181298511713693346087983024390948308,
   1280083041991413762962012344473509411738550857608212510767464146727993108489398887947675672790831782909786479150149395680524429816915195587553469235382938253206573584082341517432107011596,
   63410131810,
   44454513039526427533104341618253952453057286972868728383728912880435711167604307381070088834540053254014789377290116922546338481021261011792858218415072064644661045741516296099⟩,
  ⟨110999265681473010557047383426930090322030463113987605236022649020937389656653248469681708242661095610854716733823079924753167078058219100918130724613680599686910335100132574706130842982849833577,
   0,
   102389833185003476109832070897936194173833812208606408868651866327902077488045176894851691941774140212291540613155584838833361809665878653457047197707460067745761294144784511631149596266309445650,
   34715155528451842912283044198231037728373654461151472625331479638207449260330459160971493086801441713462063237693179703571720179630876472830449488489655551818732816205220398179079482012526804045,
   39377269,
   2818866531385734509852559440496751827101835404430601960639338625056435215368878132957410231843683585772386561787365350522181697480526405317432272475423208178501097324459319845621936137411⟩,
  ⟨3263982913036207812392686752801887716739589393453354370437181260562127280929675638599808108917325743319461393575429412537011784141231739975632783299879566465163195489696257128388263285847357517453255807,
   350594804432573478688823179444927385044214963389319524578984513457359227088481144932185449316811200730304289484947466043112552531655371444110721564685288167272877759023586530526826622389270321370825233,
   2053807798786567694666542258605750860610260260243357277018569861894792111520103737953955016268277991870607761574031411491452341047390179420776900027486156932637750490128302568795214218069704405355573920,
   913862870658544923131155862335892338699579684274073148000427604484588250636435068976907369973290201769354531482460557286344474915634782532775643181215067452074654622314553562681971861234204087212081280,
   29405446,
   110999265681473010557047383426930090322030463113987605236022649020937389656653248469681708242661095610854716733823079924753167078058219100918130724613680599686910335100132574706130842982849833577⟩,
  ⟨1942618182385933731286130589291593908596467940122846013944356296486240169536353190474170592568106927999992935693284870376822229578953894528788801129377509785082802056722353526482967357407058102642818774640823,
   1942618182385933731286130589291593908596467940122846013944356296486240169536353190474170592568106927999992935693284870376822229578953894528788801129377509785082802056722353526482967357407058102642818722972948,
   1154765903447504776817543379339757062627644874538442810666190518634990878290922912083952308116099624828268311638888145058525614940348085714564491392792974460944439277709620623696727311008372475302630389211119,
   647784262719143566899717859151048029307174432530757935741157138242129412291616653575422508667116206563562853216927300367676376138644819374706134575273827007845526085045166635473494542036097386913605108684540,
   595168,
   3263982913036207812392686752801887716739589393453354370437181260562127280929675638599808108917325743319461393575429412537011784141231739975632783299879566465163195489696257128388263285847357517453255807⟩,
  ⟨1748356364147340358157517530362434517736821146110561412549920666837616152582717871426753533311296235199991012838189173457619354481041036242885174099247388988125211440216859253246252708590506513645546573755059781,
   1748356364147340358157517530362434517736821146110561412549920666837616152582717871426753533311296235199991012838189173457619354481041036242885174099247388988125211440216859253246252708590506513645546570363964997,
   1402592908426622758695884895961182042129617381731424215529766142730556202153576495449700978251371673854930043743221724668397679547699969738260152466599981810889119972456196309416618569872772953682642040496653880,
   553992643723028067625474119468864824740427032387498784932239531098172978859502863426079186047899370703409588124049566634287183378463312518696519096475787420883852675019435044295736849003047471454732365992192720,
   900,
   1942618182385933731286130589291593908596467940122846013944356296486240169536353190474170592568106927999992935693284870376822229578953894528788801129377509785082802056722353526482967357407058102642818774640823⟩,
  ⟨16311713801552735527797233918758680542378965193355841454246321942062914598629391399200782363382799559987234552264372248610521958327266926482749120175853559039950486797146969656094698987177065668277534722996084322447533,
   2319978731571373458198412533670372101705892559151882049253221779276652311567849043301378176423271669771370586445767270257113118545958622956051479332737145501446608289451640878419848071122062329597135994662233466054355,
   6726903866988619049995427585453763732710699516113066265638180750635003525316154548056594994748668838745835455893388661428781002962679198743454207562384629373941824762087775451531008462287720125973015749263509060954852,
   1443011089806552424655906748552722914625178118128997211374549125141661118177124673790704572132228523696684134554214610452525805719316135401249685644970963152103999689754822023126264775463841774708426835251223482455559,
   9329742,
   1748356364147340358157517530362434517736821146110561412549920666837616152582717871426753533311296235199991012838189173457619354481041036242885174099247388988125211440216859253246252708590506513645546573755059781⟩,
  ⟨438529300965932635699198676192294532961728576769109928813540569420796972076394922522578778905974739100956889643655316418828368502747168879705892867697680492128398573402119080619742384907132254602063984925702533339758121194919,
   32104116523587396254739501188453687473043677729694768601759232322884831989372448661460898240375655858268876117336425241675352952223445335000074949907916104748316917394279049356485766042156573421147726344430310611705199871853,
   35351983785787950214861689858209492273470422814248037745806495032138138038404011346769728499949805364598900997845276274612206985816545707050349600838649086873198726132532698135382763784258329539733527445199381739078922617836,
   211248959126847293456515951643660228294927317222085194044698848558398853001639752352022222857861743031318601917003833789521639191307546694647243836132656637164175620878463456429537490820440286428977291914161020835400820670515,
   26884318,
   16311713801552735527797233918758680542378965193355841454246321942062914598629391399200782363382799559987234552264372248610521958327266926482749120175853559039950486797146969656094698987177065668277534722996084322447533⟩,
  ⟨15787054834773574885171152342922603186622228763687957437287460499148690994750217210812836040615090607634448027171637514176973037924333019125845879197097592779822778749919376168417074701327244572459054082265487862269707728772529,
   1978420717281029665658100444171818079209605039894146746023389567588288328349711803367989172788768309962826147315104990531027231784314397057982115893581851839203090329142795181115785207851537694772079129797496128865409347361517,
   12099082303335682517813950844195962331316862925992097765729439872346832152875482419655717362854508435292164707029139069714642267198723988526639981165226953009070449536350938677995298820388424673910416602048971129493041177490880,
   3751156563435766586341221859428593580447966016290727792440293096434726667923335946861955291380327292261335781774893955188355186201198281816456343908825672395720102627695139098255436580968335963577900542886443922991573627001154,
   36,
   438529300965932635699198676192294532961728576769109928813540569420796972076394922522578778905974739100956889643655316418828368502747168879705892867697680492128398573402119080619742384907132254602063984925702533339758121194919⟩,
  ⟨14981615084158261868104605321539034894643949274393361536794491551942623928889055878934375958658949299923546123273367598798719736836356085455014864393613365676579354323945441929484489255624012873441656179939210197036166292042507576967,
   1807292866984705722369584033306600487827753980055644035107899387811754166436789486512186432907746714381476259749114226538137631352149415828703827298141660016802725293457692130135710694886730218021670775744339204174921183043029385219,
   13104337867619042036757732749863554096031709843403702033836436378885197538599545451736941641569329281715186153708839156412615264238541826867465387733476843549314446547894746802233010053673663496545435906943444559335987590195788669327,
   5102592688702992381077076699433530132140410926106875377325181410233509840935187567556834506884514995699185148796117831234560868563015979340179771871490451361536500485051190389288974652383999946375412133802644313603617369272830168589,
   948981,
   15787054834773574885171152342922603186622228763687957437287460499148690994750217210812836040615090607634448027171637514176973037924333019125845879197097592779822778749919376168417074701327244572459054082265487862269707728772529⟩,
  ⟨22472422626237392802156907982308552341965923911590042305191737327913935893333583818401563937988423949885319184910051393609374918896917734064266215116863521871713929206163128870139777135366632569852850970066701854101722544631304464436391,
   22472422626237392802156907982308552341965923911590042305191737327913935893333583818401563937988423949885319184910051393609374918896917734064266215116863521871713929206163128870139777135366632569852850970066701854101722544631301073341607,
   9537384059181873222830124514040075820675903508763051830543716668515969678926284325905251170405365392665489051371112979602647132275112468465110751811519289636006296930286264270518117773290057889700741939556854373661533546369428058754930,
   751173502812845544829934351832001363417388288650852183245193573258630835319748210835471619195881710600055428873719640902437652136900784500812273099317034774064848049376080251990917433806402823035054548597044903918584564249823166657966,
   1500,
   14981615084158261868104605321539034894643949274393361536794491551942623928889055878934375958658949299923546123273367598798719736836356085455014864393613365676579354323945441929484489255624012873441656179939210197036166292042507576967⟩,
  ⟨39856967149143386677135646724236448179825487930015889507179109627105738030195389538961388611152236324166185327009038418507067281313949779612292970512245144792818909164663958735254336520988831012878435222067283226741666496886427118437684126185161,
   2800248972998039453127190443576666838250679069484809428371669963358666602279717916915512765834935267339986064559543384963601027790245710270781216573777477032565661254938975356872852998584095682910297632699704235153297848395552849123436297768824,
   1708605232787848816664671225732730219269932922079440107366710093457348889864553268264875400565097588028165436682661575176788105071746763975258279792100181367888437533532718088198228005957076416823005133415370738367404985280997785802048457278923,
   10048135138554890118256016263896200440266296242682797463614756114981054573967955043108836701671791696293727510523714893758782361097780266735757087295328710334823025056442105668669264319199019722968035758494989370047033663041517156777091654683879,
   1773594588,
   22472422626237392802156907982308552341965923911590042305191737327913935893333583818401563937988423949885319184910051393609374918896917734064266215116863521871713929206163128870139777135366632569852850970066701854101722544631304464436391⟩,
  ⟨59199433735721224801389544672568223772150257745988810637344609991811271379035121496050733619978583155575062567650543735893291847452599223798458885084772460436358967332956783157082348887814724996393954143820781552065707989241441624542196624387901120919,
   22619364433224214633871881106929167354316095739160369966358668249992671281940249391156318503590373617226149259150866068134406869963666520631825467664701230299429030077034228387111278823912050208678521111582241160072146607711381670374559309877255176627,
   26798517096759437514226762150502213746971181109726418025846942910237157696527197473227188828296137269801391359469253279815993296058220701944163368214270012165986679030947579669075043883860198819491765373829792471035928634869700750116350839461935035226,
   8453110507224287722426152208091025986711471295030437704098429221402516669960665000145136366617161691646318857632702016567552096801054816740670500309487765285276324417548496692999791747255380210000320273624099478822467043121067763228329528160460070597,
   1485297,
   39856967149143386677135646724236448179825487930015889507179109627105738030195389538961388611152236324166185327009038418507067281313949779612292970512245144792818909164663958735254336520988831012878435222067283226741666496886427118437684126185161⟩,
  ⟨1453405297645691790098914711256222461830060977921771289957447519908958523626691267849541561104094195052523361098388499259916208201060309356602302821126178712472968934549502491132468392024772579122945951000562345907179689576760403859361011563724585174680287,
   1453405297645691790098914711256222461830060977921771289957447519908958523626691267849541561104094195052523361098388499259916208201060309356602302821126178712472968934549502491132468392024772579122945951000562345907179689576760403859361009215446629615256287,
   1009977665616595215818828625743228293884578172764712956965602553739214736625012744006030491575454906152715302436508289901853848355658128282904529009975162621456778652556320494015535051305022937059481577192156349523081473703340039438829412542078065155252120,
   460531619352241987468089350641999354679435719682802463754280948166129591368004149290988444770957255182771531596188661376957343860748861916130585447451276582398886701411066236003538199719492544658329912285493313176646982217342174220944432419866270493527752,
   24551,
   59199433735721224801389544672568223772150257745988810637344609991811271379035121496050733619978583155575062567650543735893291847452599223798458885084772460436358967332956783157082348887814724996393954143820781552065707989241441624542196624387901120919⟩,
  ⟨3622830843076199833410937283717317510028278137662069263028305076756447215906422067953991343045777772457961520663953869338418071244995596604264546503327339705997316761793505756599340966683332798033620081888414735047832626719562503911255968383485214473917367774755877,
   37299588945024587138268120342277292169241178636255427473979293644076556507029751252151152685580789910759594071575281832272894026463263663632606218547300970809758258022927405562670401766814513739294794491254228535834343107697644992562239053960616493127648311829146,
   1441542702832100866504554053370385427025059024259637117001352390102364220495788759843613517333068899826495800347521716992460294600292919927749328698763430464719082863926146783680353090886862142158387922517326309323017961313246672581581171701491034554472855359210816,
   94840584708784829675220394692854790908962458489731175222021151912430638024639818129860500922150215464245967439823070937526536494551089546094981543888608088625666757815235025920284529672792488849348461403645278837464189231539759486856763266652898239434645763888557,
   2492650088,
   1453405297645691790098914711256222461830060977921771289957447519908958523626691267849541561104094195052523361098388499259916208201060309356602302821126178712472968934549502491132468392024772579122945951000562345907179689576760403859361011563724585174680287⟩,
  ⟨6055860058093486915840664726309437501936042635524003867934929686438421647251342221378171861548203936005266870341410362560767131429996452508743578096496285660975238319159152865337615851449200445675843510085830213625826019647970488822527940357804801600687057782275628273541187,
   3115056216681000672124260014930295853297105396172622131930889914730115134627076850246825357356980116755497487113534943106757774176016923139761777906294332184664290477696655672038861886672276527982461984004691439123057596768787893117260392751267832057768928587780154654814437,
   3480652641137586489421866379930109060218703151986242046515424675168077426693771320475028027668734633059054113973270518276093643807700707137095178756004135859769521394965062189563788466632547717086052716998204109517364382742407729341236120900783555829789241567211298643675317,
   1672207145540821080151967560093864404846413549644276763860853662623759714687048736202191538803267039507513228205877943173529924601796155755076771041267375094456335336960160872542281429877225783127440408983577060041636183666355508269440555950897587733138482732056291779453612,
   1671582340,
   3622830843076199833410937283717317510028278137662069263028305076756447215906422067953991343045777772457961520663953869338418071244995596604264546503327339705997316761793505756599340966683332798033620081888414735047832626719562503911255968383485214473917367774755877⟩,
  ⟨23514904605577009694209301132259545820017653553739707019191331972440391256276961845611441338391675883508451257535696437823458771342676225090339866258797705320874069741484343477976254381164519739133851317965448506704820469040450447228849210785670266566361228799187013537981556091,
   23514904605577009694209301132259545820017653553739707019191331972440391256276961845611441338391675883508451257535696437823458771342676225090339866258797705320874069741484343477976254381164519739133851317965448506704820469040450447228849210785670266566361228796838735582422132091,
   961095780467864974111843315158077368995840158945609963688437602835191245161619727126674579627591256959837662598149158992813525926277102344714947013527373390363472304950793476046406267548334494165663753777890644322436633108870505870501743398400890602851934132754061402940194301,
   4387700637688281687260354249990923991273438101919435712955903423765247761890637743555791969975560910525314308679658283684004599498472026097561189766283004064982043984484170408669046245245823501377540257705353069778819944448616425140737192978290546193857431204675214026000562357,
   3883,
   6055860058093486915840664726309437501936042635524003867934929686438421647251342221378171861548203936005266870341410362560767131429996452508743578096496285660975238319159152865337615851449200445675843510085830213625826019647970488822527940357804801600687057782275628273541187⟩,
  ⟨923489537905710619179018968693384526148013879524660164965624949522972741979570853344050396579372520576927438672144531532654103243271907560708705925399489229074883021758750161943989544326828758961093094638555920861791103010433290909911160171893310815867517145490489175218645620331210451,
   923489537905710619179018968693384526148013879524660164965624949522972741979570853344050396579372520576927438672144531532654103243271907560708705925399489229074883021758750161943989544326828758961093094638555920861791103010433290909911160171893310815867517145490489172870367664771786451,
   311987724106397301233286439264765743946979230068568071215389054208280147705251521042848681558134932118535484740670835132502166427203799188843392148095367085858418448795116248856669788931911298519922406296524376355472725774830507505413053756293413900132809321164350946971889914122589155,
   86119269322915919762414302266014454342051857033255030082571544631332835915992697861646661011316203029070407299340057002667273581428143705611490852244399308397533805013633226817282340693180858877555569793531956577738700023819628384853694424621808090042606618087074728636326717581325254,
   39272519,
   23514904605577009694209301132259545820017653553739707019191331972440391256276961845611441338391675883508451257535696437823458771342676225090339866258797705320874069741484343477976254381164519739133851317965448506704820469040450447228849210785670266566361228799187013537981556091⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995809,
   403448055360784369344519185454717352672031519646355774976953247481944797927341997519145696882861647174010061332094169372517602810182049084441448420798943137893859920633665919927860554346514694467858810724936133637031644378349538932001355505910445706048143654613945637470534207861146744655915729756882,
   180443668904978406628058950605812584996893514091263912126685701424044153397288556238377853403699943421482172235303372985745854365748925532255002250928116107645445258896765592762130353229407272073985700452593787864794265731515662247771293496475967787975956361571805795392569466853844218103920058244480,
   445240310709135733785188369395657829016732315815332486763510671097559262255019751784142871771810075654657225738745651846773059215346682141295348766125321776339709693608354655282250832540118925660853115136934288265787237853608182921829709936211698776611274850171740861693037730017757183865546693200375,
   1082849300348112,
   923489537905710619179018968693384526148013879524660164965624949522972741979570853344050396579372520576927438672144531532654103243271907560708705925399489229074883021758750161943989544326828758961093094638555920861791103010433290909911160171893310815867517145490489175218645620331210451⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 6257`, smallest step first. -/
def chain6257 : List Step := [
  ⟨4270035364940142687100597,
   0,
   3629555190382959961782535,
   211427137737633245448400,
   98011956,
   43566474328304563⟩,
  ⟨671198133505115320270810819176324667,
   0,
   620708677779639726746948428530491635,
   81374021446149444579463203502659351,
   157187956572,
   4270035364940142687100597⟩,
  ⟨10618541871667879141296014882712518423876478245083,
   0,
   10130264233137303589273713814796048009667877291958,
   2484400449801406919781512167174544195910339121225,
   15820279201636,
   671198133505115320270810819176324667⟩,
  ⟨1493168739452065496969904318180634606471968421305044707,
   0,
   174915891781222662492082127032622227411849250238346074,
   260754971404913166153705077623135570479473469137254229,
   140619,
   10618541871667879141296014882712518423876478245083⟩,
  ⟨82499066023466070773084183483910861294924150927121163337187,
   0,
   18256623442765424203630278335383957239339058008589871548317,
   39073388181353869442467975062219151931908471168032420109956,
   55251,
   1493168739452065496969904318180634606471968421305044707⟩,
  ⟨31047939849296474528174746555847619378445841233269074912723237522139367,
   0,
   13294437197791654978510364459973974203920010818246683270613965093412720,
   6833815818997029779462518020995002154757095598791940977459592434738091,
   376342925391,
   82499066023466070773084183483910861294924150927121163337187⟩,
  ⟨3437160845954952692893180605951008801842498652480298920011730043920371460392493,
   3437160845954952692893180605951008801842498652480298920011727695642415900968493,
   2647751240839891103906598295256205476519687446723924297480440007416592163864577,
   390775579108682738438798399081041192799198570238751884487065582731148846517932,
   110704957,
   31047939849296474528174746555847619378445841233269074912723237522139367⟩,
  ⟨388717978970709947463262907501154493490942421504957379595549219217030084449064079478687857,
   1,
   355063820136073358115097059915242791412216490351233705437791771953429322497184931124281345,
   106361464896985669333585655898258279592904557332238365065070022610204529338752284176575793,
   113092751952,
   3437160845954952692893180605951008801842498652480298920011730043920371460392493⟩,
  ⟨3109743831765679579706103260009235947927539375041674447842525195750288466189028393655100239,
   3109743831765679579706103260009235947927539375041674447842525195750288466189028393603432364,
   2367559168714228069628181442372586964201841974374133385885882115650650742343814682353141304,
   415189432708783041427894195080693248592706086249575180485040477369905510141517271408677030,
   8,
   388717978970709947463262907501154493490942421504957379595549219217030084449064079478687857⟩,
  ⟨116610668158693415261712026232599573872437851302431816947488051538508875286176959389553317193558604293,
   0,
   36712956674724306925427564612362125083225147711701135828119458582844357811590970840905303190945777472,
   24356786714636169130098365948240195372399345020060036133145611773735458369768410522329840459214470411,
   37498480411,
   3109743831765679579706103260009235947927539375041674447842525195750288466189028393655100239⟩,
  ⟨4762327266686120341191204108858636024802040369947268961434754818872342570377682887242134386057304353547721463543003077,
   635992814923650508733196073120202173636658026855605576492750840661360271121776409364276513584619021528595706132024239,
   2716096889231110024132929959862796385555049789862282316629908310375130547662884060700625225729469022724219494755249453,
   1975895967283629924521791278896616280244876477045048249619116688261391968367373693209955259540731110418029710861209692,
   40839550462099682,
   116610668158693415261712026232599573872437851302431816947488051538508875286176959389553317193558604293⟩,
  ⟨98175376602734370833656672704120781651294062226462949639977490239593945086794984223621801451074215267204254102955652887603,
   77740201354833842971972380220996171876635552337966910248905256915689448152572027299540143725242658961725822242886040971321,
   85419590936977467589597073590067075818265173021346944869741535909010066224769045986223771261481519309050568924816530033542,
   10616689844660623295224925310151435088808009664265443117392030452500543858015910751037077596815847013514194962650103110403,
   20615,
   4762327266686120341191204108858636024802040369947268961434754818872342570377682887242134386057304353547721463543003077⟩,
  ⟨568823735350177167754143347167245427542512324986843580297292901694788058409452243088383956184163185539676116837472239391143458367069,
   0,
   404844500373399592956182769835550975733860979143219118998170042772854469804925669727755937801626868720932907060861341315026242636624,
   63718849190257096530896154592282989622510083113082880136352188504937021164931435914385066086895798346037479438564617932055613991701,
   5793955216,
   98175376602734370833656672704120781651294062226462949639977490239593945086794984223621801451074215267204254102955652887603⟩,
  ⟨420895434912483098937256104642224305971987143144028884201074106732796861618406181775635617500175857526685216757372748085936296833685140717689567,
   420895434912483098937256104642224305971987143144028884201074106732796861618406181775635617500175857526685216757372748085936296833685140666021692,
   100842216540434754865767178216434603388876108317969430227016852218579839847105803332211614299907171578453318172212455169598567856760257852415856,
   61482591075974452269650040760844428326815949168939156570343964067752543926060393912346566767777691195163399596457437044908103703320787483502784,
   739940000312,
   568823735350177167754143347167245427542512324986843580297292901694788058409452243088383956184163185539676116837472239391143458367069⟩,
  ⟨1616431562933843011771653743464350525821779264261167690557630309199094798875446064142619547801805275151614767426706167417325179035887508278711190363644040693,
   179650290851551455811338589979617260070861716135408930751237317790743015623237246062978786013221232748257437638752290088284129529440294520699488563845889512,
   1211305104108003936992115112460477534716410484993813712458580315054938775080369525252572920378246936984629754370815412146800357937084546573154143440333844829,
   792699797429501870743581840627697641873082128759414410930432536800492577280824398138323624555811997931217080096188843988158538291089149799424079059432768412,
   3840458766843,
   420895434912483098937256104642224305971987143144028884201074106732796861618406181775635617500175857526685216757372748085936296833685140717689567⟩,
  ⟨19859384022006749397637337372088713225450235376689934885926680558628973676397809395059332198453892557994153209404247555115089330448275106304574013838136029733030499028427,
   19859384022006749397637337372088713225450235376689934885926680558628973676397809395059332198453892557994153209404247555115089330448275106304574013838136029730677639187915,
   15419960119655851599833209560496962191017382062508906943895250894775760034783253945658207197377559126276933781253289523641745636194597308731187668434438268753545559575073,
   6979826434885651247671125898433976885043620763199893238085005349993381494709379688156956139203684046836005983260883326747655382473719513109410964714571857451125859166459,
   12285941748107,
   1616431562933843011771653743464350525821779264261167690557630309199094798875446064142619547801805275151614767426706167417325179035887508278711190363644040693⟩,
  ⟨106979661706899654010361062158594335482234575124473898626928679467733987898417715637850419043485291091106177624396415030161793810563716435689930407361496661249997301697834854823048999,
   53628960087139897743209912011080845190053775595319012464152877451721348288337753041387526586898627876530604127887171520844671251466835632540590833159263525442240953102680139964276653,
   93142251543264043965902608284231159595921994731470166066807529784409575212427255818244076131708335190775473398151962776968814503164599841660104778174379089602184690093514050607533514,
   654019480583213179653042786603492023838575170325486604296340361205405435503775414572424655634951057239684753536143281544147296200700917675185846783028618500619105537784773422476346,
   5386856993568,
   19859384022006749397637337372088713225450235376689934885926680558628973676397809395059332198453892557994153209404247555115089330448275106304574013838136029733030499028427⟩,
  ⟨10130336471839285819742944844849480506522475628454511460008228077593460427146270999736948732771178149190794691019796070417646056497336966216215572776780171687793597644836370246516443834931107,
   0,
   5385063209891610519689650942971209742105940845049944232649305336539505967091112112742732578239352344200460804236499686603711334627808018273111210171684431183096509793601206264270353572769066,
   3665715330054329462105970864675775850235988195161481156405298975075119014197665553811376220163939869603280187262513065168406390485299570766971143923528693020801784112381265959107064679878268,
   94694041,
   106979661706899654010361062158594335482234575124473898626928679467733987898417715637850419043485291091106177624396415030161793810563716435689930407361496661249997301697834854823048999⟩,
  ⟨491432752585395594401549997368493148851911815211956805436459152272136358781292752468239119975462664182627821512934687119903347513954076735680132011210683942396227191922436383094613943722394359027,
   0,
   217736411133929245178507371656765692002502509023967560209039482584804620736394371479061074231522947556717396051528758321131517542872584961091723551995532271433732877927310384585812298833322329735,
   235454007443363285465092315544969355413574139913805810593125031048971934517310305402880277137584197179417300573406895668700932591992000909805789895223641045114493652812001865581462613448813629120,
   48511,
   10130336471839285819742944844849480506522475628454511460008228077593460427146270999736948732771178149190794691019796070417646056497336966216215572776780171687793597644836370246516443834931107⟩,
  ⟨497329945616420341534368597336915066638134756994500287101696662099401995086668265497857989415168217043076617130571991256286946282967447509080457791001411342867094871255022768941730749059182965450917,
   266816283278791154639997604949936133922075179663594792918859027642746225788468897616726633416684953280777805431721142041805423914048242624226674983103461240011562965746846090388998020996804763984784,
   240474701734716874091842411404118978432929257318618682946003081067014059382198892673906661614959915083145340131452387970274862994588449963290652582455692519885161684343239372516817383423141600857155,
   78818703217591279450975889393924965236058145339335067809300000051585704091394410685372725678224353507542917109853632865740238230220795931755823024942553129487724926582449626671594957814207838387865,
   1012,
   491432752585395594401549997368493148851911815211956805436459152272136358781292752468239119975462664182627821512934687119903347513954076735680132011210683942396227191922436383094613943722394359027⟩,
  ⟨13427908531643349221427952128096706799229638438851507751745809876683853867340043168442165714209541861355405988383092197472871910707145221015804111031157103462372392699088606628850110645219953920196997,
   11200688337116579138197149464202654623208833698973727325955019704532458656082864342953234955246960980893676499775731158509245979052648260639956596262185072872837067439900555607177270903711440324808201,
   2961279596685837246906916229302670863638843705577627685263220303358239519966793312932261708038466585593912024177484927937374964955297159209666580785053633958214846096844300095438543118346700691679788,
   935091694868039706989259094212255423095108840242038180154628277932229688374704029236064502213556160493258477006261032575655717960404170474917068345041752195638994071176956755587272770097856261779136,
   27,
   497329945616420341534368597336915066638134756994500287101696662099401995086668265497857989415168217043076617130571991256286946282967447509080457791001411342867094871255022768941730749059182965450917⟩,
  ⟨12172828777007708656399524298587763808119242593248935025205632519129967414067504013574213369233804402664206952465188505956339838421406602735033287047081887370949194099553334967560116010801984296773275771617,
   11584675692175979213295360333297805929858742221772881151454738019732888212375053989693768641411261392850646255276393217088524467992468741280062798882879580854122951875373235673938157024439445318940366167552,
   3105127698957639829083379966074001929605252633053917283878081777479843398020628066045415238746790999861834803079365914899182811329814047091793127412354145259171216108077117902512862970249095931943256402476,
   4410981172737063157507145734907877457423196608051580436982153804602419460998615768967983758492657282657175308117810535875964076570607672421087670078649655600526410662964095581426190369845068228766654083331,
   906532,
   13427908531643349221427952128096706799229638438851507751745809876683853867340043168442165714209541861355405988383092197472871910707145221015804111031157103462372392699088606628850110645219953920196997⟩,
  ⟨184896017772876568632129910457081205544837124367080453842254401684869666244450694663141984676500871185123251963522268168533819504471913560157351587489011962709864408670492188409861078450312353474145470044031662869,
   5298571247534496193330839436987656947800664328621454373535423686068085793095510908491147781824503890278211742472932199106441243143287280800081622862855933010158451370418438139671222244621404228792758350352270695,
   66934697426669220614120693960853998490572194386457329579761485531359233571244529737976389159035180157111867145809620057729367960719520731302836300226193727635141968308865252389153326075932455433258875694062152438,
   5835599870811618321738666108225820806087246807996439785556072589432984445051601731930866135792635691106389961968260372734087306411388101835218040325924188352881314810929498311340344527144391761590147523390557945,
   15189240,
   12172828777007708656399524298587763808119242593248935025205632519129967414067504013574213369233804402664206952465188505956339838421406602735033287047081887370949194099553334967560116010801984296773275771617⟩,
  ⟨79652892017970121035485754871362983599695135072751644152122730427458104313553251724386570358668875062643462226307225176348433340618697218849367533331410721944429577667430598116920764100699307264081141802146207930052532055729,
   42545442142192040979340008373698022327269639959617761627732894117707040584291736111433336008121178211280085450314263500041472652961839912505948747985687911703903467594150766801293614552002614118103310042299478525162381544525,
   54421270935425970691986382976095481599848503880933194870130912196874443775973795085876564406699086156269991958115328447463732958168257646422011508228892485614820553452288635717841492573446401309863620200167609497610858871403,
   34722384671006372770196504036954628043869225157766155028642975637659450517954561866332900095869484689230768148776531564741940417469435138720654643703964312714536111605045325455997879598809180747569062315734078301810037601060,
   430798310193,
   184896017772876568632129910457081205544837124367080453842254401684869666244450694663141984676500871185123251963522268168533819504471913560157351587489011962709864408670492188409861078450312353474145470044031662869⟩,
  ⟨398264460089850605177428774356814917998475675363758220760613652137290521567766258621932851793344375313217311131513116565128800227017372831082155114480133185824259302042660261246683673085300252643800247865298878116226647755849,
   6895951524003538141981382224002550544172438181388660993905525250986237963009802937496659230120078956523722986028854319465028044108972086726278615810951523899226079514142629361102041677806713626634706561402587544133522917040,
   378096321979266439578504881328066788301373439570292957613426647921363617497742369199718637684141805377970300562625318576819601988555425785864742299922776864527795876619694798913045116663169937260319851868530093527496439952832,
   22344720639975208687900299851788239557009010635997967363993061118873840575130403609169500963239027886764817768842124436343721265111494155438886654278632440143854679765754223119259556972877873740425108912002478265730511435457,
   5,
   79652892017970121035485754871362983599695135072751644152122730427458104313553251724386570358668875062643462226307225176348433340618697218849367533331410721944429577667430598116920764100699307264081141802146207930052532055729⟩,
  ⟨169262395538186507200407229101646340149352162029597243823260802158348471666300659914321462012171359508117357230893240411147945987993095749740970043289637392651495872921242184773046581962038477746036771598537834506145500575082541,
   65001711982057095168000,
   49702511964652472840992939272453067436099780400570746315359363154993961344592611890984245685814661055057895507636328095082278988557581563865043716590175070761092618336255815723882895954272579107134658438470890507103733427879971,
   38649972721759824074170005629036473056170136364542431766642998504756187102497307379276772603880965808678306014918697627143985166080985964960813842606003650937667287210491604062762624100547951736129253538140190628662516463203299,
   425,
   398264460089850605177428774356814917998475675363758220760613652137290521567766258621932851793344375313217311131513116565128800227017372831082155114480133185824259302042660261246683673085300252643800247865298878116226647755849⟩,
  ⟨37753808062396962244543632043893114523972850388539635637534498660617468256696695893229487780352809566926068412993506585884748924574816289371669837278610872073144323923592502026556927783353741215192630614592392862622710767933281716241,
   18436339434937387083631376366374035122986748618391074638544211030466491686849314348864933170620913659856494055089005812441842556911436794088550353817693586519574231124066656978545579943506643379955713361138883763918864775998100618118,
   22340285780163441129887399699474114208659270618138412076527892088746222901681533776618775220166694657088431965744976447489606151675804617835974541276700701375486884482449123793488980947222454678130152009898848472859042342065823000394,
   17649234590266979998504544329839302787334433371442134778196143894082556887935167483490128710144093358660656037852882544271080118915945046601683985109325014863811550962487931069948591856226808824778184840020888394072530986353090406389,
   223049,
   169262395538186507200407229101646340149352162029597243823260802158348471666300659914321462012171359508117357230893240411147945987993095749740970043289637392651495872921242184773046581962038477746036771598537834506145500575082541⟩,
  ⟨155518605819583987400323027955034167399423434323990822881301216453137134226754247019560430382915440955380430833658383844651954005574902275127712866474050337126514101383850601209216915390762632030952512207996438834570544446450718900638271524120673,
   67244083750116002522544139660102917149568924594116938950663837512591938402588837433098555144133814804504907168773126341714864962199770681777612837275659607717830444777169689308593400900382539708210954430509474217212133167929613499308391798617423,
   3634041107343819834280944288018373065896306379953138725445191252794300237986215627538773200730113645745157231568051263126087005613592466900861451107770822640202291996862683835013882534486200461812914470419406939026790640288217946064346016230116,
   2689241768074601521479185373909102096678667281570963455177882821498641876595721763111525287344955501775878453982627128018121542723356590126444364268835284289386114053178824218679172082655027165738417852400604621700762164961814729251015151574895,
   4119282631372,
   37753808062396962244543632043893114523972850388539635637534498660617468256696695893229487780352809566926068412993506585884748924574816289371669837278610872073144323923592502026556927783353741215192630614592392862622710767933281716241⟩,
  ⟨139458665952413007773453869827201654034587174531655262574817883733671021786560016192591483418562912114241159882758983520166280509815083952921701004510138842735282660580398991538207055146845934730397908999936874622480225162708552929166152348847992906537,
   14541854064876245605252441854226645867398450911215119673387532884715638037091277729799173009057576982769602909408634299518115068109851319220822674714064421567491819553408855130224298186436254872626941033777043899211515537287984060292768042956209508342,
   26798517096759437514226762150502213746971181109726418025846942910237157696527197473227188828296137269801391359469253279815993296058220701944163368214270012165986679030947579669075043883860198819491765373829792471035928634869700750116350839461935035226,
   38609379990525979951649103340275446432791266253887739344813702209771523587976217884760462169420189463329800104378267679178993679088888635172936958423257644563397172093472326782610099856117861049196080110126630524173577864424280335130440856372092055984,
   896733,
   155518605819583987400323027955034167399423434323990822881301216453137134226754247019560430382915440955380430833658383844651954005574902275127712866474050337126514101383850601209216915390762632030952512207996438834570544446450718900638271524120673⟩,
  ⟨468601117088474609763423778091961736891014698503886917869283418828205111496734021405909531445825473973950776302326651328067362518962958115573391830684613983605540377826961025083071165342828671448460456342572121980311313587865540812006903183819565876710477842069,
   340478452211165726313615431537764419251985857475807319003035906212473817513302450608340109069617242281751735393502760161049974368743510030458312615119646716244054700095114264719189501730509661256569225184523011485309210290867164983728477247506794942580608689235,
   66284535445575360656905689086037870508574517735592891683261116293488499073119648265942388340904666342493366879501880838962352619647351096882872819401294802525047751993956815773326729712093954491305756019966065448846579324611443664896772094385928901965469650360,
   97010984256243030175865399174734897610034526074327474695603536381073855585896162379449465406139160394405992868334667271104682822767348122858504045547382083769099522921682323973774025380870027772116945195930075513182146280936827947546314198727959555958031794962,
   3360143408,
   139458665952413007773453869827201654034587174531655262574817883733671021786560016192591483418562912114241159882758983520166280509815083952921701004510138842735282660580398991538207055146845934730397908999936874622480225162708552929166152348847992906537⟩,
  ⟨12183629044300339853849018230391005159166382161101059864601368889533332898915084556553647817591462323322720183860492934529751425493245868433512555257448531330301623709139612667542205279577744016271826352698147427148716889982393583718383040410717401795797149289969,
   5416595343408469360336270195834076678460262914831959745849428934544862784049052937817627186133307441074428983859989284314224725686655840314926668358409418171362454338536401932439994761061091164993443115237412594544903874932571458596093820150357782367787441770753,
   259217026481447548861709977637865870672355809661462165952166233113049423783690064102138569656469194280565134244728554107732971810800115237329552618253559460043772703836789625414487255899829493780191990826668224469526801040964470208776877575452016570807135482714,
   969863894160624863646457537597034433651991792970610853125454923793402032231274950037109161351321924329548998208968997528493520756308609967722328980689642110639097932882640217841102781672810299782132287665041939340188512120849609397922613639421342778155471489323,
   26,
   468601117088474609763423778091961736891014698503886917869283418828205111496734021405909531445825473973950776302326651328067362518962958115573391830684613983605540377826961025083071165342828671448460456342572121980311313587865540812006903183819565876710477842069⟩,
  ⟨1280389759894567015580847174850021123181954267692271482230822457969947487679885151132779402798504367020307986842083062982666107056510685656259057583188076488109922274221881943523112462759609983704147073265125003004160044817199953283754242979687433880256005253631298809,
   0,
   620762209187269610959441787282161378689453696174283105172099940073821277387867587052262599019000873607678340666871510327769540496450574473305090739142525574597723182716777268827167662159869272996699533348226975478794595521709764162544028024786870009709783001728937549,
   359091871712897310804042696005395586471595533562904201670345129597959079239611396875178994761677771060942031569195471531230295567605175422506406936713286119652741942069348498407739673179258106244707770639589144172578381545408576540930709098606550529880681879974536115,
   105091,
   12183629044300339853849018230391005159166382161101059864601368889533332898915084556553647817591462323322720183860492934529751425493245868433512555257448531330301623709139612667542205279577744016271826352698147427148716889982393583718383040410717401795797149289969⟩,
  ⟨45594138428633525980131067765354154565693964102131943160084808398664375246799063002167942504408122190090533565459471398086297385735732478380486189394978516079776902227459803039301387121448287849688598517599161146374480246170754626692400975322053036343889097659815091786474779419501,
   33226766950824131974990498218789113964315348700445659569398663668949631154839993592764548642787429541342439187713970810753514504117062279419709035163834911812883609801897021440688150770577638828591097821613582821599148877155314465856721797228716257747309885495552654586340815047526,
   38234002429037122181902803382925907557943041658291046926905539455286252230352702198484674290530795598766425212446232667597149391608992588732594115739443930628991899914785320315063875419304708020534429626692351065159643756131209269734560187313716700229917264948115010099718615684738,
   100961290154699781271543170048496660116967049757307659379841551759274002621384426548629710306537470804919531759708357232499412646945596080520394053211254901856666347179956038579831457941816015682348638312308851495370393581009561567844943344425285807622063583844754724111840032768,
   35609577533944,
   1280389759894567015580847174850021123181954267692271482230822457969947487679885151132779402798504367020307986842083062982666107056510685656259057583188076488109922274221881943523112462759609983704147073265125003004160044817199953283754242979687433880256005253631298809⟩,
  ⟨1272714780096876244209378625602095870546781313946911061370607341640317370639149044642515947068048322814187153946235684606180905225427236401512906992550568832477234629753024073080395046437732173791287889249441013482776630931472260234375958246827585022581183663066137935434610775279914149,
   386165392660303957669575801180016249346363483303323658547321654467718225442450632323577249923884563370049466364080077717448324234553829800794854613274831167105643650791194619651643084414483739831255979689533651404597105446334309018487707271346858269442822954274141385999130283189952491,
   489869766609885116721063804053250624352226345063134849478920112536440880098618122873319788583510654371833976743870889099211052862603486152270421856965040186875183608109183768695767329385878298104977394702474605783984370793292532811677478150187182391974612143743127328905307825490922754,
   210795252925420771961598007662423301414108415487741484387000192539027771167561314901188309588581371148863968269885287895574234413322216957086742089388117185164989351322412210341673371377249843599876288971149949454695018136728626181356757783690618907259245046440060601060987908760644837,
   27914,
   45594138428633525980131067765354154565693964102131943160084808398664375246799063002167942504408122190090533565459471398086297385735732478380486189394978516079776902227459803039301387121448287849688598517599161146374480246170754626692400975322053036343889097659815091786474779419501⟩,
  ⟨2852739270995944226345553814142073809995788443959443267619761531993105773592827017604413794715147593655087938084329437617370251826586133304535120575241646086090147326870863171847087564923741989551973553227301767471472199990068184769072968557947255403759900312514346023564087960195404731131937,
   2820513585806625165572924849463136021196514564675315463731987662344773476717829444282075517555007566681393567452418377674017764756846150036155984122945737522400994741318932962354557440790836319784407287224865341520016781667269890445320276714925406631557223274420330668121284477714571444059342,
   947733339029862824669207583502549791901078481958889210076567534683015401871688194940423218104413209789718340275792060922378580526777972929979735589753207590221269635871791920187103446028750665983756314432081414208947583055061352990281221164064306102783485905895573118543026515317201198150119,
   217246872743393836307201255425981578354914395147498278996800594356689059419051910515086427382060698229433025641732795377054045281157516337692227682633601343315549299467253998394568991160602192617647081430249558224715171939549645937130883063985785931595880867826266471697567011602704361444780,
   2241460,
   1272714780096876244209378625602095870546781313946911061370607341640317370639149044642515947068048322814187153946235684606180905225427236401512906992550568832477234629753024073080395046437732173791287889249441013482776630931472260234375958246827585022581183663066137935434610775279914149⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993743,
   667756170742533317775023284763078630894353843522123973758255312284348973791917481845524682756738059653999766148267071150517809737699545066602326273778173588110483742168324674392350253240928397405112082470645396435573809762304169301481777998055604940083622148530428079356082833507330471588981712151538,
   497986541882721798888982075343037241488560317142950186575968854715908909554709176025593797257174037582577263470688737483020890017077611855059318449717204102774028541355992904551532890512463206718800430802721089862777246025592165858214809155829095050545584196547867781320607857226354855814632763546238,
   188339877217258532971819614585782566272567514498136160389713164320081876919793818725707338437203234102711243078548592467453397000045378187676973661998457003350655955637410289363966289928011724324666446226707712779617470520737793445795595857110365609975976414591082320814977670858011201471655161165382,
   350540272,
   2852739270995944226345553814142073809995788443959443267619761531993105773592827017604413794715147593655087938084329437617370251826586133304535120575241646086090147326870863171847087564923741989551973553227301767471472199990068184769072968557947255403759900312514346023564087960195404731131937⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 6393`, smallest step first. -/
def chain6393 : List Step := [
  ⟨24175897158033637789573,
   0,
   20345522030552308647371,
   9066965040933963490917,
   78757,
   306968233401151393⟩,
  ⟨41819182934351587242102071607065328939241459,
   0,
   22779698369720062748645015953737189491636403,
   16400582887328689596934908993548661163046321,
   1729788254019565720921,
   24175897158033637789573⟩,
  ⟨488991706051373109621900823500935201918730807823,
   382448007878649674265988902572381891959023700502,
   341238204171302920076634895896317569556502328165,
   218866408648475691430751109474039742897812117592,
   11693,
   41819182934351587242102071607065328939241459⟩,
  ⟨5568780334091203973322216168674121404903108307405281143,
   0,
   721063437667441182490103695053826768912335325019583412,
   1504336075776807347497342551125431175821557016154570485,
   11388292,
   488991706051373109621900823500935201918730807823⟩,
  ⟨16036929629457550884135540797006495101066925151323228722746026827,
   0,
   554670452786218003079825195251643244797847296329430352689960493,
   5414962904469367384687466529938061102428147684935569416633122241,
   2879792103,
   5568780334091203973322216168674121404903108307405281143⟩,
  ⟨994658486407845678486738646852733877441826061086294669757774750470723,
   0,
   36351086253300857888766550892099539623503107270734865780940601366061,
   493849117082849087976405127408438538440591418815176786594053295334481,
   62023,
   16036929629457550884135540797006495101066925151323228722746026827⟩,
  ⟨25050322979087454864820370392218646696128375945573147162701892412375893570430931,
   22643718676210158657825883664948680643369817808836286789170494064339907116252471,
   3516090870893835277640423448399333322674963316490718015967742402062889000467343,
   5876142475793105585311638553286987625623549670170066514055514101798925751287003,
   25184848188,
   994658486407845678486738646852733877441826061086294669757774750470723⟩,
  ⟨150301937874524729188922222353311880176755110993303492888017140585207089282799651,
   150301937874524729188922222353311880176755110993303492888017140585207089132271651,
   137834210529425141748778664365720148184180128055946890895551996734654660100556344,
   66836297058795557016514387946462873674807593212820046990975278298621351866334632,
   6,
   25050322979087454864820370392218646696128375945573147162701892412375893570430931⟩,
  ⟨1145753926946570128478091934832631762265606799845100642179247508529129323672924792619991,
   986406870976087466878371370923912519970001774941671124889311392668891696242048981398439,
   1028201078509235438613655939232552264225350102262450027367649412501692491763704993116493,
   544362702606058686509291017512161614527592511108366717708636206002597970888077616172568,
   7623015,
   150301937874524729188922222353311880176755110993303492888017140585207089282799651⟩,
  ⟨7149440341926688593776098900207271569158699557069417624240572083487497516864655147704160828243,
   7149440341926688593776098900207271569158699557069417624240572083487497516864655147704109160368,
   981460693078502064746255717084937892323539565119741191789433843733534283744137228747067980687,
   2858904345401234258674453641458323346025293819185300744591240663745934161994274286782115281106,
   6239944,
   1145753926946570128478091934832631762265606799845100642179247508529129323672924792619991⟩,
  ⟨11803726004520962868324339284242205360681012968728428801483216315710216578696313714552105153638667,
   0,
   9104581384675907377078464112895443585602751014032196245243922172620803412801666589689767024943409,
   5733894886025800025478664949914118846789107897520514321178237528541012049082769489597509028014951,
   1651,
   7149440341926688593776098900207271569158699557069417624240572083487497516864655147704160828243⟩,
  ⟨29300282827488345439375692486220868186970232363157850349586762416099666003536979335545884535462581238473,
   0,
   27669848088431661849431543093703101776493025161200908382686383103686007841335682350636661906244880909292,
   14540012771236434442678123598642420426247204616089440821105843364120830986850414551401800794674141157296,
   2482291,
   11803726004520962868324339284242205360681012968728428801483216315710216578696313714552105153638667⟩,
  ⟨999549848376937416318862373474938697330302506836766906366723957200902578599451448819744031098825494594145841,
   943440533670015937296034909975358085022141257397540661253526241854461686968843363816530056076734277701126193,
   406402333843549348369372340240556769715541953675730376321877367575422224267174946842397598118004325190352931,
   263991255547164943202352991340218313787274472451564648794732221393070307330930362996491768284505000412080522,
   34114,
   29300282827488345439375692486220868186970232363157850349586762416099666003536979335545884535462581238473⟩,
  ⟨7916434799145344337245389997921514482855995854147193898408395415004675349032555855868101255647342515037256143233,
   5247009940626028370134941328383773647049083570758319243410731439903701000994114434261281318088915279606016892423,
   4913082747321746519388226471653487389866216417492415482632627547075087571687405873120090629634298995599946248525,
   642142661620126661669966811805217145557489707727184800305340221209594865511390237204134655968791315012718325441,
   7920,
   999549848376937416318862373474938697330302506836766906366723957200902578599451448819744031098825494594145841⟩,
  ⟨127795866542884214257751658676374451991166167806663139182244628853452402778432786249870128945560090141815679715959260328237003,
   62324336677346814134395203476185733254558158569867739952823039958875031787036286622865197217326193504412805724932536018782101,
   58437952621550858522777915043618685736834707016607238772731818457697118535372429730870263768886099064789872109790224463079502,
   58935383431359682357109005857493782152803864131010142531704199430718038988243640490260381166465594700216332039632713150348654,
   16143108581742,
   7916434799145344337245389997921514482855995854147193898408395415004675349032555855868101255647342515037256143233⟩,
  ⟨16499613274743755136436126665515315727180683602118453909551654660686479737676570245493236320178837603453158830915922053242656444088849,
   15090240073533262826409142755836512595378151450183460749287383317661228811196662786713103547314546409208065248921293090617661488113379,
   8303074331148512799444509425541057537548563161310152046464144414983658370253810633498391689077084172751426727261058336333574352945883,
   6081729769717295134110306723398827106223471617350341496022147631472881292590209142012411906163330983018426307127622625795505219363156,
   129109131,
   127795866542884214257751658676374451991166167806663139182244628853452402778432786249870128945560090141815679715959260328237003⟩,
  ⟨147809519002915605389607458775171167434057342693433113540941850986062399211199307290042159780255104328105460433919361445041364230630325100587577,
   147809519002915605389607458775171167434057342693433113540941850986062399211199307290042159780255104328105460433919361445041364230630324950059577,
   33355844218442058052982672732864363473211532507503108647277108566664736533143728678975383845353539169416915433161683928727358451069332681865958,
   19128991727433031901246911281888555231753777789006712190125650956382966584555385433483710629358421657004669471696919140786893485937280385169353,
   8958362632,
   16499613274743755136436126665515315727180683602118453909551654660686479737676570245493236320178837603453158830915922053242656444088849⟩,
  ⟨563860649092423390212561351978888690932925835702712079440600613362760133201966664482128475572156162282081923143537390979094055724614341140010969462697,
   0,
   351287359364200910453273128116744943954226720915196370905550261192541144047936768690240326771885770585012393418892630637783533970081058688229916671255,
   50113150204144657683702363747703299975145491990449013209276187628927282413991580609554774438483108498484051728815463551733096551744008021055418448356,
   3814779,
   147809519002915605389607458775171167434057342693433113540941850986062399211199307290042159780255104328105460433919361445041364230630325100587577⟩,
  ⟨1917126206914239526722708596728221549171947841389221070098042085433384452886768021639558949427845547708951553191136948735434803062939592802478471697626373,
   1917126206914239526722708596728221549171947841389221070098042085433384452886768021639558949427845547708951553191136948735434803062939592802478471697626372,
   1787805391390649472908005855276165312905605345177619651649262537287632474186061831912381630227055820406137562492394070228955589697397656511004408024208941,
   194346372021165877937407264046726700211625222873244344262764564293983120981282703403382758093685358701559815769689825948288941100669003590233952595043957,
   3400,
   563860649092423390212561351978888690932925835702712079440600613362760133201966664482128475572156162282081923143537390979094055724614341140010969462697⟩,
  ⟨13419883448399676687058960177097550844203634889724547490686294598033691170207228061166791589704157549488654391263867571272766826200452246919011874169558953,
   0,
   6429792375443680235338119298823365146719961442893144294464493800101967753720136897941701599393560747754081386309960767549417661094755014912764246786804159,
   3075069834359661255457521387051379497132774002995020016836164772326840127569482204096391222206124648154623927032126515685717984118941193813364231572890163,
   7,
   1917126206914239526722708596728221549171947841389221070098042085433384452886768021639558949427845547708951553191136948735434803062939592802478471697626373⟩,
  ⟨10112117563124841314028017507604510852149246221163412302795109617225635807694271773658428045206502576907107982308671778652628462184295566949164805593893767860306833,
   1174965628531513230726160520237255960530917748019993174714492955385397021085224874670175741304175001221281684682587226095181901269400187602363553036904131198532321,
   7352809965127708545876337999894677068070698037681595506717507639557596062237260992854120745546683049000125219642619797207036341317501271476300584403005518151191073,
   2551956555724154103583010823843740961416357131074986173586454980683709635952412858854422994810265430305049780290535516193317048016216990763708374000506961257213757,
   753517540,
   13419883448399676687058960177097550844203634889724547490686294598033691170207228061166791589704157549488654391263867571272766826200452246919011874169558953⟩,
  ⟨37019319902920245267315362608594759490546339860554520099876142875662748103652175057148351187846559742868568269609776233764535599300387565815210396844322138717836024381709453417,
   31214483911397471992465428970220559772148010149920990728453030747436660062630628834415670306754078023033946138460710955934676575519790096201587838421220761824686206626170694512,
   21515764778897069442959640966105935157005289315907614552262668197703372090570238248666992104468532027158075686552500930005237678796734752302962940187830893204915759407334030878,
   6800812322426531701802176359325002841276023496813472249844067593666707583258837712457334238761395629996403431235999382007811131238213671874832859251306699774550610646599563322,
   3660887017168,
   10112117563124841314028017507604510852149246221163412302795109617225635807694271773658428045206502576907107982308671778652628462184295566949164805593893767860306833⟩,
  ⟨15774783654992083674044224260862224698390077980399073768519521630606037210172575791877226857590107692888325662920075856341069387653178413748368994842517061224283240771068093521642809,
   15774783654992083674044224260862224698390077980399073768519521630606037210172575791877226857590107692888325662920075856341069387653178413748368994842517061224283240771068090130548025,
   11572444516274388805540392232190878715780400542701846572315122065966264927381687488118895585251376029417902307805402807220152599494556866715207080419547017468841564909444524913264184,
   1133700326013406212302100517191093545960860472671758316939209021144973047235920474776313997656923965047622164173737381081173052510313495415677760905470353058614723170199245357412993,
   426123,
   37019319902920245267315362608594759490546339860554520099876142875662748103652175057148351187846559742868568269609776233764535599300387565815210396844322138717836024381709453417⟩,
  ⟨85380766660071557811158966951404499122397074570074777250783417476432547600429657339934947031432569842945711386431462107096401832473905156997456394817331142218615246584133330079914160954746993,
   1,
   50578808360980122737150002761076576667075313191237336806580632123272679341385098352197872761962973945684147367306287137719935506861932586649242416088434636926628997524649384194142870861214029,
   35014242337524749871223848764752419358108674163637660093793844443464289070076134361197310022729649100512536604461428730037034124085057233055507468787597362116194020155158368356024883711008209,
   5412484160,
   15774783654992083674044224260862224698390077980399073768519521630606037210172575791877226857590107692888325662920075856341069387653178413748368994842517061224283240771068093521642809⟩,
  ⟨10825363242550420037662295258783455934470106589296594789552921974111183850821875292849735490441600561105715597433310783102955730385303632777519094312608760093073248634243141973113795928012917137407370453,
   1,
   10450131507712787407356192998806960958077240105526716255192887787512090977877226412687840389115659927153675973219755501903727065300394598801280692622676680278440826579792441277340811852992235298700199480,
   2760132960809299322963347543989230543354546180478849122783807525244348596150922716660633028977103820755725295418568605157792484946444182389631672629645343178704404511589432213178110481506322266068609006,
   126789248516,
   85380766660071557811158966951404499122397074570074777250783417476432547600429657339934947031432569842945711386431462107096401832473905156997456394817331142218615246584133330079914160954746993⟩,
  ⟨59279689116206100126238728837098204697158303682988153067591800730232842767100589103645151545658204672605825059248043294100395112526996971512565777940683624994233724350840319421671843063745121826532958506257,
   5577260343422259939102562376052915669841525006244803119114221706236055038773706191255117250039055738355772572608549548336497828248253551415664002311155562398413415319228839595639356083020849091996260197918,
   20157293088655080385709019074212659767411275210075179237927310300377932832523934926431217906076088617267806349151701685123004397966643583041620083145432558610569121221641798134983019739372683976440462351797,
   11529571410284969160915373980924317889141946450440054249920575716788706831805749203580169226627795817988469544483322240509932922888154075677313122576992533423841151442394950869555815596322514549972432147993,
   5476,
   10825363242550420037662295258783455934470106589296594789552921974111183850821875292849735490441600561105715597433310783102955730385303632777519094312608760093073248634243141973113795928012917137407370453⟩,
  ⟨24482511604993119352136595009721558539926379421074107216915413701586164062812543299805447588356838529786288913703771164085684023372021656315761625010523236742100059365241245093715171066472781152421412794922837,
   13678005201486908324911485508490775595681053194062811175929605599789202157629455241335839369771136799840906613815192352996670902194917075904509241065064724323450926114603842355310358878688207029049637232402420,
   6359301527465641283524425491905288574992310656972678506502550158107566207967703072432012040978934364933612892732264440785936544934310353628765123894543182439853689325633410296416860551556460617773586899085868,
   3875655497286651791172000274947931436585246014347442386606165796423109661072344361439009955195901298160945568728420565567372034490937848051557256365726005496966551302778651637590608062079364758256545826593797,
   413,
   59279689116206100126238728837098204697158303682988153067591800730232842767100589103645151545658204672605825059248043294100395112526996971512565777940683624994233724350840319421671843063745121826532958506257⟩,
  ⟨7823949681142466130720348077041747627279892850730915665631309502856995208045192899948726302153959959479393578418977650815741096322507721413092332047321815410074005997162407886332309800266413483898927685417415084453,
   0,
   5782200689659843310227233559598697422491376455982685514426582696498400509401832379569920829126163696615446528913306108967292500098036792691263284407491951595187640327978237508064414249803066901808520065523886942226,
   474468437456196953844923965283768734320775646806859799117030281157335021741321007304932121309301352089196020763334893498103644368738246757679602407825602653885264697430932809028283263722211862949282773508286058980,
   319573,
   24482511604993119352136595009721558539926379421074107216915413701586164062812543299805447588356838529786288913703771164085684023372021656315761625010523236742100059365241245093715171066472781152421412794922837⟩,
  ⟨31295798724569864522881392308166990509119571402923662662525238011427980832180771599794905208615839837917574056475755380453737977132912174930960212704955007789677751439917966481326182075146668720948029810280738929519,
   0,
   31222599869389555120009042549291231668416546925764244677758393634595297021635848036071272675758245924707949970890384169802099819906676926780472622863387292675833065054052810348645882131416257253349315897081302692788,
   7871457605716740726857645578342853067569392275680965791070580801491361274976606379148268622504937365905145928187838447888503103143411962398859757657582265940944111942672997145013484833483335765863460288059488526776,
   4,
   7823949681142466130720348077041747627279892850730915665631309502856995208045192899948726302153959959479393578418977650815741096322507721413092332047321815410074005997162407886332309800266413483898927685417415084453⟩,
  ⟨8586367038732481019913930593728788607950366675638093717981142792508575700141451258754413054219246451298477857961196271310025489678187384182790534282524127337181824231410167742112016986981770986338771488505850266244288469721,
   3515229066464400934135462708326885962587983385120010038080851354718788887855371142899495926344747680739442051915153894406525035045511172464847972930712835871976540917833286124460472074051119189756420161209307647818667133096,
   6802658866855624477632560700690362252658005416218112260335916069895250391216181650743129404463289911748040484598284206777816592065108061083817125680562712454517427344729116031222680291384815879305219158706987417699412163179,
   1087557834325425724779139810197429715051102183448614796117308452607635726370595725048411061535358126376678575421397552943830542251761759752440095698394151251911887837048285981827554305592585488582106436384576556856777843155,
   274361652,
   31295798724569864522881392308166990509119571402923662662525238011427980832180771599794905208615839837917574056475755380453737977132912174930960212704955007789677751439917966481326182075146668720948029810280738929519⟩,
  ⟨73651855886245399753138942806660793433625324555890344290834515575754764612726690140300772953377541300130669228041104060753652442186335637148416912664713812234026194550647001756786715290206518243261691339498314652103427788129383696253,
   69130596632469638391633035960809233345209406176742221811123714049596544239499173590933697486194593081812992331719734941372222191688116931007248766339298185811340245141784830576575485733504495542762147258074751612695701802530887097127,
   4451991368642350771432534261266657627723926706334168421777028307020117482605541679632514539992611771013555263115241600578068740240109851886323034355950255162711571704120854182723194627307292705978962020531278064937026237289885730251,
   25384073403370360291480041869098815526446505563295411297240566733366173952578028163025325344781470099342952902111955419254643326982758821588621206671685681197021655967254591063683187814324587215529738705749700834763884987892031289895,
   8577767006,
   8586367038732481019913930593728788607950366675638093717981142792508575700141451258754413054219246451298477857961196271310025489678187384182790534282524127337181824231410167742112016986981770986338771488505850266244288469721⟩,
  ⟨5475553688005938712989428216503832228615214049945481665564842700644706766582107615584182783237202518480763437808796269190835322361828120973949393044064076728937473314163220821804647403160349994846401940299378994538927757791387387796781536623,
   1235924995837943596869802887986294465137891069453898025323787570326348618168305896630433493108692353064966165215972150264499196754213812424945417484490309791329717277831904702086992039615527810097587082746460484980030484467707008413552365862,
   1274299500928149621147865878491620334181161969874269642927850613545050214505887398211439192805533375016454167786778466505976952116707857430112007482101113168627736795216124950886438144393759733359684198933121366280788302996477447200307182609,
   1179122578873932838849270363409298407150106908460278537836586774022735782341583308019753774100390144009711302037732083634588164006908046947995596641274996634868065886391582665942316196614301670365993426535735118403850348494918260979310151419,
   74343730,
   73651855886245399753138942806660793433625324555890344290834515575754764612726690140300772953377541300130669228041104060753652442186335637148416912664713812234026194550647001756786715290206518243261691339498314652103427788129383696253⟩,
  ⟨4750426113103312249228238237792229726579701253311201528594090581798328249483639104052369457253099788958355935739777379261896712689518957745809965210510352279243947814620284016838957668196541878596303282306418980256316453852422263013656308473435283,
   863303775179240866516045907420515266197503368358884899000783466978344254345928408764036588757096920813534436327464233143861244328888435702493830744579465534290784445745532552157908131208096425737014807366501515684495393765337635613004868434069357,
   3545317428134001334210384298355456485605400121489415413894945941329426214633358056722078401302361615641680736268975702621493132092528426523789980888574951360057802317823483907879835124269329677888951917134165253177502352558755672069055408569249317,
   2192036102080214809249248261681126446606479898006098197687924703137302700340359099012624397111322680470845196359337614697387420688520943785825372582681461716950077831325755401154681767999073853224124894956708379358218122679952437455990190831135211,
   867570,
   5475553688005938712989428216503832228615214049945481665564842700644706766582107615584182783237202518480763437808796269190835322361828120973949393044064076728937473314163220821804647403160349994846401940299378994538927757791387387796781536623⟩,
  ⟨9500852226206624498456476475584459453159402506622403057188181163596656498967278208104738914506199577916711871479554758523788113165388659416404083547629796082590836684595205788268275852379241159481497324282546454382301236555374430974749898007921411,
   5415561357181537561944789386675604193269547725179579577583532815831463693956862127632293825397481253786532774488867249666221249403678274759709859504133209264337331513806821543249300739624252860734090771743681165578479501535691157369625995308866952,
   6746220174857027238147726993994472606554224343663673413446819759660920321943192494620736598334231043339768627261586873828216379707340169932756151770643365132867770760191101903631217577132554374073363305272261559331400458022342716472040804115622355,
   3461407037891551750181447873009777300861715366057248799773995193892399446108988278199703228634168012243930028503932422826409319673754448691688860893753858988028028420057803102264475006670315162679926545238173050348405401742579865037008901310603606,
   2,
   4750426113103312249228238237792229726579701253311201528594090581798328249483639104052369457253099788958355935739777379261896712689518957745809965210510352279243947814620284016838957668196541878596303282306418980256316453852422263013656308473435283⟩,
  ⟨703053563887064006261280802716774415074342626087551203828868217924988984267079620121542574934544262566258761777615572576001797957964839350351325366363587491826293243313003235233781023295127657406582932307061167949169106676416884315083054950527362843627,
   0,
   254918200239316149021645003467097971103269732926606901583274289005351235750790203561393763980224528369740091986337315016814637615529831930016770622389903960739495131182447393894037705523393666498167803323744809451391988235698811922390475020694962290630,
   55098220864742413432947720362953512498608574087105065370455678967993588810465779622416881819488950285794152115115228533133469236463780579940517312825094249214181228705356785279142197096126872793527508551977438830362102027809235600498971398708768670472,
   73999,
   9500852226206624498456476475584459453159402506622403057188181163596656498967278208104738914506199577916711871479554758523788113165388659416404083547629796082590836684595205788268275852379241159481497324282546454382301236555374430974749898007921411⟩,
  ⟨9803689783167761080457620866003474204271329157661877002426066351200957103392056826430456509735182096354244114079366436531747577951606231822245567312518835362613230566398077665396726722049350334678909578010083847119822738170563755675493496429524331884893332150189443,
   4013542504558474744285521187491919333259891128479181327281601270151596775229247150995180504417525966128486340087704705971034963705027802295687174913076553963173016588875106011547374532305805324686739115606577999399788572689731942269245974476132266544429064758534657,
   3108830428477515640273100963907598072089364798229654792004378096325318135863660467303674735153511644173999381967224551381990836920444535352575742910188481533338379985169252522096601243120783019755496437584711268539547654395470682722295591418793497938696569166183142,
   3651848997114163820996546782602434095474163337689878936044978592411697985423910143791977822643520614480296602739816887887598718961325266939881623742535734637850144597494233302658567172469380028581091464788661648454960873504300151245646451875012211293300356477883248,
   13944442197213,
   703053563887064006261280802716774415074342626087551203828868217924988984267079620121542574934544262566258761777615572576001797957964839350351325366363587491826293243313003235233781023295127657406582932307061167949169106676416884315083054950527362843627⟩,
  ⟨431362350459381487540135318104152864987938482937122588106746919452842112549250500362940086428348012239586741019492123207396893429870697164855968047836092148816100308727842125030614116771738366280772947563946571149885296452020365543746921513709403445861052331951043683,
   247904109105646172840945302227193121084234166444485406688101072942447829890807575750973285798606304673032622763439981150390877770028090116327683910083924969398720116085628201817282849895361467302443145086381767193049660662573092463739087135836327926638674644872112743,
   294256660189494107597766487286733193876681507878540974909997711307068256042555054669090378352651372745309246054681087483084325627444058209501106337106353272225029283144638291577717271832310132714931977943562479751936830928287773338075956485775104205852601722252643206,
   87203285460386890649930068970999504124219591252777108069725927971043126807643907216944353914368214162599927355743978766634593321171129764405278677599131147439309733381537890216023420671593135521857760743223913798522363676324800002651698126777639186210482748863244723,
   44,
   9803689783167761080457620866003474204271329157661877002426066351200957103392056826430456509735182096354244114079366436531747577951606231822245567312518835362613230566398077665396726722049350334678909578010083847119822738170563755675493496429524331884893332150189443⟩,
  ⟨3968703495237555410350296016894638155012249731181634628981815201631124268020437033245192321382365299765435581325445098729561040300319369113188095590465915489141395075018301551575934010358651291833881906760760599424806387210309153880699424076462603670591880685541742595388682145881,
   687139309314682743688081750951751915489088323400096677411888576881794112595078028450568018351860358148049615851466846333325934588490156886665339049984321930423606337112610009410174273153843785425276520588136814903371977222456417611902554165769026161876522656154830387553174336536,
   3183210267578585060616181273009263652816629628079483552647907488339191469284667778554039407216516272038521611579551139849890965120003059965242435109841219672323024591654383708058571491170717466978721887247484285616050756880735412681696073196226855763686738847941297855008823793802,
   752045023708760111563373994624061703362780683189946566020021759469645612216332323056413957211100880751487660619449428000821066162034644362185216599918305682600789697223040534723313509533644629184905031862266794794306467449583357891652333830270267005073988886541443993144358012297,
   9200393801200,
   431362350459381487540135318104152864987938482937122588106746919452842112549250500362940086428348012239586741019492123207396893429870697164855968047836092148816100308727842125030614116771738366280772947563946571149885296452020365543746921513709403445861052331951043683⟩,
  ⟨2542073475181557576539237052288497834065917499774784256909798415900915155625662740005313574826584304634681263227221770769661389042877792284018126754976338123218532934677030736447491859015482828107304689478014172270059888182694260686862495250235148089990105680587368367149098051673885728737,
   2351566557729261894792553181923045463365352191569487537105604459936941762879778776411814501106076969598393891342021089337541925417118866792974410789956169752616201107087139731210306699805668954012452452054050908653864364218682694225033842902313092805290059484241190558458448779186441716950,
   132091997619515148222202041848291745321487158988757031917773764135135211174656625343089608795047472129771417501253325329346535587049856730924744244299605606653757077455380702702871395088277383343434469074804724175391017912290777333001683633775420685899654642080658041907839636819295944189,
   464797213390971702476155121734205721993195292511827125165493740099892258587137796860080695556571220054216157195852367174246567877703216528093556527419303856668845483382717912041457745625345719291522717530721454877120640834391875149838449657240521438277409691764377168073225684426437181831,
   640529956,
   3968703495237555410350296016894638155012249731181634628981815201631124268020437033245192321382365299765435581325445098729561040300319369113188095590465915489141395075018301551575934010358651291833881906760760599424806387210309153880699424076462603670591880685541742595388682145881⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993607,
   0,
   878744402281876558286825775761602656718922135562603753185731301086543291636976478663699672928892206040708362987802057574689452707697041866883535521503319248885530569283851460042707892469043853916707011542717992418021821037899978811900815517688548704987722871785146956452310709452225237684442121485419,
   2976407653678227068629111942535992477236646071200023227282400982143564929424078649879518852021323381488563696582331986494300382259470534254773215571359124176292193060184014292466857030563845032908854765554972910550740657411438859811779232879614460314517956805897511624972226823844908340078162726083,
   393379660251,
   2542073475181557576539237052288497834065917499774784256909798415900915155625662740005313574826584304634681263227221770769661389042877792284018126754976338123218532934677030736447491859015482828107304689478014172270059888182694260686862495250235148089990105680587368367149098051673885728737⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 6411`, smallest step first. -/
def chain6411 : List Step := [
  ⟨1923526265425782005341,
   0,
   1383761318835721178559,
   71239429652055393468,
   26067157,
   73791179663713⟩,
  ⟨1760875774735026546540590837909479,
   0,
   135063481687683275870970240049048,
   498892060448647695964800287778475,
   915441502612,
   1923526265425782005341⟩,
  ⟨6554154284266610125094607000496351967680633,
   0,
   1311572633494952485330734287474454074569652,
   1022935653694276324933876768453310224708187,
   3722099184,
   1760875774735026546540590837909479⟩,
  ⟨138921854209315068211504731377653860331311712237,
   0,
   132184873099440464235325424583817734339864866093,
   5919209252074296940705279550473756628693074690,
   21196,
   6554154284266610125094607000496351967680633⟩,
  ⟨7605945573053429707107059930429533860271021331334800530177,
   0,
   5294043521662329006786410344994209817409809876107691113981,
   916037520199023333420028277001802679822503863579328418965,
   54749813241,
   138921854209315068211504731377653860331311712237⟩,
  ⟨355600773376966999096376372927375782738640588975824092123564139,
   0,
   235109753368318201254337626809703057506380360044686498402795038,
   7094005820506692771243391709289177938267289823609945795775238,
   46753,
   7605945573053429707107059930429533860271021331334800530177⟩,
  ⟨294437440356128675251799636783868182706367916453492306610726092359,
   294437440356128675251799636783868182706367851451780324553630924359,
   92472437925223433292380374182687862325281397212303551519320482035,
   86590662982715737707154633958902314338213105255889836106676569650,
   828,
   355600773376966999096376372927375782738640588975824092123564139⟩,
  ⟨1356623947412275587394618509462300691627330438589743326140234181867880095954499,
   0,
   778534652171935107907125416083316306254499047927336074286649792954873689057840,
   302168132273886586290847332430384971223272306731206513372734123344722386074455,
   4607511686596,
   294437440356128675251799636783868182706367916453492306610726092359⟩,
  ⟨383924577117673991232677038177831095730522825228440101096690201060696038298942503,
   0,
   168249527542571654967069713859730087940163528176564334756029359583694217476967248,
   32263100701588214644051009677878947795866723674504591734560074173553785638622903,
   283,
   1356623947412275587394618509462300691627330438589743326140234181867880095954499⟩,
  ⟨1535698308470695964930708152711324382922163771991628303060871581164427948297541237,
   206777679108328028700194019213312000,
   1322793360635481835128039398379307042911650782619691994911336355281634183188774913,
   260410750922054083804301667554849995283961377975869729336857890485149098248656157,
   4,
   383924577117673991232677038177831095730522825228440101096690201060696038298942503⟩,
  ⟨23071476002505917999466492881893877321341300759711094896342833767810331925789655822470183,
   0,
   9462368041519832360851024936884956411174923666702611168248191414549807668030968388470898,
   2357647788379979633960216559413672008871676134781287394856044626091503807635956531588832,
   15023443,
   1535698308470695964930708152711324382922163771991628303060871581164427948297541237⟩,
  ⟨3068506308333287093929043553291885683738392999717578799230336025528574525144026361708068843,
   0,
   3013858054790381969051378134888609011582365113913129101265660109806899286252751667559135747,
   1487244598147354811910924550410503799660336901971345535800697359137297318582690145330570932,
   133,
   23071476002505917999466492881893877321341300759711094896342833767810331925789655822470183⟩,
  ⟨17213574154277694922237076781358457825057059489922093868158831087050657902210470845304832006562948184543297,
   8519053683335908919429956013051804098100361497250055661229495287978348641868349952127567930017925149603577,
   9370961660175049352662154203685204506198733284497208530140129234920758338894247659448892425442651979608397,
   5478185737216830341469698302506888584928526473317069220207514708469825996997603999502252985585992158335945,
   5609756808232716,
   3068506308333287093929043553291885683738392999717578799230336025528574525144026361708068843⟩,
  ⟨144387460006081305007724600042034744236578615001466523388714953757101186841724548075189483371257112342348811617,
   57199219564110653375510392828009210156138610283711154791642251733553588138616215372300235146193232549088037499,
   70188627546714809101043541863871333592768406240629432759231630789493837003287528395773583092097440516182193076,
   18063276974428538235524125874022434431354759511262027231447583564150171387904664218208482780723324211512108146,
   8388,
   17213574154277694922237076781358457825057059489922093868158831087050657902210470845304832006562948184543297⟩,
  ⟨10702932945306836462599400960196945072470027964588561149240729395922855220668798719486550454527305398755002543167842089363,
   10702932945306836462599400960196945072470027964588561149240729395922855220668798719486550454527305398752654265212282665363,
   340115585444390327987359228225303456197976807729679875883110184817771098977855708881904544841785289472324547843120119540,
   4846575839199042943451266635823833237213267964215635679765473705520102426703879220052025138673581694627206226693800003234,
   74126471543,
   144387460006081305007724600042034744236578615001466523388714953757101186841724548075189483371257112342348811617⟩,
  ⟨256870390687364075102385623044726681739280671150125467581777477527326539612017598488061251852658063398500617488853647322489,
   256870390687364075102385623044726681739280671150125467581777477527326539612017598488061251852658063398500617488853496794489,
   235484425320606483069883488991365170938616566150616738117858909193078036694694373199497245741075806918402670474298339165752,
   32598383755256693211744291303346546488452724839186595282524316071060005734231044919963014906118668561956707023851191583381,
   24,
   10702932945306836462599400960196945072470027964588561149240729395922855220668798719486550454527305398755002543167842089363⟩,
  ⟨27426565354471237026831917743731557262666475820041196424641544821090726265217577370597369031237597564693878522780053491427204081,
   27426565354471237026831917743731557262666475820041196424641544821090726265217577370597369031237597564693878522780053491375536206,
   15836857473640583658967954359387138314214761231576707541038021515197240937431865484804493971879660992600030422958132184223859419,
   3831010654006245493987066787734524252389804457160198217128138615831421920239647981816923704859058753622486804372389237954662935,
   106772,
   256870390687364075102385623044726681739280671150125467581777477527326539612017598488061251852658063398500617488853647322489⟩,
  ⟨1962975086721767962072991951145132426231296093802305822429284089322691099532556824584293138061307814656994665142642127702148526064342408003117,
   671323665312396323472687843753528517991390229911385368453179257295082420119653408714180568992325198546805511140641297102453102595796612818046,
   1782909042291636625173298418613585785156640709182760694285172313602435439243043075138793431558391147981134505729745905789649680619316521608704,
   579757624196895831165696815043995313832369014928416505495962257599136360106895700875377140534881372148185815658614489336328960206107670842665,
   71572034680666,
   27426565354471237026831917743731557262666475820041196424641544821090726265217577370597369031237597564693878522780053491427204081⟩,
  ⟨4227041073749777828738494417475797820192828293020444728792684937388313654878615988248506048109327152700620160084803026859133849448355965346786440245421,
   4227041073749777828738494417475797820192828293020444728792684937388313654878615988248506048109327152700620160084802820081454741120327265152767226933421,
   340593417111351961474520937628834201266881669536985258420959633052437351977908394378038422616712209059811493691043110157685884858728800561605927581548,
   123406107056780524721238534572570864397874867161605583452112413295148567140502779180595376172325384360209638950919334373182650479000112152927400287700,
   2153384983,
   1962975086721767962072991951145132426231296093802305822429284089322691099532556824584293138061307814656994665142642127702148526064342408003117⟩,
  ⟨57219392219306752576052574544094146902614062502410766316638925167176156449028255078635070130988274883110090279723419271004762829650282259919679596713281571233,
   57219392219306752576052574544094146902614062502410766316638925167176156449028255078635070130988274883110090279723419271004762829650282194917967614656186403233,
   51287818700963142711910725423767266691314542587586477738161156178053843788848196295621727322462598739601455548152594601449244382925985067000825449060086955827,
   27756685235726603654597045539330633675669354788253157948421936013888456083060004455063487982617586915942678932805398322673157515665229978134295874988566357168,
   13536512,
   4227041073749777828738494417475797820192828293020444728792684937388313654878615988248506048109327152700620160084803026859133849448355965346786440245421⟩,
  ⟨31902958228835576432540993199932412076286983618531634813673615921584901908937948749869082297030523558148115673735679865992773404042531085257914756996475340353857529,
   26809509574631739608945448062908103074993771454969254214404748760785358960271375457172773189588308717441500152521205818037307455476825771024522187305012977897695231,
   14462148533321035408088576174279169361883693359224382024020155791033311007102427165204461279794815397308164884227649913217447767412671583796865308155364832622213352,
   375142306027606713934303438117265507071215196072974722910634764774864960784248722770421573729208286775046907905001085878541018170658891112584028284936055860764413,
   557555,
   57219392219306752576052574544094146902614062502410766316638925167176156449028255078635070130988274883110090279723419271004762829650282259919679596713281571233⟩,
  ⟨8937486135975371395270629080988265513523493312797163366511408805968323930181330590486327813639258206627909482565079801666859344405566850531281185688825291436707852704643,
   8937486135975371395270629080988265513523493312797163366511408805968323930181330590486327813639258206627909482565079801666859344405566850531281185688825291436707702176643,
   1723009262952899420020020468025438315566451845745439488808094194301974011561584831193580143661899058359088694923592661397061666467431214315082622792011537918975282068075,
   651054539537542458933803212204597783906667046469623404396078467567375129180152983954639830950105799872078910774664331275938740545291531717541283949495667051694192750264,
   280146,
   31902958228835576432540993199932412076286983618531634813673615921584901908937948749869082297030523558148115673735679865992773404042531085257914756996475340353857529⟩,
  ⟨9609628409749526053342181735347321965220191728774011907902661575438969625361980076286288877482298693031037527419578308889876339812705049970731785810169932730546671890869211397635233,
   4739680795626143888790230680003890339482057867897821896857547646761699792015949890101805140059161465167787933094942664992401252346706698271047999936608980766244122125834068546060506,
   3643599572125357557741028756363356820910274908693338839330350424019981197567819280634627120297381938590096919500385397209813750509581432175407905968268374100998395469513850269039503,
   3296578620958494746590890098327917681744027479170358413868488150859453037243087709820921071192001670704536884964862880719976249034391215534732531764630343938090449367535747109564469,
   1075204846592,
   8937486135975371395270629080988265513523493312797163366511408805968323930181330590486327813639258206627909482565079801666859344405566850531281185688825291436707852704643⟩,
  ⟨47654178332657291599242557574176556532724200409429800720121773186101400615480918742861333024434289648000734943858267712629979008062334932879829783652452998232455983076377921268872843716864017,
   0,
   5184631417518467080040524979697775102757695095629609680003527329875748807056171199137583953612528346109187778292122918398812391859938246211192346483672347207551366110739843491802275759914263,
   1383447555901735724032684441077769380114582541690567853651267523588827270517033882243468541873562630171812061997365196435645888908858932257492153528223517648509750679336363596961194650890224,
   4959003231,
   9609628409749526053342181735347321965220191728774011907902661575438969625361980076286288877482298693031037527419578308889876339812705049970731785810169932730546671890869211397635233⟩,
  ⟨37027296564474715572611467235135184425926703718126955159534617765600788278228673863203255759985441397707424146595942251210811129835663709855333263026154375450317820961686985275044402030693015179,
   0,
   26490778130723367526560482261644406146506072797942086735454804530244675420224054904565920151403106828791291753325280941499934429347092719343644619254626967041779406368460062283821740158891762900,
   12829252229839480435558566315854026835689973814593257091274769619924620780804787531389903025977377224949574252404940172929491476636505794063179106197740306792086332072871502739431057361791624277,
   777,
   47654178332657291599242557574176556532724200409429800720121773186101400615480918742861333024434289648000734943858267712629979008062334932879829783652452998232455983076377921268872843716864017⟩,
  ⟨198873609847793697340496190519911075551652325670059876161860432019041833842366207319264686686881805741394360210712969365777768852470116810562103369744762266268090859437339601156164725924766514936242627,
   14392941325130012814854078786968633592410505755417011562757420135717110690250827765199278197205032461530259088682846202906393178321686093510522074747003534949163627373066043678321717918588043434297076,
   96204298854256894832213278943916381173015268548296755432556369613716936062309240766606887928864216037165773244912166575653088114218808760968275045610959243545794338009258841696731987887866176361202049,
   70601087131738467079424985245754482297107565215457997666502480605762635509585605733001870652883113968491916594401932297896699825584688824528807511363841393203918755192384571990747353655133639968712271,
   5371000,
   37027296564474715572611467235135184425926703718126955159534617765600788278228673863203255759985441397707424146595942251210811129835663709855333263026154375450317820961686985275044402030693015179⟩,
  ⟨97086835794859428463962342776777013142232996052243870910550589209913271090977336819296020695997466135743703730490468596220075984073418785205094704598353576243775082295105758354109551745961496366308204053491987,
   13280414949819681450705158958827392997778240022160095181432720613330544243955432170961887711707464661186064071511974834961747034220535740654884345558651216222361479660266797497340943002741142030164214041951827,
   3624107139738997442379683604738004428628352597330360887409052063904458573125763605610217387583538358858269394549926112951724623931246095184320470648339838428223006680525480594521107087474971056954082496105539,
   30258458591041056745430412465798356923485590518007497692170740012709261374048747064103007794444352687192547216912884518927186854920847183742034601587543825140145223392305037904261047670949623014347562048893971,
   488183605,
   198873609847793697340496190519911075551652325670059876161860432019041833842366207319264686686881805741394360210712969365777768852470116810562103369744762266268090859437339601156164725924766514936242627⟩,
  ⟨97960617317013163320138003861768006260513093016714065748745544512802490530796132850669684882261443330965398564292245401808570418525067328918750240787744316843356863726386889313727569180094763140734139335964986783,
   95794360410353397902507683060255870869165268666892884969252141359252162105323394960058687248735628313328553545268769922744680358386058091827097998121161997228996891538560361329949702172258866719293780945909625883,
   77360863379323325961049438828409435762261717574549201126014542478960727825673624667955962623206794888319877314174354096086296734005809021158560967552405266761177999600198448522354496244592239650114327566263659653,
   14525030814934295503720625993900135404359218623042212501043153392215192672139873643366314030514236014077095187109630814543256264489506724043812079910245468119141483885332945311745084444947442898382093659628047764,
   1009,
   97086835794859428463962342776777013142232996052243870910550589209913271090977336819296020695997466135743703730490468596220075984073418785205094704598353576243775082295105758354109551745961496366308204053491987⟩,
  ⟨31820792224628678374188728139427755893618119287351771762329387087954915005344834824215160414517190290805817829487686240775285452918834235175918700752263244366803410187067112623286831926675531133034591405530901648759406491,
   31820792224628678374188728139427755893618119287351771762329387087954915005344834824215160414517190290805817829487686240775285452918834235175918700752263244366803410187067112623286831926675531133034591405530901645368311707,
   24518412196295962819625462774526901745366415409153541122088933211037312243713282200530720342993393314202063496116200425508528843045939983482933223708893200562362288338620322114112477610093991446480618096606767577910281784,
   8169092527238555900863038346157158104268946493529410233075401964654662530286020575148797907340498294167703355278266315163429505287074852847555054891136944013782591777815625228735314755363733707905525063818917736435462137,
   324832500,
   97960617317013163320138003861768006260513093016714065748745544512802490530796132850669684882261443330965398564292245401808570418525067328918750240787744316843356863726386889313727569180094763140734139335964986783⟩,
  ⟨1257727637897399516119795931251767019632298407629044698180404766976357997911322889493756828197026219921236795264467366707854182678176456897332151639357209438427038926043705790395210150707921606617906453800965256182235640263591309331384017,
   801639856350573764652970638495162987840333229551486504221586898515730066028941654926867901393007311799591017713802380316313401251312640877755796833919451936793251292942685021718930422305203321970752742047055098733219655408539653483205938,
   797026287975620549527013388028396303241790859647933032307520380294812382416431960718109796450655500539961812401379802035311654057114362208054835994531833721897811142029308842418251098577399159579878449386694325568058438290851374401478234,
   382045509646942755043444996335427601750044638949164696381849213518409128151300282207474161074446915417460118256695844062247968290548973280993381511050916115294175384015887170353172869761990916516572289390475537434092932735859600960044410,
   39525340193257119,
   31820792224628678374188728139427755893618119287351771762329387087954915005344834824215160414517190290805817829487686240775285452918834235175918700752263244366803410187067112623286831926675531133034591405530901648759406491⟩,
  ⟨33958646223229786935234490143797709530072057005984206850870928708361665943605718016331434361319707937873393472140618901102227420656088284834315905897520141828902633108324754135491995079649087572406876738415580383761060536850460947332075459,
   2299869985230950324860355127469436082534826131476332989603603258365537902597406518940333824205319085951277452442154813961055667619687028871363466073256983077930543027291906942723216520305512203784216235598887431018419018362684922802001736,
   25504856473669959326272709422452304931840004875420699372366580207879282984166213152447300122746147858895507840860128447299179581725167560622099797249171493415553305864263784438130852584778171929070039822657949130184986561151187567857262170,
   5621916355359245337558870887004031343565745804889091723611243615721884565182838335240711672719858254093955235259999395421516512770194284015340015016071531539676708699216220579338371673557824618753448248783435636953640368518587041645351914,
   27,
   1257727637897399516119795931251767019632298407629044698180404766976357997911322889493756828197026219921236795264467366707854182678176456897332151639357209438427038926043705790395210150707921606617906453800965256182235640263591309331384017⟩,
  ⟨92396860864107053287469090141498262141369829585032833092238915678566331833624497308320692452679485995115778723827049463006815295871593255619914018309108836815569954735682819751034864502419648298623668214509760812133695854731459045206020200586529792863,
   29847488272927805912662709416405132147327354268043549580639320447516685751704539257987365886903562758912520518537608030096273634884868470238047387421389789196097715078061840473865794546826976736502057476103408265638024433962648283421045286316292905522,
   52706890087741364812920021012637613550740805081017326699481506138766134554531509890255807681547515750028106898068472810960088999316366129403479212147383708715184317487439096084159995256061433022714195749662098730170584600530889030329638400831224266070,
   43581899235987715596100392425045031449072911445470202674270603982634479663204161657035487317039221060986474678679648331248509723071882090867566466899651932652825628494226786601590518590275620356719407282274447627348334563531030797069429017776196034488,
   2720864084414,
   33958646223229786935234490143797709530072057005984206850870928708361665943605718016331434361319707937873393472140618901102227420656088284834315905897520141828902633108324754135491995079649087572406876738415580383761060536850460947332075459⟩,
  ⟨12572784378247545119273314330973441877234448041796722248341059076434105845303422145857379049643101708124297964215058432613950178991288330918735345038601314219802732997373953993994360586034565299619886642274703455635483782209357118979710418418553914862019092952982228599,
   3084630073081121512910506193091027116975462486890933268933349895998578467179501540067140686752182538631282464735720891735251044895481718277018391930414714504579861548843792251762182646836222132667034377402692851769472066638672961527439681591896157781458413494885481898,
   4617511361226959759976183427664720148737659453718385691775825940232616235723727919523367597733276294390935369798704642645095810218983716688921138679567095668429794571132926058681264180481553815290845978069936864542089429188710920921346367698111504278859951048485224390,
   3670838935223872573516096868991267274663575449503384355579295800844081880474642106428173842919169782708995436452545547511428120492276310669989648919606076158196831252714070516320497476443724493790950270989595443635927104249285470678731556055032282759716223349745251353,
   136073717880296860,
   92396860864107053287469090141498262141369829585032833092238915678566331833624497308320692452679485995115778723827049463006815295871593255619914018309108836815569954735682819751034864502419648298623668214509760812133695854731459045206020200586529792863⟩,
  ⟨41704076656059646131171014915610878388089190968016229258414273049240846298141594898874676596214764083068793838876919401681664111116251289230974275754349987363205600724677337391410023482419507454357444903018646162198158220959199251648397032281808410217784164304922384180570751,
   41704076656059646131171014915610878388089190968016229258414273049240846298141594898874676596214764083068793838876919401681664111116251289230974275754349987363205600724677337391410023482419507454357444903018646162198158220959199251648397032281808410217784161956644428621146751,
   27845068122583331985945424920494938436261422981446130525534844614769251138707365114575677451951596481573542536667296035817468630904405061429552785903736446207207406874315177666341517330351658752010477314491995907528267299575817005174724147475020511089010271379634077388933301,
   14637159953960716819763986767767633506422251073895866822362196150060052006481038025634990764315081269485260114728748632261224252234053227745806901724507240488128899147730582715779773389833464736790623109155422693474675505714078458075839212727145168924257293263568410135745247,
   3317012,
   12572784378247545119273314330973441877234448041796722248341059076434105845303422145857379049643101708124297964215058432613950178991288330918735345038601314219802732997373953993994360586034565299619886642274703455635483782209357118979710418418553914862019092952982228599⟩,
  ⟨3110482960067539340385737089521258926107115162992068421169085908439508105070375350576075574799631194813918920743739293606570688785228044929310925169994523221686777210236082254465218548207853508259389278761881850930683367985817642114528177338779758912644958118978252967677711853955253,
   282363878067679199486134957814288337144308804665022665560262679381628743238500595474030722202981928097852640842862099462649391061613437489829380081543997555456230059935154920715906397042752583202212645630094197831631992500513675463179424877042050114650314869839398779580707836885100,
   2924748688346192799184957953327255090728147408056060404925255481593329709433362486280208346329560295220520364228720638262229451943385769607570623536707013842500454593743184753713866915497862676951004164600632865144022981564659667698989739104857665014303663738449891100044162601859541,
   31808669615886284128646074150606196905910794419893980800994970620731187116285199590699522903810347621609609834031632824799242039594650312267215661494865554533402691316457675537239936482268303766827372330775180986473690324136298049107742291932962369788432924359844154513542356203179,
   74584626,
   41704076656059646131171014915610878388089190968016229258414273049240846298141594898874676596214764083068793838876919401681664111116251289230974275754349987363205600724677337391410023482419507454357444903018646162198158220959199251648397032281808410217784164304922384180570751⟩,
  ⟨231532933244424686967474253537823219974809216863006594057938801215084833666740757205304882566496258427798770097058605616062828776765207083055493813421944507059988987014310015255161466388965960431269153991267999193061431779280866279258683004919129577701252120326841868642960477020161617807324889,
   26697553910263248016074934931286396002671716087838923697937581637709013256406447063969736393488899156539839840181338159589389984315077699593549696335709934803495996590577024952552907976412351474544860419904350303790117923275033754468140610063371995362169808036641107457033632558562986632850216,
   186623240851245589243046207893988042709147648966570953671268531999559655612502550958751232326997547695962064656117474939337944942725338225888440512537927548077934649289223146706278134146622092140470732257964749669531261994139603359188152759640215766361995919420301759471082808333727395493224691,
   84776746691155666098903413712471847111764049861170350242473242796896568336350191464067126020868802776672578590844587991771641878794023823547129025540883512098437089140703299618288656933622187332492257626564111901818002822784227981863098375719898309915641386328247704444274924259764239934686194,
   74436329090,
   3110482960067539340385737089521258926107115162992068421169085908439508105070375350576075574799631194813918920743739293606570688785228044929310925169994523221686777210236082254465218548207853508259389278761881850930683367985817642114528177338779758912644958118978252967677711853955253⟩,
  ⟨611246943765281173594132029339853300733496332518337408312958435207823960880195599022004889975550122249388753056234718826405867970660146699266503667482690146769742242685441257238109834534115663923735794655870522413958354775868348095275804743420527069436698485847370452730676219580889146799745607159,
   66050660950108862859618844244352789845006909054004144125749920979237193647369116899424624603461590795209884933332423964020787702713757381407468163064826176664082281116300111644433602869255488577980938313261969655136631246336666545417945454152097332445085053016014379288485118855815823970663864192,
   385277735258730413884627824129390745880572019139789299416979064930594873348749723469787716609867743278864307110144098611186208711687276750756308582339961090235701419493108202310885131558763832745180448203675102512973182944410204037167557796936633983019566536475299487948887478690239332313030023765,
   25211314374376098379533893922738491677905674479461375513865629926852859739518798419505352519322335577575317379375200851551482293807454383906072546501931366613750324515628640388592060962070470451790507301175983801460225432206262162541553099462346696453036589498547210053780293146625251751893124776,
   2640,
   231532933244424686967474253537823219974809216863006594057938801215084833666740757205304882566496258427798770097058605616062828776765207083055493813421944507059988987014310015255161466388965960431269153991267999193061431779280866279258683004919129577701252120326841868642960477020161617807324889⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993589,
   0,
   228981118087778369138898590682361832630436659730909857291939160488199825452501287816367656673391700911598952246944258104961776112447934991989587215957686209009216979564266632655299922007533678547132523478671392111609986910533471222921913148834520799901207135817652925805373696010999145721053516808227,
   141124489621857751135582940132186251423663770636004533018724330034321682068418756565242038128894876145988388136490792591731419325904740529030063019422206773861220617865420798873034539129337933109090397844575251700538680217435968693909472345482434074202463358057760742901044058241990444481908050701550,
   1636,
   611246943765281173594132029339853300733496332518337408312958435207823960880195599022004889975550122249388753056234718826405867970660146699266503667482690146769742242685441257238109834534115663923735794655870522413958354775868348095275804743420527069436698485847370452730676219580889146799745607159⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 7451`, smallest step first. -/
def chain7451 : List Step := [
  ⟨1127844161856830915830489969,
   0,
   555628224220573286379091392,
   389793023424169472211891645,
   942303196771,
   1196901555382147⟩,
  ⟨5086292469400374068227837528927235383,
   0,
   276610010496384133572586754250907544,
   1009155831280888562161913249941090347,
   4509747571,
   1127844161856830915830489969⟩,
  ⟨3188083033527685065587900921636610940207219,
   0,
   1559480439049935686403388360082982987948570,
   852006323736662452545615121207760141479005,
   626799,
   5086292469400374068227837528927235383⟩,
  ⟨23083975137445143948197782132751905661184973912531,
   0,
   10919622538644307156354479853779121404190495912805,
   4134704822761668451618044776433729861696703878413,
   7240707,
   3188083033527685065587900921636610940207219⟩,
  ⟨13351286456020384911614685025439180624893324110100153753,
   0,
   2798654268499564446649816839659494377045498569316086618,
   191738850618518027253281156886980200447404862269130317,
   578379,
   23083975137445143948197782132751905661184973912531⟩,
  ⟨101605720558717020600501682320229872354241233621375532541434785833,
   101605720558717020600501682320229872354241233621375532541383117958,
   57145833643835507819400537684579297661887165592667080363639650156,
   23152861576107938338636889572356067154500614983029043107546236339,
   7610182052,
   13351286456020384911614685025439180624893324110100153753⟩,
  ⟨17749710283875213732696295799191654289686095919615847941387671638904423604993,
   9855305338597728403858031412105450912756500141458227354086981454374800397538,
   1506008145371763652811465688422521981259712896425692227339670457090556900276,
   2310155091110608206802610397020412963439096337809193399560137069940903585131,
   174692036888,
   101605720558717020600501682320229872354241233621375532541434785833⟩,
  ⟨23879487199042018605587353188276358749938143462541323805329981277182032266057570728818673781,
   1,
   18940473349713880562934031403203862081132091093845104972914211509077142009145874947410822712,
   7763530609230496460090476852095156166860157202122827861807028235823761907320690930580472801,
   1345345181252644,
   17749710283875213732696295799191654289686095919615847941387671638904423604993⟩,
  ⟨36511735927335246447943063024874552528655421354088334064351721019393972809980131833426873104811,
   36511735927335246447943063024874552528655421354088334064351721019393972809977783555471313680811,
   23679361115210870341953965595320589513182570778348909105321421029703422590480661420482947844944,
   480977525235318545869059980587599256989228786068209826682332014194902474698824771192860143439,
   1529,
   23879487199042018605587353188276358749938143462541323805329981277182032266057570728818673781⟩,
  ⟨216354521925290375016963036012492979272698299594633546679833541627616982263669088807646203714558723505353,
   216354521925290375016963036012492979272698299594633546679833541627616982263669088807646203714558671837478,
   146421275892264183181837795042841883876391053704399008881246802859059708549345477296134639003517228642637,
   52168296412391611784439550505656238362121206964743669217402089396087983410944297932912262277739699241480,
   5925615872,
   36511735927335246447943063024874552528655421354088334064351721019393972809980131833426873104811⟩,
  ⟨44352676994684526878477422382561060750903151416899876736767026756685723883189209558102553608146603399892103,
   107199071972671079104253323571483904431112650944513323913485277851693591902322732340486793452899780991557,
   9700702280723737740738589555101179736753598852911969841740778773811346442141900945502400064836190505303925,
   18086668940705486200917171904661378872690962917254824729098213139419313465211799663671253882781154646222899,
   205,
   216354521925290375016963036012492979272698299594633546679833541627616982263669088807646203714558723505353⟩,
  ⟨11171660183418466270059439165275746628195268462339894765785228678882798483377783674142653524275946591704812135286054099683,
   11171660183418466270059439165275746628195268462339894765785228678882798483377783674142653524275946591704812135286002431808,
   630164934610855342202891106078797654561958235367543118675581681685809596959026214419885052975261855090314057804742926232,
   3352844816079154647103314981123462089456992397458191328588918343602642672594433731341973591381089082994857588748171348940,
   251882432818144,
   44352676994684526878477422382561060750903151416899876736767026756685723883189209558102553608146603399892103⟩,
  ⟨2148777094607115754600923395326364619502049149186466022982972108071366618163473002491711684964937090592386320763559688489576076059,
   2148777094607115754600923395326364619502049149186466022982972108071366618163473002491711684964937090592386255761847706432480908059,
   1975386609007795716715074422337194239956528748541880921460385143514311229431143503361024985085834050412090831179085748753830839864,
   622318807315729636603892970568678143507632319565280945296168635428811932661856437346351799274274190606400217342640897074645734702,
   192341788,
   11171660183418466270059439165275746628195268462339894765785228678882798483377783674142653524275946591704812135286054099683⟩,
  ⟨8706498885806451562577228959617943381351314190639720884572487274987113428160527225432578245301956362882747233577950594480786214126364974809,
   7425229139651334616615376992110287579287066436080703675542354826047326793309884990452009272010623832936599094512096866416902562048639292470,
   1539377874456065346334047231719386437741182587159561407821165752099509984608145686032143660325254862781457536655238743020416957938591276912,
   1952818979403612623835372861901730783436189476519151354049654219565336024283889740466640930267728755277265634233014140215366180421633622468,
   4051839024,
   2148777094607115754600923395326364619502049149186466022982972108071366618163473002491711684964937090592386320763559688489576076059⟩,
  ⟨26363278626221935331483849289723132558731779369257074838485491468660979192734905125792903068905197449619120108970438971290698144719924718359953,
   12297184429305692460295644276474738685579972551266912912578487864601014748953206887741396417136704552130109569220501259593105634372635928589635,
   803073884024128798109436619790001694410522976890929765352314010902261236015348891342894563695130110234510582727883319293517441913291738071075,
   7630229156170429098107559779936936845368143312032121009962164571200225738556804289357457539183522325883524368592595944452214575193225945548028,
   3028,
   8706498885806451562577228959617943381351314190639720884572487274987113428160527225432578245301956362882747233577950594480786214126364974809⟩,
  ⟨519437603291790506037505480876413030593369036332366101309142847847904485286984222460739218425657227130153700179049165225982283750203484641113956405027,
   0,
   105740727799810947656237085395540937577579244429568436661696091716282150906040918297796645883709974204086263329178994520173695401825571003625565790064,
   41813371064582534364751846263070404213404113472351758153730494034418666949986569411426781214601996196603846720078659016560453071213661453846824952487,
   19703073,
   26363278626221935331483849289723132558731779369257074838485491468660979192734905125792903068905197449619120108970438971290698144719924718359953⟩,
  ⟨20585095612973085077625324567346722938181457474963517998217085147644902175752826268507782718487581196100828363507199387596356589518474849585234234267389091921,
   0,
   13925061678602167141932400251553460769151506554143148317083550045394331851294189078459846060661682264100063033935202220148351811067322455776105862519355897185,
   6633072735098077302995209297548554949990892818508759277871988884579836278096335665591903672046043286471807892026448690036132306940793668830224461452528336852,
   39629583,
   519437603291790506037505480876413030593369036332366101309142847847904485286984222460739218425657227130153700179049165225982283750203484641113956405027⟩,
  ⟨1032766597960227462195509108738525497842326630393404676081350092108433329098824745590654482819634761818686201758874084768865938569063976822518281651711151288094460813,
   1032766597960227462195509108738525497842326630393404676081350092108433329098824745590654482819634761818686201758874084768865938569063976822518281651711151288094460812,
   982856408015917522353881371785061160950903812505871062494708718519067759210674508656164375709836064683825639788024538184276155576044764844279521317679270811872568985,
   108906652495397526190151852646513268933329998685717976450541046742307677173268840915397736202420096491087330192865730241559072344816217373480228635263519242693789730,
   50170600,
   20585095612973085077625324567346722938181457474963517998217085147644902175752826268507782718487581196100828363507199387596356589518474849585234234267389091921⟩,
  ⟨91812209032246885945862903391314842496875386651453053239074596779073589101755226926842362029620172752012636499592675006787621463471954161993562686372657926497615543764203497,
   25452558578457016568882852670911874843646056521213509021414775783501414690851829111909071518615071200114142280491574339271514307320947066591814622979469345622075812407383395,
   65958377017162897202970813851707222480196671547881827902491684430412053060107821426751399654343391446691988290400735293253158787949175289424731982655506298651533836567488153,
   27051483154670522745544568476865815103688839548360308345718169971844019699080425263381014573391500494895258564302511089520822001398735690821824741585370179696103936947396681,
   88899282,
   1032766597960227462195509108738525497842326630393404676081350092108433329098824745590654482819634761818686201758874084768865938569063976822518281651711151288094460813⟩,
  ⟨127813823789676727095286112445520825343517591072360896120109084017805710287737598749928174603698458993866848529543832483121578948227971116012898181149110541924232542179473780773607477,
   61788262171711237791770934940907931769513510405118914946632155147396009209952172499179402974655933217201624695452827379643786440604989869725667026481207973429197174015154922733948677,
   11250082358330261903355703548700793794964582504376170693655913756326575249283012264167541145068178854625316098218430248839673988358390455692721215187151539758915705483752016934513326,
   40486611526762649762904618993036586888274502663959993409436099242193872067102827069103548403029079339050945604407563790488101435475204513499235179296902089154457447598181550881683278,
   1392122302,
   91812209032246885945862903391314842496875386651453053239074596779073589101755226926842362029620172752012636499592675006787621463471954161993562686372657926497615543764203497⟩,
  ⟨251178654536932580068946120013312445381918613893367309164402612556904124520969745808118133083587641750399004357916721624848479418612649955227238056228892692724171569257956507616699778705005899,
   2134854558159918926007025029212100872657981766022460432125403408736229817552309589292844718496690220616279517702869816520620657002091216419431720414357093038560263760534546385161467206415246,
   22030542706393911560090270244849972447350301443168434801152157124797698068159735539823891158568961665016620563718392081776593615638539429543363828523592185124598843825810036256166904008053606,
   114379014412870647817712303260589738760309022681025983949046407886267743766754899915444422363714996528457872578341766409639162410719890338973483560885279465289664555857602592384831021157793495,
   1965191613,
   127813823789676727095286112445520825343517591072360896120109084017805710287737598749928174603698458993866848529543832483121578948227971116012898181149110541924232542179473780773607477⟩,
  ⟨390801082055722756419291130798992421083920331879659501942309928396297863314316677440730951602628419347350615099841971113048795008351874782497827843041824386019597081288670776549082630250849318870289,
   0,
   240474701734716874091842411404118978432929257318618682946003081067014059382198892673906661614959915083145340131452387970274862994588449963290652582455692519885161684343239372516817383423141600857155,
   2427872364478957419879524889464184226075263785431777210918702941415038473204113041677262228733974130756205587452835296516772517277468185145878317005220535677013402651391558069979458366141618220506,
   1555869,
   251178654536932580068946120013312445381918613893367309164402612556904124520969745808118133083587641750399004357916721624848479418612649955227238056228892692724171569257956507616699778705005899⟩,
  ⟨296179542466227051189539523627678778106239373284292584013033963913129432052927694865426292138696821198195836019921025027505142427003226302526842945262583986942412125612898209945109567378076290440065684139,
   296179542466227051189539523627678778106239373284292584013033963913129432052927694865426292138696821198195836019921025027505142427003226302526842945262583986942412125612898209945109567378076290439915156139,
   179188069719261241704144670779354660473318801122831359063493369022735295465162100049101154750681998122798768518680893451298734483014290059675871636675121173148508934306848969384464986200380833421889796275,
   46415558994891826479208349574017390757206655866829681913215676836434039256871452933597571312600183849441308405829420015096738791273559356289786905577584208182613712960634588432188055345482274684501540729,
   757878,
   390801082055722756419291130798992421083920331879659501942309928396297863314316677440730951602628419347350615099841971113048795008351874782497827843041824386019597081288670776549082630250849318870289⟩,
  ⟨11647260507484378788028641766658467949027863354404805866312560630883814915481381600582888938354252493619058137369129585912540655216118469831212810525476519633138063727682574211698063648140863201976555291121151,
   492477877075932981227085498834997649542463145751863791583426920025643482130163500675851192360657294944646752639651163246734504803315873673135885840843581601792778188465101286645997934440106893816158671443239,
   3952762659680740986984253894145428185620368819548148477207964246533546285651994806961384937153420650518516832379846141301517137214878100874264423692274992525365841117597932140491526684599997447984321249345939,
   3669473726941119202015043728063737483699084001249818903130824153429896188253372708529133589648123563092748277123634592879167195562273213856270321237980385398119657345330578961338392467832098217029996170306007,
   39325,
   296179542466227051189539523627678778106239373284292584013033963913129432052927694865426292138696821198195836019921025027505142427003226302526842945262583986942412125612898209945109567378076290440065684139⟩,
  ⟨5683537932749655077024261195134872500602846285837582044448943634081532259055283840505079481888095685095391051140425039267523274942688649525683877900438396830002614911432219245254170953452061553747948488847011542490644041,
   3715253619268145951137229965173306039624266347394179919111436919528748363105541799814354936047631128310905157860885387534621969534051329429765928549327513431030813324867841083943961884151252356493447221643531855042565002,
   2158747339047579562111406405774272576048958914053819326206227276442169742987847896628570919427153956331770417775214371681381610358025164897166973588342796580554091942053624109653186962970294820667922047467691576570766800,
   2478494292464805163870431894706695010176106122770452151533151305718638683443692676411621244742517825138829242052549556515102208704488098501122736305331630313291550309289942874773345078336854227510634748091718253644863961,
   487972079709,
   11647260507484378788028641766658467949027863354404805866312560630883814915481381600582888938354252493619058137369129585912540655216118469831212810525476519633138063727682574211698063648140863201976555291121151⟩,
  ⟨56835379327496550770242611951348725006028462858375820444489436340815322590552838405050794818880956850953910511878560921398891702389537773636399090824791330888997624444124999964132329885458642977797161441163287800158475933,
   1294482984311509916216270516601217787006084567767599039181208130068767109034847172488003235154096225127376760299360838252318627706355819634673789744322252192233303633132708637113340965208854920339969901978694125346492851,
   25275435921174474990154205748746601111871383059484619761240893647840094213533187774112135234455894854388338800193925153605980375320044731103898922587533578394378408723035339005530512383167742457860443997244152857813524336,
   18916221185349637094541157450346050965110963686185580851346489849817449183785519265137547333713743467649447868178346704085040443380362480756030761514567387954116250268567276733453884187365670759536094911558695847577561747,
   10,
   5683537932749655077024261195134872500602846285837582044448943634081532259055283840505079481888095685095391051140425039267523274942688649525683877900438396830002614911432219245254170953452061553747948488847011542490644041⟩,
  ⟨491268138799219918382398375651708828380783242494331654303494674367414426321929340980252770328345783375460869153255766142210019409658704305051290673815999249979974652291916545963930872575865012623409312938933593367709666060152159,
   94502769459925679701765554072275913816621832819406669694913105572652429760123021719274495601651190037513285005458322802991513123424950505514986408552273612051769413106783657395043681607317537185057530663339690356942212486857801,
   387170633706740576210476097786088040428621896081196607598257637200053065422490918535675332801840471499223483506881480947487459059666700954676867610150651539409253714497282746390733727064028720913612881862005702576930333916198336,
   70302047171706623486773326239790242434532479747569275392635932228123386343065694225271469197224389014380900587371234956658162648027029915173952720276569047175314085176112489418640659494207016698974630171810107008778044846160230,
   8643703,
   56835379327496550770242611951348725006028462858375820444489436340815322590552838405050794818880956850953910511878560921398891702389537773636399090824791330888997624444124999964132329885458642977797161441163287800158475933⟩,
  ⟨149345514194962855188249106198119483827758105718276822908262381007693985601866519657996842179817118146140104222589731495150696490000954218551008500076455761044180717614917983511016103440716695041705522416700955244959605203291532553,
   83924045819052572355381780938279720285847221890742298192553635288183438818829748296719358518723364729800303010488849722806365814336512681208128889070035825490304785736981553403146426653472556383517523243090642754105179398403616203,
   54278585199800221782666976422271405162978451266540501628581283919101898815459349605618349595227291506302899699336001693751539072560292651162670545448570265291078723686320902842096478871217975490398482094421397942470686020272856944,
   5968794075944332509672849213124895564749718439491379168174821123799444817508098376916479369060431606495706782072674673629882396810418732217704718382390016463111026755856761514690579335639957462433998038738757850192239249303072300,
   304,
   491268138799219918382398375651708828380783242494331654303494674367414426321929340980252770328345783375460869153255766142210019409658704305051290673815999249979974652291916545963930872575865012623409312938933593367709666060152159⟩,
  ⟨142514146308218353247565428805437279266207376647219598616827018478194331035482459648606042936941605054483110314196279983199406874167216113231783052616498408567932395643002110148879667689136731650307207884905141831362859210288491756648441769,
   5964696745671619740186993613628017671017902101245369204928518418168484312211973440182542321487546599618771798641176393207457955438469662140441230472866925840996424774954922377865501198672595457188395461674441999986467339730122479300194412,
   6517812299895774005945114653648843356680525968048313030894779406953920572551625718143040993391913723333633762859380638003994610326803803839857947713995918308942672067637028548783700799843059635531687131648067303568032051866324378849773003,
   28818885338501598776757069364684382365523044736384791865852311762738112463286101461729117906447335285374034414326813806546231654691801892719176585062617892516124302936720066685870349803720331789339715801304514797665026924989916245170344426,
   954257964,
   149345514194962855188249106198119483827758105718276822908262381007693985601866519657996842179817118146140104222589731495150696490000954218551008500076455761044180717614917983511016103440716695041705522416700955244959605203291532553⟩,
  ⟨75968902652010997763904133152184622382411538657306983355167584087502700390970585575907648397988038018574625993130836469304865665208054045613025232370616526908933464746365250755378471920514237181809437938969528654628546750478759221866187356791824337,
   75968902652010997763904133152184622382411538657306983355167584087502700390970585575907648397988038018574625993130836469304865665208054045613025232370616526908933464746365250755378471920514237181809437938969528654628546750478759221866187356641296337,
   64273900348233330593753601734853065323724669923758292925380413134979803660480239131061506784689145349218549418783472029918117648851225057156980210031374062429569443566759382932647365592378362685832596355400702031232561017565757996638570794819061304,
   32383923144684787993920778403956645869734314197196294681207052710614451441373581194301921795279887905726748759508919861266341892783118367328797928075932087343327367155110887000162606568795240548534418185968123714555772382233044331909021481537208339,
   533062188,
   142514146308218353247565428805437279266207376647219598616827018478194331035482459648606042936941605054483110314196279983199406874167216113231783052616498408567932395643002110148879667689136731650307207884905141831362859210288491756648441769⟩,
  ⟨40059733031955423675038360184025023466568423171503116769255003902515957036533562575074050869885851469073553761432173898696706689417277521227936891540458839133392296081266389011747549348158769577569618420019094203696671500482507360963420326995192204135308495729,
   37043124254964163286436045367295165852666298125308845142284977789532697243293089251723482600137400990142411704011988804593391071481238732912592943150147636846423730487889521344694820658796040615424837324711551087070120029291709604452340808347161861771843958848,
   18500155463871651444267186458805406581883885964821853814966234566876045620749630702201292242666950436947314953623351362569827768750533468034595351825855739244977101512779637391939010510786143885636500886930474512570295481775983467704574590031808909826604265037,
   6305241304198788930239146562246408171485176920087154826130826591211277392327370487984029876932173723989572663019267830105677847732601410922391233219259603404713888577755891412016049407053620954980869261297477208996729525837695846447880304878270475705563884977,
   527317515898,
   75968902652010997763904133152184622382411538657306983355167584087502700390970585575907648397988038018574625993130836469304865665208054045613025232370616526908933464746365250755378471920514237181809437938969528654628546750478759221866187356791824337⟩,
  ⟨30970179607004738043172156258269745642004047953889059574311043517035086384944097226789748727508751770740764412963213641082423941588486432834386332110631197982166489266372400673544477271818444835289800063179762741055618464074641978112567205558284201440071856166617531,
   30970179607004738043172156258269745642004047953889059574311043517035086384944097226789748727508751770740764412963213641082423941588486432834386332110631197982166489266372400673544477271818444835289800063179762741055618464074641978112567205558219199728089799071449531,
   6217660856955053275993525937815492609884167767222676349398441976180207655069536093435552651869007206011502067678269365813251548913707281395289252410860927746672188721182086172996237290423721575732129122237769631786969851093207085405799065110798614716087338495851238,
   5336674600307856004107853156779684145091544703842476457882837080312876031988252239040143882185459683619441442638513125455246630070271364862352397836963519274857262454320241195984808474645852973107496681924932440277448235643160613420916977952148810200637115155049320,
   773100,
   40059733031955423675038360184025023466568423171503116769255003902515957036533562575074050869885851469073553761432173898696706689417277521227936891540458839133392296081266389011747549348158769577569618420019094203696671500482507360963420326995192204135308495729⟩,
  ⟨71889958032117143148894672278099189522664526764635625085258418977736342896286071199445634113793903094714265992460699385520786463042525187828187480374741071717621311797811975004764767731511396729599590251422589852827632954631583985243962198983929505593511698741620907191787368081,
   22852306217309067022543809192356627959446240126068316245496480474571157916565359589862797164924693379727971522394142306932348768280063987428910622084583666897671175249589649171941008538753111897673252572854419447003201967729156190316129349694246979621615469950488816236392353050,
   16186242632496204039483384596378759651075201654624858760512021386469095862077731956569063925938460662873016022184016138078713481677237401819355372681312558747203526049974792936226064718770814574563976973455842424119855132022858147692541196351939545358448383532467153326837559629,
   30894441443353125505445703478371955407077553901254683902177492332994268856915250098301268858423037249097630112801160698237352725352755864816082786160597192080747103209901328442130215283769179824554176925441588882113217523682664827683704782813562289905443488028204137336042626196,
   2321263839744,
   30970179607004738043172156258269745642004047953889059574311043517035086384944097226789748727508751770740764412963213641082423941588486432834386332110631197982166489266372400673544477271818444835289800063179762741055618464074641978112567205558284201440071856166617531⟩,
  ⟨1026804270572729155595662604148090723952217435779290633092745998259008185587653954941681992047318317901803861170316169323393393051636387257750649413677374963234687759030890701268551192563362946306766755770685241171876354264458168896225411893506186775955965287248667395917587814067053,
   1026804270572729155595662604148090723952217435779290633092745998259008185587653954941681992047318317901803861170316169323393393051636387257750649413677374963234687759030890701268551192563362946306766755770685241171876354264458168896225411893506186775955965287248667395917584422972269,
   132597698545327110053802316807771969664692060654977754820229893890692130711581781327676664111848484472476607161962144080932299017428346030693844137449005048157576291965157673206059084508968673129579688568776376228941088247359821265735481413294303784849582892591993814030736019910989,
   55802127827364212745188453810315604609791962724943233010397048870833915145619373910386209969708693954624162540783464476584070578125502181747636413884732021676313140077749376031694229069352275386924049361637843724706701994235601165194613369837586657085371863670361085680120402964574,
   14283,
   71889958032117143148894672278099189522664526764635625085258418977736342896286071199445634113793903094714265992460699385520786463042525187828187480374741071717621311797811975004764767731511396729599590251422589852827632954631583985243962198983929505593511698741620907191787368081⟩,
  ⟨467195943110591765796026484887381279398258933279577238057199429207848724442382549498465306381529834645320756832493857042143993838494556202276502374897158409896282498062184421801387485820068124589854312730717771503546829545666888709074945650389868357759423896689337092754484192025625677,
   242768927574046034047217268251873251946879887280065352419267910071394166838832813996509976875327199069596530223342255601979410963148156337813151574190457610348859491860384796715102552860423392390040348076253499589831073124274144293715834592997487282684445612697012855122397818369682944,
   445871738641378777831877280130507020788256700578440467787698492133780078734989927818980054577517741320668419939834611362793154499242834084790447083127701431073612218322768595045513760228067424558827872709648116915584820551018297200977925197504412815020130597448721929180383134471730021,
   109175709512644488541411331625726593108200137450707465770921960343742210046800952500441517490453022972648082513296246641387940589097712733733417682321922766563862449612095242698939198124595587859893350966757841300665992197524261211210880344208109938973166330717204249076886982108524930,
   455,
   1026804270572729155595662604148090723952217435779290633092745998259008185587653954941681992047318317901803861170316169323393393051636387257750649413677374963234687759030890701268551192563362946306766755770685241171876354264458168896225411893506186775955965287248667395917587814067053⟩,
  ⟨391056085869972404540716456592314977532165878405137976416541523830987202122558580641601418469919154433503542449988668172271702874647421388879096192709180722235546570657072733671911135615251652681105509075636597782124383446118921484050555651622159180891198121023952177559004317581530887652589,
   1,
   360711604704787141232994135313605938133962214683656314481738679789156864468545073708689331632383831590627073988102916458066345194219574099133239157660812083648666015091164195053101412338151694412636906820859497010684112335158362775291653028413778329689938497657462891694479924137455905331764,
   177900371439361925603148760743023211269401965668763680512057037017671959490550639287294122251945554410656916853300750935412193507682802675368923189943117013033323824534641867492156045781301192869091244606898116166690325564621538430604020723049428825607046755887446093439073243913518353634654,
   837028,
   467195943110591765796026484887381279398258933279577238057199429207848724442382549498465306381529834645320756832493857042143993838494556202276502374897158409896282498062184421801387485820068124589854312730717771503546829545666888709074945650389868357759423896689337092754484192025625677⟩,
  ⟨19562580695645369537149340741030556751046598067217027270237489729645134786180992996596110958957705700536014711060683125317891936304237254978676787040617769009920297892802741851249399155288638077698396800888114819370398417653934018504752252486733726292245306678932186942243410526411997222623980031,
   8263107146243017548950430182028964862693647114352324883652754183329838654582676354528991343259371680639975911439613904895354988251056586718707867182112875597943396538446515448083913006122814608239787217471106596306108966324834816185846797254430313790275583576154197032654804331486045783557926364,
   12019256481864323652941059493101783349741784545686606439200670772360518777186701857244551750083915636534159180262184413387118260539949195461743764971700056274391573453371409351934697983528221316207920375544740886161927132033724657633364281899986289068630140204366162961707713679961165128972032564,
   4876655421162019793659807757550649796438828511539588928975233805494166201158632863975099790477215282765819100054993130948729103898176200049454342282858641391576436350189531047509082858526298348574484547337730241543924449548579443244382885267251899846478695490275252246013944223499740037064379412,
   50025,
   391056085869972404540716456592314977532165878405137976416541523830987202122558580641601418469919154433503542449988668172271702874647421388879096192709180722235546570657072733671911135615251652681105509075636597782124383446118921484050555651622159180891198121023952177559004317581530887652589⟩,
  ⟨1193317422434367541766109785202863961813842482100238663484486873508353221957040572792362768496420047732696897374701670644391408114558472553699284009544529174251313954614340037998323988748155443585794134868315365851783243396056089069448314175656286074277233446228332912724881807706872955516896161493,
   792375811688368568730926285659745433930513466871410987161573615706618512419273320576597555131051521713167722811095034839290434660383152515044890202252220816651873931027196849954337685565796853156347229187137881254965366624838271832614717923521101364368881880166810886771846961463058580527294650562,
   62461552566888828778504135330893315368351007131920019720103298398401425417865295924573780369299464817757416120497893228909927423717207849847845852078041526679036073308522702734018642750126521479578050076689096847204180656294970469914034566237227424922173754172349443907325944333961750928994215424,
   202168920167748530226291341248030380314675801035940153723768061776021284553431794117411563450602204725112647882655844209962518919870945455664677923894110569632689642965727166034974078051723219715359319844081837761980055240561312042499245389017269013346548489644842749978658609941022135676063566060,
   61,
   19562580695645369537149340741030556751046598067217027270237489729645134786180992996596110958957705700536014711060683125317891936304237254978676787040617769009920297892802741851249399155288638077698396800888114819370398417653934018504752252486733726292245306678932186942243410526411997222623980031⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992549,
   306610407295635444760728045827180279092679494660678694873640914327908655743585006730922193287265220284033810560662300735160992761586471398738589649331749101531847244324071120124977759595761585078724365901320591323480888955199739958294862969891880886987635437873072866764512205887953787594008237048817,
   291028631629162671362017681119345702740729219253894559184745655319055634137559433391923653199637714104931069045611531999513079358652372882951916993925403349134138284987982185800037693890797142634775685062579245640371906731796611584713567517874026230545417914425959339273746814483345732600000733317608,
   325646865490171033515010916902873904087324472396382772630244561017718190368965381989004798189537228628413388932972467487993499952928470036225850666428632216413498766247229864383777736236011892903928712888248978930478408988806357933114142357151358273966840847057076519088331461409138902278562553553265,
   838,
   1193317422434367541766109785202863961813842482100238663484486873508353221957040572792362768496420047732696897374701670644391408114558472553699284009544529174251313954614340037998323988748155443585794134868315365851783243396056089069448314175656286074277233446228332912724881807706872955516896161493⟩]

/-- PARI `primecert` chain for `10 ^ 300 - 7971`, smallest step first. -/
def chain7971 : List Step := [
  ⟨2646964417549692940489418278939,
   0,
   784660842442634185669723466288,
   928342410556175701837728497936,
   1211580929671,
   2184719446078165387⟩,
  ⟨45188217675532526141027398312977517609561,
   0,
   30185425721908723252759122883048065280679,
   13475047664946548374819661855534297419214,
   17071713309,
   2646964417549692940489418278939⟩,
  ⟨2783903838480316359156403497724855285501620884497,
   0,
   1586115549520993955748352942133398576892075425587,
   520489993074710601487171428480721833048812202810,
   61606852,
   45188217675532526141027398312977517609561⟩,
  ⟨2953721236385270917206558503143702006990379911094729124914629,
   0,
   2328687883398343740944604369830567416066601522162676896803376,
   299071666961055126058460390381136451951971741570420762120951,
   1060999735536,
   2783903838480316359156403497724855285501620884497⟩,
  ⟨7518173303173424001603863113385824028190883445330438511733738255360740378073,
   0,
   753004072685881823636366456603650587050591895244751816960546428819898446772,
   932697047982633577243016178496342773029896693508451918929225710607185773265,
   2545322561439168,
   2953721236385270917206558503143702006990379911094729124914629⟩,
  ⟨3038893564476029550929921324280006994438687530979208197782750035611714288277311425476377,
   0,
   2312069500725615730253167970044087542081173166426351588411608232387860259458382493189688,
   134484988917801923423213142204298213562543955821237691695041495233321754954295760731681,
   404206373268,
   7518173303173424001603863113385824028190883445330438511733738255360740378073⟩,
  ⟨574350883685969585125755130288921321948911944316110280853577552578215442615179773620738837,
   0,
   381894238507495538512496879917559982626787766168615811924263025521881536858327532781780477,
   223723386083982821663366569362011376020829304500969583068711525403217370255691528105760560,
   189,
   3038893564476029550929921324280006994438687530979208197782750035611714288277311425476377⟩,
  ⟨5028475873372801189981508585232193220020719058288438250501655139695740828843806535345312154104041,
   0,
   4043067293743289746903392297903626615419583658466949373145604586524009291271115084909619700393424,
   1026802306677631047158681834322089750038612385746473058959441627054751432131020716939701416420,
   8755059,
   574350883685969585125755130288921321948911944316110280853577552578215442615179773620738837⟩,
  ⟨1889560435889044248761731444089871710673625641971160843539846726177702663314373379243872694761315898939,
   0,
   1678929259664788663969834768939341802428448213476266529312796567530056376915413614030557525458482689472,
   758116931785167240496858382983398143735686463838653020135799840154061907411129217971947046496280067824,
   375772,
   5028475873372801189981508585232193220020719058288438250501655139695740828843806535345312154104041⟩,
  ⟨391139010229032159493678408926603444109440507888030314972708132788247868659187972978793733415822356504101,
   391139010229032159493678408926603444109440507888030314972708132788247868659187972978791385137866797080101,
   311131521057200866881891785579966613244839552543203581319175416364567900004267169426326392734843600127926,
   6150879406643425319595923566414778935039893723423833970554109654625033671023135894071769359735925980284,
   207,
   1889560435889044248761731444089871710673625641971160843539846726177702663314373379243872694761315898939⟩,
  ⟨289834006579712830184815701014613152085095416345030464370861410165402264098856969781633402827989006722627609,
   0,
   14018949793382142764931926967603720387416015365057637345131897137595168843561712429249116723581548259506408,
   43083088295889712207332271022232841905599548750688762942115602420697486020462115484785092860196775828317175,
   741,
   391139010229032159493678408926603444109440507888030314972708132788247868659187972978793733415822356504101⟩,
  ⟨8888949000695890499359621770434375266452456088713622849922079952271483327667102542754873898011176480157546545318299,
   0,
   2755117844977499603467998280832516581231247231936308841585736460429983772624438904558178547061454811378817250400771,
   2809288774871546630640286255539921415777180254763370154029633208682094279515985082500521762825365532461751205784003,
   30669103,
   289834006579712830184815701014613152085095416345030464370861410165402264098856969781633402827989006722627609⟩,
  ⟨4682241477143755349074543661544315645215959277101200991978957221163648886419896816042212946259363859278079501692097752280969,
   1757976818443175191385134465184980247947115265632851532504676908721512715412403208663031613906191505446743827986602379070436,
   2733427319557024018024971886500048226652813322400093159782753127518829756323174849416415947837331766918233359124075107404678,
   1352588530666262833363763000644511415006544911674647014087950282418178933689097012343315575599383045291756615117105384792258,
   526748604,
   8888949000695890499359621770434375266452456088713622849922079952271483327667102542754873898011176480157546545318299⟩,
  ⟨70233622157156330236118154923164734678239389156518014879684357787425100132709971857150106640192095038309575371143476254201649,
   11148882484465613448229568337442342849822706634307801532464285923055053657381968373724581020338784568088530171908328452217988,
   8680691496886435282183267031746400621903160533642806438365003996924143311658234106136891008885740853636726621562505612175156,
   34438247252225685092864212196882915766901111108481302535966909490443640192878483252965443902740107819540391824378004623589816,
   15,
   4682241477143755349074543661544315645215959277101200991978957221163648886419896816042212946259363859278079501692097752280969⟩,
  ⟨73468863728203579432114701611545395016457808378623860717102138044518541543816274843785886370909945649517791769264917213221272873093,
   0,
   63212371488248624941133760674326691457672874794082991932683455770098976622567644704294823343646509693362288450235223341148234909240,
   26079571841050135195837816294972689484408463193845753651763870049038965911386151389575335227016419496669052254811368108012657262981,
   1046064,
   70233622157156330236118154923164734678239389156518014879684357787425100132709971857150106640192095038309575371143476254201649⟩,
  ⟨44679979273011414526271407613008914661166291478747532959314589598566872191210731526736838966679338478161386561087954000639812861994946109381,
   1,
   2477878708408250127941655119653414303014514013604228486679822648026231360170761473928592125355361937141450894886210179182106762080669480812,
   11772680492354957370139443035649809116653879974574682577311800835028207984754793396303974733855652192632726127541824128637565670966212756860,
   608148500,
   73468863728203579432114701611545395016457808378623860717102138044518541543816274843785886370909945649517791769264917213221272873093⟩,
  ⟨23697367406819794036443829169787668157989377674498116530961272031287897674972890042272988387267006260657700609842365664022573066614153726231209977,
   2671226007995392226366871205391051314321455642706709809401058516794471941835972852311452994961745672498887561189553947786942660648898622913380288,
   8068563232339236466923644542888257069928771357104589944245064849834340284274447530044936368508911248992170954086290826046817162005828812233485991,
   2755557158074291077130296899959307535876641516770723603359822728266609414347038597149332105503232548715323394154755487928983551411182502043841303,
   530380,
   44679979273011414526271407613008914661166291478747532959314589598566872191210731526736838966679338478161386561087954000639812861994946109381⟩,
  ⟨1046726225858652189872324707412148081509240865827856271098982033547044274405279660269333937925030778673158962076797658523329207731124423839308797142691593,
   774174630869690695394655730632181035849043782161667404757509106260372650393975119391437305074329943121216967838586047978918009426708379773661392803004626,
   216557010534011573113795847562495998201016096299965340580849684046530316510781687741212978553769390334680166359828811215441277047848214660595895269269360,
   303635647747177488166320431075562202587983137621287239843738858099032587135901507493545339486542090794509924979871304312984625474361889730284338476524107,
   44170570,
   23697367406819794036443829169787668157989377674498116530961272031287897674972890042272988387267006260657700609842365664022573066614153726231209977⟩,
  ⟨86659940122816275499117482504489190796944979311509037961626972122027096810440014834946768203485819012475955781506119432965980825842980269757807065110656533128753,
   30055055558032560445269005349866784529239536960853737530069473899007213750785866413426940687192691646770355216645379808033244977895943149862366116934332684299833,
   76429667491637510559447658357413566314269192067403690615568287782289970554202591950353126572067245728647115932100395177153801618639765695635943564637452536473040,
   18767218551192487916823420207464861443993411643960869512168992178256542420145737920991483424046247486401855924992742335785587104279180364777699083612449649480286,
   82791410,
   1046726225858652189872324707412148081509240865827856271098982033547044274405279660269333937925030778673158962076797658523329207731124423839308797142691593⟩,
  ⟨30137515795228086992917660489263261383040354424433169330860720327085403863145536108127700227569787263065638077847611170677444700088904498753894778242473664547396813789331857,
   30137515795228086992917660489263261383040354424433169330860720327085403863145536108127700227569787263065638077847611170677444700088904498753894778242473664547396813638803857,
   14436963312530120261974718000246585526013463389699782285310550477192175812119501352388278780044617629449580816906371522124914098818751814761456029420976071730469384137326387,
   13443698503644091245944800002396899379991750698316003354003398965837714605203014255629534002758804506173527461367070439227909179306594968485230407579948633630228847085255727,
   347767558488,
   86659940122816275499117482504489190796944979311509037961626972122027096810440014834946768203485819012475955781506119432965980825842980269757807065110656533128753⟩,
  ⟨17392911158664802592130664431516929919517624983857842961442412511285684382262291735818407943329397930836079613796545397677393726766753640845040099920601910992131157880586561902116539,
   1056596757465843242296739650873470961915158592222763699245555464061734103193026652323310248610840325413202396116399403280398499321478148630286021028901766466644435275472480978834907,
   15528664143123199924587763096357311142715195461867235712287604118955355551470075165361319273005961962250694506911227903797998915956437940614602808096467974965694616974282597389079398,
   7242253884488646614218037895657246343932212109362651878242544567744464352451887291718023445384035427366332510283718961126964639430810355398237005133664118701362966945872772765414881,
   577118276,
   30137515795228086992917660489263261383040354424433169330860720327085403863145536108127700227569787263065638077847611170677444700088904498753894778242473664547396813789331857⟩,
  ⟨158901636345561636481705750246338671744713021852525253295737880703106012516348297298436974970729763281560733075910360829531634287587592854582997343898009130145382226587932103572494898901,
   59281873535733388271982484744907630997957350822349818530125639488378186612578902999706116460731632321381574945301446571730956467995310455651847716551752563274832390787322439854622734842,
   103151976711779031955580470079039723617525721397549305749556632665868484152233514455200077339942774146416039136125675571975247946888253457501862777690618730232702832969570960167790201848,
   42109069978815735440085715231383231295819352156108630945128535616739429806313390875723901343263956506165693685747608964054416001233801127008496228699025150876771667580565391797687703866,
   9136,
   17392911158664802592130664431516929919517624983857842961442412511285684382262291735818407943329397930836079613796545397677393726766753640845040099920601910992131157880586561902116539⟩,
  ⟨11440917816880437826682814017736384365619337573381818237293127410623632901177077405487462197897857922786658462107212977652673601366677918039037984902647613465757506781849648811432306427857,
   8033290182664704398982904496764674430548099854936676724697559277733229568213296978873107329966248922401168527986186074419308699672295004261448531554645426773286027760971906686212866863489,
   9712422872114948927953493661146650542418184577900153432424589404019302303336941275417979329147468985913958359041604163931235263541954212494406783213624501877143778938910559608681302419261,
   3683535644679965641598128971967021497219844253742305167579553993277287242963886735591214689568193330960025351843371453900502859300151185941822833658275430935477273066087886591704414792545,
   72,
   158901636345561636481705750246338671744713021852525253295737880703106012516348297298436974970729763281560733075910360829531634287587592854582997343898009130145382226587932103572494898901⟩,
  ⟨340343976851576113455057196188889816695168142980018202996914371686172049074230269409815590779691168480881410826066433488032936877078150379149222244178113440652603043279611518228072109403156515525154173,
   51667875,
   337585746624430023322142449668417967047247690705463610814011234765918564033271313953453133691065243803842014108761036493887903949862537474774895562094566280811431940433502381235242089121445698226286687,
   31705199109830335753900647740289236224626363710690531339748784747431981713870115809947442244235803514013349799270433421857238496305395776772182402860292635159646691474202804924768750458562536118217272,
   29747960985212,
   11440917816880437826682814017736384365619337573381818237293127410623632901177077405487462197897857922786658462107212977652673601366677918039037984902647613465757506781849648811432306427857⟩,
  ⟨752160188841983210735676403577446494896321595985840228623180761426440228454048895395692455623117482343974302734561232858309200784513652523120406823005818676945746584246927937560735586630429168669681407769,
   463524367329132965642328287904928606639916838375963504706889078084684442177416037542110921653787905372568450010539173459848447939481838743038436477012412995119190000512445252999799463859213205320566285110,
   613779850141176757365769778163339610763741799401206674690628305185763454762979781494807071925816217079737278344562111874776143392884353767827165831108566916715089536292643375880993241418424930055107666225,
   282427062333235166377020735052403478805140302668418617376321075485235114851288245619826172649642935073767869841167813046341508324056138523777397617936100164187338852835668793357526669977280235288846505742,
   2210,
   340343976851576113455057196188889816695168142980018202996914371686172049074230269409815590779691168480881410826066433488032936877078150379149222244178113440652603043279611518228072109403156515525154173⟩,
  ⟨86498421716828069234602786411406346913076983538371626291665787564040626272215622970504632396658510469564185382336182674460894225818079871449795938720548179509637803959670197023146879574637906999301011832251,
   37010237392351127354293492567574754234704331701017175255895685939931762389455864838952494897765233731965121087109953152332703886559313755437460161957888058779912977578453927357850815482894090979336902947505,
   85607477320960915898922449921302127784828894404129435187703731094569281203791724357729508351784271414661643760959770400233887230478474706230482444809979778839693139026906990985168151926856733513310765385272,
   6625343980021569832396073714488151754069476946855416490117478045546780678534322580991800617347550028511642328224419456364839518194712055374369933916538456580990872105875092794782392402848933842164107110928,
   115,
   752160188841983210735676403577446494896321595985840228623180761426440228454048895395692455623117482343974302734561232858309200784513652523120406823005818676945746584246927937560735586630429168669681407769⟩,
  ⟨753660748418722967241094078002583500653639757569831979879284007045485976709814722942006862072085601721313344774520725965729742636040943585757106014566151245175866806081256816887519709863637010284060281973713601,
   298912773295946599782434098437065862813921410010332757863192887979230236321764327273671345136805660044024050931349393533513350580786600207870219804359538873950775101376742717584543094501725267225615760992282081,
   390947179544645127960391587631056966856699024933299751573674743240952713673821053088387065054321584672213377449802477746277743382017778928964483195239846847583463126969363045193635124919752905877359763945133816,
   171823189967173730926716581812902791861741819659060618569063036957137203299007880913996285470811859434637541718209292647498525082862637312658132280658555754534566639268481972547987783556924452073792140971625255,
   8713,
   86498421716828069234602786411406346913076983538371626291665787564040626272215622970504632396658510469564185382336182674460894225818079871449795938720548179509637803959670197023146879574637906999301011832251⟩,
  ⟨3090952651773784406843471569596251587222741363012788547143873292463313452953081052095351527086865218230739799130928515867996499725218918731257174107995217093093680240303373311352216452276375651793843932944725130162393,
   1363941144373837529632762028517341165691322380039948456831705005860788393277232318913085853105867736132955266451540720315785678565579431004580129349783358227639811560723118599390125686977917176242694133738300551324614,
   1794022967727475606166773286524719201438716311440526902744297100990379918920762642271739305312105410358043416372085172661616231343697556882615543534420456664886364336220629608511140413051233606733263050320639399789387,
   679923226877738582929905260130673367145779404873356956698823253919745289586800833360609058688338473905428776440461266984822672481413949455858029775473190849872447384316014756821610686313745378764264883106962311406693,
   4101252,
   753660748418722967241094078002583500653639757569831979879284007045485976709814722942006862072085601721313344774520725965729742636040943585757106014566151245175866806081256816887519709863637010284060281973713601⟩,
  ⟨659271853496578796602917324317115696331304312969587606822022316820459578467215155705609714258773437407700405039894109643369991244399956861278343443341206065914378925887969148467987401346122059367012461120736983893996798979169,
   0,
   76787908103805660980717589159327195790299499360674844707077142416557545844129998055026434867841452125450964655849689824440618734577470316898355765575461001498307413658905903076046215210653928823579932486040540097435562654288,
   125337159081630797602218578064836392352454780580500840128663903450464524816225669648029760044949287466022538791438177704203736466137154418214846312147906060826547982183474800366594786595559465411027724983708936668104377342845,
   213290829,
   3090952651773784406843471569596251587222741363012788547143873292463313452953081052095351527086865218230739799130928515867996499725218918731257174107995217093093680240303373311352216452276375651793843932944725130162393⟩,
  ⟨1400400218866999809749646069456093111750496032046105150082280568541981059116076679573939341859344702350815707770351478055343957202479182921259050159141158246374986751428238871000282470585541289293016830550291188805301993130212832867,
   1400400218866999809749646069456093111750496032046105150082280568541981059116076679573939341859344702350815707770351478055343957202479182921259050159141158246374986751428238871000282470585541289293016830550291188805301993130062304867,
   792925457831404682402643105266420078625823489836523129438647341557812619312458860853049460067121707124983262230147982818184163583436478716811755107492430756212290875455038446380211707690464739724507443926058056241533313198094087616,
   508131367349470466382188545174047029492051425585318306184922263763668373410717424594583274587488696049963527546190965716305184180500704949176364077111835380635989786281781428644012117748928651478242980072662739683282835323497169692,
   2124162,
   659271853496578796602917324317115696331304312969587606822022316820459578467215155705609714258773437407700405039894109643369991244399956861278343443341206065914378925887969148467987401346122059367012461120736983893996798979169⟩,
  ⟨229665635894187968798941955390799270327081349255561244613494013240884893695036575450126052064932531185533776074337642345593066165350556877366051299925132171635406283351244977049069860914752367761258834217450518145323146291253918564951,
   64980700292531286466308262857775186120375779225602836232111536495873657694300532821507553670434408097724938342854878585936135998806159858906529259512728442824811496253845498721711263131819560688094280276515229787590653135360052035556,
   229062605797479772533144043036401628531732256051040352136559974350369309451599215003709512519102332508842397993879745591545694617821232070095648874797548171943330805325344510615173238286464715371585854166584023209717914920491534059064,
   94422201957280971751267097555578025948807793455096522049103671073570426115970083941661204211401993345030328078973636470388725527643217277772039508898737636753150265935516698882631226548316515218909102367920582612188770819966712838318,
   164,
   1400400218866999809749646069456093111750496032046105150082280568541981059116076679573939341859344702350815707770351478055343957202479182921259050159141158246374986751428238871000282470585541289293016830550291188805301993130212832867⟩,
  ⟨2514609047405464070379615469573861210811213692999140067273145950974448701066955464603430144058946283950409314237922846018314570345954228122092281072379179460741814699229701966204186368158957648409688028067568895754130058657535145152808177,
   1060731563271936986933865402743831473611988934521374137805183405068727658625660091113475445872655276524263503844123807900587356871330912743962303322937578851520641510125641127596075017568839649126012741891537334200513128522619491683941119,
   2399748044965603343898122521703005071658124705594284114622791889876838768087779695567244767156076567906080639517040162769585308799145595383407751523658093416715474495013756030086145465500871930343423349067345459223317670541082507437145028,
   1033852697511935701471958717161345384686864780007950644815465376765641112633127729896054789679378345104211791282374423404790891810247736873947315966224983853986868847619637329079952823985722793136277473245745939662051480805540527682988621,
   10949,
   229665635894187968798941955390799270327081349255561244613494013240884893695036575450126052064932531185533776074337642345593066165350556877366051299925132171635406283351244977049069860914752367761258834217450518145323146291253918564951⟩,
  ⟨18711007267629313116033158719477004934610587003724854308514164442670745803191831322632420030961238642118563624908559101317215945115088830853616302978793399158052951787249549221448823520276138314712139496816444079702444202520111479888107857088401,
   18711007267629313116033158719477004934610587003724854308514164442670745803191831322632420030961238642118563624908559101317215945115088830853616302978793399158052951787249549221448823520276138314712139496816444079702444202520111479888104465993617,
   15691870202205740724971101783602698108029116369877802296710690619693669730740243412527813754910513228137594327354874073174902055446194869888345669993973381795894081766188923757627240404963047912806462048212413143965612847138187062329703079675448,
   3517790872394227328359212637911556506810879614554138120137404915246135523510932713024669788280926659435698571251953271644459675471544415723046772238523386052568794305720841565198352412631755387255999120696026172847607438905306771366679766426795,
   7440921,
   2514609047405464070379615469573861210811213692999140067273145950974448701066955464603430144058946283950409314237922846018314570345954228122092281072379179460741814699229701966204186368158957648409688028067568895754130058657535145152808177⟩,
  ⟨20661084639103054167891648639627991759355567450268150186954150391269408178860546197830770200320692233717255838092013354801537367635701704147283879923966841638888828087006893240248092600061731224241782873131951075360608044734514398619995257194321279711552149579,
   12416372859168338321951488705265747862014395035403164599552129197080565603089849107033767352951103128385615108525300168162120803749118574281785427390631439583723163575627728832598330663396165669230187342357254048266744277225389913112433732316520018480606623950,
   18815099655786107432119023100407418379066279779376276651347377414261817228332404150420638898868942781125437871709587759818197549574017565495815939095125727478664603093311608610908922337397579896374621515986575528052199501449793999611104827401201604134078685253,
   233947459277682139171004933136803899006231511931727316040673595575945318750982754308730910189986004214330461523319846110777105271820421285358176106588365026146683302186968846565602464917846636149777176894290998367126291591798414981436293390710720480686673483,
   1104220865482076,
   18711007267629313116033158719477004934610587003724854308514164442670745803191831322632420030961238642118563624908559101317215945115088830853616302978793399158052951787249549221448823520276138314712139496816444079702444202520111479888107857088401⟩,
  ⟨1259117737466914444809218920271672935338668426037325877836068599519349333764928122441658256132085869609386951264154488965798147108219563196276820339643870575701055629002160660286071321551248912892276008698793147057793868371940159712962560626738325523572118171986888063,
   131681732468126921795857685593012243494071585757184522905593097801575974487667480349092186124789371679286649066981366573047605698219007154967673585835447981392309664068067410386112142317278208104839174169443057408389865444943688602141502082705644896681640642603680709,
   585277807675052644942012001659330066380446294493833876621668927870072579010231317766981304335848391487573810359506269549826335164527559065592351312121627849796410146508540726133556338331888475412294377908780633278672972986068493011336658042555294027308720294173179783,
   210687154011766725830328535951083498536998154576000788161462491920846233700384341741168942086554660469389889008133232340638499689666464834390179679986568583770275779945028024362012469213157985821609796126470806153322013751513418868689009133894071849407347672679838353,
   60941512,
   20661084639103054167891648639627991759355567450268150186954150391269408178860546197830770200320692233717255838092013354801537367635701704147283879923966841638888828087006893240248092600061731224241782873131951075360608044734514398619995257194321279711552149579⟩,
  ⟨27771190214929625145637713960055357550608079850137508211689655391869334779321951978469907854985471318201380863555731163598360504287335369199103429815879937300132879723596680200741589208058257411657104096937726549924312096325055416757986848917884786340287800571520438407031199,
   27771190214929625145637713960055357550608079850137508211689655391869334779321951978469907854985471318201380863555731163598360504287335369199103429815879937300132879723596680200741589208058257411657104096937726549924312096325055416757986848917884786340287798223242482847607199,
   26732946539282075780077687951143394186810673687871783585854247438175954871253202412563304129041349551301041664363883544407235307065627184104999927006958359630431426390436519982926043912082767551915786685857607411109265178165257885669972271779376066286416114628759230837362443,
   11708451806487994482895208637292075097930252126075485070051576403215691412717186385132713891136620840660712224830569561282210585434618606354471082927892779523165572559078561392096755025387084400754342604290755748154460778827621273483656412749945683734134806108823517893797626,
   22056071,
   1259117737466914444809218920271672935338668426037325877836068599519349333764928122441658256132085869609386951264154488965798147108219563196276820339643870575701055629002160660286071321551248912892276008698793147057793868371940159712962560626738325523572118171986888063⟩,
  ⟨3726215859861599477324401342479377992069151523267391595570812620790404588792377485984819162158217910533219334383680590312927707293811256977493335741712009573571085399110520528125462399795597855241749126326200831171761843926387464604201955642622916336704964735218468137686718645944849,
   3020326798483846217404770907287391839076122411810584704562787215604325299655631606556581314556114921156796931115968081058677854088236420643402246819995641818970192092936996818058266470831664558829965813296590509869779435399366484607825804681580186911380466685226090045902558350849653,
   125972745532444441080314248957606859496916552994596996363128746792968522420445801559675118634873023927740275512987002091301108314250815462164792978212298188674605998526778893789105451328582422417974644369304197827975759116634863788406136069705420090563340826980753101785075552697853,
   634423349795020666376945921723599270497889363416142982248414072172566549194081761596775624998866897912189953506048554147492462792075787084140002568531217527537456275365142839634129597115248499913783527640298672316065156617678698686087865691395969173887949434193179650582354552864570,
   134175591,
   27771190214929625145637713960055357550608079850137508211689655391869334779321951978469907854985471318201380863555731163598360504287335369199103429815879937300132879723596680200741589208058257411657104096937726549924312096325055416757986848917884786340287800571520438407031199⟩,
  ⟨3326539740813055279319695478439445160848043025944029398734062681163354284678990511750615755812183459784423192911841055057053616156274343617823269967361946460132434851735124354441332352117354213333124154715983534475163605203327650090251090443271896250467336687171572331620644089647595356854269,
   633058204051906322160879355743255815178620101520668123414654549163227220308880546819895250627760030417634534279106568215612111376900038676184511295205447040028189263141078962475550499787000908428929717495636588696428931017106938467978161381196056639623719378559631354009866968673858020940046,
   2914326422344206579304596500152867860819896474047466782281627374638359842864652501171922720055772299305841680239190135411556131596394700016398874015137718466350533367343673620183878350979090815372107121288004009383414787647984571585888059125010295594580215242983023431043257583789822587216115,
   1492001751233193335832194075221485429792691970375127736644914386129467763083131039491971455374240956541585178987552670044363886951683762929693469117200231479765088950957627671519746783876076741926085772805151016762402778909429512339073386827688279241936580299960302518232837773257637733918837,
   892739408,
   3726215859861599477324401342479377992069151523267391595570812620790404588792377485984819162158217910533219334383680590312927707293811256977493335741712009573571085399110520528125462399795597855241749126326200831171761843926387464604201955642622916336704964735218468137686718645944849⟩,
  ⟨53224635853008884469115127655031122573568688415104470379745002898613668554863848188009852092994935356550771086589456880912857858500389497885172319016816373333716953762633790259909918215980853511193614735285859494553508253851642472252196329680429061819022623416332597826038744929798217202046209,
   1,
   3815577198211872521146900236457733568647449139901290391832178310722832845889501019448480831529302361918461760962611704801237132781489697139438339999138287953275466946267172630692106511456667177660776481599298565971911819918865596996230332959593371629550527776522899523410737046393407920809472,
   8712156435283730451684124723768257254441100579088845748416741497141318282652316487728908153670345508366926907651948566464029824607772611926477668956657833626209551674367930772166496667385909437739803304037264176123628727401897880923056899464393724443054728406002107760945015407089430257230948,
   16,
   3326539740813055279319695478439445160848043025944029398734062681163354284678990511750615755812183459784423192911841055057053616156274343617823269967361946460132434851735124354441332352117354213333124154715983534475163605203327650090251090443271896250467336687171572331620644089647595356854269⟩,
  ⟨166666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666973115787407718389743287319687756063166147032085195077824111522129688083655394527018759830062477161884457703386543300704996634078961916101127019374003,
   96587071305130384556170673921984829569716190941955478079999391307228661598014216734132891790980357292468796725072398412162705448651884220894767271851907789053251474813760710289816711933944511968224462449890704367906042174879080152638031319771512454480634223444345953195230865846904193421683195179280,
   4143074535448226968436698157030473464220777771699908635515878686144683026004229999533880786607365526430578829127969419534152517996878669607950588787934024158908949086356758165745234987264667974093159755967792234600956712761200303996098961468018388181543109972692513290620735893000898798460231173094,
   81357462608537995568308485133151987658975417886840442452538651194695007342507953453785635493016029716283152939681694078553111480902907269362043693855681606330126774978448600346197774062925406511507170128997388245884763658831700929308774975979430339145954515500267309836695590296735993590629073567630,
   3131382,
   53224635853008884469115127655031122573568688415104470379745002898613668554863848188009852092994935356550771086589456880912857858500389497885172319016816373333716953762633790259909918215980853511193614735285859494553508253851642472252196329680429061819022623416332597826038744929798217202046209⟩,
  ⟨999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992029,
   553662505859644046355624342983813986022210584702170800415754953721121324053564222124598286751046191304556148178379350092978976801703667561086159882255262537535659319975365720838247011908678316761157256493452372229016783223802372990549006821180401467621846543315421073867752469540088155845192061169951,
   782782921421392371959881859561759699458418250738746540147393453866516450004362269549736972736879212419620203148570990078544654265903859423689511411627037849197558796750078640284262299613624944317509886681319482607600809026198119943099994363522379459859715363560605580087563809174914523067787062059251,
   162492931647502388874066566924813806970699317695859965765980313191125538123655644772039124694049900823313657989287490458967259845646056719840426648539061483868752014115365595076098066366208586387268731523091456116124684788183469001113583416834989771717015259028054240165850807483524179034436155844556,
   6,
   166666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666973115787407718389743287319687756063166147032085195077824111522129688083655394527018759830062477161884457703386543300704996634078961916101127019374003⟩]

end Ec

theorem small_ok : LeanLab.DtRS1998.Big.chainB [] Ec.small = true := by
  decide +kernel

theorem prime_69 : (10 ^ 300 - 69).Prime :=
  Ec.prime_of small_ok (C := Ec.chain69) (by decide +kernel) (by decide +kernel)

theorem prime_347 : (10 ^ 300 - 347).Prime :=
  Ec.prime_of small_ok (C := Ec.chain347) (by decide +kernel) (by decide +kernel)

theorem prime_3759 : (10 ^ 300 - 3759).Prime :=
  Ec.prime_of small_ok (C := Ec.chain3759) (by decide +kernel) (by decide +kernel)

theorem prime_4191 : (10 ^ 300 - 4191).Prime :=
  Ec.prime_of small_ok (C := Ec.chain4191) (by decide +kernel) (by decide +kernel)

theorem prime_6257 : (10 ^ 300 - 6257).Prime :=
  Ec.prime_of small_ok (C := Ec.chain6257) (by decide +kernel) (by decide +kernel)

theorem prime_6393 : (10 ^ 300 - 6393).Prime :=
  Ec.prime_of small_ok (C := Ec.chain6393) (by decide +kernel) (by decide +kernel)

theorem prime_6411 : (10 ^ 300 - 6411).Prime :=
  Ec.prime_of small_ok (C := Ec.chain6411) (by decide +kernel) (by decide +kernel)

theorem prime_7451 : (10 ^ 300 - 7451).Prime :=
  Ec.prime_of small_ok (C := Ec.chain7451) (by decide +kernel) (by decide +kernel)

theorem prime_7971 : (10 ^ 300 - 7971).Prime :=
  Ec.prime_of small_ok (C := Ec.chain7971) (by decide +kernel) (by decide +kernel)

/-- Step 1 of 8: the primality job on positions 1 to 9 of the batch, the offsets 69 up
to 7971. Proved by the elliptic curve chains above, checked by the kernel. -/
theorem prime_batch0_block0 :
    ∀ a ∈ offsets.take 9, (10 ^ 300 - a).Prime := by
  have e : offsets.take 9 = [69, 347, 3759, 4191, 6257, 6393, 6411, 7451, 7971] := by
    decide +kernel
  intro a ha
  rw [e] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_69
  · exact prime_347
  · exact prime_3759
  · exact prime_4191
  · exact prime_6257
  · exact prime_6393
  · exact prime_6411
  · exact prime_7451
  · exact prime_7971

/-- LEAF. Step 2 of 8: the primality job on positions 10 to 18 of the batch, the
offsets 8531 up to 12131, written as the nine entries after the first nine are
dropped. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block1 :
    ∀ a ∈ (offsets.drop 9).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 9).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 3 of 8: the primality job on positions 19 to 27 of the batch, the
offsets 12789 up to 21327. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block2 :
    ∀ a ∈ (offsets.drop 18).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 18).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 4 of 8: the primality job on positions 28 to 36 of the batch, the
offsets 21927 up to 26373. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block3 :
    ∀ a ∈ (offsets.drop 27).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 27).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 5 of 8: the primality job on positions 37 to 45 of the batch, the
offsets 27527 up to 31961. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block4 :
    ∀ a ∈ (offsets.drop 36).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 36).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 6 of 8: the primality job on positions 46 to 54 of the batch, the
offsets 32751 up to 34733. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block5 :
    ∀ a ∈ (offsets.drop 45).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 45).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 7 of 8: the primality job on positions 55 to 63 of the batch, the
offsets 34977 up to 42821. Each of these nine integers `10 ^ 300 - a` is prime. -/
theorem prime_batch0_block6 :
    ∀ a ∈ (offsets.drop 54).take 9, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 54).take 9, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- LEAF. Step 8 of 8: the primality job on positions 64 to 71, the last eight
entries of the batch, offsets 43203 up to 47777. This block is one entry shorter
than the others because 71 = 7 * 9 + 8. Each of these eight integers
`10 ^ 300 - a` is prime. -/
theorem prime_batch0_block7 :
    ∀ a ∈ (offsets.drop 63).take 8, (10 ^ 300 - a).Prime := by
  have hsub : ∀ a ∈ (offsets.drop 63).take 8, a ∈ offsets.take 71 := by
    decide +kernel
  intro a ha
  exact prime_batch0 a (hsub a ha)

/-- The batch of 71 is the concatenation of the eight blocks, as a list identity
from `List.take_add` and `List.drop_drop`: each step peels off nine entries and
keeps the remaining tail. -/
theorem prime_batch0_split :
    ∀ a ∈ offsets.take 71, (10 ^ 300 - a).Prime := by
  have h0 : offsets.take 71 = offsets.take 9 ++ (offsets.drop 9).take 62 := by
    rw [show 71 = 9 + 62 by norm_num, List.take_add]
  have h1 : (offsets.drop 9).take 62 =
      (offsets.drop 9).take 9 ++ (offsets.drop 18).take 53 := by
    rw [show 62 = 9 + 53 by norm_num, List.take_add, List.drop_drop]
  have h2 : (offsets.drop 18).take 53 =
      (offsets.drop 18).take 9 ++ (offsets.drop 27).take 44 := by
    rw [show 53 = 9 + 44 by norm_num, List.take_add, List.drop_drop]
  have h3 : (offsets.drop 27).take 44 =
      (offsets.drop 27).take 9 ++ (offsets.drop 36).take 35 := by
    rw [show 44 = 9 + 35 by norm_num, List.take_add, List.drop_drop]
  have h4 : (offsets.drop 36).take 35 =
      (offsets.drop 36).take 9 ++ (offsets.drop 45).take 26 := by
    rw [show 35 = 9 + 26 by norm_num, List.take_add, List.drop_drop]
  have h5 : (offsets.drop 45).take 26 =
      (offsets.drop 45).take 9 ++ (offsets.drop 54).take 17 := by
    rw [show 26 = 9 + 17 by norm_num, List.take_add, List.drop_drop]
  have h6 : (offsets.drop 54).take 17 =
      (offsets.drop 54).take 9 ++ (offsets.drop 63).take 8 := by
    rw [show 17 = 9 + 8 by norm_num, List.take_add, List.drop_drop]
  have h : offsets.take 71 =
      offsets.take 9 ++ ((offsets.drop 9).take 9 ++ ((offsets.drop 18).take 9 ++
        ((offsets.drop 27).take 9 ++ ((offsets.drop 36).take 9 ++
          ((offsets.drop 45).take 9 ++ ((offsets.drop 54).take 9 ++
            (offsets.drop 63).take 8)))))) := by
    rw [h0, h1, h2, h3, h4, h5, h6]
  intro a ha
  rw [h] at ha
  simp only [List.mem_append] at ha
  rcases ha with hA | hB | hC | hD | hE | hF | hG | hH
  · exact prime_batch0_block0 a hA
  · exact prime_batch0_block1 a hB
  · exact prime_batch0_block2 a hC
  · exact prime_batch0_block3 a hD
  · exact prime_batch0_block4 a hE
  · exact prime_batch0_block5 a hF
  · exact prime_batch0_block6 a hG
  · exact prime_batch0_block7 a hH

#print axioms prime_batch0_split
#print axioms prime_batch0_block0

#print axioms prime_batch0_block1
#print axioms prime_batch0_block2
#print axioms prime_batch0_block3
#print axioms prime_batch0_block4
#print axioms prime_batch0_block5
#print axioms prime_batch0_block6
#print axioms prime_batch0_block7

end LeanLab.DtRS1998.Decomp455a
