/-
Split of row230_qN_prime into a Pocklington certificate.

The predecessor of the target is 2 ^ 2 * 3 ^ 3 * 5 * 167 * 2978323 times one
219-digit cofactor. The product of those prime powers is the whole predecessor,
so it clears the square-size test. Witness base 2 satisfies the power identity
and every gcd identity. The five small primes are decided in the helper. The
cofactor remains as a minFac identity, a shorter integer than the target.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2EndpointLeaves
import LeanLab.DtRS1998.Pock

namespace LeanLab.DtRS1998.Table2EndpointLeaves

open LeanLab.DtRS1998.Big
open LeanLab.Verifications.Pratt

set_option maxHeartbeats 0
set_option maxRecDepth 100000


open WeierstrassCurve
open WeierstrassCurve.Affine

open WeierstrassCurve
open WeierstrassCurve.Affine


private lemma ecpp_negY_short (F : Type*) [Field F] (a b x y : F) :
    negY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private lemma ecpp_slope_short_neq (F : Type*) [Field F] [DecidableEq F] (a b x y : F)
    (hy : y ≠ negY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x y) :
    slope (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x x y y = (3*x^2 + a) / (2*y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (x₁ := x) (x₂ := x) rfl hy]
  simp only [WeierstrassCurve.Affine.negY]
  ring_nf

private lemma ecpp_dbl_field (F : Type*) [Field F] [DecidableEq F] (a b : F)
    (h2 : (2 : F) ≠ 0)
    (X Y Z : F) (hZ : Z ≠ 0)
    (hns : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X / Z^2) (Y / Z^3)) :
    let M := 3*X^2 + a*Z^4
    let S := 4*X*Y^2
    let X3 := M^2 - 2*S
    let Y3 := M*(S - X3) - 8*Y^4
    let Z3 := 2*Y*Z
    (Z3 = 0 → Point.some (X / Z^2) (Y / Z^3) hns +
        Point.some (X / Z^2) (Y / Z^3) hns = 0)
    ∧ (Z3 ≠ 0 → ∃ (h3 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X3 / Z3^2) (Y3 / Z3^3)),
        Point.some (X3 / Z3^2) (Y3 / Z3^3) h3 =
          Point.some (X / Z^2) (Y / Z^3) hns +
          Point.some (X / Z^2) (Y / Z^3) hns) := by
  intro M S X3 Y3 Z3
  set x := X / Z^2 with hxdef
  set y := Y / Z^3 with hydef
  constructor
  · intro hZ3
    have hY : Y = 0 := by
      have h : 2 * Y * Z = 0 := by simpa [Z3] using hZ3
      rcases mul_eq_zero.mp h with h' | hZ'
      · rcases mul_eq_zero.mp h' with h2' | hY
        · exact absurd h2' h2
        · exact hY
      · exact absurd hZ' hZ
    have hy : y = 0 := by simp [hydef, hY]
    have hneg : y = negY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x y := by
      rw [ecpp_negY_short, hy, neg_zero]
    have hsum := Point.add_self_of_Y_eq (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (x₁ := x) (y₁ := y)
      (h₁ := hns) hneg
    simpa [hxdef, hydef] using hsum
  · intro hZ3
    have hY0 : Y ≠ 0 := by
      intro hY
      apply hZ3
      simp [Z3, hY]
    have hyne : y ≠ 0 := by
      intro h
      apply hY0
      have h' : Y / Z^3 = 0 := by simpa [hydef] using h
      rw [div_eq_zero_iff] at h'
      rcases h' with h' | h'
      · exact h'
      · exact absurd h' (pow_ne_zero 3 hZ)
    have hyneg : y ≠ negY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x y := by
      rw [ecpp_negY_short]
      intro h
      have hmul : (2 : F) * y = 0 := by
        have : y + y = 0 := by linear_combination h
        simpa [two_mul] using this
      rcases mul_eq_zero.mp hmul with h2' | h'
      · exact h2 h2'
      · exact hyne h'
    set ℓ := slope (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x x y y with hℓdef
    have hℓ : ℓ = (3*X^2 + a*Z^4) / (2*Y*Z) := by
      rw [hℓdef, ecpp_slope_short_neq F a b x y hyneg]
      simp only [hxdef, hydef]
      have hYZ : (2:F) * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY0) hZ
      field_simp [hZ, hY0, hYZ]
    have hxeq : X3 / Z3^2 = addX (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x x ℓ := by
      simp only [X3, Z3, M, S, addX, hxdef, hydef]
      rw [hℓ]
      have hYZ : (2:F) * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY0) hZ
      field_simp [hZ, hY0, hYZ]
      ring_nf
    have hyeq : Y3 / Z3^3 = addY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x x y ℓ := by
      simp only [Y3, X3, Z3, M, S, addY, negY, negAddY, addX, hxdef, hydef]
      rw [hℓ]
      have hYZ : (2:F) * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY0) hZ
      field_simp [hZ, hY0, hYZ]
      ring_nf
    have hns3 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X3 / Z3^2) (Y3 / Z3^3) := by
      rw [hxeq, hyeq]
      exact nonsingular_add (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) hns hns (fun h => hyneg h.2)
    refine ⟨hns3, ?_⟩
    have hsum := Point.add_self_of_Y_ne (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (x₁ := x) (y₁ := y)
      (h₁ := hns) hyneg
    rw [hsum]
    simp only [Point.some.injEq]
    exact ⟨by simpa [hℓdef] using hxeq, by simpa [hℓdef] using hyeq⟩

private lemma ecpp_add_field_cases (F : Type*) [Field F] [DecidableEq F] (a b : F)
    (X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hns1 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X1 / Z1^2) (Y1 / Z1^3))
    (hns2 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X2 / Z2^2) (Y2 / Z2^3)) :
    let U1 := X1 * Z2^2
    let S1 := Y1 * Z2^3
    let H := X2 * Z1^2 - X1 * Z2^2
    let R := Y2 * Z1^3 - Y1 * Z2^3
    let X3 := R^2 - H^3 - 2*U1*H^2
    let Y3 := R*(U1*H^2 - X3) - S1*H^3
    let Z3 := H*Z1*Z2
    ((H = 0 ∧ R = 0) →
       Point.some (X1 / Z1^2) (Y1 / Z1^3) hns1 =
       Point.some (X2 / Z2^2) (Y2 / Z2^3) hns2)
    ∧ ((H = 0 ∧ R ≠ 0) →
       Point.some (X1 / Z1^2) (Y1 / Z1^3) hns1 +
       Point.some (X2 / Z2^2) (Y2 / Z2^3) hns2 = 0)
    ∧ ((H ≠ 0) →
       Z3 ≠ 0 ∧ ∃ (h3 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X3 / Z3^2) (Y3 / Z3^3)),
        Point.some (X3 / Z3^2) (Y3 / Z3^3) h3 =
          Point.some (X1 / Z1^2) (Y1 / Z1^3) hns1 +
          Point.some (X2 / Z2^2) (Y2 / Z2^3) hns2) := by
  intro U1 S1 H R X3 Y3 Z3
  set x1 := X1 / Z1^2 with hx1
  set y1 := Y1 / Z1^3 with hy1
  set x2 := X2 / Z2^2 with hx2
  set y2 := Y2 / Z2^3 with hy2
  have hprod : Z1^2 * Z2^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2)
  have hprod3 : Z1^3 * Z2^3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hZ1) (pow_ne_zero 3 hZ2)
  have hX1 : X1 = x1 * Z1^2 := by
    rw [hx1]; field_simp [hZ1]
  have hX2 : X2 = x2 * Z2^2 := by
    rw [hx2]; field_simp [hZ2]
  have hY1 : Y1 = y1 * Z1^3 := by
    rw [hy1]; field_simp [hZ1]
  have hY2 : Y2 = y2 * Z2^3 := by
    rw [hy2]; field_simp [hZ2]
  have hU1 : U1 = x1 * (Z1^2 * Z2^2) := by
    simp only [U1]; rw [hX1]; ring
  have hS1 : S1 = y1 * (Z1^3 * Z2^3) := by
    simp only [S1]; rw [hY1]; ring
  have hHval : H = Z1^2 * Z2^2 * (x2 - x1) := by
    simp only [H]; rw [hX2, hX1]; ring
  have hRval : R = Z1^3 * Z2^3 * (y2 - y1) := by
    simp only [R]; rw [hY2, hY1]; ring
  have hx_eq_of_H : H = 0 → x1 = x2 := by
    intro hH0
    have h := hHval
    rw [hH0] at h
    have hzero : x2 - x1 = 0 := by
      rcases mul_eq_zero.mp h.symm with hp | hsub
      · exact absurd hp hprod
      · exact hsub
    exact (sub_eq_zero.mp hzero).symm
  have hy_eq_of_R : R = 0 → y1 = y2 := by
    intro hR0
    have h := hRval
    rw [hR0] at h
    have hzero : y2 - y1 = 0 := by
      rcases mul_eq_zero.mp h.symm with hp | hsub
      · exact absurd hp hprod3
      · exact hsub
    exact (sub_eq_zero.mp hzero).symm
  constructor
  · rintro ⟨hH0, hR0⟩
    have hxeq : x1 = x2 := hx_eq_of_H hH0
    have hyeq : y1 = y2 := hy_eq_of_R hR0
    simp only [Point.some.injEq]
    exact ⟨by simpa [hx1, hx2] using hxeq, by simpa [hy1, hy2] using hyeq⟩
  · constructor
    · rintro ⟨hH0, hRne⟩
      have hxeq : x1 = x2 := hx_eq_of_H hH0
      have hyne : y1 ≠ y2 := by
        intro hy
        apply hRne
        rw [hRval, hy, sub_self, mul_zero]
      have hyn : y1 = negY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x2 y2 := by
        rcases Y_eq_of_X_eq (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) hns1.1 hns2.1 hxeq with h | h
        · exact absurd h hyne
        · exact h
      have hsum := Point.add_of_Y_eq (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (h₁ := hns1) (h₂ := hns2) hxeq hyn
      simpa [hx1, hy1, hx2, hy2] using hsum
    · intro hHne
      have hxne : x1 ≠ x2 := by
        intro h
        apply hHne
        rw [hHval, h, sub_self, mul_zero]
      have hZ3ne : Z3 ≠ 0 := by
        simp only [Z3]
        exact mul_ne_zero (mul_ne_zero hHne hZ1) hZ2
      set ℓ := slope (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x1 x2 y1 y2 with hℓdef
      have hℓ : ℓ = R / (H * Z1 * Z2) := by
        rw [hℓdef, slope_of_X_ne (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) hxne]
        rw [hRval, hHval]
        field_simp [hHne, hZ1, hZ2]
        ring
      have hxdiff : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxne)
      have hxeq : X3 / Z3^2 = addX (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x1 x2 ℓ := by
        rw [hℓ]
        simp only [X3, Z3, addX]
        rw [hHval, hRval, hU1]
        field_simp [hZ1, hZ2, hxdiff]
        ring
      have hyeq : Y3 / Z3^3 = addY (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) x1 x2 y1 ℓ := by
        rw [hℓ]
        simp only [Y3, X3, Z3, addY, negY, negAddY, addX]
        rw [hHval, hRval, hU1, hS1]
        field_simp [hZ1, hZ2, hxdiff]
        ring
      have hns3 : Nonsingular (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (X3 / Z3^2) (Y3 / Z3^3) := by
        rw [hxeq, hyeq]
        exact nonsingular_add (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) hns1 hns2 (fun h => hxne h.1)
      refine ⟨hZ3ne, hns3, ?_⟩
      have hsum := Point.add_of_X_ne (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) (h₁ := hns1) (h₂ := hns2) hxne
      rw [hsum]
      simp only [Point.some.injEq]
      exact ⟨by simpa [hℓdef] using hxeq, by simpa [hℓdef] using hyeq⟩



open WeierstrassCurve
open WeierstrassCurve.Affine


private lemma ecpp_nsmul_mul_left {G : Type*} [AddCommMonoid G] (m n : ℕ) (x : G) :
    (m * n) • x = m • (n • x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_nsmul, ih, add_nsmul, one_nsmul]

private theorem ecpp_fold_step_good
      (N p : ℕ) [Fact p.Prime] [DecidableEq (ZMod p)]
    (φ : ZMod N →+* ZMod p) (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (Q0 : Point W)
    (Inv : (ZMod N × ZMod N × ZMod N) → Point W → Prop)
    (step : ((ZMod N × ZMod N × ZMod N) × ZMod N) → ℕ →
            ((ZMod N × ZMod N × ZMod N) × ZMod N))
    (hstep_corr : ∀ (P : ZMod N × ZMod N × ZMod N) (A : Point W) (prod : ZMod N) (bit : ℕ),
       Inv P A → (bit = 0 ∨ bit = 1) → φ prod ≠ 0 →
       φ (step (P, prod) bit).2 ≠ 0 →
       Inv (step (P, prod) bit).1 (2 • A + bit • Q0))
    (hstep_factor : ∀ (st : (ZMod N × ZMod N × ZMod N) × ZMod N) (bit : ℕ),
       ∃ g : ZMod N, (step st bit).2 = st.2 * g)
    (bits : List ℕ) (st : (ZMod N × ZMod N × ZMod N) × ZMod N) (A : Point W)
    (hbits : bits.all (fun z => z = 0 ∨ z = 1) = true)
    (hInv : Inv st.1 A)
    (hprod0 : φ st.2 ≠ 0)
    (hprod : φ (List.foldl step st bits).2 ≠ 0) :
    Inv (List.foldl step st bits).1
      (2 ^ bits.length • A + (bits.foldl (fun acc z => 2 * acc + z) 0) • Q0) := by
  have hfactor : ∀ (bs : List ℕ) (st0 : (ZMod N × ZMod N × ZMod N) × ZMod N),
      ∃ w : ZMod N, (List.foldl step st0 bs).2 = st0.2 * w := by
    intro bs
    induction bs with
    | nil =>
      intro st0
      exact ⟨1, by simp⟩
    | cons b bs ih =>
      intro st0
      rcases hstep_factor st0 b with ⟨g, hg⟩
      rcases ih (step st0 b) with ⟨w, hw⟩
      refine ⟨g * w, ?_⟩
      have h1 : List.foldl step st0 (b :: bs) = List.foldl step (step st0 b) bs := rfl
      rw [h1, hw, hg]
      ring
  induction bits generalizing st A with
  | nil =>
    simpa using hInv
  | cons b bs ih =>
    have hb01 : b = 0 ∨ b = 1 := by
      have := (List.all_eq_true.mp hbits) b (by simp)
      simpa using this
    have hbs : bs.all (fun z => z = 0 ∨ z = 1) = true := by
      have := hbits
      simp only [List.all_cons, Bool.and_eq_true] at this
      exact this.2
    have hfold : List.foldl step st (b :: bs) = List.foldl step (step st b) bs := rfl
    rw [hfold] at hprod ⊢
    set st1 := step st b with hst1
    have hst1_prod : φ st1.2 ≠ 0 := by
      rcases hfactor bs st1 with ⟨w, hw⟩
      intro hzero
      apply hprod
      rw [hw, map_mul, hzero, zero_mul]
    have hInv1 : Inv st1.1 (2 • A + b • Q0) :=
      hstep_corr st.1 A st.2 b hInv hb01 hprod0 hst1_prod
    have hres := ih st1 (2 • A + b • Q0) hbs hInv1 hst1_prod hprod
    -- scalar arithmetic
    have heval : (b :: bs).foldl (fun acc z => 2 * acc + z) 0 =
        2 ^ bs.length * b + bs.foldl (fun acc z => 2 * acc + z) 0 := by
      simp only [List.foldl_cons]
      -- foldl starting from b
      have hgen : ∀ (l : List ℕ) (s : ℕ),
          l.foldl (fun acc z => 2 * acc + z) s =
            2 ^ l.length * s + l.foldl (fun acc z => 2 * acc + z) 0 := by
        intro l
        induction l with
        | nil => intro s; simp
        | cons x xs ih =>
          intro s
          simp only [List.foldl_cons, List.length_cons]
          rw [ih (2 * s + x), ih (2 * 0 + x)]
          ring
      simpa using hgen bs b
    have hscal : 2 ^ (bs.length + 1) • A + (2 ^ bs.length * b + bs.foldl (fun acc z => 2 * acc + z) 0) • Q0 =
        2 ^ bs.length • (2 • A + b • Q0) + (bs.foldl (fun acc z => 2 * acc + z) 0) • Q0 := by
      rw [pow_succ, ecpp_nsmul_mul_left, add_nsmul, ecpp_nsmul_mul_left, nsmul_add]
      simp only [add_assoc]
    rw [List.length_cons, heval, hscal]
    exact hres


private lemma ecpp_shortW_isElliptic (F : Type*) [Field F] (a b : F)
    (h2 : (2 : F) ≠ 0) (hd : 4 * a^3 + 27 * b^2 ≠ 0) :
    (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)).IsElliptic := by
  refine ⟨?isUnit⟩
  have hΔ : (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)).Δ = -16 * (4 * a^3 + 27 * b^2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hne : -16 * (4 * a^3 + 27 * b^2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hd
  exact isUnit_iff_ne_zero.mpr hne

private lemma ecpp_order_contra (p N m s q : ℕ) [Fact p.Prime] [DecidableEq (ZMod p)]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] [Finite (Point W)] (Q0 : Point W)
    (hN2 : 2 ≤ N) (hq : q.Prime) (hms : m = s * q)
    (hbound : 2 * Nat.sqrt N + 2 < q)
    (hpmin : p = N.minFac) (hNnp : ¬ N.Prime)
    (hcard : Nat.card (Point W) ≤ 2 * p + 1)
    (hmO : m • Q0 = 0) (hsne : s • Q0 ≠ 0) : False := by
  have hpN : p ∣ N := by rw [hpmin]; exact Nat.minFac_dvd N
  have hp2le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpsq : p * p ≤ N := by
    rw [hpmin]
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hNnp
  have hple : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hpsq
  let d := addOrderOf Q0
  have hdvdm : d ∣ m := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hmO
  have hqdvd : q ∣ d := by
    by_contra hqnd
    have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqnd).symm
    have hds : d ∣ s := by
      rw [hms] at hdvdm
      exact hcop.dvd_mul_right.mp hdvdm
    exact hsne ((addOrderOf_dvd_iff_nsmul_eq_zero).mp hds)
  haveI : Nonempty (Point W) := ⟨0⟩
  have hd_pos : 0 < d :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_natCard Q0) Nat.card_pos
  have hq_le_d : q ≤ d := Nat.le_of_dvd hd_pos hqdvd
  have hd_le_card : d ≤ Nat.card (Point W) :=
    Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard Q0)
  have hle : q ≤ 2 * p + 1 := le_trans (le_trans hq_le_d hd_le_card) hcard
  omega

private lemma ecpp_point_inj_dev (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a b : F) :
    ∃ f : Point (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F)) → Option (F × Bool), Function.Injective f := by
  classical
  set W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F) with hW
  let r : F → F := fun x => if h : ∃ y, Equation W x y then Classical.choose h else 0
  have hr : ∀ x, (∃ y, Equation W x y) → Equation W x (r x) := by
    intro x hx
    simp only [r, dif_pos hx]
    exact Classical.choose_spec hx
  let f : Point W → Option (F × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y h => some (x, decide (y = r x))
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => simp [f] at hPQ
    | some x1 y1 h1 =>
      cases Q with
      | zero => simp [f] at hPQ
      | some x2 y2 h2 =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at hPQ
        rcases hPQ with ⟨hx, hb⟩
        subst hx
        have he1 : Equation W x1 y1 := h1.1
        have he2 : Equation W x1 y2 := h2.1
        have hy : y1 = y2 := by
          by_cases hry1 : y1 = r x1
          · have hb' : decide (y2 = r x1) = true := by
              simpa [hry1] using hb.symm
            have hy2 : y2 = r x1 := of_decide_eq_true hb'
            exact hry1.trans hy2.symm
          · have hb' : decide (y2 = r x1) = false := by
              have hdr : (decide (y1 = r x1)) = false := decide_eq_false hry1
              simpa [hdr] using hb
            have hry2 : ¬ y2 = r x1 := of_decide_eq_false hb'
            have hex : ∃ y, Equation W x1 y := ⟨y1, he1⟩
            have hrroot : Equation W x1 (r x1) := hr x1 hex
            have hsq1 : y1^2 = x1^3 + a*x1 + b := by
              have := (equation_iff (W := W) x1 y1).mp he1
              simpa [W] using this
            have hsqr : (r x1)^2 = x1^3 + a*x1 + b := by
              have := (equation_iff (W := W) x1 (r x1)).mp hrroot
              simpa [W] using this
            have hsq2 : y2^2 = x1^3 + a*x1 + b := by
              have := (equation_iff (W := W) x1 y2).mp he2
              simpa [W] using this
            have h1eq : (y1 - r x1) * (y1 + r x1) = 0 := by
              calc (y1 - r x1) * (y1 + r x1) = y1^2 - (r x1)^2 := by ring
                _ = 0 := by rw [hsq1, hsqr, sub_self]
            have h2eq : (y2 - r x1) * (y2 + r x1) = 0 := by
              calc (y2 - r x1) * (y2 + r x1) = y2^2 - (r x1)^2 := by ring
                _ = 0 := by rw [hsq2, hsqr, sub_self]
            have hy1neg : y1 + r x1 = 0 := by
              rcases mul_eq_zero.mp h1eq with h | h
              · exact absurd (sub_eq_zero.mp h) hry1
              · exact h
            have hy2neg : y2 + r x1 = 0 := by
              rcases mul_eq_zero.mp h2eq with h | h
              · exact absurd (sub_eq_zero.mp h) hry2
              · exact h
            linear_combination hy1neg - hy2neg
        rw [Point.some.injEq]
        exact ⟨rfl, hy⟩
  exact ⟨f, hf⟩

private lemma ecpp_card_point_le_dev (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a b : F) :
    Nat.card (Point (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve F))) ≤ 2 * Fintype.card F + 1 := by
  obtain ⟨f, hf⟩ := ecpp_point_inj_dev F a b
  have hle := Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (Option (F × Bool)) = 2 * Fintype.card F + 1 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, mul_comm, add_comm]
  rw [hcard] at hle
  exact hle


private lemma ecpp_mul_ne_zero_left {F : Type*} [Field F] {a b : F} (h : a * b ≠ 0) : a ≠ 0 :=
  fun ha => h (by rw [ha, zero_mul])

private lemma ecpp_mul_ne_zero_right {F : Type*} [Field F] {a b : F} (h : a * b ≠ 0) : b ≠ 0 :=
  fun hb => h (by rw [hb, mul_zero])

private lemma ecpp_ne_zero_of_mul4_eq_one {F : Type*} [Field F] {a b c d : F}
    (h : a * b * c * d = 1) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hz <;> rw [hz] at h <;> simp at h

private theorem ecpp_step
    (N m s q : ℕ) (a b x y inv : ZMod N) (bitsM bitsS : List ℕ)
    (hN2 : 2 ≤ N) (hNodd : N % 2 = 1)
    (hms : m = s * q)
    (ht : let d := if m ≤ N + 1 then N + 1 - m else m - (N + 1); d * d < 4 * N)
    (hqbound : 2 * Nat.sqrt N + 2 < q)
    (hq : q.Prime)
    (hcheck :
      (let dbl : (ZMod N × ZMod N × ZMod N) → (ZMod N × ZMod N × ZMod N) × ZMod N :=
        fun P =>
          if P.2.2 = 0 then ((0, 1, 0), 1) else
            let X := P.1
            let Y := P.2.1
            let Z := P.2.2
            let M := 3 * X^2 + a * Z^4
            let S := 4 * X * Y^2
            let X3 := M^2 - 2 * S
            let Y3 := M * (S - X3) - 8 * Y^4
            let Z3 := 2 * Y * Z
            if Z3 = 0 then ((0, 1, 0), 1) else ((X3, Y3, Z3), Z3)
       let add : (ZMod N × ZMod N × ZMod N) → (ZMod N × ZMod N × ZMod N) →
           (ZMod N × ZMod N × ZMod N) × ZMod N :=
        fun P Q =>
          if P.2.2 = 0 then (Q, 1) else
          if Q.2.2 = 0 then (P, 1) else
            let X1 := P.1
            let Y1 := P.2.1
            let Z1 := P.2.2
            let X2 := Q.1
            let Y2 := Q.2.1
            let Z2 := Q.2.2
            let U1 := X1 * Z2^2
            let S1 := Y1 * Z2^3
            let H := X2 * Z1^2 - X1 * Z2^2
            let R := Y2 * Z1^3 - Y1 * Z2^3
            let X3 := R^2 - H^3 - 2 * U1 * H^2
            let Y3 := R * (U1 * H^2 - X3) - S1 * H^3
            let Z3 := H * Z1 * Z2
            if H = 0 then
              if R = 0 then dbl P else ((0, 1, 0), R)
            else
              if Z3 = 0 then ((0, 1, 0), H) else ((X3, Y3, Z3), H * Z3)
       let P0 : ZMod N × ZMod N × ZMod N := (x, y, 1)
       let step : ((ZMod N × ZMod N × ZMod N) × ZMod N) → ℕ →
           ((ZMod N × ZMod N × ZMod N) × ZMod N) :=
        fun st bit =>
          let d := dbl st.1
          let st1 := (d.1, st.2 * d.2)
          if bit = 1 then
            let e := add st1.1 P0
            (e.1, st1.2 * e.2)
          else st1
       let run : List ℕ → ((ZMod N × ZMod N × ZMod N) × ZMod N) :=
        fun bits => List.foldl step ((0, 1, 0), 1) bits
       let rm := run bitsM
       let rs := run bitsS
       let prod := rm.2 * rs.2 * (4 * a^3 + 27 * b^2) * inv
       (bitsM.foldl (fun acc z => 2 * acc + z) 0 = m ∧
        bitsS.foldl (fun acc z => 2 * acc + z) 0 = s ∧
        bitsM.all (fun z => z = 0 ∨ z = 1) = true ∧
        bitsS.all (fun z => z = 0 ∨ z = 1) = true ∧
        y * y = x * x * x + a * x + b ∧
        rm.1 = (0, 1, 0) ∧
        rs.1.2.2 ≠ 0 ∧
        prod = 1))) : N.Prime := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  let dbl : (ZMod N × ZMod N × ZMod N) → (ZMod N × ZMod N × ZMod N) × ZMod N :=
    fun P =>
      if P.2.2 = 0 then ((0, 1, 0), 1) else
        let X := P.1
        let Y := P.2.1
        let Z := P.2.2
        let M := 3 * X^2 + a * Z^4
        let S := 4 * X * Y^2
        let X3 := M^2 - 2 * S
        let Y3 := M * (S - X3) - 8 * Y^4
        let Z3 := 2 * Y * Z
        if Z3 = 0 then ((0, 1, 0), 1) else ((X3, Y3, Z3), Z3)
  let add : (ZMod N × ZMod N × ZMod N) → (ZMod N × ZMod N × ZMod N) →
      (ZMod N × ZMod N × ZMod N) × ZMod N :=
    fun P Q =>
      if P.2.2 = 0 then (Q, 1) else
      if Q.2.2 = 0 then (P, 1) else
        let X1 := P.1
        let Y1 := P.2.1
        let Z1 := P.2.2
        let X2 := Q.1
        let Y2 := Q.2.1
        let Z2 := Q.2.2
        let U1 := X1 * Z2^2
        let S1 := Y1 * Z2^3
        let H := X2 * Z1^2 - X1 * Z2^2
        let R := Y2 * Z1^3 - Y1 * Z2^3
        let X3 := R^2 - H^3 - 2 * U1 * H^2
        let Y3 := R * (U1 * H^2 - X3) - S1 * H^3
        let Z3 := H * Z1 * Z2
        if H = 0 then
          if R = 0 then dbl P else ((0, 1, 0), R)
        else
          if Z3 = 0 then ((0, 1, 0), H) else ((X3, Y3, Z3), H * Z3)
  let P0 : ZMod N × ZMod N × ZMod N := (x, y, 1)
  let step : ((ZMod N × ZMod N × ZMod N) × ZMod N) → ℕ →
      ((ZMod N × ZMod N × ZMod N) × ZMod N) :=
    fun st bit =>
      let d := dbl st.1
      let st1 := (d.1, st.2 * d.2)
      if bit = 1 then
        let e := add st1.1 P0
        (e.1, st1.2 * e.2)
      else st1
  let run : List ℕ → ((ZMod N × ZMod N × ZMod N) × ZMod N) :=
    fun bits => List.foldl step ((0, 1, 0), 1) bits
  let rm := run bitsM
  let rs := run bitsS
  let prod := rm.2 * rs.2 * (4 * a^3 + 27 * b^2) * inv
  change (bitsM.foldl (fun acc z => 2 * acc + z) 0 = m ∧
        bitsS.foldl (fun acc z => 2 * acc + z) 0 = s ∧
        bitsM.all (fun z => z = 0 ∨ z = 1) = true ∧
        bitsS.all (fun z => z = 0 ∨ z = 1) = true ∧
        y * y = x * x * x + a * x + b ∧
        rm.1 = (0, 1, 0) ∧
        rs.1.2.2 ≠ 0 ∧
        prod = 1) at hcheck
  rcases hcheck with ⟨hfoldM, hfoldS, hbitsM, hbitsS, hcurve, hmO, hsne, hprodEq⟩
  by_contra hNnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2ne : p ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ N := by rw [← h2]; exact hpN
    have hmod : N % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨by have := hp.two_le; omega⟩
  haveI : Fact (1 < p) := ⟨by have := hp.two_le; omega⟩
  let φ : ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  let aF : ZMod p := φ a
  let bF : ZMod p := φ b
  let W : WeierstrassCurve (ZMod p) := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := aF, a₆ := bF } : WeierstrassCurve (ZMod p))
  have hφprod : φ rm.2 * φ rs.2 * φ (4 * a^3 + 27 * b^2) * φ inv = 1 := by
    have := congrArg φ hprodEq
    simpa [prod, map_mul] using this
  have hnes := ecpp_ne_zero_of_mul4_eq_one hφprod
  have hrm_ne : φ rm.2 ≠ 0 := hnes.1
  have hrs_ne : φ rs.2 ≠ 0 := hnes.2.1
  have hdisc_ne : φ (4 * a^3 + 27 * b^2) ≠ 0 := hnes.2.2.1
  have hinv_ne : φ inv ≠ 0 := hnes.2.2.2
  have hdiscF : 4 * aF^3 + 27 * bF^2 ≠ 0 := by
    have := hdisc_ne
    have heq : φ (4 * a^3 + 27 * b^2) = 4 * aF^3 + 27 * bF^2 := by
      simp [aF, bF, map_add, map_mul, map_pow, map_ofNat]
    rwa [heq] at this
  have h2F : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have hEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    exact hp2ne hEq
  haveI hWe : W.IsElliptic := ecpp_shortW_isElliptic (ZMod p) aF bF h2F hdiscF
  have hWΔ : W.Δ ≠ 0 := (isUnit_Δ (W := W)).ne_zero
  have hcurveF : Equation W (φ x) (φ y) := by
    rw [equation_iff]
    simp only [W, mul_zero, add_zero, zero_mul]
    have h := congrArg φ hcurve
    simp only [aF, bF, map_add, map_mul, map_pow, map_ofNat] at h ⊢
    ring_nf at h ⊢
    exact h
  have hns0 : Nonsingular W (φ x) (φ y) :=
    (equation_iff_nonsingular_of_Δ_ne_zero (W := W) hWΔ).mp hcurveF
  let Q0 : Point W := Point.some (φ x) (φ y) hns0
  let Inv : (ZMod N × ZMod N × ZMod N) → Point W → Prop := fun P A =>
    (P = (0, 1, 0) ∧ A = 0) ∨
    (P.2.2 ≠ 0 ∧ φ P.2.2 ≠ 0 ∧
      ∃ (h : Nonsingular W (φ P.1 / (φ P.2.2)^2) (φ P.2.1 / (φ P.2.2)^3)),
        A = Point.some (φ P.1 / (φ P.2.2)^2) (φ P.2.1 / (φ P.2.2)^3) h)
  have hP0 : Inv P0 Q0 := by
    right
    refine ⟨?_, ?_, ?_⟩
    · show (1 : ZMod N) ≠ 0
      exact one_ne_zero
    · show φ (1 : ZMod N) ≠ 0
      simpa using (one_ne_zero : (1 : ZMod p) ≠ 0)
    · have hnsP : Nonsingular W (φ P0.1 / (φ P0.2.2)^2) (φ P0.2.1 / (φ P0.2.2)^3) := by
        simpa [P0] using hns0
      refine ⟨hnsP, ?_⟩
      simp [P0, Q0]
  have hdbl_ok : ∀ (P : ZMod N × ZMod N × ZMod N) (A : Point W)
      (f : ZMod N) (P' : ZMod N × ZMod N × ZMod N),
      Inv P A → dbl P = (P', f) → φ f ≠ 0 → Inv P' (A + A) := by
    intro P A f P' hInv hdbl hf
    rcases P with ⟨X, Y, Z⟩
    rcases hInv with ⟨hPzero, hA0⟩ | ⟨hZnz, hZφ, hns, hAeq⟩
    · simp only [Prod.mk.injEq] at hPzero
      rcases hPzero with ⟨rfl, rfl, rfl⟩
      simp only [hA0]
      have hd0 : dbl (0, 1, 0) = ((0, 1, 0), (1 : ZMod N)) := by
        simp [dbl]
      rw [hd0] at hdbl
      simp only [Prod.mk.injEq] at hdbl
      rcases hdbl with ⟨rfl, rfl⟩
      left; simp
    · let M : ZMod N := 3 * X^2 + a * Z^4
      let S : ZMod N := 4 * X * Y^2
      let X3 : ZMod N := M^2 - 2 * S
      let Y3 : ZMod N := M * (S - X3) - 8 * Y^4
      let Z3 : ZMod N := 2 * Y * Z
      have hdbl' : (P', f) = (if Z3 = 0 then ((0, 1, 0), (1 : ZMod N)) else ((X3, Y3, Z3), Z3)) := by
        rw [← hdbl]
        simp only [dbl]
        rw [if_neg hZnz]
      by_cases hZ3 : Z3 = 0
      · rw [if_pos hZ3] at hdbl'
        simp only [Prod.mk.injEq] at hdbl'
        rcases hdbl' with ⟨hP', hf'⟩
        subst P'; subst f
        have hZ3F : 2 * (φ Y) * (φ Z) = 0 := by
          have := congrArg φ hZ3
          simpa [Z3, map_mul, map_ofNat] using this
        have hgeom := ecpp_dbl_field (ZMod p) aF bF h2F (φ X) (φ Y) (φ Z) hZφ hns
        dsimp only at hgeom
        have hsum := hgeom.1 hZ3F
        left
        refine ⟨rfl, ?_⟩
        rw [hAeq]
        simpa [mul_add] using hsum
      · rw [if_neg hZ3] at hdbl'
        simp only [Prod.mk.injEq] at hdbl'
        rcases hdbl' with ⟨hP', hf'⟩
        subst P'; subst f
        have hZ3F : 2 * (φ Y) * (φ Z) ≠ 0 := by
          have := hf
          simpa [Z3, map_mul, map_ofNat] using this
        have hgeom := ecpp_dbl_field (ZMod p) aF bF h2F (φ X) (φ Y) (φ Z) hZφ hns
        dsimp only at hgeom
        obtain ⟨h3, heq3⟩ := hgeom.2 hZ3F
        have hMφ : φ M = 3 * (φ X)^2 + aF * (φ Z)^4 := by
          simp only [M, aF, map_add, map_mul, map_pow, map_natCast, map_ofNat]
        have hSφ : φ S = 4 * (φ X) * (φ Y)^2 := by
          simp only [S, map_mul, map_pow, map_natCast, map_ofNat]
        have hX3φ : φ X3 = (φ M)^2 - 2 * (φ S) := by
          simp only [X3, map_sub, map_mul, map_pow, map_natCast, map_ofNat]
        have hY3φ : φ Y3 = (φ M) * ((φ S) - (φ X3)) - 8 * (φ Y)^4 := by
          simp only [Y3, map_sub, map_mul, map_pow, map_natCast, map_ofNat]
        have hZ3φ : φ Z3 = 2 * (φ Y) * (φ Z) := by
          simp only [Z3, map_mul, map_natCast, map_ofNat]
        right
        refine ⟨?_, ?_, ?_⟩
        · simp [Z3] at hZ3; exact hZ3
        · simpa [Z3] using hf
        · have hns3 : Nonsingular W (φ X3 / (φ Z3)^2) (φ Y3 / (φ Z3)^3) := by
            simpa [W, hMφ, hSφ, hX3φ, hY3φ, hZ3φ] using h3
          refine ⟨hns3, ?_⟩
          rw [hAeq]
          simpa [W, hMφ, hSφ, hX3φ, hY3φ, hZ3φ] using heq3.symm
  have hadd_ok : ∀ (P Q : ZMod N × ZMod N × ZMod N) (A B : Point W)
      (f : ZMod N) (P' : ZMod N × ZMod N × ZMod N),
      Inv P A → Inv Q B → add P Q = (P', f) → φ f ≠ 0 → Inv P' (A + B) := by
    intro P Q A B f P' hInvP hInvQ hadd hf
    rcases P with ⟨X1, Y1, Z1⟩
    rcases Q with ⟨X2, Y2, Z2⟩
    rcases hInvP with ⟨hP0, hA0⟩ | ⟨hZ1nz, hZ1φ, hns1, hAeq⟩
    · simp only [Prod.mk.injEq] at hP0
      rcases hP0 with ⟨rfl, rfl, rfl⟩
      simp only [hA0, zero_add]
      have hadd0 : add (0, 1, 0) (X2, Y2, Z2) = ((X2, Y2, Z2), (1 : ZMod N)) := by
        simp [add]
      rw [hadd0] at hadd
      simp only [Prod.mk.injEq] at hadd
      rcases hadd with ⟨rfl, rfl⟩
      exact hInvQ
    · rcases hInvQ with ⟨hQ0, hB0⟩ | ⟨hZ2nz, hZ2φ, hns2, hBeq⟩
      · simp only [Prod.mk.injEq] at hQ0
        rcases hQ0 with ⟨rfl, rfl, rfl⟩
        simp only [hB0, add_zero]
        have hadd0 : add (X1, Y1, Z1) (0, 1, 0) = ((X1, Y1, Z1), (1 : ZMod N)) := by
          simp [add, hZ1nz]
        rw [hadd0] at hadd
        simp only [Prod.mk.injEq] at hadd
        rcases hadd with ⟨rfl, rfl⟩
        exact Or.inr ⟨hZ1nz, hZ1φ, hns1, hAeq⟩
      · let U1 : ZMod N := X1 * Z2^2
        let S1 : ZMod N := Y1 * Z2^3
        let H : ZMod N := X2 * Z1^2 - X1 * Z2^2
        let R : ZMod N := Y2 * Z1^3 - Y1 * Z2^3
        let X3 : ZMod N := R^2 - H^3 - 2 * U1 * H^2
        let Y3 : ZMod N := R * (U1 * H^2 - X3) - S1 * H^3
        let Z3 : ZMod N := H * Z1 * Z2
        have hadd' : (P', f) =
            (if H = 0 then
              (if R = 0 then dbl (X1, Y1, Z1) else ((0, 1, 0), R))
             else
              if Z3 = 0 then ((0, 1, 0), H) else ((X3, Y3, Z3), H * Z3)) := by
          rw [← hadd]
          simp only [add]
          rw [if_neg hZ1nz, if_neg hZ2nz]
        have hgeom := ecpp_add_field_cases (ZMod p) aF bF (φ X1) (φ Y1) (φ Z1)
          (φ X2) (φ Y2) (φ Z2) hZ1φ hZ2φ hns1 hns2
        dsimp only at hgeom
        have hU1φ : φ U1 = (φ X1) * (φ Z2)^2 := by
          simp only [U1, map_mul, map_pow]
        have hS1φ : φ S1 = (φ Y1) * (φ Z2)^3 := by
          simp only [S1, map_mul, map_pow]
        have hHφ : φ H = (φ X2) * (φ Z1)^2 - (φ X1) * (φ Z2)^2 := by
          simp only [H, map_sub, map_mul, map_pow]
        have hRφ : φ R = (φ Y2) * (φ Z1)^3 - (φ Y1) * (φ Z2)^3 := by
          simp only [R, map_sub, map_mul, map_pow]
        have hX3φ : φ X3 = (φ R)^2 - (φ H)^3 - 2 * (φ U1) * (φ H)^2 := by
          simp only [X3, map_sub, map_mul, map_pow, map_natCast, map_ofNat]
        have hY3φ : φ Y3 =
            (φ R) * ((φ U1) * (φ H)^2 - (φ X3)) - (φ S1) * (φ H)^3 := by
          simp only [Y3, map_sub, map_mul, map_pow, map_natCast, map_ofNat]
        have hZ3φ : φ Z3 = (φ H) * (φ Z1) * (φ Z2) := by
          simp only [Z3, map_mul]
        by_cases hH : H = 0
        · have hHφ0 : φ H = 0 := by rw [hH, map_zero]
          have hHfield : (φ X2) * (φ Z1)^2 - (φ X1) * (φ Z2)^2 = 0 := by
            rw [← hHφ]; exact hHφ0
          by_cases hR : R = 0
          · have hRφ0 : φ R = 0 := by rw [hR, map_zero]
            have hRfield : (φ Y2) * (φ Z1)^3 - (φ Y1) * (φ Z2)^3 = 0 := by
              rw [← hRφ]; exact hRφ0
            rw [if_pos hH, if_pos hR] at hadd'
            have hdblP : dbl (X1, Y1, Z1) = (P', f) := hadd'.symm
            have hInv1 : Inv (X1, Y1, Z1) A :=
              Or.inr ⟨hZ1nz, hZ1φ, hns1, hAeq⟩
            have hdA := hdbl_ok (X1, Y1, Z1) A f P' hInv1 hdblP hf
            have hEq1 := hgeom.1 ⟨hHfield, hRfield⟩
            have hAB : A + B = A + A := by
              rw [hAeq, hBeq]
              conv_lhs => rw [hEq1]
              rw [hEq1]
            rwa [hAB]
          · rw [if_pos hH, if_neg hR] at hadd'
            simp only [Prod.mk.injEq] at hadd'
            rcases hadd' with ⟨hP', hf'⟩
            subst P'; subst f
            have hRfield : (φ Y2) * (φ Z1)^3 - (φ Y1) * (φ Z2)^3 ≠ 0 := by
              rw [← hRφ]; exact hf
            have hsum := hgeom.2.1 ⟨hHfield, hRfield⟩
            left
            refine ⟨rfl, ?_⟩
            rw [hAeq, hBeq]
            exact hsum
        · by_cases hZ3 : Z3 = 0
          · rw [if_neg hH, if_pos hZ3] at hadd'
            simp only [Prod.mk.injEq] at hadd'
            rcases hadd' with ⟨hP', hf'⟩
            subst P'; subst f
            have hfH : φ H ≠ 0 := hf
            have hHfield : (φ X2) * (φ Z1)^2 - (φ X1) * (φ Z2)^2 ≠ 0 := by
              rw [← hHφ]; exact hfH
            have hgeom3 := hgeom.2.2 hHfield
            have hZ3φ0 : φ Z3 = 0 := by rw [hZ3, map_zero]
            have hZ3field : (φ H) * (φ Z1) * (φ Z2) = 0 := by
              rw [← hZ3φ]; exact hZ3φ0
            have hZ3field' : ((φ X2) * (φ Z1)^2 - (φ X1) * (φ Z2)^2) * (φ Z1) * (φ Z2) = 0 := by
              simpa [hHφ] using hZ3field
            exact absurd hZ3field' hgeom3.1
          · rw [if_neg hH, if_neg hZ3] at hadd'
            simp only [Prod.mk.injEq] at hadd'
            rcases hadd' with ⟨hP', hf'⟩
            subst P'; subst f
            have hfH : φ H ≠ 0 := by
              intro h0; apply hf; simp [map_mul, h0]
            have hfZ : φ Z3 ≠ 0 := by
              intro h0; apply hf; simp [map_mul, h0]
            have hHfield : (φ X2) * (φ Z1)^2 - (φ X1) * (φ Z2)^2 ≠ 0 := by
              rw [← hHφ]; exact hfH
            have hgeom3 := hgeom.2.2 hHfield
            have hZ3field : (φ H) * (φ Z1) * (φ Z2) ≠ 0 := by
              rw [← hZ3φ]; exact hfZ
            obtain ⟨h3, heq3⟩ := hgeom3.2
            right
            refine ⟨hZ3, hfZ, ?_⟩
            have hns3 : Nonsingular W (φ X3 / (φ Z3)^2) (φ Y3 / (φ Z3)^3) := by
              simpa [W, hU1φ, hS1φ, hHφ, hRφ, hX3φ, hY3φ, hZ3φ] using h3
            refine ⟨hns3, ?_⟩
            rw [hAeq, hBeq]
            simpa [W, hU1φ, hS1φ, hHφ, hRφ, hX3φ, hY3φ, hZ3φ] using heq3.symm
  have hstep_factor : ∀ (st : (ZMod N × ZMod N × ZMod N) × ZMod N) (bit : ℕ),
      ∃ g : ZMod N, (step st bit).2 = st.2 * g := by
    intro st bit
    by_cases hb : bit = 1
    · refine ⟨(dbl st.1).2 * (add (dbl st.1).1 P0).2, ?_⟩
      simp [step, hb]
      ring
    · refine ⟨(dbl st.1).2, ?_⟩
      simp [step, hb]
  have hstep_corr : ∀ (P : ZMod N × ZMod N × ZMod N) (A : Point W)
      (prod : ZMod N) (bit : ℕ),
      Inv P A → (bit = 0 ∨ bit = 1) → φ prod ≠ 0 →
      φ (step (P, prod) bit).2 ≠ 0 →
      Inv (step (P, prod) bit).1 (2 • A + bit • Q0) := by
    intro P A prod bit hInv hbit hprod0 hprod1
    by_cases hb : bit = 1
    · subst hb
      set d := dbl P with hddef
      set e := add d.1 P0 with hedef
      have hstep_eq : step (P, prod) 1 = (e.1, (prod * d.2) * e.2) := by
        simp [step, hddef, hedef]
      have hφprod1 : φ ((prod * d.2) * e.2) ≠ 0 := by
        rwa [hstep_eq] at hprod1
      have hφd2 : φ d.2 ≠ 0 := by
        intro h0; apply hφprod1; simp [map_mul, h0]
      have hφe2 : φ e.2 ≠ 0 := by
        intro h0; apply hφprod1; simp [map_mul, h0]
      have hInv_d : Inv d.1 (A + A) := hdbl_ok P A d.2 d.1 hInv rfl hφd2
      have hInv_e : Inv e.1 ((A + A) + Q0) :=
        hadd_ok d.1 P0 (A + A) Q0 e.2 e.1 hInv_d hP0 rfl hφe2
      rw [hstep_eq]
      simpa [two_nsmul, one_nsmul, add_assoc] using hInv_e
    · have hb0 : bit = 0 := by
        rcases hbit with h0 | h1
        · exact h0
        · exact absurd h1 hb
      subst hb0
      set d := dbl P with hddef
      have hstep_eq : step (P, prod) 0 = (d.1, prod * d.2) := by
        simp [step, hddef]
      have hφprod1 : φ (prod * d.2) ≠ 0 := by
        rwa [hstep_eq] at hprod1
      have hφd2 : φ d.2 ≠ 0 := by
        intro h0; apply hφprod1; simp [map_mul, h0]
      have hInv_d : Inv d.1 (A + A) := hdbl_ok P A d.2 d.1 hInv rfl hφd2
      rw [hstep_eq]
      simpa [two_nsmul, zero_nsmul, add_zero] using hInv_d
  have hφone : φ (1 : ZMod N) ≠ 0 := by
    simpa using (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hInv_zero : Inv ((0, 1, 0) : ZMod N × ZMod N × ZMod N) (0 : Point W) :=
    Or.inl ⟨rfl, rfl⟩
  have hrunM := ecpp_fold_step_good (N := N) (p := p) (φ := φ) (W := W) (Q0 := Q0)
    (Inv := Inv) (step := step) hstep_corr hstep_factor bitsM
    (((0, 1, 0), (1 : ZMod N)) : ((ZMod N × ZMod N × ZMod N) × ZMod N)) 0 hbitsM
    hInv_zero hφone hrm_ne
  have hInvM : Inv rm.1 (m • Q0) := by
    have h := hrunM
    have hz : 2 ^ bitsM.length • (0 : Point W) = 0 := by simp
    have he : (bitsM.foldl (fun acc z => 2 * acc + z) 0) = m := hfoldM
    simpa [rm, run, he, hz, zero_add] using h
  have hmO_smul : m • Q0 = 0 := by
    rcases hInvM with ⟨_, hA0⟩ | ⟨hPZ, _, _, _⟩
    · exact hA0
    · exfalso
      have hz : rm.1.2.2 = 0 := by simp [hmO]
      exact hPZ hz
  have hrunS := ecpp_fold_step_good (N := N) (p := p) (φ := φ) (W := W) (Q0 := Q0)
    (Inv := Inv) (step := step) hstep_corr hstep_factor bitsS
    (((0, 1, 0), (1 : ZMod N)) : ((ZMod N × ZMod N × ZMod N) × ZMod N)) 0 hbitsS
    hInv_zero hφone hrs_ne
  have hInvS : Inv rs.1 (s • Q0) := by
    have h := hrunS
    have hz : 2 ^ bitsS.length • (0 : Point W) = 0 := by simp
    have he : (bitsS.foldl (fun acc z => 2 * acc + z) 0) = s := hfoldS
    simpa [rs, run, he, hz, zero_add] using h
  have hsne_smul : s • Q0 ≠ 0 := by
    rcases hInvS with ⟨hPeq, _⟩ | ⟨_, _, hns, hAeq⟩
    · exfalso
      have hz : rs.1.2.2 = 0 := by simp [hPeq]
      exact hsne hz
    · intro hzero
      apply Point.some_ne_zero hns
      rw [← hAeq]
      exact hzero
  obtain ⟨finj, hfinj⟩ := ecpp_point_inj_dev (ZMod p) aF bF
  haveI : Fintype (Point (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := aF, a₆ := bF } : WeierstrassCurve (ZMod p)))) := Fintype.ofInjective finj hfinj
  haveI : Finite (Point W) := by
    have hfin : Finite (Point (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := aF, a₆ := bF } : WeierstrassCurve (ZMod p)))) := inferInstance
    exact hfin
  have hcard : Nat.card (Point W) ≤ 2 * p + 1 := by
    have h := ecpp_card_point_le_dev (ZMod p) aF bF
    have hZ : Fintype.card (ZMod p) = p := ZMod.card p
    have h2 : Nat.card (Point (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := aF, a₆ := bF } : WeierstrassCurve (ZMod p)))) ≤ 2 * p + 1 := by
      simpa [hZ] using h
    simpa [W] using h2
  exact ecpp_order_contra p N m s q W Q0 hN2 hq hms hqbound rfl hNnp hcard hmO_smul hsne_smul

private lemma ecpp_prime_7317187 : Nat.Prime 7317187 := by
  apply Big.prime_of_pockK (known := []) (by simp)
    (c := (7317187, 2, [(2, 1), (3, 1), (263, 1), (4637, 1)]))
  decide +kernel

private lemma ecpp_prime_131709367 : Nat.Prime 131709367 := by
  apply Big.prime_of_pockK (known := [7317187])
    (by intro k hk; simp at hk; rcases hk with rfl; exact ecpp_prime_7317187)
    (c := (131709367, 3, [(2, 1), (3, 2), (7317187, 1)]))
  decide +kernel

private lemma ecpp_prime_398815963277 : Nat.Prime 398815963277 := by
  apply Big.prime_of_pockK (known := [131709367])
    (by intro k hk; simp at hk; rcases hk with rfl; exact ecpp_prime_131709367)
    (c := (398815963277, 2, [(2, 2), (757, 1), (131709367, 1)]))
  decide +kernel

private lemma ecpp_prime_base : Nat.Prime 7178687338987 := by
  apply Big.prime_of_pockK (known := [398815963277])
    (by intro k hk; simp at hk; rcases hk with rfl; exact ecpp_prime_398815963277)
    (c := (7178687338987, 2, [(2, 1), (3, 2), (398815963277, 1)]))
  decide +kernel

private theorem ecpp_level_30_prime : (36057405104421077539 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 36057405104421077539 + 2 < 7178687338987 := by
    have hsqrt : Nat.sqrt 36057405104421077539 ≤ 6004781853 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 36057405104421077539) (n := 6004781853 + 1)).mpr (by decide +kernel)
    have hR : 2 * 6004781853 + 2 < 7178687338987 := by decide +kernel
    omega
  exact ecpp_step (N := 36057405104421077539) (m := 36057405092444802067) (s := 5022841) (q := 7178687338987)
    (a := (0 : ZMod 36057405104421077539)) (b := (16337272389132291311 : ZMod 36057405104421077539))
    (x := (18802596882124978795 : ZMod 36057405104421077539)) (y := (4614128214503167534 : ZMod 36057405104421077539)) (inv := (33856665610443063057 : ZMod 36057405104421077539))
    (bitsM := [1,1,1,1,1,0,1,0,0,0,1,1,0,0,1,0,1,1,0,1,0,0,0,1,0,1,1,1,0,0,1,0,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,1,0,0,1,1]) (bitsS := [1,0,0,1,1,0,0,1,0,1,0,0,1,0,0,0,1,1,1,1,0,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_prime_base) (hcheck := by decide +kernel)

private theorem ecpp_level_29_prime : (651551604690219072944863871750797 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 651551604690219072944863871750797 + 2 < 36057405104421077539 := by
    have hsqrt : Nat.sqrt 651551604690219072944863871750797 ≤ 25525508901689287 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 651551604690219072944863871750797) (n := 25525508901689287 + 1)).mpr (by decide +kernel)
    have hR : 2 * 25525508901689287 + 2 < 36057405104421077539 := by decide +kernel
    omega
  exact ecpp_step (N := 651551604690219072944863871750797) (m := 651551604690219121411336561511568) (s := 18069841764912) (q := 36057405104421077539)
    (a := (0 : ZMod 651551604690219072944863871750797)) (b := (1 : ZMod 651551604690219072944863871750797))
    (x := (466624956344643596637703946862237 : ZMod 651551604690219072944863871750797)) (y := (36584258214399455240640304793437 : ZMod 651551604690219072944863871750797)) (inv := (307618323823282468773340082852584 : ZMod 651551604690219072944863871750797))
    (bitsM := [1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,1,0,0,1,1,0,0,0,1,1,1,0,1,1,1,1,0,1,0,0,1,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,1,1,0,1,0,0,1,1,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,0,0,1,0,0,0,0]) (bitsS := [1,0,0,0,0,0,1,1,0,1,1,1,1,0,0,1,1,0,1,1,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_30_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_28_prime : (3258389880985936749684542437676053301049337621 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 3258389880985936749684542437676053301049337621 + 2 < 651551604690219072944863871750797 := by
    have hsqrt : Nat.sqrt 3258389880985936749684542437676053301049337621 ≤ 57082307950764716339609 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 3258389880985936749684542437676053301049337621) (n := 57082307950764716339609 + 1)).mpr (by decide +kernel)
    have hR : 2 * 57082307950764716339609 + 2 < 651551604690219072944863871750797 := by decide +kernel
    omega
  exact ecpp_step (N := 3258389880985936749684542437676053301049337621) (m := 3258389880985936749684434256825284886761546448) (s := 5000969773584) (q := 651551604690219072944863871750797)
    (a := (0 : ZMod 3258389880985936749684542437676053301049337621)) (b := (1 : ZMod 3258389880985936749684542437676053301049337621))
    (x := (2665923222784330572949306383826242361260553061 : ZMod 3258389880985936749684542437676053301049337621)) (y := (726947434090150431272598938352309911730885051 : ZMod 3258389880985936749684542437676053301049337621)) (inv := (3001473973573111553404357781830491525197029997 : ZMod 3258389880985936749684542437676053301049337621))
    (bitsM := [1,0,0,1,0,0,1,0,0,0,0,1,1,1,0,0,0,1,1,1,1,0,1,1,0,0,1,1,1,1,1,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,1,0,1,1,1,0,1,1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,1,0,1,1,1,0,0,0,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,1,1,1,0,0,1,0,0,1,0,1,0,0,1,0,1,0,1,1,1,0,1,0,0,0,1,0,1,1,0,1,0,0,0,0]) (bitsS := [1,0,0,1,0,0,0,1,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1,0,0,0,0,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_29_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_27_prime : (25057018184781853605074122497671159839155724500209 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 25057018184781853605074122497671159839155724500209 + 2 < 3258389880985936749684542437676053301049337621 := by
    have hsqrt : Nat.sqrt 25057018184781853605074122497671159839155724500209 ≤ 5005698571106919298962986 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 25057018184781853605074122497671159839155724500209) (n := 5005698571106919298962986 + 1)).mpr (by decide +kernel)
    have hR : 2 * 5005698571106919298962986 + 2 < 3258389880985936749684542437676053301049337621 := by decide +kernel
    omega
  exact ecpp_step (N := 25057018184781853605074122497671159839155724500209) (m := 25057018184781853605074131345728849885069406305490) (s := 7690) (q := 3258389880985936749684542437676053301049337621)
    (a := (21354240238499476240938320312351550675455164343989 : ZMod 25057018184781853605074122497671159839155724500209)) (b := (0 : ZMod 25057018184781853605074122497671159839155724500209))
    (x := (23886085154697270645853122096798888317119723108531 : ZMod 25057018184781853605074122497671159839155724500209)) (y := (12503158836938808426899381987232949532042585247283 : ZMod 25057018184781853605074122497671159839155724500209)) (inv := (15512922486472062902326624415192374593894520734203 : ZMod 25057018184781853605074122497671159839155724500209))
    (bitsM := [1,0,0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,1,1,0,0,0,1,1,1,0,0,0,1,0,0,1,1,1,1,0,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,0,0,0,1,1,1,0,0,0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,1,0,0,1,1,0,0,0,1,1,0,1,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,0,0,1,1,1,0,1,1,1,1,0,0,0,1,1,0,0,1,1,1,0,1,0,0,0,1,1,1,1,0,1,0,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1,0,1,0,0,1,0]) (bitsS := [1,1,1,1,0,0,0,0,0,1,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_28_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_26_prime : (5839437859890671855248103953571765417586983714993061427 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 5839437859890671855248103953571765417586983714993061427 + 2 < 25057018184781853605074122497671159839155724500209 := by
    have hsqrt : Nat.sqrt 5839437859890671855248103953571765417586983714993061427 ≤ 2416492884303753097903978352 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 5839437859890671855248103953571765417586983714993061427) (n := 2416492884303753097903978352 + 1)).mpr (by decide +kernel)
    have hR : 2 * 2416492884303753097903978352 + 2 < 25057018184781853605074122497671159839155724500209 := by decide +kernel
    omega
  exact ecpp_step (N := 5839437859890671855248103953571765417586983714993061427) (m := 5839437859890671855248103951592273115875884971875706614) (s := 233046) (q := 25057018184781853605074122497671159839155724500209)
    (a := (5839437859890671855248103953571765417586983714842533427 : ZMod 5839437859890671855248103953571765417586983714993061427)) (b := (629407744000 : ZMod 5839437859890671855248103953571765417586983714993061427))
    (x := (4981641677805969244375390148183250607334998226534204984 : ZMod 5839437859890671855248103953571765417586983714993061427)) (y := (1568412320992840725463720719599921259349674619698494397 : ZMod 5839437859890671855248103953571765417586983714993061427)) (inv := (354034664109371560769939429799717809956242304402329305 : ZMod 5839437859890671855248103953571765417586983714993061427))
    (bitsM := [1,1,1,1,0,0,1,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1,1,0,0,0,0,1,0,1,0,0,1,1,0,0,1,0,1,0,1,1,1,0,0,0,0,1,0,0,0,1,1,0,1,1,1,1,1,0,0,1,0,0,1,0,0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,1,1,1,0,0,0,0,0,0,0,1,1,1,1,1,1,1,0,1,1,1,1,0,1,0,0,0,1,0,1,1,0,0,1,1,1,0,1,1,1,0,1,0,1,1,0,1,1,0,1,0,0,0,0,1,1,0,1,0,0,1,0,0,0,1,1,1,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,1,1,1,1,0,1,1,0]) (bitsS := [1,1,1,0,0,0,1,1,1,0,0,1,0,1,0,1,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_27_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_25_prime : (393458239776243447331877673392744373012990311334127152516619453 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 393458239776243447331877673392744373012990311334127152516619453 + 2 < 5839437859890671855248103953571765417586983714993061427 := by
    have hsqrt : Nat.sqrt 393458239776243447331877673392744373012990311334127152516619453 ≤ 19835781804008720425524337889790 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 393458239776243447331877673392744373012990311334127152516619453) (n := 19835781804008720425524337889790 + 1)).mpr (by decide +kernel)
    have hR : 2 * 19835781804008720425524337889790 + 2 < 5839437859890671855248103953571765417586983714993061427 := by decide +kernel
    omega
  exact ecpp_step (N := 393458239776243447331877673392744373012990311334127152516619453) (m := 393458239776243447331877673392778067944870476788830962614826544) (s := 67379472) (q := 5839437859890671855248103953571765417586983714993061427)
    (a := (0 : ZMod 393458239776243447331877673392744373012990311334127152516619453)) (b := (1 : ZMod 393458239776243447331877673392744373012990311334127152516619453))
    (x := (21399378184893366183872883404032206290315613488022906928968628 : ZMod 393458239776243447331877673392744373012990311334127152516619453)) (y := (77592432716586375254557014633732583005839542539569828305790216 : ZMod 393458239776243447331877673392744373012990311334127152516619453)) (inv := (201327607771325746586258770308039391844060614472455925549610514 : ZMod 393458239776243447331877673392744373012990311334127152516619453))
    (bitsM := [1,1,1,1,0,1,0,0,1,1,0,1,1,0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1,0,1,1,1,1,1,1,0,1,1,0,0,1,1,1,1,0,1,1,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,1,0,1,1,1,1,1,1,1,0,0,0,1,1,1,1,0,0,1,0,1,0,1,0,0,0,0,0,0,1,1,1,0,1,0,1,1,1,1,1,0,1,0,0,0,0,1,1,0,0,1,1,1,0,1,0,0,0,0,1,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0,0,1,1,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,1,0,0,0,0,1,0,1,1,0,0,0,1,1,1,0,1,1,0,0,0,1,1,0,0,0,0]) (bitsS := [1,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_26_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_24_prime : (1392333887256553419206036776943618458422736739289048633316373808013903739 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 1392333887256553419206036776943618458422736739289048633316373808013903739 + 2 < 393458239776243447331877673392744373012990311334127152516619453 := by
    have hsqrt : Nat.sqrt 1392333887256553419206036776943618458422736739289048633316373808013903739 ≤ 1179971985793117640660342111858270475 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 1392333887256553419206036776943618458422736739289048633316373808013903739) (n := 1179971985793117640660342111858270475 + 1)).mpr (by decide +kernel)
    have hR : 2 * 1179971985793117640660342111858270475 + 2 < 393458239776243447331877673392744373012990311334127152516619453 := by decide +kernel
    omega
  exact ecpp_step (N := 1392333887256553419206036776943618458422736739289048633316373808013903739) (m := 1392333887256553419206036776943618458109851957835929043095270166595411557) (s := 3538708169) (q := 393458239776243447331877673392744373012990311334127152516619453)
    (a := (1392333887256553419206036776943618458422736739289048630968095852454479739 : ZMod 1392333887256553419206036776943618458422736739289048633316373808013903739)) (b := (1385073402076086505832448000 : ZMod 1392333887256553419206036776943618458422736739289048633316373808013903739))
    (x := (1278413646668061586400594521438572811854374768549364154933027586379000368 : ZMod 1392333887256553419206036776943618458422736739289048633316373808013903739)) (y := (321620746874781959549009249058105832619754196531164206286628742391907723 : ZMod 1392333887256553419206036776943618458422736739289048633316373808013903739)) (inv := (1162093767685896543788492223943876514932790592508917754890871665658753734 : ZMod 1392333887256553419206036776943618458422736739289048633316373808013903739))
    (bitsM := [1,1,0,0,1,0,0,1,1,0,1,1,1,1,0,0,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,1,0,0,0,0,1,1,1,1,0,0,1,1,1,0,0,0,1,1,0,1,1,0,1,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,0,1,0,1,1,0,1,0,0,0,1,0,1,1,0,0,0,1,0,0,1,1,1,0,0,1,1,1,0,0,0,0,1,1,0,1,1,0,0,0,1,0,1,1,0,1,1,1,0,0,1,0,1,0,0,0,0,1,1,0,0,0,0,1,0,0,1,1,0,1,1,1,0,0,0,1,0,1,0,0,1,1,0,1,0,1,0,0,1,0,0,0,0,0,0,1,0,0,1,1,1,0,1,1,0,0,1,0,0,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,1,1,1,1,0,0,1,1,0,0,1,0,1]) (bitsS := [1,1,0,1,0,0,1,0,1,1,1,0,1,1,0,0,0,1,1,0,0,1,1,0,1,1,0,0,1,0,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_25_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_23_prime : (9290304444179412481290455873105441954027589404752393474824524235206260067390593111 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 9290304444179412481290455873105441954027589404752393474824524235206260067390593111 + 2 < 1392333887256553419206036776943618458422736739289048633316373808013903739 := by
    have hsqrt : Nat.sqrt 9290304444179412481290455873105441954027589404752393474824524235206260067390593111 ≤ 96386225386096599032796813488717732543677 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 9290304444179412481290455873105441954027589404752393474824524235206260067390593111) (n := 96386225386096599032796813488717732543677 + 1)).mpr (by decide +kernel)
    have hR : 2 * 96386225386096599032796813488717732543677 + 2 < 1392333887256553419206036776943618458422736739289048633316373808013903739 := by decide +kernel
    omega
  exact ecpp_step (N := 9290304444179412481290455873105441954027589404752393474824524235206260067390593111) (m := 9290304444179412481290455873105441954027703438283699016110922896171943592903303024) (s := 6672468816) (q := 1392333887256553419206036776943618458422736739289048633316373808013903739)
    (a := (4349165122313732878018253746825857438819631914221573025568143134475869086810901734 : ZMod 9290304444179412481290455873105441954027589404752393474824524235206260067390593111)) (b := (5904895771014686901583513101671785981604957451300114007851941737880768490679679183 : ZMod 9290304444179412481290455873105441954027589404752393474824524235206260067390593111))
    (x := (334610542554527756146172673423983421339666167178748362134024198618268447305910547 : ZMod 9290304444179412481290455873105441954027589404752393474824524235206260067390593111)) (y := (3849775638724018913438104162393327197001419647376429302839301943546186321590444801 : ZMod 9290304444179412481290455873105441954027589404752393474824524235206260067390593111)) (inv := (8794472120321432447563969330278890316885038408520446018702967406697551874064644402 : ZMod 9290304444179412481290455873105441954027589404752393474824524235206260067390593111))
    (bitsM := [1,0,0,1,1,1,0,0,1,0,1,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,1,1,1,1,1,1,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,0,1,0,1,1,1,1,1,0,1,1,0,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,1,0,1,1,1,1,1,0,0,1,1,0,1,1,1,1,1,0,1,0,0,1,0,0,1,0,1,0,0,1,1,0,0,1,1,0,1,0,0,1,1,0,0,1,0,1,0,0,1,0,1,1,1,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,1,0,1,0,1,1,1,1,1,0,1,1,1,1,1,0,0,1,1,0,1,0,1,1,1,1,1,1,1,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,0,1,1,1,1,1,0,0,1,0,1,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,1,0,0,1,1,1,1,1,0,1,1,1,1,1,0,1,1,1,0,0,0,0]) (bitsS := [1,1,0,0,0,1,1,0,1,1,0,1,1,0,1,0,1,1,1,0,0,1,0,1,1,0,1,0,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_24_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_22_prime : (241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881 + 2 < 9290304444179412481290455873105441954027589404752393474824524235206260067390593111 := by
    have hsqrt : Nat.sqrt 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881 ≤ 491522319488241736311409662950692320465790034 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881) (n := 491522319488241736311409662950692320465790034 + 1)).mpr (by decide +kernel)
    have hR : 2 * 491522319488241736311409662950692320465790034 + 2 < 9290304444179412481290455873105441954027589404752393474824524235206260067390593111 := by decide +kernel
    omega
  exact ecpp_step (N := 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881) (m := 241594190555101182167121160461445429011090335946387302017335731070578324133551093430285891) (s := 26004981) (q := 9290304444179412481290455873105441954027589404752393474824524235206260067390593111)
    (a := (0 : ZMod 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881)) (b := (101458408360714347812893958727419102038741732217221313308602207610018074375316451737644840 : ZMod 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881))
    (x := (6902706034399625446726731441625906646717805936461517628713532339195238200821196956090310 : ZMod 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881)) (y := (104627008187723607996085441251889255757238901649102858567603128944838959555737906688054833 : ZMod 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881)) (inv := (43814010875698840184934519429069502389049523449331277888669920229507375948583417210959111 : ZMod 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881))
    (bitsM := [1,1,1,1,0,0,1,0,1,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,1,1,0,1,0,1,1,1,0,1,0,1,1,1,0,0,1,0,0,0,1,1,1,0,1,1,0,0,0,1,1,0,0,0,1,0,1,1,0,0,1,1,1,0,1,0,0,1,0,1,1,0,0,0,1,0,0,1,0,1,0,0,1,0,1,1,0,0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,1,1,0,1,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,1,1,0,0,0,0,1,0,1,1,1,1,0,1,0,1,0,1,0,1,1,1,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,1,0,1,0,1,0,0,0,1,1,1,1,1,0,0,1,1,1,1,0,1,1,1,1,1,0,1,0,0,1,1,1,1,0,1,0,1,1,0,1,1,1,1,0,1,0,1,0,0,1,0,1,0,1,0,1,1,1,1,1,0,1,0,0,1,0,0,1,1,0,1,1,1,1,0,0,1,0,0,1,0,0,0,1,0,1,1,0,1,1,1,1,0,1,1,0,0,1,0,0,0,0,1,1]) (bitsS := [1,1,0,0,0,1,1,0,0,1,1,0,0,1,1,0,1,1,1,1,1,0,1,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_23_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_21_prime : (11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237 + 2 < 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881 := by
    have hsqrt : Nat.sqrt 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237 ≤ 105378533747033464486882541609188458825569196558 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237) (n := 105378533747033464486882541609188458825569196558 + 1)).mpr (by decide +kernel)
    have hR : 2 * 105378533747033464486882541609188458825569196558 + 2 < 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881 := by decide +kernel
    omega
  exact ecpp_step (N := 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237) (m := 11104635374674670737129557019449877699065756221199391848113670735692451765675976221952077122284) (s := 45964) (q := 241594190555101182167121160461445429011090336376281260293135295790019401394046998127927881)
    (a := (206777679108328028700194019213312000 : ZMod 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237)) (b := (7005945557164854289878696952660515413630016175626582402511347159848367881858202772887509950951 : ZMod 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237))
    (x := (6503253272199676561832808825334016195000719987021359943495119752116929149973211546631285680688 : ZMod 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237)) (y := (1065788831612374357693655612916888976580905824541704053884796965852909485059054564191498154861 : ZMod 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237)) (inv := (10721622484831016858525495152275927983258465077849985662203490537448354635825622130558414330156 : ZMod 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237))
    (bitsM := [1,0,1,0,1,0,1,0,0,1,0,1,1,0,1,0,1,1,1,1,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,1,1,1,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,1,1,1,1,1,0,0,1,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,1,0,0,0,1,1,1,1,0,1,1,1,1,1,1,0,1,1,0,0,0,0,1,1,0,1,0,1,0,1,0,1,1,1,1,0,0,1,1,0,0,0,1,0,1,1,0,1,0,1,1,1,0,0,1,1,0,1,1,0,0,0,0,1,0,1,1,1,1,0,0,0,1,1,0,1,0,0,1,1,0,1,0,0,0,1,1,0,1,0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1,1,0,0,0,1,0,1,1,0,1,1,0,0,1,1,1,1,0,1,1,1,0,0,1,0,1,1,0,0,0,0,0,1,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,1,1,0,1,1,1,1,0,1,0,0,1,0,1,1,1,0,1,0,1,1,0,1,1,0,0,1,1,1,0,1,1,0,1,1,1,1,0,1,1,0,0,1,0,1,1,1,0,1,0,0,1,0,1,0,1,1,0,0,1,0,1,0,1,1,1,0,1,1,0,0]) (bitsS := [1,0,1,1,0,0,1,1,1,0,0,0,1,1,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_22_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_20_prime : (258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357 + 2 < 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237 := by
    have hsqrt : Nat.sqrt 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357 ≤ 16092781639825089047507995424842602601341293142228574 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357) (n := 16092781639825089047507995424842602601341293142228574 + 1)).mpr (by decide +kernel)
    have hR : 2 * 16092781639825089047507995424842602601341293142228574 + 2 < 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237 := by decide +kernel
    omega
  exact ecpp_step (N := 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357) (m := 258977620907091482070234106893523730346863143665887054930075222153473583719134270853140103212986137896249) (s := 23321578077) (q := 11104635374674670737129557019449877699065756221033749341938891220147237025204598930329070596237)
    (a := (0 : ZMod 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357)) (b := (107696903508576035150099636755256485377973909243712631440457589256310137225486236795927646646105118311898 : ZMod 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357))
    (x := (152908261569005618866744665476403458410112440419817397095300278975401030353245764760792619603859175399729 : ZMod 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357)) (y := (86951975715570117825495858130579147525510136037922766398846727069557836544568551845827681985832219374983 : ZMod 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357)) (inv := (9116839036257153536318127955080572785205383146131439994567109540978041599005233371085659906405767231972 : ZMod 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357))
    (bitsM := [1,1,1,0,0,1,1,1,0,1,0,0,0,0,0,1,1,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0,1,1,0,1,1,0,0,1,0,1,0,1,1,1,0,1,1,1,0,1,1,1,1,1,0,1,0,1,1,0,1,0,1,0,0,1,0,1,0,0,1,0,1,1,0,1,1,1,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0,1,0,1,1,1,1,0,0,0,1,0,0,1,0,1,1,1,1,1,0,1,1,1,1,0,1,1,0,0,1,0,0,1,0,1,1,1,1,0,0,0,0,1,1,0,1,0,0,1,1,0,0,1,1,0,0,1,1,1,0,0,0,0,0,1,0,1,0,0,1,0,1,0,1,1,1,1,1,0,1,1,0,1,1,1,0,1,0,1,0,1,0,0,0,1,0,1,1,1,0,1,1,1,1,0,1,0,0,1,1,0,0,1,0,0,0,0,0,1,0,1,1,1,0,1,0,1,1,1,0,1,1,0,0,0,0,1,1,1,0,1,0,0,1,0,0,1,1,1,0,1,0,0,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,1,1,0,1,0,1,1,0,1,0,0,1,1,0,0,1,1,1,1,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0,1,1,0,0,0,0,1,1,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,0,0,0,1,0,0,1,1,1,0,0,1,0,1,0,0,1,1,1,0,0,1]) (bitsS := [1,0,1,0,1,1,0,1,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,1,0,1,0,0,1,0,1,1,1,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_21_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_19_prime : (17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927 + 2 < 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357 := by
    have hsqrt : Nat.sqrt 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927 ≤ 133676683990100952319957915139043211198458215406803406 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927) (n := 133676683990100952319957915139043211198458215406803406 + 1)).mpr (by decide +kernel)
    have hR : 2 * 133676683990100952319957915139043211198458215406803406 + 2 < 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357 := by decide +kernel
    omega
  exact ecpp_step (N := 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927) (m := 17869455842589312262846153375653137393933556912946206893034206594099289941812571632189422236329454942940633) (s := 69) (q := 258977620907091482070234106893523730346863143665887056420785602813033187562501038147672786033760216564357)
    (a := (11988650105367186033789052981900088881832023208733011791525278655439289696181508984893961458130675320762276 : ZMod 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927)) (b := (6938471331978264898140991603919533837872165846096225500198671264310307830460916717148867818091179504085255 : ZMod 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927))
    (x := (13771523405540958749968580516982298695310239319391844251035032291759163629566123259059775403040653681165880 : ZMod 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927)) (y := (2958967763893227157544215587963863660427914450326828789982305890424761709289163995821425669082767900612844 : ZMod 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927)) (inv := (1590677645448782135124406565735335485944434461375506424299421326732764638043562183313332432189246934577605 : ZMod 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927))
    (bitsM := [1,1,1,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,0,0,0,0,1,0,0,0,1,0,1,1,0,0,0,1,1,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,1,1,0,1,0,0,1,1,0,0,1,1,0,1,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1,1,0,1,1,0,1,1,0,0,1,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1,0,1,1,1,0,1,0,0,0,1,1,1,0,1,1,0,0,1,1,1,0,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,0,1,1,0,1,1,0,1,1,0,0,1,1,0,0,0,0,1,1,0,1,1,0,1,0,0,1,1,1,0,1,1,0,0,0,0,0,1,0,1,1,0,1,1,1,1,0,1,0,0,0,1,1,1,1,0,0,0,1,0,1,1,1,1,0,0,0,1,1,0,1,1,0,1,0,0,0,1,1,1,1,0,0,1,1,0,0,0,0,1,1,0,1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,0,1,1,0,0,0,1,1,1,0,0,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0,1,0,0,1,0,1,0,1,1,0,1,1,0,0,1,1,0,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,1]) (bitsS := [1,0,0,0,1,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_20_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_18_prime : (92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711 + 2 < 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927 := by
    have hsqrt : Nat.sqrt 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711 ≤ 9627505775407811341054048210613538813215228796164276942 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711) (n := 9627505775407811341054048210613538813215228796164276942 + 1)).mpr (by decide +kernel)
    have hR : 2 * 9627505775407811341054048210613538813215228796164276942 + 2 < 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927 := by decide +kernel
    omega
  exact ecpp_step (N := 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711) (m := 92688867455510762707382997559512823662333359707451975609878987297931600926100135978428416045298496828981237349) (s := 5187) (q := 17869455842589312262846153375653137393933556912946206980890493020615307678060562170508659349392422754767927)
    (a := (0 : ZMod 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711)) (b := (53269466038393466295380231412655637651231517963825129777599082845139121916733673212452741736384390800018322663 : ZMod 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711))
    (x := (49071323681102484899487618756060244059684057155324662759805457679337275969764532690141629927138980461707074944 : ZMod 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711)) (y := (21313935462697971686996862880948733633514048474064488483896721818427750132900983299134922266189215136528795046 : ZMod 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711)) (inv := (7079742355964709618084873314402451217174086483298585735909755747938456284528275940850400607707873219144130897 : ZMod 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711))
    (bitsM := [1,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,0,1,1,1,1,1,0,1,0,1,0,0,0,1,0,0,1,0,1,1,0,0,0,1,1,0,1,1,0,0,1,1,0,0,1,0,1,0,1,1,1,1,0,0,0,1,1,1,0,0,0,1,0,1,1,1,1,1,0,0,1,1,0,1,1,1,0,0,1,0,0,0,0,1,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,1,1,0,1,0,0,0,1,0,0,1,1,0,1,1,0,1,0,1,1,1,0,0,0,0,1,1,0,0,1,0,0,0,1,0,1,0,1,0,1,1,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,0,1,0,1,1,0,0,1,0,0,0,1,1,1,1,1,0,1,0,0,1,1,1,0,1,1,1,1,0,1,0,0,1,1,0,1,1,1,1,0,1,0,1,1,1,1,1,0,1,0,1,0,1,0,0,0,1,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,1,0,1,1,0,0,1,0,0,1,0,1,1,1,0,1,1,0,1,0,0,0,0,0,0,0,1,1,1,0,1,1,1,1,0,1,1,0,0,1,0,0,0,1,1,1,0,1,1,0,0,0,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,0,0,0,1,1,0,1,1,0,1,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1,1,1,1,0,1,0,0,1,0,1,0,1,1,1,0,1,0,1,1,0,0,1,1,0,0,1,0,1]) (bitsS := [1,0,1,0,0,0,1,0,0,0,0,1,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_19_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_17_prime : (111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883 + 2 < 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711 := by
    have hsqrt : Nat.sqrt 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883 ≤ 10575625566130788530874456018555483611964415274228826294137 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883) (n := 10575625566130788530874456018555483611964415274228826294137 + 1)).mpr (by decide +kernel)
    have hR : 2 * 10575625566130788530874456018555483611964415274228826294137 + 2 < 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711 := by decide +kernel
    omega
  exact ecpp_step (N := 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883) (m := 111843856114999161417728060452164184287567509491234293452024224814423688527615867696639590227650217084467138252834549) (s := 1206659) (q := 92688867455510762707382997559512823662333359707451975621964635256873473390258447247018080690278046311731100711)
    (a := (111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993262729471430610387883 : ZMod 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883)) (b := (111843856114999161417728060452164184287567509491234293452033639236712683796918894038874942494919863001662880337363883 : ZMod 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883))
    (x := (108378133715809262358389661369495178732988947167051965991335806671584821011354857397110737578412325694588489217148472 : ZMod 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883)) (y := (3621471110320599512743531249968725363601765230319983087351161006569156885283899060351569417011298277900758612083885 : ZMod 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883)) (inv := (12782891028609345586590227960387844351372369087660808133200399949108130685503574968954105194789531573706301484101190 : ZMod 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883))
    (bitsM := [1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1,1,0,0,0,1,0,1,1,0,1,0,0,0,1,0,0,1,1,1,1,1,1,1,1,0,1,0,0,0,1,1,1,0,1,1,1,1,0,0,0,0,0,1,1,1,0,0,1,0,1,0,1,0,1,1,0,1,1,0,1,1,1,0,0,0,0,1,0,1,1,1,0,1,0,0,1,0,1,0,0,1,0,1,0,1,0,1,1,0,1,1,1,0,1,1,1,1,0,1,0,1,1,1,1,1,0,0,0,1,1,0,1,0,0,1,0,1,0,0,0,1,1,1,1,1,0,0,0,1,0,0,0,1,1,1,1,1,0,1,0,0,1,1,0,1,0,0,1,0,0,0,0,1,1,0,1,0,0,1,1,0,1,1,1,0,0,1,0,1,0,0,0,1,0,1,1,1,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0,1,0,1,0,1,0,0,0,1,0,1,0,1,0,1,1,0,1,0,0,1,1,1,1,1,0,0,0,0,1,0,0,0,0,1,1,1,0,1,0,0,1,1,0,1,1,1,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,0,1,0,1,1,0,1,1,1,0,0,1,1,1,0,0,1,0,0,0,0,0,1,1,1,0,1,0,1,1,0,0,0,1,0,1,1,0,1,1,1,0,1,0,1,0,1,0,1,1,1,1,0,0,0,1,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,1,0,1,0,0,0,0,0,1,1,0,1,1,1,1,0,1,0,1]) (bitsS := [1,0,0,1,0,0,1,1,0,1,0,0,1,1,0,0,0,0,0,1,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_18_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_16_prime : (57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389 + 2 < 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883 := by
    have hsqrt : Nat.sqrt 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389 ≤ 240700802964465705002095957320420262226355135975630582354948988 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389) (n := 240700802964465705002095957320420262226355135975630582354948988 + 1)).mpr (by decide +kernel)
    have hR : 2 * 240700802964465705002095957320420262226355135975630582354948988 + 2 < 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883 := by decide +kernel
    omega
  exact ecpp_step (N := 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389) (m := 57936876547738542321193913341155839099250444778248642141120838709695085223894745052502664354953855844347324878308234195295824) (s := 518015728) (q := 111843856114999161417728060452164184287567509491234293452033639236712683796918894038874943879993265077749386169811883)
    (a := (22904121961545828248270348140634975852161700452970820863730667198341225167835082695616002779081480387967807640259869872423957 : ZMod 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389)) (b := (30188401604546223006249961562989956687389082866394369418994564858598905686671339205697202506973173598644347858326892480387995 : ZMod 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389))
    (x := (1632295858858279836508300552078869504979355864543805913815144773724463205385056406745938885923835194349816511962054183842125 : ZMod 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389)) (y := (5815703256211094313594728751761681535826754236019201970546734074381053026969698473062659400969840590752902336686564609418797 : ZMod 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389)) (inv := (20063760558887630958633961850659281584033084782701678351681105128521857886268405380740434524299307412847899373794880318738860 : ZMod 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389))
    (bitsM := [1,0,1,0,1,1,1,1,0,1,0,0,1,0,0,1,0,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,0,1,0,0,0,1,1,1,0,0,1,0,0,1,1,1,1,0,1,1,1,1,0,0,1,0,1,0,0,1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,0,0,1,1,0,1,1,0,0,0,1,0,1,1,0,1,1,1,1,1,0,1,1,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,0,0,0,0,1,1,1,1,0,1,0,1,1,1,1,1,1,1,0,1,0,0,0,1,0,0,0,1,0,1,1,1,0,0,1,0,0,0,0,0,0,1,0,1,1,1,1,0,0,1,0,1,0,0,0,1,1,1,0,0,1,1,0,1,1,1,0,1,1,0,0,0,1,1,1,0,1,1,1,1,0,1,0,1,1,0,1,0,1,1,0,0,1,0,0,1,0,1,1,1,1,1,1,0,0,1,0,1,1,0,1,1,1,1,0,1,1,1,1,0,0,1,0,1,1,1,0,1,0,1,0,1,0,0,0,1,1,0,1,1,1,0,1,1,1,1,1,0,0,1,1,1,1,1,1,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,1,1,0,1,0,0,0,0,1,1,1,1,0,1,1,0,1,0,0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,1,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,1,1,0,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,0,1,1,0,1,1,1,1,0,0,1,0,1,0,0,0,0]) (bitsS := [1,1,1,1,0,1,1,1,0,0,0,0,0,0,1,0,0,1,0,1,0,1,1,1,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_17_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_15_prime : (139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889 + 2 < 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389 := by
    have hsqrt : Nat.sqrt 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889 ≤ 11801705436959670861388087923716472028782725455701100234385938621 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889) (n := 11801705436959670861388087923716472028782725455701100234385938621 + 1)).mpr (by decide +kernel)
    have hR : 2 * 11801705436959670861388087923716472028782725455701100234385938621 + 2 < 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389 := by decide +kernel
    omega
  exact ecpp_step (N := 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889) (m := 139280251220763455740150167672138637194598069246909735707254496800926464202709563363241068096716270243848185008902247153962603156) (s := 2404) (q := 57936876547738542321193913341155839099250444778248642141120838935493537521925775109501276246554188953347830702538372360217389)
    (a := (133273767731859455458009739891715674583144357730698864249605759403851633343967196283805932710582832358158340069102966502747263285 : ZMod 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889)) (b := (76450326905926152225983493179253576104908351979126110248874177042013036499058303097958649917804840848761173892285089360607087553 : ZMod 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889))
    (x := (63347429894612626887875048555006140765998881330999730529491958709346254249448743985334136979934969391288356804490122475784389339 : ZMod 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889)) (y := (52883573926733447295346009189477066805003435885863727389554442259430005020475500827473228962745751574468996037345845692943791573 : ZMod 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889)) (inv := (32356879334139433548943657134672278399141772871045397590599887319786755745660581199686853404187931409243026632604628272903032510 : ZMod 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889))
    (bitsM := [1,1,0,0,1,1,0,1,1,1,0,0,0,0,0,1,0,1,1,0,0,1,0,1,0,1,0,1,1,1,1,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,1,0,0,1,1,1,1,0,0,1,0,1,1,1,1,0,0,1,0,0,1,1,0,1,1,0,1,0,1,0,1,1,1,0,0,1,1,0,1,0,0,1,1,0,1,0,1,1,0,0,1,1,0,0,0,1,1,1,1,0,0,1,1,1,1,0,1,1,1,1,0,0,0,0,1,1,0,0,1,0,0,1,1,0,1,1,1,0,0,1,0,0,1,0,0,0,1,0,1,1,1,1,1,1,1,0,0,0,1,1,1,0,1,1,1,1,1,0,1,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,1,0,1,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0,0,0,1,1,0,0,0,0,1,1,1,0,0,1,1,0,1,0,1,1,0,0,1,1,0,0,1,1,1,0,0,1,0,1,1,1,0,0,1,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1,1,1,0,1,1,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,1,1,0,1,0,1,1,1,1,0,1,0,1,0,0,0,1,0,1,0,0,0,0,0,1,1,0,1,0,0,1,0,1,1,1,0,0,1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,1,1,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1,1,1,0,1,0,0,1,0,0,1,1,0,0,1,1,0,1,1,1,1,0,0,0,1,0,0,1,1,0,0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0]) (bitsS := [1,0,0,1,0,1,1,0,0,1,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_16_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_14_prime : (101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973 + 2 < 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889 := by
    have hsqrt : Nat.sqrt 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973 ≤ 318864522001362394732499851898315080987665117799302177068937775547 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973) (n := 318864522001362394732499851898315080987665117799302177068937775547 + 1)).mpr (by decide +kernel)
    have hR : 2 * 318864522001362394732499851898315080987665117799302177068937775547 + 2 < 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889 := by decide +kernel
    omega
  exact ecpp_step (N := 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973) (m := 101674583391157322690309622400661205152056590550244107066295782656753793193977929844263265676881725911166341356745577987980124628970) (s := 730) (q := 139280251220763455740150167672138637194598069246909735707254496790073689306819081978442829694358528645433344324309010942438526889)
    (a := (94300945055187906135593927604534187104160967560670824489263130558986565267540537251897604443829490946384117247461641128183517496040 : ZMod 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973)) (b := (0 : ZMod 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973))
    (x := (22503285392963861025901826969017080588369333112396725765639564416803543622782736840930778112529443817206731139355147733163979471949 : ZMod 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973)) (y := (3374212233940416528236103863798515298722783030633056886384350151313246512650228381354890379527738791960052061898147970756618535899 : ZMod 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973)) (inv := (44198028678656373390420820092944517150838454233065612311252769079878911335945970783824517366611910456949044607347293897427080404946 : ZMod 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973))
    (bitsM := [1,0,0,1,0,0,1,0,1,0,1,0,1,1,1,0,0,1,0,1,1,1,1,0,1,1,0,0,0,0,1,1,1,1,1,0,1,0,1,0,0,0,0,0,0,1,1,1,1,0,1,0,0,0,0,1,0,1,0,1,0,1,1,1,0,0,1,1,0,0,0,1,1,1,0,1,0,0,1,0,1,1,1,1,0,1,1,0,1,0,1,0,1,1,0,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,0,0,1,0,0,1,1,1,0,1,1,0,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,0,1,1,0,1,1,1,0,0,1,0,0,0,1,1,1,1,0,1,1,0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,0,1,1,0,1,0,1,0,1,0,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,0,1,1,0,1,1,0,1,1,1,0,0,1,0,0,0,0,1,1,0,0,1,0,0,0,1,1,1,0,1,1,1,0,1,0,0,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1,1,0,0,1,0,0,1,0,1,0,1,0,0,1,1,1,1,0,0,1,0,1,0,1,1,1,0,0,1,0,0,0,0,0,1,1,1,1,0,1,1,0,1,0,0,1,1,0,0,0,1,1,1,1,1,0,1,1,0,1,0,1,1,0,1,0,0,0,0,0,1,1,1,1,0,0,1,1,1,0,0,0,1,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,1,1,1,0,0,1,0,1,1,1,1,0,0,0,1,1,0,1,0,0,1,0,0,1,0,0,0,0,1,1,1,1,1,1,1,0,1,1,0,0,1,1,0,1,0,1,0,0,1,0,1,0,0,0,1,0,0,1,1,1,1,1,1,0,1,0,1,0]) (bitsS := [1,0,1,1,0,1,1,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_15_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_13_prime : (123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767 + 2 < 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973 := by
    have hsqrt : Nat.sqrt 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767 ≤ 11128326135157507102561759688967272848066563260538563192935976909952 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767) (n := 11128326135157507102561759688967272848066563260538563192935976909952 + 1)).mpr (by decide +kernel)
    have hR : 2 * 11128326135157507102561759688967272848066563260538563192935976909952 + 2 < 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973 := by decide +kernel
    omega
  exact ecpp_step (N := 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767) (m := 123839642570429619036797120084005347875204927290197322406748263276623222749177702360427349906178222002012213465278772746298771637753114) (s := 1218) (q := 101674583391157322690309622400661205152056590550244107066295782657326127051870034778675985144645502464706250792511307673480108076973)
    (a := (31991976547827375106685050160437906862754562886753018518133842614094468194435831534775388695356429610981951904842600138115557356883827 : ZMod 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767)) (b := (93972015350551490914036729318066150118196649852277103418784651679015863941089583273758128302735966658064337947017056525759173944831567 : ZMod 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767))
    (x := (90864201603668287866937634477968388910685523709177045707688859493967890114970335136826482869014527048662843041308231102755804426599653 : ZMod 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767)) (y := (52256548046292311856398684998551591499014733661412923760385286578821378030658969248550184456082144512576134689096195166898316105208260 : ZMod 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767)) (inv := (24115619390182696398163300715822503499819777868940303511357371708803399187161523193920404412237388610776930478634933522845623025521153 : ZMod 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767))
    (bitsM := [1,0,1,0,1,1,1,0,0,1,1,1,1,0,0,0,0,1,1,0,0,1,1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,0,1,1,1,1,0,0,0,0,1,0,0,1,1,0,1,1,0,1,0,0,0,0,0,1,1,0,1,1,0,1,1,0,0,0,0,1,1,0,1,1,0,1,1,1,0,0,1,1,0,1,0,0,0,0,1,1,0,0,0,0,1,1,1,0,0,1,1,1,0,1,1,1,0,0,1,1,1,0,1,1,1,1,0,0,1,1,0,0,1,1,1,0,1,0,0,1,1,0,0,1,0,0,0,1,1,0,0,1,1,1,0,1,0,1,0,1,0,1,1,0,0,0,1,0,0,1,1,0,0,1,1,0,1,1,0,1,0,0,1,1,0,1,1,0,0,1,1,0,1,0,1,1,1,0,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,0,1,1,0,1,1,0,0,0,1,1,1,0,1,1,0,1,1,0,1,0,0,1,0,1,0,1,0,0,0,0,0,1,1,0,1,1,1,1,1,0,0,1,1,0,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,1,1,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,0,0,1,0,1,1,0,1,1,1,1,1,1,1,0,1,0,1,1,1,1,1,0,0,0,0,0,1,0,0,1,0,1,1,1,1,0,0,0,1,0,1,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,1,1,1,1,0,0,1,0,1,1,1,0,1,1,0,0,1,1,1,1,1,0,1,1,0,1,0,0,1,0,0,1,1,1,1,0,1,1,1,0,1,0,1,0,0,1,1,1,1,1,0,1,0,1,1,0,1,0,1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,0,1,0,1,0,1,0,0,0,1,1,0,1,0]) (bitsS := [1,0,0,1,1,0,0,0,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_14_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_12_prime : (26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009 + 2 < 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767 := by
    have hsqrt : Nat.sqrt 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009 ≤ 162982359729080454812750978822142881839093489212163683409207538507908842988 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009) (n := 162982359729080454812750978822142881839093489212163683409207538507908842988 + 1)).mpr (by decide +kernel)
    have hR : 2 * 162982359729080454812750978822142881839093489212163683409207538507908842988 + 2 < 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767 := by decide +kernel
    omega
  exact ecpp_step (N := 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009) (m := 26563249582859386383908425205951598552136219251259596575662677277725852061839940081540100061306468011464629574168279203148808616096020819408674287296) (s := 214497143495488) (q := 123839642570429619036797120084005347875204927290197322406748263276639393688448522513132580690454379946276346269785537155734108691021767)
    (a := (5296609262826540842697374653210568533878471788303819888296660542552690309207034066110772286996017345349755013472491919580332755318814802448041467116 : ZMod 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009)) (b := (3989068424119751330958391646793632416283225003257151421544127107885449010103090087935115750896486419837204447584988349907389255071551175995493389723 : ZMod 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009))
    (x := (23883952312528297573616054222945205443384795669420420622612270238163194173739042219762224351871403687066913716197970673616301761111910670259994327951 : ZMod 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009)) (y := (12459581455710837229884423311994838234716056952861917388565959961406789581030279664600701943495660500679012994658813567152380158228328788457171837415 : ZMod 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009)) (inv := (24545317618022257592642702630182200581289796618194870758213998194378328838415875112935520885415708849542771500058638612785563370820396667043715570659 : ZMod 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009))
    (bitsM := [1,0,0,0,0,1,0,0,1,1,1,1,0,1,0,0,0,1,0,1,1,1,1,1,1,0,0,0,0,0,1,0,0,1,1,0,0,1,1,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,0,1,1,0,1,1,0,0,0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,1,1,1,0,1,0,1,1,0,1,1,1,1,1,0,0,1,0,1,0,0,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,0,1,1,1,0,0,1,0,1,0,1,0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,1,0,1,0,1,0,0,1,1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0,1,0,1,0,0,1,0,1,1,1,1,0,1,0,1,0,0,1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,1,1,0,0,0,1,0,1,1,0,0,1,1,0,1,1,0,1,1,0,1,0,1,0,0,0,1,1,0,1,0,0,1,0,1,0,1,1,1,1,0,1,1,1,0,1,0,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,0,1,1,1,0,0,1,1,0,0,1,1,0,1,0,1,1,1,1,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,1,1,0,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,1,0,1,0,0,0,0,1,1,1,0,0,1,0,0,0,1,1,1,1,1,0,1,1,1,0,0,1,0,0,0,0,0,0,1,1,1,0,1,1,0,0,0,1,1,1,0,1,1,0,0,0,0,1,0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,1,1,0,1,0,0,0,0,0,0,0,1,1,1,1,0,1,0,0,0,0,1,1,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,0,0,0,0,0,0]) (bitsS := [1,1,0,0,0,0,1,1,0,0,0,1,0,1,0,1,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,1,1,0,1,1,0,1,0,0,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_13_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_11_prime : (1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969 + 2 < 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009 := by
    have hsqrt : Nat.sqrt 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969 ≤ 1152459317782180682211281320515834950212085629679288056474305356267770131679 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969) (n := 1152459317782180682211281320515834950212085629679288056474305356267770131679 + 1)).mpr (by decide +kernel)
    have hR : 2 * 1152459317782180682211281320515834950212085629679288056474305356267770131679 + 2 < 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009 := by decide +kernel
    omega
  exact ecpp_step (N := 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969) (m := 1328162479142969319195421260297579927606810962562979828783133863886292603093583105050358182926245235690746381373797660049414446073203401730431740650450) (s := 50) (q := 26563249582859386383908425205951598552136219251259596575662677277725852061871662101007163658524904713814927627475953200988288921464068034608634813009)
    (a := (203528670858367255334526802597002373999836510532106664561088369726342422535840694511458019832771233847753852668686908684031288540410583381229558786589 : ZMod 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969)) (b := (0 : ZMod 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969))
    (x := (26946672083903891485880377432705723140049579309693066178322430644599728636957988720115813409271632642669330851178824570427490439843756212641176371235 : ZMod 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969)) (y := (99534916438178981096097749934088945801057292732188025535537139452115085283098971371152947781211261792880618832611212745544958802183759039984656411079 : ZMod 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969)) (inv := (1169717824242493892234084247816166207803005853958412128613210463758875954357837705988264192821355490827187507827217548619388104045956945866501199901765 : ZMod 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969))
    (bitsM := [1,1,0,0,1,1,1,1,1,0,1,1,1,1,0,1,1,1,0,1,0,1,0,1,0,0,1,1,1,0,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,0,0,1,1,0,0,1,1,1,0,0,0,1,1,0,1,0,0,1,0,0,1,1,1,0,0,1,1,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,0,0,0,0,1,0,0,0,0,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,0,0,1,0,1,0,1,1,1,0,1,0,1,0,0,1,1,1,0,0,0,1,0,0,1,0,1,1,0,0,1,1,0,0,1,0,1,0,0,0,0,0,0,1,1,1,1,0,0,1,0,1,0,1,1,0,1,1,0,0,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,1,0,1,0,0,0,1,0,1,1,1,0,0,0,1,1,1,1,0,1,1,0,1,1,0,0,0,0,1,1,0,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,0,0,0,0,1,0,1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0,1,1,1,0,0,0,0,0,1,1,1,0,1,1,0,0,1,1,1,1,0,0,0,1,0,1,1,0,0,0,1,1,1,1,1,1,0,1,0,1,1,1,1,1,1,0,0,1,0,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,1,1,0,1,1,1,1,1,0,0,1,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,0,0,0,1,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,1,0,1,0,0,1,1,0,1,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1,0,1,0,0,0,1,1,1,1,0,1,0,0,1,0]) (bitsS := [1,1,0,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_12_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_10_prime : (11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697 + 2 < 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969 := by
    have hsqrt : Nat.sqrt 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697 ≤ 3453274684029207294561268099910478673042340862403059379947784026988303511673969 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697) (n := 3453274684029207294561268099910478673042340862403059379947784026988303511673969 + 1)).mpr (by decide +kernel)
    have hR : 2 * 3453274684029207294561268099910478673042340862403059379947784026988303511673969 + 2 < 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969 := by decide +kernel
    omega
  exact ecpp_step (N := 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697) (m := 11925106043357021477793969098770866017006893249016098839703684866982661080758981052060331466497623905864363195112532149045842590021502289698897718659946411850) (s := 8978650) (q := 1328162479142969319195421260297579927606810962562979828783133863886292603092779098423519289258142806086033334088368758003245765234361768161015043314969)
    (a := (10399169220939701301216562572967881269096407883263100593229030606952525399997562724537027260943802620644510175829424026349938846436725975200736335294080054477 : ZMod 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697)) (b := (0 : ZMod 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697))
    (x := (6411885559445270219636463754772299702641105186063737102920396025917099580192034564265854046497972967122918918802425789241730137154399897390112025836723486515 : ZMod 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697)) (y := (977722865347939086922177638805181879272782787892995830217073344857522601431739426079715947563518315912760316314132186493960936048759783593339916530452752000 : ZMod 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697)) (inv := (5481595071174497143817818332861645763009260931568282626649590973929375314979543929789608203773038061048062317955328744942263469472826977050297750697973330308 : ZMod 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697))
    (bitsM := [1,1,0,1,1,1,1,0,0,1,0,1,1,0,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,1,0,1,0,1,1,0,0,1,0,0,1,1,0,0,1,0,1,0,1,1,1,1,0,1,1,1,1,1,0,1,1,1,1,1,0,1,0,1,1,1,1,0,1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,1,1,1,0,1,0,0,0,1,1,0,1,0,1,1,0,1,0,0,0,0,1,1,1,0,0,1,0,0,0,1,1,0,0,1,1,1,1,0,0,1,0,0,1,0,1,0,1,1,1,0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,1,0,0,0,1,1,0,0,1,1,0,0,1,0,0,1,1,0,1,0,1,1,1,0,0,0,0,0,1,0,0,1,0,1,0,1,0,0,0,1,0,1,0,0,1,0,0,1,1,1,0,0,1,0,1,0,1,0,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0,0,1,1,0,0,0,0,0,1,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,1,0,0,0,1,0,0,0,1,0,1,0,0,1,0,1,0,0,1,0,0,1,0,0,1,1,0,0,0,1,0,1,0,0,0,0,1,1,1,1,0,0,0,1,1,0,1,0,1,1,0,1,0,1,1,0,0,1,0,1,0,0,1,0,0,0,1,0,0,1,1,0,0,1,1,1,0,1,1,1,1,1,0,1,0,0,0,1,0,1,0,1,1,0,0,1,0,1,0,1,1,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,1,1,0,0,1,0,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,1,0,1,0,1,0,1,0,1,0,0,1,1,0,0,0,1,0,0,1,1,1,1,1,0,0,0,1,0,1,0,0,1,0,1,0,1,0,0,0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,1,1,0,0,1,1,0,1,1,1,1,1,0,0,1,1,0,1,0,1,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,1,0,0,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0,1,0,1,0]) (bitsS := [1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,1,0,1,1,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_11_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_9_prime : (47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597 + 2 < 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697 := by
    have hsqrt : Nat.sqrt 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597 ≤ 217089887105196470688603445707731789893226266851510083084909771296921301094942256 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597) (n := 217089887105196470688603445707731789893226266851510083084909771296921301094942256 + 1)).mpr (by decide +kernel)
    have hR : 2 * 217089887105196470688603445707731789893226266851510083084909771296921301094942256 + 2 < 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697 := by decide +kernel
    omega
  exact ecpp_step (N := 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597) (m := 47128019083346948880241765878342462499211242120111622614508962594315476591159480113338217983805287800350745449833119850756540628234917651946589777187917259794544) (s := 3952) (q := 11925106043357021477793969098770866017006893249016098839703684866982661080758977761472221149748301568914662310180445306365521414027054061727375955766173395697)
    (a := (0 : ZMod 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597)) (b := (39927120488603550545889882141855956514954095028585699287588518264003747957547497154972814731784494339259751042724812005105549504283773432249355104688338283715646 : ZMod 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597))
    (x := (19462810285954034339200604071508194914655433260599590027743212392950556253822763562609740778606855203231959038246415221875454117209944887959493568050659038057443 : ZMod 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597)) (y := (13587293943148718608906259373679741724161159743557546072677025782453802012035836569110767232313966154052975751591026777186347872471879228471167762678483455683627 : ZMod 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597)) (inv := (6584378868605229213507755129363355441969037269234288584021089717678335687626923859322803984442060586428533195556996280887234477242343911769893600767719252817480 : ZMod 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597))
    (bitsM := [1,1,0,1,0,1,1,0,1,0,0,0,1,0,0,1,0,1,1,0,0,0,0,0,1,1,1,1,1,0,0,0,1,1,1,0,1,1,1,1,0,1,1,1,1,1,0,0,1,1,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,0,1,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,1,1,1,0,1,0,0,1,0,0,1,1,1,0,0,1,0,0,1,0,1,0,0,1,1,0,1,1,1,1,1,1,0,0,0,1,1,0,0,0,1,0,1,1,1,1,1,1,1,1,0,1,1,1,0,1,0,0,1,0,0,0,0,1,0,1,1,0,1,0,1,1,1,1,1,1,0,1,1,1,0,0,0,0,1,1,0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,1,0,1,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,1,1,1,0,0,1,1,1,0,0,0,1,0,0,1,1,0,1,1,1,1,0,1,1,0,1,0,0,1,0,0,1,1,0,0,0,1,1,1,1,0,0,0,0,1,0,1,0,1,0,1,0,0,1,0,0,1,1,1,0,1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,0,1,1,1,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,1,1,1,1,0,1,0,0,1,0,0,1,0,1,0,1,1,1,1,0,0,0,1,1,0,1,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,1,1,0,1,1,0,0,1,1,1,0,1,1,1,0,1,1,0,1,1,0,1,0,0,1,0,0,1,1,0,1,1,0,0,1,0,1,1,0,0,0,1,0,1,1,0,1,1,1,1,1,1,0,0,0,1,1,0,0,1,0,1,0,1,1,1,1,0,1,1,0,0,1,0,0,1,1,0,0,1,0,0,1,1,1,0,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,0,1,0,1,1,0,1,1,1,0,0,0,0,1,1,0,1,0,1,0,0,1,0,1,1,1,0,1,0,0,0,0,1,1,1,0,0,0,0]) (bitsS := [1,1,1,1,0,1,1,1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_10_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_8_prime : (2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837 + 2 < 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597 := by
    have hsqrt : Nat.sqrt 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837 ≤ 1638992705215851803052164486047742950973162613053101359212592864238561345663588486 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837) (n := 1638992705215851803052164486047742950973162613053101359212592864238561345663588486 + 1)).mpr (by decide +kernel)
    have hR : 2 * 1638992705215851803052164486047742950973162613053101359212592864238561345663588486 + 2 < 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597 := by decide +kernel
    omega
  exact ecpp_step (N := 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837) (m := 2686297087750776086173780655065520362455040800846362489027010867875982165696090350865707355623214742815117189533836181268894178797777516255676595921041372701379029) (s := 57) (q := 47128019083346948880241765878342462499211242120111622614508962594315476591159479839749251853038855137107319114628704934542003136803114320275027998614760924585597)
    (a := (0 : ZMod 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837)) (b := (1504555432639930065079713573991087117829686453226275968394833081320501272702571985359374989798636901648902859595741026571209177241215209652249796174342252496454959 : ZMod 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837))
    (x := (373322136355311658878932322233265508630848251502710535781185874988370481172977538810378896581132042797807320924902840668165367865035055868463738475751751981923767 : ZMod 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837)) (y := (972135403680352035462662521663401025702397651108525006344291566348633511217111014003423990139131242941086702866253288278528969826778144512503655587657770368943485 : ZMod 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837)) (inv := (1029969291102746585520552062274866879602707181303389831210469741094447836921274784066180494238010455466287240549882116606136645718389957359604046043612555488416526 : ZMod 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837))
    (bitsM := [1,0,1,1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1,1,1,0,1,1,0,1,1,0,1,0,1,0,1,0,0,1,0,1,1,0,0,0,1,1,1,1,0,1,0,0,0,1,1,0,1,1,0,0,1,1,1,0,1,1,0,0,0,0,0,0,1,0,1,1,0,0,0,1,0,0,1,0,0,1,1,1,1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,0,0,1,0,0,1,0,1,1,1,0,0,0,1,1,0,0,1,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,0,0,1,1,1,1,0,0,0,1,1,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,1,1,1,0,0,1,1,0,1,0,0,1,0,1,0,0,1,0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,0,1,0,0,1,1,1,1,1,0,0,0,1,0,0,1,1,1,0,0,1,1,0,1,0,1,0,1,1,0,0,1,1,1,0,0,1,1,0,1,1,0,0,0,0,0,1,1,0,0,1,0,0,0,1,1,1,0,1,1,1,0,0,0,0,0,1,1,0,1,0,1,1,0,1,1,0,0,1,1,1,1,1,1,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,1,1,1,0,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,1,0,1,1,1,0,1,0,0,1,0,1,1,1,0,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1,0,1,1,1,1,0,0,1,0,1,1,0,0,1,0,1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,1,1,1,0,0,1,1,0,0,0,0,1,1,1,1,1,1,0,1,0,1,0,0,1,0,0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,0,1,1,1,0,1,0,1,1,0,0,1,0,0,0,1,0,0,0,1,0,0,1,1,1,1,0,1,0,0,1,0,0,1,0,1,1,0,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,0,1,1,0,0,1,1,1,0,0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,1,1,1,0,1,0,1,0,1]) (bitsS := [1,1,1,0,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_9_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_7_prime : (30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527 + 2 < 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837 := by
    have hsqrt : Nat.sqrt 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527 ≤ 175325399073046883824564712536669624108921258306106735883259395223901513650516077658057 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527) (n := 175325399073046883824564712536669624108921258306106735883259395223901513650516077658057 + 1)).mpr (by decide +kernel)
    have hR : 2 * 175325399073046883824564712536669624108921258306106735883259395223901513650516077658057 + 2 < 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837 := by decide +kernel
    omega
  exact ecpp_step (N := 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527) (m := 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771431612031665424495100606589000503825003090295382903717496820079121631898649253740521764) (s := 11442887572) (q := 2686297087750776086173780655065520362455040800846362489027010867875982165696090349105759055694379011809721257531289192659823075144986044237392147304330923989842837)
    (a := (0 : ZMod 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527)) (b := (30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946526 : ZMod 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527))
    (x := (14436963312530120261974718000246585526013463389699782285310550477192175812119501352388278780044617629449580816906371522124914098818751814761456029420976071730469384137326387 : ZMod 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527)) (y := (14498875747301317306863957824220355475386466829411764703346986522702073289026479643569633894071294346115914914153180340057246923668589717837661619433100244220468291101826983 : ZMod 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527)) (inv := (2378860930355960034119054226410371375427884829271846444258027096706882800621375247601840057281171132375026069476370835174326064553287837810018262988672635786030959228423332 : ZMod 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527))
    (bitsM := [1,1,1,1,1,1,1,0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,1,0,1,1,0,1,1,1,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,0,0,0,1,1,0,0,1,1,0,0,1,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,1,0,1,0,1,1,0,1,1,1,1,0,1,0,0,0,1,1,0,1,0,1,1,0,1,1,1,1,1,1,1,0,1,1,0,1,1,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,1,0,1,0,0,1,0,0,0,1,1,0,1,0,1,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,1,1,0,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,1,0,0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,1,0,1,1,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,0,0,1,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,1,0,1,1,0,1,0,1,0,0,0,0,0,0,1,0,1,1,1,0,0,0,0,1,1,1,0,0,1,1,1,1,1,1,1,0,1,0,0,0,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,0,0,1,1,0,0,0,1,1,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,1,0,0,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,0,1,1,1,1,1,1,1,0,1,0,0,0,1,0,1,1,1,1,1,0,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,1,0,1,1,1,0,0,0,0,1,1,1,1,1,1,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,1,1,1,0,1,1,0,1,1,1,0,1,1,0,0,1,1,0,1,1,1,0,0,1,1,0,0,1,0,0,1,0,1,1,1,0,1,0,0,1,0,0,0,1,1,0,0,1,1,0,1,1,0,0,1,1,0,0,1,1,1,1,1,0,1,0,1,0,1,0,0,1,0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0,0,1,0,1,0,1,1,1,1,1,0,1,1,1,0,1,0,1,0,0,1,0,0,1,0,0,1,0,0]) (bitsS := [1,0,1,0,1,0,1,0,1,0,0,0,0,0,1,1,0,0,1,0,0,1,1,0,1,1,1,0,0,1,0,1,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_8_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_6_prime : (491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173 + 2 < 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527 := by
    have hsqrt : Nat.sqrt 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173 ≤ 701301596292187535298258850146678496435685033224426943533037580895606054602064310632230 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173) (n := 701301596292187535298258850146678496435685033224426943533037580895606054602064310632230 + 1)).mpr (by decide +kernel)
    have hR : 2 * 701301596292187535298258850146678496435685033224426943533037580895606054602064310632230 + 2 < 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527 := by decide +kernel
    omega
  exact ecpp_step (N := 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173) (m := 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337638027247857442150684046739944600550438106917915173715163814180084520422534124047144432) (s := 16) (q := 30738995560123149109832755690103261801249721788757768407094169032327010361137436984771102376702991090134417752921246537534402381682369698357197738386255282526408382752946527)
    (a := (0 : ZMod 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173)) (b := (177299138865571417397324862138994265231182125390861894642558291366657507245144131453879283884425605445961466896227523008962133189264985534617643229023535178676983384763569910 : ZMod 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173))
    (x := (7736290330263850397234402683492756918125924006850719595837181210086222769305121016096222855438502160523331346351647551477980421434449710051814552588561534885542252196360525 : ZMod 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173)) (y := (93081866314991536934178400409058884669602115072050781607035236711465954457258647925679480027586035975332410563254382681129297520301890127978679758586910220918854489171921960 : ZMod 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173)) (inv := (250792167479527982840284578678906624736868164293963739179068803222748823838861109540670556146195788090007846980964890768004024061276674263849658217629859628634831276509589789 : ZMod 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173))
    (bitsM := [1,1,1,1,1,1,1,0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,1,0,1,1,0,1,1,1,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,0,0,0,1,1,0,0,1,1,0,0,1,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,1,0,1,0,1,1,0,1,1,1,1,0,1,0,0,0,1,1,0,1,0,1,1,0,1,1,1,1,1,1,1,0,1,1,0,1,1,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,1,0,1,0,0,1,0,0,0,1,1,0,1,0,1,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,1,1,0,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,1,0,0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,1,0,1,1,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,0,0,1,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,1,0,1,1,0,1,0,1,0,0,0,0,0,0,1,0,1,1,1,0,0,0,0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0,0,1,1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1,0,1,0,1,0,0,1,1,1,0,1,0,1,0,0,1,0,1,1,1,1,1,0,0,0,1,1,1,0,1,0,1,0,0,0,1,0,1,1,1,1,1,1,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0,0,1,0,1,1,0,0,0,1,1,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,1,1,0,1,1,1,1,0,1,1,0,0,0,0,0,1,1,1,1,0,1,0,0,0,1,1,1,0,1,1,1,0,1,1,0,0,1,1,0,0,0,1,0,1,0,1,0,0,1,1,0,1,0,0,1,0,1,0,0,1,1,1,0,1,0,1,1,0,1,1,0,0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0,1,0,1,0,1,1,0,0,0,1,1,0,1,0,0,0,1,0,1,0,0,1,1,1,1,0,0,0,0,1,0,0,0,1,0,0,1,1,1,1,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,1,1,1,0,1,1,1,1,1,0,0,1,0,1,0,1,1,1,1,1,0,0,0,0]) (bitsS := [1,0,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_7_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_5_prime : (1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863 + 2 < 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173 := by
    have hsqrt : Nat.sqrt 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863 ≤ 34982584004619969614880548973931453109189060709356855113323400567815867588758820189468637637115151 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863) (n := 34982584004619969614880548973931453109189060709356855113323400567815867588758820189468637637115151 + 1)).mpr (by decide +kernel)
    have hR : 2 * 34982584004619969614880548973931453109189060709356855113323400567815867588758820189468637637115151 + 2 < 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173 := by decide +kernel
    omega
  exact ecpp_step (N := 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863) (m := 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612091447861189448501683405613290416757590787960782991116745142268864598262050030139033025914331264022) (s := 2488250594523065917214) (q := 491823928961970385757324091041652188819995548620124294513506704517232165778198991756337397552962644163472477336845055844954659435807344602176035703653795686242195293343199173)
    (a := (696432295344564746766644223041000477045522478088809289191917540803853247451433363397198001591897148101487960459277184165430385946372274122820868728711284905376322725706686506511396856181626631142 : ZMod 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863)) (b := (1047566484045877558163979629914273631927492333738945378949466162161580396612615132461360265421297966386499458885892902007946102859457634560041915050760816005273345408802150899507205271812291233663 : ZMod 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863))
    (x := (610469795458125972300728610108740219204042357327595075036608955009610971056211996201944888747836559953382534639642300053286926019634471507031970107551849882310879411921301357854484933603328699202 : ZMod 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863)) (y := (312075681543538702982136896469822833203902043213850484843924635144334583495026764563883868845683586274577701882652144537325819985347707949306273149515733834353387292576615232199442138881663528541 : ZMod 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863)) (inv := (859638136916381399028054535167845632527324254780471221707358942965216239510756136696507362305852120511180829284869452580297148044381635519057222339943530314452425890916017466971575918568478356798 : ZMod 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863))
    (bitsM := [1,0,0,0,0,1,1,0,0,0,0,1,1,1,0,1,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,1,1,1,1,0,0,1,1,1,0,1,0,0,1,0,0,0,0,1,1,1,0,1,0,0,1,1,1,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,1,0,1,1,1,1,0,0,0,0,1,1,1,1,1,1,0,0,0,1,0,1,0,0,0,0,0,1,0,1,0,0,1,0,1,1,0,1,1,1,1,0,0,0,0,0,0,1,0,0,1,1,0,0,0,1,1,1,0,0,1,1,1,0,1,0,1,0,1,0,0,1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,1,1,0,1,1,1,0,1,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,0,1,0,1,1,0,0,0,1,0,0,0,0,1,0,0,0,1,1,0,0,1,1,1,1,0,1,0,0,1,0,0,0,1,0,0,1,1,1,1,0,1,0,0,0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0,1,0,0,0,1,1,0,0,1,0,1,0,1,0,0,1,1,0,1,1,0,1,0,1,1,1,0,1,0,0,1,1,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,1,0,0,1,1,1,1,1,1,0,0,1,1,0,0,0,1,0,1,1,1,0,0,1,0,0,0,1,0,1,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,0,1,1,1,1,0,1,0,1,0,0,1,0,0,0,1,1,0,1,1,0,1,1,0,0,1,1,0,1,1,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,1,1,1,1,1,0,0,0,1,0,0,1,1,1,1,1,1,1,1,0,1,1,1,0,0,0,0,1,1,1,0,1,0,1,0,1,0,1,0,0,0,1,1,1,0,0,0,0,0,1,0,0,1,1,1,0,0,1,0,1,1,1,0,0,0,1,0,1,1,1,0,0,1,0,0,1,0,1,1,1,0,1,0,1,0,1,1,0,1,1,0,0,0,0,0,1,0,1,0,1,0,1,1,1,1,1,1,1,0,0,1,0,1,1,0,1,0,1,0,1,0,1,1,1,1,0,0,1,1,1,1,1,0,0,0,1,1,0,0,1,1,0,0,1,1,1,0,1,0,1,0,0,1,1,1,0,0,1,0,0,1,0,0,0,1,1,1,0,1,0,1,1,0,1,1,1,1,0,0,1,1,1,0,1,0,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,1,1,1,0,1,0,0,0,0,0,1,0,1,1,0]) (bitsS := [1,0,0,0,0,1,1,0,1,1,1,0,0,0,1,1,0,1,1,0,1,0,0,1,1,1,1,0,1,1,0,0,0,1,1,0,0,1,1,0,1,1,1,0,1,1,0,1,1,1,1,0,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,1,1,1,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_6_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_4_prime : (14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579 + 2 < 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863 := by
    have hsqrt : Nat.sqrt 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579 ≤ 3809409045456603864028973626667554107176505174888963665988290099702287416016425271290940870883099684 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579) (n := 3809409045456603864028973626667554107176505174888963665988290099702287416016425271290940870883099684 + 1)).mpr (by decide +kernel)
    have hR : 2 * 3809409045456603864028973626667554107176505174888963665988290099702287416016425271290940870883099684 + 2 < 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863 := by decide +kernel
    omega
  exact ecpp_step (N := 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579) (m := 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771863914848885716815436219389910760433965917317929719385747033411960374890167940985684773027059147493454) (s := 11858) (q := 1223781183640292950281357028135761265271714725754481844159446444706377472043354633349264990433612064759221528564413512921183159956184345245177764354814112585040644322389118564765195207710158470863)
    (a := (9656313590781717167475836280372465156030373736008900935635187211387671892119426151721595499760540421302871130432301658612894423592459105715541484399419332628464024805413412664950677412503159266808534 : ZMod 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579)) (b := (12366568655570592228940246490634991798125489503432178652105184538453153209188348666326132379669762023715814495024149540324867659842923333093381373068870225543580552966054481593506207606033770154850621 : ZMod 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579))
    (x := (10994498877023042545151211901232112906994119035092651719678769915012510937575852472985676908980551928483029930206876797974436654859572954916586690369601897206379523219265512296425806178908462356332189 : ZMod 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579)) (y := (3727214551032581471293909544118030030834668880899381493268035172841749482058128200855728808366701499183687968215919006110063452860423118777719667773123261182551072394481113863832714214126674490547993 : ZMod 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579)) (inv := (7409292033731477842788471643787214500473769442137820613624151444031250638249764759481411589689024135784796920642076962512694529004335607737513478135873800984190477321249159809538058494988704692289997 : ZMod 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579))
    (bitsM := [1,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,1,1,0,0,1,0,1,1,1,0,1,0,1,0,0,1,1,0,0,0,0,1,0,0,0,1,0,1,0,1,0,1,1,1,0,0,0,1,1,0,1,0,0,0,1,1,0,1,1,0,0,1,1,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,1,0,1,0,0,0,0,1,1,1,0,1,0,0,0,0,0,0,1,0,0,1,1,1,1,0,0,1,1,0,1,1,1,1,1,1,1,1,1,0,0,1,0,1,0,1,0,1,0,0,0,1,0,1,1,0,1,0,1,1,0,1,1,1,1,1,1,1,0,0,0,0,1,0,0,1,0,1,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,0,1,1,1,0,0,0,0,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,1,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,1,1,1,0,1,1,0,1,0,1,1,1,1,1,0,0,0,1,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,1,0,0,0,1,0,0,1,1,0,1,1,1,1,0,0,1,1,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,1,1,1,1,0,1,0,1,0,0,0,1,0,1,1,1,0,1,1,1,1,1,0,0,0,1,0,0,0,0,1,1,1,1,0,0,0,1,0,1,0,0,1,1,0,1,0,1,0,1,0,1,1,1,0,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,0,1,0,1,1,1,0,1,1,1,0,0,0,0,0,1,0,0,1,1,1,1,1,1,1,1,0,1,1,1,0,0,1,1,0,0,0,0,1,0,1,1,1,1,0,0,0,0,1,0,1,1,1,1,0,1,1,0,0,0,0,1,0,1,0,0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1,0,0,1,0,0,1,1,1,0,1,0,0,0,0,1,1,0,1,1,0,0,1,1,1,1,1,1,1,0,0,1,0,0,1,0,1,0,0,1,0,1,1,1,0,1,1,1,1,0,1,1,1,0,0,1,0,1,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1,0,0,1,1,0,1,0,1,0,1,0,0,1,0,1,0,0,1,1,1,0,1,0,1,1,0,0,1,1,0,0,0,0,0,0,1,0,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,0,1,0,0,0,0,1,1,0,0,1,0,1,1,1,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,1,1,1,0]) (bitsS := [1,0,1,1,1,0,0,1,0,1,0,0,1,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_5_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_3_prime : (2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703 + 2 < 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579 := by
    have hsqrt : Nat.sqrt 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703 ≤ 1690844230587141119010798491662522800783204994626255068905848750548251694437182101483822431850795013878500 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703) (n := 1690844230587141119010798491662522800783204994626255068905848750548251694437182101483822431850795013878500 + 1)).mpr (by decide +kernel)
    have hR : 2 * 1690844230587141119010798491662522800783204994626255068905848750548251694437182101483822431850795013878500 + 2 < 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579 := by decide +kernel
    omega
  exact ecpp_step (N := 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703) (m := 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516193202024661002499319701808739850891357655928930018230571240364766978582515253350226387287519770069920599983) (s := 197011683677) (q := 14511597275606593804436331639633857083591993217996645708042715941328224063490099242255584256561771861133096619643387295974454989220277983155087616468591367149200409626257044185238671540204073353363579)
    (a := (1687214829910952196590985317333168324425296440724332252176478601103046031218812011627558805366160313244678611164068629374274214132751943857512669270083909330318620580607952165196459124949875193756085496946870596 : ZMod 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703)) (b := (2329918275022773855452846204659271985598323093975060196564143910531970504513187504367547688274768478855855500803598722026378917142250388269524545352005714758465951579111824465354299969867355028364839467735238022 : ZMod 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703))
    (x := (1342087317154395562988431372262084048223421830981109383073629468643343543964293380149116062689176385785082448458936265711860930948558505326473817290074734701889001755086438657293411301475427156754317114491855386 : ZMod 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703)) (y := (1049309133979736703369478143117929376484850762694502012392028499820942172584075254254154813859386463822154042941879929312667019927264515376578622805550258647526032499534308598775848416048076689114839100759268602 : ZMod 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703)) (inv := (1281580968699807522744822236522695466049027563136338701534269023257027978871787677264193664757528841820980007531057530771463577043361588882038730782032415291739543009509488365997364971187711403251864287993620072 : ZMod 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703))
    (bitsM := [1,0,0,0,1,0,1,1,0,0,1,0,0,0,1,1,1,0,1,1,0,0,0,1,0,1,0,0,0,1,1,0,1,0,1,1,1,0,0,1,1,1,1,1,1,0,0,1,0,1,1,0,1,1,0,1,1,0,0,0,1,1,1,1,0,1,0,0,1,0,1,1,0,1,0,1,0,0,0,0,0,1,0,0,0,1,0,1,0,0,1,0,1,0,1,1,0,1,1,0,0,0,0,1,0,0,0,1,0,1,0,1,1,0,0,0,0,1,1,1,0,0,1,1,1,0,0,0,1,1,0,0,0,1,1,0,1,1,1,1,1,1,0,0,0,1,1,1,0,0,0,1,1,0,1,0,1,0,0,1,1,0,1,0,0,0,0,1,1,0,1,1,1,0,1,0,1,1,0,1,0,0,1,0,1,1,1,1,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,0,1,1,1,0,1,0,0,1,1,0,1,0,0,0,1,0,1,0,1,1,1,1,0,0,0,1,1,0,0,1,1,1,0,1,0,0,0,1,0,0,1,1,0,0,1,1,1,0,1,1,1,1,1,0,1,1,1,0,0,0,1,0,1,0,1,1,0,1,1,1,1,0,0,0,1,0,0,0,0,0,1,0,1,0,1,1,1,1,1,0,1,1,0,1,0,1,0,1,0,1,1,0,0,1,1,1,1,0,0,1,1,1,1,0,0,1,1,1,0,0,0,1,0,0,0,0,1,1,1,0,0,0,0,0,1,0,1,0,1,1,1,0,1,1,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,1,0,1,1,0,0,1,0,1,1,1,1,0,0,0,0,0,1,0,0,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,1,1,1,1,1,0,1,0,0,1,1,1,0,1,0,1,0,0,0,1,1,0,1,1,0,0,0,0,1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,1,1,1,0,1,0,1,0,1,1,1,0,1,1,0,0,0,0,1,1,1,0,0,0,1,1,0,0,1,0,0,0,0,1,0,0,1,1,0,1,0,1,0,1,0,1,1,1,1,1,0,0,1,0,1,0,0,0,1,0,0,0,1,1,0,0,1,0,1,0,0,0,0,1,1,1,1,1,1,0,0,0,0,1,1,1,0,1,1,0,0,0,0,0,0,1,1,0,0,1,0,0,1,0,1,0,0,1,0,1,1,0,0,0,0,1,1,0,0,1,1,1,1,1,1,0,1,1,1,0,0,1,0,0,0,0,1,1,0,1,1,1,0,1,0,0,0,0,0,1,1,1,1,0,0,1,0,0,1,1,1,1,0,1,1,1,0,1,1,0,0,1,1,0,1,0,1,0,1,1,0,1,0,0,1,1,0,1,0,1,1,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0,1,0,1,1,1,1,0,1,1,0,1,0,0,1,1,1,1,1,0,1,0,1,1,1,1]) (bitsS := [1,0,1,1,0,1,1,1,0,1,1,1,1,0,1,1,0,0,1,1,1,1,1,0,1,1,1,0,0,1,0,1,0,1,1,1,0,1])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_4_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_2_prime : (57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861 + 2 < 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703 := by
    have hsqrt : Nat.sqrt 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861 ≤ 7561685277912353377760685045736856107376944743425953232280022990944910344412347914081400855212246393548395 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861) (n := 7561685277912353377760685045736856107376944743425953232280022990944910344412347914081400855212246393548395 + 1)).mpr (by decide +kernel)
    have hR : 2 * 7561685277912353377760685045736856107376944743425953232280022990944910344412347914081400855212246393548395 + 2 < 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703 := by decide +kernel
    omega
  exact ecpp_step (N := 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861) (m := 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323845193458384563467672281887855551445662913488457384405309129801654988485668608501133316871847563442950014060) (s := 20) (q := 2858954212109821246895038568273812207852051514793884467879951247836921370428490996536594557540569009516192259672919228173383614094392777572283145674422869220265456490082749424283430425056665843592378172147500703)
    (a := (26123265449229595440838573551187095567902148745615391749437951362767011770997641352242642407356742294217108808178167010791094976039645165828979175305428887720067497162838518632283561614320091945107305853961894872 : ZMod 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861)) (b := (11542830851585884507442391174408265343861886936779528514483923489352344695378703881407550974961211756457713670220996554329200828953273599301826934402161494658353714478384685458026246152113070893856672070204477378 : ZMod 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861))
    (x := (11338429899366195603479168555587777439055809219487315572380369176044335012109981405337069008309335024539194292383455067022022564630132169179940946946948961869695207521634271038725851385843598219731489147189797820 : ZMod 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861)) (y := (24318497811640964524588144513634121074098326402167851938018392546767286525066089585067397892064940739783024380622650401075119402804610156921642701905599140778572182802228022305085659089461659484952326570713747802 : ZMod 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861)) (inv := (33088876189189875284972514914164809710250333029922151657885758978210024102046348727306704989320113911525120987875400081573431861221313527937568783220190603525254476211580619663651224551214888516742011112308571765 : ZMod 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861))
    (bitsM := [1,0,1,0,1,1,0,1,1,1,1,0,1,1,0,0,1,0,0,1,1,1,0,1,1,0,0,1,1,0,0,0,0,1,1,0,1,0,0,0,0,1,1,1,0,1,1,1,1,1,0,0,1,0,0,0,1,1,1,1,0,0,1,1,0,0,0,1,1,1,1,0,0,0,1,0,0,1,0,0,0,1,0,1,0,1,1,0,0,1,1,1,0,1,1,0,0,0,1,1,1,0,0,1,0,1,0,1,1,0,1,0,1,1,1,0,1,0,0,1,0,0,0,0,0,1,1,0,1,1,1,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0,0,0,1,1,1,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,0,0,1,1,0,0,0,0,1,1,1,1,0,1,1,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,1,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,1,0,1,0,1,1,1,0,0,0,0,0,0,1,0,0,0,1,0,1,1,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,1,0,0,1,1,0,1,1,0,1,1,0,0,1,0,1,0,1,1,0,1,0,1,0,0,0,1,1,0,1,1,0,1,1,1,0,1,0,0,0,1,0,1,0,1,1,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,1,1,0,1,0,1,0,1,0,0,0,1,1,0,0,0,1,1,0,1,1,0,1,0,0,1,0,0,1,1,0,0,0,1,0,0,1,1,0,0,1,0,0,1,0,0,1,0,0,0,1,1,1,1,0,0,1,1,0,1,1,0,1,1,0,0,1,1,1,0,0,0,1,1,0,0,1,0,0,1,0,0,0,1,1,0,1,0,0,1,1,0,0,0,0,1,0,0,0,1,0,1,1,0,0,0,1,0,0,1,1,1,1,0,1,0,0,0,1,1,1,0,1,1,1,1,0,1,1,1,0,0,1,1,1,1,1,0,1,1,1,0,1,1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,1,0,1,0,1,1,0,1,1,1,0,0,0,0,1,1,0,0,0,0,0,1,0,1,1,0,1,1,0,0,1,0,0,0,0,1,0,0,0,1,0,1,0,1,0,0,0,0,1,0,1,1,0,1,0,0,0,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,0,1,0,0,0,1,0,1,1,0,1,0,0,1,0,0,0,0,1,1,0,0,1,1,0,1,0,1,1,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,1,1,1,0,0,1,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,1,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,1,0,1,1,1,1,1,1,0,0,1,0,1,0,0,0,1,0,1,1,0,0,1,1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,1,0,1,1,0,0]) (bitsS := [1,0,1,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_3_prime) (hcheck := by decide +kernel)

private theorem ecpp_level_1_prime : (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 : ℕ).Prime := by
  have hbound : 2 * Nat.sqrt 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 + 2 < 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861 := by
    have hsqrt : Nat.sqrt 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 ≤ 19295631068372059134078140562216778753861190869789085687742690556017449262036724015041466782492082508271787357 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.sqrt_lt' (m := 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621) (n := 19295631068372059134078140562216778753861190869789085687742690556017449262036724015041466782492082508271787357 + 1)).mpr (by decide +kernel)
    have hR : 2 * 19295631068372059134078140562216778753861190869789085687742690556017449262036724015041466782492082508271787357 + 2 < 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861 := by decide +kernel
    omega
  exact ecpp_step (N := 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621) (m := 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006816485814680814357355886191373881642132517560406905604854876942133228910438025940699951531322645880998886958056) (s := 6511496) (q := 57179084242196424937900771365476244157041030295877689357599024956738427408569819930731891150811380190323852892866065598568187303791047613924917120814872712339162130311827287190057467289535415509973640872371110861)
    (a := (5388083422214952942926817674505425837729525730262390720040491399264391672382388461156593636842831161450016798959996010912443528536826262487000455165103659609494565080343499025425922324198715598566451996657894142563679 : ZMod 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621)) (b := (145666348248069723112354165288981775766101389761395138548470987012531234297288804641663829626653225460051210189013613050420761274124650262437205739552939331882889807642410323395274155883724122884722165553750475542353855 : ZMod 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621))
    (x := (28787459635931542282073768931726149941465119505414179256304922571706876663623881373220030809558253174331733202330906042672172139290073094227053068582348579119723957660905144813319577361096384832748953651242325070554468 : ZMod 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621)) (y := (171842418219282419183761397622310154642750085206736821625678803280724005505743001589038414532199615013489798714717109336149400614270262360997552844300724497718880283982398247675505608147041345496863027994334090750233641 : ZMod 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621)) (inv := (172782101424025493389905662217251232207487386046453229375416345286864021520151088609397421693543773346701749087257463855462177833431472955509177500727776396611785898319395838795158008659570284812483253871861741530711289 : ZMod 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621))
    (bitsM := [1,0,0,0,0,1,1,1,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1,1,0,1,0,1,0,0,1,0,1,0,0,1,1,0,0,0,1,1,0,1,1,0,0,1,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,1,0,1,0,0,1,1,1,0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0,0,0,0,1,0,0,0,1,0,0,0,1,1,0,1,0,1,1,0,0,1,1,1,1,0,0,1,1,0,1,1,0,1,0,0,1,1,0,1,1,1,0,1,1,0,1,0,1,0,0,1,1,0,1,1,0,0,0,0,0,0,1,1,1,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,1,0,1,0,0,1,0,1,1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,0,1,0,0,1,1,1,0,1,0,0,1,1,1,1,0,1,0,1,0,0,0,1,1,1,0,0,1,0,0,0,0,0,1,1,0,0,1,1,1,0,0,0,0,0,1,0,0,1,1,1,0,1,0,0,1,1,0,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,1,1,1,1,0,1,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,1,0,1,1,0,0,0,1,1,0,1,1,1,0,0,0,1,1,0,1,0,1,1,0,0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,0,0,0,1,1,0,0,0,1,0,1,1,0,1,1,1,1,0,1,0,1,0,0,0,1,1,0,1,0,1,0,0,0,1,1,1,1,0,1,1,0,1,1,0,1,0,0,0,0,0,0,0,1,0,0,1,1,1,1,1,0,1,0,0,1,0,0,0,1,0,1,1,0,0,0,0,1,1,0,0,0,1,1,0,0,1,1,0,1,1,0,1,1,0,1,1,1,1,1,0,1,0,1,1,0,1,1,0,0,0,1,1,1,0,0,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,1,1,0,1,1,1,1,1,1,0,0,0,1,1,1,0,1,0,1,0,1,1,1,1,0,0,1,1,0,0,1,0,0,1,1,0,1,1,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,1,0,0,0,1,1,0,0,1,0,1,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0,1,1,0,1,1,0,1,0,1,1,0,1,0,0,0,0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,1,1,0,1,1,1,0,1,0,1,0,1,0,1,0,1,0,0,1,1,0,1,1,1,1,0,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,1,1,0,0,1,1,1,1,1,1,1,0,1,0,1,0,1,0,0,1,1,0,1,0,0,1,0,0,1,0,0,1,1,0,0,1,0,0,1,0,0,1,1,1,1,1,0,0,1,1,1,0,0,0,1,1,1,1,1,0,1,0,0,0]) (bitsS := [1,1,0,0,0,1,1,0,1,0,1,1,0,1,1,1,0,0,0,1,0,0,0])
    (hN2 := by decide +kernel) (hNodd := by decide +kernel)
    (hms := by decide +kernel) (ht := by decide +kernel)
    (hqbound := hbound) (hq := ecpp_level_2_prime) (hcheck := by decide +kernel)


/-- LEAF: lower bound of the certificate. The target integer is at least 2. -/
theorem leaf_two_le : 2 ≤ 10 ^ 230 + 999634941 := by
  decide +kernel

/-- LEAF: fuel inequality. The target integer is strictly below 2 ^ 765, so every exponent below the target is inside fuel 765. -/
theorem leaf_fuel : 10 ^ 230 + 999634941 < 2 ^ 765 := by
  decide +kernel

/-- LEAF: divisibility identity. One less than the target is 0 modulo the product of the prime powers 2 ^ 2, 3 ^ 3, 5, 167, 2978323 and the cofactor. -/
theorem leaf_div :
    (10 ^ 230 + 999634941 - 1) %
      ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)].map
        fun x => x.1 ^ x.2).prod = 0 := by
  decide +kernel

/-- LEAF: size inequality. The target is strictly below the square of one plus that product. -/
theorem leaf_bound :
    10 ^ 230 + 999634941 <
      (([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)].map
        fun x => x.1 ^ x.2).prod + 1) ^ 2 := by
  decide +kernel

/-- LEAF: Fermat identity for witness base 2. The binary power of 2 to the predecessor, modulo the target, with fuel 765, equals 1 modulo the target. -/
theorem leaf_pow :
    pm 765 2 (10 ^ 230 + 999634941 - 1) (10 ^ 230 + 999634941) =
      1 % (10 ^ 230 + 999634941) := by
  decide +kernel

/-- LEAF: gcd identity for the five small prime factors 2, 3, 5, 167 and 2978323. For each such prime the witness power at the predecessor divided by that prime is coprime to the target. -/
theorem leaf_gcd_smooth :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1)] : List (ℕ × ℕ)),
      Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / x.1) (10 ^ 230 + 999634941) +
        (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- LEAF: gcd identity for the cofactor entry. The witness power at the predecessor divided by the cofactor is coprime to the target. -/
theorem leaf_gcd_cofactor :
    Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621) (10 ^ 230 + 999634941) +
      (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  decide +kernel

/-- LEAF: minFac identity for the cofactor. The least prime factor of this cofactor equals the cofactor. The cofactor is the quotient of the predecessor by 2 ^ 2 * 3 ^ 3 * 5 * 167 * 2978323, and it is shorter than the target. -/
theorem leaf_cofactor_minFac :
    Nat.minFac 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 = 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 := by
  exact ecpp_level_1_prime.minFac_eq

theorem row230_listed_primes :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)] : List (ℕ × ℕ)),
      x.1.Prime := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact (Nat.prime_def_minFac).2 ⟨by decide, leaf_cofactor_minFac⟩

theorem row230_gcd_all :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)] : List (ℕ × ℕ)),
      Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / x.1) (10 ^ 230 + 999634941) +
        (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf_gcd_smooth (2, 2) (by decide)
  · exact leaf_gcd_smooth (3, 3) (by decide)
  · exact leaf_gcd_smooth (5, 1) (by decide)
  · exact leaf_gcd_smooth (167, 1) (by decide)
  · exact leaf_gcd_smooth (2978323, 1) (by decide)
  · exact leaf_gcd_cofactor

theorem row230_qN_prime_F6850 : (10 ^ 230 + 999634941).Prime := by
  exact pock (10 ^ 230 + 999634941) 2 765
    [(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)]
    leaf_two_le leaf_fuel leaf_div leaf_bound row230_listed_primes leaf_pow row230_gcd_all

end LeanLab.DtRS1998.Table2EndpointLeaves
