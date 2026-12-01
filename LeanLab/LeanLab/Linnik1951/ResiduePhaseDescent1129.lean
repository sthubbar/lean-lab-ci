/-
Descent of the residue phase to the reduced modulus, Montgomery and Vaughan,
Multiplicative Number Theory I, Theorem 9.12 with its proof, theorem number cited from
memory and unchecked, for P0093 page 156 equation 3.4. Used by the proof of
gauss_phase_product_noncoprime1129.

Let g = gcd(n, q), q' = q / g and n' = n / g. The additive phase e(n a / q) depends only
on a mod q'. So the residue phase at n is invariant under multiplying the summation
variable by a unit congruent to 1 mod q', and a nonzero phase forces the character to be
induced from a character mod q'. Grouping the units mod q by their class mod q', each
fibre has the same number N of elements, with N phi(q') = phi(q), so the phase mod q at n
is N times the phase mod q' at n'. Since n' is coprime to q' the latter has the modulus of
the Gauss coefficient mod q', and N is at most g because phi(q' g) is at most g phi(q').

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_gauss_phase_product_le491

namespace LeanLab.Linnik1951
open Finset DirichletCharacter

/-- Elementary, Hardy and Wright Theorem 62 as a consequence of the product formula for
the totient: phi(m g) is at most g phi(m). Proved one prime at a time. -/
theorem totient_mul_le1129 : ∀ g : ℕ, 1 ≤ g → ∀ m : ℕ,
    Nat.totient (m * g) ≤ g * Nat.totient m := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg m
    by_cases h1 : g = 1
    · subst h1; simp
    · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
      have hlt : k < p * k := by have := hp.two_le; nlinarith
      have h2 := ih k hlt hk (m * p)
      have h3 : Nat.totient (m * p) ≤ p * Nat.totient m := by
        rw [mul_comm m p]
        by_cases hpm : p ∣ m
        · rw [Nat.totient_mul_of_prime_of_dvd hp hpm]
        · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm]
          exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
      calc Nat.totient (m * (p * k)) = Nat.totient (m * p * k) := by rw [mul_assoc]
        _ ≤ k * Nat.totient (m * p) := h2
        _ ≤ k * (p * Nat.totient m) := Nat.mul_le_mul_left _ h3
        _ = p * k * Nat.totient m := by ring

/-- A sum over the residues mod m of a function vanishing off the units is the sum over
the unit group. -/
theorem sum_eq_sum_units1129 {m : ℕ} [NeZero m] (f : ZMod m → ℂ)
    (hf : ∀ a, ¬ IsUnit a → f a = 0) :
    ∑ a : ZMod m, f a = ∑ u : (ZMod m)ˣ, f (u : ZMod m) := by
  symm
  refine Finset.sum_of_injOn (fun u : (ZMod m)ˣ => (u : ZMod m)) (Units.val_injective.injOn)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun a _ ha => hf a (fun h => ha ⟨h.unit, Finset.mem_coe.mpr (Finset.mem_univ _),
      h.unit_spec⟩))
    (fun _ _ => rfl)

/-- Montgomery and Vaughan Theorem 9.12, core of the descent, for P0093 page 156
equation 3.4. With q = q' g, n = g n' and n' coprime to q', a nonzero residue phase mod q
at n forces the character to be induced from a character mod q', and the modulus of the
phase times q' is at most q times the modulus of the Gauss coefficient mod q'. -/
theorem residuePhase_descent_core1129 (q q' g : ℕ) (n n' : ℤ) (hq : 1 ≤ q)
    (hqq : q = q' * g) (hn : n = (g : ℤ) * n') (hcop : Int.gcd n' (q' : ℤ) = 1)
    (hd : q' ∣ q) (χ : DirichletCharacter ℂ q) (hne : residuePhase555 q n χ ≠ 0) :
    ∃ χ' : DirichletCharacter ℂ q', χ = changeLevel hd χ' ∧
      ‖residuePhase555 q n χ‖ * (q' : ℝ) ≤ (q : ℝ) * ‖conjugateGauss491 q' χ'‖ := by
  classical
  have i1 : NeZero q := ⟨by omega⟩
  have hq'0 : q' ≠ 0 := by rintro rfl; simp at hqq; omega
  have hg0 : g ≠ 0 := by rintro rfl; simp at hqq; omega
  have hq' : 1 ≤ q' := Nat.pos_of_ne_zero hq'0
  have i2 : NeZero q' := ⟨hq'0⟩
  -- the additive phase depends only on the class mod q'
  have hψ : ∀ a : ZMod q, (ZMod.stdAddChar (N := q)) ((n : ZMod q) * a) =
      (ZMod.stdAddChar (N := q')) ((n' : ZMod q') * (ZMod.cast a : ZMod q')) := by
    intro a
    have e1 : (n : ZMod q) * a = ((n * (a.val : ℤ) : ℤ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have e2 : (n' : ZMod q') * (ZMod.cast a : ZMod q') = ((n' * (a.val : ℤ) : ℤ) : ZMod q') := by
      push_cast; rw [ZMod.natCast_val]
    rw [e1, e2, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast,
      ZMod.toCircle_intCast]
    congr 1
    have hnC : (n : ℂ) = (g : ℂ) * (n' : ℂ) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hn
    have hqC : (q : ℂ) = (q' : ℂ) * (g : ℂ) := by exact_mod_cast congrArg (Nat.cast (R := ℂ)) hqq
    have hq'C : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'0
    have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg0
    push_cast
    rw [hnC, hqC]
    field_simp
  have hG : gaussSum χ ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q)) ≠ 0 := by
    rw [← residuePhase_eq_gaussSum1129 q n χ]; exact hne
  -- the character is trivial on the units congruent to 1 mod q'
  have hker : (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hu1 : (ZMod.cast (u : ZMod q) : ZMod q') = 1 := by
      have h := congrArg Units.val hu
      rwa [ZMod.unitsMap_val, Units.val_one] at h
    have hshift : ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q)).mulShift (u : ZMod q) =
        (ZMod.stdAddChar (N := q)).mulShift (n : ZMod q) := by
      ext x
      rw [AddChar.mulShift_mulShift, AddChar.mulShift_apply, AddChar.mulShift_apply, mul_assoc,
        hψ, hψ, ZMod.cast_mul hd, hu1, one_mul]
    have h := gaussSum_mulShift χ ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q)) u
    rw [hshift] at h
    have hχu : χ (u : ZMod q) = 1 := mul_right_cancel₀ hG (h.trans (one_mul _).symm)
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    exact hχu
  have hF : χ.FactorsThrough q' := (factorsThrough_iff_ker_unitsMap hd).mpr hker
  have hχ : χ = changeLevel hd hF.χ₀ := hF.eq_changeLevel
  refine ⟨hF.χ₀, hχ, ?_⟩
  set χ' : DirichletCharacter ℂ q' := hF.χ₀ with hχ'def
  -- fibre count
  set f : (ZMod q)ˣ →* (ZMod q')ˣ := ZMod.unitsMap hd with hfdef
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hd
  set N : ℕ := (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = 1)).card with hN
  have hfib : ∀ v : (ZMod q')ˣ, (Finset.univ.filter (fun u : (ZMod q)ˣ => f u = v)).card = N :=
    fun v => MonoidHom.card_fiber_eq_of_mem_range f (hsurj v) (hsurj 1)
  let F : ZMod q' → ℂ := fun b => χ' b * (ZMod.stdAddChar (N := q')) ((n' : ZMod q') * b)
  have hF0 : ∀ b : ZMod q', ¬ IsUnit b → F b = 0 := fun b hb => by
    simp only [F]; rw [MulChar.map_nonunit χ' hb, zero_mul]
  -- the phase mod q is N times the phase mod q'
  have hphase : residuePhase555 q n χ = (N : ℂ) * residuePhase555 q' n' χ' := by
    rw [residuePhase_eq_gaussSum1129 q n χ, residuePhase_eq_gaussSum1129 q' n' χ']
    have hL : gaussSum χ ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q)) =
        ∑ u : (ZMod q)ˣ, F ((f u : (ZMod q')ˣ) : ZMod q') := by
      unfold gaussSum
      rw [sum_eq_sum_units1129 _ (fun a ha => by rw [MulChar.map_nonunit χ ha, zero_mul])]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [F]
      rw [AddChar.mulShift_apply, hψ, hfdef, ZMod.unitsMap_val]
      congr 1
      conv_lhs => rw [hχ]
      exact changeLevel_eq_cast_of_dvd χ' hd u
    have hR : gaussSum χ' ((ZMod.stdAddChar (N := q')).mulShift (n' : ZMod q')) =
        ∑ v : (ZMod q')ˣ, F (v : ZMod q') := by
      unfold gaussSum
      rw [← sum_eq_sum_units1129 F hF0]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [F]
      rw [AddChar.mulShift_apply]
    rw [hL, hR, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun u : (ZMod q)ˣ => f u) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc : ∀ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => f u = v),
        F ((f u : (ZMod q')ˣ) : ZMod q') = F (v : ZMod q') := by
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hfib v, nsmul_eq_mul]
  -- N times phi(q') is phi(q)
  have hNt : N * Nat.totient q' = Nat.totient q := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun u : (ZMod q)ˣ => f u)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.sum_congr rfl (fun v _ => hfib v), Finset.sum_const, Finset.card_univ,
      Finset.card_univ, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, smul_eq_mul] at h
    rw [h, mul_comm]
  have hNg : N ≤ g := by
    have h1 := totient_mul_le1129 g (Nat.pos_of_ne_zero hg0) q'
    rw [← hqq, ← hNt] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.totient_pos.mpr hq')
  have hNgR : (N : ℝ) ≤ (g : ℝ) := by exact_mod_cast hNg
  have hqR : (q : ℝ) = (q' : ℝ) * (g : ℝ) := by exact_mod_cast congrArg (Nat.cast (R := ℝ)) hqq
  rw [hphase, norm_mul, Complex.norm_natCast, residuePhase_norm_coprime1129 q' hq' n' χ' hcop,
    hqR]
  have hB : 0 ≤ ‖conjugateGauss491 q' χ'‖ := norm_nonneg _
  have hq'R : (0 : ℝ) ≤ (q' : ℝ) := by positivity
  calc (N : ℝ) * ‖conjugateGauss491 q' χ'‖ * (q' : ℝ)
      ≤ (g : ℝ) * ‖conjugateGauss491 q' χ'‖ * (q' : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNgR hB) hq'R
    _ = (q' : ℝ) * (g : ℝ) * ‖conjugateGauss491 q' χ'‖ := by ring

/-- PROVED. Descent of the residue phase to the reduced modulus, Montgomery and Vaughan
Theorem 9.12 with its proof, for P0093 page 156 equation 3.4. Let q' be q divided by
gcd(n, q). A nonzero residue phase at n forces the character to be induced from a
character mod q', and the modulus of the phase times q' is at most q times the modulus of
the Gauss coefficient mod q'. -/
theorem residuePhase_descent1129 (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) (hne : residuePhase555 q n χ ≠ 0) :
    ∃ (q' : ℕ) (hd : q' ∣ q) (χ' : DirichletCharacter ℂ q'),
      q' = q / Int.gcd n (q : ℤ) ∧ χ = DirichletCharacter.changeLevel hd χ' ∧
      ‖residuePhase555 q n χ‖ * (q' : ℝ) ≤ (q : ℝ) * ‖conjugateGauss491 q' χ'‖ := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcop : Int.gcd (n / (Int.gcd n (q : ℤ) : ℤ)) ((q / Int.gcd n (q : ℤ) : ℕ) : ℤ) = 1 := by
    rw [Int.natCast_ediv]
    exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right hq0
  have hgq : Int.gcd n (q : ℤ) ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (q : ℤ))
  have hgn : (Int.gcd n (q : ℤ) : ℤ) ∣ n := Int.gcd_dvd_left n (q : ℤ)
  have hd : q / Int.gcd n (q : ℤ) ∣ q := Nat.div_dvd_of_dvd hgq
  obtain ⟨χ', hχ, hb⟩ := residuePhase_descent_core1129 q (q / Int.gcd n (q : ℤ))
    (Int.gcd n (q : ℤ)) n (n / (Int.gcd n (q : ℤ) : ℤ)) hq (Nat.div_mul_cancel hgq).symm
    (Int.mul_ediv_cancel' hgn).symm hcop hd χ hne
  exact ⟨q / Int.gcd n (q : ℤ), hd, χ', rfl, hχ, hb⟩

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.residuePhase_descent1129
#print axioms LeanLab.Linnik1951.residuePhase_descent_core1129
#print axioms LeanLab.Linnik1951.totient_mul_le1129
#print axioms LeanLab.Linnik1951.sum_eq_sum_units1129
