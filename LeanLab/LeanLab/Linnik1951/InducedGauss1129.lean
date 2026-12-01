/-
The Gauss sum of an induced character, Montgomery and Vaughan, Multiplicative Number
Theory I, Theorem 9.10, theorem number cited from memory and unchecked, for P0093 page
155 equation 2.3. Used by the split of gauss_phase_product_noncoprime1129.

For a character mod q induced from a character mod a divisor q', the modulus of the Gauss
coefficient mod q is at most the modulus of the Gauss coefficient mod q'. The proof goes
one prime at a time. Raising the level by a prime that divides the level gives a
character periodic under the shift by the old level, and the additive character is not
trivial at that shift, so the Gauss sum vanishes. Raising the level by a prime coprime to
the level multiplies the Gauss sum by a character value and by the Ramanujan sum of the
prime at 1, which is minus one; this step is the lab's gaussSum_changeLevel_mul of
RieselVaughan1983/GaussImprim.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_gauss_phase_product_le491
import LeanLab.RieselVaughan1983.GaussImprim

namespace LeanLab.Linnik1951
open Finset DirichletCharacter
open LeanLab.RieselVaughan1983.GaussImprim

/-- Montgomery and Vaughan Theorem 9.10, vanishing part: a character that is periodic
under an additive shift at which the standard additive character is not 1 has Gauss sum
zero. -/
theorem gaussSum_eq_zero_of_shift1129 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ZMod q) (hper : ∀ a : ZMod q, χ (a + c) = χ a)
    (hc : (ZMod.stdAddChar (N := q)) c ≠ 1) :
    gaussSum χ (ZMod.stdAddChar (N := q)) = 0 := by
  have h : gaussSum χ (ZMod.stdAddChar (N := q)) =
      (ZMod.stdAddChar (N := q)) c * gaussSum χ (ZMod.stdAddChar (N := q)) := by
    unfold gaussSum
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight c)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_addRight, hper, AddChar.map_add_eq_mul]; ring
  have h' : (1 - (ZMod.stdAddChar (N := q)) c) * gaussSum χ (ZMod.stdAddChar (N := q)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hc
  · exact h1

/-- Montgomery and Vaughan Theorem 9.10, vanishing part: raising the level of a character
by a prime that divides the level gives Gauss sum zero. -/
theorem gaussSum_changeLevel_prime_dvd1129 (q' p : ℕ) (hq' : 1 ≤ q') (hp : p.Prime)
    (hpq : p ∣ q') (hd : q' ∣ q' * p) (χ' : DirichletCharacter ℂ q') :
    conjugateGauss491 (q' * p) (changeLevel hd χ') = 0 := by
  have i1 : NeZero q' := ⟨by omega⟩
  have i2 : NeZero (q' * p) := ⟨Nat.mul_ne_zero (by omega) hp.ne_zero⟩
  rw [← norm_eq_zero, conjugateGauss_norm_eq1129, norm_eq_zero]
  have hU : ∀ k : ℕ, IsUnit ((k : ℕ) : ZMod (q' * p)) ↔ k.Coprime q' := fun k => by
    rw [ZMod.isUnit_iff_coprime]
    exact ⟨fun h => Nat.Coprime.coprime_dvd_right (Dvd.intro p rfl) h,
      fun h => Nat.Coprime.mul_right h (Nat.Coprime.coprime_dvd_right hpq h)⟩
  have hval : ∀ j : ℕ, j.Coprime q' →
      changeLevel hd χ' ((j : ℕ) : ZMod (q' * p)) = χ' ((j : ℕ) : ZMod q') := by
    intro j hj
    have hu := (hU j).mpr hj
    have e := changeLevel_eq_cast_of_dvd χ' hd hu.unit
    rw [hu.unit_spec, ZMod.cast_natCast hd] at e
    exact e
  apply gaussSum_eq_zero_of_shift1129 (changeLevel hd χ') ((q' : ℕ) : ZMod (q' * p))
  · intro a
    have ha : ((a.val : ℕ) : ZMod (q' * p)) = a := ZMod.natCast_zmod_val a
    have hs : a + ((q' : ℕ) : ZMod (q' * p)) = ((a.val + q' : ℕ) : ZMod (q' * p)) := by
      rw [Nat.cast_add, ha]
    rw [hs]
    conv_rhs => rw [← ha]
    by_cases hk : (a.val).Coprime q'
    · rw [hval _ (Nat.coprime_add_self_left.mpr hk), hval _ hk, Nat.cast_add,
        ZMod.natCast_self, add_zero]
    · rw [MulChar.map_nonunit _ (fun h => hk ((hU _).mp h)),
        MulChar.map_nonunit _ (fun h => hk (Nat.coprime_add_self_left.mp ((hU _).mp h)))]
  · intro h1
    rw [← (ZMod.stdAddChar (N := q' * p)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 := hp.two_le
    nlinarith

/-- Montgomery and Vaughan Theorem 9.10, one prime: raising the level of a character by
one prime does not increase the modulus of the Gauss coefficient. -/
theorem conjugateGauss_changeLevel_prime_le1129 (q' p : ℕ) (hq' : 1 ≤ q') (hp : p.Prime)
    (hd : q' ∣ q' * p) (χ' : DirichletCharacter ℂ q') :
    ‖conjugateGauss491 (q' * p) (changeLevel hd χ')‖ ≤ ‖conjugateGauss491 q' χ'‖ := by
  by_cases hpq : p ∣ q'
  · rw [gaussSum_changeLevel_prime_dvd1129 q' p hq' hp hpq hd χ', norm_zero]
    exact norm_nonneg _
  · have i1 : NeZero q' := ⟨by omega⟩
    have i3 : NeZero p := ⟨hp.ne_zero⟩
    have i2 : NeZero (q' * p) := ⟨Nat.mul_ne_zero (by omega) hp.ne_zero⟩
    have hcop : q'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq).symm
    have e := gaussSum_changeLevel_mul hcop χ'
    rw [← ram_eq, ram_prime hp] at e
    rw [conjugateGauss_norm_eq1129, conjugateGauss_norm_eq1129, e, norm_mul, norm_mul,
      norm_neg, norm_one, mul_one]
    calc ‖χ' ((p : ℕ) : ZMod q')‖ * ‖gaussSum χ' (ZMod.stdAddChar (N := q'))‖
        ≤ 1 * ‖gaussSum χ' (ZMod.stdAddChar (N := q'))‖ :=
          mul_le_mul_of_nonneg_right (χ'.norm_le_one _) (norm_nonneg _)
      _ = _ := one_mul _

/-- Induction over the cofactor for conjugateGauss_changeLevel_norm_le1129. -/
theorem conjugateGauss_changeLevel_aux1129 : ∀ g : ℕ, 1 ≤ g → ∀ q' q : ℕ, 1 ≤ q' →
    q = q' * g → ∀ (hd : q' ∣ q) (χ' : DirichletCharacter ℂ q'),
    ‖conjugateGauss491 q (changeLevel hd χ')‖ ≤ ‖conjugateGauss491 q' χ'‖ := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg q' q hq' hqg hd χ'
    by_cases h1 : g = 1
    · obtain rfl : q = q' := by rw [hqg, h1, mul_one]
      rw [changeLevel_self]
    · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
      have hlt : k < p * k := by have := hp.two_le; nlinarith
      have hd1 : q' ∣ q' * p := Dvd.intro p rfl
      have hd2 : q' * p ∣ q := ⟨k, by rw [hqg]; ring⟩
      have hm : 1 ≤ q' * p := Nat.mul_pos hq' hp.pos
      have ht : changeLevel hd χ' = changeLevel hd2 (changeLevel hd1 χ') :=
        changeLevel_trans χ' hd1 hd2
      rw [ht]
      exact (ih k hlt hk (q' * p) q hm (by rw [hqg]; ring) hd2 (changeLevel hd1 χ')).trans
        (conjugateGauss_changeLevel_prime_le1129 q' p hq' hp hd1 χ')

/-- PROVED. The Gauss sum of an induced character, Montgomery and Vaughan Theorem 9.10,
for P0093 page 155 equation 2.3. For a character mod q induced from a character mod a
divisor q', the modulus of the Gauss coefficient mod q is at most the modulus of the
Gauss coefficient mod q'. -/
theorem conjugateGauss_changeLevel_norm_le1129 (q' q : ℕ) (hq : 1 ≤ q) (hd : q' ∣ q)
    (χ' : DirichletCharacter ℂ q') :
    ‖conjugateGauss491 q (DirichletCharacter.changeLevel hd χ')‖ ≤
      ‖conjugateGauss491 q' χ'‖ := by
  obtain ⟨g, hg⟩ := id hd
  have hq' : 1 ≤ q' := Nat.pos_of_ne_zero (by rintro rfl; simp at hg; omega)
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by rintro rfl; simp at hg; omega)
  exact conjugateGauss_changeLevel_aux1129 g hg1 q' q hq' hg hd χ'

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.conjugateGauss_changeLevel_norm_le1129
#print axioms LeanLab.Linnik1951.conjugateGauss_changeLevel_prime_le1129
#print axioms LeanLab.Linnik1951.gaussSum_changeLevel_prime_dvd1129
#print axioms LeanLab.Linnik1951.gaussSum_eq_zero_of_shift1129
