import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129
import LeanLab.ExceptionalSet.Lu2010Induced
import LeanLab.RieselVaughan1983.GaussImprim

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 7 and 18 to 20.
Complete Gauss sums and the support of the generalized singular series terms.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset DirichletCharacter
open LeanLab.ExceptionalSet.Lu2010Induced LeanLab.RieselVaughan1983.GaussImprim

noncomputable section

/-- Pintz page 7, display 2.1. The complete character sum agrees with the Gauss sum
for the standard additive character shifted by the integer argument. -/
theorem pintzCsum_eq_gaussSum758 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m : ℤ) :
    pintzCsum1129 χ m = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
  have hq := NeZero.pos q
  let f (n : ℕ) := χ (n : ZMod q) * phase131 ((n : ℝ) * (m : ℝ) / (q : ℝ))
  have heq : f q = f 0 := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have he : (q : ℝ) * (m : ℝ) / (q : ℝ) = (m : ℝ) := by field_simp
    have h0 : phase131 0 = 1 := by simpa using phase_int131 0
    simp only [f, he, ZMod.natCast_self, Nat.cast_zero, zero_mul, zero_div, phase_int131, h0]
  have hI : Icc 1 q = Ico 1 (q + 1) := by ext x; simp
  have hsum : (∑ n ∈ Icc 1 q, f n) = ∑ n ∈ range q, f n := by
    rw [hI, sum_Ico_succ_top hq, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, heq, add_comm]
  change (∑ n ∈ Icc 1 q, f n) = _
  rw [hsum, ← Fin.sum_univ_eq_sum_range, gaussSum]
  refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ (fun n => ?_)
  have hval : (ZMod.finEquiv q n).val = n.val := by
    cases q with
    | zero => exact (Nat.not_lt_zero 0 hq).elim
    | succ q => rfl
  have hcast : ZMod.finEquiv q n = (n.val : ZMod q) := by
    rw [← hval, ZMod.natCast_zmod_val]
  change f n.val = χ (ZMod.finEquiv q n) *
    (ZMod.stdAddChar.mulShift (m : ZMod q)) (ZMod.finEquiv q n)
  simp only [f, hcast, AddChar.mulShift_apply]
  have hchar := ZMod.stdAddChar_coe (N := q) (m * (n.val : ℤ))
  rw [Int.cast_mul, Int.cast_natCast] at hchar
  rw [hchar]
  congr 1
  unfold phase131
  congr 1
  push_cast
  ring

/-- Pintz page 19, display 7.9 and the deduction of coprimality in display 7.10.
At a multiple of the conductor lcm with a cofactor sharing a prime with that lcm,
one of the induced Gauss factors vanishes. -/
theorem pintzCterm_zero_of_shared_lcm_prime758 {r₁ r₂ t : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (ht : 0 < t) (hcop : ¬ (Nat.lcm r₁ r₂).Coprime t) (m : ℤ) :
    pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂ * t) m = 0 := by
  let L := Nat.lcm r₁ r₂
  have : NeZero (L * t) := ⟨(Nat.mul_pos (Nat.lcm_pos hr₁ hr₂) ht).ne'⟩
  have hl : L ∣ L * t := dvd_mul_right _ _
  have h₁ : r₁ ∣ L := Nat.dvd_lcm_left _ _
  have h₂ : r₂ ∣ L := Nat.dvd_lcm_right _ _
  obtain ⟨p, hp, hpL, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hzero {r : ℕ} (χ : DirichletCharacter ℂ r) (hr : 0 < r) (hd : r ∣ L)
      (hpr : p ∣ r) :
      pintzCsum1129 (changeLevel (hd.trans hl) χ) 1 = 0 := by
    have hqr := hd.trans hl
    obtain ⟨k, hk⟩ := hd
    have hdiv : L * t / r = k * t := by
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hr]
    have hnc : ¬ r.Coprime (L * t / r) := Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpr, by rw [hdiv]; exact dvd_mul_of_dvd_right hpt k⟩
    rw [pintzCsum_eq_gaussSum758, Int.cast_one, AddChar.mulShift_one]
    exact induced_gauss_zero_of_not_coprime hqr χ hnc
  change pintzCterm1129 χ₁ χ₂ (L * t) m = 0
  unfold pintzCterm1129
  rw [dite_eq_left ⟨h₁.trans hl, h₂.trans hl⟩]
  rcases hp.dvd_lcm.mp hpL with hp₁ | hp₂
  · rw [hzero χ₁⁻¹ hr₁ h₁ hp₁, mul_zero, zero_mul]
  · rw [hzero χ₂⁻¹ hr₂ h₂ hp₂, mul_zero]

/-- For coprime factors q and t, Pintz page 20, displays 7.13 and 7.14 use the
factorization of the induced complete character sum. The second factor is the
principal complete sum at the new coprime part of the modulus. -/
theorem pintzCsum_changeLevel_coprime758 {q t : ℕ} [NeZero q] [NeZero t]
    [NeZero (q * t)] (hcop : q.Coprime t) (χ : DirichletCharacter ℂ q) (m : ℤ) :
    pintzCsum1129 (changeLevel (dvd_mul_right q t) χ) m =
      χ (t : ZMod q) * pintzCsum1129 χ m * pintzCsum1129 (1 : DirichletCharacter ℂ t) m := by
  have hsplit (x : ZMod q) (y : ZMod t) :
      ZMod.stdAddChar ((m : ZMod (q * t)) * crt q t (x, y)) =
        ZMod.stdAddChar ((m : ZMod q) * x) * ZMod.stdAddChar ((m : ZMod t) * y) := by
    have h₀ : (m : ZMod (q * t)) * crt q t (x, y) =
        ((m * ((x.val * t + y.val * q : ℕ) : ℤ) : ℤ) : ZMod (q * t)) := by
      simp only [crt, Int.cast_mul, Int.cast_natCast]
    have h₁ : (m : ZMod q) * x = ((m * (x.val : ℤ) : ℤ) : ZMod q) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h₂ : (m : ZMod t) * y = ((m * (y.val : ℤ) : ℤ) : ZMod t) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h₀, h₁, h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have ht : (t : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
    field_simp
  have hunit : IsUnit (q : ZMod t) := (ZMod.isUnit_iff_coprime q t).mpr hcop
  simp only [pintzCsum_eq_gaussSum758, gaussSum, AddChar.mulShift_apply]
  rw [← Fintype.sum_bijective _ (crt_bijective hcop) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [changeLevel_apply_split, cast_crt_left, cast_crt_right, hsplit, map_mul, map_mul,
    MulChar.one_apply hunit, mul_one]
  ring

/-- The coprime part of a generalized series term in Pintz page 20, display 7.14
factors as the classical pole series term. This is the identity before
evaluating the latter term by the Ramanujan sum. -/
theorem pintzCterm_coprime_factor758 {r₁ r₂ q t : ℕ} [NeZero q] [NeZero t]
    [NeZero (q * t)] (hcop : q.Coprime t)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : r₁ ∣ q) (h₂ : r₂ ∣ q) (m : ℤ) :
    pintzCterm1129 χ₁ χ₂ (q * t) m =
      pintzCterm1129 χ₁ χ₂ q m *
        pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t m := by
  let χ := changeLevel h₁ χ₁
  let ψ := changeLevel h₂ χ₂
  have ht : q ∣ q * t := dvd_mul_right _ _
  have hu : IsUnit (t : ZMod q) := (ZMod.isUnit_iff_coprime t q).mpr hcop.symm
  have ha : χ (t : ZMod q) * χ⁻¹ (t : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hb : ψ (t : ZMod q) * ψ⁻¹ (t : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hprod : changeLevel (h₁.trans ht) χ₁ * changeLevel (h₂.trans ht) χ₂ =
      changeLevel ht (χ * ψ) := by
    rw [map_mul, ← changeLevel_trans χ₁ h₁ ht, ← changeLevel_trans χ₂ h₂ ht]
  have hχ : changeLevel (h₁.trans ht) χ₁⁻¹ = changeLevel ht χ⁻¹ := by
    simp only [map_inv, χ, changeLevel_trans χ₁ h₁ ht]
  have hψ : changeLevel (h₂.trans ht) χ₂⁻¹ = changeLevel ht ψ⁻¹ := by
    simp only [map_inv, ψ, changeLevel_trans χ₂ h₂ ht]
  unfold pintzCterm1129
  rw [dite_eq_left ⟨h₁.trans ht, h₂.trans ht⟩, dite_eq_left ⟨h₁, h₂⟩,
    dite_eq_left ⟨one_dvd t, one_dvd t⟩, hprod, hχ, hψ]
  simp only [pintzCsum_changeLevel_coprime758 hcop, changeLevel_one, inv_one, mul_one,
    MulChar.mul_apply, Nat.totient_mul hcop, Nat.cast_mul, mul_pow, mul_inv_rev]
  simp only [map_inv]
  have hfactor : χ (t : ZMod q) * ψ (t : ZMod q) * χ⁻¹ (t : ZMod q) * ψ⁻¹ (t : ZMod q) = 1 := by
    calc _ = (χ (t : ZMod q) * χ⁻¹ (t : ZMod q)) *
        (ψ (t : ZMod q) * ψ⁻¹ (t : ZMod q)) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  -- Group the unit multipliers before applying their cancellation.
  linear_combination (pintzCsum1129 (χ * ψ) (-m) *
    pintzCsum1129 (1 : DirichletCharacter ℂ t) (-m) *
    pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1 *
    pintzCsum1129 (1 : DirichletCharacter ℂ t) 1 ^ 2 *
    ((Nat.totient q : ℂ) ^ 2)⁻¹ * ((Nat.totient t : ℂ) ^ 2)⁻¹) * hfactor

/-- At the least common multiple of the two conductors, the product of the
shifted Gauss sums is supported on the units. This gives the additive orthogonality
step for the base term in Pintz page 19, display 7.9. -/
theorem pintz_gauss_pair_nonunit_zero758 {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hq : Nat.lcm χ.conductor ψ.conductor = q)
    {a : ZMod q} (ha : ¬ IsUnit a) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) * gaussSum ψ (ZMod.stdAddChar.mulShift a) = 0 := by
  let e := ZMod.stdAddChar.mulShift a
  have he : ¬ e.IsPrimitive := AddChar.not_isPrimitive_mulShift _ ha
  obtain ⟨d, hd, hdq, hde⟩ := e.exists_divisor_of_not_isPrimitive he
  by_contra hn
  have hc := factorsThrough_of_gaussSum_ne_zero e hd hde (left_ne_zero_of_mul hn)
  have hp := factorsThrough_of_gaussSum_ne_zero e hd hde (right_ne_zero_of_mul hn)
  have hcd := conductor_dvd_of_mem_conductorSet χ hc
  have hpd := conductor_dvd_of_mem_conductorSet ψ hp
  have hqd : q ∣ d := hq ▸ Nat.lcm_dvd hcd hpd
  have hdpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  exact (not_le_of_gt hdq) (Nat.le_of_dvd hdpos hqd)

/-- Orthogonality for the base coefficient of Pintz display 7.9 on page 19.
At the least common multiple of the conductors the complete sum of the two
Gauss factors is the convolution of the inverse characters. -/
theorem pintz_base_coefficient_convolution758 {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hq : Nat.lcm χ.conductor ψ.conductor = q) (m : ℤ) :
    pintzCsum1129 (χ * ψ) (-m) * pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1 =
      (q : ℂ) * ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((m : ZMod q) - x) := by
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let m₀ : ZMod q := m
  have hs (a : ZMod q) :
      ((χ * ψ) a * e (a * -m₀)) * gaussSum χ⁻¹ e * gaussSum ψ⁻¹ e =
        gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) * e (a * -m₀) := by
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      rw [gaussSum_mulShift_eq, gaussSum_mulShift_eq, inv_inv, inv_inv, MulChar.mul_apply]
      ring
    · have hc : Nat.lcm χ⁻¹.conductor ψ⁻¹.conductor = q := by
        rwa [conductor_inv, conductor_inv]
      have hz : gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) = 0 :=
        pintz_gauss_pair_nonunit_zero758 χ⁻¹ ψ⁻¹ hc ha
      rw [MulChar.map_nonunit _ ha, zero_mul, zero_mul, zero_mul, hz, zero_mul]
  have hexpand (a : ZMod q) :
      gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) * e (a * -m₀) =
        ∑ x : ZMod q, ∑ y : ZMod q, (χ⁻¹ x * ψ⁻¹ y) * e (a * (x + y - m₀)) := by
    rw [gaussSum, gaussSum, sum_mul_sum]
    simp_rw [sum_mul, AddChar.mulShift_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have he : a * (x + y - m₀) = a * x + a * y + a * -m₀ := by ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hortho (x : ZMod q) :
      (∑ y : ZMod q, (χ⁻¹ x * ψ⁻¹ y) * ∑ a : ZMod q, e (a * (x + y - m₀))) =
        (q : ℂ) * (χ⁻¹ x * ψ⁻¹ (m₀ - x)) := by
    simp_rw [e, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    refine (sum_eq_single (m₀ - x) (fun y _ hy => ?_) (by simp)).trans ?_
    · have hne : x + y - m₀ ≠ 0 := by
        intro h
        apply hy
        linear_combination h
      rw [ite_eq_right hne, Nat.cast_zero, mul_zero]
    · have hzero : x + (m₀ - x) - m₀ = 0 := by ring
      rw [hzero, ite_eq_left rfl, mul_comm]
  calc
    _ = ∑ a : ZMod q, ((χ * ψ) a * e (a * -m₀)) * gaussSum χ⁻¹ e * gaussSum ψ⁻¹ e := by
      simp only [pintzCsum_eq_gaussSum758, Int.cast_one, Int.cast_neg, AddChar.mulShift_one,
        gaussSum, AddChar.mulShift_apply, e, m₀, mul_comm (-(m : ZMod q)), sum_mul]
    _ = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ⁻¹ x * ψ⁻¹ y) * e (a * (x + y - m₀)) := sum_congr rfl fun a _ => (hs a).trans (hexpand a)
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          (χ⁻¹ x * ψ⁻¹ y) * ∑ a : ZMod q, e (a * (x + y - m₀)) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => hortho x

/-- The absolute series in Pintz page 18, display 7.2 converges at every positive
index. The terms on multiples of the conductor lcm reduce to a constant times
a restricted subseries of the absolutely convergent pole series. -/
theorem pintz_cTerm_absolutely_summable758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖) := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let f (q : ℕ) := ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖
  let pole (t : ℕ) :=
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
  have hpole : Summable (fun t : ℕ => ‖pole t‖) := by
    simpa only [pole, pintzCterm_pole_ramanujan1129, pintz_pole_term_moebius1129]
      using pintz_pole_series_summable1129 n hn
  have hm (t : ℕ) : f (L * t) ≤ f L * ‖pole t‖ := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [f, pole, pintzCterm1129, pintzCsum1129]
    by_cases hcop : L.Coprime t
    · have : NeZero t := ⟨ht.ne'⟩
      have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
      have he := pintzCterm_coprime_factor758 hcop χ₁ χ₂
        (Nat.dvd_lcm_left r₁ r₂) (Nat.dvd_lcm_right r₁ r₂) (n : ℤ)
      simp only [f, pole, he, norm_mul, le_refl]
    · have he := pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht hcop (n : ℤ)
      simp only [f, L, he, norm_zero]
      positivity
  have hcomp : Summable (fun t => f (L * t)) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (hpole.mul_left (f L))
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hzero (q : ℕ) (hq : q ∉ Set.range (fun t : ℕ => L * t)) : f q = 0 := by
    have hdiv : ¬ (r₁ ∣ q ∧ r₂ ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact hq ⟨t, ht.symm⟩
    simp [f, pintzCterm1129, hdiv]
  exact (Function.Injective.summable_iff hinj hzero).mp hcomp

end
end LeanLab.LPZ2007
